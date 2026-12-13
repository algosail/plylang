//! Completions at the cursor: words, types, import paths, import names, alias members,
//! names on an `@` list, product fields, and the class, head, methods, and words
//! of an instance.
//! A file that does not parse still completes from the lines above the cursor.

mod fields;
mod items;
mod walk;
#[cfg(test)]
mod tests;

use std::path::Path;

use plylang::lexer::tokenize;
use plylang::span::{byte_offset, Span};
use plylang::token::{Token, TokenKind};

pub(crate) use walk::{is_import_path, name_space_at, NameSpace};

use fields::{complete_fields, reader_fields, record_fields, record_targets};
use items::{
    complete_alias, entry, export_names, import_names, import_paths, instance_classes,
    instance_methods, parsed_module, push, type_names, word_names,
};
use walk::{
    in_comment, is_import_path_completion, is_partial, replace_span, tokens_before, walk_full,
    Place, Walk,
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CompletionKind {
    Keyword,
    Word,
    Constructor,
    Type,
    TypeVar,
    Module,
    Field,
    Class,
}

#[derive(Debug)]
pub struct Completion {
    pub label: String,
    pub insert: String,
    pub kind: CompletionKind,
    pub detail: String,
    pub documentation: String,
    pub replace: Span,
    pub sort: String,
}

/// `line` and `character` are the 0-based UTF-16 position LSP sends.
pub fn complete(source: &str, path: &Path, line: u32, character: u32) -> Vec<Completion> {
    let offset = byte_offset(source, line, character) as usize;
    let offset = offset.min(source.len());
    if in_comment(source, offset) {
        return Vec::new();
    }
    if let Some(mut items) = complete_fields(source, path, offset) {
        items.sort_by(|left, right| left.sort.cmp(&right.sort));
        return items;
    }
    let Ok(tokens) = tokenize(source) else {
        return unclosed_import(source, offset)
            .map(|replace| import_paths(path, replace, true))
            .unwrap_or_default();
    };
    if let Some(mut items) = complete_alias(path, offset, &tokens) {
        items.sort_by(|left, right| left.sort.cmp(&right.sort));
        return items;
    }
    let partial = tokens.iter().find(|token| is_partial(token, offset));
    let cursor_idx = partial
        .and_then(|p| tokens.iter().position(|t| std::ptr::eq(t, p)))
        .unwrap_or_else(|| tokens_before(&tokens, offset, None).len());
    let walked = walk_full(&tokens, cursor_idx);
    if is_silent_trigger(source, &tokens, offset, cursor_idx, &walked, partial) {
        return Vec::new();
    }
    let replace = replace_span(source, offset, partial);
    let context = context_of(&tokens, cursor_idx, &walked, partial);
    let mut items = match context {
        Context::None => Vec::new(),
        Context::ImportPath { quoted } => import_paths(path, replace, quoted),
        Context::ImportName {
            path: import,
            seen,
            closed,
        } => import_names(path, &import, &seen, closed, replace),
        Context::Export { seen } => {
            let module = parsed_module(source, path, offset);
            export_names(path, module.as_ref(), &seen, replace)
        }
        Context::Type { vars } => {
            let module = parsed_module(source, path, offset);
            type_names(path, module.as_ref(), &vars, replace)
        }
        Context::InstanceClass { seen } => {
            let module = parsed_module(source, path, offset);
            instance_classes(path, module.as_ref(), &seen, replace)
        }
        Context::InstanceHead { vars } => {
            let module = parsed_module(source, path, offset);
            type_names(path, module.as_ref(), &vars, replace)
                .into_iter()
                .filter(|item| item.kind != CompletionKind::Class)
                .collect()
        }
        Context::InstanceMethod { classes, seen } => {
            let module = parsed_module(source, path, offset);
            instance_methods(path, module.as_ref(), &classes, &seen, replace)
                .into_iter()
                .map(|mut item| {
                    item.insert = format!(".{}", item.label);
                    item
                })
                .collect()
        }
        Context::RecordField {
            brace_open,
            ctor,
            seen,
        } => {
            let mut items = Vec::new();
            for (name, detail) in
                record_fields(path, source, brace_open, ctor.as_deref(), &seen)
            {
                let insert = format!(".{name}");
                push(
                    &mut items,
                    entry(
                        &name,
                        &insert,
                        CompletionKind::Field,
                        &detail,
                        "",
                        "0",
                        replace,
                    ),
                );
            }
            items
        }
        Context::RecordTarget { brace_open, seen } => {
            let mut items = Vec::new();
            for (ctor, detail) in record_targets(path, source, brace_open, &seen) {
                push(
                    &mut items,
                    entry(
                        &ctor,
                        &ctor,
                        CompletionKind::Constructor,
                        &detail,
                        "",
                        "0",
                        replace,
                    ),
                );
            }
            push(
                &mut items,
                entry(
                    ">>",
                    ">>",
                    CompletionKind::Keyword,
                    "update record fields",
                    "",
                    "1",
                    replace,
                ),
            );
            items
        }
        Context::Word => {
            let module = parsed_module(source, path, offset);
            let mut items = word_names(path, module.as_ref(), offset as u32, replace);
            for (name, detail) in reader_fields(path, source, offset) {
                let label = format!("{name}>>");
                push(
                    &mut items,
                    entry(
                        &label,
                        &label,
                        CompletionKind::Field,
                        &detail,
                        "",
                        "1",
                        replace,
                    ),
                );
            }
            items
        }
    };
    items.sort_by(|left, right| left.sort.cmp(&right.sort));
    items
}

enum Context {
    None,
    ImportPath {
        quoted: bool,
    },
    ImportName {
        path: String,
        seen: Vec<String>,
        closed: bool,
    },
    /// Names this module can publish. `seen` is already written on the `@` list.
    Export {
        seen: Vec<String>,
    },
    Type {
        vars: Vec<String>,
    },
    InstanceClass {
        seen: Vec<String>,
    },
    InstanceHead {
        vars: Vec<String>,
    },
    InstanceMethod {
        classes: Vec<String>,
        seen: Vec<String>,
    },
    RecordField {
        brace_open: usize,
        ctor: Option<String>,
        seen: Vec<String>,
    },
    RecordTarget {
        brace_open: usize,
        seen: Vec<String>,
    },
    Word,
}

/// Suppress spurious completion popups right after postfix declaration runes (`@`, `#`,
/// `;`, `::`, `**`, `~`, `==`, `?`, `??`), closing delimiters (`)`, `]`, `}`, `>`),
/// standalone `:`, or `,` inside bodies/top-level.
fn is_silent_trigger(
    source: &str,
    tokens: &[Token],
    offset: usize,
    cursor_idx: usize,
    walked: &Walk,
    partial: Option<&Token>,
) -> bool {
    if partial.is_some() {
        return false;
    }
    let Some(prev) = cursor_idx.checked_sub(1).and_then(|i| tokens.get(i)) else {
        return false;
    };
    let prev_end = prev.span.end as usize;
    let directly_after = prev_end == offset;
    let same_line = prev_end <= offset && !source[prev_end..offset].contains('\n');
    if directly_after {
        if matches!(
            prev.kind,
            TokenKind::Export
                | TokenKind::Instance
                | TokenKind::Data
                | TokenKind::Import
                | TokenKind::ColonColon
                | TokenKind::StarStar
                | TokenKind::EqEq
                | TokenKind::Probe
                | TokenKind::ExampleProbe
                | TokenKind::RAngle
                | TokenKind::Arrow
                | TokenKind::FatArrow
                | TokenKind::Field(_)
                | TokenKind::FieldSet(_)
                | TokenKind::RBrace
                | TokenKind::RBrack
                | TokenKind::RParen
        ) {
            return true;
        }
        if matches!(prev.kind, TokenKind::Colon | TokenKind::Comma)
            && matches!(
                walked.state,
                Place::Body | Place::Top | Place::ProbePicture | Place::Record
            )
        {
            return true;
        }
    }
    if same_line && walked.state == Place::Top {
        if matches!(
            prev.kind,
            TokenKind::Export
                | TokenKind::Instance
                | TokenKind::Data
                | TokenKind::Import
                | TokenKind::ColonColon
                | TokenKind::StarStar
                | TokenKind::EqEq
                | TokenKind::Probe
                | TokenKind::ExampleProbe
                | TokenKind::Type
                | TokenKind::Star
                | TokenKind::Class
        ) {
            return true;
        }
    }
    false
}

fn context_of(
    tokens: &[Token],
    cursor_idx: usize,
    walked: &Walk,
    partial: Option<&Token>,
) -> Context {
    if matches!(partial.map(|token| &token.kind), Some(TokenKind::String(_))) {
        if is_import_path_completion(tokens, cursor_idx, walked) {
            return Context::ImportPath { quoted: true };
        }
        return Context::None;
    }
    // Typing `.` or `.name` only completes in instance method blocks and `{ ... }` records.
    if matches!(
        partial.map(|token| &token.kind),
        Some(TokenKind::Dot | TokenKind::Sym(_))
    ) {
        return match walked.state {
            Place::InstanceBody => Context::InstanceMethod {
                classes: walked.classes.clone(),
                seen: walked.bound.clone(),
            },
            Place::Record => Context::RecordField {
                brace_open: walked.record_open,
                ctor: walked.record_ctor.clone(),
                seen: walked.seen.clone(),
            },
            _ => Context::None,
        };
    }
    match walked.state {
        Place::ImportList => Context::ImportName {
            path: walked.path.clone(),
            seen: walked.seen.clone(),
            closed: walked.closed,
        },
        Place::Signature => Context::Type {
            vars: walked.vars.clone(),
        },
        Place::DataFields => Context::Type {
            vars: walked.params.clone(),
        },
        Place::InstanceClass => Context::InstanceClass {
            seen: walked.classes.clone(),
        },
        Place::InstanceHead => Context::InstanceHead {
            vars: walked.vars.clone(),
        },
        Place::InstanceBody => Context::InstanceMethod {
            classes: walked.classes.clone(),
            seen: walked.bound.clone(),
        },
        Place::InstanceWord => Context::Word,
        Place::Export => Context::Export {
            seen: walked.seen.clone(),
        },
        Place::RecordTarget => Context::RecordTarget {
            brace_open: walked.record_open,
            seen: walked.seen.clone(),
        },
        Place::Body | Place::Record | Place::ProbePicture | Place::Top => Context::Word,
        Place::DataCtor => Context::None,
    }
}

fn unclosed_import(source: &str, offset: usize) -> Option<Span> {
    let head = &source[..offset];
    let quote_at = head.rfind('"')?;
    if head[quote_at + 1..].contains('\n') {
        return None;
    }
    // Only treat an unclosed string as an import path when it starts its line.
    let line_start = head[..quote_at].rfind('\n').map_or(0, |i| i + 1);
    if !head[line_start..quote_at]
        .chars()
        .all(|ch| ch == ' ' || ch == '\t')
    {
        return None;
    }
    Some(Span::new(quote_at + 1, offset))
}
