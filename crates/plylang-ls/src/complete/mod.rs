//! Completions at the cursor: top-level directives, words, types, import paths,
//! import names, alias members, product fields, and the class, head, methods,
//! and words of an instance.
//! A file that does not parse still completes from the lines above the cursor.

mod fields;
mod items;
#[cfg(test)]
mod tests;
mod walk;

use std::path::Path;

use plylang::lexer::tokenize;
use plylang::span::{byte_offset, Span};
use plylang::token::{Token, TokenKind};
use plylang::StackAt;

use crate::cache::{OpenBuffers, WorkspaceCache};

pub(crate) use walk::{is_import_path, name_space_at, NameSpace};

use fields::{complete_fields, reader_fields, record_fields, record_targets};
use items::{
    complete_alias, entry, import_names, import_paths, instance_classes, instance_methods,
    parsed_module, pub_directives, top_directives, type_names, word_names, CompletionList,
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

#[derive(Debug)]
pub struct CompletionReply {
    pub items: Vec<Completion>,
    pub is_incomplete: bool,
}

/// `line` and `character` are the 0-based UTF-16 position LSP sends.
#[cfg(test)]
pub fn complete(source: &str, path: &Path, line: u32, character: u32) -> Vec<Completion> {
    let mut cache = WorkspaceCache::new();
    let open = OpenBuffers::new();
    complete_with(source, path, line, character, None, &mut cache, &open).items
}

/// `line` and `character` are the 0-based UTF-16 position LSP sends.
/// Reuses `sites` (when available) and `cache` to avoid repeated disk I/O and typechecking.
pub fn complete_with(
    source: &str,
    path: &Path,
    line: u32,
    character: u32,
    sites: Option<&[StackAt]>,
    cache: &mut WorkspaceCache,
    open: &OpenBuffers<'_>,
) -> CompletionReply {
    let offset = byte_offset(source, line, character) as usize;
    let offset = offset.min(source.len());
    if in_comment(source, offset) {
        return CompletionReply {
            items: Vec::new(),
            is_incomplete: false,
        };
    }
    if let Some(mut items) = complete_fields(source, path, offset, sites, cache, open) {
        items.sort_by(|left, right| left.sort.cmp(&right.sort));
        return CompletionReply {
            items,
            is_incomplete: false,
        };
    }
    let Ok(tokens) = tokenize(source) else {
        if let Some(replace) = unclosed_import(source, offset) {
            let mut items = import_paths(path, source, offset, replace, true);
            items.sort_by(|left, right| left.sort.cmp(&right.sort));
            return CompletionReply {
                items,
                is_incomplete: true,
            };
        }
        return CompletionReply {
            items: Vec::new(),
            is_incomplete: false,
        };
    };
    if let Some(mut items) = complete_alias(path, offset, &tokens, cache, open) {
        items.sort_by(|left, right| left.sort.cmp(&right.sort));
        return CompletionReply {
            items,
            is_incomplete: false,
        };
    }
    let partial = tokens.iter().find(|token| is_partial(token, offset));
    let cursor_idx = partial
        .and_then(|p| tokens.iter().position(|t| std::ptr::eq(t, p)))
        .unwrap_or_else(|| tokens_before(&tokens, offset, None).len());
    let walked = walk_full(&tokens, cursor_idx, Some((source, offset)));
    if is_silent_trigger(source, &tokens, offset, cursor_idx, &walked, partial) {
        return CompletionReply {
            items: Vec::new(),
            is_incomplete: false,
        };
    }
    let replace = replace_span(source, offset, partial);
    let context = context_of(&tokens, cursor_idx, &walked, partial);
    let is_incomplete = matches!(context, Context::ImportPath { .. });
    let mut items = match context {
        Context::None => Vec::new(),
        Context::TopDirectives => top_directives(replace),
        Context::PubDirectives => pub_directives(replace),
        Context::ImportPath { quoted } => import_paths(path, source, offset, replace, quoted),
        Context::ImportName {
            path: import,
            seen,
            closed,
        } => import_names(path, &import, &seen, closed, replace, cache, open),
        Context::Type { vars } => {
            let module = parsed_module(source, path, offset);
            type_names(path, module.as_ref(), &vars, replace, cache, open)
        }
        Context::InstanceClass { seen } => {
            let module = parsed_module(source, path, offset);
            instance_classes(path, module.as_ref(), &seen, replace, cache, open)
        }
        Context::InstanceHead { vars } => {
            let module = parsed_module(source, path, offset);
            type_names(path, module.as_ref(), &vars, replace, cache, open)
                .into_iter()
                .filter(|item| item.kind != CompletionKind::Class)
                .collect()
        }
        Context::InstanceMethod { classes, seen } => {
            let module = parsed_module(source, path, offset);
            instance_methods(path, module.as_ref(), &classes, &seen, replace, cache, open)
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
            let mut list = CompletionList::new();
            for (name, detail) in record_fields(
                path,
                source,
                brace_open,
                ctor.as_deref(),
                &seen,
                sites,
                cache,
                open,
            ) {
                let insert = format!(".{name}");
                list.push(entry(
                    &name,
                    &insert,
                    CompletionKind::Field,
                    &detail,
                    "",
                    "0",
                    replace,
                ));
            }
            list.into_vec()
        }
        Context::RecordTarget { brace_open, seen } => {
            let mut list = CompletionList::new();
            for (ctor, detail) in record_targets(path, source, brace_open, &seen, cache, open) {
                list.push(entry(
                    &ctor,
                    &ctor,
                    CompletionKind::Constructor,
                    &detail,
                    "",
                    "0",
                    replace,
                ));
            }
            list.push(entry(
                ">>",
                ">>",
                CompletionKind::Keyword,
                "update record fields",
                "",
                "1",
                replace,
            ));
            list.into_vec()
        }
        Context::Word => {
            let module = parsed_module(source, path, offset);
            let mut list = word_names(path, module.as_ref(), offset as u32, replace, cache, open);
            for (name, detail) in reader_fields(
                path,
                source,
                offset,
                module.as_ref(),
                sites,
                cache,
                open,
            ) {
                let label = format!("{name}>>");
                list.push(entry(
                    &label,
                    &label,
                    CompletionKind::Field,
                    &detail,
                    "",
                    "1",
                    replace,
                ));
            }
            list.into_vec()
        }
    };
    items.sort_by(|left, right| left.sort.cmp(&right.sort));
    CompletionReply {
        items,
        is_incomplete,
    }
}

enum Context {
    None,
    TopDirectives,
    PubDirectives,
    ImportPath {
        quoted: bool,
    },
    ImportName {
        path: String,
        seen: Vec<String>,
        closed: bool,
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

/// Suppress spurious completion popups right after postfix punctuation (`;`, `=`, `==`,
/// `:`, `*`, closing delimiters `)`, `]`, `}`, `>`, arrows, strings) or `,` inside
/// bodies/top-level.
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
            TokenKind::Semi
                | TokenKind::Eq
                | TokenKind::EqEq
                | TokenKind::Star
                | TokenKind::RAngle
                | TokenKind::Arrow
                | TokenKind::FatArrow
                | TokenKind::StackArrow
                | TokenKind::Field(_)
                | TokenKind::FieldSet(_)
                | TokenKind::RBrace
                | TokenKind::RBrack
                | TokenKind::RParen
                | TokenKind::String(_)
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
    if same_line && walked.state == Place::Top && matches!(prev.kind, TokenKind::Semi) {
        return true;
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
    // Typing `..` or `..name` at top-level completes public directives.
    if matches!(
        partial.map(|token| &token.kind),
        Some(TokenKind::All | TokenKind::Tail(_))
    ) {
        return match walked.state {
            Place::Top => Context::PubDirectives,
            _ => Context::None,
        };
    }
    // Typing `.` or `.name` completes top-level private directives,
    // instance methods, or record fields.
    if matches!(
        partial.map(|token| &token.kind),
        Some(TokenKind::Dot | TokenKind::Sym(_))
    ) {
        return match walked.state {
            Place::Top => Context::TopDirectives,
            Place::InstanceBody => Context::InstanceMethod {
                classes: walked.classes.clone(),
                seen: walked.bound.clone(),
            },
            Place::InstanceHead if !walked.classes.is_empty() => Context::InstanceMethod {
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
        Place::Top => Context::TopDirectives,
        Place::UsePath => Context::ImportPath { quoted: false },
        Place::ImportList => Context::ImportName {
            path: walked.path.clone(),
            seen: walked.seen.clone(),
            closed: walked.closed,
        },
        Place::Signature | Place::TypeExpr => Context::Type {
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
        Place::RecordTarget => Context::RecordTarget {
            brace_open: walked.record_open,
            seen: walked.seen.clone(),
        },
        Place::Body | Place::Record | Place::ProbePicture => Context::Word,
        Place::DataCtor | Place::DeclName | Place::DeclParams | Place::TestName => Context::None,
    }
}

fn unclosed_import(source: &str, offset: usize) -> Option<Span> {
    let head = &source[..offset];
    let quote_at = head.rfind('"')?;
    if head[quote_at + 1..].contains('\n') {
        return None;
    }
    let before = tokenize(&source[..quote_at]).ok()?;
    let len = before
        .iter()
        .take_while(|tok| !matches!(tok.kind, TokenKind::Eof))
        .count();
    if walk_full(&before, len, None).state != Place::UsePath {
        return None;
    }
    Some(Span::new(quote_at + 1, offset))
}
