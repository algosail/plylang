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

use fields::{complete_fields, reader_fields};
use items::{
    complete_alias, entry, export_names, import_names, import_paths, instance_classes,
    instance_methods, parsed_module, push, type_names, word_names,
};
use walk::{in_comment, is_partial, replace_span, tokens_before, walk_full, Place, Walk};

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
    Word,
}

fn context_of(
    tokens: &[Token],
    cursor_idx: usize,
    walked: &Walk,
    partial: Option<&Token>,
) -> Context {
    if matches!(partial.map(|token| &token.kind), Some(TokenKind::String(_)))
        && is_import_path(tokens, cursor_idx)
    {
        return Context::ImportPath { quoted: true };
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
        Place::Body | Place::ProbePicture | Place::Top => Context::Word,
        Place::DataCtor => Context::None,
    }
}

fn unclosed_import(source: &str, offset: usize) -> Option<Span> {
    let head = &source[..offset];
    let quote_at = head.rfind('"')?;
    if head[quote_at + 1..].contains('\n') {
        return None;
    }
    Some(Span::new(quote_at + 1, offset))
}
