//! Find references (`textDocument/references`) for local and module-level names.

use std::path::Path;

use plylang::ast::{Item, MethodImpl, Module, Term, TermNode};
use plylang::lexer::tokenize;
use plylang::span::{byte_offset, Span};
use plylang::token::{Token, TokenKind};
use plylang::{is_lower, mode_from_path, parse_recovering};

/// Return all reference spans for the symbol at `(line, character)` within `source`.
pub fn references_in_document(
    source: &str,
    path: &Path,
    line: u32,
    character: u32,
    include_declaration: bool,
) -> Vec<Span> {
    let offset = byte_offset(source, line, character);
    let Ok(tokens) = tokenize(source) else {
        return Vec::new();
    };
    let Some((target, scope_span)) = target_at(source, path, &tokens, offset) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for (idx, token) in tokens.iter().enumerate() {
        if let Some(scope) = scope_span {
            if token.span.start < scope.start || token.span.end > scope.end {
                continue;
            }
        }
        let Some((name, is_decl, span)) = token_reference(&tokens, idx, token) else {
            continue;
        };
        if name != target {
            continue;
        }
        if is_decl && !include_declaration {
            continue;
        }
        out.push(span);
    }
    out
}

fn target_at(
    source: &str,
    path: &Path,
    tokens: &[Token],
    offset: u32,
) -> Option<(String, Option<Span>)> {
    let idx = tokens
        .iter()
        .position(|t| t.span.start <= offset && offset < t.span.end)?;
    let (name, _, _) = token_reference(tokens, idx, &tokens[idx])?;
    let mode = mode_from_path(&path.to_string_lossy());
    let (module, _) = parse_recovering(source, mode);
    let scope = module
        .as_ref()
        .and_then(|m| local_scope_for(m, offset, &name));
    Some((name, scope))
}

fn token_reference(tokens: &[Token], idx: usize, token: &Token) -> Option<(String, bool, Span)> {
    match &token.kind {
        TokenKind::Ident(name) => {
            if name == "_" {
                return None;
            }
            // Skip qualifier alias prefix `Alias:` when cursor is on the member,
            // or handle `Alias` itself when cursor is on `Alias`.
            let _ = (tokens, idx);
            Some((name.clone(), false, token.span))
        }
        TokenKind::Sym(name) => {
            let short = name.split(':').last().unwrap_or(name).to_string();
            // `.x =` is a write (reference), while `.x :`, `.f ::`, `.T ;`, `.m ( ... )` are declarations.
            let is_write = matches!(tokens.get(idx + 1).map(|t| &t.kind), Some(TokenKind::Eq));
            Some((short, !is_write, token.span))
        }
        TokenKind::Field(name) | TokenKind::FieldSet(name) => Some((name.clone(), false, token.span)),
        _ => None,
    }
}

/// If `name` is declared locally (`.x :` or `.f ::`) in an enclosing body/clause
/// around `offset`, return that enclosing scope's span so references stay scoped.
fn local_scope_for(module: &Module, offset: u32, name: &str) -> Option<Span> {
    if !is_lower(name) {
        return None;
    }
    for item in &module.items {
        match item {
            Item::Def(def) if def.span.start <= offset && offset < def.span.end => {
                if let Some(span) = scope_in_terms(&def.body, def.span, offset, name) {
                    return Some(span);
                }
                for clause in &def.clauses {
                    if clause.span.start <= offset && offset < clause.span.end {
                        if let Some(span) = scope_in_terms(&clause.body, clause.span, offset, name)
                        {
                            return Some(span);
                        }
                    }
                }
            }
            Item::Instance(inst) if inst.span.start <= offset && offset < inst.span.end => {
                for method in &inst.methods {
                    if let MethodImpl::Quote(term) = &method.body {
                        if term.span.start <= offset && offset < term.span.end {
                            if let Some(span) =
                                scope_in_terms(std::slice::from_ref(term), term.span, offset, name)
                            {
                                return Some(span);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn scope_in_terms(terms: &[Term], container: Span, offset: u32, name: &str) -> Option<Span> {
    for term in terms {
        match &term.node {
            TermNode::Quote(inner) if term.span.start <= offset && offset < term.span.end => {
                if let Some(span) = scope_in_terms(inner, term.span, offset, name) {
                    return Some(span);
                }
            }
            TermNode::Match(clauses) if term.span.start <= offset && offset < term.span.end => {
                for clause in clauses {
                    if clause.span.start <= offset && offset < clause.span.end {
                        if let Some(span) = scope_in_terms(&clause.body, clause.span, offset, name)
                        {
                            return Some(span);
                        }
                    }
                }
            }
            TermNode::LocalDef(def) if def.span.start <= offset && offset < def.span.end => {
                if let Some(span) = scope_in_terms(&def.body, def.span, offset, name) {
                    return Some(span);
                }
                for clause in &def.clauses {
                    if clause.span.start <= offset && offset < clause.span.end {
                        if let Some(span) = scope_in_terms(&clause.body, clause.span, offset, name)
                        {
                            return Some(span);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    for term in terms {
        match &term.node {
            TermNode::VarDecl { name: vname, .. } if vname == name => return Some(container),
            TermNode::LocalDef(def) if def.name == name => return Some(container),
            _ => {}
        }
    }
    None
}
