//! Find references (`textDocument/references`) for local and module-level names.

use std::path::Path;

use plylang::ast::{Item, MethodImpl, Module, Term, TermNode};
use plylang::lexer::tokenize;
use plylang::span::{byte_offset, Span};
use plylang::token::{Token, TokenKind};
use plylang::{is_lower, is_upper, mode_from_path, parse_recovering};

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
            let is_decl = is_decl_ident(tokens, idx, name);
            Some((name.clone(), is_decl, token.span))
        }
        TokenKind::Sym(name) => {
            if is_directive_token(tokens, idx) {
                return None;
            }
            let short = name.split('/').last().unwrap_or(name).to_string();
            // `.x =` / `.Mod/x =` is a write (reference), while `.x :` and `.m ( ... )` are declarations.
            let is_write = matches!(tokens.get(idx + 1).map(|t| &t.kind), Some(TokenKind::Eq));
            Some((short, !is_write, token.span))
        }
        TokenKind::Field(name) | TokenKind::FieldSet(name) => Some((name.clone(), false, token.span)),
        _ => None,
    }
}

fn is_decl_ident(tokens: &[Token], idx: usize, name: &str) -> bool {
    let Some(prev_idx) = idx.checked_sub(1) else {
        return false;
    };
    let prev = &tokens[prev_idx];
    match &prev.kind {
        TokenKind::Sym(dir)
            if matches!(
                dir.as_str(),
                "def" | "val" | "var" | "data" | "newtype" | "alias" | "class" | "foreign"
            ) && is_directive_token(tokens, prev_idx) =>
        {
            true
        }
        TokenKind::Tail(dir)
            if matches!(
                dir.as_str(),
                "def"
                    | "val"
                    | "var"
                    | "data"
                    | "newtype"
                    | "opaque"
                    | "alias"
                    | "class"
                    | "foreign"
            ) && is_directive_token(tokens, prev_idx) =>
        {
            true
        }
        TokenKind::Pipe if is_upper(name) => true,
        TokenKind::FatArrow if is_upper(name) => {
            // `.class Super a => Eq a ... ;` or `..class Super a => Eq a ... ;`
            tokens[..idx]
                .iter()
                .rev()
                .take_while(|t| !matches!(t.kind, TokenKind::Semi))
                .any(|t| matches!(&t.kind, TokenKind::Sym(s) | TokenKind::Tail(s) if s == "class"))
        }
        _ => false,
    }
}

fn in_parens(tokens: &[Token], idx: usize) -> bool {
    let mut depth = 0u32;
    for tok in &tokens[..idx] {
        match tok.kind {
            TokenKind::LParen => depth += 1,
            TokenKind::RParen => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    depth > 0
}

fn is_directive_token(tokens: &[Token], idx: usize) -> bool {
    let next = tokens.get(idx + 1).map(|t| &t.kind);
    if matches!(next, Some(TokenKind::Colon | TokenKind::Eq | TokenKind::LParen)) {
        return false;
    }
    let at_top_start = idx == 0
        || matches!(
            tokens.get(idx - 1).map(|t| &t.kind),
            Some(TokenKind::Semi | TokenKind::Doc(_))
        );
    match &tokens[idx].kind {
        TokenKind::Tail(name) => {
            if in_parens(tokens, idx) {
                return false;
            }
            let top_ok = at_top_start || (tokens[idx].line_start && tokens[idx].col == 0);
            if !top_ok {
                return false;
            }
            match name.as_str() {
                "use" => matches!(next, Some(TokenKind::String(_))),
                "def" => {
                    matches!(next, Some(TokenKind::Ident(_)))
                        && matches!(tokens.get(idx + 2).map(|t| &t.kind), Some(TokenKind::LParen))
                }
                "val" | "var" => matches!(next, Some(TokenKind::Ident(n)) if is_lower(n)),
                "foreign" => matches!(next, Some(TokenKind::Ident(_))),
                "data" | "newtype" | "opaque" | "alias" | "class" => {
                    matches!(next, Some(TokenKind::Ident(n)) if is_upper(n))
                }
                _ => false,
            }
        }
        TokenKind::Sym(name) => match name.as_str() {
            "language" => at_top_start && matches!(next, Some(TokenKind::Number(_))),
            "use" | "test" | "example" => at_top_start && matches!(next, Some(TokenKind::String(_))),
            "def" => {
                matches!(next, Some(TokenKind::Ident(_)))
                    && matches!(tokens.get(idx + 2).map(|t| &t.kind), Some(TokenKind::LParen))
            }
            "val" | "var" => {
                at_top_start && matches!(next, Some(TokenKind::Ident(n)) if is_lower(n))
            }
            "foreign" => at_top_start && matches!(next, Some(TokenKind::Ident(_))),
            "data" | "newtype" | "alias" => {
                matches!(next, Some(TokenKind::Ident(n)) if is_upper(n))
            }
            "class" | "impl" => {
                at_top_start && matches!(next, Some(TokenKind::Ident(n)) if is_upper(n))
            }
            "run" => at_top_start,
            _ => false,
        },
        _ => false,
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

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::references_in_document;

    fn pos(source: &str, offset: usize) -> (u32, u32) {
        let line = source[..offset].bytes().filter(|&b| b == b'\n').count() as u32;
        let start = source[..offset].rfind('\n').map(|i| i + 1).unwrap_or(0);
        let col = source[start..offset].encode_utf16().count() as u32;
        (line, col)
    }

    #[test]
    fn finds_module_and_scoped_local_references_in_v3() {
        let source = "\
.def greet ( Int -- Int )
  .x :
  x
;

.def other ( Int -- Int )
  .x :
  x greet
;

.test \"smoke\" < 1n > 1n greet ;
";
        let greet_use = source.find("x greet").unwrap() + 2;
        let (line, col) = pos(source, greet_use);
        let with_decl = references_in_document(source, Path::new("M.ply"), line, col, true);
        let without_decl = references_in_document(source, Path::new("M.ply"), line, col, false);
        assert_eq!(with_decl.len(), 3);
        assert_eq!(without_decl.len(), 2);

        let local_x = source.find("  x\n").unwrap() + 2;
        let (line, col) = pos(source, local_x);
        let local_refs = references_in_document(source, Path::new("M.ply"), line, col, true);
        assert_eq!(local_refs.len(), 2);
    }

    #[test]
    fn handles_slash_qualified_var_writes_and_skips_directives() {
        let source = "\
.use \"State\" .S ;
.var count ( Num ) 0 ;

.def bump ( -- )
  1 .S/count =
  2 .count =
;
";
        let write = source.find(".S/count").unwrap();
        let (line, col) = pos(source, write);
        let refs = references_in_document(source, Path::new("M.ply"), line, col, false);
        assert_eq!(refs.len(), 2);
        let with_decl = references_in_document(source, Path::new("M.ply"), line, col, true);
        assert_eq!(with_decl.len(), 3);

        // Cursor on `.def` directive keyword returns no references.
        let dir = source.find(".def").unwrap();
        let (line, col) = pos(source, dir);
        assert!(references_in_document(source, Path::new("M.ply"), line, col, true).is_empty());
    }

    #[test]
    fn recognizes_public_and_opaque_declarations() {
        let source = "\
..opaque Box a | MkBox a ;
..data Maybe a | Just a | Nothing ;
..opaque Tag = Num ;
..alias Id = Tag ;
..var count ( Num ) 0 ;

..def greet ( Int -- Int )
  dup
;

.def useAll ( (Maybe Int) (Box Int) Id -- Int )
  drop drop drop count drop 1n greet
;
";
        let greet_use = source.find("1n greet").unwrap() + 3;
        let (line, col) = pos(source, greet_use);
        assert_eq!(
            references_in_document(source, Path::new("M.ply"), line, col, true).len(),
            2
        );
        assert_eq!(
            references_in_document(source, Path::new("M.ply"), line, col, false).len(),
            1
        );

        let box_use = source.find("(Box Int)").unwrap() + 1;
        let (line, col) = pos(source, box_use);
        assert_eq!(
            references_in_document(source, Path::new("M.ply"), line, col, true).len(),
            2
        );
        assert_eq!(
            references_in_document(source, Path::new("M.ply"), line, col, false).len(),
            1
        );

        let tag_use = source.find("= Tag").unwrap() + 2;
        let (line, col) = pos(source, tag_use);
        assert_eq!(
            references_in_document(source, Path::new("M.ply"), line, col, true).len(),
            2
        );
        assert_eq!(
            references_in_document(source, Path::new("M.ply"), line, col, false).len(),
            1
        );

        let count_use = source.find("count drop").unwrap();
        let (line, col) = pos(source, count_use);
        assert_eq!(
            references_in_document(source, Path::new("M.ply"), line, col, true).len(),
            2
        );
        assert_eq!(
            references_in_document(source, Path::new("M.ply"), line, col, false).len(),
            1
        );

        // Cursor on `..def` or `..opaque` directive returns no references.
        let pub_kw = source.find("..def greet").unwrap();
        let (line, col) = pos(source, pub_kw);
        assert!(references_in_document(source, Path::new("M.ply"), line, col, true).is_empty());

        let opaque_kw = source.find("..opaque Box").unwrap();
        let (line, col) = pos(source, opaque_kw);
        assert!(references_in_document(source, Path::new("M.ply"), line, col, true).is_empty());
    }
}
