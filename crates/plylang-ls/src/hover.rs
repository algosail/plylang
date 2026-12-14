//! Hover is markdown. A named `ply` block is the declared scheme. Prose from the `''`
//! lines above that declaration sits under it. This use is two lines in one block:
//! the stack before the word, then the stack after it. A field word has no scheme,
//! so that block is its whole hover. A gap shows only the stack. A `.test`/`.example`
//! shows that stack inside `< >` and its body.

use std::path::Path;

use plylang::ast::{
    method_doc, method_line, scheme_string, type_string, Ctor, Data, Def, Item, Module, Probe,
    Scheme, Stack, StackEffect, StackTail, Synonym, TermNode, Type, Var,
};
use plylang::load_surface;
use plylang::builtin;
use plylang::StackAt;
use plylang::lexer::tokenize;
use plylang::{is_upper, parse_recovering};
use plylang::mode_from_path;
use plylang::span::Span;
use plylang::surface::{self, Found};
use plylang::token::{Token, TokenKind};

pub struct Hover {
    pub span: Span,
    pub contents: String,
}

/// `line` and `character` are the 0-based UTF-16 position LSP sends.
#[cfg(test)]
pub fn hover(source: &str, path: &Path, line: u32, character: u32) -> Option<Hover> {
    let sites = plylang::stack_sites(path, source);
    hover_with_sites(source, path, line, character, &sites)
}

/// Hover using stack notes already computed for this text.
pub fn hover_with_sites(
    source: &str,
    path: &Path,
    line: u32,
    character: u32,
    sites: &[StackAt],
) -> Option<Hover> {
    let offset = offset_at(source, line, character);
    let tokens = tokenize(source).ok()?;
    let path_text = path.to_string_lossy();
    let (Some(module), _) = parse_recovering(source, mode_from_path(&path_text)) else {
        return None;
    };
    if let Some(token) = token_at(&tokens, offset) {
        let contents = match &token.kind {
            TokenKind::Ident(name) => {
                let (full, span) = qualified_span(&tokens, token, name);
                word_hover(path, &module, &full, span, &sites)
            }
            TokenKind::Sym(name) => {
                if is_directive_token(&tokens, token) {
                    None
                } else {
                    let span = sites
                        .iter()
                        .find(|site| site.span.start == token.span.start)
                        .map(|site| site.span)
                        .unwrap_or(token.span);
                    word_hover(path, &module, name, span, &sites)
                }
            }
            TokenKind::Field(name) if is_upper(name) => {
                let (full, span) = qualified_span(&tokens, token, name);
                word_hover(path, &module, &full, span, &sites)
            }
            TokenKind::Field(_) | TokenKind::FieldSet(_) => sites
                .iter()
                .find(|site| site.span == token.span)
                .map(context_only),
            _ => None,
        };
        if let Some(contents) = contents {
            return Some(Hover {
                span: token.span,
                contents,
            });
        }
    }
    let contents = gap_hover(source, &module, offset, &sites)?;
    Some(Hover {
        span: Span::new(offset as usize, offset as usize),
        contents,
    })
}

struct Declared {
    line: String,
    doc: String,
    examples: String,
}

fn word_hover(
    path: &Path,
    module: &Module,
    name: &str,
    span: Span,
    sites: &[StackAt],
) -> Option<String> {
    let declared = declared_line(path, module, name);
    let site = sites.iter().find(|site| site.span == span);
    match (declared, site) {
        (Some(declared), Some(site)) => Some(with_context(&declared, site)),
        (Some(declared), None) => Some(hover_text(
            &declared.line,
            &declared.doc,
            &declared.examples,
            None,
        )),
        (None, Some(site)) => Some(context_only(site)),
        (None, None) => None,
    }
}

fn with_context(declared: &Declared, site: &StackAt) -> String {
    let context = site.here.as_deref().or(Some(site.before.as_str()));
    hover_text(&declared.line, &declared.doc, &declared.examples, context)
}

fn hover_text(line: &str, doc: &str, examples: &str, here: Option<&str>) -> String {
    let mut parts = vec![fence(line)];
    if !doc.is_empty() {
        parts.push(doc.replace("```", "\\`\\`\\`"));
    }
    if !examples.is_empty() {
        parts.push(fence(examples));
    }
    if let Some(here) = here {
        parts.push(fence(here));
    }
    parts.join("\n\n")
}

fn fence(text: &str) -> String {
    format!("```ply\n{text}\n```")
}

fn context_only(site: &StackAt) -> String {
    match (&site.here, &site.after) {
        (Some(here), _) => blocks(&[here.clone()]),
        (None, Some(after)) => blocks(&[format!("{}\n{after}", site.before)]),
        (None, None) => blocks(&[site.before.clone()]),
    }
}

/// One highlighted block per fact. A blank line keeps the fences from merging.
fn blocks(parts: &[String]) -> String {
    parts
        .iter()
        .filter(|part| !part.is_empty())
        .map(|part| fence(part))
        .collect::<Vec<_>>()
        .join("\n\n")
}

fn declared_line(path: &Path, module: &Module, name: &str) -> Option<Declared> {
    local_scheme(module, name)
        .or_else(|| imported_scheme(path, module, name))
        .or_else(|| {
            builtin::word(name).map(|word| Declared {
                line: format!(".def {name} ( {} ) ;", word.scheme),
                doc: word.doc.to_string(),
                examples: String::new(),
            })
        })
}

fn gap_hover(source: &str, module: &Module, offset: u32, sites: &[StackAt]) -> Option<String> {
    if let Some(terms) = module.items.iter().find_map(|item| match item {
        Item::Exec(terms) if !terms.is_empty() => {
            let start = terms.first()?.span.start;
            let end = terms.last()?.span.end;
            (start <= offset && offset <= end).then_some(terms)
        }
        _ => None,
    }) {
        let first = terms.first()?.span;
        let last = terms.last()?.span;
        let window_start = line_start(source, first.start);
        let window_end = line_end(source, last.end.saturating_sub(1));
        if offset < window_start || offset > window_end {
            return None;
        }
        let exec_sites: Vec<&StackAt> = sites
            .iter()
            .filter(|site| first.start <= site.span.start && site.span.end <= last.end)
            .collect();
        let text = stack_at_gap(&exec_sites, offset)?;
        return Some(blocks(&[text]));
    }
    if let Some(def) = module.items.iter().find_map(|item| match item {
        Item::Def(def)
            if (!def.body.is_empty() || !def.clauses.is_empty())
                && def.span.start <= offset
                && offset <= def.span.end =>
        {
            Some(def)
        }
        _ => None,
    }) {
        let (window_start, window_end) = body_window(source, def)?;
        if offset < window_start || offset > window_end {
            return None;
        }
        let def_sites: Vec<&StackAt> = sites
            .iter()
            .filter(|site| def.span.start <= site.span.start && site.span.end <= def.span.end)
            .collect();
        let text = stack_at_gap(&def_sites, offset)?;
        return Some(blocks(&[text]));
    }
    let probe = module.items.iter().find_map(|item| match item {
        Item::Probe(probe) if covers(probe.span, offset) => Some(probe),
        _ => None,
    })?;
    let text = probe_gap(probe, offset, sites)?;
    Some(blocks(&[text]))
}

/// The picture and the program are separate windows. A nested array stays in
/// the picture, and a nested quotation stays in the program.
fn probe_gap(probe: &Probe, offset: u32, sites: &[StackAt]) -> Option<String> {
    let body_window = Span::new(probe.picture_span.end as usize, probe.span.end as usize);
    let window = if covers(probe.picture_span, offset) {
        probe.picture_span
    } else if covers(body_window, offset) {
        body_window
    } else {
        return None;
    };
    let window_sites: Vec<&StackAt> = sites
        .iter()
        .filter(|site| window.start <= site.span.start && site.span.end <= window.end)
        .collect();
    match stack_at_gap(&window_sites, offset) {
        Some(text) => Some(text),
        None if window_sites.is_empty() => Some(".".to_string()),
        None => None,
    }
}

fn covers(span: Span, offset: u32) -> bool {
    span.start <= offset && offset < span.end
}

fn body_window(source: &str, def: &Def) -> Option<(u32, u32)> {
    let (first, last) = if !def.clauses.is_empty() {
        (def.clauses.first()?.span, def.clauses.last()?.span)
    } else {
        (def.body.first()?.span, def.body.last()?.span)
    };
    Some((
        line_start(source, first.start),
        line_end(source, last.end.saturating_sub(1)),
    ))
}

fn stack_at_gap(sites: &[&StackAt], offset: u32) -> Option<String> {
    if let Some(leaf) = sites
        .iter()
        .copied()
        .find(|site| site.span.start <= offset && offset < site.span.end && is_leaf(site, sites))
    {
        return Some(leaf.before.clone());
    }
    let container = sites
        .iter()
        .copied()
        .filter(|site| site.span.start < offset && offset < site.span.end)
        .max_by_key(|site| site.span.start);
    let scope_start = container.map(|site| site.span.start).unwrap_or(0);
    let preceding = sites
        .iter()
        .copied()
        .filter(|site| site.span.start >= scope_start && site.span.end <= offset)
        .filter(|site| site.after.is_some())
        .max_by_key(|site| (site.span.end, site.span.start));
    if let Some(site) = preceding {
        return site.after.clone();
    }
    if let Some(container) = container {
        let first = sites
            .iter()
            .copied()
            .filter(|site| {
                site.span.start > container.span.start && site.span.end <= container.span.end
            })
            .min_by_key(|site| site.span.start)?;
        return Some(first.before.clone());
    }
    let first = sites.iter().copied().min_by_key(|site| site.span.start)?;
    if offset <= first.span.start {
        return Some(first.before.clone());
    }
    None
}

fn is_leaf(site: &StackAt, sites: &[&StackAt]) -> bool {
    !sites.iter().any(|other| {
        other.span != site.span
            && other.span.start >= site.span.start
            && other.span.end <= site.span.end
    })
}

fn line_start(source: &str, offset: u32) -> u32 {
    let offset = (offset as usize).min(source.len());
    source[..offset]
        .rfind('\n')
        .map(|index| index + 1)
        .unwrap_or(0) as u32
}

fn line_end(source: &str, offset: u32) -> u32 {
    let offset = (offset as usize).min(source.len());
    source[offset..]
        .find('\n')
        .map(|index| offset + index)
        .unwrap_or(source.len()) as u32
}

fn module_examples(module: Option<&Module>, name: &str) -> String {
    let Some(module) = module else {
        return String::new();
    };
    let probes = plylang::examples::examples_for(module, name);
    if probes.is_empty() {
        String::new()
    } else {
        plylang::examples::format_examples_block(&probes)
    }
}

fn module_method_examples(module: Option<&Module>, class_name: &str, method_name: &str) -> String {
    let Some(module) = module else {
        return String::new();
    };
    let probes = plylang::examples::examples_for_method(module, class_name, method_name);
    if probes.is_empty() {
        String::new()
    } else {
        plylang::examples::format_examples_block(&probes)
    }
}

fn local_scheme(module: &Module, name: &str) -> Option<Declared> {
    for item in &module.items {
        match item {
            Item::Def(def) if def.name == name => return Some(declared_def(def, Some(module))),
            Item::Var(var) if var.name == name => return Some(declared_var(var, Some(module))),
            Item::Exec(terms) => {
                for term in terms {
                    match &term.node {
                        TermNode::LocalDef(def) if def.name == name => {
                            return Some(declared_def(def, Some(module)));
                        }
                        TermNode::VarDecl {
                            name: vname,
                            ty: Some(ty),
                            mutable,
                            doc,
                            ..
                        } if vname == name => {
                            let dir = if *mutable { ".var" } else { ".val" };
                            return Some(Declared {
                                line: format!("{dir} {vname} ( {} ) ;", type_string(ty)),
                                doc: doc.clone(),
                                examples: module_examples(Some(module), vname),
                            });
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    synonym_or_ctor(module, name)
}

fn declared_var(var: &Var, module: Option<&Module>) -> Declared {
    let dir = if var.mutable { ".var" } else { ".val" };
    Declared {
        line: format!("{dir} {} ( {} ) ;", var.name, type_string(&var.ty)),
        doc: var.doc.clone(),
        examples: module_examples(module, &var.name),
    }
}

fn declared_def(def: &Def, module: Option<&Module>) -> Declared {
    let dir = if def.vis.is_foreign() {
        ".foreign"
    } else {
        ".def"
    };
    Declared {
        line: format!("{dir} {} ( {} ) ;", def.name, scheme_string(&def.scheme)),
        doc: def.doc.clone(),
        examples: module_examples(module, &def.name),
    }
}

fn imported_scheme(path: &Path, module: &Module, name: &str) -> Option<Declared> {
    for import in &module.imports {
        let Some(remote) = import.remote_of(name) else {
            continue;
        };
        let Some((file, provider)) = load_surface(path, &import.path) else {
            continue;
        };
        let mut load = |from: &Path, import_path: &str| load_surface(from, import_path);
        let Some((provider_file, found)) = surface::lookup(&provider, &file, remote, &mut load)
        else {
            continue;
        };
        let owned_provider = if provider_file == file {
            None
        } else {
            plylang::read_module(&provider_file)
        };
        let provider_mod = if provider_file == file {
            Some(&provider)
        } else {
            owned_provider.as_ref()
        };
        if let Some(declared) = declared_found(provider_mod, &found, remote) {
            return Some(declared);
        }
    }
    None
}

fn declared_found(module: Option<&Module>, found: &Found, name: &str) -> Option<Declared> {
    match found {
        Found::Def(def) if def.name == name => Some(declared_def(def, module)),
        Found::Var(var) if var.name == name => Some(declared_var(var, module)),
        Found::Data(data) => {
            for ctor in &data.ctors {
                if ctor.name == name {
                    return Some(Declared {
                        line: ctor_scheme(data, ctor),
                        doc: data.doc.clone(),
                        examples: module_examples(module, &data.name),
                    });
                }
            }
            if data.name == name {
                return Some(Declared {
                    line: data_type_line(data),
                    doc: data.doc.clone(),
                    examples: module_examples(module, &data.name),
                });
            }
            None
        }
        Found::Synonym(synonym) if synonym.name == name => Some(declared_synonym(synonym, module)),
        Found::Class(class) if class.name == name => Some(Declared {
            line: class_head_line(class),
            doc: class.doc.clone(),
            examples: module_examples(module, &class.name),
        }),
        Found::Class(class) => {
            class
                .methods
                .iter()
                .find(|method| method.name == name)
                .map(|method| Declared {
                    line: method_line(class, method),
                    doc: method_doc(class, method).to_string(),
                    examples: module_method_examples(module, &class.name, &method.name),
                })
        }
        Found::Def(_) | Found::Synonym(_) | Found::Var(_) => None,
    }
}

fn synonym_or_ctor(module: &Module, name: &str) -> Option<Declared> {
    for item in &module.items {
        if let Item::Data(data) = item {
            for ctor in &data.ctors {
                if ctor.name == name {
                    return Some(Declared {
                        line: ctor_scheme(data, ctor),
                        doc: data.doc.clone(),
                        examples: module_examples(Some(module), &data.name),
                    });
                }
            }
        }
    }
    for item in &module.items {
        if let Item::Data(data) = item {
            if data.name == name {
                return Some(Declared {
                    line: data_type_line(data),
                    doc: data.doc.clone(),
                    examples: module_examples(Some(module), &data.name),
                });
            }
        }
    }
    for item in &module.items {
        if let Item::Synonym(synonym) = item {
            if synonym.name == name {
                return Some(declared_synonym(synonym, Some(module)));
            }
        }
    }
    class_scheme(module, name)
}

fn data_type_line(data: &Data) -> String {
    let dir = if data.foreign {
        ".foreign"
    } else if data.newtype {
        ".newtype"
    } else {
        ".data"
    };
    if data.params.is_empty() {
        format!("{dir} {} ;", data.name)
    } else {
        format!("{dir} {} {} ;", data.name, data.params.join(" "))
    }
}

fn declared_synonym(synonym: &Synonym, module: Option<&Module>) -> Declared {
    Declared {
        line: synonym_line(synonym),
        doc: synonym.doc.clone(),
        examples: module_examples(module, &synonym.name),
    }
}

fn synonym_line(synonym: &Synonym) -> String {
    if synonym.params.is_empty() {
        format!(".alias {} = {} ;", synonym.name, type_string(&synonym.rhs))
    } else {
        format!(
            ".alias {} {} = {} ;",
            synonym.name,
            synonym.params.join(" "),
            type_string(&synonym.rhs)
        )
    }
}

fn class_head_line(class: &plylang::ast::Class) -> String {
    if class.params.is_empty() {
        format!(".class {} ;", class.name)
    } else {
        format!(".class {} {} ;", class.name, class.params.join(" "))
    }
}

fn class_scheme(module: &Module, name: &str) -> Option<Declared> {
    for item in &module.items {
        if let Item::Class(class) = item {
            if class.name == name {
                return Some(Declared {
                    line: class_head_line(class),
                    doc: class.doc.clone(),
                    examples: module_examples(Some(module), &class.name),
                });
            }
            if let Some(method) = class.methods.iter().find(|method| method.name == name) {
                return Some(Declared {
                    line: method_line(class, method),
                    doc: method_doc(class, method).to_string(),
                    examples: module_method_examples(Some(module), &class.name, &method.name),
                });
            }
        }
    }
    None
}

fn ctor_scheme(data: &Data, ctor: &Ctor) -> String {
    let result = if data.params.is_empty() {
        Type::Ctor(data.name.clone())
    } else {
        Type::App(
            Box::new(Type::Ctor(data.name.clone())),
            data.params
                .iter()
                .map(|param| Type::Var(param.clone()))
                .collect(),
        )
    };
    let scheme = Scheme {
        vars: Vec::new(),
        constraints: Vec::new(),
        effect: StackEffect {
            input: Stack {
                tail: StackTail::Implicit,
                items: ctor.field_tys(),
            },
            output: Stack {
                tail: StackTail::Implicit,
                items: vec![result],
            },
            effects: None,
        },
    };
    format!("{} : {}", ctor.name, scheme_string(&scheme))
}

/// `Bus/send` is one name. The cursor may sit on either identifier.
fn qualified_span(tokens: &[Token], token: &Token, name: &str) -> (String, Span) {
    let Some(index) = tokens.iter().position(|item| item.span == token.span) else {
        return (name.to_string(), token.span);
    };
    if index >= 2 {
        if let (TokenKind::Ident(left), TokenKind::Slash) =
            (&tokens[index - 2].kind, &tokens[index - 1].kind)
        {
            if is_upper(left) {
                let span = tokens[index - 2].span.merge(token.span);
                return (format!("{left}/{name}"), span);
            }
        }
    }
    if let Some(TokenKind::Slash) = tokens.get(index + 1).map(|item| &item.kind) {
        let right = match tokens.get(index + 2).map(|item| &item.kind) {
            Some(TokenKind::Ident(right)) => Some(right.as_str()),
            Some(TokenKind::Field(right)) if is_upper(right) => Some(right.as_str()),
            _ => None,
        };
        if let Some(right) = right {
            if is_upper(name) {
                let span = token.span.merge(tokens[index + 2].span);
                return (format!("{name}/{right}"), span);
            }
        }
    }
    (name.to_string(), token.span)
}

fn is_directive_token(tokens: &[Token], token: &Token) -> bool {
    let Some(idx) = tokens.iter().position(|t| t.span == token.span) else {
        return false;
    };
    is_directive_at(tokens, idx)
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

fn is_directive_at(tokens: &[Token], idx: usize) -> bool {
    let next = tokens.get(idx + 1).map(|t| &t.kind);
    if matches!(next, Some(TokenKind::Colon | TokenKind::Eq | TokenKind::LParen)) {
        return false;
    }
    match &tokens[idx].kind {
        TokenKind::Tail(name) => {
            if in_parens(tokens, idx) {
                return false;
            }
            match name.as_str() {
                "use" => matches!(next, Some(TokenKind::String(_))),
                "def" => {
                    matches!(next, Some(TokenKind::Ident(_)))
                        && matches!(tokens.get(idx + 2).map(|t| &t.kind), Some(TokenKind::LParen))
                }
                "val" | "var" | "foreign" => matches!(next, Some(TokenKind::Ident(_))),
                "data" | "newtype" | "opaque" | "alias" | "class" => {
                    matches!(next, Some(TokenKind::Ident(n)) if is_upper(n))
                }
                _ => false,
            }
        }
        TokenKind::Sym(name) => match name.as_str() {
            "language" => matches!(next, Some(TokenKind::Number(_))),
            "use" | "test" | "example" => matches!(next, Some(TokenKind::String(_))),
            "def" => {
                matches!(next, Some(TokenKind::Ident(_)))
                    && matches!(tokens.get(idx + 2).map(|t| &t.kind), Some(TokenKind::LParen))
            }
            "val" | "var" | "foreign" => matches!(next, Some(TokenKind::Ident(_))),
            "data" | "newtype" | "alias" | "class" | "impl" => {
                matches!(next, Some(TokenKind::Ident(n)) if is_upper(n))
            }
            "run" => {
                idx == 0
                    || matches!(
                        tokens.get(idx - 1).map(|t| &t.kind),
                        Some(TokenKind::Semi | TokenKind::Doc(_))
                    )
            }
            _ => false,
        },
        _ => false,
    }
}

fn token_at(tokens: &[Token], offset: u32) -> Option<&Token> {
    tokens.iter().find(|token| {
        matches!(
            token.kind,
            TokenKind::Ident(_) | TokenKind::Sym(_) | TokenKind::Field(_) | TokenKind::FieldSet(_)
        ) && token.span.start <= offset
            && offset < token.span.end
    })
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::hover;
    use plylang::buffer_notes;

    #[test]
    fn hovers_a_class_method_with_its_constraint() {
        let source = ".class Eq a .eq ( a a -- Bool ) ;\n\n.def eqInt ( Int Int -- Bool ) drop drop true ;\n\n.impl Eq Int .eq eqInt ;\n\n.def useEq ( Int Int -- Bool ) eq ;\n";
        let declared = hover(source, Path::new("M.ply"), 0, source.find(".eq (").unwrap() as u32).unwrap();
        assert_eq!(declared.contents, "```ply\n.eq ( Eq a => a a -- Bool )\n```");
        let use_at = at_offset(source, source.rfind("eq ;").unwrap());
        let used = hover(source, Path::new("M.ply"), use_at.0, use_at.1).unwrap();
        assert_eq!(
            used.contents,
            "```ply\n.eq ( Eq a => a a -- Bool )\n```\n\n```ply\nInt Int\nBool\n```"
        );
    }

    #[test]
    fn hovers_a_class_doc_on_the_name_and_the_method() {
        let source = "'' Equality.\n.class Eq a .eq ( a a -- Bool ) ;\n\n.def eqInt ( Int Int -- Bool ) drop drop true ;\n\n.impl Eq Int .eq eqInt ;\n\n.def useEq ( Int Int -- Bool ) eq ;\n";
        let class_at = at(source, "Eq a");
        let class = hover(source, Path::new("M.ply"), class_at.0, class_at.1).unwrap();
        assert_eq!(class.contents, "```ply\n.class Eq a ;\n```\n\nEquality.");
        let method_at = at(source, ".eq (");
        let method = hover(source, Path::new("M.ply"), method_at.0, method_at.1).unwrap();
        assert_eq!(
            method.contents,
            "```ply\n.eq ( Eq a => a a -- Bool )\n```\n\nEquality."
        );
        let use_at = at_offset(source, source.rfind("eq ;").unwrap());
        let used = hover(source, Path::new("M.ply"), use_at.0, use_at.1).unwrap();
        assert_eq!(
            used.contents,
            "```ply\n.eq ( Eq a => a a -- Bool )\n```\n\nEquality.\n\n```ply\nInt Int\nBool\n```"
        );
    }

    #[test]
    fn hovers_a_method_doc_instead_of_the_class_text() {
        let source = "'' Equality.\n.class Eq a\n  '' Two values are the same.\n  ''\n  '' The top two.\n  .eq ( a a -- Bool )\n  .differ ( a a -- Bool )\n;\n\n.def eqInt ( Int Int -- Bool ) drop drop true ;\n\n.def differInt ( Int Int -- Bool ) drop drop false ;\n\n.impl Eq Int .eq eqInt .differ differInt ;\n\n.def useEq ( Int Int -- Bool ) eq ;\n";
        let eq_at = at(source, ".eq (");
        let eq = hover(source, Path::new("M.ply"), eq_at.0, eq_at.1).unwrap();
        assert_eq!(
            eq.contents,
            "```ply\n.eq ( Eq a => a a -- Bool )\n```\n\nTwo values are the same.\n\nThe top two."
        );
        let differ_at = at(source, ".differ (");
        let differ = hover(source, Path::new("M.ply"), differ_at.0, differ_at.1).unwrap();
        assert_eq!(
            differ.contents,
            "```ply\n.differ ( Eq a => a a -- Bool )\n```\n\nEquality."
        );
        let class_at = at(source, "Eq a");
        let class = hover(source, Path::new("M.ply"), class_at.0, class_at.1).unwrap();
        assert_eq!(class.contents, "```ply\n.class Eq a ;\n```\n\nEquality.");
        let use_at = at_offset(source, source.rfind("eq ;").unwrap());
        let used = hover(source, Path::new("M.ply"), use_at.0, use_at.1).unwrap();
        assert_eq!(
            used.contents,
            "```ply\n.eq ( Eq a => a a -- Bool )\n```\n\nTwo values are the same.\n\nThe top two.\n\n```ply\nInt Int\nBool\n```"
        );
    }

    #[test]
    fn hovers_a_type_synonym() {
        let source = ".data Person .name Str .age Num ;\n'' A person.\n.alias Human = Person ;\n\n.def older ( Human -- Human ) 37 >>age ;\n";
        let at = at(source, "Human --");
        let hovered = hover(source, Path::new("M.ply"), at.0, at.1).unwrap();
        assert_eq!(hovered.contents, "```ply\n.alias Human = Person ;\n```\n\nA person.");
    }

    #[test]
    fn hovers_a_constructor_from_its_data_declaration() {
        let source = ".data Maybe a | Nothing | Just a ;\n";
        let line = source.lines().next().unwrap();
        let nothing = hover(
            source,
            Path::new("M.ply"),
            0,
            line.find("Nothing").unwrap() as u32,
        )
        .unwrap();
        assert_eq!(nothing.contents, "```ply\nNothing : -- (Maybe a)\n```");
        let just = hover(
            source,
            Path::new("M.ply"),
            0,
            line.find("Just").unwrap() as u32,
        )
        .unwrap();
        assert_eq!(just.contents, "```ply\nJust : a -- (Maybe a)\n```");
    }

    #[test]
    fn hovers_the_instantiated_effect_and_the_stack_before_the_word() {
        let source = ".def double ( Int -- Int )\n  dup drop\n;\n";
        let dup = at(source, "dup");
        let hovered = hover(source, Path::new("M.ply"), dup.0, dup.1).unwrap();
        assert_eq!(
            hovered.contents,
            "```ply\n.def dup ( ..s a -- ..s a a ) ;\n```\n\nCopies the top value. On `x y` the result is `x y y`.\n\n```ply\nInt\nInt Int\n```"
        );
        let drop = at(source, "drop");
        let hovered = hover(source, Path::new("M.ply"), drop.0, drop.1).unwrap();
        assert_eq!(
            hovered.contents,
            "```ply\n.def drop ( ..s a -- ..s ) ;\n```\n\nDrops the top value. On `x y` the result is `x`.\n\n```ply\nInt Int\nInt\n```"
        );
        let name = at(source, "double");
        let hovered = hover(source, Path::new("M.ply"), name.0, name.1).unwrap();
        assert_eq!(hovered.contents, "```ply\n.def double ( Int -- Int ) ;\n```");
    }

    #[test]
    fn checks_words_below_a_failed_word() {
        let source = "\
.def broken ( Int -- Int )
  dup
;

.def later ( Int -- Int )
  dup drop
;

.def uses ( Int -- Int )
  broken
;

.def also ( Int -- Int )
  swap
;

.test \"kept\" <
  1n
>
  1n
;
";
        let notes = buffer_notes(Path::new("M.ply"), source);
        let messages: Vec<&str> = notes
            .errors
            .iter()
            .map(|error| error.message.as_str())
            .collect();
        assert_eq!(
            messages,
            ["type mismatch: expected .._, found Int", "stack underflow",],
            "{messages:?}"
        );
        let drop = source.rfind("drop").unwrap();
        let (line, character) = at_offset(source, drop);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert!(
            hovered.contents.contains("Int Int\nInt"),
            "{}",
            hovered.contents
        );
        let call = source.rfind("broken").unwrap();
        let (line, character) = at_offset(source, call);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert!(
            hovered.contents.contains("Int -- Int"),
            "{}",
            hovered.contents
        );
        let kept = source.rfind("1n").unwrap();
        assert_eq!(gap_at(source, kept + 2), "```ply\n. Int\n```");
    }

    #[test]
    fn shows_the_doc_between_the_declared_scheme_and_this_use() {
        let source = "'' Copy the top value.\n'' It becomes the new top.\n.def double ( Int -- Int ) dup drop ;\n\n.def useDouble ( Int -- Int ) double ;\n";
        let name = at(source, "double");
        let hovered = hover(source, Path::new("M.ply"), name.0, name.1).unwrap();
        assert_eq!(
            hovered.contents,
            "```ply\n.def double ( Int -- Int ) ;\n```\n\nCopy the top value.\nIt becomes the new top."
        );
        let call = source.rfind("double").unwrap();
        let (line, character) = at_offset(source, call);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(
            hovered.contents,
            "```ply\n.def double ( Int -- Int ) ;\n```\n\nCopy the top value.\nIt becomes the new top.\n\n```ply\nInt\nInt\n```"
        );
        let plain = "' not the doc\n.def id ( Int -- Int ) dup drop ;\n";
        let id = at(plain, "id");
        let hovered = hover(plain, Path::new("M.ply"), id.0, id.1).unwrap();
        assert_eq!(hovered.contents, "```ply\n.def id ( Int -- Int ) ;\n```");
        let detached = "'' gone\n\n.def id ( Int -- Int ) dup drop ;\n";
        let id = at(detached, "id");
        let hovered = hover(detached, Path::new("M.ply"), id.0, id.1).unwrap();
        assert_eq!(hovered.contents, "```ply\n.def id ( Int -- Int ) ;\n```");
        let data = "'' A value that may be missing.\n.data Maybe a | Nothing | Just a ;\n";
        let nothing = at(data, "Nothing");
        let hovered = hover(data, Path::new("M.ply"), nothing.0, nothing.1).unwrap();
        assert_eq!(
            hovered.contents,
            "```ply\nNothing : -- (Maybe a)\n```\n\nA value that may be missing."
        );
    }

    #[test]
    fn hovers_a_foreign_type() {
        let source =
            "'' A listener list.\n.foreign Hub a ;\n\n.def keep ( ( Hub a ) -- ( Hub a ) ) .hub : hub ;\n";
        let declared = at(source, "Hub a");
        let hovered = hover(source, Path::new("M.ply"), declared.0, declared.1).unwrap();
        assert_eq!(
            hovered.contents,
            "```ply\n.foreign Hub a ;\n```\n\nA listener list."
        );
        let used = source.rfind("Hub").unwrap();
        let (line, character) = at_offset(source, used);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(
            hovered.contents,
            "```ply\n.foreign Hub a ;\n```\n\nA listener list."
        );
    }

    #[test]
    fn hovers_a_foreign_word() {
        let source = ".foreign read ( -- Str ) ;\n\n.def line ( -- Str ) read ;\n";
        let read = source.rfind("read").unwrap();
        let (line_no, character) = at_offset(source, read);
        let hovered = hover(source, Path::new("M.ply"), line_no, character).unwrap();
        assert_eq!(
            hovered.contents,
            "```ply\n.foreign read ( -- Str ) ;\n```\n\n```ply\n.\nStr\n```"
        );
    }

    #[test]
    fn hovers_the_stack_inside_a_clause() {
        let source = ".def fact ( Int -- Int )\n  0n -> drop 1n,\n  _ -> dup drop\n;\n";
        let before = at(source, "dup drop");
        let entry = hover(source, Path::new("M.ply"), before.0, before.1 - 1).unwrap();
        assert_eq!(entry.contents, "```ply\nInt\n```");
        let gap = hover(
            source,
            Path::new("M.ply"),
            before.0,
            before.1 + "dup".len() as u32,
        )
        .unwrap();
        assert_eq!(gap.contents, "```ply\nInt Int\n```");
    }

    #[test]
    fn hovers_a_pattern_name_as_its_type() {
        let source = ".data Maybe a | Nothing | Just a ;\n\n.def fact ( Int -- Int ) .n : n dup drop ;\n\n.def from ( ( Maybe Int ) -- Int ) Just -> Just>> .x : x, Nothing -> drop 0n ;\n\n.def choose ( Int Str -- Str ) .text : .n : text ;\n";
        let decl = source.find(".n : n").unwrap();
        let (line, character) = at_offset(source, decl);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(hovered.contents, "```ply\nInt\n.\n```");
        let used = decl + ".n : ".len();
        let (line, character) = at_offset(source, used);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(hovered.contents, "```ply\n.\nInt\n```");

        let unpack = source.find("Just>>").unwrap();
        let (line, character) = at_offset(source, unpack);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(
            hovered.contents,
            "```ply\nJust : a -- (Maybe a)\n```\n\n```ply\n(Maybe Int)\nInt\n```"
        );
        let inside = source.find(".x : x").unwrap();
        let (line, character) = at_offset(source, inside);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(hovered.contents, "```ply\nInt\n.\n```");
        let inside_use = inside + ".x : ".len();
        let (line, character) = at_offset(source, inside_use);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(hovered.contents, "```ply\n.\nInt\n```");

        let top = source.find(".text :").unwrap();
        let (line, character) = at_offset(source, top);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(hovered.contents, "```ply\nInt Str\nInt\n```");
        let deep = top + ".text : ".len();
        let (line, character) = at_offset(source, deep);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(hovered.contents, "```ply\nInt\n.\n```");
        let text_use = deep + ".n : ".len();
        let (line, character) = at_offset(source, text_use);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(hovered.contents, "```ply\n.\nStr\n```");
    }

    #[test]
    fn hovers_the_stack_in_a_check() {
        let source = "\
.def hold ( Int -- Int )
  dup drop
;

.test \"one\" <
  2n
>
  1n hold
;
";
        let picture = source.find("\n  2n").unwrap();
        assert_eq!(gap_at(source, picture + 1), "```ply\n.\n```");
        assert_eq!(
            gap_at(source, source.find("2n").unwrap() + 2),
            "```ply\n. Int\n```"
        );
        let program = source.find("1n hold").unwrap();
        assert_eq!(gap_at(source, program - 1), "```ply\n.\n```");
        assert_eq!(gap_at(source, program + 2), "```ply\n. Int\n```");
        assert_eq!(
            gap_at(source, program + "1n hold".len()),
            "```ply\n. Int\n```"
        );
        let (line, character) = at_offset(source, program + "1n ".len());
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(
            hovered.contents,
            "```ply\n.def hold ( Int -- Int ) ;\n```\n\n```ply\n. Int\n. Int\n```"
        );

        let nested = "\
.test \"called\" <
  1n
>
  1n [ dup drop ] call
;
";
        let dup = nested.rfind("dup").unwrap();
        let (line, character) = at_offset(nested, dup);
        let hovered = hover(nested, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(
            hovered.contents,
            "```ply\n.def dup ( ..s a -- ..s a a ) ;\n```\n\nCopies the top value. On `x y` the result is `x y y`.\n\n```ply\n. Int\n. Int Int\n```"
        );
        assert_eq!(gap_at(nested, dup + "dup".len()), "```ply\n. Int Int\n```");

        let empty = ".test \"empty\" <>\n;\n";
        assert_eq!(gap_at(empty, empty.find("<>").unwrap()), "```ply\n.\n```");
        assert_eq!(
            gap_at(empty, empty.find("<>\n").unwrap() + 2),
            "```ply\n.\n```"
        );

        let array = "\
.test \"rows\" <
  < 1n 2n >
>
  < 1n 2n >
;
";
        let inside = array.find("1n 2n").unwrap() + "1n".len();
        assert_eq!(gap_at(array, inside), "```ply\n. Int\n```");
        let after = array.find("1n 2n").unwrap() + "1n 2n".len();
        assert_eq!(gap_at(array, after), "```ply\n. Int Int\n```");
        let picture_end = array.find(">\n>").unwrap() + 1;
        assert_eq!(gap_at(array, picture_end), "```ply\n. (Array Int)\n```");
    }

    #[test]
    fn hovers_the_stack_in_the_gap() {
        let source = ".def double ( Int -- Int )\n  dup drop\n;\n";
        let between = at(source, "dup drop");
        let gap = hover(
            source,
            Path::new("M.ply"),
            between.0,
            between.1 + "dup".len() as u32,
        )
        .unwrap();
        assert_eq!(gap.contents, "```ply\nInt Int\n```");
        let indent = at(source, "dup");
        let before = hover(source, Path::new("M.ply"), indent.0, indent.1 - 1).unwrap();
        assert_eq!(before.contents, "```ply\nInt\n```");
    }

    #[test]
    fn a_quotation_under_if_shows_the_solved_stack() {
        let source = ".def fact ( Int -- Int )\n  true [ drop 1n ] [ dup drop ] if\n;\n";
        let dup = source.rfind("dup").unwrap();
        let (line, character) = at_offset(source, dup);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(
            hovered.contents,
            "```ply\n.def dup ( ..s a -- ..s a a ) ;\n```\n\nCopies the top value. On `x y` the result is `x y y`.\n\n```ply\nInt\nInt Int\n```"
        );
        let drop = at(source, "drop");
        let hovered = hover(source, Path::new("M.ply"), drop.0, drop.1).unwrap();
        assert_eq!(
            hovered.contents,
            "```ply\n.def drop ( ..s a -- ..s ) ;\n```\n\nDrops the top value. On `x y` the result is `x`.\n\n```ply\nInt\n.\n```"
        );
    }

    #[test]
    fn hides_an_open_tail_in_the_stack_note() {
        let source = "\
.data Box a .done ( ..s -- ..s a ) .run Num ;

.def see ( a. ( Box a ) -- ( -- a ) )
  done>>
;

.def kept ( ..s a -- ..s a )
  dup drop
;

.def pass ( a b. ( a -- b ) -- ( a -- b ) )
  dup drop
;
";
        let done = source.find("done>>").unwrap() + "done>>".len();
        let (line, character) = at_offset(source, done);
        let gap = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(gap.contents, "```ply\n(-- a)\n```");

        let kept = source.find("dup drop").unwrap() + "dup".len();
        let (line, character) = at_offset(source, kept);
        let gap = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(gap.contents, "```ply\n..s a a\n```");

        let fun = source.rfind("dup drop").unwrap() + "dup".len();
        let (line, character) = at_offset(source, fun);
        let gap = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(gap.contents, "```ply\n(a -- b) (a -- b)\n```");
    }

    #[test]
    fn keeps_a_nested_quotation_arrow_on_one_line() {
        let source = ".def around ( Int ( Int -- Int ) -- ( Int -- Int ) Int )\n  swap\n;\n";
        let swap = at(source, "swap");
        let hovered = hover(source, Path::new("M.ply"), swap.0, swap.1).unwrap();
        let inferred = hovered
            .contents
            .rsplit("\n\n")
            .next()
            .unwrap()
            .trim_start_matches("```ply\n")
            .trim_end_matches("\n```");
        let lines: Vec<&str> = inferred.split('\n').collect();
        assert_eq!(lines.len(), 2, "{inferred}");
        assert!(
            lines.iter().all(|line| line.matches("--").count() == 1),
            "{inferred}"
        );
    }

    #[test]
    fn hovers_a_synonym_by_name_on_the_stack() {
        let source = "\
.data Person .name Str .age Num ;
.alias Human = Person ;

.def older ( Human -- Human )
  37 >>age
;

.def usePerson ( Human -- Human )
  older
;

.data Inner .n Num .tag Num ;
.alias Wrapped = Inner ;

.data Outer .inner Wrapped .name Str ;

.def outer ( Outer -- Outer )
  dup drop
;

.def useOuter ( Outer -- Outer )
  outer
;

.data Pair a b .left a .right b ;

.def pair ( ( Pair Int Str ) -- ( Pair Int Str ) )
  dup drop
;

.alias Age = Int ;

.def widen ( Age -- Int )
  drop 0n
;

.def useAge ( Age -- Int )
  widen
;

.def plain ( Int -- Int )
  dup drop
;

.def usePlain ( Age -- Int )
  plain
;

.def read ( Outer -- Str )
  name>>
;

.def useRead ( Outer -- Str )
  read
;
";
        let older = source.rfind("older").unwrap();
        let (line, character) = at_offset(source, older);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(
            hovered.contents,
            "```ply\n.def older ( Human -- Human ) ;\n```\n\n```ply\nHuman\nHuman\n```"
        );
        let between = source.find("37 >>age").unwrap();
        let (line, character) = at_offset(source, between + "37".len());
        let gap = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(gap.contents, "```ply\nHuman Num\n```");

        let outer = source.rfind("outer").unwrap();
        let (line, character) = at_offset(source, outer);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert!(
            hovered.contents.ends_with("```ply\nOuter\nOuter\n```"),
            "{}",
            hovered.contents
        );

        let dup = source.find("( Pair Int Str ) )\n  dup").unwrap();
        let dup = dup + source[dup..].find("dup").unwrap();
        let (line, character) = at_offset(source, dup);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert!(
            hovered
                .contents
                .ends_with("```ply\n(Pair Int Str)\n(Pair Int Str) (Pair Int Str)\n```"),
            "{}",
            hovered.contents
        );

        let widen = source.rfind("widen").unwrap();
        let (line, character) = at_offset(source, widen);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert!(
            hovered.contents.ends_with("```ply\nAge\nInt\n```"),
            "{}",
            hovered.contents
        );

        let plain = source.rfind("plain").unwrap();
        let (line, character) = at_offset(source, plain);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert!(
            hovered.contents.ends_with("```ply\nInt\nInt\n```"),
            "{}",
            hovered.contents
        );

        let name = source.find("name>>").unwrap();
        let (line, character) = at_offset(source, name);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(hovered.contents, "```ply\nOuter\nStr\n```");
        let age = source.find(">>age").unwrap();
        let (line, character) = at_offset(source, age);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert_eq!(hovered.contents, "```ply\nHuman Num\nHuman\n```");

        let row = source.rfind("\n  read").unwrap() + 3;
        let (line, character) = at_offset(source, row);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert!(
            hovered.contents.ends_with("```ply\nOuter\nStr\n```"),
            "{}",
            hovered.contents
        );
    }

    fn gap_at(source: &str, offset: usize) -> String {
        let (line, character) = at_offset(source, offset);
        hover(source, Path::new("M.ply"), line, character)
            .unwrap_or_else(|| panic!("no hover at {offset}"))
            .contents
    }

    fn at(source: &str, needle: &str) -> (u32, u32) {
        at_offset(source, source.find(needle).unwrap())
    }

    fn at_offset(source: &str, offset: usize) -> (u32, u32) {
        let line = source[..offset]
            .bytes()
            .filter(|byte| *byte == b'\n')
            .count() as u32;
        let line_start = source[..offset]
            .rfind('\n')
            .map(|index| index + 1)
            .unwrap_or(0);
        let character = source[line_start..offset].encode_utf16().count() as u32;
        (line, character)
    }

    #[test]
    fn hovers_a_local_import_with_doc() {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "plylang-hover-local-{}-{nanos}",
            std::process::id()
        ));
        std::fs::create_dir_all(dir.join("src/Data")).unwrap();
        std::fs::write(
            dir.join("package.json"),
            r#"{
  "name": "app",
  "type": "module",
  "ply": { "source": "src", "out": "dist", "foreign": "foreign", "language": 3 },
  "exports": {
    "./Data/Num": { "ply": "./dist/Data/Num.d.ply", "import": "./dist/Data/Num.js" },
    "./App": { "ply": "./dist/App.d.ply", "import": "./dist/App.js" }
  }
}"#,
        )
        .unwrap();
        std::fs::write(
            dir.join("src/Data/Num.ply"),
            "'' Add two integers.\n..def add ( Int Int -- Int ) drop ;\n",
        )
        .unwrap();
        let app_source = ".use \"Data/Num\" add ;\n.use \"Data/Num\" .N ;\n\n..def twice ( Int -- Int )\n  dup add\n;\n\n.def qualified ( Int -- Int )\n  dup N/add\n;\n";
        let app_path = dir.join("src/App.ply");
        std::fs::write(&app_path, app_source).unwrap();
        let line = app_source.lines().nth(4).unwrap();
        let found = hover(app_source, &app_path, 4, line.find("add").unwrap() as u32).unwrap();
        assert_eq!(
            found.contents,
            "```ply\n.def add ( Int Int -- Int ) ;\n```\n\nAdd two integers.\n\n```ply\nInt Int\nInt\n```"
        );
        let qline = app_source.lines().nth(8).unwrap();
        let qfound = hover(app_source, &app_path, 8, qline.find("add").unwrap() as u32).unwrap();
        assert_eq!(
            qfound.contents,
            "```ply\n.def add ( Int Int -- Int ) ;\n```\n\nAdd two integers.\n\n```ply\nInt Int\nInt\n```"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn hovers_a_constructor_unpack() {
        let source = "'' Additive wrapper.\n.newtype Sum a = a ;\n\n.def unwrap ( ( Sum Num ) -- Num ) Sum>> ;\n";
        let unpack = at(source, "Sum>>");
        let hovered = hover(source, Path::new("M.ply"), unpack.0, unpack.1).unwrap();
        assert_eq!(
            hovered.contents,
            "```ply\nSum : a -- (Sum a)\n```\n\nAdditive wrapper.\n\n```ply\n(Sum Num)\nNum\n```"
        );
    }

    #[test]
    fn dup2_call_does_not_expand_quotation_tail_into_call_stack() {
        let source = ".def whileTest ( a ( a -- Bool ) ( a -- a ) -- a )\n  unrot dup2 call\n;\n";
        let dup2 = at(source, "dup2");
        let hovered_dup2 = hover(source, Path::new("M.ply"), dup2.0, dup2.1).unwrap();
        assert!(
            hovered_dup2
                .contents
                .contains("(a -- a) a (a -- Bool)\n(a -- a) a (a -- Bool) a (a -- Bool)"),
            "dup2 hover expanded quotation tail:\n{}",
            hovered_dup2.contents
        );

        let call = at(source, "call");
        let hovered_call = hover(source, Path::new("M.ply"), call.0, call.1).unwrap();
        assert!(
            hovered_call
                .contents
                .contains("(a -- a) a (a -- Bool) a (a -- Bool)\n(a -- a) a (a -- Bool) Bool"),
            "call hover expanded quotation tail:\n{}",
            hovered_call.contents
        );

        // `[ dup drop ]` keeps `(Int -- Int)` (must NOT collapse to `(--)`),
        // while `[ ] call` shows `(--)`.
        let quote_id = ".def q ( Str Int -- Str Int )\n  [ dup drop ] call\n;\n";
        let qcall = at(quote_id, "call");
        let hovered_qcall = hover(quote_id, Path::new("M.ply"), qcall.0, qcall.1).unwrap();
        assert!(
            hovered_qcall
                .contents
                .contains("Str Int (Int -- Int)\nStr Int"),
            "expected (Int -- Int) on call of [ dup drop ], got:\n{}",
            hovered_qcall.contents
        );

        let empty_q = ".def e ( Str Int -- Str Int )\n  [ ] call\n;\n";
        let ecall = at(empty_q, "call");
        let hovered_ecall = hover(empty_q, Path::new("M.ply"), ecall.0, ecall.1).unwrap();
        assert!(
            hovered_ecall.contents.contains("Str Int (--)\nStr Int"),
            "expected (--) on call of [ ], got:\n{}",
            hovered_ecall.contents
        );
    }

    #[test]
    fn hovers_solved_stacks_inside_mismatched_if_branches() {
        let source = concat!(
            ".def whileTest ( a ( a -- Bool ) ( a -- a ) -- a )\n",
            "  unrot dup2 call\n",
            "  [ unrot ]\n",
            "  [ swap [ drop2 ] dip ] if\n",
            ";\n",
        );
        let branch1_unrot = source.rfind("unrot").unwrap();
        let (line, character) = at_offset(source, branch1_unrot);
        let hovered_unrot = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert!(
            hovered_unrot
                .contents
                .contains("(a -- a) a (a -- Bool)\n(a -- Bool) (a -- a) a"),
            "expected solved stack on branch 1 unrot, got:\n{}",
            hovered_unrot.contents
        );

        let dip_at = source.rfind("dip").unwrap();
        let (line, character) = at_offset(source, dip_at);
        let hovered_dip = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert!(
            hovered_dip
                .contents
                .contains("(a -- a) (a -- Bool) a ((a -- a) (a -- Bool) --)\na"),
            "expected solved stack on branch 2 dip, got:\n{}",
            hovered_dip.contents
        );

        let drop2_at = source.rfind("drop2").unwrap();
        let (line, character) = at_offset(source, drop2_at);
        let hovered_drop2 = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert!(
            hovered_drop2
                .contents
                .contains("(a -- a) (a -- Bool)\n."),
            "expected solved stack on branch 2 drop2, got:\n{}",
            hovered_drop2.contents
        );

        // Hovering directly on the failing `if` still shows the stack right before `if`.
        let if_at = source.rfind("if").unwrap();
        let (line, character) = at_offset(source, if_at);
        let hovered_if = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert!(
            hovered_if.contents.contains("(a -- a) a (a -- Bool) Bool"),
            "expected before-stack on failing `if`, got:\n{}",
            hovered_if.contents
        );
    }

    #[test]
    fn hovers_inside_partial_match_and_after_broken_local_word() {
        // 1. Non-exhaustive match (only `Just` arm written so far): hover still works inside `Just`.
        let partial_match = concat!(
            ".data Maybe a | Just a | Nothing ;\n",
            ".def fromMaybe ( ( Maybe a ) a -- a )\n",
            "  Just _ -> drop Just>>\n",
            ";\n",
        );
        let unpack_at = partial_match.rfind("Just>>").unwrap();
        let (line, character) = at_offset(partial_match, unpack_at);
        let hovered = hover(partial_match, Path::new("M.ply"), line, character).unwrap();
        assert!(
            hovered.contents.contains("(Maybe a)\na"),
            "expected hover inside non-exhaustive match arm, got:\n{}",
            hovered.contents
        );

        // 2. Broken local `.def helper` does not stop checking/hovering the rest of the enclosing word.
        let broken_local = concat!(
            ".def outer ( Int -- Int )\n",
            "  .def helper ( Int -- Int ) dup ;\n",
            "  dup drop\n",
            ";\n",
        );
        let drop_at = broken_local.rfind("drop").unwrap();
        let (line, character) = at_offset(broken_local, drop_at);
        let hovered = hover(broken_local, Path::new("M.ply"), line, character).unwrap();
        assert!(
            hovered.contents.contains("Int Int\nInt"),
            "expected hover after broken local def, got:\n{}",
            hovered.contents
        );
    }

    #[test]
    fn hovers_example_probes_for_words_and_class_methods() {
        let source = concat!(
            "'' Doubles a number.\n",
            "..def double ( Int -- Int ) dup ;\n",
            ".example \"one\" < 2n 2n > 2n double ;\n",
            ".test \"hidden\" < 0n 0n > 0n double ;\n",
            ".def useDouble ( Int -- Int ) double ;\n",
        );
        let use_at = source.rfind("double").unwrap();
        let (line, character) = at_offset(source, use_at);
        let hovered = hover(source, Path::new("M.ply"), line, character).unwrap();
        assert!(
            hovered.contents.contains("```ply\n2n double  ' => 2n 2n\n```"),
            "expected .example in hover, got:\n{}",
            hovered.contents
        );
        assert!(
            !hovered.contents.contains("0n double"),
            "plain .test must not appear in hover:\n{}",
            hovered.contents
        );
    }
}

fn offset_at(source: &str, line: u32, character: u32) -> u32 {
    plylang::byte_offset(source, line, character)
}
