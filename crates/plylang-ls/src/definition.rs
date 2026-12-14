//! Go to definition. `line` and `character` are the 0-based UTF-16 position LSP sends.
//! A builtin has no file. This buffer is the current module. Another module is the file on disk.

use std::path::{Path, PathBuf};

use plylang::ast::{Item, Module, Term, TermNode};
use plylang::{load_surface, provider_file, read_module};
use crate::complete::{is_import_path, name_space_at, NameSpace};
use plylang::lexer::tokenize;
use plylang::{is_lower, is_upper, parse_recovering};
use plylang::mode_from_path;
use plylang::span::{byte_offset, Span};
use plylang::surface::{self, Found};
use plylang::token::{Token, TokenKind};

pub struct Definition {
    pub path: PathBuf,
    pub span: Span,
}

#[derive(Clone, Copy)]
enum Target {
    Type,
    Value,
}

/// Where `name` under the cursor is declared. `None` when the name is a builtin or unknown.
pub fn definition(source: &str, path: &Path, line: u32, character: u32) -> Option<Definition> {
    let offset = byte_offset(source, line, character);
    let tokens = tokenize(source).ok()?;
    let path_text = path.to_string_lossy();
    let (Some(module), _) = parse_recovering(source, mode_from_path(&path_text)) else {
        return None;
    };
    let index = tokens.iter().position(|token| {
        token.span.start <= offset
            && offset < token.span.end
            && match &token.kind {
                TokenKind::Ident(_) | TokenKind::Sym(_) | TokenKind::String(_) => true,
                TokenKind::Field(name) => is_upper(name),
                _ => false,
            }
    })?;
    match &tokens[index].kind {
        TokenKind::String(import_path) => import_definition(path, import_path, &tokens, index),
        TokenKind::Ident(name) => {
            let name = qualified_name(&tokens, index, name);
            let space = name_space_at(&tokens, index);
            resolve(path, &module, offset, &name, space)
        }
        TokenKind::Sym(name) => {
            if is_directive_token(&tokens, index) {
                return None;
            }
            let space = name_space_at(&tokens, index);
            resolve(path, &module, offset, name, space)
        }
        TokenKind::Field(name) if is_upper(name) => {
            let name = qualified_name(&tokens, index, name);
            resolve(path, &module, offset, &name, NameSpace::Value)
        }
        _ => None,
    }
}

fn import_definition(
    path: &Path,
    import_path: &str,
    tokens: &[Token],
    index: usize,
) -> Option<Definition> {
    if !is_import_path(tokens, index) {
        return None;
    }
    let file = provider_file(path, import_path)?;
    let module = read_module(&file)?;
    Some(Definition {
        path: file,
        span: module_anchor(&module),
    })
}

/// First declaration in the provider. An instance has no name of its own.
fn module_anchor(module: &Module) -> Span {
    for item in &module.items {
        match item {
            Item::Data(data) => return data.name_span,
            Item::Synonym(synonym) => return synonym.name_span,
            Item::Def(def) => return def.name_span,
            Item::Var(var) => return var.name_span,
            Item::Exec(terms) => {
                for term in terms {
                    match &term.node {
                        TermNode::LocalDef(def) => return def.name_span,
                        TermNode::VarDecl { name_span, .. } => return *name_span,
                        _ => {}
                    }
                }
            }
            Item::Class(class) => return class.name_span,
            Item::Instance(instance) => return instance.span,
            Item::Probe(probe) => return probe.span,
        }
    }
    Span::new(0, 0)
}

fn resolve(
    path: &Path,
    module: &Module,
    offset: u32,
    name: &str,
    space: NameSpace,
) -> Option<Definition> {
    match space {
        NameSpace::Type | NameSpace::Class => {
            local_type(path, module, name).or_else(|| imported(path, module, name, Target::Type))
        }
        NameSpace::Value => local_value(path, module, offset, name)
            .or_else(|| imported(path, module, name, Target::Value))
            .or_else(|| local_type(path, module, name))
            .or_else(|| imported(path, module, name, Target::Type)),
        NameSpace::Either if is_upper(name) => local_type(path, module, name)
            .or_else(|| imported(path, module, name, Target::Type))
            .or_else(|| local_value(path, module, offset, name))
            .or_else(|| imported(path, module, name, Target::Value)),
        NameSpace::Either => local_value(path, module, offset, name)
            .or_else(|| imported(path, module, name, Target::Value))
            .or_else(|| local_type(path, module, name))
            .or_else(|| imported(path, module, name, Target::Type)),
    }
}

fn local_value(
    path: &Path,
    module: &Module,
    offset: u32,
    name: &str,
) -> Option<Definition> {
    local_binder(module, offset, name)
        .or_else(|| def_span(module, name))
        .or_else(|| var_span(module, name))
        .or_else(|| ctor_span(module, name))
        .or_else(|| method_span(module, name))
        .map(|span| here(path, span))
}

fn local_type(path: &Path, module: &Module, name: &str) -> Option<Definition> {
    data_span(module, name)
        .or_else(|| synonym_span(module, name))
        .or_else(|| class_span(module, name))
        .map(|span| here(path, span))
}

fn here(path: &Path, span: Span) -> Definition {
    Definition {
        path: path.to_path_buf(),
        span,
    }
}

fn imported(from: &Path, module: &Module, name: &str, target: Target) -> Option<Definition> {
    for import in &module.imports {
        let Some(file) = provider_file(from, &import.path) else {
            continue;
        };
        let Some(provider) = read_module(&file) else {
            continue;
        };
        let Some(remote) = import.remote_of(name) else {
            continue;
        };
        let mut load = |start: &Path, path: &str| load_surface(start, path);
        let Some((decl, found)) = surface::lookup(&provider, &file, remote, &mut load) else {
            continue;
        };
        if let Some(span) = found_span(&found, remote, target) {
            return Some(Definition { path: decl, span });
        }
    }
    None
}

fn qualified_name(tokens: &[Token], index: usize, name: &str) -> String {
    if index >= 2 {
        if let (TokenKind::Ident(left), TokenKind::Slash) =
            (&tokens[index - 2].kind, &tokens[index - 1].kind)
        {
            if is_upper(left) {
                return format!("{left}/{name}");
            }
        }
    }
    if let Some(TokenKind::Slash) = tokens.get(index + 1).map(|token| &token.kind) {
        let right = match tokens.get(index + 2).map(|token| &token.kind) {
            Some(TokenKind::Ident(right)) => Some(right.as_str()),
            Some(TokenKind::Field(right)) if is_upper(right) => Some(right.as_str()),
            _ => None,
        };
        if let Some(right) = right {
            if is_upper(name) {
                return format!("{name}/{right}");
            }
        }
    }
    name.to_string()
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

fn found_span(found: &Found, name: &str, target: Target) -> Option<Span> {
    match (found, target) {
        (Found::Def(def), Target::Value) if def.name == name => Some(def.name_span),
        (Found::Var(var), Target::Value) if var.name == name => Some(var.name_span),
        (Found::Data(data), Target::Type) if data.name == name => Some(data.name_span),
        (Found::Data(data), Target::Value) => data
            .ctors
            .iter()
            .find(|ctor| ctor.name == name)
            .map(|ctor| ctor.span),
        (Found::Synonym(synonym), Target::Type) if synonym.name == name => Some(synonym.name_span),
        (Found::Class(class), Target::Type) if class.name == name => Some(class.name_span),
        (Found::Class(class), Target::Value) => class
            .methods
            .iter()
            .find(|method| method.name == name)
            .map(|method| method.name_span),
        _ => None,
    }
}

fn def_span(module: &Module, name: &str) -> Option<Span> {
    for item in &module.items {
        match item {
            Item::Def(def) if def.name == name => return Some(def.name_span),
            Item::Exec(terms) => {
                for term in terms {
                    if let TermNode::LocalDef(def) = &term.node {
                        if def.name == name {
                            return Some(def.name_span);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn var_span(module: &Module, name: &str) -> Option<Span> {
    for item in &module.items {
        match item {
            Item::Var(var) if var.name == name => return Some(var.name_span),
            Item::Exec(terms) => {
                for term in terms {
                    if let TermNode::VarDecl {
                        name: vname,
                        name_span,
                        ..
                    } = &term.node
                    {
                        if vname == name {
                            return Some(*name_span);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn data_span(module: &Module, name: &str) -> Option<Span> {
    module.items.iter().find_map(|item| match item {
        Item::Data(data) if data.name == name => Some(data.name_span),
        _ => None,
    })
}

fn synonym_span(module: &Module, name: &str) -> Option<Span> {
    module.items.iter().find_map(|item| match item {
        Item::Synonym(synonym) if synonym.name == name => Some(synonym.name_span),
        _ => None,
    })
}

fn class_span(module: &Module, name: &str) -> Option<Span> {
    module.items.iter().find_map(|item| match item {
        Item::Class(class) if class.name == name => Some(class.name_span),
        _ => None,
    })
}

fn ctor_span(module: &Module, name: &str) -> Option<Span> {
    module.items.iter().find_map(|item| match item {
        Item::Data(data) => data
            .ctors
            .iter()
            .find(|ctor| ctor.name == name)
            .map(|ctor| ctor.span),
        _ => None,
    })
}

fn method_span(module: &Module, name: &str) -> Option<Span> {
    module.items.iter().find_map(|item| match item {
        Item::Class(class) => class
            .methods
            .iter()
            .find(|method| method.name == name)
            .map(|method| method.name_span),
        _ => None,
    })
}

/// A local declaration (`.x :`, `.f ::`) inside the cursor wins over outer definitions.
fn local_binder(module: &Module, offset: u32, name: &str) -> Option<Span> {
    if !is_lower(name) {
        return None;
    }
    for item in &module.items {
        match item {
            Item::Def(def) => {
                if def.span.start > offset || offset >= def.span.end {
                    continue;
                }
                if let Some(span) = binders_in(&def.body, offset, name) {
                    return Some(span);
                }
                for clause in &def.clauses {
                    if clause.span.start <= offset && offset < clause.span.end {
                        if let Some(span) = binders_in(&clause.body, offset, name) {
                            return Some(span);
                        }
                    }
                }
                for param in def.param_names.iter().flatten() {
                    if param.0 == name {
                        return Some(param.1);
                    }
                }
            }
            Item::Exec(terms) => {
                if let Some(span) = binders_in(terms, offset, name) {
                    return Some(span);
                }
            }
            _ => {}
        }
    }
    None
}

fn binders_in(terms: &[Term], offset: u32, name: &str) -> Option<Span> {
    for term in terms {
        if let Some(span) = binder_in(term, offset, name) {
            return Some(span);
        }
    }
    for term in terms {
        match &term.node {
            TermNode::VarDecl {
                name: vname,
                name_span,
                ..
            } if vname == name => return Some(*name_span),
            TermNode::LocalDef(def) if def.name == name => return Some(def.name_span),
            _ => {}
        }
    }
    None
}

fn binder_in(term: &Term, offset: u32, name: &str) -> Option<Span> {
    match &term.node {
        TermNode::Quote(inner) => {
            if term.span.start <= offset && offset < term.span.end {
                return binders_in(inner, offset, name);
            }
            None
        }
        TermNode::Match(clauses) => {
            if term.span.start <= offset && offset < term.span.end {
                for clause in clauses {
                    if clause.span.start <= offset && offset < clause.span.end {
                        if let Some(span) = binders_in(&clause.body, offset, name) {
                            return Some(span);
                        }
                    }
                }
            }
            None
        }
        TermNode::LocalDef(def) => {
            if def.span.start <= offset && offset < def.span.end {
                if let Some(span) = binders_in(&def.body, offset, name) {
                    return Some(span);
                }
                for clause in &def.clauses {
                    if clause.span.start <= offset && offset < clause.span.end {
                        if let Some(span) = binders_in(&clause.body, offset, name) {
                            return Some(span);
                        }
                    }
                }
                for param in def.param_names.iter().flatten() {
                    if param.0 == name {
                        return Some(param.1);
                    }
                }
            }
            None
        }
        TermNode::Array(inner) => binders_in(inner, offset, name),
        TermNode::RecordConstruct { fields, .. } | TermNode::RecordUpdate { fields } => {
            for field in fields {
                if let Some(span) = binders_in(&field.terms, offset, name) {
                    return Some(span);
                }
            }
            None
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::time::{SystemTime, UNIX_EPOCH};

    use super::definition;

    #[test]
    fn jumps_to_a_word() {
        let source = ".def double ( Int -- Int ) dup drop ;\n\n.def useDouble ( Int -- Int ) double ;\n";
        let declared = jump(source, at(source, "double"));
        let used = jump(source, at_offset(source, source.rfind("double").unwrap()));
        assert_eq!(declared.span, used.span);
        assert_eq!(declared.path, PathBuf::from("M.ply"));
        assert_eq!(slice(source, declared.span), "double");
        assert!(definition(
            source,
            Path::new("M.ply"),
            at(source, "dup").0,
            at(source, "dup").1
        )
        .is_none());
        assert!(definition(
            source,
            Path::new("M.ply"),
            at(source, "Int").0,
            at(source, "Int").1
        )
        .is_none());
    }

    #[test]
    fn jumps_to_a_constructor_in_a_check() {
        let source = ".data Box | Box Int ;\n\n.test \"made\" <\n  1n Box\n>\n  dup\n;\n";
        let type_name = jump(source, at(source, "Box |"));
        let ctor = jump(source, at_offset(source, source.find("| Box").unwrap() + 2));
        let used = jump(
            source,
            at_offset(source, source.find("1n Box").unwrap() + 3),
        );
        assert_eq!(slice(source, type_name.span), "Box");
        assert_eq!(ctor.span, used.span);
        assert_ne!(type_name.span, used.span);
        assert_eq!(slice(source, used.span), "Box");
    }

    #[test]
    fn jumps_to_a_constructor_from_unpack() {
        let source = ".newtype Sum a = a ;\n\n.def unwrap ( ( Sum Num ) -- Num ) Sum>> ;\n";
        let ctor = jump(source, at(source, "Sum a"));
        let unpack = jump(source, at(source, "Sum>>"));
        assert_eq!(ctor.span, unpack.span);
        assert_eq!(slice(source, unpack.span), "Sum");
    }

    #[test]
    fn splits_a_type_and_its_constructor() {
        let source = ".data Maybe a | Nothing | Just a ;\n\n.def none ( -- ( Maybe Int ) ) Nothing ;\n";
        let declared = jump(source, at(source, "Maybe a"));
        let scheme = jump(
            source,
            at_offset(source, source.find("( Maybe").unwrap() + 2),
        );
        assert_eq!(declared.span, scheme.span);
        assert_eq!(slice(source, scheme.span), "Maybe");
        let ctor = jump(source, at(source, "Nothing"));
        let used = jump(source, at_offset(source, source.rfind("Nothing").unwrap()));
        assert_eq!(ctor.span, used.span);
        assert_eq!(slice(source, used.span), "Nothing");
        assert_ne!(scheme.span, used.span);

        let source = ".data Box a | Box ;\n\n.def pass ( a. a -- ( Box a ) ) Box ;\n";
        let type_name = jump(source, at(source, "Box a"));
        let in_scheme = jump(source, at_offset(source, source.find("( Box").unwrap() + 2));
        let ctor = jump(source, at_offset(source, source.find("| Box").unwrap() + 2));
        let used = jump(source, at_offset(source, source.rfind("Box").unwrap()));
        assert_eq!(type_name.span, in_scheme.span);
        assert_eq!(slice(source, type_name.span), "Box");
        assert_eq!(ctor.span, used.span);
        assert_ne!(type_name.span, ctor.span);
    }

    #[test]
    fn jumps_to_a_foreign_type() {
        let source = ".foreign Hub a ;\n\n.def pass ( ( Hub a ) -- ( Hub a ) ) .hub : hub ;\n";
        let declared = jump(source, at(source, "Hub a"));
        let used = jump(source, at_offset(source, source.find("( Hub").unwrap() + 2));
        assert_eq!(declared.span, used.span);
        assert_eq!(slice(source, used.span), "Hub");
    }

    #[test]
    fn a_word_after_a_foreign_type_is_still_a_value() {
        let source = "\
.foreign Promise a ;

.def await ( a. ( Promise a ) -- a )
  drop
;

.def fork ( a. ( Promise a ) -- a )
  await
;
";
        let declared = jump(source, at(source, "await"));
        let used = jump(source, at_offset(source, source.rfind("await").unwrap()));
        assert_eq!(declared.span, used.span);
        assert_eq!(slice(source, used.span), "await");
        let fork = jump(source, at(source, "fork"));
        assert_eq!(slice(source, fork.span), "fork");
    }

    #[test]
    fn jumps_to_a_synonym() {
        let source = ".data Person .name Str .age Num ;\n.alias Human = Person ;\n\n.def older ( Human -- Human ) dup name>> ;\n";
        let declared = jump(source, at(source, "Human ="));
        let used = jump(source, at(source, "Human --"));
        assert_eq!(declared.span, used.span);
        assert_eq!(slice(source, used.span), "Human");
        let field = at(source, "name>>");
        assert!(definition(source, Path::new("M.ply"), field.0, field.1).is_none());
    }

    #[test]
    fn jumps_to_a_binder() {
        let source = ".def pass ( Int -- Int ) .n : n ;\n";
        let used = jump(source, at_offset(source, source.rfind('n').unwrap()));
        assert_eq!(used.span.start as usize, source.find(".n :").unwrap());
        assert_eq!(slice(source, used.span), ".n");

        let source = ".def pass ( Int Int -- Int ) [ .m : .n : m ] call ;\n";
        let used = jump(source, at_offset(source, source.rfind('m').unwrap()));
        assert_eq!(used.span.start as usize, source.find(".m :").unwrap());
        assert_eq!(slice(source, used.span), ".m");

        let source = ".def pass ( Int -- Int ) .n : n [ .n : n ] call ;\n";
        let used = jump(source, at_offset(source, source.rfind('n').unwrap()));
        assert_eq!(used.span.start as usize, source.rfind(".n :").unwrap());
        assert_ne!(used.span.start as usize, source.find(".n :").unwrap());

        let source = ".def pass ( Int -- Int ) 0n -> .n : n, _ -> .n : n ;\n";
        let used = jump(source, at_offset(source, source.rfind('n').unwrap()));
        assert_eq!(used.span.start as usize, source.rfind(".n :").unwrap());
        assert_ne!(used.span.start as usize, source.find(".n :").unwrap());
    }

    #[test]
    fn a_type_variable_stays_in_the_scheme() {
        let source = ".def a ( Int -- Int ) dup drop ;\n\n.def pass ( a. a -- a ) drop ;\n";
        let word = jump(source, at(source, "a ("));
        assert_eq!(slice(source, word.span), "a");
        assert_eq!(word.span.start as usize, 5);
        let scheme_at = source.find("( a. a -- a )").unwrap();
        let scheme = "( a. a -- a )";
        for (index, ch) in scheme.char_indices() {
            if ch == 'a' {
                let (line, character) = at_offset(source, scheme_at + index);
                assert!(definition(source, Path::new("M.ply"), line, character).is_none());
            }
        }
    }

    #[test]
    fn a_word_wins_over_a_method() {
        let source = ".class Eq a .eq ( a a -- Bool ) ;\n\n.def useEq ( Int Int -- Bool )\n  .def eq ( Int Int -- Bool ) drop drop true ;\n  eq\n;\n";
        let class = jump(source, at(source, "Eq a"));
        assert_eq!(slice(source, class.span), "Eq");
        let used = jump(source, at_offset(source, source.rfind("eq").unwrap()));
        assert_eq!(
            used.span.start as usize,
            source.find(".def eq").unwrap() + ".def ".len()
        );
        assert_ne!(used.span.start as usize, source.find(".eq ( a a").unwrap());
    }

    #[test]
    fn an_instance_binding_jumps_to_the_method() {
        let source = ".class Eq a .eq ( a a -- Bool ) ;\n\n.def eqInt ( Int Int -- Bool ) drop drop true ;\n\n.impl Eq Int .eq eqInt ;\n\n.def useEq ( Int Int -- Bool ) eq ;\n";
        let method = source.find(".eq (").unwrap();
        let used = jump(
            source,
            at_offset(source, source.rfind("eq ;").unwrap()),
        );
        let bound = jump(source, at(source, ".eq eqInt"));
        assert_eq!(used.span.start as usize, method);
        assert_eq!(bound.span.start as usize, method);
        let word = source.find("eqInt (").unwrap();
        let impl_use = jump(source, at_offset(source, source.rfind("eqInt").unwrap()));
        assert_eq!(impl_use.span.start as usize, word);
        assert_eq!(slice(source, impl_use.span), "eqInt");
    }

    #[test]
    fn an_import_jumps_to_the_provider() {
        let temp = Temp::new("goto");
        temp.write(
            "package.json",
            "{\n  \"ply\": { \"source\": \"src\", \"out\": \"dist\", \"language\": 3 }\n}\n",
        );
        let provider = "\
..foreign Hub a ;

..def add ( Int Int -- Int )
  drop
;

.def hidden ( Int -- Int )
  dup drop
;
";
        temp.write("src/Data/Num.ply", provider);
        let app = temp.0.join("src/App.ply");
        let source = ".use \"Data/Num\" add ;\n\n.def twice ( Int -- Int )\n  dup add\n;\n";
        let line = source.lines().nth(3).unwrap();
        let found = definition(&source, &app, 3, line.find("add").unwrap() as u32).unwrap();
        assert_eq!(found.path, temp.0.join("src/Data/Num.ply"));
        assert_eq!(slice(provider, found.span), "add");
        assert_ne!(found.span.start as usize, provider.find("hidden").unwrap());

        let path_at = at_offset(source, source.find("Data/Num").unwrap());
        let anchor = definition(&source, &app, path_at.0, path_at.1).unwrap();
        assert_eq!(anchor.path, found.path);
        assert_eq!(slice(provider, anchor.span), "Hub");

        let hub = ".use \"Data/Num\" Hub ;\n\n.def pass ( ( Hub a ) -- ( Hub a ) ) .hub : hub ;\n";
        let hub_at = at_offset(hub, hub.find("( Hub").unwrap() + 2);
        let hub_def = definition(&hub, &app, hub_at.0, hub_at.1).unwrap();
        assert_eq!(hub_def.path, found.path);
        assert_eq!(hub_def.span, anchor.span);

        let qualified = ".use \"Data/Num\" .N ;\n\n.def twice ( Int -- Int )\n  dup N/add\n;\n";
        let qline = qualified.lines().nth(3).unwrap();
        let qfound = definition(&qualified, &app, 3, qline.find("add").unwrap() as u32).unwrap();
        assert_eq!(qfound.path, found.path);
        assert_eq!(slice(provider, qfound.span), "add");

        let wildcard = ".use \"Data/Num\" * ;\n\n.def useAdd ( Int -- Int )\n  add\n;\n";
        let wild_found = definition(&wildcard, &app, 3, 2).unwrap();
        assert_eq!(wild_found.path, found.path);
        assert_eq!(slice(provider, wild_found.span), "add");

        let empty = ".use \"Data/Num\" ;\n\n.def useAdd ( Int -- Int )\n  add\n;\n";
        assert!(definition(&empty, &app, 3, 2).is_none());
    }

    #[test]
    fn a_public_import_jumps_to_the_declaring_file() {
        let temp = Temp::new("facade");
        temp.write(
            "package.json",
            "{\n  \"ply\": { \"source\": \"src\", \"out\": \"dist\", \"language\": 3 }\n}\n",
        );
        let lib = "\
'' A number.
..def answer ( -- Num )
  1
;

'' Equal numbers.
..def eqNum ( Num Num -- Bool )
  drop drop true
;

.class Eq a .eq ( a a -- Bool ) ;

.impl Eq Num .eq eqNum ;
";
        temp.write("src/Lib.ply", lib);
        temp.write("src/Door.ply", "..use \"Lib\" answer eqNum ;\n");
        let app = temp.0.join("src/App.ply");
        let source = ".use \"Door\" eqNum ;\n\n.def useEq ( Num Num -- Bool )\n  eqNum\n;\n";
        let found = definition(&source, &app, 3, 2).unwrap();
        assert_eq!(found.path, temp.0.join("src/Lib.ply"));
        assert_eq!(slice(lib, found.span), "eqNum");
        let answer = "..use \"Door\" answer ;\n\n.def useAnswer ( -- Num )\n  answer\n;\n";
        let found = definition(&answer, &app, 3, 2).unwrap();
        assert_eq!(found.path, temp.0.join("src/Lib.ply"));
        assert_eq!(slice(lib, found.span), "answer");
    }

    #[test]
    fn a_package_export_prefers_source() {
        let temp = Temp::new("vendor");
        let root = temp.0.join("node_modules/@algosail/nums");
        temp.write(
            "node_modules/@algosail/nums/package.json",
            "{\n  \"name\": \"@algosail/nums\",\n  \"ply\": { \"source\": \"src\", \"out\": \"dist\", \"language\": 3 },\n  \"exports\": { \"./Data/Num\": { \"ply\": \"./dist/Data/Num.d.ply\" } }\n}\n",
        );
        let source_text = "..def add ( Int Int -- Int ) drop ;\n";
        temp.write("node_modules/@algosail/nums/src/Data/Num.ply", source_text);
        let interface =
            ".language 3 ;\n\n'' From the interface.\n..def add ( Int Int -- Int ) ;\n";
        temp.write("node_modules/@algosail/nums/dist/Data/Num.d.ply", interface);
        let from = temp.0.join("App.ply");
        let source = ".use \"@algosail/nums/Data/Num\" add ;\n\n.def twice ( Int -- Int )\n  dup add\n;\n";
        let found = definition(&source, &from, 3, 6).unwrap();
        assert_eq!(found.path, root.join("src/Data/Num.ply"));
        assert_eq!(slice(source_text, found.span), "add");

        fs::remove_file(root.join("src/Data/Num.ply")).unwrap();
        let found = definition(&source, &from, 3, 6).unwrap();
        assert_eq!(found.path, root.join("dist/Data/Num.d.ply"));
        assert_eq!(slice(interface, found.span), "add");
    }

    fn jump(source: &str, at: (u32, u32)) -> super::Definition {
        definition(source, Path::new("M.ply"), at.0, at.1).unwrap()
    }

    fn slice(source: &str, span: plylang::span::Span) -> &str {
        &source[span.start as usize..span.end as usize]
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

    struct Temp(PathBuf);

    impl Temp {
        fn new(label: &str) -> Self {
            let nanos = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let path = std::env::temp_dir()
                .join(format!("plylang-{label}-{}-{nanos}", std::process::id()));
            fs::create_dir_all(&path).unwrap();
            Self(path)
        }

        fn write(&self, rel: &str, text: &str) {
            let path = self.0.join(rel);
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent).unwrap();
            }
            fs::write(path, text).unwrap();
        }
    }

    impl Drop for Temp {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
}
