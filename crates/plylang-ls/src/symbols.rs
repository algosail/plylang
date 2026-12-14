//! Document symbols (`textDocument/documentSymbol`) for editor outline and breadcrumbs.

use std::path::Path;

use plylang::ast::{
    scheme_string, type_string, Class, Data, Def, Instance, Item, Module, Probe, Synonym, Term,
    TermNode, Var,
};
use plylang::span::Span;
use plylang::{mode_from_path, parse_recovering, utf16_position};

/// LSP `SymbolKind` numeric codes (LSP 3.17).
const KIND_CLASS: u32 = 5;
const KIND_METHOD: u32 = 6;
const KIND_FIELD: u32 = 8;
const KIND_ENUM: u32 = 10;
const KIND_INTERFACE: u32 = 11;
const KIND_FUNCTION: u32 = 12;
const KIND_VARIABLE: u32 = 13;
const KIND_ENUM_MEMBER: u32 = 22;
const KIND_STRUCT: u32 = 23;
const KIND_EVENT: u32 = 24;
const KIND_TYPE_PARAM: u32 = 26;

pub fn document_symbols(source: &str, path: &Path) -> Vec<serde_json::Value> {
    let mode = mode_from_path(&path.to_string_lossy());
    let (Some(module), _) = parse_recovering(source, mode) else {
        return Vec::new();
    };
    module_symbols(source, &module)
}

fn module_symbols(source: &str, module: &Module) -> Vec<serde_json::Value> {
    let mut out = Vec::new();
    for item in &module.items {
        match item {
            Item::Data(data) => out.push(data_symbol(source, data)),
            Item::Synonym(syn) => out.push(synonym_symbol(source, syn)),
            Item::Class(class) => out.push(class_symbol(source, class)),
            Item::Instance(inst) => out.push(instance_symbol(source, inst)),
            Item::Def(def) => out.push(def_symbol(source, def)),
            Item::Var(var) => out.push(var_symbol(source, var)),
            Item::Exec(terms) => collect_exec_symbols(source, terms, &mut out),
            Item::Probe(probe) => out.push(probe_symbol(source, probe)),
        }
    }
    out
}

fn data_symbol(source: &str, data: &Data) -> serde_json::Value {
    let kind = if data.ctors.is_empty() {
        KIND_TYPE_PARAM
    } else if data.ctors.len() == 1 {
        KIND_STRUCT
    } else {
        KIND_ENUM
    };
    let detail = if data.foreign {
        "foreign type"
    } else if data.newtype {
        "newtype"
    } else {
        "data"
    };
    let children: Vec<serde_json::Value> = data
        .ctors
        .iter()
        .map(|ctor| {
            let field_children: Vec<serde_json::Value> = ctor
                .fields
                .iter()
                .filter_map(|field| {
                    let name = field.name.as_deref()?;
                    Some(symbol(
                        source,
                        name,
                        &type_string(&field.ty),
                        KIND_FIELD,
                        ctor.span,
                        ctor.span,
                        Vec::new(),
                    ))
                })
                .collect();
            symbol(
                source,
                &ctor.name,
                "",
                KIND_ENUM_MEMBER,
                ctor.span,
                ctor.span,
                field_children,
            )
        })
        .collect();
    let full_span = data
        .ctors
        .last()
        .map(|ctor| data.name_span.merge(ctor.span))
        .unwrap_or(data.name_span);
    symbol(
        source,
        &data.name,
        detail,
        kind,
        full_span,
        data.name_span,
        children,
    )
}

fn synonym_symbol(source: &str, syn: &Synonym) -> serde_json::Value {
    symbol(
        source,
        &syn.name,
        &type_string(&syn.rhs),
        KIND_TYPE_PARAM,
        syn.name_span,
        syn.name_span,
        Vec::new(),
    )
}

fn class_symbol(source: &str, class: &Class) -> serde_json::Value {
    let children = class
        .methods
        .iter()
        .map(|method| {
            symbol(
                source,
                &method.name,
                &scheme_string(&method.scheme),
                KIND_METHOD,
                method.name_span,
                method.name_span,
                Vec::new(),
            )
        })
        .collect();
    let full_span = class
        .methods
        .last()
        .map(|m| class.name_span.merge(m.name_span))
        .unwrap_or(class.name_span);
    symbol(
        source,
        &class.name,
        "class",
        KIND_INTERFACE,
        full_span,
        class.name_span,
        children,
    )
}

fn instance_symbol(source: &str, inst: &Instance) -> serde_json::Value {
    let classes = inst.class_names.join(", ");
    let args: Vec<String> = inst.args.iter().map(type_string).collect();
    let name = if args.is_empty() {
        classes
    } else {
        format!("{classes} {}", args.join(" "))
    };
    let children = inst
        .methods
        .iter()
        .map(|method| {
            symbol(
                source,
                &method.name,
                "",
                KIND_METHOD,
                method.name_span,
                method.name_span,
                Vec::new(),
            )
        })
        .collect();
    let detail = if inst.newtype {
        "newtype instance"
    } else {
        "instance"
    };
    symbol(
        source,
        &name,
        detail,
        KIND_CLASS,
        inst.span,
        inst.span,
        children,
    )
}

fn def_symbol(source: &str, def: &Def) -> serde_json::Value {
    let mut children = Vec::new();
    collect_exec_symbols(source, &def.body, &mut children);
    for clause in &def.clauses {
        collect_exec_symbols(source, &clause.body, &mut children);
    }
    symbol(
        source,
        &def.name,
        &scheme_string(&def.scheme),
        KIND_FUNCTION,
        def.span,
        def.name_span,
        children,
    )
}

fn var_symbol(source: &str, var: &Var) -> serde_json::Value {
    symbol(
        source,
        &var.name,
        &type_string(&var.ty),
        KIND_VARIABLE,
        var.span,
        var.name_span,
        Vec::new(),
    )
}

fn probe_symbol(source: &str, probe: &Probe) -> serde_json::Value {
    let detail = if probe.example { "example" } else { "test" };
    symbol(
        source,
        &format!("\"{}\"", probe.name),
        detail,
        KIND_EVENT,
        probe.span,
        probe.name_span,
        Vec::new(),
    )
}

fn collect_exec_symbols(source: &str, terms: &[Term], out: &mut Vec<serde_json::Value>) {
    for term in terms {
        match &term.node {
            TermNode::VarDecl {
                name,
                name_span,
                ty,
                ..
            } => {
                let detail = ty.as_ref().map(type_string).unwrap_or_default();
                out.push(symbol(
                    source,
                    name,
                    &detail,
                    KIND_VARIABLE,
                    term.span,
                    *name_span,
                    Vec::new(),
                ));
            }
            TermNode::LocalDef(def) => out.push(def_symbol(source, def)),
            TermNode::LocalData(data) => out.push(data_symbol(source, data)),
            TermNode::LocalSynonym(syn) => out.push(synonym_symbol(source, syn)),
            TermNode::Quote(inner) | TermNode::Array(inner) => {
                collect_exec_symbols(source, inner, out);
            }
            TermNode::RecordConstruct { fields, .. } | TermNode::RecordUpdate { fields } => {
                for field in fields {
                    collect_exec_symbols(source, &field.terms, out);
                }
            }
            TermNode::Match(clauses) => {
                for clause in clauses {
                    collect_exec_symbols(source, &clause.body, out);
                }
            }
            _ => {}
        }
    }
}

fn symbol(
    source: &str,
    name: &str,
    detail: &str,
    kind: u32,
    range: Span,
    selection: Span,
    children: Vec<serde_json::Value>,
) -> serde_json::Value {
    let sel = if selection.start >= range.start && selection.end <= range.end {
        selection
    } else {
        range
    };
    let mut val = serde_json::json!({
        "name": name,
        "kind": kind,
        "range": lsp_range(source, range),
        "selectionRange": lsp_range(source, sel),
    });
    if !detail.is_empty() {
        val["detail"] = serde_json::json!(detail);
    }
    if !children.is_empty() {
        val["children"] = serde_json::json!(children);
    }
    val
}

fn lsp_range(source: &str, span: Span) -> serde_json::Value {
    let (sl, sc) = utf16_position(source, span.start);
    let (el, ec) = utf16_position(source, span.end);
    serde_json::json!({
        "start": { "line": sl, "character": sc },
        "end": { "line": el, "character": ec },
    })
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::document_symbols;

    #[test]
    fn collects_all_ply_v3_declaration_symbols() {
        let source = "\
..data User .id Str .age Num ;
..data Maybe a | Just a | Nothing ;
..newtype Age = Num ;
..alias Human = User ;
..class Eq a .eq ( a a -- Bool ) ;
.impl Eq User .eq [ drop drop true ] ;
.foreign Element ;
.foreign eqNum ( Num Num -- Bool ) ;
.val answer ( Num ) 42 ;
.var counter ( Num ) 0 ;
..def inc ( Num -- Num ) 1 add ;
.test \"smoke\" < 1 > 1 ;
.example \"doc\" < 2 > 1 inc ;
";
        let syms = document_symbols(source, Path::new("M.ply"));
        let summary: Vec<(&str, &str)> = syms
            .iter()
            .map(|s| {
                (
                    s["name"].as_str().unwrap(),
                    s["detail"].as_str().unwrap_or(""),
                )
            })
            .collect();
        assert_eq!(
            summary,
            vec![
                ("User", "data"),
                ("Maybe", "data"),
                ("Age", "newtype"),
                ("Human", "User"),
                ("Eq", "class"),
                ("Eq User", "instance"),
                ("Element", "foreign type"),
                ("eqNum", "Num Num -- Bool"),
                ("answer", "Num"),
                ("counter", "Num"),
                ("inc", "Num -- Num"),
                ("\"smoke\"", "test"),
                ("\"doc\"", "example"),
            ]
        );
        // Verify record fields on User
        let user_ctors = syms[0]["children"].as_array().unwrap();
        assert_eq!(user_ctors[0]["name"], "User");
        let fields: Vec<&str> = user_ctors[0]["children"]
            .as_array()
            .unwrap()
            .iter()
            .map(|f| f["name"].as_str().unwrap())
            .collect();
        assert_eq!(fields, vec!["id", "age"]);
        // Verify sum constructors on Maybe
        let maybe_ctors: Vec<&str> = syms[1]["children"]
            .as_array()
            .unwrap()
            .iter()
            .map(|c| c["name"].as_str().unwrap())
            .collect();
        assert_eq!(maybe_ctors, vec!["Just", "Nothing"]);
        // Verify class methods on Eq
        let eq_methods: Vec<&str> = syms[4]["children"]
            .as_array()
            .unwrap()
            .iter()
            .map(|m| m["name"].as_str().unwrap())
            .collect();
        assert_eq!(eq_methods, vec!["eq"]);
    }
}
