//! Text of a generated `.d.ply` interface (Ply v3).

use crate::ast::{
    push_doc, scheme_string, type_string, Data, Def, Instance, Item, MethodBind, MethodImpl,
    Module, TermNode, Type, Var,
};
use crate::LANGUAGE_VERSION;

pub(super) fn interface_text(
    module: &Module,
    var_types: &[(String, String)],
    synth_sigs: &[(String, String)],
) -> String {
    let list = module.exports.list();
    let is_pub = |name: &str| list.is_some_and(|l| l.has(name));
    let mut out = format!(".language {LANGUAGE_VERSION} ;\n");
    for import in &module.imports {
        out.push('\n');
        out.push_str(&import.to_string());
        out.push('\n');
    }
    let mut emitted_vars = std::collections::HashSet::new();
    for item in &module.items {
        if !interface_keeps(module, item) {
            continue;
        }
        match item {
            Item::Def(def) => {
                out.push('\n');
                push_interface_def(&mut out, def, is_pub(&def.name));
            }
            Item::Var(var) => {
                if emitted_vars.insert(var.name.clone()) {
                    out.push('\n');
                    push_interface_var(&mut out, var, is_pub(&var.name));
                }
            }
            Item::Exec(terms) => {
                for term in terms {
                    match &term.node {
                        TermNode::LocalDef(def) if crate::surface::js_exports_def(module, def) => {
                            out.push('\n');
                            push_interface_def(&mut out, def, is_pub(&def.name));
                        }
                        TermNode::VarDecl {
                            name,
                            ty,
                            mutable,
                            doc,
                            ..
                        } if is_pub(name) => {
                            if emitted_vars.insert(name.clone()) {
                                let ty_str = ty.as_ref().map(type_string).or_else(|| {
                                    var_types
                                        .iter()
                                        .find(|(n, _)| n == name)
                                        .map(|(_, t)| t.clone())
                                });
                                if let Some(ty_str) = ty_str {
                                    out.push('\n');
                                    push_doc(&mut out, doc);
                                    let dir = if *mutable { "..var" } else { "..val" };
                                    out.push_str(&format!("{dir} {name} ( {ty_str} ) ;\n"));
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            Item::Data(data) => {
                out.push('\n');
                out.push_str(&interface_data(module, data));
                out.push('\n');
            }
            Item::Synonym(synonym) => {
                out.push('\n');
                push_doc(&mut out, &synonym.doc);
                let mut bare = synonym.clone();
                bare.doc.clear();
                let text = bare.to_string();
                if is_pub(&synonym.name) {
                    out.push('.');
                }
                out.push_str(&text);
                out.push('\n');
            }
            Item::Class(class) => {
                out.push('\n');
                push_doc(&mut out, &class.doc);
                let mut bare = class.clone();
                bare.doc.clear();
                let text = bare.to_string();
                if is_pub(&class.name) || class.methods.iter().any(|m| is_pub(&m.name)) {
                    out.push('.');
                }
                out.push_str(&text);
                out.push('\n');
            }
            Item::Instance(instance) => {
                push_interface_instance(&mut out, instance, synth_sigs);
            }
            Item::Probe(probe) => {
                out.push('\n');
                out.push_str(&probe.to_string());
                out.push('\n');
            }
        }
    }
    out
}

fn interface_keeps(module: &Module, item: &Item) -> bool {
    let has = |name: &str| module.exports.list().is_some_and(|list| list.has(name));
    match item {
        Item::Data(data) => {
            has(&data.name) || (!data.opaque && data.ctors.iter().any(|ctor| has(&ctor.name)))
        }
        Item::Synonym(synonym) => has(&synonym.name),
        Item::Def(def) => crate::surface::js_exports_def(module, def),
        Item::Var(var) => has(&var.name),
        Item::Exec(terms) => terms.iter().any(|term| match &term.node {
            TermNode::VarDecl { name, .. } => has(name),
            TermNode::LocalDef(def) => crate::surface::js_exports_def(module, def),
            _ => false,
        }),
        Item::Class(class) => {
            has(&class.name) || class.methods.iter().any(|method| has(&method.name))
        }
        Item::Instance(instance) => !instance_mentions_unlisted(module, instance),
        Item::Probe(probe) => probe.example,
    }
}

/// Emit a public data/newtype/foreign type for `.d.ply`.
/// Opaque types omit their constructors while keeping `.pub .opaque`.
fn interface_data(module: &Module, data: &Data) -> String {
    let mut out = String::new();
    push_doc(&mut out, &data.doc);
    let mut kept = data.clone();
    kept.doc.clear();
    let Some(list) = module.exports.list() else {
        out.push_str(&kept.to_string());
        return out;
    };
    let is_pub = list.has(&data.name);
    if kept.foreign {
        if is_pub {
            out.push('.');
        }
        out.push_str(&kept.to_string());
        return out;
    }
    if kept.opaque {
        kept.ctors.clear();
        out.push_str(&kept.to_string());
        return out;
    }
    kept.ctors.retain(|ctor| list.has(&ctor.name));
    if kept.ctors.is_empty() && !data.ctors.is_empty() {
        kept.opaque = true;
        out.push_str(&kept.to_string());
        return out;
    }
    if is_pub {
        out.push('.');
    }
    out.push_str(&kept.to_string());
    out
}

fn instance_mentions_unlisted(module: &Module, instance: &Instance) -> bool {
    instance.args.iter().any(|ty| type_is_unlisted(module, ty))
        || instance.constraints.iter().any(|constraint| {
            local_class_unlisted(module, &constraint.class_name)
                || constraint.args.iter().any(|ty| type_is_unlisted(module, ty))
        })
}

fn local_class_unlisted(module: &Module, name: &str) -> bool {
    let local = module
        .items
        .iter()
        .any(|item| matches!(item, Item::Class(class) if class.name == name));
    local
        && match module.exports.list() {
            Some(list) => !list.has(name),
            None => true,
        }
}

fn type_is_unlisted(module: &Module, ty: &Type) -> bool {
    match ty {
        Type::Var(_) => false,
        Type::Ctor(name) => local_unlisted(module, name),
        Type::App(head, args) => {
            type_is_unlisted(module, head) || args.iter().any(|ty| type_is_unlisted(module, ty))
        }
        Type::Fun(effect) => effect
            .input
            .items
            .iter()
            .chain(&effect.output.items)
            .any(|ty| type_is_unlisted(module, ty)),
    }
}

fn local_unlisted(module: &Module, name: &str) -> bool {
    let local = module.items.iter().any(|item| match item {
        Item::Data(data) => data.name == name,
        Item::Synonym(synonym) => synonym.name == name,
        _ => false,
    });
    local
        && match module.exports.list() {
            Some(list) => !list.has(name),
            None => true,
        }
}

fn push_interface_def(out: &mut String, def: &Def, public: bool) {
    push_doc(out, &def.doc);
    if public {
        out.push('.');
    }
    if def.vis.is_foreign() {
        out.push_str(".foreign ");
    } else {
        out.push_str(".def ");
    }
    out.push_str(&def.name);
    out.push_str(" ( ");
    out.push_str(&scheme_string(&def.scheme));
    out.push_str(" ) ;\n");
}

fn push_interface_var(out: &mut String, var: &Var, public: bool) {
    push_doc(out, &var.doc);
    let dot = if public { ".." } else { "." };
    let dir = if var.mutable { "var" } else { "val" };
    out.push_str(&format!("{dot}{dir} {} ( {} ) ;\n", var.name, type_string(&var.ty)));
}

fn push_interface_instance(
    out: &mut String,
    instance: &Instance,
    synth_sigs: &[(String, String)],
) {
    let mut rewritten = instance.clone();
    for binding in &mut rewritten.methods {
        if matches!(binding.body, MethodImpl::Quote(_)) {
            let synth_name = crate::surface::inline_method_word(instance, &binding.name);
            if let Some((_, sig)) = synth_sigs.iter().find(|(n, _)| n == &synth_name) {
                out.push('\n');
                out.push_str(&format!(".def {synth_name} ( {sig} ) ;\n"));
            }
            *binding = MethodBind {
                name: binding.name.clone(),
                name_span: binding.name_span,
                body: MethodImpl::Word(synth_name),
            };
        }
    }
    out.push('\n');
    out.push_str(&rewritten.to_string());
    out.push('\n');
}

#[cfg(test)]
mod tests {
    use crate::parser::parse;
    use crate::paths::ParseMode;

    use super::interface_text;

    #[test]
    fn an_unexported_constructor_is_omitted_from_the_interface() {
        let hidden = parse("..opaque Box a | Mk a ;\n", ParseMode::Source).unwrap();
        let text = interface_text(&hidden, &[], &[]);
        assert!(text.contains("..opaque Box a ;"), "{text}");
        assert!(!text.contains("Mk"), "{text}");
        let shared = parse("..data Box a | Box a ;\n", ParseMode::Source).unwrap();
        let text = interface_text(&shared, &[], &[]);
        assert!(text.contains("..data Box a | Box a ;"), "{text}");
        let opaque_nt = parse("..opaque UserId = Str ;\n", ParseMode::Source).unwrap();
        let text = interface_text(&opaque_nt, &[], &[]);
        assert!(text.contains("..opaque UserId ;"), "{text}");
        assert!(!text.contains("Str"), "{text}");
    }
}
