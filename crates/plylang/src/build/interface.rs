//! Text of a generated `.d.ply` interface.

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
    if !module.has_exports() {
        return closed_interface(module, var_types, synth_sigs);
    }
    let list = module.exports.list();
    let mut out = format!("language {LANGUAGE_VERSION}\n");
    if let Some(list) = list {
        out.push('\n');
        out.push_str(&list.to_string());
        out.push('\n');
    }
    for import in &module.imports {
        out.push('\n');
        out.push_str(&import.to_string());
        out.push('\n');
    }
    let mut emitted_vars = std::collections::HashSet::new();
    for (item_index, item) in module.items.iter().enumerate() {
        if !interface_keeps(module, item) {
            continue;
        }
        match item {
            Item::Def(def) => {
                out.push('\n');
                push_interface_def(&mut out, def);
            }
            Item::Var(var) => {
                if emitted_vars.insert(var.name.clone()) {
                    out.push('\n');
                    push_interface_var(&mut out, var);
                }
            }
            Item::Exec(terms) => {
                for term in terms {
                    match &term.node {
                        TermNode::LocalDef(def) if crate::surface::js_exports_def(module, def) => {
                            out.push('\n');
                            push_interface_def(&mut out, def);
                        }
                        TermNode::VarDecl { name, ty, .. }
                            if list.is_some_and(|list| list.has(name)) =>
                        {
                            if emitted_vars.insert(name.clone()) {
                                let ty_str = ty.as_ref().map(type_string).or_else(|| {
                                    var_types
                                        .iter()
                                        .find(|(n, _)| n == name)
                                        .map(|(_, t)| t.clone())
                                });
                                if let Some(ty_str) = ty_str {
                                    out.push('\n');
                                    out.push_str(&format!(".{name} ( {ty_str} ) :\n"));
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
            Item::Instance(instance) => {
                push_interface_instance(&mut out, item_index, instance, synth_sigs);
            }
            other => {
                out.push('\n');
                out.push_str(&other.to_string());
                out.push('\n');
            }
        }
    }
    out
}

fn interface_keeps(module: &Module, item: &Item) -> bool {
    if !module.has_exports() {
        return true;
    }
    let has = |name: &str| module.exports.list().is_some_and(|list| list.has(name));
    match item {
        Item::Data(data) => has(&data.name) || data.ctors.iter().any(|ctor| has(&ctor.name)),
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

/// Constructors absent from `@` are not part of the interface.
/// A listed type with none of its constructors is still mentionable.
fn interface_data(module: &Module, data: &Data) -> String {
    let Some(list) = module.exports.list() else {
        return data.to_string();
    };
    if data.foreign {
        return data.to_string();
    }
    let mut kept = data.clone();
    kept.ctors.retain(|ctor| list.has(&ctor.name));
    if kept.ctors.is_empty() {
        kept.foreign = true;
        kept.newtype = false;
    }
    kept.to_string()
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

fn push_interface_def(out: &mut String, def: &Def) {
    push_doc(out, &def.doc);
    out.push('.');
    out.push_str(&def.name);
    out.push_str(" ( ");
    out.push_str(&scheme_string(&def.scheme));
    out.push_str(" ) ");
    if def.vis.is_foreign() {
        out.push_str("**\n");
    } else {
        out.push_str("::\n");
    }
}

fn push_interface_var(out: &mut String, var: &Var) {
    push_doc(out, &var.doc);
    out.push('.');
    out.push_str(&var.name);
    out.push_str(" ( ");
    out.push_str(&type_string(&var.ty));
    out.push_str(" ) :\n");
}

fn push_interface_instance(
    out: &mut String,
    item_index: usize,
    instance: &Instance,
    synth_sigs: &[(String, String)],
) {
    let mut rewritten = instance.clone();
    for binding in &mut rewritten.methods {
        if matches!(binding.body, MethodImpl::Quote(_)) {
            let synth_name = crate::surface::inline_method_word(item_index, &binding.name);
            if let Some((_, sig)) = synth_sigs.iter().find(|(n, _)| n == &synth_name) {
                out.push('\n');
                out.push_str(&format!(".{synth_name} ( {sig} ) ::\n"));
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

fn closed_interface(
    module: &Module,
    var_types: &[(String, String)],
    synth_sigs: &[(String, String)],
) -> String {
    let mut out = format!("language {LANGUAGE_VERSION}\n");
    for import in &module.imports {
        out.push_str(&import.to_string());
        out.push('\n');
    }
    let mut emitted_vars = std::collections::HashSet::new();
    for (item_index, item) in module.items.iter().enumerate() {
        match item {
            Item::Data(data) => {
                out.push('\n');
                out.push_str(&data.to_string());
                out.push('\n');
            }
            Item::Synonym(synonym) => {
                out.push('\n');
                out.push_str(&synonym.to_string());
                out.push('\n');
            }
            Item::Def(def) => {
                out.push('\n');
                push_interface_def(&mut out, def);
            }
            Item::Var(var) => {
                if emitted_vars.insert(var.name.clone()) {
                    out.push('\n');
                    push_interface_var(&mut out, var);
                }
            }
            Item::Exec(terms) => {
                for term in terms {
                    match &term.node {
                        TermNode::LocalDef(def) => {
                            out.push('\n');
                            push_interface_def(&mut out, def);
                        }
                        TermNode::VarDecl { name, ty, .. } => {
                            if emitted_vars.insert(name.clone()) {
                                let ty_str = ty.as_ref().map(type_string).or_else(|| {
                                    var_types
                                        .iter()
                                        .find(|(n, _)| n == name)
                                        .map(|(_, t)| t.clone())
                                });
                                if let Some(ty_str) = ty_str {
                                    out.push('\n');
                                    out.push_str(&format!(".{name} ( {ty_str} ) :\n"));
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            Item::Class(class) => {
                out.push('\n');
                out.push_str(&class.to_string());
                out.push('\n');
            }
            Item::Instance(instance) => {
                push_interface_instance(&mut out, item_index, instance, synth_sigs);
            }
            Item::Probe(probe) if probe.example => {
                out.push('\n');
                out.push_str(&probe.to_string());
                out.push('\n');
            }
            Item::Probe(_) => {}
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use crate::parser::parse;
    use crate::paths::ParseMode;

    use super::interface_text;

    #[test]
    fn an_unexported_constructor_is_omitted_from_the_interface() {
        let hidden = parse("( Box ) @\n.Box ( a. Mk a ) ;\n", ParseMode::Source).unwrap();
        let text = interface_text(&hidden, &[], &[]);
        assert!(text.contains(".Box ( a. ) *"), "{text}");
        assert!(!text.contains("Mk"), "{text}");
        let shared = parse("( Box ) @\n.Box ( a. Box a ) ;\n", ParseMode::Source).unwrap();
        let text = interface_text(&shared, &[], &[]);
        assert!(text.contains(".Box ( a. Box a ) ;"), "{text}");
        let one = parse(
            "( Maybe, Nothing ) @\n.Maybe ( a. Nothing | Just a ) ;\n",
            ParseMode::Source,
        )
        .unwrap();
        let text = interface_text(&one, &[], &[]);
        assert!(text.contains("Nothing"), "{text}");
        assert!(!text.contains("Just"), "{text}");
    }
}
