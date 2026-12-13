//! Executable documentation examples (`??` probes) attached to declarations.

use std::collections::HashMap;

use crate::ast::{term_string, Exports, Item, Module, Probe, Term, TermNode};

/// Map each declaration name in `module` to its attached `??` example probes.
///
/// Each `??` probe attaches to the nearest preceding public declaration when the
/// module has an export list (skipping private helpers such as foreign `**` bindings
/// and instances), or to the nearest preceding declaration when the module has no
/// export list.
pub fn collect_examples(module: &Module) -> HashMap<String, Vec<&Probe>> {
    let mut map: HashMap<String, Vec<&Probe>> = HashMap::new();
    let filter_public = module.has_exports();
    let listed = |name: &str| match &module.exports {
        Exports::List(list) => list.has(name),
        Exports::Closed => false,
    };

    let mut current: Option<String> = None;
    for item in &module.items {
        match item {
            Item::Data(data) => {
                let public = !filter_public
                    || listed(&data.name)
                    || data.ctors.iter().any(|c| listed(&c.name));
                if public {
                    current = Some(data.name.clone());
                }
            }
            Item::Synonym(syn) => {
                if !filter_public || listed(&syn.name) {
                    current = Some(syn.name.clone());
                }
            }
            Item::Class(class) => {
                let public = !filter_public
                    || listed(&class.name)
                    || class.methods.iter().any(|m| listed(&m.name));
                if public {
                    current = Some(class.name.clone());
                }
            }
            Item::Def(def) => {
                if !filter_public || listed(&def.name) {
                    current = Some(def.name.clone());
                }
            }
            Item::Var(var) => {
                if !filter_public || listed(&var.name) {
                    current = Some(var.name.clone());
                }
            }
            Item::Exec(terms) => {
                for term in terms {
                    match &term.node {
                        TermNode::LocalDef(def) => {
                            if !filter_public || listed(&def.name) {
                                current = Some(def.name.clone());
                            }
                        }
                        TermNode::VarDecl { name, .. } => {
                            if !filter_public || listed(name) {
                                current = Some(name.clone());
                            }
                        }
                        _ => {}
                    }
                }
            }
            Item::Instance(_) => {}
            Item::Probe(probe) if probe.example => {
                if let Some(target) = &current {
                    map.entry(target.clone()).or_default().push(probe);
                }
            }
            Item::Probe(_) => {}
        }
    }
    map
}

/// All `??` examples attached to declaration `name` in `module`.
pub fn examples_for<'a>(module: &'a Module, name: &str) -> Vec<&'a Probe> {
    collect_examples(module).remove(name).unwrap_or_default()
}

/// `??` examples for class `class_name`, narrowed to those mentioning `method_name`
/// when at least one does (falling back to all examples on `class_name`).
pub fn examples_for_method<'a>(
    module: &'a Module,
    class_name: &str,
    method_name: &str,
) -> Vec<&'a Probe> {
    let all = examples_for(module, class_name);
    let narrowed: Vec<&Probe> = all
        .iter()
        .copied()
        .filter(|probe| terms_mention(&probe.body, method_name))
        .collect();
    if narrowed.is_empty() {
        all
    } else {
        narrowed
    }
}

fn terms_mention(terms: &[Term], name: &str) -> bool {
    terms.iter().any(|term| match &term.node {
        TermNode::Word(word) => word == name,
        TermNode::Quote(inner) | TermNode::Array(inner) => terms_mention(inner, name),
        TermNode::RecordConstruct { ctor, fields, .. } => {
            ctor == name || fields.iter().any(|f| terms_mention(&f.terms, name))
        }
        TermNode::RecordUpdate { fields } => {
            fields.iter().any(|f| terms_mention(&f.terms, name))
        }
        TermNode::Match(clauses) => clauses.iter().any(|c| terms_mention(&c.body, name)),
        TermNode::LocalDef(def) => terms_mention(&def.body, name),
        _ => false,
    })
}

fn terms_inline(terms: &[Term]) -> String {
    terms
        .iter()
        .map(|term| term_string(term, 0))
        .collect::<Vec<_>>()
        .join(" ")
}

/// Format a single `??` probe as `expr  ' => expected`.
pub fn format_example(probe: &Probe) -> String {
    format_examples_block(&[probe])
}

/// Format one or more `??` probes into a single Ply code block, aligning `' =>`
/// across short single-line examples.
pub fn format_examples_block(probes: &[&Probe]) -> String {
    let rows: Vec<(String, String)> = probes
        .iter()
        .map(|probe| (terms_inline(&probe.body), terms_inline(&probe.picture)))
        .collect();

    let single_line = rows
        .iter()
        .all(|(body, want)| !body.contains('\n') && !want.contains('\n'));
    let max_body = rows.iter().map(|(body, _)| body.chars().count()).max().unwrap_or(0);
    let align = single_line && rows.len() > 1 && max_body <= 56;

    let mut lines = Vec::with_capacity(rows.len());
    for (body, want) in rows {
        let pad = if align {
            " ".repeat(max_body.saturating_sub(body.chars().count()) + 2)
        } else {
            "  ".to_string()
        };
        if body.contains('\n') {
            if want.is_empty() {
                lines.push(format!("{body}\n' =>"));
            } else {
                lines.push(format!("{body}\n' => {want}"));
            }
        } else if want.is_empty() {
            lines.push(format!("{body}{pad}' =>"));
        } else {
            lines.push(format!("{body}{pad}' => {want}"));
        }
    }
    lines.join("\n")
}
