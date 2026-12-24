//! Public surface of a module.
//!
//! A module publishes the names in its `@` list and nothing else.
//! An import brings those names into one file. Repeating one in the list
//! publishes it again. Instances are not names: every import carries them.
//! A word bound by `#` stays in the file that defines it unless that name is
//! also in the list. A file with no list publishes no names.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::ast::{
    scheme_string, type_string, Class, Data, Def, Exports, Instance, Item, MethodImpl, Module,
    Synonym, TermNode, Type, Var,
};

fn mangle_ident_part(out: &mut String, text: &str) {
    for ch in text.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
}

fn mangle_type_part(out: &mut String, ty: &Type) {
    match ty {
        Type::Var(name) | Type::Ctor(name) => mangle_ident_part(out, name),
        Type::App(head, args) => {
            mangle_type_part(out, head);
            for arg in args {
                out.push('_');
                mangle_type_part(out, arg);
            }
        }
        Type::Fun(_) => out.push_str("Fun"),
    }
}

/// Deterministic synthetic word name for an inline `[ ... ]` method body inside
/// a `#` instance, derived from its class and head types rather than item order.
pub(crate) fn inline_method_word(instance: &Instance, method: &str) -> String {
    let mut out = String::from("ply_inst");
    for class in &instance.class_names {
        out.push('_');
        mangle_ident_part(&mut out, class);
    }
    for arg in &instance.args {
        out.push('_');
        mangle_type_part(&mut out, arg);
    }
    out.push('_');
    mangle_ident_part(&mut out, method);
    out
}

#[derive(Clone)]
pub enum Found {
    Data(Data),
    Synonym(Synonym),
    Def(Def),
    Class(Class),
    Var(Var),
}

/// One exported symbol resolved in a single pass over the re-export graph.
/// `name` is the published spelling in the queried module (after any re-export rename/alias);
/// `origin_name` is the declaration's own name in its defining module.
#[derive(Clone)]
pub struct ExportedItem {
    pub name: String,
    pub origin_name: String,
    pub found: Option<Found>,
}

/// `true` when this file declares `name` as a type, constructor, synonym,
/// word, variable, class, or method. The `@` list is not consulted.
pub fn defines(module: &Module, name: &str) -> bool {
    module.items.iter().any(|item| match item {
        Item::Data(data) => data.name == name || data.ctors.iter().any(|ctor| ctor.name == name),
        Item::Synonym(synonym) => synonym.name == name,
        Item::Def(def) => def.name == name,
        Item::Var(var) => var.name == name,
        Item::Exec(terms) => terms.iter().any(|term| match &term.node {
            TermNode::VarDecl { name: v, .. } => v == name,
            TermNode::LocalDef(def) => def.name == name,
            _ => false,
        }),
        Item::Class(class) => {
            class.name == name || class.methods.iter().any(|method| method.name == name)
        }
        Item::Instance(_) | Item::Probe(_) => false,
    })
}

/// The generated JavaScript exports this word (in a package module).
pub(crate) fn js_exports_def(module: &Module, def: &Def) -> bool {
    match &module.exports {
        Exports::List(list) => list.has(&def.name) || local_instance_word(module, &def.name),
        Exports::Closed => local_instance_word(module, &def.name),
    }
}

fn local_instance_word(module: &Module, name: &str) -> bool {
    defines(module, name)
        && own_method_words(module).iter().any(|word| word == name)
        && module.top_defs().into_iter().any(|def| def.name == name)
}

/// Names this module itself publishes. Re-exports are not included.
pub fn own_public_names(module: &Module) -> Vec<String> {
    match &module.exports {
        Exports::List(list) => {
            let mut names = Vec::new();
            let mut seen = HashSet::new();
            for item in &list.names {
                if defines(module, &item.name) {
                    push(&mut names, &mut seen, item.name.clone());
                }
            }
            names
        }
        Exports::Closed => Vec::new(),
    }
}

/// Constructor words and word names this module publishes as JavaScript values.
pub(crate) fn own_public_values(module: &Module) -> Vec<String> {
    match &module.exports {
        Exports::List(list) => {
            let mut names = Vec::new();
            for item in &module.items {
                if let Item::Data(data) = item {
                    if !data.opaque {
                        for ctor in &data.ctors {
                            if list.has(&ctor.name) {
                                names.push(ctor.name.clone());
                            }
                        }
                    }
                }
            }
            for item in &module.items {
                match item {
                    Item::Def(def) if list.has(&def.name) => {
                        names.push(def.name.clone());
                    }
                    Item::Var(var) if list.has(&var.name) => {
                        names.push(var.name.clone());
                    }
                    Item::Exec(terms) => {
                        for term in terms {
                            match &term.node {
                                TermNode::VarDecl { name, .. } if list.has(name) => {
                                    names.push(name.clone());
                                }
                                TermNode::LocalDef(def) if list.has(&def.name) => {
                                    names.push(def.name.clone());
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
            names
        }
        Exports::Closed => Vec::new(),
    }
}

/// Words named by `#` lines whose head an importer can name.
/// A head kept off `@` stays in this file, and so does its method word.
pub(crate) fn own_method_words(module: &Module) -> Vec<String> {
    let mut names = Vec::new();
    let mut seen = HashSet::new();
    for item in &module.items {
        if let Item::Instance(instance) = item {
            if instance_head_is_hidden(module, instance) {
                continue;
            }
            for binding in &instance.methods {
                match &binding.body {
                    MethodImpl::Word(word) => push(&mut names, &mut seen, word.clone()),
                    MethodImpl::Quote(_) => {
                        push(
                            &mut names,
                            &mut seen,
                            inline_method_word(instance, &binding.name),
                        );
                    }
                }
            }
        }
    }
    names
}

/// The instance head or context names a type this file did not publish.
pub(crate) fn instance_head_is_hidden(module: &Module, instance: &Instance) -> bool {
    instance.args.iter().any(|ty| type_is_hidden(module, ty))
        || instance
            .constraints
            .iter()
            .any(|c| c.args.iter().any(|ty| type_is_hidden(module, ty)))
}

fn type_is_hidden(module: &Module, ty: &Type) -> bool {
    match ty {
        Type::Var(_) => false,
        Type::Ctor(name) => local_type_is_hidden(module, name),
        Type::App(head, args) => {
            type_is_hidden(module, head) || args.iter().any(|ty| type_is_hidden(module, ty))
        }
        Type::Fun(effect) => effect
            .input
            .items
            .iter()
            .chain(&effect.output.items)
            .any(|ty| type_is_hidden(module, ty)),
    }
}

fn local_type_is_hidden(module: &Module, name: &str) -> bool {
    let local = module.items.iter().any(|item| match item {
        Item::Data(data) => data.name == name,
        Item::Synonym(synonym) => synonym.name == name,
        _ => false,
    });
    let published = match &module.exports {
        Exports::List(list) => list.has(name),
        Exports::Closed => false,
    };
    local && !published
}

fn push(names: &mut Vec<String>, seen: &mut HashSet<String>, name: String) {
    if seen.insert(name.clone()) {
        names.push(name);
    }
}

type Load<'a> = dyn FnMut(&Path, &str) -> Option<(PathBuf, Module)> + 'a;
type LoadArc<'a> = dyn FnMut(&Path, &str) -> Option<(PathBuf, Arc<Module>)> + 'a;

/// Names on this module's `@` list.
pub fn public_names(module: &Module) -> Vec<String> {
    match &module.exports {
        Exports::List(list) => {
            let mut names = Vec::new();
            let mut seen = HashSet::new();
            for item in &list.names {
                push(&mut names, &mut seen, item.name.clone());
            }
            names
        }
        Exports::Closed => Vec::new(),
    }
}

/// All published items of `module`, including re-exports, collected in a single
/// traversal of the re-export graph (visiting each module at most once).
pub fn public_exports_deep(
    module: &Module,
    from: &Path,
    load: &mut LoadArc<'_>,
) -> Vec<ExportedItem> {
    let mut memo: HashMap<PathBuf, Vec<ExportedItem>> = HashMap::new();
    let mut stack: HashSet<PathBuf> = HashSet::new();
    collect_public_exports(module, from, load, &mut memo, &mut stack)
}

fn collect_public_exports(
    module: &Module,
    from: &Path,
    load: &mut LoadArc<'_>,
    memo: &mut HashMap<PathBuf, Vec<ExportedItem>>,
    stack: &mut HashSet<PathBuf>,
) -> Vec<ExportedItem> {
    let key = from.to_path_buf();
    if let Some(cached) = memo.get(&key) {
        return cached.clone();
    }
    if !stack.insert(key.clone()) {
        return Vec::new();
    }
    let own = own_found_map(module);
    let mut exports: Vec<ExportedItem> = Vec::new();
    let mut by_name: HashMap<String, usize> = HashMap::new();
    let mut unresolved: Vec<String> = Vec::new();
    if let Exports::List(list) = &module.exports {
        for item in &list.names {
            if by_name.contains_key(&item.name) {
                continue;
            }
            let found = own.get(&item.name).cloned();
            if found.is_none() {
                unresolved.push(item.name.clone());
            }
            let idx = exports.len();
            by_name.insert(item.name.clone(), idx);
            exports.push(ExportedItem {
                name: item.name.clone(),
                origin_name: item.name.clone(),
                found,
            });
        }
    }
    for import in &module.imports {
        if import.reexport {
            let Some((file, provider)) = load(from, &import.path) else {
                continue;
            };
            let dep_exports = collect_public_exports(&provider, &file, load, memo, stack);
            let dep_names: Vec<String> = dep_exports.iter().map(|item| item.name.clone()).collect();
            let dep_by_name: HashMap<&str, &ExportedItem> = dep_exports
                .iter()
                .map(|item| (item.name.as_str(), item))
                .collect();
            for (remote, exported) in import.bindings(&dep_names) {
                let Some(dep_item) = dep_by_name.get(remote.as_str()) else {
                    continue;
                };
                if let Some(&idx) = by_name.get(&exported) {
                    if exports[idx].found.is_none() && dep_item.found.is_some() {
                        exports[idx].origin_name = dep_item.origin_name.clone();
                        exports[idx].found = dep_item.found.clone();
                    }
                } else {
                    let idx = exports.len();
                    by_name.insert(exported.clone(), idx);
                    exports.push(ExportedItem {
                        name: exported,
                        origin_name: dep_item.origin_name.clone(),
                        found: dep_item.found.clone(),
                    });
                }
            }
        } else if !unresolved.is_empty() {
            let matching: Vec<(String, String)> = unresolved
                .iter()
                .filter_map(|name| {
                    let idx = *by_name.get(name)?;
                    if exports[idx].found.is_some() {
                        return None;
                    }
                    let remote = import.remote_of(name)?;
                    Some((name.clone(), remote.to_string()))
                })
                .collect();
            if matching.is_empty() {
                continue;
            }
            let Some((file, provider)) = load(from, &import.path) else {
                continue;
            };
            let dep_exports = collect_public_exports(&provider, &file, load, memo, stack);
            let dep_by_name: HashMap<&str, &ExportedItem> = dep_exports
                .iter()
                .map(|item| (item.name.as_str(), item))
                .collect();
            for (name, remote) in matching {
                if let Some(dep_item) = dep_by_name.get(remote.as_str()) {
                    if let Some(&idx) = by_name.get(&name) {
                        if exports[idx].found.is_none() && dep_item.found.is_some() {
                            exports[idx].origin_name = dep_item.origin_name.clone();
                            exports[idx].found = dep_item.found.clone();
                        }
                    }
                }
            }
        }
    }
    stack.remove(&key);
    memo.insert(key, exports.clone());
    exports
}

fn own_found_map(module: &Module) -> HashMap<String, Found> {
    let mut map = HashMap::new();
    let Exports::List(list) = &module.exports else {
        return map;
    };
    let listed: HashSet<&str> = list.names.iter().map(|n| n.name.as_str()).collect();
    for item in &module.items {
        match item {
            Item::Data(data) if listed.contains(data.name.as_str()) => {
                map.entry(data.name.clone())
                    .or_insert_with(|| Found::Data(data.clone()));
            }
            Item::Synonym(synonym) if listed.contains(synonym.name.as_str()) => {
                map.entry(synonym.name.clone())
                    .or_insert_with(|| Found::Synonym(synonym.clone()));
            }
            Item::Def(def) if listed.contains(def.name.as_str()) => {
                map.entry(def.name.clone())
                    .or_insert_with(|| Found::Def(def.clone()));
            }
            Item::Var(var) if listed.contains(var.name.as_str()) => {
                map.entry(var.name.clone())
                    .or_insert_with(|| Found::Var(var.clone()));
            }
            Item::Exec(terms) => {
                for term in terms {
                    match &term.node {
                        TermNode::LocalDef(def) if listed.contains(def.name.as_str()) => {
                            map.entry(def.name.clone())
                                .or_insert_with(|| Found::Def((**def).clone()));
                        }
                        TermNode::VarDecl {
                            name: vname,
                            name_span,
                            ty: Some(ty),
                            mutable,
                            doc,
                        } if listed.contains(vname.as_str()) => {
                            map.entry(vname.clone()).or_insert_with(|| {
                                Found::Var(Var {
                                    doc: doc.clone(),
                                    name: vname.clone(),
                                    name_span: *name_span,
                                    ty: ty.clone(),
                                    mutable: *mutable,
                                    span: term.span,
                                })
                            });
                        }
                        _ => {}
                    }
                }
            }
            Item::Class(class) if listed.contains(class.name.as_str()) => {
                map.entry(class.name.clone())
                    .or_insert_with(|| Found::Class(class.clone()));
            }
            _ => {}
        }
    }
    for item in &module.items {
        if let Item::Data(data) = item {
            if !data.opaque {
                for ctor in &data.ctors {
                    if listed.contains(ctor.name.as_str()) {
                        map.entry(ctor.name.clone())
                            .or_insert_with(|| Found::Data(data.clone()));
                    }
                }
            }
        }
        if let Item::Class(class) = item {
            for method in &class.methods {
                if listed.contains(method.name.as_str()) {
                    map.entry(method.name.clone())
                        .or_insert_with(|| Found::Class(class.clone()));
                }
            }
        }
    }
    map
}

/// All names published by this module, including names from `"Mod" @` and `"Mod" ( ... ) @` re-exports.
pub fn public_names_deep(module: &Module, from: &Path, load: &mut Load<'_>) -> Vec<String> {
    let mut names = Vec::new();
    let mut seen = HashSet::new();
    let mut stack = HashSet::new();
    collect_public_names(module, from, load, &mut names, &mut seen, &mut stack);
    names
}

fn collect_public_names(
    module: &Module,
    from: &Path,
    load: &mut Load<'_>,
    names: &mut Vec<String>,
    seen: &mut HashSet<String>,
    stack: &mut HashSet<String>,
) {
    let key = from.to_string_lossy().to_string();
    if !stack.insert(key.clone()) {
        return;
    }
    if let Exports::List(list) = &module.exports {
        for item in &list.names {
            push(names, seen, item.name.clone());
        }
    }
    for import in &module.imports {
        if !import.reexport {
            continue;
        }
        let Some((file, provider)) = load(from, &import.path) else {
            continue;
        };
        let mut dep_names = Vec::new();
        let mut dep_seen = HashSet::new();
        collect_public_names(&provider, &file, load, &mut dep_names, &mut dep_seen, stack);
        for (_, exported) in import.bindings(&dep_names) {
            push(names, seen, exported);
        }
    }
    stack.remove(&key);
}

/// The file that publishes `name`. An unlisted definition is not a result.
pub fn lookup(
    module: &Module,
    from: &Path,
    name: &str,
    load: &mut Load<'_>,
) -> Option<(PathBuf, Found)> {
    let mut stack = HashSet::new();
    lookup_in(module, from, name, load, &mut stack)
}

fn lookup_in(
    module: &Module,
    from: &Path,
    name: &str,
    load: &mut Load<'_>,
    stack: &mut HashSet<String>,
) -> Option<(PathBuf, Found)> {
    let key = from.to_string_lossy().to_string();
    if !stack.insert(key.clone()) {
        return None;
    }
    if let Some(found) = own_found(module, name) {
        stack.remove(&key);
        return Some((from.to_path_buf(), found));
    }
    let listed = may_reexport(module, name);
    for import in &module.imports {
        if !import.reexport && !listed {
            continue;
        }
        let Some(remote) = import.remote_of(name) else {
            continue;
        };
        let Some((file, provider)) = load(from, &import.path) else {
            continue;
        };
        if let Some(found) = lookup_in(&provider, &file, remote, load, stack) {
            stack.remove(&key);
            return Some(found);
        }
    }
    stack.remove(&key);
    None
}

fn may_reexport(module: &Module, name: &str) -> bool {
    match &module.exports {
        Exports::List(list) => list.has(name),
        Exports::Closed => false,
    }
}

fn own_found(module: &Module, name: &str) -> Option<Found> {
    let listed = |candidate: &str| match &module.exports {
        Exports::List(list) => list.has(candidate),
        Exports::Closed => false,
    };
    for item in &module.items {
        match item {
            Item::Data(data) if data.name == name && listed(&data.name) => {
                return Some(Found::Data(data.clone()));
            }
            Item::Synonym(synonym) if synonym.name == name && listed(&synonym.name) => {
                return Some(Found::Synonym(synonym.clone()));
            }
            Item::Def(def) if def.name == name && def_published(module, def) => {
                return Some(Found::Def(def.clone()));
            }
            Item::Var(var) if var.name == name && listed(&var.name) => {
                return Some(Found::Var(var.clone()));
            }
            Item::Exec(terms) => {
                for term in terms {
                    match &term.node {
                        TermNode::LocalDef(def)
                            if def.name == name && def_published(module, def) =>
                        {
                            return Some(Found::Def((**def).clone()));
                        }
                        TermNode::VarDecl {
                            name: vname,
                            name_span,
                            ty: Some(ty),
                            mutable,
                            doc,
                        } if vname == name && listed(vname) => {
                            return Some(Found::Var(Var {
                                doc: doc.clone(),
                                name: vname.clone(),
                                name_span: *name_span,
                                ty: ty.clone(),
                                mutable: *mutable,
                                span: term.span,
                            }));
                        }
                        _ => {}
                    }
                }
            }
            Item::Class(class) if class.name == name && listed(&class.name) => {
                return Some(Found::Class(class.clone()));
            }
            _ => {}
        }
    }
    for item in &module.items {
        if let Item::Data(data) = item {
            if !data.opaque && data.ctors.iter().any(|ctor| ctor.name == name) && listed(name) {
                return Some(Found::Data(data.clone()));
            }
        }
        if let Item::Class(class) = item {
            if class.methods.iter().any(|method| method.name == name) && listed(name) {
                return Some(Found::Class(class.clone()));
            }
        }
    }
    None
}

fn def_published(module: &Module, def: &Def) -> bool {
    match &module.exports {
        Exports::List(list) => list.has(&def.name),
        Exports::Closed => false,
    }
}

/// Names and schemes this file publishes. A body is not part of it.
/// A re-exported name is only the name: its scheme lives in the dependency.
pub(crate) fn surface_key(module: &Module) -> String {
    let names = public_names(module);
    let mut out = names.join(",");
    for import in &module.imports {
        if import.reexport {
            out.push('\n');
            out.push_str(&import.to_string());
        }
    }
    for name in &names {
        if let Some(detail) = published_detail(module, name) {
            out.push('\n');
            out.push_str(&detail);
        }
    }
    out
}

fn published_detail(module: &Module, name: &str) -> Option<String> {
    for item in &module.items {
        match item {
            Item::Def(def) if def.name == name => {
                return Some(format!("word {name} {}", scheme_string(&def.scheme)));
            }
            Item::Var(var) if var.name == name => {
                return Some(format!("var {name} {}", type_string(&var.ty)));
            }
            Item::Exec(terms) => {
                for term in terms {
                    match &term.node {
                        TermNode::LocalDef(def) if def.name == name => {
                            return Some(format!("word {name} {}", scheme_string(&def.scheme)));
                        }
                        TermNode::VarDecl {
                            name: vname,
                            ty: Some(ty),
                            ..
                        } if vname == name => {
                            return Some(format!("var {name} {}", type_string(ty)));
                        }
                        TermNode::VarDecl {
                            name: vname,
                            ty: None,
                            ..
                        } if vname == name => {
                            return Some(format!("var {name}"));
                        }
                        _ => {}
                    }
                }
            }
            Item::Data(data) if data.name == name => {
                return Some(data_line(data));
            }
            Item::Synonym(synonym) if synonym.name == name => {
                return Some(format!("synonym {name} {}", type_string(&synonym.rhs)));
            }
            Item::Class(class) if class.name == name => {
                return Some(class_line(class));
            }
            _ => {}
        }
    }
    for item in &module.items {
        if let Item::Data(data) = item {
            if let Some(ctor) = data.ctors.iter().find(|ctor| ctor.name == name) {
                let fields = ctor
                    .fields
                    .iter()
                    .map(|field| type_string(&field.ty))
                    .collect::<Vec<_>>()
                    .join(" ");
                return Some(format!("ctor {name} {fields}"));
            }
        }
        if let Item::Class(class) = item {
            if let Some(method) = class.methods.iter().find(|method| method.name == name) {
                return Some(format!("method {name} {}", scheme_string(&method.scheme)));
            }
        }
    }
    None
}

fn data_line(data: &Data) -> String {
    if data.params.is_empty() {
        format!("type {}", data.name)
    } else {
        format!("type {} {}", data.name, data.params.join(" "))
    }
}

fn class_line(class: &Class) -> String {
    let mut line = if class.params.is_empty() {
        format!("class {}", class.name)
    } else {
        format!("class {} {}", class.name, class.params.join(" "))
    };
    for method in &class.methods {
        line.push('\n');
        line.push_str(&format!(
            "method {} {}",
            method.name,
            scheme_string(&method.scheme)
        ));
    }
    line
}
