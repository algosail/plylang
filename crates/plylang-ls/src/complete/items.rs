use std::path::Path;

use plylang::ast::{
    method_doc, method_line, scheme_string, type_string, Class, Ctor, Data, Def, Import, Item,
    MethodSig, Module, Scheme, Stack, StackEffect, StackTail, Term, TermNode, Type,
};
use plylang::builtin;
use plylang::span::Span;
use plylang::surface::{self, Found};
use plylang::token::{Token, TokenKind};
use plylang::{
    available_import_paths, is_upper, load_surface, mode_from_path, parse, parse_recovering,
    provider_file, read_module,
};

use super::walk::{name_space_at, NameSpace};
use super::{Completion, CompletionKind};

pub(super) fn import_paths(from: &Path, replace: Span, quoted: bool) -> Vec<Completion> {
    available_import_paths(from)
        .into_iter()
        .map(|path| {
            let insert = if quoted {
                path.clone()
            } else {
                format!("\"{path}\"")
            };
            entry(&path, &insert, CompletionKind::Module, "", "", "1", replace)
        })
        .collect()
}

/// Words, types, constructors, synonyms, classes, and places defined here,
/// plus a plain import. Builtins are not published. A name already on the
/// line is left out. An alias member is `Alias:name`, which is not one export.
pub(super) fn export_names(
    from: &Path,
    module: Option<&Module>,
    seen: &[String],
    replace: Span,
) -> Vec<Completion> {
    let mut items = Vec::new();
    let Some(module) = module else {
        return items;
    };
    let listed = |name: &str| seen.iter().any(|have| have == name);
    for item in &module.items {
        match item {
            Item::Def(def) => {
                if !listed(&def.name) {
                    push(&mut items, def_entry(def, "1", replace));
                }
            }
            Item::Data(data) => {
                if !listed(&data.name) {
                    push(
                        &mut items,
                        entry(
                            &data.name,
                            &data.name,
                            CompletionKind::Type,
                            &type_detail(data),
                            &data.doc,
                            "1",
                            replace,
                        ),
                    );
                }
                for ctor in &data.ctors {
                    if !listed(&ctor.name) {
                        push(&mut items, ctor_entry(data, ctor, "1", replace));
                    }
                }
            }
            Item::Synonym(synonym) => {
                if !listed(&synonym.name) {
                    push(
                        &mut items,
                        entry(
                            &synonym.name,
                            &synonym.name,
                            CompletionKind::Type,
                            &synonym_detail(synonym),
                            &synonym.doc,
                            "1",
                            replace,
                        ),
                    );
                }
            }
            Item::Class(class) => {
                if !listed(&class.name) {
                    push(
                        &mut items,
                        entry(
                            &class.name,
                            &class.name,
                            CompletionKind::Class,
                            &class_detail(class),
                            &class.doc,
                            "1",
                            replace,
                        ),
                    );
                }
            }
            Item::Var(var) => {
                if !listed(&var.name) {
                    push(
                        &mut items,
                        entry(
                            &var.name,
                            &var.name,
                            CompletionKind::Word,
                            &format!("-- {}", type_string(&var.ty)),
                            &var.doc,
                            "1",
                            replace,
                        ),
                    );
                }
            }
            Item::Exec(terms) => {
                for term in terms {
                    match &term.node {
                        TermNode::LocalDef(def) if !listed(&def.name) => {
                            push(&mut items, def_entry(def, "1", replace));
                        }
                        TermNode::VarDecl { name, ty, doc, .. } if !listed(name) => {
                            let detail = ty
                                .as_ref()
                                .map(|t| format!("-- {}", type_string(t)))
                                .unwrap_or_default();
                            push(
                                &mut items,
                                entry(name, name, CompletionKind::Word, &detail, doc, "1", replace),
                            );
                        }
                        _ => {}
                    }
                }
            }
            Item::Instance(_) | Item::Probe(_) => {}
        }
    }
    for import in &module.imports {
        if import.reexport || import.alias().is_some() {
            continue;
        }
        for (remote, local) in selected_names(from, import) {
            if listed(&local) {
                continue;
            }
            push(
                &mut items,
                imported_export(from, import, &local, &remote, replace),
            );
        }
    }
    items
}

fn imported_export(
    from: &Path,
    import: &Import,
    local: &str,
    remote: &str,
    replace: Span,
) -> Completion {
    if let Some(file) = provider_file(from, &import.path) {
        if let Some(module) = read_module(&file) {
            let mut load = |start: &Path, path: &str| load_surface(start, path);
            if let Some((_, found)) = surface::lookup(&module, &file, remote, &mut load) {
                if let Some((kind, detail, doc)) = found_exports(&found, remote).into_iter().next()
                {
                    return entry(local, local, kind, &detail, &doc, "2", replace);
                }
            }
        }
    }
    unnamed_export(local, replace)
}

pub(super) fn import_names(
    from: &Path,
    import: &str,
    seen: &[String],
    closed: bool,
    replace: Span,
) -> Vec<Completion> {
    if closed {
        return Vec::new();
    }
    let mut items = Vec::new();
    if let Some(file) = provider_file(from, import) {
        if let Some(module) = read_module(&file) {
            let mut load_names = |start: &Path, path: &str| load_surface(start, path);
            let names = surface::public_names_deep(&module, &file, &mut load_names);
            for name in names {
                if seen.iter().any(|have| have == &name) {
                    continue;
                }
                let mut load = |start: &Path, path: &str| load_surface(start, path);
                let Some((_, found)) = surface::lookup(&module, &file, &name, &mut load) else {
                    push(&mut items, unnamed_export(&name, replace));
                    continue;
                };
                let exports = found_exports(&found, &name);
                if exports.is_empty() {
                    push(&mut items, unnamed_export(&name, replace));
                    continue;
                }
                for (kind, detail, doc) in exports {
                    push(
                        &mut items,
                        entry(&name, &name, kind, &detail, &doc, "2", replace),
                    );
                }
            }
        }
    }
    items
}

/// A published name whose definition could not be read. Uppercase is a type.
fn unnamed_export(name: &str, replace: Span) -> Completion {
    let kind = if is_upper(name) {
        CompletionKind::Type
    } else {
        CompletionKind::Word
    };
    entry(name, name, kind, "", "", "2", replace)
}

pub(super) fn instance_classes(
    from: &Path,
    module: Option<&Module>,
    seen: &[String],
    replace: Span,
) -> Vec<Completion> {
    let mut items = Vec::new();
    let Some(module) = module else {
        return items;
    };
    for (local, class) in classes_in(from, module) {
        if seen.iter().any(|have| have == &local) {
            continue;
        }
        push(
            &mut items,
            entry(
                &local,
                &local,
                CompletionKind::Class,
                &class_detail(&class),
                &class.doc,
                "1",
                replace,
            ),
        );
    }
    items
}

pub(super) fn instance_methods(
    from: &Path,
    module: Option<&Module>,
    classes: &[String],
    seen: &[String],
    replace: Span,
) -> Vec<Completion> {
    let mut items = Vec::new();
    let Some(module) = module else {
        return items;
    };
    let known = classes_in(from, module);
    for name in classes {
        let Some((_, class)) = known.iter().find(|(local, _)| local == name) else {
            continue;
        };
        for method in &class.methods {
            if seen.iter().any(|have| have == &method.name) {
                continue;
            }
            push(&mut items, method_entry(class, method, "1", replace));
        }
    }
    items
}

/// `(local name, class)` for classes defined here and classes this file imports.
fn classes_in(from: &Path, module: &Module) -> Vec<(String, Class)> {
    let mut found = Vec::new();
    for item in &module.items {
        if let Item::Class(class) = item {
            found.push((class.name.clone(), class.clone()));
        }
    }
    for import in &module.imports {
        if import.reexport {
            continue;
        }
        let Some(file) = provider_file(from, &import.path) else {
            continue;
        };
        let Some(provider) = read_module(&file) else {
            continue;
        };
        // `selected_names` is `(remote, local)`. An alias binds `Box` as `M:Box`.
        for (remote, local) in selected_names(from, import) {
            let mut load = |start: &Path, path: &str| load_surface(start, path);
            let Some((_, hit)) = surface::lookup(&provider, &file, &remote, &mut load) else {
                continue;
            };
            if let Found::Class(class) = hit {
                if class.name == remote {
                    found.push((local, class));
                }
            }
        }
    }
    found
}

pub(super) fn type_names(
    from: &Path,
    module: Option<&Module>,
    vars: &[String],
    replace: Span,
) -> Vec<Completion> {
    let mut items = Vec::new();
    for var in vars {
        push(
            &mut items,
            entry(var, var, CompletionKind::TypeVar, "", "", "1", replace),
        );
    }
    if let Some(module) = module {
        for item in &module.items {
            match item {
                Item::Data(data) => push(
                    &mut items,
                    entry(
                        &data.name,
                        &data.name,
                        CompletionKind::Type,
                        &type_detail(data),
                        &data.doc,
                        "1",
                        replace,
                    ),
                ),
                Item::Synonym(synonym) => push(
                    &mut items,
                    entry(
                        &synonym.name,
                        &synonym.name,
                        CompletionKind::Type,
                        &synonym_detail(synonym),
                        &synonym.doc,
                        "1",
                        replace,
                    ),
                ),
                Item::Class(class) => push(
                    &mut items,
                    entry(
                        &class.name,
                        &class.name,
                        CompletionKind::Class,
                        &class_detail(class),
                        &class.doc,
                        "1",
                        replace,
                    ),
                ),
                Item::Def(_)
                | Item::Instance(_)
                | Item::Var(_)
                | Item::Exec(_)
                | Item::Probe(_) => {}
            }
        }
        for name in imported_types(from, module) {
            push(&mut items, name.with_replace(replace));
        }
    }
    for ty in builtin::TYPES {
        push(
            &mut items,
            entry(ty.name, ty.name, CompletionKind::Type, "", "", "3", replace),
        );
    }
    items
}

pub(super) fn word_names(
    from: &Path,
    module: Option<&Module>,
    offset: u32,
    replace: Span,
) -> Vec<Completion> {
    let mut items = Vec::new();
    if let Some(module) = module {
        collect_local_completions(module, offset, replace, &mut items);
        for item in &module.items {
            match item {
                Item::Def(def) => push(&mut items, def_entry(def, "1", replace)),
                Item::Data(data) => {
                    for ctor in &data.ctors {
                        push(&mut items, ctor_entry(data, ctor, "1", replace));
                    }
                }
                Item::Class(class) => {
                    for method in &class.methods {
                        push(&mut items, method_entry(class, method, "1", replace));
                    }
                }
                Item::Var(var) => push(
                    &mut items,
                    entry(
                        &var.name,
                        &var.name,
                        CompletionKind::Word,
                        &format!("-- {}", type_string(&var.ty)),
                        &var.doc,
                        "1",
                        replace,
                    ),
                ),
                Item::Exec(terms) => {
                    for term in terms {
                        match &term.node {
                            TermNode::LocalDef(def) => {
                                push(&mut items, def_entry(def, "1", replace));
                            }
                            TermNode::VarDecl { name, ty, doc, .. } => {
                                let detail = ty
                                    .as_ref()
                                    .map(|t| format!("-- {}", type_string(t)))
                                    .unwrap_or_default();
                                push(
                                    &mut items,
                                    entry(
                                        name,
                                        name,
                                        CompletionKind::Word,
                                        &detail,
                                        doc,
                                        "1",
                                        replace,
                                    ),
                                );
                            }
                            _ => {}
                        }
                    }
                }
                Item::Synonym(_) | Item::Instance(_) | Item::Probe(_) => {}
            }
        }
        for name in imported_words(from, module) {
            push(&mut items, name.with_replace(replace));
        }
    }
    for (name, kind, detail, doc) in builtin_words() {
        push(
            &mut items,
            entry(name, name, kind, detail, doc, "3", replace),
        );
    }
    items
}

fn collect_local_completions(
    module: &Module,
    offset: u32,
    replace: Span,
    items: &mut Vec<Completion>,
) {
    for item in &module.items {
        if let Item::Def(def) = item {
            if def.span.start <= offset && offset <= def.span.end {
                collect_param_completions(def, replace, items);
                collect_locals_in_terms(&def.body, offset, replace, items);
                for clause in &def.clauses {
                    if clause.span.start <= offset && offset <= clause.span.end {
                        collect_locals_in_terms(&clause.body, offset, replace, items);
                    }
                }
            }
        }
    }
}

fn collect_param_completions(def: &Def, replace: Span, items: &mut Vec<Completion>) {
    for (index, slot) in def.param_names.iter().enumerate() {
        if let Some((name, _)) = slot {
            let detail = def
                .scheme
                .effect
                .input
                .items
                .get(index)
                .map(|t| format!("-- {}", type_string(t)))
                .unwrap_or_else(|| "parameter".to_string());
            push(
                items,
                entry(name, name, CompletionKind::Word, &detail, "", "0", replace),
            );
        }
    }
}

fn collect_locals_in_terms(
    terms: &[Term],
    offset: u32,
    replace: Span,
    items: &mut Vec<Completion>,
) {
    for term in terms {
        if term.span.start > offset {
            break;
        }
        match &term.node {
            TermNode::VarDecl { name, ty, doc, .. } => {
                let detail = ty
                    .as_ref()
                    .map(|t| format!("-- {}", type_string(t)))
                    .unwrap_or_else(|| "local variable".to_string());
                push(
                    items,
                    entry(name, name, CompletionKind::Word, &detail, doc, "0", replace),
                );
            }
            TermNode::LocalDef(def) => {
                push(items, def_entry(def, "0", replace));
                if def.span.start <= offset && offset <= def.span.end {
                    collect_param_completions(def, replace, items);
                    collect_locals_in_terms(&def.body, offset, replace, items);
                    for clause in &def.clauses {
                        if clause.span.start <= offset && offset <= clause.span.end {
                            collect_locals_in_terms(&clause.body, offset, replace, items);
                        }
                    }
                }
            }
            TermNode::Quote(inner) | TermNode::Array(inner)
                if term.span.start <= offset && offset <= term.span.end =>
            {
                collect_locals_in_terms(inner, offset, replace, items);
            }
            TermNode::RecordConstruct { fields, .. } | TermNode::RecordUpdate { fields }
                if term.span.start <= offset && offset <= term.span.end =>
            {
                for field in fields {
                    collect_locals_in_terms(&field.terms, offset, replace, items);
                }
            }
            TermNode::Match(clauses) if term.span.start <= offset && offset <= term.span.end => {
                for clause in clauses {
                    if clause.span.start <= offset && offset <= clause.span.end {
                        collect_locals_in_terms(&clause.body, offset, replace, items);
                    }
                }
            }
            _ => {}
        }
    }
}

fn builtin_words() -> Vec<(&'static str, CompletionKind, &'static str, &'static str)> {
    let mut names = vec![
        ("true", CompletionKind::Keyword, "-- Bool", ""),
        ("false", CompletionKind::Keyword, "-- Bool", ""),
        ("unit", CompletionKind::Keyword, "-- Unit", ""),
    ];
    for word in builtin::WORDS {
        names.push((word.name, CompletionKind::Word, word.scheme, word.doc));
    }
    names
}

struct Named {
    label: String,
    kind: CompletionKind,
    detail: String,
    documentation: String,
    group: &'static str,
}

impl Named {
    fn with_replace(self, replace: Span) -> Completion {
        entry(
            &self.label,
            &self.label,
            self.kind,
            &self.detail,
            &self.documentation,
            self.group,
            replace,
        )
    }
}

/// `Alias:` and `Alias:partial`. The insert is the published name, so `F:co`
/// becomes `F:compose`. A colon at column 0 still starts a word.
pub(super) fn complete_alias(path: &Path, offset: usize, tokens: &[Token]) -> Option<Vec<Completion>> {
    let cursor = alias_cursor(tokens, offset)?;
    let Some(import_path) = alias_import_path(tokens, offset, &cursor.alias) else {
        return None;
    };
    let Some(file) = provider_file(path, &import_path) else {
        return Some(Vec::new());
    };
    let Some(provider) = read_module(&file) else {
        return Some(Vec::new());
    };
    let mut load_names = |start: &Path, path: &str| load_surface(start, path);
    let surface = surface::public_names_deep(&provider, &file, &mut load_names);
    let mut items = Vec::new();
    for remote in &surface {
        let mut load = |start: &Path, path: &str| load_surface(start, path);
        let Some((_, found)) = surface::lookup(&provider, &file, remote, &mut load) else {
            continue;
        };
        for (kind, detail, doc) in found_exports(&found, remote) {
            if !kind_in(kind, cursor.space) {
                continue;
            }
            push(
                &mut items,
                entry(&remote, &remote, kind, &detail, &doc, "2", cursor.replace),
            );
        }
    }
    Some(items)
}

/// `"Path" .Alias ~` above the cursor. The use `Alias:` is not this import.
fn alias_import_path(tokens: &[Token], offset: usize, alias: &str) -> Option<String> {
    let mut found = None;
    let mut index = 0;
    while index < tokens.len() && (tokens[index].span.start as usize) < offset {
        if let TokenKind::String(path) = &tokens[index].kind {
            if let Some(TokenKind::Sym(name)) = tokens.get(index + 1).map(|token| &token.kind) {
                if name == alias
                    && matches!(
                        tokens.get(index + 2).map(|token| &token.kind),
                        Some(TokenKind::Import)
                    )
                {
                    found = Some(path.clone());
                }
            }
        }
        index += 1;
    }
    found
}

fn kind_in(kind: CompletionKind, space: NameSpace) -> bool {
    match space {
        NameSpace::Either => true,
        NameSpace::Class => matches!(kind, CompletionKind::Class),
        NameSpace::Type => matches!(
            kind,
            CompletionKind::Type | CompletionKind::Class | CompletionKind::TypeVar
        ),
        NameSpace::Value => matches!(
            kind,
            CompletionKind::Word | CompletionKind::Constructor | CompletionKind::Field
        ),
    }
}

/// The cursor is on a glued `Alias:` or on the name typed after it.
fn alias_cursor(tokens: &[Token], offset: usize) -> Option<AliasCursor> {
    let index = tokens.iter().position(|token| {
        !matches!(token.kind, TokenKind::Eof)
            && (token.span.start as usize) < offset
            && offset <= (token.span.end as usize)
    })?;
    let token = &tokens[index];
    match &token.kind {
        TokenKind::Colon => {
            if offset != token.span.end as usize {
                return None;
            }
            Some(AliasCursor {
                alias: glued_alias(tokens, index)?,
                replace: Span::new(offset, offset),
                // Include the colon. Otherwise `# M:` reads `M` as a finished class
                // and offers types of the head.
                space: name_space_at(tokens, index + 1),
            })
        }
        TokenKind::Ident(_) => {
            let colon_at = index.checked_sub(1)?;
            if !matches!(tokens[colon_at].kind, TokenKind::Colon) {
                return None;
            }
            Some(AliasCursor {
                alias: glued_alias(tokens, colon_at)?,
                replace: token.span,
                space: name_space_at(tokens, index),
            })
        }
        _ => None,
    }
}

fn glued_alias(tokens: &[Token], colon_at: usize) -> Option<String> {
    let colon = &tokens[colon_at];
    if colon.line_start && colon.col == 0 {
        return None;
    }
    let prev = tokens.get(colon_at.checked_sub(1)?)?;
    let TokenKind::Ident(name) = &prev.kind else {
        return None;
    };
    if !is_upper(name) || prev.span.end != colon.span.start {
        return None;
    }
    Some(name.clone())
}

struct AliasCursor {
    alias: String,
    replace: Span,
    space: NameSpace,
}

fn imported_words(from: &Path, module: &Module) -> Vec<Named> {
    let mut names = Vec::new();
    for import in &module.imports {
        if import.reexport {
            continue;
        }
        let Some(file) = provider_file(from, &import.path) else {
            continue;
        };
        let Some(provider) = read_module(&file) else {
            continue;
        };
        for (remote, local) in selected_names(from, import) {
            let mut load = |start: &Path, path: &str| load_surface(start, path);
            let Some((_, found)) = surface::lookup(&provider, &file, &remote, &mut load) else {
                continue;
            };
            match found {
                Found::Def(def) if def.name == remote => names.push(Named {
                    label: local,
                    kind: CompletionKind::Word,
                    detail: scheme_string(&def.scheme),
                    documentation: doc_text(&def.doc),
                    group: "2",
                }),
                Found::Var(var) if var.name == remote => names.push(Named {
                    label: local,
                    kind: CompletionKind::Word,
                    detail: format!("-- {}", type_string(&var.ty)),
                    documentation: doc_text(&var.doc),
                    group: "2",
                }),
                Found::Data(data) => {
                    if let Some(ctor) = data.ctors.iter().find(|ctor| ctor.name == remote) {
                        names.push(Named {
                            label: local,
                            kind: CompletionKind::Constructor,
                            detail: ctor_detail(&data, ctor),
                            documentation: doc_text(&data.doc),
                            group: "2",
                        });
                    }
                }
                Found::Class(class) => {
                    if let Some(method) = class.methods.iter().find(|method| method.name == remote)
                    {
                        names.push(Named {
                            label: local,
                            kind: CompletionKind::Word,
                            detail: method_line(&class, method),
                            documentation: doc_text(method_doc(&class, method)),
                            group: "2",
                        });
                    }
                }
                _ => {}
            }
        }
    }
    names
}

fn imported_types(from: &Path, module: &Module) -> Vec<Named> {
    let mut names = Vec::new();
    for import in &module.imports {
        if import.reexport {
            continue;
        }
        let Some(file) = provider_file(from, &import.path) else {
            continue;
        };
        let Some(provider) = read_module(&file) else {
            continue;
        };
        for (remote, local) in selected_names(from, import) {
            let mut load = |start: &Path, path: &str| load_surface(start, path);
            let Some((_, found)) = surface::lookup(&provider, &file, &remote, &mut load) else {
                continue;
            };
            match found {
                Found::Data(data) if data.name == remote => names.push(Named {
                    label: local,
                    kind: CompletionKind::Type,
                    detail: type_detail(&data),
                    documentation: doc_text(&data.doc),
                    group: "2",
                }),
                Found::Synonym(synonym) if synonym.name == remote => names.push(Named {
                    label: local,
                    kind: CompletionKind::Type,
                    detail: synonym_detail(&synonym),
                    documentation: doc_text(&synonym.doc),
                    group: "2",
                }),
                Found::Class(class) if class.name == remote => names.push(Named {
                    label: local,
                    kind: CompletionKind::Class,
                    detail: class_detail(&class),
                    documentation: doc_text(&class.doc),
                    group: "2",
                }),
                _ => {}
            }
        }
    }
    names
}

fn selected_names(from: &Path, import: &Import) -> Vec<(String, String)> {
    let surface = if import.alias().is_some() || import.is_all() {
        let Some(file) = provider_file(from, &import.path) else {
            return Vec::new();
        };
        let Some(module) = read_module(&file) else {
            return Vec::new();
        };
        let mut load = |start: &Path, path: &str| load_surface(start, path);
        surface::public_names_deep(&module, &file, &mut load)
    } else {
        import
            .names()
            .iter()
            .map(|imported| imported.remote.clone())
            .collect()
    };
    import.bindings(&surface)
}

fn found_exports(found: &Found, name: &str) -> Vec<(CompletionKind, String, String)> {
    let mut entries = Vec::new();
    match found {
        Found::Data(data) => {
            if data.name == name {
                entries.push((CompletionKind::Type, type_detail(data), doc_text(&data.doc)));
            }
            if let Some(ctor) = data.ctors.iter().find(|ctor| ctor.name == name) {
                entries.push((
                    CompletionKind::Constructor,
                    ctor_detail(data, ctor),
                    doc_text(&data.doc),
                ));
            }
        }
        Found::Synonym(synonym) if synonym.name == name => {
            entries.push((
                CompletionKind::Type,
                synonym_detail(synonym),
                doc_text(&synonym.doc),
            ));
        }
        Found::Class(class) if class.name == name => {
            entries.push((
                CompletionKind::Class,
                class_detail(class),
                doc_text(&class.doc),
            ));
        }
        Found::Class(class) => {
            if let Some(method) = class.methods.iter().find(|method| method.name == name) {
                entries.push((
                    CompletionKind::Word,
                    method_line(class, method),
                    doc_text(method_doc(class, method)),
                ));
            }
        }
        Found::Def(def) if def.name == name => {
            entries.push((
                CompletionKind::Word,
                scheme_string(&def.scheme),
                doc_text(&def.doc),
            ));
        }
        Found::Var(var) if var.name == name => {
            entries.push((
                CompletionKind::Word,
                format!("-- {}", type_string(&var.ty)),
                doc_text(&var.doc),
            ));
        }
        _ => {}
    }
    entries
}

fn method_entry(class: &Class, method: &MethodSig, group: &str, replace: Span) -> Completion {
    let line = method_line(class, method);
    let detail = line
        .split_once(" ( ")
        .and_then(|(_, rest)| rest.strip_suffix(" )"))
        .unwrap_or(&line);
    entry(
        &method.name,
        &method.name,
        CompletionKind::Word,
        detail,
        method_doc(class, method),
        &format!("{group}{}", method.name),
        replace,
    )
}

fn class_detail(class: &Class) -> String {
    format!("& {} {}", class.name, class.params.join(" "))
}

fn def_entry(def: &Def, group: &str, replace: Span) -> Completion {
    entry(
        &def.name,
        &def.name,
        CompletionKind::Word,
        &scheme_string(&def.scheme),
        &def.doc,
        &format!("{group}{}", def.name),
        replace,
    )
}

fn ctor_entry(data: &Data, ctor: &Ctor, group: &str, replace: Span) -> Completion {
    entry(
        &ctor.name,
        &ctor.name,
        CompletionKind::Constructor,
        &ctor_detail(data, ctor),
        &data.doc,
        &format!("{group}{}", ctor.name),
        replace,
    )
}

fn synonym_detail(synonym: &plylang::ast::Synonym) -> String {
    let mut out = format!("- {}", synonym.name);
    for param in &synonym.params {
        out.push(' ');
        out.push_str(param);
    }
    out.push(' ');
    out.push_str(&type_string(&synonym.rhs));
    out
}

fn type_detail(data: &Data) -> String {
    if data.foreign {
        let mut out = format!("foreign {}", data.name);
        for param in &data.params {
            out.push(' ');
            out.push_str(param);
        }
        return out;
    }
    if data.params.is_empty() {
        String::new()
    } else {
        format!("{} {}", data.name, data.params.join(" "))
    }
}

fn ctor_detail(data: &Data, ctor: &Ctor) -> String {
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
    scheme_string(&Scheme {
        vars: data.params.clone(),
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
    })
}

pub(super) fn entry(
    label: &str,
    insert: &str,
    kind: CompletionKind,
    detail: &str,
    doc: &str,
    group: &str,
    replace: Span,
) -> Completion {
    Completion {
        label: label.to_string(),
        insert: insert.to_string(),
        kind,
        detail: detail.to_string(),
        documentation: doc_text(doc),
        replace,
        sort: format!("{group}{label}"),
    }
}

pub(super) fn push(items: &mut Vec<Completion>, item: Completion) {
    if items.iter().any(|have| have.label == item.label) {
        return;
    }
    items.push(item);
}

fn doc_text(doc: &str) -> String {
    if doc.is_empty() {
        String::new()
    } else {
        doc.replace("```", "\\`\\`\\`")
    }
}

pub(super) fn parsed_module(source: &str, path: &Path, offset: usize) -> Option<Module> {
    let mode = mode_from_path(&path.to_string_lossy());
    if let Ok(module) = parse(source, mode) {
        return Some(module);
    }
    let end = offset.min(source.len());
    if let Some(closed) = close_open_body(&source[..end]) {
        if let Ok(module) = parse(&closed, mode) {
            return Some(module);
        }
    }
    if let (Some(module), _) = parse_recovering(source, mode) {
        if !module.items.is_empty() || !module.imports.is_empty() {
            return Some(module);
        }
    }
    let mut cursor = end;
    while let Some(cut) = source[..cursor].rfind('\n') {
        if let Ok(module) = parse(&source[..=cut], mode) {
            return Some(module);
        }
        cursor = cut;
    }
    None
}

fn close_open_body(prefix: &str) -> Option<String> {
    let tokens = plylang::lexer::tokenize(prefix).ok()?;
    let mut depth = 0usize;
    for token in &tokens {
        match token.kind {
            TokenKind::LBrack => depth += 1,
            TokenKind::RBrack => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    if depth == 0 {
        return None;
    }
    let mut closed = prefix.to_string();
    closed.push(' ');
    for _ in 0..depth {
        closed.push_str("] ");
    }
    closed.push_str("::\n");
    Some(closed)
}
