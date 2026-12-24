use std::collections::HashSet;
use std::path::Path;

use plylang::ast::{
    method_doc, method_line, scheme_string, type_string, Class, Ctor, Data, Def, Import, Item,
    MethodImpl, MethodSig, Module, Scheme, Stack, StackEffect, StackTail, Term, TermNode, Type,
};
use plylang::builtin;
use plylang::span::Span;
use plylang::token::{Token, TokenKind};
use plylang::{available_import_paths, is_upper, mode_from_path, parse, parse_recovering};

use crate::cache::{OpenBuffers, WorkspaceCache};

use super::walk::{name_space_at, NameSpace};
use super::{Completion, CompletionKind};

pub(super) struct CompletionList {
    items: Vec<Completion>,
    seen: HashSet<String>,
}

impl CompletionList {
    pub(super) fn new() -> Self {
        Self {
            items: Vec::new(),
            seen: HashSet::new(),
        }
    }

    pub(super) fn push(&mut self, item: Completion) {
        if self.seen.insert(item.label.clone()) {
            self.items.push(item);
        }
    }

    pub(super) fn into_vec(self) -> Vec<Completion> {
        self.items
    }
}

pub(super) fn top_directives(replace: Span) -> Vec<Completion> {
    directive_entries(
        &[
            (".use", "import module"),
            (".def", "define word"),
            (".val", "define immutable value"),
            (".var", "define mutable variable"),
            (".run", "run top-level expression"),
            (".data", "define data type"),
            (".newtype", "define newtype"),
            (".alias", "define type alias"),
            (".class", "define type class"),
            (".impl", "implement type class"),
            (".foreign", "declare foreign type or word"),
            (".test", "define test check"),
            (".example", "define documentation example"),
        ],
        replace,
    )
}

pub(super) fn pub_directives(replace: Span) -> Vec<Completion> {
    directive_entries(
        &[
            ("..use", "import and re-export module"),
            ("..def", "define public word"),
            ("..val", "define public immutable value"),
            ("..var", "define public mutable variable"),
            ("..data", "define public data type"),
            ("..newtype", "define public newtype"),
            ("..opaque", "define public opaque type"),
            ("..alias", "define public type alias"),
            ("..class", "define public type class"),
            ("..foreign", "declare public foreign type or word"),
        ],
        replace,
    )
}

fn directive_entries(specs: &[(&str, &str)], replace: Span) -> Vec<Completion> {
    specs
        .iter()
        .enumerate()
        .map(|(idx, (name, detail))| {
            let group = format!("0{idx:02}");
            entry(name, name, CompletionKind::Keyword, detail, "", &group, replace)
        })
        .collect()
}

pub(super) fn import_paths(
    from: &Path,
    source: &str,
    offset: usize,
    replace: Span,
    quoted: bool,
) -> Vec<Completion> {
    let paths = available_import_paths(from);
    if quoted {
        let start = (replace.start as usize).min(source.len());
        let cursor = offset.min(source.len()).max(start);
        let typed = &source[start..cursor];
        if let Some(slash_rel) = typed.rfind('/') {
            let dir_prefix = &typed[..=slash_rel];
            let after_slash = start + slash_rel + 1;
            let tail_replace = Span::new(after_slash, (replace.end as usize).max(after_slash));
            return paths
                .into_iter()
                .filter_map(|path| {
                    if path.len() <= dir_prefix.len() || !path.is_char_boundary(dir_prefix.len()) {
                        return None;
                    }
                    let (head, suffix) = path.split_at(dir_prefix.len());
                    if head == dir_prefix {
                        Some(entry(
                            suffix,
                            suffix,
                            CompletionKind::Module,
                            "",
                            "",
                            "1",
                            tail_replace,
                        ))
                    } else if head.eq_ignore_ascii_case(dir_prefix) {
                        Some(entry(
                            suffix,
                            &path,
                            CompletionKind::Module,
                            "",
                            "",
                            "1",
                            replace,
                        ))
                    } else {
                        None
                    }
                })
                .collect();
        }
    }
    paths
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

pub(super) fn import_names(
    from: &Path,
    import: &str,
    seen: &[String],
    closed: bool,
    replace: Span,
    cache: &mut WorkspaceCache,
    open: &OpenBuffers<'_>,
) -> Vec<Completion> {
    if closed {
        return Vec::new();
    }
    let mut list = CompletionList::new();
    if let Some(file) = cache.resolve_provider(from, import) {
        if let Some(exports) = cache.exports_of(&file, open) {
            for exported in &exports.entries {
                if seen.iter().any(|have| have == &exported.name) {
                    continue;
                }
                if exported.variants.is_empty() {
                    list.push(unnamed_export(&exported.name, replace));
                    continue;
                }
                for variant in &exported.variants {
                    list.push(entry_preformatted(
                        &exported.name,
                        &exported.name,
                        variant.kind,
                        &variant.detail,
                        &variant.doc,
                        "2",
                        replace,
                    ));
                }
            }
        }
    }
    list.into_vec()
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
    cache: &mut WorkspaceCache,
    open: &OpenBuffers<'_>,
) -> Vec<Completion> {
    let mut list = CompletionList::new();
    let Some(module) = module else {
        return list.into_vec();
    };
    for (local, class) in classes_in(from, module, cache, open) {
        if seen.iter().any(|have| have == &local) {
            continue;
        }
        list.push(entry(
            &local,
            &local,
            CompletionKind::Class,
            &class_detail(&class),
            &class.doc,
            "1",
            replace,
        ));
    }
    list.into_vec()
}

pub(super) fn instance_methods(
    from: &Path,
    module: Option<&Module>,
    classes: &[String],
    seen: &[String],
    replace: Span,
    cache: &mut WorkspaceCache,
    open: &OpenBuffers<'_>,
) -> Vec<Completion> {
    let mut list = CompletionList::new();
    let Some(module) = module else {
        return list.into_vec();
    };
    let known = classes_in(from, module, cache, open);
    for name in classes {
        let Some((_, class)) = known.iter().find(|(local, _)| local == name) else {
            continue;
        };
        for method in &class.methods {
            if seen.iter().any(|have| have == &method.name) {
                continue;
            }
            list.push(method_entry(class, method, "1", replace));
        }
    }
    list.into_vec()
}

/// `(local name, class)` for classes defined here and classes this file imports.
fn classes_in(
    from: &Path,
    module: &Module,
    cache: &mut WorkspaceCache,
    open: &OpenBuffers<'_>,
) -> Vec<(String, Class)> {
    let mut found = Vec::new();
    for item in &module.items {
        if let Item::Class(class) = item {
            found.push((class.name.clone(), class.clone()));
        }
    }
    for import in &module.imports {
        let Some(file) = cache.resolve_provider(from, &import.path) else {
            continue;
        };
        let Some(exports) = cache.exports_of(&file, open) else {
            continue;
        };
        // `bindings` is `(remote, local)`. An alias binds `Box` as `M/Box`.
        for (remote, local) in import.bindings(&exports.names) {
            let Some(exported) = exports.get(&remote) else {
                continue;
            };
            if let Some(class) = &exported.class {
                found.push((local, class.clone()));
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
    cache: &mut WorkspaceCache,
    open: &OpenBuffers<'_>,
) -> Vec<Completion> {
    let mut list = CompletionList::new();
    for var in vars {
        list.push(entry(
            var,
            var,
            CompletionKind::TypeVar,
            "",
            "",
            "1",
            replace,
        ));
    }
    if let Some(module) = module {
        for item in &module.items {
            match item {
                Item::Data(data) => list.push(entry(
                    &data.name,
                    &data.name,
                    CompletionKind::Type,
                    &type_detail(data),
                    &data.doc,
                    "1",
                    replace,
                )),
                Item::Synonym(synonym) => list.push(entry(
                    &synonym.name,
                    &synonym.name,
                    CompletionKind::Type,
                    &synonym_detail(synonym),
                    &synonym.doc,
                    "1",
                    replace,
                )),
                Item::Class(class) => list.push(entry(
                    &class.name,
                    &class.name,
                    CompletionKind::Class,
                    &class_detail(class),
                    &class.doc,
                    "1",
                    replace,
                )),
                Item::Def(_)
                | Item::Instance(_)
                | Item::Var(_)
                | Item::Exec(_)
                | Item::Probe(_) => {}
            }
        }
        for name in imported_types(from, module, cache, open) {
            list.push(name.with_replace(replace));
        }
    }
    for ty in builtin::TYPES {
        list.push(entry(
            ty.name,
            ty.name,
            CompletionKind::Type,
            "",
            "",
            "3",
            replace,
        ));
    }
    list.into_vec()
}

pub(super) fn word_names(
    from: &Path,
    module: Option<&Module>,
    offset: u32,
    replace: Span,
    cache: &mut WorkspaceCache,
    open: &OpenBuffers<'_>,
) -> CompletionList {
    let mut list = CompletionList::new();
    if let Some(module) = module {
        collect_local_completions(module, offset, replace, &mut list);
        for item in &module.items {
            match item {
                Item::Def(def) => list.push(def_entry(def, "1", replace)),
                Item::Data(data) => {
                    for ctor in &data.ctors {
                        list.push(ctor_entry(data, ctor, "1", replace));
                    }
                }
                Item::Class(class) => {
                    for method in &class.methods {
                        list.push(method_entry(class, method, "1", replace));
                    }
                }
                Item::Var(var) => list.push(entry(
                    &var.name,
                    &var.name,
                    CompletionKind::Word,
                    &format!("-- {}", type_string(&var.ty)),
                    &var.doc,
                    "1",
                    replace,
                )),
                Item::Exec(terms) => {
                    for term in terms {
                        match &term.node {
                            TermNode::LocalDef(def) => {
                                list.push(def_entry(def, "1", replace));
                            }
                            TermNode::VarDecl { name, ty, doc, .. } => {
                                let detail = ty
                                    .as_ref()
                                    .map(|t| format!("-- {}", type_string(t)))
                                    .unwrap_or_default();
                                list.push(entry(
                                    name,
                                    name,
                                    CompletionKind::Word,
                                    &detail,
                                    doc,
                                    "1",
                                    replace,
                                ));
                            }
                            _ => {}
                        }
                    }
                }
                Item::Synonym(_) | Item::Instance(_) | Item::Probe(_) => {}
            }
        }
        for name in imported_words(from, module, cache, open) {
            list.push(name.with_replace(replace));
        }
    }
    for (name, kind, detail, doc) in builtin_words() {
        list.push(entry(name, name, kind, detail, doc, "3", replace));
    }
    list
}

fn collect_local_completions(
    module: &Module,
    offset: u32,
    replace: Span,
    items: &mut CompletionList,
) {
    for item in &module.items {
        match item {
            Item::Def(def) if def.span.start <= offset && offset <= def.span.end => {
                collect_param_completions(def, replace, items);
                collect_locals_in_terms(&def.body, offset, replace, items);
                for clause in &def.clauses {
                    if clause.span.start <= offset && offset <= clause.span.end {
                        collect_locals_in_terms(&clause.body, offset, replace, items);
                    }
                }
            }
            Item::Exec(terms) => {
                collect_locals_in_terms(terms, offset, replace, items);
            }
            Item::Probe(probe) if probe.span.start <= offset && offset <= probe.span.end => {
                if probe.picture_span.start <= offset && offset <= probe.picture_span.end {
                    collect_locals_in_terms(&probe.picture, offset, replace, items);
                }
                if probe.body_span.start <= offset && offset <= probe.body_span.end {
                    collect_locals_in_terms(&probe.body, offset, replace, items);
                }
            }
            Item::Instance(inst) if inst.span.start <= offset && offset <= inst.span.end => {
                for method in &inst.methods {
                    if let MethodImpl::Quote(term) = &method.body {
                        if term.span.start <= offset && offset <= term.span.end {
                            collect_locals_in_terms(std::slice::from_ref(term), offset, replace, items);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_param_completions(def: &Def, replace: Span, items: &mut CompletionList) {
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
            items.push(entry(
                name,
                name,
                CompletionKind::Word,
                &detail,
                "",
                "0",
                replace,
            ));
        }
    }
}

fn collect_locals_in_terms(
    terms: &[Term],
    offset: u32,
    replace: Span,
    items: &mut CompletionList,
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
                items.push(entry(
                    name,
                    name,
                    CompletionKind::Word,
                    &detail,
                    doc,
                    "0",
                    replace,
                ));
            }
            TermNode::LocalDef(def) => {
                items.push(def_entry(def, "0", replace));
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
        entry_preformatted(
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

/// `Alias/` and `Alias/partial`. The insert is the published name, so `F/co`
/// becomes `F/compose`.
pub(super) fn complete_alias(
    path: &Path,
    offset: usize,
    tokens: &[Token],
    cache: &mut WorkspaceCache,
    open: &OpenBuffers<'_>,
) -> Option<Vec<Completion>> {
    let cursor = alias_cursor(tokens, offset)?;
    let Some(import_path) = alias_import_path(tokens, offset, &cursor.alias) else {
        return None;
    };
    let Some(file) = cache.resolve_provider(path, &import_path) else {
        return Some(Vec::new());
    };
    let Some(exports) = cache.exports_of(&file, open) else {
        return Some(Vec::new());
    };
    let mut list = CompletionList::new();
    for exported in &exports.entries {
        for variant in &exported.variants {
            if !kind_in(variant.kind, cursor.space) {
                continue;
            }
            list.push(entry_preformatted(
                &exported.name,
                &exported.name,
                variant.kind,
                &variant.detail,
                &variant.doc,
                "2",
                cursor.replace,
            ));
        }
    }
    Some(list.into_vec())
}

/// `.use "Path" .Alias ;` (or `..use "Path" .Alias ;`) above the cursor.
fn alias_import_path(tokens: &[Token], offset: usize, alias: &str) -> Option<String> {
    let mut found = None;
    let mut index = 0;
    while index < tokens.len() && (tokens[index].span.start as usize) < offset {
        if matches!(
            &tokens[index].kind,
            TokenKind::Sym(dir) | TokenKind::Tail(dir) if dir == "use"
        ) {
            if let Some(TokenKind::String(path)) = tokens.get(index + 1).map(|token| &token.kind) {
                if let Some(TokenKind::Sym(name)) = tokens.get(index + 2).map(|token| &token.kind) {
                    if name == alias {
                        found = Some(path.clone());
                    }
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

/// The cursor is on a glued `Alias/` or on the name typed after it.
fn alias_cursor(tokens: &[Token], offset: usize) -> Option<AliasCursor> {
    let index = tokens.iter().position(|token| {
        !matches!(token.kind, TokenKind::Eof)
            && (token.span.start as usize) < offset
            && offset <= (token.span.end as usize)
    })?;
    let token = &tokens[index];
    match &token.kind {
        TokenKind::Slash => {
            if offset != token.span.end as usize {
                return None;
            }
            Some(AliasCursor {
                alias: glued_alias(tokens, index)?,
                replace: Span::new(offset, offset),
                // Include the slash so `.impl M/` stays in `InstanceClass`.
                space: name_space_at(tokens, index + 1),
            })
        }
        TokenKind::Ident(_) => {
            let slash_at = index.checked_sub(1)?;
            let slash = &tokens[slash_at];
            if !matches!(slash.kind, TokenKind::Slash) || slash.span.end != token.span.start {
                return None;
            }
            Some(AliasCursor {
                alias: glued_alias(tokens, slash_at)?,
                replace: token.span,
                space: name_space_at(tokens, index),
            })
        }
        _ => None,
    }
}

fn glued_alias(tokens: &[Token], slash_at: usize) -> Option<String> {
    let slash = &tokens[slash_at];
    let prev = tokens.get(slash_at.checked_sub(1)?)?;
    let TokenKind::Ident(name) = &prev.kind else {
        return None;
    };
    if !is_upper(name) || prev.span.end != slash.span.start {
        return None;
    }
    Some(name.clone())
}

struct AliasCursor {
    alias: String,
    replace: Span,
    space: NameSpace,
}

fn imported_words(
    from: &Path,
    module: &Module,
    cache: &mut WorkspaceCache,
    open: &OpenBuffers<'_>,
) -> Vec<Named> {
    let mut names = Vec::new();
    for import in &module.imports {
        let Some(file) = cache.resolve_provider(from, &import.path) else {
            continue;
        };
        let Some(exports) = cache.exports_of(&file, open) else {
            continue;
        };
        for (remote, local) in selected_bindings(import, &exports.names) {
            let Some(exported) = exports.get(&remote) else {
                continue;
            };
            for variant in &exported.variants {
                if matches!(variant.kind, CompletionKind::Word | CompletionKind::Constructor) {
                    names.push(Named {
                        label: local.clone(),
                        kind: variant.kind,
                        detail: variant.detail.clone(),
                        documentation: variant.doc.clone(),
                        group: "2",
                    });
                }
            }
        }
    }
    names
}

fn imported_types(
    from: &Path,
    module: &Module,
    cache: &mut WorkspaceCache,
    open: &OpenBuffers<'_>,
) -> Vec<Named> {
    let mut names = Vec::new();
    for import in &module.imports {
        let Some(file) = cache.resolve_provider(from, &import.path) else {
            continue;
        };
        let Some(exports) = cache.exports_of(&file, open) else {
            continue;
        };
        for (remote, local) in selected_bindings(import, &exports.names) {
            let Some(exported) = exports.get(&remote) else {
                continue;
            };
            for variant in &exported.variants {
                if matches!(variant.kind, CompletionKind::Type | CompletionKind::Class) {
                    names.push(Named {
                        label: local.clone(),
                        kind: variant.kind,
                        detail: variant.detail.clone(),
                        documentation: variant.doc.clone(),
                        group: "2",
                    });
                }
            }
        }
    }
    names
}

fn selected_bindings(import: &Import, surface_names: &[String]) -> Vec<(String, String)> {
    if import.alias().is_some() || import.is_all() {
        import.bindings(surface_names)
    } else {
        import
            .names()
            .iter()
            .map(|imported| (imported.remote.clone(), imported.local.clone()))
            .collect()
    }
}

fn entry_preformatted(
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
        documentation: doc.to_string(),
        replace,
        sort: format!("{group}{label}"),
    }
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
    if class.params.is_empty() {
        format!(".class {}", class.name)
    } else {
        format!(".class {} {}", class.name, class.params.join(" "))
    }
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
    let mut out = format!(".alias {}", synonym.name);
    for param in &synonym.params {
        out.push(' ');
        out.push_str(param);
    }
    out.push_str(" = ");
    out.push_str(&type_string(&synonym.rhs));
    out
}

fn type_detail(data: &Data) -> String {
    if data.foreign {
        let mut out = format!(".foreign {}", data.name);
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
    let mut delims: Vec<char> = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let tok = &tokens[i];
        match tok.kind {
            TokenKind::LParen => delims.push(')'),
            TokenKind::LBrack => delims.push(']'),
            TokenKind::LBrace => delims.push('}'),
            TokenKind::LAngle => delims.push('>'),
            TokenKind::RParen => {
                if delims.last() == Some(&')') {
                    delims.pop();
                }
            }
            TokenKind::RBrack => {
                if delims.last() == Some(&']') {
                    delims.pop();
                }
            }
            TokenKind::RBrace => {
                if delims.last() == Some(&'}') {
                    delims.pop();
                }
            }
            TokenKind::RAngle => {
                if i > 0
                    && matches!(tokens[i - 1].kind, TokenKind::RBrace)
                    && tokens.get(i + 1).is_some_and(|next| {
                        matches!(next.kind, TokenKind::RAngle) && tok.span.end == next.span.start
                    })
                {
                    i += 2;
                    continue;
                }
                if delims.last() == Some(&'>') {
                    delims.pop();
                }
            }
            _ => {}
        }
        i += 1;
    }
    let last_non_eof = tokens
        .iter()
        .rev()
        .find(|t| !matches!(t.kind, TokenKind::Eof | TokenKind::Doc(_)));
    if delims.is_empty() && matches!(last_non_eof.map(|t| &t.kind), None | Some(TokenKind::Semi)) {
        return None;
    }
    let mut closed = prefix.to_string();
    closed.push(' ');
    for close in delims.into_iter().rev() {
        if close == '}' {
            closed.push_str("} >> ");
        } else {
            closed.push(close);
            closed.push(' ');
        }
    }
    closed.push_str(";\n");
    Some(closed)
}
