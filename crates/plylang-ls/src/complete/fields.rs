use std::collections::{HashMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};

use plylang::ast::{Item, Module, Scheme, Stack, StackEffect, StackTail, Type};
use plylang::lexer::tokenize;
use plylang::span::Span;
use plylang::token::TokenKind;
use plylang::{mode_from_path, parse, stack_sites, StackAt};

use crate::cache::{
    extract_module_fields, OpenBuffers, ProductDecl, SynonymDecl, WorkspaceCache,
};

use super::items::{entry, CompletionList};
use super::walk::{in_string, tokens_before, walk, Place};
use super::{Completion, CompletionKind};

struct FieldEdit {
    /// Byte index of `>>` in `>>name`.
    mark: usize,
    /// Byte index just after the field name, including characters after the cursor.
    name_end: usize,
    replace: Span,
}

pub(super) fn complete_fields(
    source: &str,
    path: &Path,
    offset: usize,
    sites: Option<&[StackAt]>,
    cache: &mut WorkspaceCache,
    open: &OpenBuffers<'_>,
) -> Option<Vec<Completion>> {
    let edit = field_edit(source, offset)?;
    if in_string(source, edit.mark) {
        return Some(Vec::new());
    }
    if !in_body(source, edit.mark) {
        return None;
    }
    let mut list = CompletionList::new();
    for (name, detail) in fields_at(path, source, &edit, sites, cache, open) {
        list.push(entry(
            &name,
            &name,
            CompletionKind::Field,
            &detail,
            "",
            "1",
            edit.replace,
        ));
    }
    Some(list.into_vec())
}

/// `>>` plus the field name around the cursor. The `>>` itself stays put.
/// `name>>` is a reader and is not completed here. `=>` is not a setter.
fn field_edit(source: &str, offset: usize) -> Option<FieldEdit> {
    let bytes = source.as_bytes();
    if offset > bytes.len() {
        return None;
    }
    let mut name_start = offset;
    while name_start > 0 && is_ident_byte(bytes[name_start - 1]) {
        name_start -= 1;
    }
    if name_start < offset && !is_ident_start_byte(bytes[name_start]) {
        return None;
    }
    if name_start < 2 || bytes[name_start - 1] != b'>' || bytes[name_start - 2] != b'>' {
        return None;
    }
    // `name>>` is a reader. The setter is `>>` that does not follow an ident or `}` (`{ ... } >>`).
    if name_start >= 3 && is_ident_byte(bytes[name_start - 3]) {
        return None;
    }
    let mark = name_start - 2;
    let mut prev = mark;
    while prev > 0 && bytes[prev - 1].is_ascii_whitespace() {
        prev -= 1;
    }
    if prev > 0 && bytes[prev - 1] == b'}' {
        return None;
    }
    let mut name_end = offset;
    while name_end < bytes.len() && is_ident_byte(bytes[name_end]) {
        name_end += 1;
    }
    Some(FieldEdit {
        mark,
        name_end,
        replace: Span::new(name_start, name_end),
    })
}

fn in_body(source: &str, hash: usize) -> bool {
    let Ok(tokens) = tokenize(&source[..hash]) else {
        return false;
    };
    let before = tokens_before(&tokens, hash, None);
    matches!(walk(&before).state, Place::Body | Place::ProbePicture | Place::Record)
}

/// Unassigned `.field` names for `{ ... .| } Ctor` or `{ ... .| } >>`.
#[allow(clippy::too_many_arguments)]
pub(super) fn record_fields(
    path: &Path,
    source: &str,
    brace_open: usize,
    ctor: Option<&str>,
    seen: &[String],
    sites: Option<&[StackAt]>,
    cache: &mut WorkspaceCache,
    open: &OpenBuffers<'_>,
) -> Vec<(String, String)> {
    let module = module_around(path, source, brace_open);
    let env = field_env_from(path, module.as_ref(), cache, open);
    let filter = |items: Vec<(String, String)>| -> Vec<(String, String)> {
        items
            .into_iter()
            .filter(|(name, _)| !seen.iter().any(|have| have == name))
            .collect()
    };
    if let Some(ctor_name) = ctor {
        let bare = ctor_name.rsplit('/').next().unwrap_or(ctor_name);
        for product in &env.products {
            if let Some((_, cfields)) = product.ctors.iter().find(|(name, _)| name == bare) {
                let items = cfields
                    .iter()
                    .map(|(name, ty)| (name.clone(), plylang::ast::type_string(ty)))
                    .collect();
                return filter(items);
            }
        }
    }
    if let Some(sites) = sites {
        if let Some((stack, ctor_hint)) = stack_at_offset(sites, module.as_ref(), brace_open as u32)
        {
            if let Some(top) = top_slot(stack) {
                if let Some(fields) = fields_for(top, ctor_hint, &env) {
                    if !fields.is_empty() {
                        return filter(fields);
                    }
                }
            }
        }
    }
    // Check the record on top of stack right before `{` (handles `{ ... } >>`).
    let mut probe = String::new();
    probe.push_str(&source[..brace_open]);
    probe.push(' ');
    let marker = probe.len();
    probe.push_str("dup ");
    probe.push_str(&source[brace_open..]);
    let site = marked_site(path, &probe, marker as u32).or_else(|| {
        let mut fallback = String::new();
        fallback.push_str(&source[..brace_open]);
        fallback.push(' ');
        let fmarker = fallback.len();
        fallback.push_str("dup");
        append_close_body(&mut fallback);
        marked_site(path, &fallback, fmarker as u32)
    });
    if let Some(site) = site {
        if let Some(top) = top_slot(&site.before) {
            if let Some(fields) = fields_for(top, ctor_at(&site, false), &env) {
                if !fields.is_empty() {
                    return filter(fields);
                }
            }
        }
    }
    // Fallback to product types mentioned in the enclosing word's signature (handles
    // left-to-right `{ ... .|` before `} Ctor` has been typed!).
    filter(signature_fields_from(module.as_ref(), brace_open, &env))
}

/// Matching named-field constructors for `{ ... } |`.
pub(super) fn record_targets(
    path: &Path,
    source: &str,
    brace_open: usize,
    seen: &[String],
    cache: &mut WorkspaceCache,
    open: &OpenBuffers<'_>,
) -> Vec<(String, String)> {
    let module = module_around(path, source, brace_open);
    let env = field_env_from(path, module.as_ref(), cache, open);
    let mut out = Vec::new();
    for product in &env.products {
        for (cname, cfields) in &product.ctors {
            if cfields.is_empty() {
                continue;
            }
            if seen
                .iter()
                .all(|field| cfields.iter().any(|(name, _)| name == field))
            {
                let detail = cfields
                    .iter()
                    .map(|(n, t)| format!(".{n} {}", plylang::ast::type_string(t)))
                    .collect::<Vec<_>>()
                    .join(" ");
                out.push((cname.clone(), detail));
            }
        }
    }
    out
}

/// Fields of the one-constructor type under `>>name`. An unsolved top uses types in this def.
fn fields_at(
    path: &Path,
    source: &str,
    edit: &FieldEdit,
    sites: Option<&[StackAt]>,
    cache: &mut WorkspaceCache,
    open: &OpenBuffers<'_>,
) -> Vec<(String, String)> {
    let module = module_around(path, source, edit.mark);
    let env = field_env_from(path, module.as_ref(), cache, open);
    if let Some(sites) = sites {
        if let Some((stack, under_ctor, top_ctor)) =
            setter_stack_at_offset(sites, module.as_ref(), edit.mark as u32)
        {
            let under = under_top(stack).filter(|slot| !is_bottom(slot));
            let slot = under.or_else(|| top_slot(stack));
            let ctor = if under.is_some() {
                under_ctor
            } else {
                top_ctor
            };
            if let Some(top) = slot {
                if let Some(fields) = fields_for(top, ctor, &env) {
                    if !fields.is_empty() {
                        return fields;
                    }
                }
            }
        }
    }
    let mut probe = String::new();
    probe.push_str(&source[..edit.mark]);
    probe.push(' ');
    let marker = probe.len();
    probe.push_str("dup");
    probe.push(' ');
    probe.push_str(&source[edit.name_end..]);
    let site = marked_site(path, &probe, marker as u32).or_else(|| {
        let mut closed = probe.clone();
        append_close_body(&mut closed);
        marked_site(path, &closed, marker as u32)
    });
    if let Some(site) = site {
        // The new value is on top. The product is under it, or on top when the value is not written yet.
        let under = under_top(&site.before).filter(|slot| !is_bottom(slot));
        let slot = under.or_else(|| top_slot(&site.before));
        let ctor = ctor_at(&site, under.is_some());
        if let Some(top) = slot {
            if let Some(fields) = fields_for(top, ctor, &env) {
                return fields;
            }
            if !is_open_stack(top) {
                return Vec::new();
            }
        }
    }
    signature_fields_from(module.as_ref(), edit.mark, &env)
}

/// `name>>` for the value on top, offered while a word or a reader is being typed.
/// A setter `>>name` is handled by `field_edit` and yields nothing here.
pub(super) fn reader_fields(
    path: &Path,
    source: &str,
    offset: usize,
    parsed: Option<&Module>,
    sites: Option<&[StackAt]>,
    cache: &mut WorkspaceCache,
    open: &OpenBuffers<'_>,
) -> Vec<(String, String)> {
    let bytes = source.as_bytes();
    let end = offset.min(bytes.len());
    let mut name_start = end;
    while name_start > 0 && is_ident_byte(bytes[name_start - 1]) {
        name_start -= 1;
    }
    // The cursor may sit on the `>>` of `name>>`.
    if name_start == end && end >= 2 && bytes[end - 1] == b'>' && bytes[end - 2] == b'>' {
        name_start = end - 2;
        while name_start > 0 && is_ident_byte(bytes[name_start - 1]) {
            name_start -= 1;
        }
    }
    if name_start < end && !is_ident_start_byte(bytes[name_start]) {
        return Vec::new();
    }
    if name_start >= 2 && bytes[name_start - 1] == b'>' && bytes[name_start - 2] == b'>' {
        return Vec::new();
    }
    let mut name_end = end;
    while name_end < bytes.len() && is_ident_byte(bytes[name_end]) {
        name_end += 1;
    }
    if name_end + 1 < bytes.len() && bytes[name_end] == b'>' && bytes[name_end + 1] == b'>' {
        name_end += 2;
    }
    if let Some(sites) = sites {
        let env = field_env_from(path, parsed, cache, open);
        if let Some((stack, ctor)) = stack_at_offset(sites, parsed, name_start as u32) {
            let Some(top) = top_slot(stack) else {
                return Vec::new();
            };
            return fields_for(top, ctor, &env).unwrap_or_default();
        }
        if let Some(top) = def_input_top(parsed, name_start as u32) {
            return fields_for(&top, None, &env).unwrap_or_default();
        }
        return Vec::new();
    }
    let mut probe = String::new();
    probe.push_str(&source[..name_start]);
    let marker = probe.len();
    probe.push_str("dup ");
    probe.push_str(&source[name_end..]);
    let Some(site) = marked_site(path, &probe, marker as u32).or_else(|| {
        let mut closed = probe.clone();
        append_close_body(&mut closed);
        marked_site(path, &closed, marker as u32)
    }) else {
        return Vec::new();
    };
    let Some(top) = top_slot(&site.before) else {
        return Vec::new();
    };
    let fallback;
    let module = match parsed {
        Some(m) => Some(m),
        None => {
            fallback = module_around(path, source, name_start);
            fallback.as_ref()
        }
    };
    let env = field_env_from(path, module, cache, open);
    let ctor = ctor_at(&site, false);
    fields_for(top, ctor, &env).unwrap_or_default()
}

/// Find `(stack_before_offset, top_ctor_hint)` from cached `sites` without re-typechecking.
fn stack_at_offset<'a>(
    sites: &'a [StackAt],
    module: Option<&Module>,
    offset: u32,
) -> Option<(&'a str, Option<&'a str>)> {
    if sites.is_empty() {
        return None;
    }
    let (item_start, item_end) = enclosing_item_span(module, offset);
    // 1. Exact or narrowest site covering `offset`.
    if let Some(site) = sites
        .iter()
        .filter(|s| s.span.start <= offset && offset <= s.span.end)
        .min_by_key(|s| (s.span.end.saturating_sub(s.span.start), s.span.start))
    {
        return Some((site.before.as_str(), ctor_at(site, false)));
    }
    // 2. Closest preceding site in the same container/item with a known `after` stack.
    let container = sites
        .iter()
        .filter(|s| s.span.start >= item_start && s.span.end <= item_end)
        .filter(|s| s.span.start < offset && offset < s.span.end)
        .max_by_key(|s| s.span.start);
    let scope_start = container.map(|s| s.span.start).unwrap_or(item_start);
    let scope_end = container.map(|s| s.span.end).unwrap_or(item_end);
    if let Some(preceding) = sites
        .iter()
        .filter(|s| s.span.start >= scope_start && s.span.end <= offset && s.after.is_some())
        .max_by_key(|s| (s.span.end, s.span.start))
    {
        return preceding.after.as_deref().map(|after| (after, None));
    }
    // 3. First site at or after `offset` inside the same scope (e.g. cursor before first word).
    if let Some(first) = sites
        .iter()
        .filter(|s| s.span.start >= scope_start && s.span.end <= scope_end && s.span.start >= offset)
        .min_by_key(|s| s.span.start)
    {
        return Some((first.before.as_str(), ctor_at(first, false)));
    }
    None
}

fn setter_stack_at_offset<'a>(
    sites: &'a [StackAt],
    module: Option<&Module>,
    offset: u32,
) -> Option<(&'a str, Option<&'a str>, Option<&'a str>)> {
    if sites.is_empty() {
        return None;
    }
    let (item_start, item_end) = enclosing_item_span(module, offset);
    if let Some(site) = sites
        .iter()
        .filter(|s| s.span.start <= offset && offset <= s.span.end)
        .min_by_key(|s| (s.span.end.saturating_sub(s.span.start), s.span.start))
    {
        return Some((
            site.before.as_str(),
            ctor_at(site, true),
            ctor_at(site, false),
        ));
    }
    let container = sites
        .iter()
        .filter(|s| s.span.start >= item_start && s.span.end <= item_end)
        .filter(|s| s.span.start < offset && offset < s.span.end)
        .max_by_key(|s| s.span.start);
    let scope_start = container.map(|s| s.span.start).unwrap_or(item_start);
    if let Some(preceding) = sites
        .iter()
        .filter(|s| s.span.start >= scope_start && s.span.end <= offset && s.after.is_some())
        .max_by_key(|s| (s.span.end, s.span.start))
    {
        return preceding.after.as_deref().map(|after| (after, None, None));
    }
    None
}

fn def_input_top(module: Option<&Module>, offset: u32) -> Option<String> {
    let module = module?;
    for item in &module.items {
        if let Item::Def(def) = item {
            if def.span.start <= offset && offset <= def.span.end {
                let last = def.scheme.effect.input.items.last()?;
                return Some(plylang::ast::type_string(last));
            }
        }
    }
    None
}

fn enclosing_item_span(module: Option<&Module>, offset: u32) -> (u32, u32) {
    let Some(module) = module else {
        return (0, u32::MAX);
    };
    for item in &module.items {
        let span = match item {
            Item::Def(def) => Some(def.span),
            Item::Probe(probe) => Some(probe.span),
            Item::Instance(inst) => Some(inst.span),
            Item::Exec(terms) => terms
                .first()
                .zip(terms.last())
                .map(|(a, b)| Span::new(a.span.start as usize, b.span.end as usize)),
            _ => None,
        };
        if let Some(span) = span {
            if span.start <= offset && offset <= span.end {
                return (span.start, span.end);
            }
        }
    }
    (0, u32::MAX)
}

fn marked_site(path: &Path, source: &str, marker: u32) -> Option<StackAt> {
    stack_sites(path, source)
        .into_iter()
        .find(|site| site.span.start == marker)
}

/// `under` is the product beneath a value already written for `>>name`.
fn ctor_at(site: &StackAt, under: bool) -> Option<&str> {
    let index = if under {
        site.ctors.len().checked_sub(2)?
    } else {
        site.ctors.len().checked_sub(1)?
    };
    site.ctors.get(index)?.as_deref()
}

fn fields_for(top: &str, ctor: Option<&str>, env: &FieldEnv) -> Option<Vec<(String, String)>> {
    if let Some(ctor) = ctor {
        if let Some(fields) = fields_of_printed_ctor(top, ctor, env, 0) {
            return Some(fields);
        }
    }
    fields_of_printed(top, env, 0)
}

fn signature_fields_from(
    module: Option<&Module>,
    hash: usize,
    env: &FieldEnv,
) -> Vec<(String, String)> {
    let Some(module) = module else {
        return Vec::new();
    };
    let Some(def) = module.items.iter().rev().find_map(|item| match item {
        Item::Def(def) if def.span.start <= hash as u32 => Some(def),
        _ => None,
    }) else {
        return Vec::new();
    };
    let mut fields = Vec::new();
    collect_scheme(&def.scheme, env, &mut fields);
    fields
}

fn module_around(path: &Path, source: &str, hash: usize) -> Option<Module> {
    let mode = mode_from_path(&path.to_string_lossy());
    if let Ok(module) = parse(source, mode) {
        return Some(module);
    }
    let line_start = source[..hash]
        .rfind('\n')
        .map(|index| index + 1)
        .unwrap_or(0);
    let line_end = source[hash..]
        .find('\n')
        .map(|index| hash + index)
        .unwrap_or(source.len());
    let mut patched = String::with_capacity(source.len() + 8);
    patched.push_str(&source[..line_start]);
    patched.push_str("  dup");
    patched.push_str(&source[line_end..]);
    if let Ok(module) = parse(&patched, mode) {
        return Some(module);
    }
    let mut head = source[..line_start].to_string();
    if !head.ends_with('\n') {
        head.push('\n');
    }
    head.push_str("  dup");
    append_close_body(&mut head);
    if let Ok(module) = parse(&head, mode) {
        return Some(module);
    }
    let mut end = line_start;
    while let Some(cut) = source[..end].rfind('\n') {
        if let Ok(module) = parse(&source[..=cut], mode) {
            return Some(module);
        }
        end = cut;
    }
    None
}

fn collect_scheme(scheme: &Scheme, env: &FieldEnv, out: &mut Vec<(String, String)>) {
    collect_stack(&scheme.effect.input, env, out);
    collect_stack(&scheme.effect.output, env, out);
    for constraint in &scheme.constraints {
        for arg in &constraint.args {
            collect_type(arg, env, out);
        }
    }
}

fn collect_stack(stack: &Stack, env: &FieldEnv, out: &mut Vec<(String, String)>) {
    for item in &stack.items {
        collect_type(item, env, out);
    }
}

fn collect_type(ty: &Type, env: &FieldEnv, out: &mut Vec<(String, String)>) {
    if let Some(fields) = fields_of_type(ty, &HashMap::new(), env, 0) {
        for field in fields {
            if out.iter().any(|(name, _)| name == &field.0) {
                continue;
            }
            out.push(field);
        }
    }
    match ty {
        Type::App(_, args) => {
            for arg in args {
                collect_type(arg, env, out);
            }
        }
        Type::Fun(effect) => {
            collect_stack(&effect.input, env, out);
            collect_stack(&effect.output, env, out);
        }
        Type::Var(_) | Type::Ctor(_) => {}
    }
}

struct FieldEnv {
    products: Vec<ProductDecl>,
    synonyms: Vec<SynonymDecl>,
}

/// Data and synonyms of this file and of the modules it imports.
fn field_env_from(
    path: &Path,
    module: Option<&Module>,
    cache: &mut WorkspaceCache,
    open: &OpenBuffers<'_>,
) -> FieldEnv {
    let Some(module) = module else {
        return FieldEnv {
            products: Vec::new(),
            synonyms: Vec::new(),
        };
    };
    let (mut products, mut synonyms) = extract_module_fields(module);
    let mut visited: HashSet<PathBuf> = HashSet::new();
    let mut queue: VecDeque<(PathBuf, String)> = module
        .imports
        .iter()
        .map(|imp| (path.to_path_buf(), imp.path.clone()))
        .collect();
    while let Some((from, import_path)) = queue.pop_front() {
        if visited.len() >= 64 {
            break;
        }
        let Some(file) = cache.resolve_provider(&from, &import_path) else {
            continue;
        };
        if !visited.insert(file.clone()) {
            continue;
        }
        let Some(dep_fields) = cache.fields_of(&file, open) else {
            continue;
        };
        for product in &dep_fields.products {
            if product.opaque {
                continue;
            }
            if !products.iter().any(|have| have.name == product.name) {
                products.push(product.clone());
            }
        }
        for synonym in &dep_fields.synonyms {
            if !synonyms.iter().any(|have| have.name == synonym.name) {
                synonyms.push(synonym.clone());
            }
        }
        for child_import in &dep_fields.imports {
            queue.push_back((file.clone(), child_import.clone()));
        }
    }
    FieldEnv { products, synonyms }
}

/// `None` when the slot is still `_` or `.._`. A known non-product is an empty list.
fn fields_of_printed(ty: &str, env: &FieldEnv, depth: usize) -> Option<Vec<(String, String)>> {
    let (head, args) = split_printed(ty)?;
    if head.is_empty() {
        return Some(Vec::new());
    }
    Some(fields_of_head(&head, &args, env, depth).unwrap_or_default())
}

fn fields_of_head(
    head: &str,
    args: &[String],
    env: &FieldEnv,
    depth: usize,
) -> Option<Vec<(String, String)>> {
    if depth > 8 {
        return Some(Vec::new());
    }
    if let Some(product) = env.products.iter().find(|item| item.name == head) {
        if args.len() != product.params.len() {
            return Some(Vec::new());
        }
        let mut map = HashMap::new();
        for (param, arg) in product.params.iter().zip(args.iter()) {
            map.insert(param.clone(), arg.clone());
        }
        return Some(
            product
                .fields
                .iter()
                .map(|(name, ty)| (name.clone(), show_subst(ty, &map)))
                .collect(),
        );
    }
    if let Some(synonym) = env.synonyms.iter().find(|item| item.name == head) {
        if args.len() != synonym.params.len() {
            return Some(Vec::new());
        }
        let mut map = HashMap::new();
        for (param, arg) in synonym.params.iter().zip(args.iter()) {
            map.insert(param.clone(), arg.clone());
        }
        return fields_of_type(&synonym.rhs, &map, env, depth + 1);
    }
    None
}

fn fields_of_type(
    ty: &Type,
    map: &HashMap<String, String>,
    env: &FieldEnv,
    depth: usize,
) -> Option<Vec<(String, String)>> {
    match ty {
        Type::Var(name) | Type::Ctor(name) => {
            let shown = map.get(name).cloned().unwrap_or_else(|| name.clone());
            fields_of_printed(&shown, env, depth)
        }
        Type::App(head, args) => {
            let head = show_subst(head, map);
            if head.contains('(') || head.contains(' ') {
                return Some(Vec::new());
            }
            let args: Vec<String> = args.iter().map(|arg| show_subst(arg, map)).collect();
            Some(fields_of_head(&head, &args, env, depth).unwrap_or_default())
        }
        Type::Fun(_) => Some(Vec::new()),
    }
}

fn split_printed(ty: &str) -> Option<(String, Vec<String>)> {
    let ty = ty.trim();
    if ty == "_" || ty == ".._" {
        return None;
    }
    if let Some(inner) = ty.strip_prefix('(').and_then(|rest| rest.strip_suffix(')')) {
        if inner.contains("--") {
            return Some((String::new(), Vec::new()));
        }
        let parts = split_args(inner);
        let Some(head) = parts.first() else {
            return Some((String::new(), Vec::new()));
        };
        if head.is_empty() || head.starts_with('(') {
            return Some((String::new(), Vec::new()));
        }
        return Some((head.clone(), parts.into_iter().skip(1).collect()));
    }
    if ty.contains(' ') || ty.contains('(') {
        return Some((String::new(), Vec::new()));
    }
    Some((ty.to_string(), Vec::new()))
}

fn split_args(text: &str) -> Vec<String> {
    let bytes = text.as_bytes();
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0;
    for (index, byte) in bytes.iter().enumerate() {
        match byte {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b' ' if depth == 0 => {
                if index > start {
                    let part = text[start..index].trim();
                    if !part.is_empty() {
                        parts.push(part.to_string());
                    }
                }
                start = index + 1;
            }
            _ => {}
        }
    }
    if start < bytes.len() {
        let part = text[start..].trim();
        if !part.is_empty() {
            parts.push(part.to_string());
        }
    }
    parts
}

fn show_subst(ty: &Type, map: &HashMap<String, String>) -> String {
    match ty {
        Type::Var(name) | Type::Ctor(name) => {
            map.get(name).cloned().unwrap_or_else(|| name.clone())
        }
        Type::App(head, args) => {
            let mut out = format!("({}", show_subst(head, map));
            for arg in args {
                out.push(' ');
                out.push_str(&show_subst(arg, map));
            }
            out.push(')');
            out
        }
        Type::Fun(effect) => format!("({})", show_effect(effect, map)),
    }
}

fn show_effect(effect: &StackEffect, map: &HashMap<String, String>) -> String {
    let input = show_stack(&effect.input, map);
    let output = show_stack(&effect.output, map);
    let mut out = if input.is_empty() && output.is_empty() {
        "--".to_string()
    } else if input.is_empty() {
        format!("-- {output}")
    } else if output.is_empty() {
        format!("{input} --")
    } else {
        format!("{input} -- {output}")
    };
    if let Some(effects) = &effect.effects {
        out.push_str(" ! ");
        if effects.labels.is_empty() && effects.tail.is_none() {
            out.push_str("{}");
        } else {
            out.push_str("{ ");
            out.push_str(&effects.labels.join(", "));
            if let Some(name) = &effects.tail {
                if !effects.labels.is_empty() {
                    out.push(' ');
                }
                out.push_str("| ");
                out.push_str(name);
            }
            out.push_str(" }");
        }
    }
    out
}

fn show_stack(stack: &Stack, map: &HashMap<String, String>) -> String {
    let mut parts = Vec::new();
    match &stack.tail {
        StackTail::Implicit => {}
        StackTail::Empty => parts.push(".".to_string()),
        StackTail::Var(name) => parts.push(format!("..{name}")),
    }
    for item in &stack.items {
        parts.push(show_subst(item, map));
    }
    parts.join(" ")
}

fn top_slot(stack: &str) -> Option<&str> {
    let bytes = stack.as_bytes();
    let mut depth = 0i32;
    let mut start = 0;
    let mut last = None;
    for (index, byte) in bytes.iter().enumerate() {
        match byte {
            b'{' | b'(' => depth += 1,
            b'}' | b')' => depth -= 1,
            b' ' if depth == 0 => {
                if index > start {
                    last = Some(&stack[start..index]);
                }
                start = index + 1;
            }
            _ => {}
        }
    }
    if start < bytes.len() {
        last = Some(&stack[start..]);
    }
    last.map(str::trim).filter(|slot| !slot.is_empty())
}

/// The slot under the top. `>>name` reads the product there: the new value is on top.
fn under_top(stack: &str) -> Option<&str> {
    let bytes = stack.as_bytes();
    let mut depth = 0i32;
    let mut start = 0;
    let mut previous = None;
    let mut last = None;
    for (index, byte) in bytes.iter().enumerate() {
        match byte {
            b'{' | b'(' => depth += 1,
            b'}' | b')' => depth -= 1,
            b' ' if depth == 0 => {
                if index > start {
                    previous = last;
                    last = Some(&stack[start..index]);
                }
                start = index + 1;
            }
            _ => {}
        }
    }
    if start < bytes.len() {
        previous = last;
    }
    previous.map(str::trim).filter(|slot| !slot.is_empty())
}

fn is_open_stack(top: &str) -> bool {
    top == "_" || top == ".._"
}

fn is_bottom(slot: &str) -> bool {
    slot == "." || slot == ".." || slot.starts_with("..")
}

fn fields_of_printed_ctor(
    ty: &str,
    ctor: &str,
    env: &FieldEnv,
    depth: usize,
) -> Option<Vec<(String, String)>> {
    let (head, args) = split_printed(ty)?;
    if head.is_empty() {
        return Some(Vec::new());
    }
    fields_of_ctor(&head, &args, ctor, env, depth)
}

fn fields_of_ctor(
    head: &str,
    args: &[String],
    ctor: &str,
    env: &FieldEnv,
    depth: usize,
) -> Option<Vec<(String, String)>> {
    if depth > 8 {
        return Some(Vec::new());
    }
    if let Some(product) = env.products.iter().find(|item| item.name == head) {
        if args.len() != product.params.len() {
            return Some(Vec::new());
        }
        let mut map = HashMap::new();
        for (param, arg) in product.params.iter().zip(args.iter()) {
            map.insert(param.clone(), arg.clone());
        }
        let (_, fields) = product.ctors.iter().find(|(name, _)| name == ctor)?;
        return Some(
            fields
                .iter()
                .map(|(name, ty)| (name.clone(), show_subst(ty, &map)))
                .collect(),
        );
    }
    if let Some(synonym) = env.synonyms.iter().find(|item| item.name == head) {
        if args.len() != synonym.params.len() {
            return Some(Vec::new());
        }
        let mut map = HashMap::new();
        for (param, arg) in synonym.params.iter().zip(args.iter()) {
            map.insert(param.clone(), arg.clone());
        }
        return fields_of_type_ctor(&synonym.rhs, &map, ctor, env, depth + 1);
    }
    None
}

fn fields_of_type_ctor(
    ty: &Type,
    map: &HashMap<String, String>,
    ctor: &str,
    env: &FieldEnv,
    depth: usize,
) -> Option<Vec<(String, String)>> {
    match ty {
        Type::Var(name) | Type::Ctor(name) => {
            let shown = map.get(name).cloned().unwrap_or_else(|| name.clone());
            fields_of_printed_ctor(&shown, ctor, env, depth)
        }
        Type::App(head, args) => {
            let head = show_subst(head, map);
            if head.contains('(') || head.contains(' ') {
                return Some(Vec::new());
            }
            let args: Vec<String> = args.iter().map(|arg| show_subst(arg, map)).collect();
            fields_of_ctor(&head, &args, ctor, env, depth)
        }
        Type::Fun(_) => Some(Vec::new()),
    }
}

fn append_close_body(source: &mut String) {
    let mut delims: Vec<char> = Vec::new();
    if let Ok(tokens) = tokenize(source) {
        let mut i = 0;
        while i < tokens.len() {
            let tok = &tokens[i];
            match tok.kind {
                TokenKind::LParen => delims.push(')'),
                TokenKind::LBrack => delims.push(']'),
                TokenKind::LBrace => delims.push('}'),
                TokenKind::LAngle => delims.push('>'),
                TokenKind::RParen if delims.last() == Some(&')') => {
                    delims.pop();
                }
                TokenKind::RBrack if delims.last() == Some(&']') => {
                    delims.pop();
                }
                TokenKind::RBrace if delims.last() == Some(&'}') => {
                    delims.pop();
                }
                TokenKind::RAngle => {
                    if i > 0
                        && matches!(tokens[i - 1].kind, TokenKind::RBrace)
                        && tokens.get(i + 1).is_some_and(|next| {
                            matches!(next.kind, TokenKind::RAngle)
                                && tok.span.end == next.span.start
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
    }
    source.push(' ');
    for close in delims.into_iter().rev() {
        if close == '}' {
            source.push_str("} >> ");
        } else {
            source.push(close);
            source.push(' ');
        }
    }
    source.push_str("\n;\n");
}

fn is_ident_start_byte(byte: u8) -> bool {
    byte.is_ascii_alphabetic() || byte == b'_'
}

fn is_ident_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}
