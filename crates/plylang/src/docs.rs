//! Package documentation. The page copies declaration comments.
//! The only words this pass adds are `Types`, `Classes`, `Instances`, `Words`, and `Re-exports`.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::ast::{
    Class, Constraint, CtorField, Data, Def, EffectRow, Exports, Instance, Item, MethodSig, Module,
    Scheme, Stack, StackEffect, StackTail, Synonym, TermNode, Type, Var,
};
use crate::build::{
    io_error, located, module_path_of, open_package, os_error, walk_ply, BuildError,
};
use crate::codes::Error;
use crate::parser::parse;
use crate::paths::ParseMode;

/// Write `DOCS.md` in the package root, or `out` when it is set.
/// When `package.json` defines `"exports"`, only exported modules are included;
/// use [`write_docs_with`] with `all = true` to include internal modules too.
pub fn write_docs(dir: &Path, out: Option<&Path>) -> Result<(), BuildError> {
    write_docs_with(dir, out, false)
}

/// Like [`write_docs`], with `all = true` documenting every source module even
/// when `package.json` defines `"exports"`.
pub fn write_docs_with(dir: &Path, out: Option<&Path>, all: bool) -> Result<(), BuildError> {
    let package = open_package(dir)?;
    let markdown = render(&package, all)?;
    let dest = match out {
        Some(path) => path.to_path_buf(),
        None => package.root.join("DOCS.md"),
    };
    if let Some(parent) = dest.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|error| os_error(parent, error))?;
        }
    }
    fs::write(&dest, markdown).map_err(|error| os_error(&dest, error))
}

/// Extract a source module path from a `package.json` `exports` ply target like
/// `./dist/Html/Document.d.ply` -> `Html/Document`.
fn exported_module_path(out_rel: &str, target: &str) -> Option<String> {
    let target = target.strip_prefix("./").unwrap_or(target);
    let out = out_rel.trim_start_matches("./").trim_end_matches('/');
    let rest = if out.is_empty() || out == "." {
        target
    } else {
        target.strip_prefix(out)?.strip_prefix('/')?
    };
    let module = rest
        .strip_suffix(".d.ply")
        .or_else(|| rest.strip_suffix(".ply"))?;
    if module.is_empty() {
        None
    } else {
        Some(module.to_string())
    }
}

fn render(package: &crate::build::Package, all: bool) -> Result<String, BuildError> {
    if !package.source.is_dir() {
        return Err(io_error(&package.source, Error::SourceDirectoryNotFound));
    }
    let mut exported_modules: HashSet<String> = HashSet::new();
    let mut root_from_exports: Option<String> = None;
    for (key, target) in &package.exports {
        if let Some(mod_path) = exported_module_path(&package.out_rel, target) {
            if key == "." {
                root_from_exports = Some(mod_path.clone());
            }
            exported_modules.insert(mod_path);
        }
    }
    let entry_module = root_from_exports.or_else(|| package.entry.clone());
    let filter_exports = !all && !exported_modules.is_empty();

    let mut files = Vec::new();
    walk_ply(&package.source, &package.out, &mut files)
        .map_err(|error| os_error(&package.source, error))?;
    let mut pages = Vec::new();
    for file in files {
        let module_path = module_path_of(&package.source, &file);
        if filter_exports && !exported_modules.contains(&module_path) {
            continue;
        }
        let source = fs::read_to_string(&file).map_err(|error| os_error(&file, error))?;
        let module =
            parse(&source, ParseMode::Source).map_err(|error| located(&file, &source, error))?;
        if let Err(message) = crate::paths::module_name_from_path(&format!("{module_path}.ply")) {
            return Err(located(
                &file,
                &source,
                crate::diagnostic::Diagnostic::new(module.span, message),
            ));
        }
        let description =
            module_description(&source).map_err(|error| located(&file, &source, error))?;
        let is_entry = entry_module.as_deref() == Some(module_path.as_str());
        pages.push(Page {
            path: module_path,
            file,
            description,
            module,
            is_entry,
        });
    }
    pages.sort_by(|left, right| {
        let depth = |path: &str| path.matches('/').count();
        (!left.is_entry)
            .cmp(&(!right.is_entry))
            .then_with(|| depth(&left.path).cmp(&depth(&right.path)))
            .then_with(|| left.path.cmp(&right.path))
    });
    Ok(render_pages(package.name.as_deref(), &pages))
}

struct Page {
    path: String,
    file: PathBuf,
    description: String,
    module: Module,
    is_entry: bool,
}

struct ItemDoc {
    name: String,
    signature: String,
    doc: String,
    examples: String,
}

struct ClassDoc {
    name: String,
    head: String,
    doc: String,
    methods: Vec<MethodDoc>,
    examples: String,
}

struct MethodDoc {
    signature: String,
    doc: String,
}

struct PageIndex {
    /// Canonical (or raw) file path -> `(short_label, heading_anchor)`.
    by_file: HashMap<PathBuf, (String, String)>,
}

impl PageIndex {
    fn lookup(&self, file: &Path) -> Option<&(String, String)> {
        if let Some(hit) = self.by_file.get(file) {
            return Some(hit);
        }
        let canon = fs::canonicalize(file).ok()?;
        self.by_file.get(&canon)
    }
}

fn render_pages(package_name: Option<&str>, pages: &[Page]) -> String {
    let entry_under_root = package_name.is_some() && pages.first().is_some_and(|p| p.is_entry);
    let mut seen = HashMap::new();
    let headings: Vec<(String, String)> = pages
        .iter()
        .map(|page| {
            let title = if entry_under_root && page.is_entry {
                package_name.unwrap().to_string()
            } else {
                import_path(package_name, &page.path)
            };
            let anchor = anchor(&title, &mut seen);
            (title, anchor)
        })
        .collect();

    let mut by_file = HashMap::new();
    for (page, (title, anchor)) in pages.iter().zip(&headings) {
        let label = if entry_under_root && page.is_entry {
            title.clone()
        } else {
            page.path.clone()
        };
        let entry = (label, anchor.clone());
        by_file.insert(page.file.clone(), entry.clone());
        if let Ok(canon) = fs::canonicalize(&page.file) {
            by_file.insert(canon, entry);
        }
    }
    let page_index = PageIndex { by_file };

    let mut out = String::new();
    if let Some(name) = package_name {
        out.push_str("# ");
        out.push_str(name);
        out.push_str("\n\n");
    }

    if entry_under_root {
        let entry_page = &pages[0];
        push_prose(&mut out, &entry_page.description);
        if pages.len() > 1 {
            for (page, (_, anchor)) in pages[1..].iter().zip(&headings[1..]) {
                out.push_str("- [");
                out.push_str(&page.path);
                out.push_str("](#");
                out.push_str(anchor);
                out.push_str(")\n");
            }
            out.push('\n');
        }
        render_page_body(&mut out, entry_page, &page_index);
        for (page, (title, _)) in pages[1..].iter().zip(&headings[1..]) {
            out.push_str("---\n\n");
            render_page(&mut out, title, page, &page_index);
        }
        return out;
    }

    // Omit a redundant single-module table of contents.
    if pages.len() > 1 {
        for (page, (_, anchor)) in pages.iter().zip(&headings) {
            out.push_str("- [");
            out.push_str(&page.path);
            out.push_str("](#");
            out.push_str(anchor);
            out.push_str(")\n");
        }
        out.push('\n');
    }
    for (index, page) in pages.iter().enumerate() {
        if index > 0 {
            out.push_str("---\n\n");
        }
        let (title, _) = &headings[index];
        render_page(&mut out, title, page, &page_index);
    }
    out
}

fn render_page(out: &mut String, title: &str, page: &Page, page_index: &PageIndex) {
    out.push_str("## ");
    out.push_str(title);
    out.push_str("\n\n");
    push_prose(out, &page.description);
    render_page_body(out, page, page_index);
}

fn render_page_body(out: &mut String, page: &Page, page_index: &PageIndex) {
    let mut types: Vec<ItemDoc> = Vec::new();
    let mut classes: Vec<ClassDoc> = Vec::new();
    let mut instances = Vec::new();
    let mut words: Vec<ItemDoc> = Vec::new();
    let mut reexports: Vec<(String, String, Vec<String>)> = Vec::new();

    let local_examples = crate::examples::collect_examples(&page.module);
    let local_ex = |name: &str| -> String {
        local_examples
            .get(name)
            .map(|probes| crate::examples::format_examples_block(probes))
            .unwrap_or_default()
    };

    for item in &page.module.items {
        match item {
            Item::Data(data) if docs_data(&page.module, data) => types.push(ItemDoc {
                examples: local_ex(&data.name),
                name: data.name.clone(),
                signature: format_data(data),
                doc: data.doc.clone(),
            }),
            Item::Synonym(synonym) if docs_name(&page.module, &synonym.name) => {
                types.push(ItemDoc {
                    examples: local_ex(&synonym.name),
                    name: synonym.name.clone(),
                    signature: format_synonym(synonym),
                    doc: synonym.doc.clone(),
                })
            }
            Item::Class(class) if docs_class(&page.module, class) => {
                push_class(&mut classes, class, local_ex(&class.name));
            }
            Item::Instance(instance) => {
                push_instance(&mut instances, instance);
            }
            Item::Def(def) if docs_def(&page.module, def) => words.push(ItemDoc {
                examples: local_ex(&def.name),
                name: def.name.clone(),
                signature: format_word(def),
                doc: def.doc.clone(),
            }),
            Item::Var(var) if docs_name(&page.module, &var.name) => words.push(ItemDoc {
                examples: local_ex(&var.name),
                name: var.name.clone(),
                signature: format_var(var),
                doc: var.doc.clone(),
            }),
            Item::Exec(terms) => {
                for term in terms {
                    match &term.node {
                        TermNode::LocalDef(def) if docs_def(&page.module, def) => {
                            words.push(ItemDoc {
                                examples: local_ex(&def.name),
                                name: def.name.clone(),
                                signature: format_word(def),
                                doc: def.doc.clone(),
                            })
                        }
                        TermNode::VarDecl {
                            name,
                            ty: Some(ty),
                            mutable,
                            doc,
                            ..
                        } if docs_name(&page.module, name) => {
                            let dir = if *mutable { ".var" } else { ".val" };
                            words.push(ItemDoc {
                                examples: local_ex(name),
                                name: name.clone(),
                                signature: format!("{dir} {name} ( {} ) ;", format_type(ty)),
                                doc: doc.clone(),
                            })
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    if page.module.has_exports() {
        append_published(
            &page.file,
            &page.module,
            page_index,
            &mut types,
            &mut classes,
            &mut words,
            &mut reexports,
        );
    }
    render_group(out, "Types", &types);
    render_classes(out, &classes);
    render_instances(out, &instances);
    render_group(out, "Words", &words);
    render_reexports(out, &reexports);
}

fn docs_name(module: &Module, name: &str) -> bool {
    match &module.exports {
        Exports::List(list) => list.has(name),
        Exports::Closed => false,
    }
}

fn docs_data(module: &Module, data: &Data) -> bool {
    docs_name(module, &data.name) || data.ctors.iter().any(|ctor| docs_name(module, &ctor.name))
}

fn docs_class(module: &Module, class: &Class) -> bool {
    docs_name(module, &class.name)
        || class
            .methods
            .iter()
            .any(|method| docs_name(module, &method.name))
}

fn docs_def(module: &Module, def: &Def) -> bool {
    match &module.exports {
        Exports::List(list) => list.has(&def.name),
        Exports::Closed => false,
    }
}

fn append_published(
    file: &Path,
    module: &Module,
    page_index: &PageIndex,
    types: &mut Vec<ItemDoc>,
    classes: &mut Vec<ClassDoc>,
    words: &mut Vec<ItemDoc>,
    reexports: &mut Vec<(String, String, Vec<String>)>,
) {
    let mut load_names = |from: &Path, path: &str| crate::build::load_surface(from, path);
    let names = crate::surface::public_names_deep(module, file, &mut load_names);
    let mut seen = HashSet::new();
    for item in types.iter().chain(words.iter()) {
        seen.insert(item.name.clone());
    }
    for class in classes.iter() {
        seen.insert(class.name.clone());
    }
    for item in &module.items {
        match item {
            Item::Data(data) if docs_data(module, data) => {
                for ctor in &data.ctors {
                    seen.insert(ctor.name.clone());
                }
            }
            Item::Class(class) if docs_class(module, class) => {
                for method in &class.methods {
                    seen.insert(method.name.clone());
                }
            }
            _ => {}
        }
    }

    let mut provider_examples: HashMap<PathBuf, HashMap<String, String>> = HashMap::new();
    let mut provider_ex = |provider_file: &Path, item_name: &str| -> String {
        let entry = provider_examples
            .entry(provider_file.to_path_buf())
            .or_insert_with(|| {
                crate::build::read_module(provider_file)
                    .map(|m| {
                        crate::examples::collect_examples(&m)
                            .into_iter()
                            .map(|(k, probes)| (k, crate::examples::format_examples_block(&probes)))
                            .collect()
                    })
                    .unwrap_or_default()
            });
        entry.get(item_name).cloned().unwrap_or_default()
    };

    let self_canon = fs::canonicalize(file).unwrap_or_else(|_| file.to_path_buf());
    for name in names {
        if !seen.insert(name.clone()) {
            continue;
        }
        let mut load = |from: &Path, path: &str| crate::build::load_surface(from, path);
        let Some((provider_file, found)) = crate::surface::lookup(module, file, &name, &mut load)
        else {
            continue;
        };
        let provider_canon =
            fs::canonicalize(&provider_file).unwrap_or_else(|_| provider_file.clone());
        if provider_canon != self_canon {
            if let Some((mod_label, mod_anchor)) = page_index.lookup(&provider_file) {
                push_reexport(reexports, mod_label, mod_anchor, &name);
                continue;
            }
            if let Some((mod_label, mod_anchor)) =
                find_documented_reexport_source(file, module, &name, page_index)
            {
                push_reexport(reexports, mod_label, mod_anchor, &name);
                continue;
            }
        }
        match found {
            crate::surface::Found::Data(data) => {
                if types.iter().any(|have| have.name == data.name) {
                    continue;
                }
                seen.insert(data.name.clone());
                types.push(ItemDoc {
                    examples: provider_ex(&provider_file, &data.name),
                    name: data.name.clone(),
                    signature: format_data(&data),
                    doc: data.doc.clone(),
                });
            }
            crate::surface::Found::Synonym(synonym) => {
                types.push(ItemDoc {
                    examples: provider_ex(&provider_file, &synonym.name),
                    name: synonym.name.clone(),
                    signature: format_synonym(&synonym),
                    doc: synonym.doc.clone(),
                });
            }
            crate::surface::Found::Class(class) => {
                if classes.iter().any(|have| have.name == class.name) {
                    continue;
                }
                seen.insert(class.name.clone());
                for method in &class.methods {
                    seen.insert(method.name.clone());
                }
                let ex = provider_ex(&provider_file, &class.name);
                push_class(classes, &class, ex);
            }
            crate::surface::Found::Def(def) => {
                words.push(ItemDoc {
                    examples: provider_ex(&provider_file, &def.name),
                    name: def.name.clone(),
                    signature: format_word(&def),
                    doc: def.doc.clone(),
                });
            }
            crate::surface::Found::Var(var) => {
                words.push(ItemDoc {
                    examples: provider_ex(&provider_file, &var.name),
                    name: var.name.clone(),
                    signature: format_var(&var),
                    doc: var.doc.clone(),
                });
            }
        }
    }
}

fn find_documented_reexport_source<'a>(
    file: &Path,
    module: &Module,
    name: &str,
    page_index: &'a PageIndex,
) -> Option<&'a (String, String)> {
    let listed = docs_name(module, name);
    for import in &module.imports {
        if !import.reexport && !listed {
            continue;
        }
        let Some(remote) = import.remote_of(name) else {
            continue;
        };
        let Some((dep_file, dep_mod)) = crate::build::load_surface(file, &import.path) else {
            continue;
        };
        let mut load = |from: &Path, path: &str| crate::build::load_surface(from, path);
        if crate::surface::lookup(&dep_mod, &dep_file, remote, &mut load).is_some() {
            if let Some(hit) = page_index.lookup(&dep_file) {
                return Some(hit);
            }
        }
    }
    None
}

fn push_reexport(
    reexports: &mut Vec<(String, String, Vec<String>)>,
    label: &str,
    anchor: &str,
    name: &str,
) {
    if let Some((_, _, list)) = reexports.iter_mut().find(|(_, a, _)| a == anchor) {
        if !list.iter().any(|have| have == name) {
            list.push(name.to_string());
        }
        return;
    }
    reexports.push((
        label.to_string(),
        anchor.to_string(),
        vec![name.to_string()],
    ));
}

fn render_group(out: &mut String, title: &str, items: &[ItemDoc]) {
    if items.is_empty() {
        return;
    }
    out.push_str("### ");
    out.push_str(title);
    out.push_str("\n\n");
    for item in items {
        render_item(out, &item.name, &item.signature, &item.doc, &item.examples);
    }
}

fn render_classes(out: &mut String, classes: &[ClassDoc]) {
    if classes.is_empty() {
        return;
    }
    out.push_str("### Classes\n\n");
    for class in classes {
        render_item(out, &class.name, &class.head, &class.doc, "");
        if !class.methods.is_empty() {
            for method in &class.methods {
                render_method_bullet(out, method);
            }
            out.push('\n');
        }
        render_examples(out, &class.examples);
    }
}

fn render_method_bullet(out: &mut String, method: &MethodDoc) {
    out.push_str("- `");
    out.push_str(&method.signature);
    out.push('`');
    if !method.doc.is_empty() {
        let mut lines = method.doc.lines();
        if let Some(first) = lines.next() {
            out.push_str(" — ");
            out.push_str(first);
        }
        for line in lines {
            out.push('\n');
            if !line.is_empty() {
                out.push_str("  ");
                out.push_str(line);
            }
        }
    }
    out.push('\n');
}

fn render_instances(out: &mut String, heads: &[String]) {
    if heads.is_empty() {
        return;
    }
    out.push_str("### Instances\n\n");
    for head in heads {
        out.push_str("- `");
        out.push_str(head);
        out.push_str("`\n");
    }
    out.push('\n');
}

fn render_reexports(out: &mut String, reexports: &[(String, String, Vec<String>)]) {
    if reexports.is_empty() {
        return;
    }
    out.push_str("### Re-exports\n\n");
    for (label, anchor, names) in reexports {
        out.push_str("- [");
        out.push_str(label);
        out.push_str("](#");
        out.push_str(anchor);
        out.push_str("): ");
        for (index, name) in names.iter().enumerate() {
            if index > 0 {
                out.push_str(", ");
            }
            out.push('`');
            out.push_str(name);
            out.push('`');
        }
        out.push('\n');
    }
    out.push('\n');
}

fn render_item(out: &mut String, name: &str, signature: &str, doc: &str, examples: &str) {
    if signature.contains('\n') {
        out.push_str("#### ");
        out.push_str(name);
        out.push_str("\n\n```ply\n");
        out.push_str(signature);
        out.push_str("\n```\n\n");
    } else {
        out.push_str("#### `");
        out.push_str(signature);
        out.push_str("`\n\n");
    }
    push_prose(out, doc);
    render_examples(out, examples);
}

fn render_examples(out: &mut String, examples: &str) {
    if examples.is_empty() {
        return;
    }
    out.push_str("```ply\n");
    out.push_str(examples);
    out.push_str("\n```\n\n");
}

fn push_prose(out: &mut String, doc: &str) {
    if doc.is_empty() {
        return;
    }
    out.push_str(doc);
    out.push_str("\n\n");
}

fn import_path(package_name: Option<&str>, module_path: &str) -> String {
    match package_name {
        Some(name) => format!("{name}/{module_path}"),
        None => module_path.to_string(),
    }
}

/// A leading `''` block with a blank line after it. A block glued to the
/// next declaration stays on that declaration.
fn module_description(source: &str) -> Result<String, crate::diagnostic::Diagnostic> {
    let mut lines = Vec::new();
    let mut iter = source.lines().peekable();
    while let Some(line) = iter.peek() {
        if line.trim().is_empty() {
            iter.next();
        } else {
            break;
        }
    }
    while let Some(line) = iter.peek() {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("''") {
            let text = rest.strip_prefix(' ').unwrap_or(rest);
            lines.push(text.to_string());
            iter.next();
        } else {
            break;
        }
    }
    if lines.is_empty() {
        return Ok(String::new());
    }
    match iter.peek() {
        None => Ok(join_doc(&lines)),
        Some(next) if next.trim().is_empty() => Ok(join_doc(&lines)),
        Some(_) => Ok(String::new()),
    }
}

fn join_doc(lines: &[String]) -> String {
    if lines.iter().all(|line| line.is_empty()) {
        String::new()
    } else {
        lines.join("\n")
    }
}

// --- Ply v3 signature formatters for documentation ---

fn format_var(var: &Var) -> String {
    let dir = if var.mutable { ".var" } else { ".val" };
    format!("{dir} {} ( {} ) ;", var.name, format_type(&var.ty))
}

fn format_word(def: &Def) -> String {
    let dir = if def.vis.foreign { ".foreign" } else { ".def" };
    format!("{dir} {} ( {} ) ;", def.name, format_scheme(&def.scheme))
}

fn format_data(data: &Data) -> String {
    let params = if data.params.is_empty() {
        String::new()
    } else {
        format!(" {}", data.params.join(" "))
    };
    if data.foreign {
        return format!(".foreign {}{params} ;", data.name);
    }
    if data.opaque {
        return format!("..opaque {}{params} ;", data.name);
    }
    if data.newtype {
        if let Some(ctor) = data.ctors.first() {
            let inner = format_type(&ctor.fields[0].ty);
            if ctor.name == data.name {
                return format!(".newtype {}{params} = {inner} ;", data.name);
            }
            return format!(
                ".newtype {}{params} | {} {inner} ;",
                data.name, ctor.name
            );
        }
        return format!(".newtype {}{params} ;", data.name);
    }
    let mut out = format!(".data {}{params}", data.name);
    if data.ctors.len() == 1
        && data.ctors[0].name == data.name
        && !data.ctors[0].fields.is_empty()
        && data.ctors[0].fields.iter().all(|f| f.name.is_some())
    {
        format_ctor_fields(&mut out, &data.ctors[0].fields);
    } else {
        for ctor in &data.ctors {
            out.push_str(" | ");
            out.push_str(&ctor.name);
            format_ctor_fields(&mut out, &ctor.fields);
        }
    }
    out.push_str(" ;");
    out
}

fn format_ctor_fields(out: &mut String, fields: &[CtorField]) {
    if fields.iter().any(|field| field.name.is_some()) {
        for field in fields {
            out.push_str(" .");
            out.push_str(field.name.as_deref().unwrap_or("_"));
            out.push(' ');
            out.push_str(&format_type(&field.ty));
        }
        return;
    }
    for field in fields {
        out.push(' ');
        out.push_str(&format_type(&field.ty));
    }
}

fn format_synonym(synonym: &Synonym) -> String {
    let params = if synonym.params.is_empty() {
        String::new()
    } else {
        format!(" {}", synonym.params.join(" "))
    };
    format!(
        ".alias {}{params} = {} ;",
        synonym.name,
        format_type(&synonym.rhs)
    )
}

fn push_class(classes: &mut Vec<ClassDoc>, class: &Class, examples: String) {
    if classes.iter().any(|have| have.name == class.name) {
        return;
    }
    let methods = class
        .methods
        .iter()
        .map(|method| MethodDoc {
            signature: format_method_line(class, method),
            doc: method.doc.clone(),
        })
        .collect();
    classes.push(ClassDoc {
        name: class.name.clone(),
        head: format_class_head(class),
        doc: class.doc.clone(),
        methods,
        examples,
    });
}

fn format_method_line(class: &Class, method: &MethodSig) -> String {
    let mut scheme = method.scheme.clone();
    scheme.constraints.insert(
        0,
        Constraint {
            class_name: class.name.clone(),
            args: class
                .params
                .iter()
                .map(|param| Type::Var(param.clone()))
                .collect(),
        },
    );
    format!(".{} ( {} )", method.name, format_scheme(&scheme))
}

/// The class header, without its methods. Methods render as a bullet list under the class.
fn format_class_head(class: &Class) -> String {
    let mut out = String::from(".class ");
    if !class.supers.is_empty() {
        format_constraints(&mut out, &class.supers);
        out.push_str(" => ");
    }
    out.push_str(&class.name);
    if !class.params.is_empty() {
        out.push(' ');
        out.push_str(&class.params.join(" "));
    }
    out.push_str(" ;");
    out
}

fn format_constraints(out: &mut String, constraints: &[Constraint]) {
    for (index, constraint) in constraints.iter().enumerate() {
        if index > 0 {
            out.push_str(", ");
        }
        out.push_str(&constraint.class_name);
        for arg in &constraint.args {
            out.push(' ');
            out.push_str(&format_type(arg));
        }
    }
}

fn format_scheme(scheme: &Scheme) -> String {
    let mut out = String::new();
    if !scheme.vars.is_empty() {
        out.push_str(&scheme.vars.join(" "));
        out.push_str(". ");
    }
    if !scheme.constraints.is_empty() {
        format_constraints(&mut out, &scheme.constraints);
        out.push_str(" => ");
    }
    out.push_str(&format_effect(&scheme.effect));
    out
}

fn format_effect(effect: &StackEffect) -> String {
    let input = format_stack(&effect.input);
    let output = format_stack(&effect.output);
    let mut out = match (input.is_empty(), output.is_empty()) {
        (true, true) => "--".to_string(),
        (true, false) => format!("-- {output}"),
        (false, true) => format!("{input} --"),
        (false, false) => format!("{input} -- {output}"),
    };
    if let Some(effects) = &effect.effects {
        out.push_str(" ! ");
        out.push_str(&format_effect_row(effects));
    }
    out
}

fn format_stack(stack: &Stack) -> String {
    let mut parts = Vec::new();
    match &stack.tail {
        StackTail::Implicit => {}
        StackTail::Empty => parts.push(".".to_string()),
        StackTail::Var(name) => parts.push(format!("..{name}")),
    }
    for item in &stack.items {
        parts.push(format_type(item));
    }
    parts.join(" ")
}

fn format_type(ty: &Type) -> String {
    match ty {
        Type::Var(name) | Type::Ctor(name) => name.clone(),
        Type::App(head, args) => {
            let mut out = format!("( {}", format_type(head));
            for arg in args {
                out.push(' ');
                out.push_str(&format_type(arg));
            }
            out.push_str(" )");
            out
        }
        Type::Fun(effect) => format!("( {} )", format_effect(effect)),
    }
}

fn format_effect_row(row: &EffectRow) -> String {
    if row.labels.is_empty() && row.tail.is_none() {
        return "{}".to_string();
    }
    let mut out = String::from("{ ");
    out.push_str(&row.labels.join(", "));
    if let Some(name) = &row.tail {
        if !row.labels.is_empty() {
            out.push(' ');
        }
        out.push_str("| ");
        out.push_str(name);
    }
    out.push_str(" }");
    out
}

/// One entry per class written on this `#`. `Comparable, Sortable Bool` is two entries.
fn push_instance(instances: &mut Vec<String>, instance: &Instance) {
    let mut prefix = String::new();
    if !instance.constraints.is_empty() {
        format_constraints(&mut prefix, &instance.constraints);
        prefix.push_str(" => ");
    }
    let mut tail = String::new();
    for arg in &instance.args {
        tail.push(' ');
        tail.push_str(&format_type(arg));
    }
    for name in &instance.class_names {
        let mut head = prefix.clone();
        head.push_str(name);
        head.push_str(&tail);
        if instances.iter().any(|have| have == &head) {
            continue;
        }
        instances.push(head);
    }
}

fn anchor(title: &str, seen: &mut HashMap<String, usize>) -> String {
    let mut slug = String::new();
    for ch in title.chars() {
        if ch.is_ascii_alphanumeric() {
            slug.push(ch.to_ascii_lowercase());
        } else if ch == ' ' || ch == '-' {
            slug.push('-');
        }
    }
    let slug = slug.trim_matches('-').to_string();
    let slug = if slug.is_empty() {
        "section".to_string()
    } else {
        slug
    };
    let count = seen.entry(slug.clone()).or_insert(0);
    let anchor = if *count == 0 {
        slug
    } else {
        format!("{slug}-{count}")
    };
    *count += 1;
    anchor
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;
    use std::time::{SystemTime, UNIX_EPOCH};

    use super::{write_docs, write_docs_with};

    struct Temp(PathBuf);

    impl Temp {
        fn new(label: &str) -> Self {
            let nanos = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let path = std::env::temp_dir().join(format!(
                "plylang-docs-{label}-{}-{nanos}",
                std::process::id()
            ));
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

    fn package_json(name: &str) -> String {
        format!(
            r#"{{
  "name": "{name}",
  "ply": {{ "source": "src", "out": "dist", "language": 3 }}
}}"#
        )
    }

    #[test]
    fn docs_lists_modules_by_depth_and_keeps_comments() {
        let temp = Temp::new("shelf");
        temp.write("package.json", &package_json("shelf"));
        temp.write(
            "src/Age.ply",
            "'' An age in years.\n\n'' A wrapper.\n..newtype Age = Num ;\n\n'' One year older.\n..def older ( Age -- Age ) Age>> 1 add Age ;\n\n'' True when the number is zero.\n..foreign zero ( Num -- Bool ) ;\n\n'' Hidden.\n.def step ( Num -- Num ) 1 add ;\n",
        );
        temp.write(
            "src/Equal.ply",
            "'' Sameness of two values.\n\n..class Equal a .eq ( a a -- Bool ) ;\n\n.impl Equal Num .eq eqNum ;\n\n.impl Equal, Sortable Int .eq eqInt .compare compareInt ;\n",
        );
        temp.write(
            "src/Data/List.ply",
            "'' Finite sequences.\n\n..data List a | Nil | Cons .head a .tail (List a) ;\n\n..def nil ( -- (List a) ) Nil ;\n\n'' How many elements.\n..foreign length ( (List a) -- Num ) ;\n",
        );
        temp.write(
            "src/Data/Maybe.ply",
            "'' Nothing is absence. Just carries one field.\n''\n'' The type name is not a constructor.\n..data Maybe a | Nothing | Just a ;\n\n'' The spare value stays.\n..def fromMaybe ( a (Maybe a) -- a ) _ Nothing -> drop, _ Just -> nip Just>> ;\n\n.impl Equal (Maybe a) .eq eqMaybe ;\n",
        );
        temp.write(
            "src/Data/List/NonEmpty.ply",
            "'' At least one element.\n\n..data NonEmpty a .head a .tail (List a) ;\n\n'' The first element.\n..def head ( (NonEmpty a) -- a ) head>> ;\n",
        );
        write_docs(&temp.0, None).unwrap_or_else(|error| panic!("{}", error.render()));
        let page = fs::read_to_string(temp.0.join("DOCS.md")).unwrap();
        assert_eq!(page, EXPECTED);

        let custom = temp.0.join("api.md");
        write_docs(&temp.0, Some(&custom)).unwrap_or_else(|error| panic!("{}", error.render()));
        assert_eq!(fs::read_to_string(&custom).unwrap(), EXPECTED);
    }

    #[test]
    fn a_public_import_links_to_same_package_module() {
        let temp = Temp::new("door");
        temp.write("package.json", &package_json("door"));
        temp.write(
            "src/Lib.ply",
            "'' A number.\n..def answer ( -- Num ) 1 ;\n\n..def extra ( -- Num ) 2 ;\n",
        );
        temp.write(
            "src/Door.ply",
            "'' The door.\n\n..use \"Lib\" answer extra ;\n",
        );
        write_docs(&temp.0, None).unwrap_or_else(|error| panic!("{}", error.render()));
        let page = fs::read_to_string(temp.0.join("DOCS.md")).unwrap();
        assert!(page.contains("## door/Door\n"), "{page}");
        assert!(page.contains("The door."), "{page}");
        assert!(
            page.contains("### Re-exports\n\n- [Lib](#doorlib): `answer`, `extra`\n"),
            "{page}"
        );
        assert!(page.contains("#### `.def answer ( -- Num ) ;`\n\nA number.\n"), "{page}");
        // Must not duplicate `.def answer` under Door.
        assert_eq!(page.matches("#### `.def answer ( -- Num ) ;`").count(), 1, "{page}");
    }

    #[test]
    fn a_single_module_package_omits_toc() {
        let temp = Temp::new("noname");
        temp.write(
            "package.json",
            r#"{ "ply": { "source": "src", "out": "dist", "language": 3 } }"#,
        );
        temp.write(
            "src/Data/Maybe.ply",
            "..data Maybe a | Nothing | Just a ;\n",
        );
        let out = temp.0.join("out").join("API.md");
        write_docs(&temp.0, Some(&out)).unwrap_or_else(|error| panic!("{}", error.render()));
        let page = fs::read_to_string(&out).unwrap();
        assert!(page.starts_with("## Data/Maybe\n"), "{page}");
        assert!(!page.contains("- [Data/Maybe]"), "{page}");
        assert!(!temp.0.join("DOCS.md").exists());
    }

    #[test]
    fn instances_are_the_classes_written_in_this_file() {
        let temp = Temp::new("head");
        temp.write("package.json", &package_json("head"));
        temp.write(
            "src/Data/Maybe.ply",
            "..data Maybe a | Nothing | Just a ;\n",
        );
        temp.write("src/NumShow.ply", ".impl Show Num .show showNum ;\n");
        temp.write(
            "src/Show.ply",
            ".use \"NumShow\" ;\n\n..class Show a .show ( a -- Str ) ;\n\n.impl Show, Print (Maybe a) .show showMaybe .print printMaybe ;\n",
        );
        write_docs(&temp.0, None).unwrap_or_else(|error| panic!("{}", error.render()));
        let page = fs::read_to_string(temp.0.join("DOCS.md")).unwrap();
        let maybe_at = page.find("## head/Data/Maybe\n").expect("Maybe section");
        let maybe = page[maybe_at..].split("\n## ").next().unwrap();
        assert!(!maybe.contains("### Instances"), "{maybe}");
        let show_at = page.find("## head/Show\n").expect("Show section");
        let show = page[show_at..].split("\n## ").next().unwrap();
        assert!(
            show.contains("- `Show ( Maybe a )`\n- `Print ( Maybe a )`\n"),
            "{show}"
        );
        assert!(!show.contains("Show Num"), "{show}");
        let num_at = page.find("## head/NumShow\n").expect("NumShow section");
        let num = page[num_at..].split("\n## ").next().unwrap();
        assert!(num.contains("- `Show Num`\n"), "{num}");
        assert!(!num.contains("Maybe"), "{num}");
    }

    #[test]
    fn methods_render_as_nested_bullets_and_multiple_constraints_join_with_commas() {
        let temp = Temp::new("divide");
        temp.write("package.json", &package_json("divide"));
        temp.write(
            "src/Divisible.ply",
            concat!(
                "'' Division.\n\n",
                "..class Subtractable a => Divisible a\n",
                "  '' The lower value divided by the upper one.\n",
                "  ''\n",
                "  '' Zero throws.\n",
                "  .divide ( a a -- a )\n",
                "  '' The remainder. Zero throws.\n",
                "  .modulo ( a a -- a )\n",
                "  .degree ( a -- Int )\n",
                ";\n\n",
                "'' Multiple constraints.\n",
                "..foreign both ( Filterable f, Functor f => ( f ( Maybe a ) ) -- ( f a ) ) ;\n",
            ),
        );
        write_docs(&temp.0, None).unwrap_or_else(|error| panic!("{}", error.render()));
        let page = fs::read_to_string(temp.0.join("DOCS.md")).unwrap();
        assert!(
            page.contains(
                "#### `.class Subtractable a => Divisible a ;`\n\n\
- `.divide ( Divisible a => a a -- a )` — The lower value divided by the upper one.\n\n  Zero throws.\n\
- `.modulo ( Divisible a => a a -- a )` — The remainder. Zero throws.\n\
- `.degree ( Divisible a => a -- Int )`\n"
            ),
            "{page}"
        );
        assert!(
            page.contains(
                "#### `.foreign both ( Filterable f, Functor f => ( f ( Maybe a ) ) -- ( f a ) ) ;`\n\nMultiple constraints.\n"
            ),
            "{page}"
        );
    }

    #[test]
    fn entry_module_renders_under_package_heading_without_duplicate_section() {
        let temp = Temp::new("entry-single");
        temp.write(
            "package.json",
            r#"{
  "name": "@demo/map",
  "ply": { "source": "src", "out": "dist", "entry": "Map", "language": 3 },
  "exports": {
    ".": { "ply": "./dist/Map.d.ply", "import": "./dist/Map.js" },
    "./Map": { "ply": "./dist/Map.d.ply", "import": "./dist/Map.js" }
  }
}"#,
        );
        temp.write(
            "src/Map.ply",
            "'' Ordered map.\n\n'' Tree node.\n..opaque Map k v | Tip ;\n\n'' Empty map.\n..def empty ( -- (Map k v) ) Tip ;\n",
        );
        write_docs(&temp.0, None).unwrap_or_else(|error| panic!("{}", error.render()));
        let page = fs::read_to_string(temp.0.join("DOCS.md")).unwrap();
        assert!(
            page.starts_with("# @demo/map\n\nOrdered map.\n\n### Types\n"),
            "{page}"
        );
        assert!(!page.contains("## @demo/map/Map"), "{page}");
        assert!(!page.contains("- [Map]"), "{page}");
    }

    #[test]
    fn exports_filters_internal_modules_and_inlines_reexported_items() {
        let temp = Temp::new("exports-filter");
        temp.write(
            "package.json",
            r#"{
  "name": "@demo/css",
  "ply": { "source": "src", "out": "dist", "entry": "Css", "language": 3 },
  "exports": {
    ".": { "ply": "./dist/Css.d.ply", "import": "./dist/Css.js" },
    "./Sheet": { "ply": "./dist/Sheet.d.ply", "import": "./dist/Sheet.js" }
  }
}"#,
        );
        temp.write(
            "src/Value.ply",
            "'' Internal values.\n\n'' Pixels.\n..foreign px ( Num -- Str ) ;\n\n'' Internal only.\n..foreign hiddenHelper ( Num -- Str ) ;\n",
        );
        temp.write(
            "src/Sheet.ply",
            "'' Stylesheet registry.\n\n'' Register class.\n..foreign defineClass ( Str -- Str ) ;\n",
        );
        temp.write(
            "src/Css.ply",
            "'' Typed CSS.\n\n..use \"Value\" px ;\n..use \"Sheet\" defineClass ;\n",
        );
        write_docs(&temp.0, None).unwrap_or_else(|error| panic!("{}", error.render()));
        let page = fs::read_to_string(temp.0.join("DOCS.md")).unwrap();
        assert!(
            page.starts_with("# @demo/css\n\nTyped CSS.\n\n- [Sheet](#democsssheet)\n\n### Words\n\n#### `.foreign px ( Num -- Str ) ;`\n\nPixels.\n"),
            "{page}"
        );
        assert!(
            page.contains("### Re-exports\n\n- [Sheet](#democsssheet): `defineClass`\n"),
            "{page}"
        );
        assert!(page.contains("## @demo/css/Sheet\n"), "{page}");
        assert!(!page.contains("Value"), "{page}");
        assert!(!page.contains("hiddenHelper"), "{page}");
        assert!(!page.contains("## @demo/css/Css"), "{page}");

        // `--all` includes internal modules again.
        let full = temp.0.join("FULL.md");
        write_docs_with(&temp.0, Some(&full), true)
            .unwrap_or_else(|error| panic!("{}", error.render()));
        let full_page = fs::read_to_string(&full).unwrap();
        assert!(full_page.contains("## @demo/css/Value\n"), "{full_page}");
        assert!(full_page.contains("hiddenHelper"), "{full_page}");
    }

    #[test]
    fn transitive_reexport_links_to_exported_intermediate_module() {
        let temp = Temp::new("transitive-reexport");
        temp.write(
            "package.json",
            r#"{
  "name": "@demo/kit",
  "ply": { "source": "src", "out": "dist", "entry": "Kit", "language": 3 },
  "exports": {
    ".": { "ply": "./dist/Kit.d.ply", "import": "./dist/Kit.js" },
    "./Live": { "ply": "./dist/Live.d.ply", "import": "./dist/Live.js" }
  }
}"#,
        );
        temp.write(
            "src/Live/Event.ply",
            "'' Internal event.\n\n'' Build event.\n..def liveEvent ( Str -- Str ) ;\n",
        );
        temp.write(
            "src/Live.ply",
            "'' Live channel.\n\n..use \"Live/Event\" liveEvent ;\n\n'' Mount route.\n..def liveRoute ( -- Str ) \"/live\" ;\n",
        );
        temp.write(
            "src/Kit.ply",
            "'' Full kit.\n\n..use \"Live\" liveEvent liveRoute ;\n",
        );
        write_docs(&temp.0, None).unwrap_or_else(|error| panic!("{}", error.render()));
        let page = fs::read_to_string(temp.0.join("DOCS.md")).unwrap();
        assert!(
            page.contains("### Re-exports\n\n- [Live](#demokitlive): `liveEvent`, `liveRoute`\n"),
            "{page}"
        );
        // `liveEvent` should be inlined under `Live`, not duplicated under `Kit`.
        assert_eq!(page.matches("#### `.def liveEvent").count(), 1, "{page}");
        assert!(!page.contains("Live/Event"), "{page}");
    }

    #[test]
    fn example_probes_render_under_their_declaration_and_ignore_plain_checks() {
        let temp = Temp::new("doc-examples");
        temp.write(
            "package.json",
            r#"{
  "name": "@demo/arr",
  "ply": { "source": "src", "out": "dist", "entry": "Arr", "language": 3 },
  "exports": {
    ".": { "ply": "./dist/Arr.d.ply", "import": "./dist/Arr.js" }
  }
}"#,
        );
        temp.write(
            "src/Arr.ply",
            concat!(
                "'' Array helpers.\n\n",
                "'' First element.\n",
                "..def head ( ( Array a ) -- a ) arr_head ;\n",
                ".foreign arr_head ( ( Array a ) -- a ) ;\n",
                ".example \"head non-empty\" < 1 > < 1 2 3 > head ;\n",
                ".example \"head single\" < 9 > < 9 > head ;\n",
                ".test \"edge case\" < 0 > < 0 > head ;\n",
            ),
        );
        write_docs(&temp.0, None).unwrap_or_else(|error| panic!("{}", error.render()));
        let page = fs::read_to_string(temp.0.join("DOCS.md")).unwrap();
        assert!(
            page.contains(
                "First element.\n\n```ply\n< 1 2 3 > head  ' => 1\n< 9 > head      ' => 9\n```\n"
            ),
            "{page}"
        );
        assert!(!page.contains("< 0 > head"), "{page}");
    }

    const EXPECTED: &str = r#"# shelf

- [Age](#shelfage)
- [Equal](#shelfequal)
- [Data/List](#shelfdatalist)
- [Data/Maybe](#shelfdatamaybe)
- [Data/List/NonEmpty](#shelfdatalistnonempty)

## shelf/Age

An age in years.

### Types

#### `.newtype Age = Num ;`

A wrapper.

### Words

#### `.def older ( Age -- Age ) ;`

One year older.

#### `.foreign zero ( Num -- Bool ) ;`

True when the number is zero.

---

## shelf/Equal

Sameness of two values.

### Classes

#### `.class Equal a ;`

- `.eq ( Equal a => a a -- Bool )`

### Instances

- `Equal Num`
- `Equal Int`
- `Sortable Int`

---

## shelf/Data/List

Finite sequences.

### Types

#### `.data List a | Nil | Cons .head a .tail ( List a ) ;`

### Words

#### `.def nil ( -- ( List a ) ) ;`

#### `.foreign length ( ( List a ) -- Num ) ;`

How many elements.

---

## shelf/Data/Maybe

### Types

#### `.data Maybe a | Nothing | Just a ;`

Nothing is absence. Just carries one field.

The type name is not a constructor.

### Instances

- `Equal ( Maybe a )`

### Words

#### `.def fromMaybe ( a ( Maybe a ) -- a ) ;`

The spare value stays.

---

## shelf/Data/List/NonEmpty

At least one element.

### Types

#### `.data NonEmpty a .head a .tail ( List a ) ;`

### Words

#### `.def head ( ( NonEmpty a ) -- a ) ;`

The first element.

"#;
}
