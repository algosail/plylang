//! `plylang build` compiles a package: resolve imports, write the `.js` and
//! `.d.ply` a module publishes, then optionally align `package.json` `exports`.
//! An import is emitted when the built program uses the name or `@` re-exports
//! it. A `.js` file is written when it exports a value, defines `main`, has a
//! place, or is `ply.entry`. A `.d.ply` is written when `@` names something,
//! or when the file writes an instance an importer can see.
//! A file with nothing to publish is left out, and a stale copy is removed.
//! A `.js` or `.d.ply` under the output directory is removed when its path is
//! a module path and that source file is gone. Any other file stays. An empty
//! directory under the output directory is removed. The output directory stays.
//! `plylang build --watch` is that same build and stays running. A later save
//! rechecks the saved module and the importers whose interface changed.
//! [`build`] is that compile and writes no `exports`. `plylang test` uses it.
//! [`build_exports`] refreshes `exports` entries that are already written.
//! A source file with no entry stays out of the list. Passing module names adds
//! those modules. `export_all` adds a source module whose `@` names something,
//! and a module that writes an instance an importer can see.
//! `.` follows `ply.entry` when that module is already in the list. A key this
//! tool does not own stays. Paths come from `ply.out` on disk. A module with
//! no `.js` keeps `ply` and has no `import`. `plylang check` writes nothing.
//! A word named `main` with scheme `( -- Unit )` is called at the bottom of its
//! module when Node starts that file. `plylang compile` writes one page script
//! from the same graph. `main` is the root when the entry module defines it.
//! A module with no `main` and at least one place roots the script at those
//! places. `--entry`, `--out`, and `--foreign` override that one run and are
//! not written back.
//!
//! A local import is a module path such as `Data/Either`. A package import is
//! `@scope/name/...` or an unscoped `name/...`. `plylang check --js` prints the
//! JavaScript `build` would write for one source file. A file outside a package
//! is printed alone, and its imports are not resolved.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

use crate::ast::{Exports, Item, Module};
use crate::check::KnownModule;
use crate::codes::{error_url, Error};
use crate::diagnostic::Diagnostic;
use crate::parser::parse;
use crate::paths::{mode_from_path, module_name_from_path};
use crate::span::{line_col, Span};

mod exports;
mod header;
mod interface;
mod js_arity;
mod watch;
mod editor;
mod package;
mod session;
#[cfg(test)]
mod tests;

pub use editor::{
    buffer_notes, buffer_notes_editor, buffer_notes_editor_cached, buffer_notes_editor_with,
    buffer_notes_open, check_buffer, stack_sites, BufferNotes, EditorCache, OpenFault, OpenText,
};
pub use package::{
    available_import_paths, load_provider, load_surface, provider_file, read_module,
};
pub(crate) use package::{find_installed, module_path_of, open_package, walk_ply, Package};
use package::{
    apply_over, classify, find_ply_root, has_top_level_code, is_ply_source, kept_rel,
    module_key_of, read_package, Spec,
};
use session::{Kind, Session, Unit};
pub use watch::build_watch;

#[cfg(test)]
use header::relative_specifier;

use exports::sync_package_exports;

#[derive(Debug)]
pub struct BuildError {
    pub message: String,
    /// `PL0001`. A read or write that is not `source directory not found` is `PL0112`.
    pub code: &'static str,
    rendered: String,
}

impl BuildError {
    pub fn render(&self) -> String {
        self.rendered.clone()
    }

    pub(crate) fn plain(message: impl Into<String>) -> Self {
        let message = message.into();
        Self {
            message: message.clone(),
            code: "",
            rendered: message,
        }
    }
}


/// One `?` check the runner calls. The name is known before the program runs.
#[derive(Clone)]
pub(crate) struct PlannedCheck {
    pub name: String,
    pub line: u32,
    pub arity: usize,
    pub want: String,
    pub body: String,
}

/// One `plylang build`. Absent fields keep the package values. Nothing is written back
/// except `exports` when [`BuildFlags::exports`] is set.
#[derive(Debug, Clone, Default)]
pub struct BuildFlags {
    /// Module path, the same shape as `ply.entry`. The `exports` key `.` uses it.
    pub entry: Option<String>,
    /// Module directory, relative to the package root. Overrides `ply.out`.
    pub out: Option<String>,
    /// Hand-written JavaScript directory, relative to the package root.
    pub foreign: Option<String>,
    /// Refresh `package.json` `exports` for modules already listed there.
    pub exports: bool,
    /// Add every source module whose `@` names something.
    pub export_all: bool,
    /// Module paths to add, such as `Data/Sheet`.
    pub export_modules: Vec<String>,
    /// Print the exports report and leave `package.json` unchanged.
    pub export_check: bool,
}

/// One `plylang compile`. Absent fields keep the package values. Nothing is written
/// back into `package.json`.
#[derive(Debug, Clone, Default)]
pub struct CompileFlags {
    /// Module path, the same shape as `ply.entry`.
    pub entry: Option<String>,
    /// The page script file, relative to the package root.
    /// Absent writes `<ply.out>/script.js`.
    pub out: Option<String>,
    /// Hand-written JavaScript directory, relative to the package root.
    pub foreign: Option<String>,
}

#[derive(Debug, Clone, Default)]
struct SessionOver {
    entry: Option<String>,
    out_rel: Option<String>,
    foreign: Option<String>,
}

pub fn build(dir: &Path) -> Result<(), BuildError> {
    build_with(dir, &BuildFlags::default()).map(|_| ())
}

/// Build the package, then refresh `package.json` `exports` for modules already listed.
pub fn build_exports(dir: &Path) -> Result<(), BuildError> {
    let mut flags = BuildFlags::default();
    flags.exports = true;
    build_with(dir, &flags).map(|_| ())
}

/// Build the package. [`BuildFlags`] override `ply.entry`, `ply.out`, and `ply.foreign`
/// for this run and are not written back. `exports` is refreshed only when
/// [`BuildFlags::exports`] is set. `Ok(true)` means `--exports --check` found
/// the map would change. The report is already printed.
pub fn build_with(dir: &Path, flags: &BuildFlags) -> Result<bool, BuildError> {
    let mut session = open_session_over(
        dir,
        &SessionOver {
            entry: flags.entry.clone(),
            out_rel: flags.out.clone(),
            foreign: flags.foreign.clone(),
        },
    )?;
    let named = if flags.exports {
        let mut named = Vec::new();
        for name in &flags.export_modules {
            let Some(name) = canonical_export_name(name) else {
                return Err(BuildError::plain(format!(
                    "module {name} is not a source file"
                )));
            };
            let local = session.units.iter().any(|unit| {
                unit.kind == Kind::Local && unit.module_path.as_deref() == Some(name.as_str())
            });
            if !local {
                return Err(BuildError::plain(format!(
                    "module {name} is not a source file"
                )));
            }
            named.push(name);
        }
        named
    } else {
        Vec::new()
    };
    session.check_all()?;
    session.write_outputs()?;
    if flags.exports {
        let disk = read_package(&session.package.root)?;
        let source = source_modules(&session.units);
        let mut publish = named;
        if flags.export_all {
            publish.extend(public_modules(&session.units));
        }
        publish.sort();
        publish.dedup();
        let runtime = runtime_modules(&session);
        let change = sync_package_exports(
            &session.package.root,
            &source,
            &disk.out_rel,
            disk.entry.as_deref(),
            &publish,
            &runtime,
            flags.export_check,
        )?;
        print_export_change(&change);
        if flags.export_check && change.drift {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `Data/Sheet` and `./Data/Sheet` both name `Data/Sheet`.
fn canonical_export_name(name: &str) -> Option<String> {
    let rest = name.strip_prefix("./").unwrap_or(name);
    if rest.is_empty() {
        return None;
    }
    let segments = module_name_from_path(&format!("{rest}.ply")).ok()?;
    Some(segments.join("/"))
}

fn source_modules(units: &[Unit]) -> Vec<String> {
    let mut names = Vec::new();
    for unit in units {
        if unit.kind == Kind::Local {
            if let Some(path) = &unit.module_path {
                names.push(path.clone());
            }
        }
    }
    names.sort();
    names
}

/// Source modules `--all` adds. A bare `@` with no visible instance publishes
/// nothing, and so does a missing `@`.
fn public_modules(units: &[Unit]) -> Vec<String> {
    let mut names = Vec::new();
    for unit in units {
        if unit.kind == Kind::Local && publishes(&unit.module) {
            if let Some(path) = &unit.module_path {
                names.push(path.clone());
            }
        }
    }
    names.sort();
    names
}

/// A name in `@`, a re-export, or an instance whose head an importer can name.
/// A bare `() @` with only helpers stays out. A head kept off `@` stays out.
fn publishes(module: &Module) -> bool {
    let named = matches!(&module.exports, Exports::List(list) if !list.names.is_empty());
    let reexports = module.imports.iter().any(|import| {
        import.reexport
            && !matches!(&import.kind, crate::ast::ImportKind::List(names) if names.is_empty())
    });
    named || reexports || !crate::surface::own_method_words(module).is_empty()
}

/// `.js` is a program or a module that publishes a JavaScript value.
/// `ply.entry` is loaded as a program even when `@` is empty.
fn runtime_js(module: &Module, js: &str, is_entry: bool) -> bool {
    if is_entry || has_top_level_code(module) {
        return true;
    }
    publishes(module) && js_has_export(js)
}

fn js_has_export(js: &str) -> bool {
    js.lines().any(|line| {
        let trimmed = line.trim_start();
        trimmed.starts_with("export ") || trimmed.starts_with("export{")
    })
}

/// Modules whose `.js` was produced. `package.json` omits `import` for the rest.
fn runtime_modules(session: &Session) -> HashSet<String> {
    let mut names = HashSet::new();
    for output in &session.outputs {
        if !output.write_js {
            continue;
        }
        let Ok(rel) = output.js_path.strip_prefix(&session.package.out) else {
            continue;
        };
        let module = rel.with_extension("").to_string_lossy().replace('\\', "/");
        if !module.is_empty() {
            names.insert(module);
        }
    }
    names
}

fn print_export_change(change: &exports::ExportChange) {
    println!("exports");
    println!("  public  {}", change.public);
    for key in &change.added {
        println!("  added {key}");
    }
    for key in &change.removed {
        println!("  removed {key}");
    }
    for key in &change.path {
        println!("  path {key}");
    }
    if !change.not_exported.is_empty() {
        println!("  not exported");
        for name in &change.not_exported {
            println!("    {name}");
        }
    }
    let _ = io::stdout().flush();
}

/// Write the Node modules, then one classic page script.
/// Does not rewrite `package.json`.
pub fn compile(dir: &Path) -> Result<(), BuildError> {
    compile_with(dir, &CompileFlags::default())
}

/// [`compile`] with [`CompileFlags`]. `--out` is the script file, not the module directory.
pub fn compile_with(dir: &Path, flags: &CompileFlags) -> Result<(), BuildError> {
    let mut session = open_session_over(
        dir,
        &SessionOver {
            entry: flags.entry.clone(),
            out_rel: None,
            foreign: flags.foreign.clone(),
        },
    )?;
    let script = match &flags.out {
        Some(raw) => session.package.root.join(kept_rel(&session.package, raw)?),
        None => session.package.out.join("script.js"),
    };
    session.prepare_page()?;
    session.check_all()?;
    session.write_outputs()?;
    let entry = session
        .package
        .entry
        .clone()
        .expect("compile package has ply.entry");
    crate::bundle::write_page(&session.package.out, &entry, &script)
}

/// Package check: the same work as [`build`], without writing `.js` or `.d.ply`.
pub fn check_package(dir: &Path) -> Result<(), BuildError> {
    let mut session = open_session(dir)?;
    session.check_probes = true;
    session.check_all()
}

/// Build one package and keep the session. Tests use this to save a file and
/// recheck it without starting the watch loop.
#[cfg(test)]
fn open_built(dir: &Path) -> Result<Session, BuildError> {
    let mut session = open_session(dir)?;
    session.check_all()?;
    session.write_outputs()?;
    Ok(session)
}

/// JavaScript for one file. A package source is the text [`build`] would write.
/// Anything else is lowered alone, and its imports are not resolved.
pub fn javascript_file(path: &Path) -> Result<String, BuildError> {
    if let Some(js) = package_javascript(path)? {
        return Ok(js);
    }
    snippet_javascript(path)
}

fn open_session(dir: &Path) -> Result<Session, BuildError> {
    open_session_over(dir, &SessionOver::default())
}

fn open_session_over(dir: &Path, over: &SessionOver) -> Result<Session, BuildError> {
    let root = fs::canonicalize(dir).map_err(|error| os_error(dir, error))?;
    let mut package = read_package(&root)?;
    apply_over(&mut package, over)?;
    let mut session = Session {
        package,
        units: Vec::new(),
        by_path: HashMap::new(),
        by_module: HashMap::new(),
        exports_cache: HashMap::new(),
        seen_packages: HashMap::new(),
        topo: Vec::new(),
        surfaces: Vec::new(),
        outputs: Vec::new(),
        written: HashMap::new(),
        check_probes: false,
        emit_checks: false,
        check_header: None,
        planned: Vec::new(),
    };
    session.collect_sources()?;
    if let Some(name) = session.package.entry.clone() {
        if !session.by_module.contains_key(&name) {
            let path = session.package.root.join("package.json");
            let text = fs::read_to_string(&path).unwrap_or_default();
            return Err(pkg_error(&path, &text, Error::EntryModule(name)));
        }
    }
    Ok(session)
}

fn package_javascript(path: &Path) -> Result<Option<String>, BuildError> {
    let Some(root) = find_ply_root(path) else {
        return Ok(None);
    };
    let Ok(file) = fs::canonicalize(path) else {
        return Ok(None);
    };
    let mut session = open_session(&root)?;
    let Some(id) = session.by_path.get(&file).copied() else {
        return Ok(None);
    };
    session.emit_one(id).map(Some)
}

/// The package that contains `start`, and the directory `ply.out` points at.
pub(crate) fn package_dirs(start: &Path) -> Result<(PathBuf, PathBuf), BuildError> {
    let found = find_ply_root(start)
        .ok_or_else(|| BuildError::plain(format!("no ply package at {}", start.display())))?;
    let root = fs::canonicalize(&found).map_err(|error| os_error(&found, error))?;
    let package = read_package(&root)?;
    Ok((root, package.out))
}

/// Compile one source file with its `?` checks exported, for a runner that
/// writes the JavaScript at `from_js`. Nothing is written here. Dependencies
/// are typechecked without their checks. The returned text imports them from
/// `ply.out`, so [`build`] has to have written that directory first.
pub(crate) fn compile_checks(
    root: &Path,
    file: &Path,
    from_js: &Path,
) -> Result<(String, Vec<PlannedCheck>), BuildError> {
    let mut session = open_session(root)?;
    let canonical = fs::canonicalize(file).map_err(|error| os_error(file, error))?;
    let Some(id) = session.by_path.get(&canonical).copied() else {
        return Err(BuildError::plain(format!(
            "check file is not a source module: {}",
            file.display()
        )));
    };
    session.link_unit(id)?;
    session.order_from(id)?;
    session.fill_surfaces();
    let order = session.topo.clone();
    let mut js = String::new();
    let mut plans = Vec::new();
    for unit in order {
        let entry = unit == id;
        session.check_probes = entry;
        session.emit_checks = entry;
        session.check_header = entry.then(|| from_js.to_path_buf());
        let before = session.outputs.len();
        session.check_unit(unit)?;
        if entry {
            js = session
                .outputs
                .last()
                .map(|output| output.js.clone())
                .unwrap_or_default();
            plans = std::mem::take(&mut session.planned);
            if session.outputs.len() > before {
                session.outputs.pop();
            }
        }
    }
    session.reject_js_cycles()?;
    Ok((js, plans))
}

fn planned_checks(source: &str, module: &Module, anf: &crate::anf::AnfModule) -> Vec<PlannedCheck> {
    let mut plans = Vec::new();
    let mut index = 0;
    for item in module.items.iter() {
        let Item::Probe(probe) = item else {
            continue;
        };
        let Some(check) = anf.checks.get(index) else {
            break;
        };
        let (line, _) = line_col(source, probe.name_span.start);
        plans.push(PlannedCheck {
            name: probe.name.clone(),
            line,
            arity: check.body.body.result.len(),
            want: check.want.name.clone(),
            body: check.body.name.clone(),
        });
        index += 1;
    }
    plans
}

fn snippet_javascript(path: &Path) -> Result<String, BuildError> {
    let source = fs::read_to_string(path).map_err(|error| os_error(path, error))?;
    let module = parse(&source, mode_from_path(&path.to_string_lossy()))
        .map_err(|error| located(path, &source, error))?;
    crate::check::javascript(&module).map_err(|error| located(path, &source, error))
}

trait LoadedUnit {
    fn file(&self) -> &Path;
    fn loaded_interface(&self) -> std::sync::Arc<Module>;
    fn loaded_root(&self) -> &Path;
    fn loaded_module_path(&self) -> Option<&str>;
    fn dep_ids(&self) -> &[usize];
}


fn known_at(units: &[impl LoadedUnit], id: usize) -> KnownModule {
    let unit = &units[id];
    let origin = unit.file().display().to_string();
    let deps = unit
        .dep_ids()
        .iter()
        .map(|dep| units[*dep].file().display().to_string())
        .collect();
    known_module(
        &origin,
        unit.loaded_interface(),
        unit.loaded_root(),
        unit.loaded_module_path(),
        deps,
    )
}

fn known_module(
    origin: &str,
    module: std::sync::Arc<Module>,
    package_root: &Path,
    module_path: Option<&str>,
    deps: Vec<String>,
) -> KnownModule {
    KnownModule {
        origin: origin.to_string(),
        module,
        deps,
        module_key: module_key_of(package_root, module_path),
    }
}


pub(crate) fn located(path: &Path, source: &str, diagnostic: Diagnostic) -> BuildError {
    BuildError {
        message: diagnostic.message.clone(),
        code: diagnostic.code,
        rendered: diagnostic.render(&path.display().to_string(), source),
    }
}

fn pkg_error(path: &Path, source: &str, error: Error) -> BuildError {
    located(path, source, Diagnostic::new(Span::new(0, 0), error))
}

pub(crate) fn io_error(path: &Path, error: Error) -> BuildError {
    let detail = error.message();
    let code = error.code();
    BuildError {
        message: format!("{}: {detail}", path.display()),
        code,
        rendered: format!(
            "{}: error: {code}: {detail}\n{}",
            path.display(),
            error_url(code)
        ),
    }
}

pub(crate) fn os_error(path: &Path, error: std::io::Error) -> BuildError {
    io_error(path, Error::Os(error.to_string()))
}

