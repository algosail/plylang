use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::SystemTime;

use serde_json::Value;

use crate::ast::Module;
use crate::check::{
    check_and_note, collect_sites, collect_sites_with_imports_key, module_notes, KnownModule,
    ResolvedImport, StackAt,
};
use crate::codes::Error;
use crate::diagnostic::{Diagnostic, Hint, Related};
use crate::parser::{parse, parse_recovering};
use crate::paths::ParseMode;
use crate::span::{line_col, Span};

use super::package::{
    canonical, classify, exact_local_file, export_key, export_map, find_installed, find_ply_root,
    interface_file, module_key_of, module_path_of, path_under, read_package, target_file, Package,
    Spec,
};
use super::session::{
    export_name_set, file_label, import_carries_value, import_cycle, runtime_words, Color,
};
use super::{known_at, LoadedUnit};

const MAX_CACHED_FILES: usize = 512;
const MAX_CACHED_PATHS: usize = 1024;

type DiskStamp = (SystemTime, u64);

struct CachedDiskModule {
    stamp: DiskStamp,
    interface: Arc<Module>,
    runtime_words: Arc<HashSet<String>>,
    export_names: Arc<HashSet<String>>,
}

/// Bounded, mtime-validated cache of parsed dependency interfaces and package
/// metadata shared across editor checks in the language server.
///
/// Only stripped interface ASTs (no function bodies, match clauses, tests, or
/// docs) are retained, keeping memory low while avoiding repeated disk reads
/// and full re-parses of unchanged dependencies on every keystroke.
#[derive(Default)]
pub struct EditorCache {
    files: HashMap<PathBuf, CachedDiskModule>,
    packages: HashMap<PathBuf, (DiskStamp, Package)>,
    package_exports: HashMap<PathBuf, (DiskStamp, Arc<HashMap<String, String>>)>,
    installed: HashMap<(PathBuf, String), PathBuf>,
    local_files: HashMap<(PathBuf, String), PathBuf>,
    interface_files: HashMap<(PathBuf, String), PathBuf>,
    canonical_paths: HashMap<PathBuf, PathBuf>,
}

impl EditorCache {
    pub fn new() -> Self {
        Self::default()
    }

    fn canonical(&mut self, path: &Path) -> PathBuf {
        if let Some(hit) = self.canonical_paths.get(path) {
            return hit.clone();
        }
        let resolved = canonical(path);
        if self.canonical_paths.len() >= MAX_CACHED_PATHS {
            self.canonical_paths.clear();
        }
        self.canonical_paths.insert(path.to_path_buf(), resolved.clone());
        resolved
    }

    fn read_package_cached(&mut self, root: &Path) -> Result<Package, crate::build::BuildError> {
        let manifest = root.join("package.json");
        if let Some(stamp) = disk_stamp(&manifest) {
            if let Some((cached_stamp, pkg)) = self.packages.get(root) {
                if *cached_stamp == stamp {
                    return Ok(pkg.clone());
                }
            }
            let pkg = read_package(root)?;
            self.packages.insert(root.to_path_buf(), (stamp, pkg.clone()));
            return Ok(pkg);
        }
        self.packages.remove(root);
        read_package(root)
    }

    fn package_exports_cached(
        &mut self,
        root: &Path,
        span: Span,
        import_path: &str,
    ) -> Result<Arc<HashMap<String, String>>, Diagnostic> {
        let path = root.join("package.json");
        let stamp = disk_stamp(&path);
        if let Some(stamp) = stamp {
            if let Some((cached_stamp, exports)) = self.package_exports.get(root) {
                if *cached_stamp == stamp {
                    return Ok(Arc::clone(exports));
                }
            }
        }
        let text = fs::read_to_string(&path).map_err(|_| missing(span, import_path))?;
        let value: Value = serde_json::from_str(&text)
            .map_err(|_| Diagnostic::new(span, Error::PackageJsonInvalid))?;
        let exports = Arc::new(export_map(&value));
        if let Some(stamp) = stamp {
            self.package_exports
                .insert(root.to_path_buf(), (stamp, Arc::clone(&exports)));
        }
        Ok(exports)
    }

    fn find_installed_cached(&mut self, start: &Path, name: &str) -> Option<PathBuf> {
        let dir = start
            .parent()
            .map(Path::to_path_buf)
            .unwrap_or_else(|| start.to_path_buf());
        let key = (dir, name.to_string());
        if let Some(cached) = self.installed.get(&key) {
            if cached.is_dir() {
                return Some(cached.clone());
            }
            self.installed.remove(&key);
        }
        let found = find_installed(start, name)?;
        if self.installed.len() >= MAX_CACHED_PATHS {
            self.installed.clear();
        }
        self.installed.insert(key, found.clone());
        Some(found)
    }

    fn exact_local_file_cached(&mut self, source: &Path, module_path: &str) -> Option<PathBuf> {
        let key = (source.to_path_buf(), module_path.to_string());
        if let Some(cached) = self.local_files.get(&key) {
            if cached.is_file() {
                return Some(cached.clone());
            }
            self.local_files.remove(&key);
        }
        let found = exact_local_file(source, module_path)?;
        if self.local_files.len() >= MAX_CACHED_PATHS {
            self.local_files.clear();
        }
        self.local_files.insert(key, found.clone());
        Some(found)
    }

    fn interface_file_cached(&mut self, package_root: &Path, module_path: &str) -> Option<PathBuf> {
        let key = (package_root.to_path_buf(), module_path.to_string());
        if let Some(cached) = self.interface_files.get(&key) {
            if cached.is_file() {
                return Some(cached.clone());
            }
            self.interface_files.remove(&key);
        }
        let found = interface_file(package_root, module_path)?;
        if self.interface_files.len() >= MAX_CACHED_PATHS {
            self.interface_files.clear();
        }
        self.interface_files.insert(key, found.clone());
        Some(found)
    }

    fn load_disk_module(
        &mut self,
        canonical_file: &Path,
        file: &Path,
        mode: ParseMode,
        span: Span,
    ) -> Result<(Arc<Module>, Arc<HashSet<String>>, Arc<HashSet<String>>), Diagnostic> {
        let stamp = disk_stamp(canonical_file);
        if let Some(stamp) = stamp {
            if let Some(cached) = self.files.get(canonical_file) {
                if cached.stamp == stamp {
                    return Ok((
                        Arc::clone(&cached.interface),
                        Arc::clone(&cached.runtime_words),
                        Arc::clone(&cached.export_names),
                    ));
                }
            }
        }
        let source = fs::read_to_string(file).map_err(|error| {
            let os = Error::Os(error.to_string());
            Diagnostic::with_code(
                span,
                os.code(),
                format!("{}: {}", file.display(), os.message()),
            )
        })?;
        let parsed = parse(&source, mode).map_err(|error| {
            let (line, col) = line_col(&source, error.span.start);
            Diagnostic::with_code(
                span,
                error.code,
                format!("{}:{line}:{col}: {}", file.display(), error.message),
            )
        })?;
        let used = Arc::new(runtime_words(&parsed));
        let exported = Arc::new(export_name_set(&parsed));
        let interface = Arc::new(parsed.interface_only());
        if let Some(stamp) = stamp {
            if self.files.len() >= MAX_CACHED_FILES && !self.files.contains_key(canonical_file) {
                self.files.clear();
            }
            self.files.insert(
                canonical_file.to_path_buf(),
                CachedDiskModule {
                    stamp,
                    interface: Arc::clone(&interface),
                    runtime_words: Arc::clone(&used),
                    export_names: Arc::clone(&exported),
                },
            );
        }
        Ok((interface, used, exported))
    }
}

fn disk_stamp(path: &Path) -> Option<DiskStamp> {
    let meta = fs::metadata(path).ok()?;
    let modified = meta.modified().ok()?;
    Some((modified, meta.len()))
}

/// One editor check: the diagnostics, and the stack notes for the same text.
/// `error` is the first of `errors`. Hover reads `sites`.
/// A word, place, or `?` check that fails does not hide the ones below it.
pub struct BufferNotes {
    pub error: Option<Diagnostic>,
    pub errors: Vec<Diagnostic>,
    pub sites: Vec<StackAt>,
    /// Canonical paths this check loaded, including a module reached through a
    /// closed file. An open importer is stale when one of these files changes.
    pub deps: Vec<PathBuf>,
    /// Unused imported words, types, classes, and places. The editor fades them.
    /// A module that does not check is a hint here too, without the fade.
    /// `plylang check` does not read this.
    pub hints: Vec<Hint>,
    /// Published names and schemes of this buffer. `None` when it does not
    /// parse or its signatures do not register. A body error leaves it set.
    pub surface: Option<String>,
}

fn assemble_notes(
    entry: Option<Diagnostic>,
    mut errors: Vec<Diagnostic>,
    sites: Vec<StackAt>,
    deps: Vec<PathBuf>,
    hints: Vec<Hint>,
    surface: Option<String>,
) -> BufferNotes {
    if let Some(entry) = entry {
        errors.insert(0, entry);
    }
    BufferNotes {
        error: errors.first().cloned(),
        errors,
        sites,
        deps,
        hints,
        surface,
    }
}

/// Check one editor buffer. Inside a package, imports resolve as in `plylang build`.
/// Outside a package this is the single-file checker. `plylang check` checks the
/// whole package and does not call this.
pub fn check_buffer(path: &Path, source: &str) -> Result<(), Diagnostic> {
    match buffer_notes(path, source).error {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

/// Stack notes for the editor. Same import rules as [`check_buffer`].
/// A definition that fails still returns the terms reached inside it, and the
/// definitions below it. A package that cannot be resolved falls back to a
/// single-file check.
pub fn stack_sites(path: &Path, source: &str) -> Vec<StackAt> {
    buffer_notes(path, source).sites
}

/// The diagnostic and the stack notes of one buffer, from one check.
/// Dependencies are read from disk.
pub fn buffer_notes(path: &Path, source: &str) -> BufferNotes {
    buffer_notes_open(path, source, &[])
}

/// The error in an open file whose current text does not check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpenFault {
    pub span: Span,
    pub message: String,
}

/// One open file. `checked` is the last text that still had a surface.
/// The loader uses it only when it is `Some`. `fault` is the error in `text`.
pub struct OpenText<'a> {
    pub path: &'a Path,
    pub text: &'a str,
    pub checked: Option<&'a str>,
    pub fault: Option<&'a OpenFault>,
}

/// Check one buffer. `open` is unsaved editor text, as `(path, text)`.
/// A loaded file that is open is read from that text. A closed file is read
/// from disk. The buffer being checked is `source`, even when `open` also
/// names its path.
pub fn buffer_notes_open(path: &Path, source: &str, open: &[(&Path, &str)]) -> BufferNotes {
    let rows: Vec<OpenText<'_>> = open
        .iter()
        .map(|(file, text)| OpenText {
            path: file,
            text,
            checked: None,
            fault: None,
        })
        .collect();
    buffer_notes_editor(path, source, &rows)
}

/// Check one buffer the way the language server does.
/// A dependency whose `checked` text is set is loaded from that text, and the
/// import gains one hint that the current text does not check.
/// The buffer being checked is always `source`.
pub fn buffer_notes_editor(path: &Path, source: &str, open: &[OpenText<'_>]) -> BufferNotes {
    buffer_notes_editor_with(path, source, open, |_, _| Vec::new())
}

/// Same as [`buffer_notes_editor`], calling `extra_hints` with the parsed buffer
/// and its resolved imports so the language server can attach editor-only hints
/// (such as unused imports) without duplicating import resolution.
pub fn buffer_notes_editor_with(
    path: &Path,
    source: &str,
    open: &[OpenText<'_>],
    extra_hints: impl FnOnce(&Module, &[ResolvedImport<'_>]) -> Vec<Hint>,
) -> BufferNotes {
    let mut cache = EditorCache::new();
    buffer_notes_editor_cached(&mut cache, path, source, open, extra_hints)
}

/// Cached variant of [`buffer_notes_editor_with`] for long-lived language server
/// sessions. Reuses parsed dependency interfaces and package manifests validated
/// by file mtime and size.
pub fn buffer_notes_editor_cached(
    cache: &mut EditorCache,
    path: &Path,
    source: &str,
    open: &[OpenText<'_>],
    extra_hints: impl FnOnce(&Module, &[ResolvedImport<'_>]) -> Vec<Hint>,
) -> BufferNotes {
    let mode = if path.to_string_lossy().ends_with(".d.ply") {
        ParseMode::Interface
    } else {
        ParseMode::Source
    };
    let (module, parse_errors) = parse_recovering(source, mode);
    let Some(module) = module else {
        return assemble_notes(
            None,
            parse_errors,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            None,
        );
    };
    let had_parse_errors = !parse_errors.is_empty();
    let Some(root) = find_ply_root(path) else {
        let (mut errors, sites, ready) = module_notes(&module);
        let mut all_errors = parse_errors;
        all_errors.append(&mut errors);
        let surface = (!had_parse_errors && ready).then(|| crate::surface::surface_key(&module));
        return assemble_notes(None, all_errors, sites, Vec::new(), Vec::new(), surface);
    };
    let package = match cache.read_package_cached(&root) {
        Ok(package) => package,
        Err(error) => {
            let mut all_errors = parse_errors;
            all_errors.push(Diagnostic::with_code(
                Span::new(0, 0),
                error.code,
                error.message,
            ));
            return assemble_notes(
                None,
                all_errors,
                collect_sites(&module),
                Vec::new(),
                Vec::new(),
                None,
            );
        }
    };
    let mut overlays = HashMap::new();
    for row in open {
        overlays.insert(
            cache.canonical(row.path),
            OpenCopy {
                text: row.text,
                checked: row.checked,
                fault: row.fault,
            },
        );
    }
    let mut doc = OpenDoc {
        cache,
        package,
        buffer_module: module,
        units: Vec::new(),
        by_file: HashMap::new(),
        by_module: HashMap::new(),
        doc_pkg_exports: HashMap::new(),
        doc_installed: HashMap::new(),
        open: overlays,
        touched: Vec::new(),
        stale: Vec::new(),
    };
    doc.push_buffer(path);
    if let Err(error) = doc.visit(0, None) {
        let mut all_errors = parse_errors;
        all_errors.push(error);
        return assemble_notes(
            None,
            all_errors,
            collect_sites(&doc.buffer_module),
            doc.dependency_paths(),
            Vec::new(),
            None,
        );
    }
    let (mut errors, sites, hints, surface) = doc.noted(extra_hints);
    let mut all_errors = parse_errors;
    all_errors.append(&mut errors);
    let surface = if had_parse_errors { None } else { surface };
    assemble_notes(
        None,
        all_errors,
        sites,
        doc.dependency_paths(),
        hints,
        surface,
    )
}

struct DocUnit {
    path: PathBuf,
    interface: Arc<Module>,
    runtime_words: Arc<HashSet<String>>,
    export_names: Arc<HashSet<String>>,
    package_root: PathBuf,
    module_path: Option<String>,
    /// `Data.Num` from the path, or the file name for a package outside this one.
    label: String,
    deps: Vec<usize>,
    value_edge: Vec<bool>,
    linked: bool,
}

struct OpenCopy<'a> {
    text: &'a str,
    checked: Option<&'a str>,
    fault: Option<&'a OpenFault>,
}

struct OpenDoc<'a, 'c> {
    cache: &'c mut EditorCache,
    package: Package,
    buffer_module: Module,
    units: Vec<DocUnit>,
    by_file: HashMap<PathBuf, usize>,
    by_module: HashMap<String, usize>,
    doc_pkg_exports: HashMap<PathBuf, Arc<HashMap<String, String>>>,
    doc_installed: HashMap<(PathBuf, String), PathBuf>,
    /// Unsaved text keyed by the canonical path. Disk is the fallback.
    open: HashMap<PathBuf, OpenCopy<'a>>,
    /// Every file `load` considered, in visit order. A parse failure still
    /// records the path, so the importer is known before the module parses.
    touched: Vec<PathBuf>,
    /// One hint per dependency whose last surface stands in for broken text.
    stale: Vec<Hint>,
}

impl<'a, 'c> OpenDoc<'a, 'c> {
    fn push_buffer(&mut self, path: &Path) {
        let file = self.cache.canonical(path);
        let source_root = self.cache.canonical(&self.package.source);
        let module_path = file
            .starts_with(&source_root)
            .then(|| module_path_of(&source_root, &file));
        let used = Arc::new(runtime_words(&self.buffer_module));
        let exported = Arc::new(export_name_set(&self.buffer_module));
        let interface = Arc::new(self.buffer_module.interface_only());
        self.insert(
            file,
            interface,
            used,
            exported,
            self.package.root.clone(),
            module_path,
        );
    }

    fn insert(
        &mut self,
        file: PathBuf,
        interface: Arc<Module>,
        runtime_words: Arc<HashSet<String>>,
        export_names: Arc<HashSet<String>>,
        package_root: PathBuf,
        module_path: Option<String>,
    ) -> usize {
        let label = module_path
            .as_deref()
            .map(|path| path.replace('/', "."))
            .unwrap_or_else(|| file_label(&file));
        let id = self.units.len();
        self.by_file.insert(file.clone(), id);
        if let Some(module_path) = module_path.clone() {
            self.by_module.insert(module_path, id);
        }
        self.units.push(DocUnit {
            path: file,
            interface,
            runtime_words,
            export_names,
            package_root,
            module_path,
            label,
            deps: Vec::new(),
            value_edge: Vec::new(),
            linked: false,
        });
        id
    }

    /// Load the import graph. A JavaScript edge that returns to a module already
    /// on the stack is a cycle. A type or a class edge is recorded either way.
    fn visit(&mut self, id: usize, blame: Option<Span>) -> Result<(), Diagnostic> {
        self.link_doc(id, blame)?;
        let mut color = vec![Color::White; self.units.len()];
        for current in 0..self.units.len() {
            self.walk_doc_value(current, &mut color, &mut Vec::new())?;
        }
        Ok(())
    }

    fn link_doc(&mut self, id: usize, blame: Option<Span>) -> Result<(), Diagnostic> {
        if self.units[id].linked {
            return Ok(());
        }
        self.units[id].linked = true;
        let interface = Arc::clone(&self.units[id].interface);
        let used = Arc::clone(&self.units[id].runtime_words);
        let exported = Arc::clone(&self.units[id].export_names);
        for import in &interface.imports {
            let here = if id == 0 {
                import.span
            } else {
                blame.unwrap_or(import.span)
            };
            let target = self.resolve(id, &import.path, here)?;
            if target == id {
                return Err(Diagnostic::new(here, doc_cycle(&self.units, &[id], id)));
            }
            let value =
                import_carries_value(&used, &exported, import, &self.units[target].interface);
            self.units[id].deps.push(target);
            self.units[id].value_edge.push(value);
            self.link_doc(target, Some(here))?;
        }
        Ok(())
    }

    fn walk_doc_value(
        &self,
        id: usize,
        color: &mut [Color],
        stack: &mut Vec<usize>,
    ) -> Result<(), Diagnostic> {
        match color[id] {
            Color::Black => return Ok(()),
            Color::Gray => return Ok(()),
            Color::White => {}
        }
        color[id] = Color::Gray;
        stack.push(id);
        for (index, dep) in self.units[id].deps.iter().copied().enumerate() {
            let value = self.units[id]
                .value_edge
                .get(index)
                .copied()
                .unwrap_or(false);
            if !value {
                continue;
            }
            if color[dep] == Color::Gray {
                let here = if id == 0 {
                    self.buffer_module.imports[index].span
                } else {
                    self.buffer_import_span(id)
                };
                return Err(Diagnostic::new(here, doc_cycle(&self.units, stack, dep)));
            }
            self.walk_doc_value(dep, color, stack)?;
        }
        stack.pop();
        color[id] = Color::Black;
        Ok(())
    }

    /// Span of the buffer import that reaches `id`, so a cycle below the buffer
    /// is reported on the import the editor can see.
    fn buffer_import_span(&self, id: usize) -> Span {
        for (index, dep) in self.units[0].deps.iter().copied().enumerate() {
            if dep == id || self.doc_reaches(dep, id) {
                return self.buffer_module.imports[index].span;
            }
        }
        self.buffer_module.span
    }

    fn doc_reaches(&self, from: usize, goal: usize) -> bool {
        let mut seen = HashSet::new();
        let mut stack = vec![from];
        while let Some(id) = stack.pop() {
            if id == goal {
                return true;
            }
            if !seen.insert(id) {
                continue;
            }
            stack.extend(self.units[id].deps.iter().copied());
        }
        false
    }

    fn resolve(&mut self, from: usize, import_path: &str, span: Span) -> Result<usize, Diagnostic> {
        let spec = classify(import_path).ok_or_else(|| missing(span, import_path))?;
        match spec {
            Spec::Local(module_path) => self.resolve_local(from, &module_path, import_path, span),
            Spec::Package { name, subpath } => {
                self.resolve_package(from, &name, &subpath, import_path, span)
            }
        }
    }

    fn resolve_local(
        &mut self,
        from: usize,
        module_path: &str,
        import_path: &str,
        span: Span,
    ) -> Result<usize, Diagnostic> {
        let package_root = self.units[from].package_root.clone();
        if package_root == self.package.root {
            if let Some(id) = self.by_module.get(module_path).copied() {
                return Ok(id);
            }
            let Some(file) = self
                .cache
                .exact_local_file_cached(&self.package.source, module_path)
            else {
                return Err(missing(span, import_path));
            };
            return self.load(
                file,
                package_root,
                Some(module_path.to_string()),
                span,
                import_path,
            );
        }
        if let Some(file) = self.exported_file(&package_root, module_path, span, import_path)? {
            return self.load(
                file,
                package_root,
                Some(module_path.to_string()),
                span,
                import_path,
            );
        }
        if let Some(file) = self
            .cache
            .interface_file_cached(&package_root, module_path)
        {
            return self.load(
                file,
                package_root,
                Some(module_path.to_string()),
                span,
                import_path,
            );
        }
        Err(missing(span, import_path))
    }

    fn resolve_package(
        &mut self,
        from: usize,
        name: &str,
        subpath: &str,
        import_path: &str,
        span: Span,
    ) -> Result<usize, Diagnostic> {
        let start = self.units[from].path.clone();
        if self.units[from].package_root == self.package.root
            && path_under(&self.package.source, &self.units[from].path)
            && self.package.dev_only(name)
        {
            return Err(Diagnostic::new(
                span,
                Error::DevDependency(import_path.to_string()),
            ));
        }
        let dir = start
            .parent()
            .map(Path::to_path_buf)
            .unwrap_or_else(|| start.clone());
        let inst_key = (dir, name.to_string());
        let pkg_root = if let Some(hit) = self.doc_installed.get(&inst_key) {
            hit.clone()
        } else {
            let Some(found) = self.cache.find_installed_cached(&start, name) else {
                return Err(missing(span, import_path));
            };
            self.doc_installed.insert(inst_key, found.clone());
            found
        };
        let exports = self.package_exports(&pkg_root, span, import_path)?;
        let Some(target) = exports.get(&export_key(subpath)).cloned() else {
            return Err(missing(span, import_path));
        };
        let file = target_file(&pkg_root, &target);
        let module_path = if subpath.is_empty() {
            None
        } else {
            Some(subpath.to_string())
        };
        self.load(file, pkg_root, module_path, span, import_path)
    }

    fn load(
        &mut self,
        file: PathBuf,
        package_root: PathBuf,
        module_path: Option<String>,
        span: Span,
        import_path: &str,
    ) -> Result<usize, Diagnostic> {
        if let Some(cached_canon) = self.cache.canonical_paths.get(&file) {
            if let Some(id) = self.by_file.get(cached_canon).copied() {
                self.touched.push(cached_canon.clone());
                return Ok(id);
            }
        }
        if !file.is_file() {
            return Err(missing(span, import_path));
        }
        let canonical_file = self.cache.canonical(&file);
        self.touched.push(canonical_file.clone());
        if let Some(id) = self.by_file.get(&canonical_file).copied() {
            return Ok(id);
        }
        let mode = if file.to_string_lossy().ends_with(".d.ply") {
            ParseMode::Interface
        } else {
            ParseMode::Source
        };
        // The last surface stands in for text that does not check. The import
        // then carries one hint, and the jump is the error in the open text.
        if let Some(checked) = self.open.get(&canonical_file).and_then(|row| row.checked) {
            let parsed = parse(checked, mode).map_err(|error| {
                let (line, col) = line_col(checked, error.span.start);
                Diagnostic::with_code(
                    span,
                    error.code,
                    format!("{}:{line}:{col}: {}", file.display(), error.message),
                )
            })?;
            let shown = module_path.clone().unwrap_or_else(|| file_label(&file));
            let related = self.open.get(&canonical_file).and_then(|row| {
                row.fault.map(|fault| Related {
                    path: canonical_file.display().to_string(),
                    span: fault.span,
                    message: fault.message.clone(),
                })
            });
            self.stale.push(Hint {
                span,
                message: format!("{shown} does not check"),
                related,
                unnecessary: false,
            });
            let used = Arc::new(runtime_words(&parsed));
            let exported = Arc::new(export_name_set(&parsed));
            let interface = Arc::new(parsed.interface_only());
            return Ok(self.insert(
                canonical_file,
                interface,
                used,
                exported,
                package_root,
                module_path,
            ));
        }
        // The editor copy wins over disk, including when the parse fails.
        if let Some(from_editor) = self.open.get(&canonical_file).map(|row| row.text) {
            let parsed = parse(from_editor, mode).map_err(|error| {
                let (line, col) = line_col(from_editor, error.span.start);
                Diagnostic::with_code(
                    span,
                    error.code,
                    format!("{}:{line}:{col}: {}", file.display(), error.message),
                )
            })?;
            let used = Arc::new(runtime_words(&parsed));
            let exported = Arc::new(export_name_set(&parsed));
            let interface = Arc::new(parsed.interface_only());
            return Ok(self.insert(
                canonical_file,
                interface,
                used,
                exported,
                package_root,
                module_path,
            ));
        }
        let (interface, used, exported) =
            self.cache
                .load_disk_module(&canonical_file, &file, mode, span)?;
        Ok(self.insert(
            canonical_file,
            interface,
            used,
            exported,
            package_root,
            module_path,
        ))
    }

    fn package_exports(
        &mut self,
        root: &Path,
        span: Span,
        import_path: &str,
    ) -> Result<Arc<HashMap<String, String>>, Diagnostic> {
        if let Some(hit) = self.doc_pkg_exports.get(root) {
            return Ok(Arc::clone(hit));
        }
        let exports = if root == self.package.root {
            Arc::new(self.package.exports.clone())
        } else {
            self.cache.package_exports_cached(root, span, import_path)?
        };
        self.doc_pkg_exports
            .insert(root.to_path_buf(), Arc::clone(&exports));
        Ok(exports)
    }

    fn noted(
        &self,
        extra_hints: impl FnOnce(&Module, &[ResolvedImport<'_>]) -> Vec<Hint>,
    ) -> (Vec<Diagnostic>, Vec<StackAt>, Vec<Hint>, Option<String>) {
        let import_count = self.buffer_module.imports.len();
        let unit_known: Vec<KnownModule> = (0..self.units.len())
            .map(|id| known_at(&self.units, id))
            .collect();
        let mut knowns = Vec::with_capacity(import_count);
        for index in 0..import_count {
            let dep = self.units[0].deps[index];
            knowns.push(self.closure_without(&unit_known, dep, Some(0)));
        }
        let resolved: Vec<ResolvedImport<'_>> = (0..import_count)
            .map(|index| {
                let dep = self.units[0].deps[index];
                ResolvedImport {
                    provider: self.units[dep].interface.as_ref(),
                    import: &self.buffer_module.imports[index],
                    known: &knowns[index],
                }
            })
            .collect();
        let key = module_key_of(
            &self.units[0].package_root,
            self.units[0].module_path.as_deref(),
        );
        let mut hints = self.stale.clone();
        hints.extend(extra_hints(&self.buffer_module, &resolved));
        let noted = check_and_note(&self.buffer_module, &resolved, &key);
        let surface = noted
            .surface_ready
            .then(|| crate::surface::surface_key(&self.buffer_module));
        let errors = noted.errors;
        let sites = if !noted.sites.is_empty() {
            noted.sites
        } else {
            let sites = collect_sites_with_imports_key(&self.buffer_module, &resolved, &key);
            if sites.is_empty() {
                collect_sites(&self.buffer_module)
            } else {
                sites
            }
        };
        (errors, sites, hints, surface)
    }

    fn dependency_paths(&self) -> Vec<PathBuf> {
        let mut out = Vec::new();
        for path in &self.touched {
            if path == &self.units[0].path || out.contains(path) {
                continue;
            }
            out.push(path.clone());
        }
        out
    }

    fn closure_without(
        &self,
        unit_known: &[KnownModule],
        id: usize,
        skip: Option<usize>,
    ) -> Vec<KnownModule> {
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        let mut pending = vec![id];
        while let Some(current) = pending.pop() {
            if skip == Some(current) || !seen.insert(current) {
                continue;
            }
            out.push(unit_known[current].clone());
            for dep in &self.units[current].deps {
                pending.push(*dep);
            }
        }
        out
    }

    fn exported_file(
        &mut self,
        package_root: &Path,
        module_path: &str,
        span: Span,
        import_path: &str,
    ) -> Result<Option<PathBuf>, Diagnostic> {
        let exports = self.package_exports(package_root, span, import_path)?;
        let Some(target) = exports.get(&export_key(module_path)) else {
            return Ok(None);
        };
        let file = target_file(package_root, target);
        Ok(file.is_file().then_some(file))
    }
}

fn missing(span: Span, import_path: &str) -> Diagnostic {
    Diagnostic::new(span, Error::CannotResolveImport(import_path.to_string()))
}

fn doc_cycle(units: &[DocUnit], stack: &[usize], again: usize) -> Error {
    let start = stack.iter().position(|id| *id == again).unwrap_or(0);
    let mut names: Vec<String> = stack[start..]
        .iter()
        .map(|id| units[*id].label.clone())
        .collect();
    names.push(units[again].label.clone());
    import_cycle(names)
}

impl LoadedUnit for DocUnit {
    fn file(&self) -> &Path {
        &self.path
    }
    fn loaded_interface(&self) -> Arc<Module> {
        Arc::clone(&self.interface)
    }
    fn loaded_root(&self) -> &Path {
        &self.package_root
    }
    fn loaded_module_path(&self) -> Option<&str> {
        self.module_path.as_deref()
    }
    fn dep_ids(&self) -> &[usize] {
        &self.deps
    }
}
