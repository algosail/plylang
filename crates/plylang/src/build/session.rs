use std::collections::{HashMap, HashSet, VecDeque};
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use serde_json::Value;

use crate::ast::{ImportKind, Item, MethodImpl, Module, Term, TermNode};
use crate::check::{check_with_imports_key, KnownModule, ResolvedImport};
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::parser::parse;
use crate::paths::{module_name_from_path, ParseMode};
use crate::span::Span;

use super::header::combine;
use super::interface::interface_text;
use super::js_arity::{exported_arity, JsExport};
use super::package::{
    classify, clear_empty_dirs, collect_output_files, export_key, export_map, find_installed,
    has_top_level_code, interface_file, is_ply_source, module_key_of, module_of_output,
    module_path_of, path_under, target_file, walk_ply, Package, Spec,
};
use super::{
    io_error, known_at, located, os_error, pkg_error, planned_checks, publishes, runtime_js,
    BuildError, LoadedUnit, PlannedCheck,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Color {
    White,
    Gray,
    Black,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Local,
    External,
}

pub(super) struct Unit {
    pub(super) path: PathBuf,
    pub(super) display: String,
    pub(super) source: String,
    /// The module as parsed. A later check of the same file starts from `parsed`.
    pub(super) parsed: Module,
    pub(super) module: Module,
    pub(super) interface: Arc<Module>,
    pub(super) package_root: PathBuf,
    /// `Data/Num` for a file of the package being built.
    pub(super) module_path: Option<String>,
    pub(super) kind: Kind,
    pub(super) color: Color,
    /// One entry per `~`, including a type or a class. Header generation zips
    /// this with the import list.
    pub(super) deps: Vec<usize>,
    /// Parallel to `deps`. True when the import is a JavaScript edge: a word
    /// call, a constructed value, a place, or a re-exported value.
    pub(super) value_edge: Vec<bool>,
    /// True once `deps` has been filled. A cycle stops the walk from re-entering.
    pub(super) linked: bool,
    /// JavaScript modules this unit imports. Filled after check.
    pub(super) js_deps: Vec<usize>,
    /// A deleted file stays in the vector so later units keep their ids.
    pub(super) live: bool,
}

struct UnitSnap {
    source: String,
    parsed: Module,
    module: Module,
    module_path: Option<String>,
    deps: Vec<usize>,
    value_edge: Vec<bool>,
    linked: bool,
    js_deps: Vec<usize>,
    color: Color,
    surface: Vec<String>,
}

pub(super) struct Output {
    pub(super) js_path: PathBuf,
    pub(super) js: String,
    /// False when this module has no runtime file. The text stays for the test
    /// runner. The dist write deletes a stale file and does not announce it.
    pub(super) write_js: bool,
    pub(super) iface_path: PathBuf,
    pub(super) iface: String,
    /// False when `@` names nothing. The dist write deletes a stale interface.
    pub(super) write_iface: bool,
}

pub(super) struct Session {
    pub(super) package: Package,
    pub(super) units: Vec<Unit>,
    pub(super) by_path: HashMap<PathBuf, usize>,
    pub(super) by_module: HashMap<String, usize>,
    pub(super) exports_cache: HashMap<PathBuf, HashMap<String, String>>,
    /// Canonical package root seen for each external npm package name.
    pub(super) seen_packages: HashMap<String, PathBuf>,
    pub(super) topo: Vec<usize>,
    /// Published JavaScript values of each unit. Empty until `fill_surfaces`.
    pub(super) surfaces: Vec<Vec<String>>,
    pub(super) outputs: Vec<Output>,
    /// Bytes last written for each output path.
    pub(super) written: HashMap<PathBuf, String>,
    /// Typecheck `?` forms. `build` and `compile` leave this off.
    pub(super) check_probes: bool,
    /// Put the check functions in the JavaScript. The test runner sets this.
    pub(super) emit_checks: bool,
    /// Import paths are computed from this file when the runner writes elsewhere.
    pub(super) check_header: Option<PathBuf>,
    /// Checks lowered by the latest [`Session::check_unit`] that emitted them.
    pub(super) planned: Vec<PlannedCheck>,
}

impl Session {
    pub(super) fn check_all(&mut self) -> Result<(), BuildError> {
        self.link_live()?;
        self.order_live()?;
        self.fill_surfaces();
        let order = self.topo.clone();
        for id in order {
            self.check_unit(id)?;
        }
        self.reject_js_cycles()
    }

    /// `plylang compile` writes one page. `ply.entry` names its module.
    /// The entry module must contain top-level executable code; otherwise PL0129.
    pub(super) fn prepare_page(&self) -> Result<(), BuildError> {
        let Some(name) = &self.package.entry else {
            let path = self.package.root.join("package.json");
            let text = fs::read_to_string(&path).unwrap_or_default();
            return Err(pkg_error(&path, &text, Error::BrowserEntry));
        };
        let id = *self.by_module.get(name).expect("entry module");
        let module = &self.units[id].module;
        if has_top_level_code(module) {
            return Ok(());
        }
        Err(self.fail(id, Span::new(0, 0), Error::BrowserEntry))
    }

    pub(super) fn write_outputs(&mut self) -> Result<(), BuildError> {
        for index in 0..self.outputs.len() {
            let js_path = self.outputs[index].js_path.clone();
            let js = self.outputs[index].js.clone();
            let write_js = self.outputs[index].write_js;
            let iface_path = self.outputs[index].iface_path.clone();
            let iface = self.outputs[index].iface.clone();
            let write_iface = self.outputs[index].write_iface;
            self.commit_side(&js_path, &js, write_js, false)?;
            self.commit_side(&iface_path, &iface, write_iface, false)?;
        }
        self.sweep_missing_outputs()
    }

    /// Drop module outputs whose source file is gone, then drop empty directories.
    fn sweep_missing_outputs(&mut self) -> Result<(), BuildError> {
        let out = self.package.out.clone();
        if !out.is_dir() {
            return Ok(());
        }
        let mut files = Vec::new();
        collect_output_files(&out, &mut files).map_err(|error| os_error(&out, error))?;
        for path in files {
            let Some(module) = module_of_output(&out, &path) else {
                continue;
            };
            if self.live_local_module(&module) {
                continue;
            }
            self.drop_file(&path)?;
        }
        self.prune_empty_output_dirs()
    }

    fn live_local_module(&self, module: &str) -> bool {
        self.units.iter().any(|unit| {
            unit.live && unit.kind == Kind::Local && unit.module_path.as_deref() == Some(module)
        })
    }

    fn prune_empty_output_dirs(&self) -> Result<(), BuildError> {
        let out = &self.package.out;
        if !out.is_dir() {
            return Ok(());
        }
        let _ = clear_empty_dirs(out).map_err(|error| os_error(out, error))?;
        Ok(())
    }

    /// Re-read one source file and recheck it. An importer is rechecked from
    /// its stored parse when the interface text changed. A check error writes
    /// nothing and leaves the previous module in place.
    pub(super) fn refresh_path(&mut self, path: &Path) -> Result<(), BuildError> {
        if !is_ply_source(path) {
            return Ok(());
        }
        if !path.exists() {
            let Some(id) = self.lookup_path(path) else {
                return Ok(());
            };
            return self.forget_unit(id);
        }
        let canonical = fs::canonicalize(path).map_err(|error| os_error(path, error))?;
        if !self.in_source(&canonical) && !self.in_source(path) {
            return Ok(());
        }
        if let Some(id) = self.lookup_path(&canonical) {
            return self.refresh_existing(id);
        }
        let id = self.add_source_unit(path)?;
        self.refresh_existing(id)
    }

    fn refresh_existing(&mut self, id: usize) -> Result<(), BuildError> {
        let snap = self.snap(id);
        let outputs_len = self.outputs.len();
        let unit_len = self.units.len();
        if let Err(error) = self.read_parse_into(id) {
            return Err(error);
        }
        match self.relink_and_check(id) {
            Ok(iface_changed) => {
                if iface_changed {
                    self.propagate(id)?;
                }
                Ok(())
            }
            Err(error) => {
                self.restore(id, snap);
                self.outputs.truncate(outputs_len);
                self.abandon_newcomers(unit_len);
                Err(error)
            }
        }
    }

    fn propagate(&mut self, origin: usize) -> Result<(), BuildError> {
        let mut queue: VecDeque<usize> = self.direct_importers(origin).into();
        let mut seen = HashSet::from([origin]);
        while let Some(importer) = queue.pop_front() {
            if !seen.insert(importer) || !self.units[importer].live {
                continue;
            }
            if self.recheck_one(importer)? {
                for next in self.direct_importers(importer) {
                    queue.push_back(next);
                }
            }
        }
        Ok(())
    }

    /// Check the unit from its stored parse. On failure the previous module
    /// and the previous output files stay.
    fn recheck_one(&mut self, id: usize) -> Result<bool, BuildError> {
        let snap = self.snap(id);
        let outputs_len = self.outputs.len();
        let unit_len = self.units.len();
        match self.relink_and_check(id) {
            Ok(changed) => Ok(changed),
            Err(error) => {
                self.restore(id, snap);
                self.outputs.truncate(outputs_len);
                self.abandon_newcomers(unit_len);
                Err(error)
            }
        }
    }

    fn relink_and_check(&mut self, id: usize) -> Result<bool, BuildError> {
        self.units[id].module = self.units[id].parsed.clone();
        self.units[id].interface = Arc::new(self.units[id].module.interface_only());
        self.relink(id)?;
        self.fill_missing_surfaces(id);
        self.refresh_surface(id);
        self.units[id].color = Color::Black;
        self.check_unit(id)?;
        self.reject_js_cycles()?;
        self.commit_latest(true)
    }

    fn relink(&mut self, id: usize) -> Result<(), BuildError> {
        self.units[id].deps.clear();
        self.units[id].value_edge.clear();
        self.units[id].js_deps.clear();
        self.units[id].linked = false;
        self.link_unit(id)?;
        let mut reach = HashSet::new();
        let mut pending = vec![id];
        while let Some(current) = pending.pop() {
            if !reach.insert(current) {
                continue;
            }
            pending.extend(self.units[current].deps.iter().copied());
        }
        self.reject_value_cycles(&reach)
    }

    /// `from` can reach `goal` by any import, including a type or a class.
    fn name_reaches(&self, from: usize, goal: usize) -> bool {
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

    fn value_deps(&self, id: usize) -> Vec<usize> {
        self.units[id]
            .deps
            .iter()
            .copied()
            .zip(self.units[id].value_edge.iter().copied())
            .filter_map(|(dep, value)| value.then_some(dep))
            .collect()
    }

    /// Surfaces of modules loaded while relinking. A module that already has
    /// one keeps it. Value dependencies are filled first.
    fn fill_missing_surfaces(&mut self, id: usize) {
        if self.surfaces.len() < self.units.len() {
            self.surfaces.resize(self.units.len(), Vec::new());
        }
        let order = self.value_surface_order(id);
        for dep in order {
            let missing = self.surfaces.get(dep).is_none_or(Vec::is_empty);
            if missing {
                let surface = self.surface_of(dep);
                self.surfaces[dep] = surface;
            }
        }
    }

    /// Value-dependency order of every module `id` imports, `id` itself left out.
    fn value_surface_order(&self, id: usize) -> Vec<usize> {
        let mut order = Vec::new();
        let mut seen = HashSet::from([id]);
        for root in self.units[id].deps.clone() {
            self.push_value_order(root, &mut seen, &mut order);
        }
        order
    }

    fn push_value_order(&self, id: usize, seen: &mut HashSet<usize>, order: &mut Vec<usize>) {
        if !seen.insert(id) {
            return;
        }
        for dep in self.value_deps(id) {
            self.push_value_order(dep, seen, order);
        }
        order.push(id);
    }

    fn refresh_surface(&mut self, id: usize) {
        if self.surfaces.len() < self.units.len() {
            self.surfaces.resize(self.units.len(), Vec::new());
        }
        let surface = self.surface_of(id);
        self.surfaces[id] = surface;
    }

    fn commit_latest(&mut self, announce: bool) -> Result<bool, BuildError> {
        let output = self.outputs.pop().expect("checked local module");
        let iface_changed = match self.written.get(&output.iface_path) {
            Some(have) => have != &output.iface,
            None => output.write_iface || output.iface_path.is_file(),
        };
        self.commit_side(&output.js_path, &output.js, output.write_js, announce)?;
        self.commit_side(
            &output.iface_path,
            &output.iface,
            output.write_iface,
            announce,
        )?;
        if let Some(slot) = self
            .outputs
            .iter_mut()
            .find(|have| have.js_path == output.js_path)
        {
            *slot = output;
        } else {
            self.outputs.push(output);
        }
        Ok(iface_changed)
    }

    /// Write one output, or delete a stale file without printing its path.
    fn commit_side(
        &mut self,
        path: &Path,
        text: &str,
        write: bool,
        announce: bool,
    ) -> Result<(), BuildError> {
        if write {
            self.commit_file(path, text, announce)
        } else {
            self.drop_file(path)
        }
    }

    fn drop_file(&mut self, path: &Path) -> Result<(), BuildError> {
        if path.is_file() {
            fs::remove_file(path).map_err(|error| os_error(path, error))?;
        }
        self.written.remove(path);
        Ok(())
    }

    fn commit_file(&mut self, path: &Path, text: &str, announce: bool) -> Result<(), BuildError> {
        if self.written.get(path).is_some_and(|have| have == text) {
            return Ok(());
        }
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).map_err(|error| os_error(parent, error))?;
        }
        fs::write(path, text).map_err(|error| os_error(path, error))?;
        self.written.insert(path.to_path_buf(), text.to_string());
        if announce {
            self.announce(path);
        }
        Ok(())
    }

    pub(super) fn announce(&self, path: &Path) {
        let text = path
            .strip_prefix(&self.package.root)
            .map(|rel| rel.to_string_lossy().replace('\\', "/"))
            .unwrap_or_else(|_| path.display().to_string());
        println!("{text}");
        let _ = io::stdout().flush();
    }

    fn direct_importers(&self, id: usize) -> Vec<usize> {
        self.units
            .iter()
            .enumerate()
            .filter_map(|(importer, unit)| {
                (unit.live && unit.kind == Kind::Local && unit.deps.contains(&id))
                    .then_some(importer)
            })
            .collect()
    }

    fn read_parse_into(&mut self, id: usize) -> Result<(), BuildError> {
        let path = self.units[id].path.clone();
        let source = fs::read_to_string(&path).map_err(|error| os_error(&path, error))?;
        let module =
            parse(&source, ParseMode::Source).map_err(|error| located(&path, &source, error))?;
        let module_path = self.module_path_for(&path);
        if let Err(message) = module_name_from_path(&format!("{module_path}.ply")) {
            return Err(located(
                &path,
                &source,
                Diagnostic::new(module.span, message),
            ));
        }
        self.units[id].source = source;
        self.units[id].parsed = module.clone();
        self.units[id].interface = Arc::new(module.interface_only());
        self.units[id].module = module;
        self.units[id].module_path = Some(module_path);
        Ok(())
    }

    fn add_source_unit(&mut self, file: &Path) -> Result<usize, BuildError> {
        let canonical = fs::canonicalize(file).map_err(|error| os_error(file, error))?;
        let source = fs::read_to_string(&canonical).map_err(|error| os_error(&canonical, error))?;
        let module = parse(&source, ParseMode::Source)
            .map_err(|error| located(&canonical, &source, error))?;
        let module_path = self.module_path_for(&canonical);
        if let Err(message) = module_name_from_path(&format!("{module_path}.ply")) {
            return Err(located(
                &canonical,
                &source,
                Diagnostic::new(module.span, message),
            ));
        }
        if let Some(id) = self.by_module.get(&module_path).copied() {
            if self.units[id].live && self.units[id].path != canonical {
                return Err(BuildError::plain(format!(
                    "source file clashes with module {module_path}"
                )));
            }
        }
        let id = self.units.len();
        self.by_path.insert(canonical.clone(), id);
        self.by_module.insert(module_path.clone(), id);
        self.units.push(Unit {
            path: canonical.clone(),
            display: file.display().to_string(),
            source,
            parsed: module.clone(),
            interface: Arc::new(module.interface_only()),
            module,
            package_root: self.package.root.clone(),
            module_path: Some(module_path),
            kind: Kind::Local,
            color: Color::White,
            deps: Vec::new(),
            value_edge: Vec::new(),
            linked: false,
            js_deps: Vec::new(),
            live: true,
        });
        if self.surfaces.len() < self.units.len() {
            self.surfaces.resize(self.units.len(), Vec::new());
        }
        Ok(id)
    }

    fn forget_unit(&mut self, id: usize) -> Result<(), BuildError> {
        let importers = self.direct_importers(id);
        if let Some(module_path) = self.units[id].module_path.clone() {
            let js = self.package.out.join(&module_path).with_extension("js");
            let iface = self.package.out.join(format!("{module_path}.d.ply"));
            self.remove_output(&js)?;
            self.remove_output(&iface)?;
            if self.by_module.get(&module_path).copied() == Some(id) {
                self.by_module.remove(&module_path);
            }
        }
        let path = self.units[id].path.clone();
        if self.by_path.get(&path).copied() == Some(id) {
            self.by_path.remove(&path);
        }
        self.units[id].live = false;
        self.units[id].deps.clear();
        self.units[id].value_edge.clear();
        self.units[id].js_deps.clear();
        self.units[id].linked = false;
        for importer in importers {
            self.recheck_one(importer)?;
        }
        self.prune_empty_output_dirs()
    }

    fn remove_output(&mut self, path: &Path) -> Result<(), BuildError> {
        if path.is_file() {
            fs::remove_file(path).map_err(|error| os_error(path, error))?;
            self.announce(path);
        }
        self.written.remove(path);
        self.outputs
            .retain(|output| output.js_path != path && output.iface_path != path);
        Ok(())
    }

    fn lookup_path(&self, path: &Path) -> Option<usize> {
        if let Ok(canonical) = fs::canonicalize(path) {
            if let Some(id) = self.by_path.get(&canonical).copied() {
                if self.units[id].live {
                    return Some(id);
                }
            }
        }
        let wanted = self.source_tail(path);
        self.units.iter().position(|unit| {
            unit.live
                && unit.kind == Kind::Local
                && (unit.path == path || self.source_tail(&unit.path) == wanted && wanted.is_some())
        })
    }

    fn source_tail(&self, path: &Path) -> Option<PathBuf> {
        path.strip_prefix(&self.package.source)
            .ok()
            .map(Path::to_path_buf)
            .or_else(|| {
                let source = fs::canonicalize(&self.package.source).ok()?;
                let file = fs::canonicalize(path).ok()?;
                file.strip_prefix(&source).ok().map(Path::to_path_buf)
            })
    }

    fn in_source(&self, path: &Path) -> bool {
        self.source_tail(path).is_some_and(|rel| {
            !rel.components().any(|component| {
                let text = component.as_os_str().to_string_lossy();
                text.starts_with('.') || text == "node_modules"
            })
        })
    }

    fn module_path_for(&self, file: &Path) -> String {
        if let Some(rel) = self.source_tail(file) {
            return module_path_of(&self.package.source, &self.package.source.join(rel));
        }
        module_path_of(&self.package.source, file)
    }

    fn snap(&self, id: usize) -> UnitSnap {
        let unit = &self.units[id];
        UnitSnap {
            source: unit.source.clone(),
            parsed: unit.parsed.clone(),
            module: unit.module.clone(),
            module_path: unit.module_path.clone(),
            deps: unit.deps.clone(),
            value_edge: unit.value_edge.clone(),
            linked: unit.linked,
            js_deps: unit.js_deps.clone(),
            color: unit.color,
            surface: self.surfaces.get(id).cloned().unwrap_or_default(),
        }
    }

    fn restore(&mut self, id: usize, snap: UnitSnap) {
        let unit = &mut self.units[id];
        unit.source = snap.source;
        unit.parsed = snap.parsed;
        unit.interface = Arc::new(snap.module.interface_only());
        unit.module = snap.module;
        unit.module_path = snap.module_path;
        unit.deps = snap.deps;
        unit.value_edge = snap.value_edge;
        unit.linked = snap.linked;
        unit.js_deps = snap.js_deps;
        unit.color = snap.color;
        if self.surfaces.len() <= id {
            self.surfaces.resize(id + 1, Vec::new());
        }
        self.surfaces[id] = snap.surface;
    }

    fn abandon_newcomers(&mut self, before: usize) {
        for id in before..self.units.len() {
            if self.units[id].color != Color::Black {
                self.units[id].color = Color::White;
                self.units[id].deps.clear();
                self.units[id].value_edge.clear();
                self.units[id].js_deps.clear();
                self.units[id].linked = false;
            }
        }
    }

    /// Check one local module and the imports it reaches, then return its JavaScript.
    pub(super) fn emit_one(&mut self, id: usize) -> Result<String, BuildError> {
        self.link_unit(id)?;
        self.order_from(id)?;
        self.fill_surfaces();
        let order = self.topo.clone();
        for unit in order {
            self.check_unit(unit)?;
        }
        self.reject_js_cycles()?;
        let module_path = self.units[id].module_path.clone().expect("local module");
        let js_path = self.package.out.join(module_path).with_extension("js");
        Ok(self
            .outputs
            .iter()
            .find(|output| output.js_path == js_path)
            .map(|output| output.js.clone())
            .expect("checked local module has javascript"))
    }

    pub(super) fn collect_sources(&mut self) -> Result<(), BuildError> {
        if !self.package.source.is_dir() {
            return Err(io_error(
                &self.package.source,
                Error::SourceDirectoryNotFound,
            ));
        }
        let mut files = Vec::new();
        walk_ply(&self.package.source, &self.package.out, &mut files)
            .map_err(|error| os_error(&self.package.source, error))?;
        files.sort();
        for file in files {
            let source = fs::read_to_string(&file).map_err(|error| os_error(&file, error))?;
            let module = parse(&source, ParseMode::Source)
                .map_err(|error| located(&file, &source, error))?;
            let module_path = module_path_of(&self.package.source, &file);
            if let Err(message) = module_name_from_path(&format!("{module_path}.ply")) {
                return Err(located(
                    &file,
                    &source,
                    Diagnostic::new(module.span, message),
                ));
            }
            let canonical = fs::canonicalize(&file).unwrap_or(file.clone());
            let id = self.units.len();
            self.by_path.insert(canonical.clone(), id);
            self.by_module.insert(module_path.clone(), id);
            self.units.push(Unit {
                path: canonical,
                display: file.display().to_string(),
                source,
                parsed: module.clone(),
                interface: Arc::new(module.interface_only()),
                module,
                package_root: self.package.root.clone(),
                module_path: Some(module_path),
                kind: Kind::Local,
                color: Color::White,
                deps: Vec::new(),
                value_edge: Vec::new(),
                linked: false,
                js_deps: Vec::new(),
                live: true,
            });
        }
        Ok(())
    }

    fn link_live(&mut self) -> Result<(), BuildError> {
        let mut index = 0;
        while index < self.units.len() {
            if self.units[index].live {
                self.link_unit(index)?;
            }
            index += 1;
        }
        Ok(())
    }

    fn order_live(&mut self) -> Result<(), BuildError> {
        let reach: HashSet<usize> = (0..self.units.len())
            .filter(|id| self.units[*id].live)
            .collect();
        self.order_ids(&reach)
    }

    pub(super) fn order_from(&mut self, root: usize) -> Result<(), BuildError> {
        let mut reach = HashSet::new();
        let mut pending = vec![root];
        while let Some(id) = pending.pop() {
            if !self.units[id].live || !reach.insert(id) {
                continue;
            }
            pending.extend(self.units[id].deps.iter().copied());
        }
        self.order_ids(&reach)
    }

    /// Check order: JavaScript dependencies first, then a one-way type or class
    /// import whose target cannot import this module back. A mutual name cycle
    /// stays unordered so each side reads the other's parse.
    fn order_ids(&mut self, reach: &HashSet<usize>) -> Result<(), BuildError> {
        self.reject_value_cycles(reach)?;
        let mut edges = vec![Vec::new(); self.units.len()];
        for id in reach.iter().copied() {
            for (index, dep) in self.units[id].deps.iter().copied().enumerate() {
                let value = self.units[id]
                    .value_edge
                    .get(index)
                    .copied()
                    .unwrap_or(false);
                if value || !self.name_reaches(dep, id) {
                    edges[id].push(dep);
                }
            }
        }
        let mut color = vec![Color::White; self.units.len()];
        self.topo.clear();
        for id in 0..self.units.len() {
            if reach.contains(&id) {
                self.topo_visit(id, &edges, &mut color)?;
            }
        }
        Ok(())
    }

    fn reject_value_cycles(&self, reach: &HashSet<usize>) -> Result<(), BuildError> {
        let mut color = vec![Color::White; self.units.len()];
        for id in 0..self.units.len() {
            if reach.contains(&id) {
                self.walk_value(id, &mut color, &mut Vec::new())?;
            }
        }
        Ok(())
    }

    fn walk_value(
        &self,
        id: usize,
        color: &mut [Color],
        stack: &mut Vec<usize>,
    ) -> Result<(), BuildError> {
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
                let span = self.units[id].module.imports[index].span;
                return Err(self.fail(id, span, cycle_message(&self.units, stack, dep)));
            }
            self.walk_value(dep, color, stack)?;
        }
        stack.pop();
        color[id] = Color::Black;
        Ok(())
    }

    fn topo_visit(
        &mut self,
        id: usize,
        edges: &[Vec<usize>],
        color: &mut [Color],
    ) -> Result<(), BuildError> {
        match color[id] {
            Color::Black => return Ok(()),
            Color::Gray => {
                return Err(self.fail(
                    id,
                    self.units[id].module.span,
                    cycle_message(&self.units, &[id], id),
                ));
            }
            Color::White => {}
        }
        color[id] = Color::Gray;
        let deps = edges[id].clone();
        for dep in deps {
            if color[dep] == Color::Gray {
                let span = self.units[id]
                    .module
                    .imports
                    .iter()
                    .zip(self.units[id].deps.iter())
                    .find(|(_, target)| **target == dep)
                    .map(|(import, _)| import.span)
                    .unwrap_or(self.units[id].module.span);
                return Err(self.fail(id, span, cycle_message(&self.units, &[id, dep], id)));
            }
            self.topo_visit(dep, edges, color)?;
        }
        color[id] = Color::Black;
        self.topo.push(id);
        Ok(())
    }

    /// Resolve every import. A type or a class edge is recorded and is not a cycle.
    /// A module that imports itself is a cycle. `linked` stops a name cycle from looping.
    pub(super) fn link_unit(&mut self, id: usize) -> Result<(), BuildError> {
        if !self.units[id].live || self.units[id].linked {
            return Ok(());
        }
        self.units[id].linked = true;
        let module = self.units[id].module.clone();
        let used = runtime_words(&module);
        let exported = export_name_set(&module);
        for import in &module.imports {
            let target = self.resolve(id, &import.path, import.span)?;
            if target == id {
                return Err(self.fail(id, import.span, cycle_message(&self.units, &[id], id)));
            }
            let value = import_carries_value(&used, &exported, import, &self.units[target].module);
            self.units[id].deps.push(target);
            self.units[id].value_edge.push(value);
            self.link_unit(target)?;
        }
        Ok(())
    }

    fn resolve(&mut self, from: usize, import_path: &str, span: Span) -> Result<usize, BuildError> {
        let spec = classify(import_path).ok_or_else(|| {
            self.fail(
                from,
                span,
                Error::CannotResolveImport(import_path.to_string()),
            )
        })?;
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
    ) -> Result<usize, BuildError> {
        let package_root = self.units[from].package_root.clone();
        if package_root == self.package.root {
            if let Some(id) = self.by_module.get(module_path).copied() {
                return Ok(id);
            }
            return Err(self.fail(
                from,
                span,
                Error::CannotResolveImport(import_path.to_string()),
            ));
        }
        if let Some(file) = self.exported_file(&package_root, module_path) {
            return self.load_external(file, package_root, Some(module_path.to_string()));
        }
        if let Some(file) = interface_file(&package_root, module_path) {
            return self.load_external(file, package_root, Some(module_path.to_string()));
        }
        Err(self.fail(
            from,
            span,
            Error::CannotResolveImport(import_path.to_string()),
        ))
    }

    fn resolve_package(
        &mut self,
        from: usize,
        name: &str,
        subpath: &str,
        import_path: &str,
        span: Span,
    ) -> Result<usize, BuildError> {
        if self.units[from].package_root == self.package.root
            && path_under(&self.package.source, &self.units[from].path)
            && self.package.dev_only(name)
        {
            return Err(self.fail(from, span, Error::DevDependency(import_path.to_string())));
        }
        let start = self.units[from].path.clone();
        let Some(pkg_root) = find_installed(&start, name) else {
            return Err(self.fail(
                from,
                span,
                Error::CannotResolveImport(import_path.to_string()),
            ));
        };
        let canonical_root = fs::canonicalize(&pkg_root).unwrap_or_else(|_| pkg_root.clone());
        if let Some(previous) = self.seen_packages.get(name) {
            if previous != &canonical_root {
                return Err(self.fail(
                    from,
                    span,
                    Error::DuplicatePackage {
                        name: name.to_string(),
                        first: previous.display().to_string(),
                        second: canonical_root.display().to_string(),
                    },
                ));
            }
        } else {
            self.seen_packages
                .insert(name.to_string(), canonical_root);
        }
        let exports = self.package_exports(&pkg_root)?;
        let Some(target) = exports.get(&export_key(subpath)).cloned() else {
            return Err(self.fail(
                from,
                span,
                Error::CannotResolveImport(import_path.to_string()),
            ));
        };
        let file = target_file(&pkg_root, &target);
        if !file.is_file() {
            return Err(self.fail(
                from,
                span,
                Error::CannotResolveImport(import_path.to_string()),
            ));
        }
        let module_path = if subpath.is_empty() {
            None
        } else {
            Some(subpath.to_string())
        };
        self.load_external(file, pkg_root, module_path)
    }

    /// An exports entry, when the key exists and the file is on disk.
    fn exported_file(&mut self, package_root: &Path, module_path: &str) -> Option<PathBuf> {
        let exports = self.package_exports(package_root).ok()?;
        let target = exports.get(&export_key(module_path))?;
        let file = target_file(package_root, target);
        file.is_file().then_some(file)
    }

    fn load_external(
        &mut self,
        file: PathBuf,
        package_root: PathBuf,
        module_path: Option<String>,
    ) -> Result<usize, BuildError> {
        let canonical = fs::canonicalize(&file).unwrap_or_else(|_| file.clone());
        if let Some(id) = self.by_path.get(&canonical).copied() {
            return Ok(id);
        }
        let source = fs::read_to_string(&file).map_err(|error| os_error(&file, error))?;
        let module =
            parse(&source, ParseMode::Interface).map_err(|error| located(&file, &source, error))?;
        let id = self.units.len();
        self.by_path.insert(canonical.clone(), id);
        self.units.push(Unit {
            path: canonical,
            display: file.display().to_string(),
            source,
            parsed: module.clone(),
            interface: Arc::new(module.interface_only()),
            module,
            package_root,
            module_path,
            kind: Kind::External,
            color: Color::White,
            deps: Vec::new(),
            value_edge: Vec::new(),
            linked: false,
            js_deps: Vec::new(),
            live: true,
        });
        Ok(id)
    }

    fn package_exports(&mut self, root: &Path) -> Result<HashMap<String, String>, BuildError> {
        if let Some(cached) = self.exports_cache.get(root) {
            return Ok(cached.clone());
        }
        if root == self.package.root {
            return Ok(self.package.exports.clone());
        }
        let path = root.join("package.json");
        let text = fs::read_to_string(&path).map_err(|error| os_error(&path, error))?;
        let value: Value = serde_json::from_str(&text)
            .map_err(|_| pkg_error(&path, &text, Error::PackageJsonInvalid))?;
        let exports = export_map(&value);
        self.exports_cache
            .insert(root.to_path_buf(), exports.clone());
        Ok(exports)
    }

    pub(super) fn check_unit(&mut self, id: usize) -> Result<(), BuildError> {
        let import_count = self.units[id].module.imports.len();
        let mut providers = Vec::with_capacity(import_count);
        let mut knowns = Vec::with_capacity(import_count);
        let mut imports = Vec::with_capacity(import_count);
        for index in 0..import_count {
            let dep = self.units[id].deps[index];
            providers.push(self.units[dep].module.clone());
            // Leave this module out. Its types are staged locally, and pulling
            // it back would install its data and its instances twice.
            knowns.push(self.closure_without(dep, Some(id)));
            imports.push(self.units[id].module.imports[index].clone());
        }
        let resolved: Vec<ResolvedImport<'_>> = (0..import_count)
            .map(|index| ResolvedImport {
                provider: &providers[index],
                import: &imports[index],
                known: &knowns[index],
            })
            .collect();
        let module = self.units[id].module.clone();
        let key = module_key_of(
            &self.units[id].package_root,
            self.units[id].module_path.as_deref(),
        );
        let checked = check_with_imports_key(&module, &resolved, &key, self.check_probes)
            .map_err(|error| self.fail_diagnostic(id, error))?;
        self.units[id].js_deps = self.javascript_deps(id, &checked.anf);
        if self.units[id].kind == Kind::External {
            return Ok(());
        }
        // Attach inferred types for exported top-level variables with omitted annotations
        // so downstream intra-package modules see their types when importing this unit.
        for (name, ty_str) in &checked.var_types {
            let is_mut = self.units[id].module.items.iter().any(|item| match item {
                Item::Exec(terms) => terms.iter().any(|t| {
                    matches!(&t.node, TermNode::VarDecl { name: n, mutable: true, .. } if n == name)
                }),
                _ => false,
            });
            let dir = if is_mut { "var" } else { "val" };
            let snippet = format!(
                ".language {} ;\n.{dir} {name} ( {ty_str} ) ;\n",
                crate::LANGUAGE_VERSION
            );
            if let Ok(parsed_var) = parse(&snippet, ParseMode::Interface) {
                for item in parsed_var.items {
                    if matches!(item, Item::Var(_)) {
                        self.units[id].module.items.push(item);
                    }
                }
            }
        }
        if !checked.var_types.is_empty() {
            self.units[id].interface = Arc::new(self.units[id].module.interface_only());
        }
        let module = self.units[id].module.clone();
        self.check_foreign(id, &checked.foreign_arity)?;
        let module_path = self.units[id].module_path.clone().expect("local module");
        let js_path = self.package.out.join(&module_path).with_extension("js");
        let iface_path = self.package.out.join(format!("{module_path}.d.ply"));
        let source = self.units[id].source.clone();
        self.planned = if self.emit_checks {
            planned_checks(&source, &module, &checked.anf)
        } else {
            Vec::new()
        };
        let header_at = self.check_header.clone().unwrap_or_else(|| js_path.clone());
        let anf = if self.emit_checks {
            checked.anf.with_checks()
        } else {
            checked.anf
        };
        let header = self.js_header(id, &header_at, &anf);
        let body = anf.javascript();
        let js = combine(&header, &body);
        let iface = interface_text(&module, &checked.var_types, &checked.synth_sigs);
        let is_entry = self.package.entry.as_deref() == Some(module_path.as_str());
        let write_js = runtime_js(&module, &js, is_entry);
        let write_iface = publishes(&module);
        self.outputs.push(Output {
            js_path,
            js,
            write_js,
            iface_path,
            iface,
            write_iface,
        });
        Ok(())
    }

    fn closure_without(&self, id: usize, skip: Option<usize>) -> Vec<KnownModule> {
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        let mut pending = vec![id];
        while let Some(current) = pending.pop() {
            if skip == Some(current) || !seen.insert(current) {
                continue;
            }
            out.push(known_at(&self.units, current));
            for dep in &self.units[current].deps {
                pending.push(*dep);
            }
        }
        out
    }

    pub(super) fn reject_js_cycles(&self) -> Result<(), BuildError> {
        let mut color = vec![Color::White; self.units.len()];
        for id in 0..self.units.len() {
            if self.units[id].live {
                self.walk_js(id, &mut color, &mut Vec::new())?;
            }
        }
        Ok(())
    }

    fn walk_js(
        &self,
        id: usize,
        color: &mut [Color],
        stack: &mut Vec<usize>,
    ) -> Result<(), BuildError> {
        match color[id] {
            Color::Black => return Ok(()),
            Color::Gray => return Ok(()),
            Color::White => {}
        }
        color[id] = Color::Gray;
        stack.push(id);
        for dep in self.units[id].js_deps.clone() {
            if color[dep] == Color::Gray {
                let span = self.units[id]
                    .module
                    .imports
                    .iter()
                    .zip(self.units[id].deps.iter())
                    .find(|(_, target)| **target == dep)
                    .map(|(import, _)| import.span)
                    .unwrap_or(self.units[id].module.span);
                return Err(self.fail(id, span, cycle_message(&self.units, stack, dep)));
            }
            self.walk_js(dep, color, stack)?;
        }
        stack.pop();
        color[id] = Color::Black;
        Ok(())
    }

    fn check_foreign(&self, id: usize, arities: &[(String, usize)]) -> Result<(), BuildError> {
        if arities.is_empty() {
            return Ok(());
        }
        let Some(js_path) = self.foreign_js(id) else {
            let name = &arities[0].0;
            return Err(self.fail_on_def(id, name, Error::PackageJsonNoForeign));
        };
        let source = fs::read_to_string(&js_path).map_err(|error| os_error(&js_path, error))?;
        for (name, expected) in arities {
            match exported_arity(&source, name) {
                JsExport::Missing => {
                    return Err(self.fail_on_def(
                        id,
                        name,
                        Error::ForeignNotExported(name.to_string()),
                    ));
                }
                JsExport::Unknown => {}
                JsExport::Arity(found) if found != *expected => {
                    return Err(self.fail_on_def(
                        id,
                        name,
                        Error::ForeignArity {
                            name: name.to_string(),
                            expected: *expected,
                            found,
                        },
                    ));
                }
                JsExport::Arity(_) => {}
            }
        }
        Ok(())
    }

    pub(super) fn fail(&self, id: usize, span: Span, error: Error) -> BuildError {
        located(
            Path::new(&self.units[id].display),
            &self.units[id].source,
            Diagnostic::new(span, error),
        )
    }

    pub(super) fn fail_diagnostic(&self, id: usize, diagnostic: Diagnostic) -> BuildError {
        located(
            Path::new(&self.units[id].display),
            &self.units[id].source,
            diagnostic,
        )
    }

    pub(super) fn fail_on_def(&self, id: usize, name: &str, error: Error) -> BuildError {
        let span = self.units[id]
            .module
            .items
            .iter()
            .find_map(|item| match item {
                Item::Def(def) if def.name == name => Some(def.name_span),
                _ => None,
            })
            .unwrap_or(self.units[id].module.span);
        self.fail(id, span, error)
    }
}


impl LoadedUnit for Unit {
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


/// A bound name is a JavaScript edge when this module calls it, builds it,
/// reads or writes it as a place, or publishes it again. A type, a class, a
/// method, a pattern, and a `?` check are not.
pub(super) fn import_carries_value(
    used: &HashSet<String>,
    exported: &HashSet<String>,
    import: &crate::ast::Import,
    target: &Module,
) -> bool {
    if import.reexport {
        return match &import.kind {
            ImportKind::All => {
                target.has_reexports()
                    || published_names(target)
                        .iter()
                        .any(|remote| !matches!(bound_kind(target, remote), BoundKind::TypeOnly))
            }
            ImportKind::List(names) => names
                .iter()
                .any(|name| !matches!(bound_kind(target, &name.remote), BoundKind::TypeOnly)),
            ImportKind::Alias { .. } => false,
        };
    }
    match &import.kind {
        ImportKind::All => {
            if target.has_reexports() && (!used.is_empty() || !exported.is_empty()) {
                return true;
            }
            published_names(target).iter().any(|remote| {
                (used.contains(remote.as_str()) || exported.contains(remote.as_str()))
                    && !matches!(bound_kind(target, remote), BoundKind::TypeOnly)
            })
        }
        ImportKind::Alias { name: alias, .. } => {
            let prefix = format!("{alias}/");
            let mut published: Option<HashSet<String>> = None;
            for word in used {
                if let Some(remote) = word.strip_prefix(&prefix) {
                    if !matches!(bound_kind(target, remote), BoundKind::TypeOnly) {
                        return true;
                    }
                    let pub_set = published
                        .get_or_insert_with(|| published_names(target).into_iter().collect());
                    if !pub_set.contains(remote) {
                        return true;
                    }
                }
            }
            for word in exported {
                if let Some(remote) = word.strip_prefix(&prefix) {
                    if !matches!(bound_kind(target, remote), BoundKind::TypeOnly) {
                        let pub_set = published
                            .get_or_insert_with(|| published_names(target).into_iter().collect());
                        if pub_set.contains(remote) {
                            return true;
                        }
                    }
                }
            }
            false
        }
        ImportKind::List(names) => names.iter().any(|name| {
            (used.contains(&name.local) || exported.contains(&name.local))
                && !matches!(bound_kind(target, &name.remote), BoundKind::TypeOnly)
        }),
    }
}

enum BoundKind {
    Value,
    TypeOnly,
    Unknown,
}

fn bound_kind(module: &Module, name: &str) -> BoundKind {
    for item in &module.items {
        match item {
            Item::Data(data) if data.ctors.iter().any(|ctor| ctor.name == name) => {
                return BoundKind::Value;
            }
            Item::Def(def) if def.name == name => return BoundKind::Value,
            Item::Var(var) if var.name == name => return BoundKind::Value,
            Item::Exec(terms) => {
                for term in terms {
                    match &term.node {
                        TermNode::VarDecl { name: v, .. } if v == name => return BoundKind::Value,
                        TermNode::LocalDef(def) if def.name == name => return BoundKind::Value,
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    for item in &module.items {
        match item {
            Item::Data(data) if data.name == name => return BoundKind::TypeOnly,
            Item::Synonym(synonym) if synonym.name == name => return BoundKind::TypeOnly,
            Item::Class(class)
                if class.name == name || class.methods.iter().any(|method| method.name == name) =>
            {
                return BoundKind::TypeOnly;
            }
            _ => {}
        }
    }
    BoundKind::Unknown
}

fn published_names(module: &Module) -> Vec<String> {
    module
        .exports
        .list()
        .map(|list| list.names.iter().map(|item| item.name.clone()).collect())
        .unwrap_or_default()
}

pub(super) fn export_name_set(module: &Module) -> HashSet<String> {
    published_names(module).into_iter().collect()
}

/// Words and variable writes outside `?`. Patterns are not walked.
pub(super) fn runtime_words(module: &Module) -> HashSet<String> {
    let mut names = HashSet::new();
    for item in &module.items {
        match item {
            Item::Def(def) => {
                collect_runtime(&def.body, &mut names);
                for clause in &def.clauses {
                    collect_runtime(&clause.body, &mut names);
                }
            }
            Item::Exec(terms) => collect_runtime(terms, &mut names),
            Item::Instance(instance) => {
                for method in &instance.methods {
                    match &method.body {
                        MethodImpl::Word(word) => {
                            names.insert(word.clone());
                        }
                        MethodImpl::Quote(term) => {
                            collect_runtime(std::slice::from_ref(term), &mut names);
                        }
                    }
                }
            }
            Item::Data(_)
            | Item::Synonym(_)
            | Item::Class(_)
            | Item::Var(_)
            | Item::Probe(_) => {}
        }
    }
    names
}

fn collect_runtime(terms: &[Term], names: &mut HashSet<String>) {
    for term in terms {
        match &term.node {
            TermNode::Word(name) | TermNode::VarSet { name, .. } => {
                names.insert(name.clone());
            }
            TermNode::Quote(body) | TermNode::Array(body) => collect_runtime(body, names),
            TermNode::RecordConstruct { ctor, fields, .. } => {
                names.insert(ctor.clone());
                for field in fields {
                    collect_runtime(&field.terms, names);
                }
            }
            TermNode::RecordUpdate { fields } => {
                for field in fields {
                    collect_runtime(&field.terms, names);
                }
            }
            TermNode::Match(clauses) => {
                for clause in clauses {
                    collect_runtime(&clause.body, names);
                }
            }
            TermNode::LocalDef(def) => {
                collect_runtime(&def.body, names);
                for clause in &def.clauses {
                    collect_runtime(&clause.body, names);
                }
            }
            TermNode::Lit(_)
            | TermNode::Field(_)
            | TermNode::Unpack(_)
            | TermNode::FieldSet(_)
            | TermNode::VarDecl { .. }
            | TermNode::LocalData(_)
            | TermNode::LocalSynonym(_) => {}
        }
    }
}

pub(super) fn import_cycle(names: Vec<String>) -> Error {
    Error::ImportCycle(names.join(", "))
}

fn cycle_message(units: &[Unit], stack: &[usize], again: usize) -> Error {
    let start = stack.iter().position(|id| *id == again).unwrap_or(0);
    let mut names: Vec<String> = stack[start..]
        .iter()
        .map(|id| unit_label(&units[*id]))
        .collect();
    names.push(unit_label(&units[again]));
    import_cycle(names)
}

fn unit_label(unit: &Unit) -> String {
    unit.module_path
        .as_deref()
        .map(|path| path.replace('/', "."))
        .unwrap_or_else(|| file_label(&unit.path))
}

pub(super) fn file_label(path: &Path) -> String {
    let name = path
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("external");
    name.strip_suffix(".d.ply")
        .or_else(|| name.strip_suffix(".ply"))
        .unwrap_or(name)
        .to_string()
}

