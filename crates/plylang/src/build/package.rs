use std::collections::{HashMap, HashSet};
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};

use serde_json::Value;

use crate::ast::Module;
use crate::codes::Error;
use crate::parser::parse;
use crate::paths::{module_name_from_path, ParseMode};
use crate::LANGUAGE_VERSION;

use super::{os_error, pkg_error, BuildError, SessionOver};

#[derive(Clone)]
pub(crate) struct Package {
    pub(crate) root: PathBuf,
    pub(crate) source: PathBuf,
    /// npm `name`, when the field is a non-empty string.
    pub(crate) name: Option<String>,
    /// Hand-written JavaScript for `foreign` words. `None` when the package has none.
    pub(super) foreign: Option<PathBuf>,
    pub(crate) out: PathBuf,
    pub(crate) out_rel: String,
    pub(crate) exports: HashMap<String, String>,
    /// Module opened by a pathless package import and the `exports` key `.`.
    pub(crate) entry: Option<String>,
    pub(super) dependencies: HashSet<String>,
    pub(super) dev_dependencies: HashSet<String>,
    pub(super) optional_dependencies: HashSet<String>,
    pub(super) peer_dependencies: HashSet<String>,
}

impl Package {
    /// Listed in `devDependencies` and in none of the other dependency objects.
    pub(super) fn dev_only(&self, name: &str) -> bool {
        self.dev_dependencies.contains(name)
            && !self.dependencies.contains(name)
            && !self.optional_dependencies.contains(name)
            && !self.peer_dependencies.contains(name)
    }
}

pub(super) enum Spec {
    Local(String),
    Package { name: String, subpath: String },
}

/// Import paths the package of `from_file` can name: files under the source
/// directory, then `ply` exports of installed dependencies. The current file
/// is left out. A source file does not see a package that is only a devDependency.
pub fn available_import_paths(from_file: &Path) -> Vec<String> {
    let Some(root) = find_ply_root(from_file) else {
        return Vec::new();
    };
    let Ok(package) = read_package(&root) else {
        return Vec::new();
    };
    let current = module_path_under(&package, from_file);
    let mut paths = Vec::new();
    let mut files = Vec::new();
    if package.source.is_dir() {
        let _ = walk_ply(&package.source, &package.out, &mut files);
    }
    for file in files {
        let module_path = module_path_of(&package.source, &file);
        if current.as_deref() == Some(module_path.as_str()) {
            continue;
        }
        if module_name_from_path(&format!("{module_path}.ply")).is_err() {
            continue;
        }
        paths.push(module_path);
    }
    let library = path_under(&package.source, from_file);
    let text = fs::read_to_string(root.join("package.json")).unwrap_or_default();
    if let Ok(value) = serde_json::from_str::<Value>(&text) {
        for field in ["dependencies", "devDependencies", "optionalDependencies"] {
            if library && field == "devDependencies" {
                continue;
            }
            let Some(deps) = value.get(field).and_then(Value::as_object) else {
                continue;
            };
            for name in deps.keys() {
                let Some(installed) = find_installed(from_file, name) else {
                    continue;
                };
                let Ok(pkg_text) = fs::read_to_string(installed.join("package.json")) else {
                    continue;
                };
                let Ok(pkg) = serde_json::from_str::<Value>(&pkg_text) else {
                    continue;
                };
                for key in export_map(&pkg).keys() {
                    if let Some(path) = package_import_path(name, key) {
                        paths.push(path);
                    }
                }
            }
        }
    }
    paths.sort();
    paths.dedup();
    paths
}

fn package_import_path(name: &str, key: &str) -> Option<String> {
    if key == "." {
        return Some(name.to_string());
    }
    let rest = key.strip_prefix("./")?;
    if rest.is_empty() {
        Some(name.to_string())
    } else {
        Some(format!("{name}/{rest}"))
    }
}

fn module_path_under(package: &Package, file: &Path) -> Option<String> {
    let file = canonical(file);
    let source = canonical(&package.source);
    if !file.starts_with(&source) {
        return None;
    }
    Some(module_path_of(&source, &file))
}

enum Located {
    Local(PathBuf),
    Package {
        root: PathBuf,
        manifest: Value,
        file: PathBuf,
    },
}

fn locate_import(from_file: &Path, import_path: &str) -> Option<Located> {
    match classify(import_path)? {
        Spec::Local(module_path) => {
            let root = find_ply_root(from_file)?;
            let package = read_package(&root).ok()?;
            if let Some(source_file) = exact_local_file(&package.source, &module_path) {
                return Some(Located::Local(source_file));
            }
            if let Some(file) = interface_file(&package.root, &module_path) {
                return Some(Located::Local(file));
            }
            None
        }
        Spec::Package { name, subpath } => {
            let root = find_installed(from_file, &name)?;
            let text = fs::read_to_string(root.join("package.json")).ok()?;
            let manifest: Value = serde_json::from_str(&text).ok()?;
            let target = export_map(&manifest).get(&export_key(&subpath))?.clone();
            let file = target_file(&root, &target);
            Some(Located::Package {
                root,
                manifest,
                file,
            })
        }
    }
}

/// Read the module an import names, for hover and completion. Missing packages yield `None`.
/// This is the exported file. Go to definition uses [`provider_file`], which prefers source.
pub fn load_provider(from_file: &Path, import_path: &str) -> Option<Module> {
    let file = match locate_import(from_file, import_path)? {
        Located::Local(file) | Located::Package { file, .. } => file,
    };
    read_module(&file)
}

/// The file an import names. A package export under `ply.out` that ends in `.d.ply`
/// yields the matching file under `ply.source` when that source file exists.
pub fn provider_file(from_file: &Path, import_path: &str) -> Option<PathBuf> {
    let file = match locate_import(from_file, import_path)? {
        Located::Local(file) => file,
        Located::Package {
            root,
            manifest,
            file,
        } => source_beside_interface(&root, &manifest, &file).unwrap_or(file),
    };
    file.is_file().then_some(file)
}

/// `dist/Ply/Ref.d.ply` beside `src/Ply/Ref.ply`. The interface stays when the source is absent.
fn source_beside_interface(root: &Path, manifest: &Value, file: &Path) -> Option<PathBuf> {
    let file_name = file.file_name()?.to_str()?;
    if !file_name.ends_with(".d.ply") {
        return None;
    }
    let ply = manifest.get("ply")?;
    let source_rel = clean_rel(ply.get("source").and_then(Value::as_str).unwrap_or("src"));
    let out_rel = clean_rel(ply.get("out").and_then(Value::as_str).unwrap_or("dist"));
    if source_rel.is_empty() || out_rel.is_empty() {
        return None;
    }
    let rel = file.strip_prefix(root.join(&out_rel)).ok()?;
    let rel = rel.to_str()?.replace('\\', "/");
    let stem = rel.strip_suffix(".d.ply")?;
    let source_file = root.join(source_rel).join(format!("{stem}.ply"));
    source_file.is_file().then_some(source_file)
}


pub(super) fn read_package(root: &Path) -> Result<Package, BuildError> {
    let path = root.join("package.json");
    let text = fs::read_to_string(&path).map_err(|error| os_error(&path, error))?;
    let value: Value = serde_json::from_str(&text)
        .map_err(|_| pkg_error(&path, &text, Error::PackageJsonInvalid))?;
    let Some(ply) = value.get("ply") else {
        return Err(pkg_error(&path, &text, Error::PackageJsonNoPly));
    };
    let source_rel = match ply.get("source") {
        None => "src".to_string(),
        Some(value) => {
            let Some(text_rel) = value.as_str() else {
                return Err(pkg_error(&path, &text, Error::PackageJsonSource));
            };
            clean_rel(text_rel)
        }
    };
    let out_rel = match ply.get("out") {
        None => "dist".to_string(),
        Some(value) => {
            let Some(text_rel) = value.as_str() else {
                return Err(pkg_error(&path, &text, Error::PackageJsonOut));
            };
            clean_rel(text_rel)
        }
    };
    let Some(language) = ply.get("language").and_then(Value::as_u64) else {
        return Err(pkg_error(&path, &text, Error::PackageJsonLanguage));
    };
    if language == 0 || language > u64::from(u32::MAX) {
        return Err(pkg_error(&path, &text, Error::PackageJsonLanguage));
    }
    let language = language as u32;
    if language > LANGUAGE_VERSION {
        return Err(pkg_error(
            &path,
            &text,
            Error::LanguageTooNew {
                version: language,
                compiler: LANGUAGE_VERSION,
            },
        ));
    }
    if source_rel.is_empty() || out_rel.is_empty() || source_rel == out_rel {
        return Err(pkg_error(&path, &text, Error::OutSameAsSource));
    }
    let foreign = match ply.get("foreign") {
        None => {
            let rel = "foreign";
            let dir = root.join(rel);
            if dir.is_dir() {
                if rel == source_rel
                    || rel == out_rel
                    || nests(rel, &source_rel)
                    || nests(rel, &out_rel)
                {
                    return Err(pkg_error(&path, &text, Error::ForeignSameDirectory));
                }
                Some(dir)
            } else {
                None
            }
        }
        Some(value) => {
            let Some(rel) = value.as_str() else {
                return Err(pkg_error(&path, &text, Error::PackageJsonForeign));
            };
            let rel = clean_rel(rel);
            if rel.is_empty()
                || rel == source_rel
                || rel == out_rel
                || nests(&rel, &source_rel)
                || nests(&rel, &out_rel)
            {
                return Err(pkg_error(&path, &text, Error::ForeignSameDirectory));
            }
            Some(root.join(rel))
        }
    };
    let entry = match ply.get("entry") {
        None => None,
        Some(value) => {
            let Some(name) = value.as_str() else {
                return Err(pkg_error(&path, &text, Error::PackageJsonEntry));
            };
            let name = clean_rel(name);
            module_name_from_path(&format!("{name}.ply"))
                .map_err(|error| pkg_error(&path, &text, error))?;
            Some(name)
        }
    };
    if ply.get("target").is_some() {
        return Err(pkg_error(&path, &text, Error::PackageJsonTarget));
    }
    let name = value
        .get("name")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|name| !name.is_empty())
        .map(str::to_string);
    Ok(Package {
        source: root.join(&source_rel),
        name,
        foreign,
        out: root.join(&out_rel),
        out_rel,
        exports: export_map(&value),
        entry,
        dependencies: name_set(&value, "dependencies"),
        dev_dependencies: name_set(&value, "devDependencies"),
        optional_dependencies: name_set(&value, "optionalDependencies"),
        peer_dependencies: name_set(&value, "peerDependencies"),
        root: root.to_path_buf(),
    })
}

fn name_set(value: &Value, field: &str) -> HashSet<String> {
    value
        .get(field)
        .and_then(Value::as_object)
        .map(|map| map.keys().cloned().collect())
        .unwrap_or_default()
}

pub(crate) fn open_package(dir: &Path) -> Result<Package, BuildError> {
    let root = fs::canonicalize(dir).map_err(|error| os_error(dir, error))?;
    read_package(&root)
}

/// One directory lies inside the other. `src` and `src/js` overlap; `src` and `foreign` do not.
fn nests(path: &str, other: &str) -> bool {
    path.starts_with(&format!("{other}/")) || other.starts_with(&format!("{path}/"))
}

pub(super) fn export_map(value: &Value) -> HashMap<String, String> {
    let mut map = HashMap::new();
    let Some(exports) = value.get("exports").and_then(Value::as_object) else {
        return map;
    };
    for (key, child) in exports {
        if let Some(target) = ply_target(child) {
            map.insert(key.clone(), target);
        }
    }
    map
}

fn ply_target(value: &Value) -> Option<String> {
    if let Some(text) = value.as_str() {
        return Some(text.to_string());
    }
    if let Some(text) = value.get("ply").and_then(Value::as_str) {
        return Some(text.to_string());
    }
    let object = value.as_object()?;
    for child in object.values() {
        if let Some(text) = child.get("ply").and_then(Value::as_str) {
            return Some(text.to_string());
        }
    }
    None
}

pub(super) fn classify(path: &str) -> Option<Spec> {
    if path.is_empty() || path.starts_with('.') || path.starts_with('/') {
        return None;
    }
    if let Some(rest) = path.strip_prefix('@') {
        let mut parts = rest.splitn(3, '/');
        let scope = parts.next()?;
        let name = parts.next()?;
        if scope.is_empty() || name.is_empty() {
            return None;
        }
        let subpath = parts.next().unwrap_or("").to_string();
        return Some(Spec::Package {
            name: format!("@{scope}/{name}"),
            subpath,
        });
    }
    let first = path.split('/').next()?;
    if first.chars().next()?.is_ascii_uppercase() {
        return Some(Spec::Local(path.to_string()));
    }
    let mut parts = path.splitn(2, '/');
    let name = parts.next()?.to_string();
    if name.is_empty() {
        return None;
    }
    Some(Spec::Package {
        name,
        subpath: parts.next().unwrap_or("").to_string(),
    })
}

pub(super) fn export_key(subpath: &str) -> String {
    if subpath.is_empty() {
        ".".to_string()
    } else {
        format!("./{subpath}")
    }
}

pub(super) fn target_file(root: &Path, target: &str) -> PathBuf {
    let relative = target.strip_prefix("./").unwrap_or(target);
    root.join(relative)
}

pub(crate) fn find_installed(start: &Path, name: &str) -> Option<PathBuf> {
    let mut dir = start.parent()?.to_path_buf();
    loop {
        let candidate = dir.join("node_modules").join(name);
        if candidate.join("package.json").is_file() {
            return Some(candidate);
        }
        if !dir.pop() {
            return None;
        }
    }
}

pub(super) fn path_under(dir: &Path, file: &Path) -> bool {
    if !dir.exists() {
        return false;
    }
    canonical(file).starts_with(&canonical(dir))
}

pub(super) fn find_ply_root(start: &Path) -> Option<PathBuf> {
    let mut dir = if start.is_dir() {
        start.to_path_buf()
    } else {
        start.parent()?.to_path_buf()
    };
    loop {
        let package_json = dir.join("package.json");
        if package_json.is_file() {
            if let Ok(text) = fs::read_to_string(&package_json) {
                if let Ok(value) = serde_json::from_str::<Value>(&text) {
                    if value.get("ply").and_then(Value::as_object).is_some() {
                        return Some(dir);
                    }
                }
            }
        }
        if !dir.pop() {
            return None;
        }
    }
}

pub fn read_module(path: &Path) -> Option<Module> {
    let source = fs::read_to_string(path).ok()?;
    let text = path.to_string_lossy();
    let mode = if text.ends_with(".d.ply") {
        ParseMode::Interface
    } else {
        ParseMode::Source
    };
    parse(&source, mode).ok()
}

pub(super) fn is_ply_source(path: &Path) -> bool {
    let Some(name) = path.file_name().and_then(|name| name.to_str()) else {
        return false;
    };
    name.ends_with(".ply") && !name.ends_with(".d.ply")
}

/// `Words/Sort.js` and `Words/Sort.d.ply` name the module `Words/Sort`.
/// A path that is not a module, such as `script.js`, stays.
pub(super) fn module_of_output(out_dir: &Path, file: &Path) -> Option<String> {
    let rel = file.strip_prefix(out_dir).ok()?;
    let rel = rel.to_str()?.replace('\\', "/");
    let ply = if let Some(stem) = rel.strip_suffix(".d.ply") {
        format!("{stem}.ply")
    } else {
        let stem = rel.strip_suffix(".js")?;
        format!("{stem}.ply")
    };
    Some(module_name_from_path(&ply).ok()?.join("/"))
}

pub(super) fn collect_output_files(dir: &Path, files: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let file_type = entry.file_type()?;
        let path = entry.path();
        if file_type.is_dir() && !file_type.is_symlink() {
            collect_output_files(&path, files)?;
        } else {
            files.push(path);
        }
    }
    Ok(())
}

/// True when `dir` has nothing left. The caller removes `dir`; this function
/// does not remove the directory it was given.
pub(super) fn clear_empty_dirs(dir: &Path) -> std::io::Result<bool> {
    let mut empty = true;
    let mut children = Vec::new();
    for entry in fs::read_dir(dir)? {
        children.push(entry?);
    }
    for entry in children {
        let file_type = entry.file_type()?;
        if file_type.is_dir() && !file_type.is_symlink() {
            let path = entry.path();
            if clear_empty_dirs(&path)? {
                fs::remove_dir(&path)?;
            } else {
                empty = false;
            }
        } else {
            empty = false;
        }
    }
    Ok(empty)
}

pub(crate) fn walk_ply(dir: &Path, out: &Path, files: &mut Vec<PathBuf>) -> std::io::Result<()> {
    if !dir.exists() {
        return Ok(());
    }
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        if path.starts_with(out) {
            continue;
        }
        let name = entry.file_name();
        let name = name.to_string_lossy();
        if path.is_dir() {
            if name.starts_with('.') || name == "node_modules" {
                continue;
            }
            walk_ply(&path, out, files)?;
        } else if name.ends_with(".ply") && !name.ends_with(".d.ply") {
            files.push(path);
        }
    }
    Ok(())
}

pub(crate) fn module_path_of(source: &Path, file: &Path) -> String {
    let relative = file
        .strip_prefix(source)
        .unwrap_or(file)
        .to_string_lossy()
        .replace('\\', "/");
    relative
        .strip_suffix(".ply")
        .unwrap_or(&relative)
        .to_string()
}


/// Package root and module path. The same module is the same instance origin
/// whether the file on disk is source or a generated interface.
pub(super) fn module_key_of(package_root: &Path, module_path: Option<&str>) -> String {
    match module_path {
        Some(path) if !path.is_empty() => format!("{}\n{path}", package_root.display()),
        _ => String::new(),
    }
}

/// Locate `base/rel` only when every path segment matches the exact on-disk
/// casing, so case-insensitive filesystems agree with `plylang build`.
pub(super) fn exact_file_under(base: &Path, rel: &str) -> Option<PathBuf> {
    let file = base.join(rel);
    if !file.is_file() {
        return None;
    }
    let mut cur = base.to_path_buf();
    for segment in rel.split('/') {
        if segment.is_empty() {
            return None;
        }
        let found = fs::read_dir(&cur)
            .ok()?
            .filter_map(Result::ok)
            .any(|entry| entry.file_name() == OsStr::new(segment));
        if !found {
            return None;
        }
        cur.push(segment);
    }
    Some(cur)
}

/// `{source}/{module}.ply` only when every directory and file segment matches
/// the exact casing on disk.
pub(super) fn exact_local_file(source: &Path, module_path: &str) -> Option<PathBuf> {
    if module_path.is_empty() {
        return None;
    }
    exact_file_under(source, &format!("{module_path}.ply"))
}

/// `{ply.out}/{module}.d.ply` when that file exists. A package specifier still
/// resolves only through `exports`. This is the sibling of a local import.
pub(super) fn interface_file(package_root: &Path, module_path: &str) -> Option<PathBuf> {
    if module_path.is_empty() {
        return None;
    }
    let text = fs::read_to_string(package_root.join("package.json")).ok()?;
    let value: Value = serde_json::from_str(&text).ok()?;
    let out = value.get("ply")?.get("out")?.as_str()?;
    let out = clean_rel(out);
    if out.is_empty() {
        return None;
    }
    exact_file_under(&package_root.join(out), &format!("{module_path}.d.ply"))
}

pub fn load_surface(from: &Path, import_path: &str) -> Option<(PathBuf, Module)> {
    let file = provider_file(from, import_path)?;
    let module = read_module(&file)?;
    Some((file, module))
}

pub(super) fn clean_rel(path: &str) -> String {
    let mut path = path.replace('\\', "/");
    while let Some(rest) = path.strip_prefix("./") {
        path = rest.to_string();
    }
    path.trim_matches('/').to_string()
}

pub(super) fn has_top_level_code(module: &Module) -> bool {
    module.has_top_level_code()
}

/// Apply one run's `--entry`, `--out`, and `--foreign`. The package file stays as it was.
pub(super) fn apply_over(package: &mut Package, over: &SessionOver) -> Result<(), BuildError> {
    if over.entry.is_none() && over.out_rel.is_none() && over.foreign.is_none() {
        return Ok(());
    }
    let manifest = package.root.join("package.json");
    let text = fs::read_to_string(&manifest).unwrap_or_default();
    if let Some(entry) = &over.entry {
        let name = clean_rel(entry);
        module_name_from_path(&format!("{name}.ply"))
            .map_err(|error| pkg_error(&manifest, &text, error))?;
        package.entry = Some(name);
    }
    if let Some(out) = &over.out_rel {
        let rel = kept_text(&manifest, &text, out)?;
        package.out_rel = rel.clone();
        package.out = package.root.join(rel);
    }
    if let Some(foreign) = &over.foreign {
        let rel = kept_text(&manifest, &text, foreign)?;
        package.foreign = Some(package.root.join(rel));
    }
    if over.out_rel.is_some() || over.foreign.is_some() {
        check_directories(package, &manifest, &text)?;
    }
    Ok(())
}

pub(super) fn kept_rel(package: &Package, raw: &str) -> Result<String, BuildError> {
    let manifest = package.root.join("package.json");
    let text = fs::read_to_string(&manifest).unwrap_or_default();
    kept_text(&manifest, &text, raw)
}

fn kept_text(manifest: &Path, text: &str, raw: &str) -> Result<String, BuildError> {
    if path_leaves(raw) {
        return Err(pkg_error(
            manifest,
            text,
            Error::PathLeavesPackage(raw.to_string()),
        ));
    }
    Ok(clean_rel(raw))
}

fn path_leaves(raw: &str) -> bool {
    if raw.is_empty() || Path::new(raw).is_absolute() {
        return true;
    }
    let cleaned = clean_rel(raw);
    cleaned.is_empty()
        || cleaned
            .split('/')
            .any(|part| part.is_empty() || part == "..")
}

fn check_directories(package: &Package, manifest: &Path, text: &str) -> Result<(), BuildError> {
    let source_rel = package_rel(&package.root, &package.source);
    let out_rel = &package.out_rel;
    if source_rel.is_empty()
        || out_rel.is_empty()
        || source_rel == *out_rel
        || nests(&source_rel, out_rel)
    {
        return Err(pkg_error(manifest, text, Error::OutSameAsSource));
    }
    if let Some(foreign) = &package.foreign {
        let rel = package_rel(&package.root, foreign);
        if rel.is_empty()
            || rel == source_rel
            || rel == *out_rel
            || nests(&rel, &source_rel)
            || nests(&rel, out_rel)
        {
            return Err(pkg_error(manifest, text, Error::ForeignSameDirectory));
        }
    }
    Ok(())
}

pub(super) fn canonical(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

pub(super) fn package_rel(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .map(|rel| rel.to_string_lossy().replace('\\', "/"))
        .unwrap_or_default()
}
