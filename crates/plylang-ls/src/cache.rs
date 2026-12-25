//! Bounded, mtime- and open-buffer-validated cache for compact module metadata.
//!
//! Stores only lightweight pre-formatted completion entries, class headers, and
//! record/synonym field declarations — full parsed ASTs (`Def.body`, tests, etc.)
//! are dropped immediately after extraction. Every table enforces a hard LRU cap.

use std::collections::hash_map::DefaultHasher;
use std::collections::HashMap;
use std::fs;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::SystemTime;

use plylang::ast::{
    method_doc, method_line, scheme_string, type_string, Class, Ctor, Data, Item, Module, Scheme,
    Stack, StackEffect, StackTail, Synonym, Type,
};
use plylang::surface::{self, Found};
use plylang::{mode_from_path, parse, provider_file};

use crate::complete::CompletionKind;

const MAX_PROVIDERS: usize = 512;
const MAX_EXPORTS: usize = 256;
const MAX_FIELDS: usize = 256;

/// Unsaved editor text for an open document, keyed by canonical path.
pub struct OpenBuffer<'a> {
    pub text: &'a str,
    pub checked: Option<&'a str>,
    pub version: Option<i32>,
}

pub type OpenBuffers<'a> = HashMap<PathBuf, OpenBuffer<'a>>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum FileStamp {
    Disk { modified: SystemTime, len: u64 },
    Open { version: Option<i32>, hash: u64 },
}

/// One pre-formatted completion variant of an exported symbol (no AST bodies).
pub struct ExportVariant {
    pub kind: CompletionKind,
    pub detail: String,
    pub doc: String,
}

/// Compact summary of one exported symbol.
pub struct ExportEntry {
    pub name: String,
    pub variants: Vec<ExportVariant>,
    /// Populated only when this export is a typeclass itself.
    pub class: Option<Class>,
}

/// Deep public exports of one module, plus stamps of every file in its re-export closure.
pub struct ModuleExports {
    pub entries: Vec<ExportEntry>,
    pub names: Vec<String>,
    pub by_name: HashMap<String, usize>,
    deps: Vec<(PathBuf, FileStamp)>,
}

impl ModuleExports {
    pub fn get(&self, name: &str) -> Option<&ExportEntry> {
        self.by_name.get(name).map(|&idx| &self.entries[idx])
    }
}

#[derive(Clone)]
pub struct ProductDecl {
    pub name: String,
    pub params: Vec<String>,
    /// Fields offered when the value is not narrowed. A sum contributes the
    /// names that every constructor has, with the same type.
    pub fields: Vec<(String, Type)>,
    pub ctors: Vec<(String, Vec<(String, Type)>)>,
    pub opaque: bool,
}

#[derive(Clone)]
pub struct SynonymDecl {
    pub name: String,
    pub params: Vec<String>,
    pub rhs: Type,
}

/// Compact record/synonym declarations of one module (no function bodies).
pub struct ModuleFields {
    pub products: Vec<ProductDecl>,
    pub synonyms: Vec<SynonymDecl>,
    pub imports: Vec<String>,
    stamp: FileStamp,
}

/// Simple hash map with a hard capacity cap that evicts the oldest 25% of entries.
struct LruMap<K, V> {
    cap: usize,
    tick: u64,
    entries: HashMap<K, (u64, V)>,
}

impl<K: Eq + Hash + Clone, V> LruMap<K, V> {
    fn new(cap: usize) -> Self {
        Self {
            cap,
            tick: 0,
            entries: HashMap::new(),
        }
    }

    fn get(&mut self, key: &K) -> Option<&V> {
        self.tick += 1;
        let tick = self.tick;
        let entry = self.entries.get_mut(key)?;
        entry.0 = tick;
        Some(&entry.1)
    }

    fn remove(&mut self, key: &K) {
        self.entries.remove(key);
    }

    fn insert(&mut self, key: K, value: V) {
        self.tick += 1;
        let tick = self.tick;
        if !self.entries.contains_key(&key) && self.entries.len() >= self.cap {
            self.evict_quarter();
        }
        self.entries.insert(key, (tick, value));
    }

    fn evict_quarter(&mut self) {
        let drop_count = (self.cap / 4).max(1);
        let mut by_age: Vec<(u64, K)> = self
            .entries
            .iter()
            .map(|(k, (t, _))| (*t, k.clone()))
            .collect();
        by_age.sort_unstable_by_key(|(t, _)| *t);
        for (_, key) in by_age.into_iter().take(drop_count) {
            self.entries.remove(&key);
        }
    }
}

pub struct WorkspaceCache {
    /// `(from_dir, import_path) -> resolved canonical provider file`.
    providers: LruMap<(PathBuf, String), PathBuf>,
    /// `canonical_path -> compact deep public exports`.
    exports: LruMap<PathBuf, Arc<ModuleExports>>,
    /// `canonical_path -> compact product & synonym declarations`.
    fields: LruMap<PathBuf, Arc<ModuleFields>>,
}

impl Default for WorkspaceCache {
    fn default() -> Self {
        Self::new()
    }
}

impl WorkspaceCache {
    pub fn new() -> Self {
        Self {
            providers: LruMap::new(MAX_PROVIDERS),
            exports: LruMap::new(MAX_EXPORTS),
            fields: LruMap::new(MAX_FIELDS),
        }
    }

    /// Resolve `import_path` relative to `from`, caching positive resolutions verified by `is_file()`.
    pub fn resolve_provider(&mut self, from: &Path, import_path: &str) -> Option<PathBuf> {
        let dir = from
            .parent()
            .map(Path::to_path_buf)
            .unwrap_or_else(|| PathBuf::from("."));
        let key = (dir, import_path.to_string());
        if let Some(cached) = self.providers.get(&key).cloned() {
            if cached.is_file() {
                return Some(cached);
            }
            self.providers.remove(&key);
        }
        let resolved = provider_file(from, import_path)?;
        let canon = canonical_fast(&resolved);
        self.providers.insert(key, canon.clone());
        Some(canon)
    }

    /// Return compact deep public exports of `file`, recomputing in a single pass only
    /// when `file` or any file in its re-export closure changed. Parsed ASTs are dropped
    /// immediately after compact metadata extraction.
    pub fn exports_of(
        &mut self,
        file: &Path,
        open: &OpenBuffers<'_>,
    ) -> Option<Arc<ModuleExports>> {
        if let Some(cached) = self.exports.get(&file.to_path_buf()).cloned() {
            if deps_fresh(&cached.deps, open) {
                return Some(cached);
            }
        }
        let canon = canonical_fast(file);
        if canon != file {
            if let Some(cached) = self.exports.get(&canon).cloned() {
                if deps_fresh(&cached.deps, open) {
                    return Some(cached);
                }
            }
        }
        let root_stamp = stamp_of(&canon, open)?;
        let root_module = parse_file(&canon, open)?;
        let mut deps: Vec<(PathBuf, FileStamp)> = vec![(canon.clone(), root_stamp)];
        let mut scratch: HashMap<PathBuf, Arc<Module>> = HashMap::new();
        scratch.insert(canon.clone(), Arc::clone(&root_module));
        let raw_items = {
            let mut load = |start: &Path, import_path: &str| -> Option<(PathBuf, Arc<Module>)> {
                let target = self.resolve_provider(start, import_path)?;
                if let Some(module) = scratch.get(&target) {
                    return Some((target, Arc::clone(module)));
                }
                let stamp = stamp_of(&target, open)?;
                let module = parse_file(&target, open)?;
                if !deps.iter().any(|(seen, _)| seen == &target) {
                    deps.push((target.clone(), stamp));
                }
                scratch.insert(target.clone(), Arc::clone(&module));
                Some((target, module))
            };
            surface::public_exports_deep(&root_module, &canon, &mut load)
        };
        drop(scratch);
        drop(root_module);

        let mut entries = Vec::with_capacity(raw_items.len());
        let mut names = Vec::with_capacity(raw_items.len());
        let mut by_name = HashMap::with_capacity(raw_items.len());
        for exported in raw_items {
            let (variants, class) = match exported.found {
                Some(ref found) => compact_found(found, &exported.origin_name),
                None => (Vec::new(), None),
            };
            let idx = entries.len();
            names.push(exported.name.clone());
            by_name.insert(exported.name.clone(), idx);
            entries.push(ExportEntry {
                name: exported.name,
                variants,
                class,
            });
        }
        let entry = Arc::new(ModuleExports {
            entries,
            names,
            by_name,
            deps,
        });
        self.exports.insert(canon, Arc::clone(&entry));
        Some(entry)
    }

    /// Return compact product & synonym declarations of `file` (no function bodies).
    pub fn fields_of(
        &mut self,
        file: &Path,
        open: &OpenBuffers<'_>,
    ) -> Option<Arc<ModuleFields>> {
        if let Some(stamp) = stamp_of(file, open) {
            if let Some(cached) = self.fields.get(&file.to_path_buf()).cloned() {
                if cached.stamp == stamp {
                    return Some(cached);
                }
            }
        }
        let canon = canonical_fast(file);
        let stamp = stamp_of(&canon, open)?;
        if canon != file {
            if let Some(cached) = self.fields.get(&canon).cloned() {
                if cached.stamp == stamp {
                    return Some(cached);
                }
            }
        }
        let module = parse_file(&canon, open)?;
        let (products, synonyms) = extract_module_fields(&module);
        let imports = module
            .imports
            .iter()
            .map(|imp| imp.path.clone())
            .collect();
        let entry = Arc::new(ModuleFields {
            products,
            synonyms,
            imports,
            stamp,
        });
        self.fields.insert(canon, Arc::clone(&entry));
        Some(entry)
    }
}

pub fn extract_module_fields(module: &Module) -> (Vec<ProductDecl>, Vec<SynonymDecl>) {
    let mut products: Vec<ProductDecl> = Vec::new();
    let mut synonyms: Vec<SynonymDecl> = Vec::new();
    for item in &module.items {
        match item {
            Item::Data(data) => {
                if products.iter().any(|have| have.name == data.name) {
                    continue;
                }
                if data.foreign || data.ctors.is_empty() {
                    continue;
                }
                let ctors: Vec<(String, Vec<(String, Type)>)> = data
                    .ctors
                    .iter()
                    .map(|ctor| {
                        (
                            ctor.name.clone(),
                            ctor.fields
                                .iter()
                                .filter_map(|field| {
                                    field.name.clone().map(|name| (name, field.ty.clone()))
                                })
                                .collect(),
                        )
                    })
                    .collect();
                if ctors.iter().all(|(_, fields)| fields.is_empty()) {
                    continue;
                }
                let fields = if ctors.len() == 1 {
                    ctors[0].1.clone()
                } else {
                    common_fields(&ctors)
                };
                products.push(ProductDecl {
                    name: data.name.clone(),
                    params: data.params.clone(),
                    fields,
                    ctors,
                    opaque: data.opaque,
                });
            }
            Item::Synonym(synonym) => {
                if synonyms.iter().any(|have| have.name == synonym.name) {
                    continue;
                }
                synonyms.push(SynonymDecl {
                    name: synonym.name.clone(),
                    params: synonym.params.clone(),
                    rhs: synonym.rhs.clone(),
                });
            }
            Item::Def(_)
            | Item::Class(_)
            | Item::Instance(_)
            | Item::Var(_)
            | Item::Exec(_)
            | Item::Probe(_) => {}
        }
    }
    (products, synonyms)
}

fn common_fields(ctors: &[(String, Vec<(String, Type)>)]) -> Vec<(String, Type)> {
    let Some((_, first)) = ctors.first() else {
        return Vec::new();
    };
    first
        .iter()
        .filter(|(name, ty)| {
            ctors.iter().skip(1).all(|(_, fields)| {
                fields
                    .iter()
                    .any(|(other, other_ty)| other == name && other_ty == ty)
            })
        })
        .cloned()
        .collect()
}

fn compact_found(found: &Found, name: &str) -> (Vec<ExportVariant>, Option<Class>) {
    let mut variants = Vec::new();
    let mut class_out = None;
    match found {
        Found::Data(data) => {
            if data.name == name {
                variants.push(ExportVariant {
                    kind: CompletionKind::Type,
                    detail: type_detail(data),
                    doc: doc_text(&data.doc),
                });
            }
            if let Some(ctor) = data.ctors.iter().find(|ctor| ctor.name == name) {
                variants.push(ExportVariant {
                    kind: CompletionKind::Constructor,
                    detail: ctor_detail(data, ctor),
                    doc: doc_text(&data.doc),
                });
            }
        }
        Found::Synonym(synonym) if synonym.name == name => {
            variants.push(ExportVariant {
                kind: CompletionKind::Type,
                detail: synonym_detail(synonym),
                doc: doc_text(&synonym.doc),
            });
        }
        Found::Class(class) if class.name == name => {
            variants.push(ExportVariant {
                kind: CompletionKind::Class,
                detail: class_detail(class),
                doc: doc_text(&class.doc),
            });
            class_out = Some(class.clone());
        }
        Found::Class(class) => {
            if let Some(method) = class.methods.iter().find(|method| method.name == name) {
                variants.push(ExportVariant {
                    kind: CompletionKind::Word,
                    detail: method_line(class, method),
                    doc: doc_text(method_doc(class, method)),
                });
            }
        }
        Found::Def(def) if def.name == name => {
            variants.push(ExportVariant {
                kind: CompletionKind::Word,
                detail: scheme_string(&def.scheme),
                doc: doc_text(&def.doc),
            });
        }
        Found::Var(var) if var.name == name => {
            variants.push(ExportVariant {
                kind: CompletionKind::Word,
                detail: format!("-- {}", type_string(&var.ty)),
                doc: doc_text(&var.doc),
            });
        }
        _ => {}
    }
    (variants, class_out)
}

fn class_detail(class: &Class) -> String {
    if class.params.is_empty() {
        format!(".class {}", class.name)
    } else {
        format!(".class {} {}", class.name, class.params.join(" "))
    }
}

fn synonym_detail(synonym: &Synonym) -> String {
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

fn doc_text(doc: &str) -> String {
    if doc.is_empty() {
        String::new()
    } else {
        doc.replace("```", "\\`\\`\\`")
    }
}

fn deps_fresh(deps: &[(PathBuf, FileStamp)], open: &OpenBuffers<'_>) -> bool {
    deps.iter()
        .all(|(dep, stamp)| stamp_of(dep, open) == Some(*stamp))
}

fn parse_file(canon: &Path, open: &OpenBuffers<'_>) -> Option<Arc<Module>> {
    let mode = mode_from_path(&canon.to_string_lossy());
    let module = if let Some(buf) = open.get(canon) {
        parse(buf.text, mode)
            .ok()
            .or_else(|| buf.checked.and_then(|checked| parse(checked, mode).ok()))?
    } else {
        let source = fs::read_to_string(canon).ok()?;
        parse(&source, mode).ok()?
    };
    Some(Arc::new(module))
}

fn stamp_of(path: &Path, open: &OpenBuffers<'_>) -> Option<FileStamp> {
    if let Some(buf) = open.get(path) {
        let mut hasher = DefaultHasher::new();
        buf.text.hash(&mut hasher);
        return Some(FileStamp::Open {
            version: buf.version,
            hash: hasher.finish(),
        });
    }
    let meta = fs::metadata(path).ok()?;
    let modified = meta.modified().ok()?;
    Some(FileStamp::Disk {
        modified,
        len: meta.len(),
    })
}

fn canonical_fast(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

#[cfg(test)]
mod tests {
    use super::LruMap;

    #[test]
    fn lru_evicts_oldest_entries_when_full() {
        let mut map = LruMap::new(4);
        map.insert("a", 1);
        map.insert("b", 2);
        map.insert("c", 3);
        map.insert("d", 4);
        // Touch "a" so "b" becomes the oldest entry.
        assert_eq!(map.get(&"a"), Some(&1));
        map.insert("e", 5);
        assert!(map.entries.len() <= 4);
        assert_eq!(map.get(&"a"), Some(&1));
        assert_eq!(map.get(&"b"), None);
        assert_eq!(map.get(&"e"), Some(&5));
    }
}
