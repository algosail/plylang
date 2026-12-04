//! Stack checker. One snoc-list, Hindley–Milner unification, no subtyping.
//!
//! A signature's outer tail and its named tails are rigid, so a body cannot
//! consume below what the signature wrote. An implicit tail inside a quotation
//! type is universally quantified on that `Fun` node (`quant`). Every use of a
//! polymorphic quotation instantiates a fresh copy of its `quant` tails, so
//! retained copies (`dup`, `dup2`, `over`) keep their general type.
//!
//! Quotation literals `[ ... ]` are inferred eagerly on a fresh tail to produce
//! their principal stack-effect type, with field projections on open type
//! variables deferred alongside typeclass constraints. Effect labels are not
//! part of the language; a quotation still carries an empty effect row so
//! function types stay uniform.

mod elab;
mod imports;
mod instance;
mod lower;
mod patterns;
mod quote;
mod types;
mod unify;
#[cfg(test)]
mod tests;

use elab::collect_ty_vars;
use imports::{find_def, instance_key, known_at, place_def, place_graph, subst_type};
use types::*;

use std::cell::Cell;
use std::collections::{HashMap, HashSet};

use crate::ast::{Import, Item, Lit, Module, Scheme, Term, TermNode};

use crate::builtin;
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::parser::parse;
use crate::paths::ParseMode;
use crate::span::Span;
pub use lower::javascript;

pub fn check(module: &Module) -> Result<(), Diagnostic> {
    with_checker(|checker| checker.check_module(module))
}

/// One module in an import closure, with the file that declared it.
/// The same `origin` is the same nominal types.
pub struct KnownModule {
    pub origin: String,
    pub module: Module,
    /// File origins of `module.imports`, in order.
    pub deps: Vec<String>,
    /// Package root and module path. Empty uses `origin` as the instance identity.
    pub module_key: String,
}

#[cfg(test)]
impl KnownModule {
    pub(crate) fn new(origin: impl Into<String>, module: Module) -> Self {
        Self {
            origin: origin.into(),
            module,
            deps: Vec::new(),
            module_key: String::new(),
        }
    }
}

pub struct ResolvedImport<'a> {
    pub provider: &'a Module,
    pub import: &'a Import,
    /// `provider` plus every module its signatures can mention.
    pub known: &'a [KnownModule],
}

#[derive(Debug)]
pub(crate) struct CheckedModule {
    pub anf: crate::anf::AnfModule,
    pub foreign_arity: Vec<(String, usize)>,
}

/// Stack at one term, rendered after the whole definition has been checked.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StackAt {
    pub span: Span,
    /// Concrete stack before the term. A hidden signature tail is `.` when nothing sits above it.
    pub before: String,
    /// Constructor narrowing of each value in `before`, left to right. The top is last.
    /// `None` means the value is the whole type.
    pub ctors: Vec<Option<String>>,
    /// Stack after the term. Absent when checking stopped on this term.
    pub after: Option<String>,
    /// Stack before this word, then the stack after it, on two lines.
    pub here: Option<String>,
}

struct RawSite {
    span: Span,
    before: StackId,
    after: Option<StackId>,
    here: Option<(StackId, StackId, EffectId)>,
}

/// Check `module` after installing imports. Single-file `check` does not call this.
#[cfg(test)]
pub(crate) fn check_with_imports(
    module: &Module,
    imports: &[ResolvedImport<'_>],
) -> Result<CheckedModule, Diagnostic> {
    check_with_imports_key(module, imports, "", true)
}

pub(crate) fn check_with_imports_key(
    module: &Module,
    imports: &[ResolvedImport<'_>],
    module_key: &str,
    check_probes: bool,
) -> Result<CheckedModule, Diagnostic> {
    with_checker(|checker| {
        checker.module_key = module_key.to_string();
        checker.check_probes = check_probes;
        // Local arities first, so an imported class can name a type of this
        // module. Classes of this module are registered before imported
        // instances, so a `#` in the other file can see the class it implements.
        checker.stage_local_types(module)?;
        for imported in imports {
            checker.import_resolved(imported.provider, imported.import, imported.known)?;
        }
        checker.register_local_classes(module)?;
        for imported in imports {
            checker.import_instances(imported.known)?;
        }
        checker.prepare(module)?;
        checker.check_bodies(module)?;
        let mut foreign_arity = Vec::new();
        for item in &module.items {
            if let Item::Def(def) = item {
                if def.vis.is_foreign() {
                    if let Some(arity) = checker.concrete_input_len(&def.name) {
                        foreign_arity.push((def.name.clone(), arity));
                    }
                }
            }
        }
        let anf = checker.lower_prepared(module)?;
        Ok(CheckedModule { anf, foreign_arity })
    })
}

/// The diagnostics and the stack notes from one pass. One definition that fails
/// does not skip the definitions below it. Lowering still runs only when every
/// body checks. [`check_with_imports_key`] reports the first of these errors.
pub(crate) struct ImportNotes {
    /// Every error from this pass, in the order the checker found them.
    pub errors: Vec<Diagnostic>,
    pub sites: Vec<StackAt>,
    /// `prepare` registered this module's signatures. A body error leaves it set.
    pub surface_ready: bool,
}

fn bare_error(error: Diagnostic) -> ImportNotes {
    ImportNotes {
        errors: vec![error],
        sites: Vec::new(),
        surface_ready: false,
    }
}

pub(crate) fn check_and_note(
    module: &Module,
    imports: &[ResolvedImport<'_>],
    module_key: &str,
) -> ImportNotes {
    with_checker(|checker| {
        checker.module_key = module_key.to_string();
        checker.check_probes = true;
        if let Err(error) = checker.stage_local_types(module) {
            return bare_error(error);
        }
        let mut import_errors = Vec::new();
        for imported in imports {
            match checker.import_noting(imported.provider, imported.import, imported.known) {
                Ok(errors) => import_errors.extend(errors),
                Err(error) => return bare_error(error),
            }
        }
        if let Err(error) = checker.register_local_classes(module) {
            return bare_error(error);
        }
        for imported in imports {
            if let Err(error) = checker.import_instances(imported.known) {
                return bare_error(error);
            }
        }
        if let Err(error) = checker.prepare(module) {
            import_errors.push(error);
            return ImportNotes {
                errors: import_errors,
                sites: checker.render_sites(),
                surface_ready: false,
            };
        }
        let failed = checker.check_bodies(module).err();
        let mut errors = checker.take_errors(failed);
        let sites = checker.render_sites();
        if errors.is_empty() {
            if let Some(error) = checker.lower_prepared(module).err() {
                errors.push(error);
            }
        }
        import_errors.append(&mut errors);
        ImportNotes {
            errors: import_errors,
            sites,
            surface_ready: true,
        }
    })
}

/// One checker per thread. `reset` keeps the type-buffer allocation.
/// A fresh checker on every edit allocates that buffer again, frees it, and
/// macOS leaves the empty region resident, so a language server grows by
/// several megabytes on every keystroke and every hover.
fn with_checker<T>(body: impl FnOnce(&mut Checker) -> T) -> T {
    thread_local! {
        static PARKED: Cell<Option<Checker>> = Cell::new(None);
    }
    PARKED.with(|parked| {
        let mut checker = parked.take().unwrap_or_else(Checker::new);
        checker.reset();
        let value = body(&mut checker);
        parked.set(Some(checker));
        value
    })
}

/// Sites from a single-file check. A definition that fails still yields the terms
/// reached inside it, and the definitions below it are checked too.
pub(crate) fn collect_sites(module: &Module) -> Vec<StackAt> {
    with_checker(|checker| {
        let _ = checker.check_module(module);
        checker.render_sites()
    })
}

/// Notes for one module that has no imports to install. The same pass as
/// [`check`] plus the sites a hover reads. Every definition is checked.
pub(crate) fn module_notes(module: &Module) -> (Vec<Diagnostic>, Vec<StackAt>, bool) {
    with_checker(|checker| {
        checker.check_probes = true;
        if let Err(error) = checker.prepare(module) {
            return (vec![error], checker.render_sites(), false);
        }
        let failed = checker.check_bodies(module).err();
        let errors = checker.take_errors(failed);
        (errors, checker.render_sites(), true)
    })
}

/// Sites when the full check stopped before any definition. Imports are installed,
/// and a failure there yields nothing so the caller can fall back to one file.
pub(crate) fn collect_sites_with_imports_key(
    module: &Module,
    imports: &[ResolvedImport<'_>],
    module_key: &str,
) -> Vec<StackAt> {
    with_checker(|checker| {
        checker.module_key = module_key.to_string();
        checker.check_probes = true;
        for imported in imports {
            if checker
                .import_resolved(imported.provider, imported.import, imported.known)
                .is_err()
            {
                return Vec::new();
            }
        }
        if checker.prepare(module).is_err() {
            return Vec::new();
        }
        let _ = checker.check_bodies(module);
        checker.render_sites()
    })
}


struct Checker {
    tys: Vec<TyNode>,
    stacks: Vec<StackNode>,
    effects: Vec<EffectNode>,
    /// Effect row of the definition or quotation currently being checked.
    ambient: Option<EffectId>,
    empty: Option<StackId>,
    words: HashMap<String, SemScheme>,
    type_arity: HashMap<String, usize>,
    datas: HashMap<String, DataType>,
    /// Transparent synonyms. A name is visible while it is in `type_arity` or
    /// `extra_arity`. An open body may also name types from its own module.
    synonyms: HashMap<String, SynBody>,
    /// Synonym names currently being expanded. A repeat is a cycle.
    expanding: Vec<String>,
    builtin_words: HashSet<String>,
    builtin_types: HashSet<String>,
    installed: HashSet<String>,
    /// Type arities visible only while an imported signature is elaborated.
    extra_arity: HashMap<String, usize>,
    locals: Vec<HashMap<String, SemScheme>>,
    /// JS arity of a local that holds a function, recorded before its tail is extended.
    fn_arity: HashMap<u32, (usize, usize)>,
    local_tys: HashMap<u32, TyId>,
    next_local: u32,
    sites: Vec<RawSite>,
    /// Failures of places, words, and `?` checks. One does not skip the next.
    body_errors: Vec<Diagnostic>,
    pending_here: Option<(StackId, StackId, EffectId)>,
    kinds: Vec<KindNode>,
    type_kind: Option<KindId>,
    ty_kind: HashMap<TyId, KindId>,
    classes: HashMap<String, ClassInfo>,
    /// Class names that constraints in this module may mention.
    visible_classes: HashSet<String>,
    defined_classes: HashSet<String>,
    defined_data: HashSet<String>,
    instances: Vec<InstanceInfo>,
    assumptions: Vec<SemConstraint>,
    /// Uses whose head is fixed by the result, such as `empty` and `pure`.
    deferred: Vec<DeferredUse>,
    /// Field reads/updates inside quotations whose base type was still open.
    deferred_fields: Vec<DeferredField>,
    /// Higher-rank or self-referential quotations deferred until their input
    /// stack is shaped by a consumer (`dip`, `if`, `call`, signature, ...).
    deferred_quotes: Vec<DeferredQuote>,
    /// Set when `unify_stack` fails against a `quote_skolem` rigid tail.
    saw_quote_skolem_fail: bool,
    /// `call` sites whose quotation inputs were still open. Rechecked after the
    /// body has been unified with the signature.
    pending_arity: Vec<PendingArity>,
    /// Arity checks owned by a polymorphic quotation, instantiated whenever the
    /// quotation is instantiated.
    quote_arities: HashMap<TyId, Vec<(TyId, Span)>>,
    /// Polymorphic quotations that were instantiated at least once.
    instantiated_quotes: HashSet<TyId>,
    /// Stacks belonging to enclosing quotations currently being inferred, so
    /// row generalization does not quantify outer stack variables.
    enclosing_stacks: Vec<StackId>,
    /// Single-use instantiation of a quotation's `quant` tail, used only when
    /// rendering hover stack sites so `1n [ dup drop ] call` shows `. Int`.
    hover_tail_inst: HashMap<StackId, Option<StackId>>,
    /// Binder types collected while checking a body. Harvested into [`bind_arity`].
    bind_tys: Vec<(Span, String, TyId)>,
    /// Arity of a quotation bound in a body, keyed by the binder span and name.
    /// Lowering reads this so `call` does not need a wrapper word.
    bind_arity: HashMap<(Span, String), (usize, usize)>,
    /// Solved form of [`deferred`], keyed by the use span. The second lower pass reads it.
    use_dicts: HashMap<Span, Vec<Dict>>,
    /// Pure dictionaries already kept for this module. The key is the solved dictionary.
    dict_ids: HashMap<Dict, u32>,
    dict_lets: Vec<crate::anf::Let>,
    /// Dictionaries of the lower pass that is running. Kept only when that pass is the one emitted.
    pending_dict_ids: HashMap<Dict, u32>,
    pending_dict_lets: Vec<crate::anf::Let>,
    /// Instance words lowered in this module, with the `#` that selected them.
    method_homes: Vec<crate::anf::MethodHome>,
    /// Parallel to [`assumptions`] while lowering. Empty during checking.
    assumption_locals: Vec<u32>,
    solving: Vec<String>,
    trail: Vec<Edit>,
    recording: bool,
    frozen_ty: HashSet<TyId>,
    frozen_stack: HashSet<StackId>,
    frozen_effect: HashSet<EffectId>,
    /// False while inferring a quotation type during lowering so sites and
    /// arity checks are not duplicated.
    recording_sites: bool,
    /// Nested effect variables of the signature currently being checked.
    /// A body that instantiates one has outgrown the annotation.
    guarded: Vec<EffectId>,
    /// Imported signatures may mention a class before it is visible here.
    relax_visibility: bool,
    /// Identity of the module being checked. Local `#` lines use it.
    module_key: String,
    /// `plylang check` and the language server typecheck `?`. `build` does not.
    check_probes: bool,
    /// Constructor words in scope. Lowering reads the field count from here,
    /// not from whichever data declaration happens to share the name.
    ctor_words: HashMap<String, CtorWord>,
    /// Local spelling of an import to the name the provider published.
    renamed: HashMap<String, String>,
    /// Place names in this check. The reader scheme lives in `words`.
    places: HashSet<String>,
    /// Modules whose instances are already in `instances`. The import graph
    /// reaches one prelude module by many paths. Entering it again elaborates
    /// the same instances onto the type buffer, and one editor check then
    /// grows past a gigabyte.
    seen_instances: HashSet<String>,
    /// Constructor a cons cell is narrowed to. The key is the cons id.
    /// A scheme does not carry this. `dup` copies it. A quotation does not.
    refinements: HashMap<u32, String>,
}

impl Checker {
    fn new() -> Self {
        let mut checker = Self {
            tys: Vec::new(),
            stacks: Vec::new(),
            effects: Vec::new(),
            ambient: None,
            empty: None,
            words: HashMap::new(),
            type_arity: HashMap::new(),
            datas: HashMap::new(),
            synonyms: HashMap::new(),
            expanding: Vec::new(),
            builtin_words: HashSet::new(),
            builtin_types: HashSet::new(),
            installed: HashSet::new(),
            extra_arity: HashMap::new(),
            locals: Vec::new(),
            fn_arity: HashMap::new(),
            local_tys: HashMap::new(),
            next_local: 0,
            sites: Vec::new(),
            body_errors: Vec::new(),
            pending_here: None,
            kinds: Vec::new(),
            type_kind: None,
            ty_kind: HashMap::new(),
            classes: HashMap::new(),
            visible_classes: HashSet::new(),
            defined_classes: HashSet::new(),
            defined_data: HashSet::new(),
            instances: Vec::new(),
            assumptions: Vec::new(),
            deferred: Vec::new(),
            deferred_fields: Vec::new(),
            deferred_quotes: Vec::new(),
            saw_quote_skolem_fail: false,
            pending_arity: Vec::new(),
            quote_arities: HashMap::new(),
            instantiated_quotes: HashSet::new(),
            enclosing_stacks: Vec::new(),
            hover_tail_inst: HashMap::new(),
            bind_tys: Vec::new(),
            bind_arity: HashMap::new(),
            use_dicts: HashMap::new(),
            dict_ids: HashMap::new(),
            dict_lets: Vec::new(),
            pending_dict_ids: HashMap::new(),
            pending_dict_lets: Vec::new(),
            method_homes: Vec::new(),
            assumption_locals: Vec::new(),
            solving: Vec::new(),
            trail: Vec::new(),
            recording: false,
            frozen_ty: HashSet::new(),
            frozen_stack: HashSet::new(),
            frozen_effect: HashSet::new(),
            recording_sites: true,
            guarded: Vec::new(),
            relax_visibility: false,
            module_key: String::new(),
            check_probes: false,
            ctor_words: HashMap::new(),
            renamed: HashMap::new(),
            places: HashSet::new(),
            seen_instances: HashSet::new(),
            refinements: HashMap::new(),
        };
        checker.preload();
        checker
    }

    fn reset(&mut self) {
        self.tys.clear();
        self.stacks.clear();
        self.effects.clear();
        self.ambient = None;
        self.empty = None;
        self.words.clear();
        self.type_arity.clear();
        self.datas.clear();
        self.synonyms.clear();
        self.expanding.clear();
        self.builtin_words.clear();
        self.builtin_types.clear();
        self.installed.clear();
        self.extra_arity.clear();
        self.locals.clear();
        self.fn_arity.clear();
        self.local_tys.clear();
        self.next_local = 0;
        self.sites.clear();
        self.body_errors.clear();
        self.pending_here = None;
        self.kinds.clear();
        self.type_kind = None;
        self.ty_kind.clear();
        self.classes.clear();
        self.visible_classes.clear();
        self.defined_classes.clear();
        self.defined_data.clear();
        self.instances.clear();
        self.assumptions.clear();
        self.deferred.clear();
        self.deferred_fields.clear();
        self.deferred_quotes.clear();
        self.saw_quote_skolem_fail = false;
        self.pending_arity.clear();
        self.quote_arities.clear();
        self.instantiated_quotes.clear();
        self.enclosing_stacks.clear();
        self.hover_tail_inst.clear();
        self.bind_tys.clear();
        self.bind_arity.clear();
        self.use_dicts.clear();
        self.dict_ids.clear();
        self.dict_lets.clear();
        self.pending_dict_ids.clear();
        self.pending_dict_lets.clear();
        self.method_homes.clear();
        self.assumption_locals.clear();
        self.solving.clear();
        self.trail.clear();
        self.recording = false;
        self.frozen_ty.clear();
        self.frozen_stack.clear();
        self.frozen_effect.clear();
        self.recording_sites = true;
        self.guarded.clear();
        self.relax_visibility = false;
        self.module_key.clear();
        self.check_probes = false;
        self.ctor_words.clear();
        self.renamed.clear();
        self.places.clear();
        self.seen_instances.clear();
        self.refinements.clear();
        self.preload();
    }

    fn check_module(&mut self, module: &Module) -> Result<(), Diagnostic> {
        self.check_probes = true;
        self.prepare(module)?;
        self.check_bodies(module)
    }

    fn prepare(&mut self, module: &Module) -> Result<(), Diagnostic> {
        self.check_export_list(module)?;
        for item in &module.items {
            match item {
                Item::Data(data) => {
                    if !self.builtin_types.contains(&data.name) {
                        self.type_arity.insert(data.name.clone(), data.params.len());
                    }
                }
                Item::Synonym(synonym) => {
                    if !self.synonyms.contains_key(&synonym.name) {
                        self.register_synonym(synonym)?;
                    }
                }
                Item::Def(_)
                | Item::Class(_)
                | Item::Instance(_)
                | Item::Place(_)
                | Item::Probe(_) => {}
            }
        }
        self.check_synonym_bodies(module)?;
        for item in &module.items {
            match item {
                Item::Data(data) => {
                    self.defined_data.insert(data.name.clone());
                    self.install_data(data)?;
                }
                Item::Class(class) => {
                    if !self.defined_classes.contains(&class.name) {
                        self.register_class(class)?;
                    }
                }
                Item::Def(def) => self.register_def(def)?,
                Item::Place(place) => self.register_place(place)?,
                Item::Synonym(_) | Item::Instance(_) | Item::Probe(_) => {}
            }
        }
        let origin = self.module_key.clone();
        for item in &module.items {
            if let Item::Instance(instance) = item {
                self.declare_instance(instance, module, true, &origin, &[], "")?;
            }
        }
        self.check_closed_surface(module)
    }

    /// Drop the scratch of one definition so the next one starts clean.
    /// Sites, refinements, and the type graph stay: hover still reads them.
    fn abandon_word(&mut self) {
        self.deferred.clear();
        self.deferred_fields.clear();
        self.deferred_quotes.clear();
        self.saw_quote_skolem_fail = false;
        self.pending_arity.clear();
        self.quote_arities.clear();
        self.instantiated_quotes.clear();
        self.enclosing_stacks.clear();
        self.bind_tys.clear();
        self.assumptions.clear();
        self.assumption_locals.clear();
        self.ambient = None;
        self.solving.clear();
        self.guarded.clear();
        self.recording = false;
        self.trail.clear();
        self.locals.clear();
        self.pending_here = None;
        self.frozen_ty.clear();
        self.frozen_stack.clear();
        self.frozen_effect.clear();
        self.expanding.clear();
    }

    fn take_errors(&mut self, fallback: Option<Diagnostic>) -> Vec<Diagnostic> {
        let mut errors = std::mem::take(&mut self.body_errors);
        if errors.is_empty() {
            if let Some(error) = fallback {
                errors.push(error);
            }
        }
        errors
    }

    fn note_body(&mut self, error: Diagnostic) {
        self.body_errors.push(error);
        self.abandon_word();
    }

    /// Check every place, word, and `?` line. A failure is kept and the next
    /// definition still runs: its signature was registered on its own.
    fn check_bodies(&mut self, module: &Module) -> Result<(), Diagnostic> {
        self.body_errors.clear();
        let mut unready: HashSet<String> = module
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Place(place) => Some(place.name.clone()),
                _ => None,
            })
            .collect();
        let graph = place_graph(module);
        for item in &module.items {
            if let Item::Place(place) = item {
                if let Err(error) = self.reject_unready_place(place, &unready, &graph) {
                    self.note_body(error);
                } else if !place.body.is_empty() {
                    if let Err(error) = self.check_body(&place_def(place)) {
                        self.note_body(error);
                    }
                }
                unready.remove(&place.name);
            }
        }
        for item in &module.items {
            if let Item::Def(def) = item {
                if !def.body.is_empty() || !def.clauses.is_empty() {
                    if let Err(error) = self.check_body(def) {
                        self.note_body(error);
                    }
                }
            }
        }
        if self.check_probes {
            for item in &module.items {
                if let Item::Probe(probe) = item {
                    if let Err(error) = self.check_probe(probe) {
                        self.note_body(error);
                    }
                }
            }
        }
        match self.body_errors.first() {
            Some(error) => Err(error.clone()),
            None => Ok(()),
        }
    }

    /// The picture and the program both start empty. Their stacks must agree.
    fn check_probe(&mut self, probe: &crate::ast::Probe) -> Result<(), Diagnostic> {
        let picture = self.check_program(&probe.picture)?;
        let body = self.check_program(&probe.body)?;
        self.unify_stack(body, picture)
            .map_err(|message| self.error(probe.name_span, message))?;
        Ok(())
    }

    /// Run `terms` from an empty stack. A check may perform effects.
    fn check_program(&mut self, terms: &[crate::ast::Term]) -> Result<StackId, Diagnostic> {
        let saved = self.ambient.take();
        self.assumptions.clear();
        self.deferred.clear();
        self.deferred_fields.clear();
        self.deferred_quotes.clear();
        self.saw_quote_skolem_fail = false;
        self.pending_arity.clear();
        self.quote_arities.clear();
        self.instantiated_quotes.clear();
        self.enclosing_stacks.clear();
        self.bind_tys.clear();
        self.use_dicts.clear();
        self.locals.push(HashMap::new());
        let empty = self.stack_empty();
        let checked = self.check_terms(terms, empty);
        self.locals.pop();
        let stack = match checked {
            Ok(stack) => stack,
            Err(error) => {
                self.deferred.clear();
                self.deferred_fields.clear();
                self.pending_arity.clear();
                self.quote_arities.clear();
                self.instantiated_quotes.clear();
                self.enclosing_stacks.clear();
                self.bind_tys.clear();
                self.ambient = saved;
                self.assumptions.clear();
                return Err(error);
            }
        };
        let finished = self
            .finish_deferred_quotes()
            .and_then(|()| self.finish_deferred());
        self.ambient = saved;
        self.assumptions.clear();
        self.use_dicts.clear();
        finished?;
        self.finish_arity()?;
        self.harvest_bind_arity();
        Ok(stack)
    }


    fn preload(&mut self) {
        for ty in builtin::TYPES {
            self.type_arity.insert(ty.name.to_string(), ty.arity);
            self.builtin_types.insert(ty.name.to_string());
        }
        for word in builtin::WORDS {
            self.load_aliases(&[word.name], word.scheme);
        }
        self.install_service_classes();
    }

    fn load_aliases(&mut self, names: &[&str], signature: &str) {
        let scheme = self
            .elaborate_scheme(&parsed_scheme(signature), Span::new(0, 0))
            .unwrap_or_else(|error| panic!("builtin `{signature}`: {}", error.message));
        for name in names {
            self.builtin_words.insert((*name).to_string());
            self.words.insert((*name).to_string(), scheme.clone());
        }
    }


    fn check_body(&mut self, def: &crate::ast::Def) -> Result<(), Diagnostic> {
        let scheme = self.lookup(&def.name).expect("def was registered");
        let (input, output, effect, constraints) = self.instantiate_scheme(&scheme, true);
        let saved = self.ambient.replace(effect);
        self.assumptions = constraints;
        self.deferred.clear();
        self.deferred_fields.clear();
        self.deferred_quotes.clear();
        self.saw_quote_skolem_fail = false;
        self.pending_arity.clear();
        self.quote_arities.clear();
        self.instantiated_quotes.clear();
        self.enclosing_stacks.clear();
        self.bind_tys.clear();
        self.locals.push(HashMap::new());
        let checked = if def.clauses.is_empty() {
            self.check_terms(&def.body, input)
        } else {
            self.check_clauses(def, input, output)
        };
        self.locals.pop();
        let stack = match checked {
            Ok(stack) => stack,
            Err(error) => {
                self.deferred.clear();
                self.deferred_fields.clear();
                self.pending_arity.clear();
                self.quote_arities.clear();
                self.instantiated_quotes.clear();
                self.enclosing_stacks.clear();
                self.bind_tys.clear();
                self.ambient = saved;
                self.assumptions.clear();
                return Err(error);
            }
        };
        if let Err(message) = self.unify_stack(stack, output) {
            self.deferred.clear();
            self.deferred_fields.clear();
            self.pending_arity.clear();
            self.quote_arities.clear();
            self.instantiated_quotes.clear();
            self.enclosing_stacks.clear();
            self.bind_tys.clear();
            self.ambient = saved;
            self.assumptions.clear();
            return Err(self.error(def.name_span, message));
        }
        let finished = self
            .finish_deferred_quotes()
            .and_then(|()| self.finish_deferred());
        self.ambient = saved;
        self.assumptions.clear();
        finished?;
        self.finish_arity()?;
        self.harvest_bind_arity();
        self.escaped_effect(def.name_span)
    }

    fn check_terms(&mut self, terms: &[Term], mut stack: StackId) -> Result<StackId, Diagnostic> {
        for term in terms {
            stack = self.check_term(term, stack)?;
        }
        Ok(stack)
    }

    fn check_term(&mut self, term: &Term, stack: StackId) -> Result<StackId, Diagnostic> {
        self.pending_here = None;
        let result = match &term.node {
            TermNode::Word(name) => self.apply_word(term.span, name, stack),
            TermNode::Lit(lit) => {
                let ty = self.lit_ty(lit);
                Ok(self.stack_cons(stack, ty))
            }
            TermNode::Quote(terms) => {
                let fun = self.check_quote(term.span, terms, stack)?;
                Ok(self.stack_cons(stack, fun))
            }
            TermNode::Field(name) => self.project_field(term.span, name, stack),
            TermNode::Unpack(name) => self.unpack_ctor(term.span, name, stack),
            TermNode::FieldSet(name) => self.set_field(term.span, name, stack),
            TermNode::Array(elements) => {
                let ty = self.check_array(elements)?;
                Ok(self.stack_cons(stack, ty))
            }
            TermNode::Bind(names) => self.check_bind(term.span, names, stack),
            TermNode::PlaceSet(name) => self.check_place_set(term.span, name, stack),
            TermNode::PlaceBind(name) => self.check_place_bind(term.span, name, stack),
        };
        let (after, here) = match &result {
            Ok(after) => (Some(*after), self.pending_here.take()),
            Err(_) => (None, None),
        };
        if self.recording_sites {
            self.sites.push(RawSite {
                span: term.span,
                before: stack,
                after,
                here,
            });
        }
        result
    }


    fn top_slot(&self, stack: StackId) -> Option<(StackId, TyId)> {
        let id = self.find_stack(stack);
        match self.stacks[id.0 as usize] {
            StackNode::Cons(rest, ty) => Some((rest, ty)),
            _ => None,
        }
    }

    /// Pop one stack slot. An open tail becomes one fresh value over a fresh tail.
    fn pop_slot(&mut self, stack: StackId, span: Span) -> Result<(StackId, TyId), Diagnostic> {
        let stack = self.find_stack(stack);
        match self.stacks[stack.0 as usize].clone() {
            StackNode::Cons(rest, ty) => Ok((rest, ty)),
            StackNode::Var => {
                let ty = self.ty_var();
                let tail = self.stack_var();
                let cons = self.stack_cons(tail, ty);
                if self.recording {
                    self.trail.push(Edit::Stack(
                        stack.0,
                        self.stacks[stack.0 as usize].clone(),
                    ));
                }
                self.stacks[stack.0 as usize] = StackNode::Link(cons);
                Ok((tail, ty))
            }
            StackNode::Empty | StackNode::Rigid { .. } => {
                Err(self.error(span, Error::StackUnderflow))
            }
            other => panic!("bind on {other:?}"),
        }
    }

    /// Quotation header `x y ->` names the deepest value `x` and the top `y`.
    fn check_bind(
        &mut self,
        span: Span,
        names: &[String],
        stack: StackId,
    ) -> Result<StackId, Diagnostic> {
        let frame = self.locals.len() - 1;
        for name in names {
            if self.locals[frame].contains_key(name) {
                return Err(self.error(span, Error::DuplicateDefinition(name.to_string())));
            }
        }
        let mut current = stack;
        let mut bound = Vec::with_capacity(names.len());
        for name in names.iter().rev() {
            let (rest, ty) = self.pop_slot(current, span)?;
            bound.push((name.clone(), ty, self.binding_scheme(ty)));
            current = rest;
        }
        bound.reverse();
        for (name, ty, scheme) in bound {
            self.bind_tys.push((span, name.clone(), ty));
            self.locals[frame].insert(name, scheme);
        }
        Ok(current)
    }

    fn apply_word(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
    ) -> Result<StackId, Diagnostic> {
        let shadows_word = self
            .locals
            .iter()
            .rev()
            .any(|scope| scope.contains_key(name));
        let called_fun = if name == "call" && !shadows_word {
            self.top_slot(stack).map(|(_, ty)| ty)
        } else {
            None
        };
        let Some(scheme) = self.lookup(name) else {
            return Err(self.error(span, Error::UndefinedWord(name.to_string())));
        };
        let arity_start = self.pending_arity.len();
        let (input, output, effect, constraints) = self.instantiate_scheme(&scheme, false);
        let own_out = self.own_len(output);

        let aligned = self.align_refine(input, stack);
        self.unify_stack_ltr(stack, input)
            .map_err(|message| self.error(span, message))?;
        self.settle_ready_fields()?;
        self.settle_deferred_quotes()?;
        self.settle_ready_fields()?;
        self.generalize_output_funs(output, own_out, arity_start);
        self.paint_refine(output, &aligned);
        self.join_effect(effect, span)?;
        if self.recording_sites {
            self.solve_or_defer(&constraints, span)?;
        }
        if name == "call" && !shadows_word && self.recording_sites {
            let target_fun = called_fun
                .filter(|fun| self.fun_arity(*fun).is_some())
                .or_else(|| self.top_slot(input).map(|(_, ty)| ty));
            if let Some(fun) = target_fun {
                if !self.quotation_ready(fun) {
                    self.pending_arity.push(PendingArity {
                        fun,
                        span,
                        owner: None,
                    });
                }
            }
        }
        self.pending_here = Some((input, output, effect));
        Ok(output)
    }

    /// Scheme input variables that are one narrowed value. Two slots that share
    /// a variable and disagree are not narrowed on the output.
    fn align_refine(&self, scheme: StackId, actual: StackId) -> HashMap<u32, Option<String>> {
        let mut map = HashMap::new();
        let mut scheme = self.find_stack(scheme);
        let mut actual = self.find_stack(actual);
        loop {
            let (scheme_rest, scheme_ty, actual_rest, actual_id) = match (
                self.stacks[scheme.0 as usize].clone(),
                self.stacks[actual.0 as usize].clone(),
            ) {
                (StackNode::Cons(scheme_rest, scheme_ty), StackNode::Cons(actual_rest, _)) => {
                    (scheme_rest, scheme_ty, actual_rest, actual)
                }
                _ => break,
            };
            let found = self.find_ty(scheme_ty);
            if matches!(self.tys[found.0 as usize], TyNode::Var) {
                let ctor = self.refinements.get(&actual_id.0).cloned();
                match map.get(&scheme_ty.0) {
                    None => {
                        map.insert(scheme_ty.0, ctor);
                    }
                    Some(have) => {
                        if have.as_deref() != ctor.as_deref() || have.is_none() {
                            map.insert(scheme_ty.0, None);
                        }
                    }
                }
            }
            scheme = self.find_stack(scheme_rest);
            actual = self.find_stack(actual_rest);
        }
        map
    }

    /// Stamp output cons cells whose type variable was narrowed on the input.
    /// A missing entry leaves the cell alone, including a tail linked to the caller.
    fn paint_refine(&mut self, stack: StackId, aligned: &HashMap<u32, Option<String>>) {
        let mut current = self.find_stack(stack);
        for _ in 0..64 {
            match self.stacks[current.0 as usize].clone() {
                StackNode::Cons(rest, ty) => {
                    if let Some(Some(ctor)) = aligned.get(&ty.0) {
                        self.refinements.insert(current.0, ctor.clone());
                    }
                    current = self.find_stack(rest);
                }
                _ => break,
            }
        }
    }

    fn note_refine(&mut self, stack: StackId, ctor: &str) {
        let id = self.find_stack(stack);
        if matches!(self.stacks[id.0 as usize], StackNode::Cons(_, _)) {
            self.refinements.insert(id.0, ctor.to_string());
        }
    }

    fn refinement_of(&self, stack: StackId) -> Option<String> {
        let id = self.find_stack(stack);
        self.refinements.get(&id.0).cloned()
    }


    fn instantiate_fields(&mut self, params: &[TyId], args: &[TyId], fields: &[TyId]) -> Vec<TyId> {
        let mut subst = Subst::default();
        for (param, arg) in params.iter().zip(args) {
            subst.ty.insert(*param, *arg);
        }
        let mut memo = Memo::default();
        fields
            .iter()
            .map(|field| self.copy_ty(*field, &subst, &mut memo))
            .collect()
    }

    /// A pattern name pushes its field. Only the tail is quantified, so the
    /// field type stays the scrutinee's type.
    fn binding_scheme(&mut self, field: TyId) -> SemScheme {
        let tail = self.push_stack(StackNode::Template);
        let output = self.stack_cons(tail, field);
        let effect = self.effect_var();
        SemScheme {
            tys: Vec::new(),
            tails: vec![QuantTail {
                name: String::new(),
                id: tail,
                skolem: false,
            }],
            constraints: Vec::new(),
            input: tail,
            output,
            effect_vars: vec![QuantEffect {
                name: String::new(),
                id: effect,
                skolem: false,
            }],
            effect,
        }
    }

    /// A nested effect variable is polymorphic in the annotation. The body may
    /// not pin it to a concrete row; that row would be forgotten at the next use.
    fn escaped_effect(&self, span: Span) -> Result<(), Diagnostic> {
        for id in &self.guarded {
            if !self.effect_is_bare(*id) {
                return Err(self.error(
                    span,
                    Error::EffectNotOpen {
                        found: self.show_effect_row(*id),
                    },
                ));
            }
        }
        Ok(())
    }

    fn join_effect(&mut self, effect: EffectId, span: Span) -> Result<(), Diagnostic> {
        let Some(ambient) = self.ambient else {
            return Ok(());
        };
        self.unify_effect(effect, ambient)
            .map_err(|message| self.error(span, message))
    }


    fn lit_ty(&mut self, lit: &Lit) -> TyId {
        match lit {
            Lit::Int(_) => self.ty_ctor("Int", Vec::new()),
            Lit::Number(_) => self.ty_ctor("Num", Vec::new()),
            Lit::String(_) => self.ty_ctor("Str", Vec::new()),
            Lit::Bool(_) => self.ty_ctor("Bool", Vec::new()),
            Lit::Unit => self.ty_ctor("Unit", Vec::new()),
        }
    }

    /// Cons cells bottom to top. The id is the cell itself, so a later word
    /// that only pushes keeps the earlier ids.

    /// The body runs on an empty stack. It does not see the stack outside.
    /// The values it leaves are the elements, and they are one type.
    fn check_array(&mut self, terms: &[Term]) -> Result<TyId, Diagnostic> {
        let mut stack = self.stack_empty();
        let mut slots: Vec<(TyId, Span)> = Vec::new();
        for term in terms {
            let before = self.stack_spine(stack);
            stack = self.check_term(term, stack)?;
            let after = self.stack_spine(stack);
            let shared = Self::shared_spine(&before, &after);
            slots.truncate(shared);
            for (_, ty) in after.into_iter().skip(shared) {
                slots.push((ty, term.span));
            }
        }
        let mut elem_ty = None;
        for (ty, span) in slots {
            if let Some(prev) = elem_ty {
                if let Some(joined) = self
                    .unify_ty_join(ty, prev)
                    .map_err(|message| self.error(span, message))?
                {
                    elem_ty = Some(joined);
                }
            } else {
                elem_ty = Some(ty);
            }
        }
        let elem_ty = elem_ty.unwrap_or_else(|| self.ty_var());
        Ok(self.ty_ctor("Array", vec![elem_ty]))
    }

    fn lookup(&self, name: &str) -> Option<SemScheme> {
        for frame in self.locals.iter().rev() {
            if let Some(scheme) = frame.get(name) {
                return Some(scheme.clone());
            }
        }
        self.words.get(name).cloned()
    }


    fn error(&self, span: Span, error: Error) -> Diagnostic {
        Diagnostic::new(span, error)
    }
}

fn file_key(path: &str) -> String {
    let name = path.rsplit(['/', '\\']).next().unwrap_or(path);
    if let Some(stem) = name.strip_suffix(".d.ply") {
        return stem.to_string();
    }
    name.strip_suffix(".ply").unwrap_or(name).to_string()
}


fn parsed_scheme(signature: &str) -> Scheme {
    let source = format!(": w ( {signature} )\n  0\n");
    let module = parse(&source, ParseMode::Source)
        .unwrap_or_else(|error| panic!("builtin `{signature}`: {}", error.message));
    match &module.items[0] {
        Item::Def(def) => def.scheme.clone(),
        _ => panic!("builtin `{signature}` did not parse as a def"),
    }
}

/// Service instances shared by the checker tests and the lowering tests.
/// The classes are already in scope. A snippet that matches `Num` or `(Array Num)` needs them.
#[cfg(test)]
const SERVICE_CHECKS: &str = "\
: foreign isNum ( b. b -- Bool )
: foreign isInt ( b. b -- Bool )
: foreign isStr ( b. b -- Bool )
: foreign isBool ( b. b -- Bool )
: foreign isUnit ( b. b -- Bool )
: foreign isArray ( b. b -- Bool )
: foreign everyArray ( a. (Array a) (a -- Bool) -- Bool )
# Nullary Num
  checkNullary = isNum
# Nullary Int
  checkNullary = isInt
# Nullary Str
  checkNullary = isStr
# Nullary Bool
  checkNullary = isBool
# Nullary Unit
  checkNullary = isUnit
# Unary Array
  checkUnary = isArray
  checkUnary_1 = everyArray

";

