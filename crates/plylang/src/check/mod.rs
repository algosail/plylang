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
use imports::{find_def, instance_key, known_at, subst_type, unready_mention, var_graph};
use types::*;

use std::cell::Cell;
use std::collections::{HashMap, HashSet};

use crate::ast::{Import, Item, Lit, Module, Scheme, Term, TermNode};

use std::sync::Arc;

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
#[derive(Clone)]
pub struct KnownModule {
    pub origin: String,
    pub module: Arc<Module>,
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
            module: Arc::new(module),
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
    /// Inferred AST type text for module variables without an explicit annotation.
    pub var_types: Vec<(String, String)>,
    /// Synthesized private word signatures for inline `#` method quotations.
    pub synth_sigs: Vec<(String, String)>,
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
        let var_types = checker.render_module_var_types(module);
        let synth_sigs = checker.render_synth_sigs();
        Ok(CheckedModule {
            anf,
            foreign_arity,
            var_types,
            synth_sigs,
        })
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
        let prepare_errors = checker.prepare_recovering(module);
        let surface_ready = prepare_errors.is_empty();
        import_errors.extend(prepare_errors);
        let failed = checker.check_bodies(module).err();
        let mut errors = checker.take_errors(failed);
        let sites = checker.render_sites();
        if import_errors.is_empty() && errors.is_empty() {
            if let Some(error) = checker.lower_prepared(module).err() {
                errors.push(error);
            }
        }
        import_errors.append(&mut errors);
        ImportNotes {
            errors: import_errors,
            sites,
            surface_ready,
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
        let mut errors = checker.prepare_recovering(module);
        let ready = errors.is_empty();
        let failed = checker.check_bodies(module).err();
        errors.extend(checker.take_errors(failed));
        (errors, checker.render_sites(), ready)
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
    /// Word spellings in scope that actually resolve to a typeclass method.
    class_methods: HashSet<String>,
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
    /// Module-level and imported variables (`name -> type`).
    module_vars: HashMap<String, TyId>,
    /// Module-level and imported immutable `.val` names (cannot be assigned via `.name =`).
    immutable_vars: HashSet<String>,
    /// Mutable variables declared with `:` in each lexical frame (parallel to `locals`).
    local_vars: Vec<HashMap<String, TyId>>,
    /// Enclosing rigid type variables in scope inside word bodies (for local types/defs/vars).
    scoped_ty_vars: Vec<HashMap<String, TyId>>,
    /// Counter for unique nominal names of locally declared types (`Store$1`).
    next_local_type: u32,
    /// Local nominal type names mapped to their unique mangled names (`Store` -> `Store$0`).
    /// Kept separate from `renamed` so constructor lookup (`Store` / `Store>>`) never collides.
    local_type_names: HashMap<String, String>,
    /// Display name for mangled local nominal types (`Store$1` -> `Store`).
    local_type_display: HashMap<String, String>,
    /// Synthetic private defs generated for inline `#` method quotations.
    synth_defs: Vec<SynthDef>,
    /// True while checking top-level `Item::Exec` statements.
    at_module_top: bool,
    /// Modules whose instances are already in `instances`. The import graph
    /// reaches one prelude module by many paths. Entering it again elaborates
    /// the same instances onto the type buffer, and one editor check then
    /// grows past a gigabyte.
    seen_instances: HashSet<String>,
    /// Constructor a cons cell is narrowed to, recursively tracking narrowed fields.
    /// Shuffles and combinators propagate this into outputs and inline quotations.
    refinements: HashMap<u32, Refinement>,
    /// Names published directly by `"Mod" @` / `"Mod" ( ... ) @` re-exports in this module.
    reexported_names: HashMap<String, Span>,
    /// Per-check cache of canonicalized `KnownModule`s keyed by non-empty `origin`.
    canonical_cache: HashMap<String, KnownModule>,
    /// Origins whose nominal data types, synonyms, and classes have already been
    /// staged into this checker during the current check pass.
    seen_type_origins: HashSet<String>,
    /// Accumulated type/synonym arities across all `KnownModule`s seen in this pass.
    known_extra_arity: HashMap<String, usize>,
    /// Origins whose arities have been added to `known_extra_arity`.
    seen_arity_origins: HashSet<String>,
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
            class_methods: HashSet::new(),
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
            module_vars: HashMap::new(),
            immutable_vars: HashSet::new(),
            local_vars: Vec::new(),
            scoped_ty_vars: Vec::new(),
            next_local_type: 0,
            local_type_names: HashMap::new(),
            local_type_display: HashMap::new(),
            synth_defs: Vec::new(),
            at_module_top: false,
            seen_instances: HashSet::new(),
            refinements: HashMap::new(),
            reexported_names: HashMap::new(),
            canonical_cache: HashMap::new(),
            seen_type_origins: HashSet::new(),
            known_extra_arity: HashMap::new(),
            seen_arity_origins: HashSet::new(),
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
        self.class_methods.clear();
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
        self.module_vars.clear();
        self.immutable_vars.clear();
        self.local_vars.clear();
        self.scoped_ty_vars.clear();
        self.next_local_type = 0;
        self.local_type_names.clear();
        self.local_type_display.clear();
        self.synth_defs.clear();
        self.at_module_top = false;
        self.seen_instances.clear();
        self.refinements.clear();
        self.reexported_names.clear();
        self.canonical_cache.clear();
        self.seen_type_origins.clear();
        self.known_extra_arity.clear();
        self.seen_arity_origins.clear();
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
                | Item::Var(_)
                | Item::Exec(_)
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
                Item::Var(var) => {
                    self.register_var_ast(&var.name, var.name_span, &var.ty, var.mutable)?
                }
                Item::Exec(terms) => {
                    for term in terms {
                        match &term.node {
                            TermNode::LocalDef(def) => self.register_def(def)?,
                            TermNode::VarDecl {
                                name,
                                name_span,
                                ty: Some(ty),
                                mutable,
                                ..
                            } => self.register_var_ast(name, *name_span, ty, *mutable)?,
                            TermNode::VarDecl {
                                name,
                                name_span,
                                ty: None,
                                mutable,
                                ..
                            } => {
                                let fresh = self.ty_var();
                                self.register_module_var(name, *name_span, fresh, *mutable)?;
                            }
                            _ => {}
                        }
                    }
                }
                Item::Synonym(_) | Item::Instance(_) | Item::Probe(_) => {}
            }
        }
        let origin = self.module_key.clone();
        for item in &module.items {
            if let Item::Instance(instance) = item {
                self.declare_instance(instance, instance, module, true, &origin, &[], "")?;
            }
        }
        self.check_closed_surface(module)
    }

    /// Editor-oriented `prepare`: collects every declaration error instead of
    /// stopping at the first broken signature, data type, class, or instance,
    /// so all remaining valid declarations still get body-checked and hovered.
    fn prepare_recovering(&mut self, module: &Module) -> Vec<Diagnostic> {
        let mut errors = Vec::new();
        if let Err(error) = self.check_export_list(module) {
            errors.push(error);
        }
        for item in &module.items {
            match item {
                Item::Data(data) => {
                    if !self.builtin_types.contains(&data.name) {
                        self.type_arity.insert(data.name.clone(), data.params.len());
                    }
                }
                Item::Synonym(synonym) => {
                    if !self.synonyms.contains_key(&synonym.name) {
                        if let Err(error) = self.register_synonym(synonym) {
                            errors.push(error);
                        }
                    }
                }
                Item::Def(_)
                | Item::Class(_)
                | Item::Instance(_)
                | Item::Var(_)
                | Item::Exec(_)
                | Item::Probe(_) => {}
            }
        }
        if let Err(error) = self.check_synonym_bodies(module) {
            errors.push(error);
        }
        for item in &module.items {
            match item {
                Item::Data(data) => {
                    self.defined_data.insert(data.name.clone());
                    if let Err(error) = self.install_data(data) {
                        errors.push(error);
                    }
                }
                Item::Class(class) => {
                    if !self.defined_classes.contains(&class.name) {
                        if let Err(error) = self.register_class(class) {
                            errors.push(error);
                        }
                    }
                }
                Item::Def(def) => {
                    if let Err(error) = self.register_def(def) {
                        errors.push(error);
                    }
                }
                Item::Var(var) => {
                    if let Err(error) =
                        self.register_var_ast(&var.name, var.name_span, &var.ty, var.mutable)
                    {
                        errors.push(error);
                    }
                }
                Item::Exec(terms) => {
                    for term in terms {
                        match &term.node {
                            TermNode::LocalDef(def) => {
                                if let Err(error) = self.register_def(def) {
                                    errors.push(error);
                                }
                            }
                            TermNode::VarDecl {
                                name,
                                name_span,
                                ty: Some(ty),
                                mutable,
                                ..
                            } => {
                                if let Err(error) =
                                    self.register_var_ast(name, *name_span, ty, *mutable)
                                {
                                    errors.push(error);
                                }
                            }
                            TermNode::VarDecl {
                                name,
                                name_span,
                                ty: None,
                                mutable,
                                ..
                            } => {
                                let fresh = self.ty_var();
                                if let Err(error) =
                                    self.register_module_var(name, *name_span, fresh, *mutable)
                                {
                                    errors.push(error);
                                }
                            }
                            _ => {}
                        }
                    }
                }
                Item::Synonym(_) | Item::Instance(_) | Item::Probe(_) => {}
            }
        }
        let origin = self.module_key.clone();
        for item in &module.items {
            if let Item::Instance(instance) = item {
                if let Err(error) =
                    self.declare_instance(instance, instance, module, true, &origin, &[], "")
                {
                    errors.push(error);
                }
            }
        }
        if let Err(error) = self.check_closed_surface(module) {
            errors.push(error);
        }
        errors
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
        self.local_vars.clear();
        self.scoped_ty_vars.clear();
        self.at_module_top = false;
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

    /// Check top-level executable code (including module variables), every word,
    /// every synthesized inline `#` method, and every `?` probe.
    fn check_bodies(&mut self, module: &Module) -> Result<(), Diagnostic> {
        self.body_errors.clear();
        if module.has_top_level_code() {
            if let Err(error) = self.check_top_level_exec(module) {
                self.note_body(error);
            }
        }
        for item in &module.items {
            if let Item::Def(def) = item {
                if def.has_body || !def.body.is_empty() || !def.clauses.is_empty() {
                    if let Err(error) = self.check_body(def) {
                        self.note_body(error);
                    }
                }
            }
        }
        let synths = self.synth_defs.clone();
        for synth in &synths {
            if let Err(error) = self.check_synth_body(synth) {
                self.note_body(error);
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

    /// Execute top-level `Item::Exec` chunks in source order as one continuous program
    /// starting and ending with an empty stack.
    fn check_top_level_exec(&mut self, module: &Module) -> Result<(), Diagnostic> {
        let mut unready: HashSet<String> = module
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Exec(terms) => Some(terms),
                _ => None,
            })
            .flatten()
            .filter_map(|term| match &term.node {
                TermNode::VarDecl { name, .. } => Some(name.clone()),
                _ => None,
            })
            .collect();
        let graph = var_graph(module);
        let saved_ambient = self.ambient.take();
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
        let scope_mark = self.enter_local_scope(HashMap::new());
        self.at_module_top = true;
        let empty = self.stack_empty();
        let mut stack = empty;
        let mut last_span = module.span;
        let result: Result<StackId, Diagnostic> = (|| {
            for item in &module.items {
                let Item::Exec(terms) = item else {
                    continue;
                };
                for term in terms {
                    last_span = term.span;
                    if let TermNode::VarDecl { name, .. } = &term.node {
                        stack = self.check_term(term, stack)?;
                        unready.remove(name);
                    } else {
                        if let Some((span, name)) =
                            unready_mention(std::slice::from_ref(term), &unready, &graph)
                        {
                            return Err(self.error(span, Error::PlaceNotReady(name)));
                        }
                        stack = self.check_term(term, stack)?;
                    }
                }
            }
            Ok(stack)
        })();
        self.at_module_top = false;
        let scope_ok = self.leave_local_scope(scope_mark, result.as_ref().ok().copied(), last_span);
        let final_stack = match result.and_then(|s| scope_ok.map(|()| s)) {
            Ok(s) => s,
            Err(error) => {
                self.abandon_word();
                self.ambient = saved_ambient;
                return Err(error);
            }
        };
        if let Err(message) = self.unify_stack(final_stack, empty) {
            let note = format!(
                "stack at end of module: {}, expected: {}",
                self.show_note(final_stack),
                self.show_note(empty)
            );
            self.abandon_word();
            self.ambient = saved_ambient;
            return Err(self.error(last_span, message).with_note(note));
        }
        let finished = self
            .finish_deferred_quotes()
            .and_then(|()| self.finish_deferred());
        self.ambient = saved_ambient;
        self.assumptions.clear();
        finished?;
        self.finish_arity()?;
        self.harvest_bind_arity();
        Ok(())
    }

    /// The picture and the program both start empty. Their stacks must agree,
    /// or a 1-slot `Promise a` body may agree with a 1-slot `a` picture (awaited by `plylang test`).
    fn check_probe(&mut self, probe: &crate::ast::Probe) -> Result<(), Diagnostic> {
        let picture = self.check_program(&probe.picture)?;
        let body = self.check_program(&probe.body)?;
        if let Some((body_inner, pic_inner)) = self.promise_probe_pair(body, picture) {
            if let Err(message) = self.unify_ty(body_inner, pic_inner) {
                let note = format!(
                    "check stack: {}, expected: {}",
                    self.show_note(body),
                    self.show_note(picture)
                );
                return Err(self.error(probe.name_span, message).with_note(note));
            }
            return Ok(());
        }
        if let Err(message) = self.unify_stack(body, picture) {
            let note = format!(
                "check stack: {}, expected: {}",
                self.show_note(body),
                self.show_note(picture)
            );
            return Err(self.error(probe.name_span, message).with_note(note));
        }
        Ok(())
    }

    fn promise_probe_pair(&self, body: StackId, picture: StackId) -> Option<(TyId, TyId)> {
        let (body_tail, body_tys) = self.split_stack_spine(body);
        let (pic_tail, pic_tys) = self.split_stack_spine(picture);
        if body_tys.len() != 1 || pic_tys.len() != 1 {
            return None;
        }
        if !matches!(
            (
                &self.stacks[body_tail.0 as usize],
                &self.stacks[pic_tail.0 as usize]
            ),
            (StackNode::Empty, StackNode::Empty)
        ) {
            return None;
        }
        let body_ty = self.expose(body_tys[0]);
        let pic_ty = self.expose(pic_tys[0]);
        let TyNode::Ctor(ref name, ref args) = self.tys[body_ty.0 as usize] else {
            return None;
        };
        if args.len() != 1 || !Self::is_promise_ctor_name(name) {
            return None;
        }
        if let TyNode::Ctor(ref pic_name, ref pic_args) = self.tys[pic_ty.0 as usize] {
            if pic_args.len() == 1 && Self::is_promise_ctor_name(pic_name) {
                return None;
            }
        }
        Some((args[0], pic_ty))
    }

    fn is_promise_ctor_name(name: &str) -> bool {
        name == "Promise" || name.ends_with(":Promise") || name.ends_with("/Promise")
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
        let scope_mark = self.enter_local_scope(HashMap::new());
        let empty = self.stack_empty();
        let checked = self.check_terms(terms, empty);
        let scope_ok = self.leave_local_scope(
            scope_mark,
            checked.as_ref().ok().copied(),
            terms.last().map(|t| t.span).unwrap_or(Span::new(0, 0)),
        );
        let checked = checked.and_then(|s| scope_ok.map(|()| s));
        let stack = match checked {
            Ok(stack) => stack,
            Err(error) => {
                self.abandon_word();
                self.ambient = saved;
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
        let Some(scheme) = self.lookup(&def.name) else {
            return Ok(());
        };
        self.check_body_with_scheme(
            def.name_span,
            &scheme,
            &def.param_names,
            &def.body,
            &def.clauses,
        )
    }

    fn check_synth_body(&mut self, synth: &SynthDef) -> Result<(), Diagnostic> {
        self.check_body_with_scheme(
            synth.name_span,
            &synth.scheme,
            &[],
            &synth.body,
            &synth.clauses,
        )
    }

    pub(super) fn split_stack_spine(&self, stack: StackId) -> (StackId, Vec<TyId>) {
        let mut items = Vec::new();
        let mut current = self.find_stack(stack);
        loop {
            match self.stacks[current.0 as usize] {
                StackNode::Cons(rest, ty) => {
                    items.push(ty);
                    current = self.find_stack(rest);
                }
                _ => break,
            }
        }
        items.reverse();
        (current, items)
    }

    pub(super) fn bind_named_params(
        &mut self,
        input: StackId,
        param_names: &[Option<(String, Span)>],
    ) -> Result<(StackId, HashMap<String, SemScheme>), Diagnostic> {
        if !param_names.iter().any(|p| p.is_some()) {
            return Ok((input, HashMap::new()));
        }
        let (tail, tys) = self.split_stack_spine(input);
        let mut body_input = tail;
        let mut locals = HashMap::new();
        for (index, ty) in tys.into_iter().enumerate() {
            if let Some(Some((name, span))) = param_names.get(index) {
                if self.builtin_words.contains(name) {
                    return Err(self.error(*span, Error::CannotRedefineBuiltin(name.clone())));
                }
                let scheme = self.binding_scheme(ty);
                self.bind_tys.push((*span, name.clone(), ty));
                locals.insert(name.clone(), scheme);
            } else {
                body_input = self.stack_cons(body_input, ty);
            }
        }
        Ok((body_input, locals))
    }

    fn check_body_with_scheme(
        &mut self,
        name_span: Span,
        scheme: &SemScheme,
        param_names: &[Option<(String, Span)>],
        body: &[Term],
        clauses: &[crate::ast::Clause],
    ) -> Result<(), Diagnostic> {
        let (input, output, effect, constraints, bound_vars) =
            self.instantiate_scheme_with_vars(scheme, true);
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
        self.scoped_ty_vars.push(bound_vars);
        let (body_input, param_locals) = match self.bind_named_params(input, param_names) {
            Ok(pair) => pair,
            Err(error) => {
                self.scoped_ty_vars.pop();
                self.abandon_word();
                self.ambient = saved;
                return Err(error);
            }
        };
        let scope_mark = self.enter_local_scope(param_locals);
        let checked = if clauses.is_empty() {
            self.check_terms(body, body_input)
        } else {
            self.check_match_clauses(clauses, body_input, output, name_span)
        };
        let scope_ok = self.leave_local_scope(scope_mark, checked.as_ref().ok().copied(), name_span);
        self.scoped_ty_vars.pop();
        let stack = match checked.and_then(|s| scope_ok.map(|()| s)) {
            Ok(stack) => stack,
            Err(error) => {
                if self.recording_sites && !self.recording {
                    let _ = self.settle_deferred_quotes();
                }
                self.abandon_word();
                self.ambient = saved;
                return Err(error);
            }
        };
        if let Err(message) = self.unify_stack(stack, output) {
            let note = format!(
                "stack at end of word: {}, expected: {}",
                self.show_note(stack),
                self.show_note(output)
            );
            if self.recording_sites && !self.recording {
                let _ = self.settle_deferred_quotes();
            }
            self.abandon_word();
            self.ambient = saved;
            return Err(self.error(name_span, message).with_note(note));
        }
        let finished = self
            .finish_deferred_quotes()
            .and_then(|()| self.finish_deferred());
        self.ambient = saved;
        self.assumptions.clear();
        finished?;
        self.finish_arity()?;
        self.harvest_bind_arity();
        self.escaped_effect(name_span)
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
            TermNode::Match(clauses) => {
                let fun = self.check_match_quote(term.span, clauses, stack)?;
                Ok(self.stack_cons(stack, fun))
            }
            TermNode::Field(name) => self.project_field(term.span, name, stack),
            TermNode::Unpack(name) => self.unpack_ctor(term.span, name, stack),
            TermNode::FieldSet(name) => self.set_field(term.span, name, stack),
            TermNode::RecordConstruct {
                ctor,
                ctor_span,
                fields,
            } => self.check_record_construct(term.span, ctor, *ctor_span, fields, stack),
            TermNode::RecordUpdate { fields } => self.check_record_update(term.span, fields, stack),
            TermNode::Array(elements) => {
                let ty = self.check_array(elements)?;
                Ok(self.stack_cons(stack, ty))
            }
            TermNode::VarDecl {
                name,
                name_span,
                ty,
                mutable,
                ..
            } => self.check_var_decl(*name_span, name, ty.as_ref(), *mutable, stack),
            TermNode::VarSet { name, name_span } => self.check_var_set(*name_span, name, stack),
            TermNode::LocalDef(def) => self.check_local_def(def, stack),
            TermNode::LocalData(data) => {
                self.check_local_data(data)?;
                Ok(stack)
            }
            TermNode::LocalSynonym(syn) => {
                self.check_local_synonym(syn)?;
                Ok(stack)
            }
        };
        let result = match result {
            Err(diag)
                if diag.note.is_none()
                    && matches!(diag.code, "PL0061" | "PL0063" | "PL0064") =>
            {
                let stack_text = self.show_note(stack);
                Err(diag.with_note(format!("stack before term: {stack_text}")))
            }
            other => other,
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

    /// Current enclosing rigid type variables as a `Scope` seed.
    fn current_type_scope(&self) -> Scope {
        let mut scope = Scope::new();
        for frame in &self.scoped_ty_vars {
            for (name, id) in frame {
                scope.tys.insert(name.clone(), *id);
            }
        }
        scope
    }

    pub(super) fn canonical_type<'a>(&'a self, name: &'a str) -> &'a str {
        self.local_type_names
            .get(name)
            .map(String::as_str)
            .unwrap_or_else(|| self.canonical(name))
    }

    pub(super) fn display_ctor_name(&self, name: &str) -> String {
        self.local_type_display
            .get(name)
            .cloned()
            .unwrap_or_else(|| name.to_string())
    }

    pub(super) fn capture_local_type_scope(&self) -> Option<LocalTypeScope> {
        if self.next_local_type == 0 {
            return None;
        }
        Some(LocalTypeScope {
            type_arity: self.type_arity.clone(),
            synonyms: self.synonyms.clone(),
            local_type_names: self.local_type_names.clone(),
            ctor_words: self.ctor_words.clone(),
        })
    }

    pub(super) fn swap_local_type_scope(&mut self, scope: LocalTypeScope) -> LocalTypeScope {
        LocalTypeScope {
            type_arity: std::mem::replace(&mut self.type_arity, scope.type_arity),
            synonyms: std::mem::replace(&mut self.synonyms, scope.synonyms),
            local_type_names: std::mem::replace(&mut self.local_type_names, scope.local_type_names),
            ctor_words: std::mem::replace(&mut self.ctor_words, scope.ctor_words),
        }
    }

    pub(super) fn enter_local_scope(
        &mut self,
        initial_locals: HashMap<String, SemScheme>,
    ) -> LocalScopeMark {
        self.locals.push(initial_locals);
        self.local_vars.push(HashMap::new());
        LocalScopeMark {
            saved_type_arity: self.type_arity.clone(),
            saved_synonyms: self.synonyms.clone(),
            saved_local_type_names: self.local_type_names.clone(),
            saved_ctor_words: self.ctor_words.clone(),
            saved_installed: self.installed.clone(),
            local_type_start: self.next_local_type,
        }
    }

    pub(super) fn leave_local_scope(
        &mut self,
        mark: LocalScopeMark,
        out_stack: Option<StackId>,
        span: Span,
    ) -> Result<(), Diagnostic> {
        self.locals.pop();
        self.local_vars.pop();
        let introduced_local_types = self.next_local_type > mark.local_type_start;
        let escaped = if introduced_local_types {
            out_stack.and_then(|stack| {
                self.stack_escapes_local_type(stack, mark.local_type_start)
            })
        } else {
            None
        };
        if introduced_local_types {
            self.type_arity = mark.saved_type_arity;
            self.synonyms = mark.saved_synonyms;
            self.local_type_names = mark.saved_local_type_names;
            self.ctor_words = mark.saved_ctor_words;
            self.installed = mark.saved_installed;
        }
        if let Some(name) = escaped {
            return Err(self.error(span, Error::LocalTypeEscapes(name)));
        }
        Ok(())
    }

    fn stack_escapes_local_type(&self, stack: StackId, start: u32) -> Option<String> {
        let mut cur = self.find_stack(stack);
        let mut seen = HashSet::new();
        while seen.insert(cur) {
            match self.stacks[cur.0 as usize].clone() {
                StackNode::Cons(rest, ty) => {
                    if let Some(name) = self.ty_escapes_local_type(ty, start, &mut HashSet::new()) {
                        return Some(name);
                    }
                    cur = self.find_stack(rest);
                }
                _ => break,
            }
        }
        None
    }

    fn ty_escapes_local_type(
        &self,
        ty: TyId,
        start: u32,
        seen: &mut HashSet<TyId>,
    ) -> Option<String> {
        let id = self.find_ty(ty);
        if !seen.insert(id) {
            return None;
        }
        match self.tys[id.0 as usize].clone() {
            TyNode::Ctor(name, args) => {
                if let Some((base, num)) = name.rsplit_once('$') {
                    if num.parse::<u32>().is_ok_and(|n| n >= start) {
                        return Some(base.to_string());
                    }
                }
                for arg in args {
                    if let Some(found) = self.ty_escapes_local_type(arg, start, seen) {
                        return Some(found);
                    }
                }
                None
            }
            TyNode::App(head, args) => self
                .ty_escapes_local_type(head, start, seen)
                .or_else(|| args.into_iter().find_map(|a| self.ty_escapes_local_type(a, start, seen))),
            TyNode::Alias { body, .. } => self.ty_escapes_local_type(body, start, seen),
            TyNode::Fun { input, output, .. } => self
                .stack_escapes_local_type(input, start)
                .or_else(|| self.stack_escapes_local_type(output, start)),
            _ => None,
        }
    }

    /// `.name [ ( Type ) ] :` pops top of stack and declares a variable in current scope.
    fn check_var_decl(
        &mut self,
        span: Span,
        name: &str,
        ann: Option<&crate::ast::Type>,
        mutable: bool,
        stack: StackId,
    ) -> Result<StackId, Diagnostic> {
        let (rest, slot_ty) = self.pop_slot(stack, span)?;
        let var_ty = if let Some(ann) = ann {
            let mut scope = self.current_type_scope();
            let expected = self.elab_type(ann, &mut scope, span)?;
            self.unify_ty(slot_ty, expected)
                .map_err(|message| self.error(span, message))?;
            expected
        } else {
            slot_ty
        };
        if self.at_module_top && self.locals.len() == 1 {
            // Module-level variable was pre-registered in `prepare`; unify its slot type.
            if let Some(existing) = self.module_vars.get(name).copied() {
                self.unify_ty(existing, var_ty)
                    .map_err(|message| self.error(span, message))?;
            } else {
                self.register_module_var(name, span, var_ty, mutable)?;
            }
            self.bind_tys.push((span, name.to_string(), var_ty));
            return Ok(rest);
        }
        let frame = self.locals.len() - 1;
        if self.locals[frame].contains_key(name) {
            return Err(self.error(span, Error::DuplicateDefinition(name.to_string())));
        }
        let scheme = self.binding_scheme(var_ty);
        self.bind_tys.push((span, name.to_string(), var_ty));
        self.locals[frame].insert(name.to_string(), scheme);
        self.local_vars[frame].insert(name.to_string(), var_ty);
        Ok(rest)
    }

    /// Local word `.name ( sig ) [ body ] ::` or stack-computed `<expr> .name ( sig ) ::`.
    fn check_local_def(
        &mut self,
        def: &crate::ast::Def,
        stack: StackId,
    ) -> Result<StackId, Diagnostic> {
        let is_top = self.at_module_top && self.locals.len() == 1;
        let scheme = if is_top {
            self.words
                .get(&def.name)
                .cloned()
                .ok_or_else(|| self.error(def.name_span, Error::UndefinedWord(def.name.clone())))?
        } else {
            let frame = self.locals.len() - 1;
            if self.locals[frame].contains_key(&def.name) {
                return Err(self.error(
                    def.name_span,
                    Error::DuplicateDefinition(def.name.clone()),
                ));
            }
            let mut scope = self.current_type_scope();
            if def.from_stack && def.scheme.effect.effects.is_none() && self.ambient.is_some() {
                scope.implicit_effect = self.ambient;
            }
            self.elaborate_with(&def.scheme, def.name_span, scope, 0)?
        };
        if def.from_stack {
            if !scheme.constraints.is_empty() {
                return Err(self.error(
                    def.name_span,
                    Error::PolyWordNeedsQuote(def.name.clone()),
                ));
            }
            let (rest, slot_ty) = self.pop_slot(stack, def.span)?;
            let (input, output, effect, _) = self.instantiate_scheme(&scheme, true);
            let expected = self.ty_fun(input, output, effect);
            self.unify_ty(slot_ty, expected)
                .map_err(|message| self.error(def.name_span, message))?;
            self.settle_ready_fields()?;
            self.settle_deferred_quotes()?;
            self.settle_ready_fields()?;
            self.bind_tys.push((def.name_span, def.name.clone(), slot_ty));
            if !is_top {
                let frame = self.locals.len() - 1;
                self.locals[frame].insert(def.name.clone(), scheme);
            }
            return Ok(rest);
        }
        let frame = self.locals.len() - 1;
        self.locals[frame].insert(def.name.clone(), scheme.clone());
        let (input, output, effect, constraints, bound_vars) =
            self.instantiate_scheme_with_vars(&scheme, true);
        let saved_ambient = self.ambient.replace(effect);
        let saved_assumptions = self.assumptions.clone();
        self.assumptions.extend(constraints);
        let saved_top = self.at_module_top;
        self.at_module_top = false;
        self.scoped_ty_vars.push(bound_vars);
        let (body_input, param_locals) = match self.bind_named_params(input, &def.param_names) {
            Ok(pair) => pair,
            Err(error) => {
                self.scoped_ty_vars.pop();
                self.at_module_top = saved_top;
                self.ambient = saved_ambient;
                self.assumptions = saved_assumptions;
                return Err(error);
            }
        };
        let scope_mark = self.enter_local_scope(param_locals);
        let checked = if def.clauses.is_empty() {
            self.check_terms(&def.body, body_input)
        } else {
            self.check_match_clauses(&def.clauses, body_input, output, def.name_span)
        };
        let scope_ok =
            self.leave_local_scope(scope_mark, checked.as_ref().ok().copied(), def.name_span);
        self.scoped_ty_vars.pop();
        self.at_module_top = saved_top;
        let checked = checked.and_then(|end| {
            scope_ok?;
            self.unify_stack(end, output)
                .map_err(|message| self.error(def.name_span, message))
        });
        self.ambient = saved_ambient;
        self.assumptions = saved_assumptions;
        if let Err(error) = checked {
            if self.recording_sites && !self.recording {
                self.body_errors.push(error);
                return Ok(stack);
            }
            return Err(error);
        }
        Ok(stack)
    }

    fn check_local_data(&mut self, data: &crate::ast::Data) -> Result<(), Diagnostic> {
        if self.builtin_types.contains(&data.name) {
            return Err(self.error(
                data.name_span,
                Error::CannotRedefineBuiltin(data.name.clone()),
            ));
        }
        let id = self.next_local_type;
        self.next_local_type += 1;
        let nominal = format!("{}${id}", data.name);
        self.local_type_display
            .insert(nominal.clone(), data.name.clone());
        self.type_arity.insert(data.name.clone(), data.params.len());
        self.type_arity.insert(nominal.clone(), data.params.len());
        self.local_type_names.insert(data.name.clone(), nominal.clone());
        let mut param_scope = self.current_type_scope();
        let mut params = Vec::new();
        for param in &data.params {
            let kind = self.kind_type();
            let pid = self.ty_of_kind(kind);
            param_scope.tys.insert(param.clone(), pid);
            param_scope.quantified_tys.push((param.clone(), pid));
            params.push(pid);
        }
        let frame = self.locals.len() - 1;
        let mut ctors = Vec::new();
        for ctor in &data.ctors {
            let mut scope = Scope {
                tys: param_scope.tys.clone(),
                tails: HashMap::new(),
                effects: HashMap::new(),
                implicit_effect: None,
                quantified_tys: param_scope.quantified_tys.clone(),
                quantified_tails: Vec::new(),
                quantified_effects: Vec::new(),
                nested: false,
            };
            let mut fields = Vec::new();
            for field in &ctor.fields {
                fields.push(self.elab_type(&field.ty, &mut scope, ctor.span)?);
            }
            let tail = self.fresh_tail(&mut scope, "", false);
            let effect = self.fresh_effect(&mut scope, "", true);
            let mut input = tail;
            for field in &fields {
                input = self.stack_cons(input, *field);
            }
            let result = self.ty_ctor(&nominal, params.clone());
            let output = self.stack_cons(tail, result);
            let scheme = SemScheme {
                tys: scope.quantified_tys,
                tails: scope.quantified_tails,
                constraints: Vec::new(),
                input,
                output,
                effect_vars: scope.quantified_effects,
                effect,
            };
            self.locals[frame].insert(ctor.name.clone(), scheme.clone());
            self.ctor_words.insert(
                ctor.name.clone(),
                CtorWord {
                    type_name: nominal.clone(),
                    fields: fields.len(),
                },
            );
            ctors.push(CtorInfo {
                name: ctor.name.clone(),
                names: ctor.fields.iter().map(|f| f.name.clone()).collect(),
                fields,
                word: Some(scheme),
                public: !data.opaque,
            });
        }
        self.datas.insert(
            nominal,
            DataType {
                params,
                ctors,
                newtype: data.newtype,
                opaque: data.opaque,
                origin: String::new(),
            },
        );
        Ok(())
    }

    fn check_local_synonym(&mut self, syn: &crate::ast::Synonym) -> Result<(), Diagnostic> {
        if self.builtin_types.contains(&syn.name) {
            return Err(self.error(
                syn.name_span,
                Error::CannotRedefineBuiltin(syn.name.clone()),
            ));
        }
        self.next_local_type += 1;
        self.type_arity.insert(syn.name.clone(), syn.params.len());
        self.synonyms
            .insert(syn.name.clone(), SynBody::from(syn, false));
        Ok(())
    }

    fn render_module_var_types(&self, module: &Module) -> Vec<(String, String)> {
        let mut out = Vec::new();
        for (name, _, explicit, _) in module.top_var_decls() {
            if explicit.is_some() {
                continue;
            }
            if let Some(&ty) = self.module_vars.get(name) {
                out.push((name.to_string(), self.show_ty(ty)));
            }
        }
        out
    }

    fn render_synth_sigs(&self) -> Vec<(String, String)> {
        self.synth_defs
            .iter()
            .map(|synth| (synth.name.clone(), self.show_sem_scheme(&synth.scheme)))
            .collect()
    }

    fn show_sem_scheme(&self, scheme: &SemScheme) -> String {
        let mut out = String::new();
        let mut names: Vec<(String, TyId)> = Vec::with_capacity(scheme.tys.len());
        let mut used: HashSet<String> = HashSet::new();
        for (raw_name, id) in &scheme.tys {
            let resolved = self.find_ty(*id);
            if names.iter().any(|(_, existing)| *existing == resolved) {
                continue;
            }
            let mut name = raw_name.clone();
            if used.contains(&name) {
                let mut suffix = 1usize;
                while used.contains(&format!("{raw_name}{suffix}")) {
                    suffix += 1;
                }
                name = format!("{raw_name}{suffix}");
            }
            used.insert(name.clone());
            names.push((name, resolved));
        }
        let names = &names;
        let mut tails: Vec<(String, StackId)> = Vec::with_capacity(scheme.tails.len());
        let mut next_tail = 0usize;
        for qt in &scheme.tails {
            let resolved = self.find_stack(qt.id);
            let label = if qt.name.is_empty() {
                let l = format!("s{next_tail}");
                next_tail += 1;
                l
            } else {
                qt.name.clone()
            };
            tails.push((label, resolved));
        }
        if !names.is_empty() {
            for (index, (name, _)) in names.iter().enumerate() {
                if index > 0 {
                    out.push(' ');
                }
                out.push_str(name);
            }
            out.push_str(". ");
        }
        if !scheme.constraints.is_empty() {
            for (index, c) in scheme.constraints.iter().enumerate() {
                if index > 0 {
                    out.push_str(", ");
                }
                out.push_str(&self.show_constraint_named(c, names, &tails));
            }
            out.push_str(" => ");
        }
        let in_tail = self.stack_tail(scheme.input);
        let out_tail = self.stack_tail(scheme.output);
        let omit_tail = (in_tail == out_tail
            && scheme
                .tails
                .iter()
                .find(|qt| self.find_stack(qt.id) == in_tail)
                .is_none_or(|qt| qt.name.is_empty()))
        .then_some(in_tail);
        let in_str = self.show_stack_named(scheme.input, names, &tails, omit_tail);
        let out_str = self.show_stack_named(scheme.output, names, &tails, omit_tail);
        match (in_str.is_empty(), out_str.is_empty()) {
            (true, true) => out.push_str("--"),
            (true, false) => {
                out.push_str("-- ");
                out.push_str(&out_str);
            }
            (false, true) => {
                out.push_str(&in_str);
                out.push_str(" --");
            }
            (false, false) => {
                out.push_str(&in_str);
                out.push_str(" -- ");
                out.push_str(&out_str);
            }
        }
        out.push_str(&self.effect_suffix(scheme.effect));
        out
    }

    pub(super) fn stack_tail(&self, stack: StackId) -> StackId {
        let mut cur = self.find_stack(stack);
        while let StackNode::Cons(rest, _) = self.stacks[cur.0 as usize] {
            cur = self.find_stack(rest);
        }
        cur
    }

    pub(super) fn show_stack_named(
        &self,
        stack: StackId,
        names: &[(String, TyId)],
        tails: &[(String, StackId)],
        omit_tail: Option<StackId>,
    ) -> String {
        let mut items = Vec::new();
        let mut cur = self.find_stack(stack);
        loop {
            match self.stacks[cur.0 as usize].clone() {
                StackNode::Cons(rest, ty) => {
                    items.push(self.show_ty_named(ty, names, tails));
                    cur = self.find_stack(rest);
                }
                StackNode::Empty => {
                    items.push(".".to_string());
                    break;
                }
                StackNode::Rigid { name, hidden, .. } => {
                    if !hidden && !name.is_empty() {
                        items.push(format!("..{name}"));
                    }
                    break;
                }
                StackNode::Var | StackNode::Template => {
                    if Some(cur) != omit_tail {
                        if let Some((label, _)) = tails.iter().find(|(_, id)| *id == cur) {
                            items.push(format!("..{label}"));
                        }
                    }
                    break;
                }
                StackNode::Link(next) => {
                    cur = self.find_stack(next);
                }
            }
        }
        items.reverse();
        items.join(" ")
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
        self.paint_refine_in_funs(input, &aligned);
        if let Err(message) = self.unify_stack_ltr(stack, input) {
            if self.recording_sites && !self.recording {
                self.carry_refinements(stack, input);
                let _ = self.settle_ready_fields();
                let _ = self.settle_deferred_quotes();
            }
            return Err(self.error(span, message));
        }
        self.carry_refinements(stack, input);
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
        let hover_in = if self.recording_sites {
            self.hover_input_stack(stack, input)
        } else {
            input
        };
        self.pending_here = Some((hover_in, output, effect));
        Ok(output)
    }

    /// Build the hover "before" stack for a word application: keep `input` (so
    /// concrete parameter types like `Int` on `.plain ( Int -- Int )` show up),
    /// except where `input` replaced a polymorphic `Fun` slot from `stack` with
    /// a monomorphic combinator `Fun` (`call`, `dip`, `keep`, `if`, etc.).
    fn hover_input_stack(&mut self, stack: StackId, input: StackId) -> StackId {
        let mut s = self.find_stack(stack);
        let mut i = self.find_stack(input);
        let mut slots = Vec::new();
        let mut replaced = false;
        for _ in 0..64 {
            if s == i {
                break;
            }
            match (
                self.stacks[s.0 as usize].clone(),
                self.stacks[i.0 as usize].clone(),
            ) {
                (StackNode::Cons(s_rest, s_ty), StackNode::Cons(i_rest, i_ty)) => {
                    let s_exposed = self.expose(s_ty);
                    let i_exposed = self.expose(i_ty);
                    let pick_stack = matches!(
                        (&self.tys[s_exposed.0 as usize], &self.tys[i_exposed.0 as usize]),
                        (
                            TyNode::Fun { quant: sq, .. },
                            TyNode::Fun { quant: iq, .. }
                        ) if !sq.is_empty() && iq.is_empty()
                    );
                    if pick_stack {
                        replaced = true;
                        slots.push(s_ty);
                    } else {
                        slots.push(i_ty);
                    }
                    s = self.find_stack(s_rest);
                    i = self.find_stack(i_rest);
                }
                _ => break,
            }
        }
        if !replaced {
            return input;
        }
        let mut rebuilt = i;
        for ty in slots.into_iter().rev() {
            rebuilt = self.stack_cons(rebuilt, ty);
        }
        rebuilt
    }

    /// Scheme input variables that are one narrowed value. Two slots that share
    /// a variable and disagree are not narrowed on the output.
    fn align_refine(&self, scheme: StackId, actual: StackId) -> HashMap<u32, Option<Refinement>> {
        let mut map: HashMap<u32, Option<Refinement>> = HashMap::new();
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
                        if have.as_ref() != ctor.as_ref() || have.is_none() {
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
    fn paint_refine(&mut self, stack: StackId, aligned: &HashMap<u32, Option<Refinement>>) {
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

    /// Propagate narrowed input variables into the input stacks of quotation
    /// parameters on `scheme` (e.g. `keep`, `keep2`, `bi`, `tri`, `bis`, `bia`).
    fn paint_refine_in_funs(&mut self, scheme: StackId, aligned: &HashMap<u32, Option<Refinement>>) {
        if aligned.values().all(Option::is_none) {
            return;
        }
        let mut current = self.find_stack(scheme);
        for _ in 0..64 {
            match self.stacks[current.0 as usize].clone() {
                StackNode::Cons(rest, ty) => {
                    let exposed = self.expose(ty);
                    if let TyNode::Fun { input: q_in, .. } = self.tys[exposed.0 as usize].clone() {
                        self.paint_refine(q_in, aligned);
                    }
                    current = self.find_stack(rest);
                }
                _ => break,
            }
        }
    }

    fn note_refine(&mut self, stack: StackId, ctor: Refinement) {
        let id = self.find_stack(stack);
        if matches!(self.stacks[id.0 as usize], StackNode::Cons(_, _)) {
            self.refinements.insert(id.0, ctor);
        }
    }

    fn refinement_of(&self, stack: StackId) -> Option<Refinement> {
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
    let source = format!(".def w ( {signature} ) 0 ;");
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
.foreign isNum ( b. b -- Bool ) ;
.foreign isInt ( b. b -- Bool ) ;
.foreign isStr ( b. b -- Bool ) ;
.foreign isBool ( b. b -- Bool ) ;
.foreign isUnit ( b. b -- Bool ) ;
.foreign isArray ( b. b -- Bool ) ;
.foreign everyArray ( a. (Array a) (a -- Bool) -- Bool ) ;
.impl Nullary Num .checkNullary isNum ;
.impl Nullary Int .checkNullary isInt ;
.impl Nullary Str .checkNullary isStr ;
.impl Nullary Bool .checkNullary isBool ;
.impl Nullary Unit .checkNullary isUnit ;
.impl Unary Array .checkUnary isArray .checkUnary_1 everyArray ;
";

