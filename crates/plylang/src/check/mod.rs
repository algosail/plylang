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

mod clauses;
mod instance;
mod lower;

use std::cell::Cell;
use std::collections::{BTreeSet, HashMap, HashSet};

use crate::ast::{
    Class, Def, EffectRow, Exports, Import, ImportedName, Item, Lit, Module, Place, Scheme, Stack,
    StackEffect, StackTail, Synonym, Term, TermNode, Type, Vis,
};

use crate::builtin;
use crate::codes::Error;
use crate::diagnostic::{Diagnostic, Related};
use crate::parser::parse;
use crate::paths::ParseMode;
use crate::span::Span;
pub use lower::javascript;

pub fn check(module: &Module) -> Result<(), Diagnostic> {
    with_checker(|checker| checker.check_module(module))
}

/// One module in an import closure, with the file that declared it.
/// The same `origin` is the same nominal types.
pub(crate) struct KnownModule {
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

pub(crate) struct ResolvedImport<'a> {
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

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct TyId(u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct StackId(u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct EffectId(u32);

#[derive(Clone, Debug)]
enum TyNode {
    /// Quantified placeholder in a scheme template. Instantiation replaces it.
    Template,
    Var,
    Rigid(String),
    Link(TyId),
    Ctor(String, Vec<TyId>),
    /// Application whose head is a variable, not a type constructor.
    App(TyId, Vec<TyId>),
    Fun {
        /// Stack tails quantified locally by this quotation type.
        /// Instantiating this `Fun` freshens these tails without mutating the node.
        quant: Vec<StackId>,
        /// True when this function type sits in a positive requirement position
        /// (caller must supply a quotation that works for any stack tail).
        strict: bool,
        input: StackId,
        output: StackId,
        effect: EffectId,
    },
    /// A saturated `-` synonym. Unification reads `body`. The stack note prints `name`.
    /// `find_ty` stops here, so a later link cannot erase the name.
    Alias {
        name: String,
        args: Vec<TyId>,
        body: TyId,
    },
}

#[derive(Clone, Debug)]
enum StackNode {
    Template,
    Var,
    /// `hidden` tails come from an implicit signature tail and print as nothing
    /// when values sit above them. `quote_skolem` marks a skolemized quotation
    /// tail so conflicting stack deltas report an occurs check failure.
    Rigid {
        name: String,
        hidden: bool,
        quote_skolem: bool,
    },
    Link(StackId),
    Empty,
    Cons(StackId, TyId),
}

/// An effect row. Labels have no types. A variable is only a tail.
#[derive(Clone, Debug)]
enum EffectNode {
    Template,
    Var,
    Rigid(String),
    Link(EffectId),
    Labels {
        labels: Vec<String>,
        tail: Option<EffectId>,
    },
}

#[derive(Clone, Debug)]
struct QuantTail {
    name: String,
    id: StackId,
    /// Rigid when this scheme is the signature being checked.
    skolem: bool,
}

#[derive(Clone, Debug)]
struct QuantEffect {
    name: String,
    id: EffectId,
    /// Rigid when this scheme is the signature being checked.
    skolem: bool,
}

#[derive(Clone, Debug)]
struct SemScheme {
    tys: Vec<(String, TyId)>,
    tails: Vec<QuantTail>,
    constraints: Vec<SemConstraint>,
    input: StackId,
    output: StackId,
    effect_vars: Vec<QuantEffect>,
    effect: EffectId,
}

#[derive(Clone, Debug)]
struct SemConstraint {
    class_name: String,
    args: Vec<TyId>,
}

/// A use whose instance head was still flexible. Solved after the result type is known.
struct DeferredUse {
    span: Span,
    constraints: Vec<SemConstraint>,
}

/// A field read or update whose base type was still a variable inside a quotation.
#[derive(Clone)]
struct DeferredField {
    span: Span,
    base: TyId,
    name: String,
    field: TyId,
    ctor: Option<String>,
}

/// A quotation whose stack effect depends on a higher-rank or self-referential
/// input slot (e.g. `[ dup2 call ]`, `[ swapd [ call ] keep swapd test ]`),
/// checked once its consumer shapes `input`.
#[derive(Clone)]
struct DeferredQuote {
    span: Span,
    terms: Vec<Term>,
    input: StackId,
    output: StackId,
    effect: EffectId,
    locals: Vec<HashMap<String, SemScheme>>,
    checked: bool,
}

/// A `call` site whose quotation arity or input types are verified after
/// unification. `owner` is the enclosing polymorphic quotation, if any.
#[derive(Clone, Debug)]
struct PendingArity {
    fun: TyId,
    span: Span,
    owner: Option<TyId>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Polarity {
    Pos,
    Neg,
    Neutral,
}

impl Polarity {
    fn flip(self) -> Self {
        match self {
            Polarity::Pos => Polarity::Neg,
            Polarity::Neg => Polarity::Pos,
            Polarity::Neutral => Polarity::Neutral,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct KindId(u32);

#[derive(Clone, Debug)]
enum KindNode {
    Var,
    Link(KindId),
    Type,
    Arrow(KindId, KindId),
}

/// Nodes already walked. A repeat is sharing or a cycle, not a fresh occurrence.
#[derive(Default)]
struct Seen {
    ty: HashSet<TyId>,
    stack: HashSet<StackId>,
    effect: HashSet<EffectId>,
    kind: HashSet<KindId>,
}

#[derive(Clone, Debug)]
struct ClassInfo {
    params: Vec<(String, TyId)>,
    methods: Vec<ClassMethod>,
    /// Immediate superclasses. Arguments use this class's parameter types.
    supers: Vec<SemConstraint>,
}

#[derive(Clone, Debug)]
struct ClassMethod {
    name: String,
    scheme: SemScheme,
    /// Concrete stack prefix of the method. Dictionary arguments are not included.
    arity: usize,
}

#[derive(Clone, Debug)]
struct InstanceInfo {
    class_name: String,
    vars: Vec<(String, TyId)>,
    tails: Vec<QuantTail>,
    args: Vec<TyId>,
    methods: Vec<InstanceMethod>,
    /// Superclass constraints at this head. Type variables are this instance's.
    supers: Vec<SemConstraint>,
    /// Module that wrote the `#` line. The same module twice is one instance.
    origin: String,
}

#[derive(Clone, Debug)]
struct InstanceMethod {
    name: String,
    word: String,
    /// Dictionaries fixed by the instance head. The call site does not pass them.
    context: Vec<SemConstraint>,
    /// Method constraints after the class. The call site passes these dictionaries,
    /// because they mention the method's own variables rather than the head.
    extra: usize,
    arity: usize,
}

/// A solved constraint. `Assumption` is a dictionary parameter of the current def.
/// `Super` projects a superclass dictionary out of another dictionary.
/// Equality is structural, so one pure dictionary can be built once per module.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Dict {
    Assumption(usize),
    Super {
        base: Box<Dict>,
        field: String,
    },
    Instance {
        methods: Vec<ResolvedMethod>,
        /// Immediate superclass dictionaries. The field name is the class.
        supers: Vec<(String, Dict)>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct ResolvedMethod {
    name: String,
    word: String,
    /// Module key of the `#` that selected this word.
    origin: String,
    dicts: Vec<Dict>,
    extra: usize,
    arity: usize,
}

enum Edit {
    Ty(u32, TyNode),
    Stack(u32, StackNode),
    Effect(u32, EffectNode),
    HoverTail(StackId, Option<Option<StackId>>),
}

#[derive(Clone, Debug)]
struct CtorInfo {
    name: String,
    fields: Vec<TyId>,
    /// Parallel to `fields`. `None` is a positional field.
    names: Vec<Option<String>>,
    /// Constructor word.
    word: Option<SemScheme>,
}

#[derive(Clone, Debug)]
struct DataType {
    params: Vec<TyId>,
    ctors: Vec<CtorInfo>,
    newtype: bool,
    /// File that declared the type. Empty for a type in the module being checked.
    origin: String,
}

#[derive(Clone)]
struct SynBody {
    params: Vec<String>,
    rhs: Type,
    /// The right-hand side may name types from the module that declared this
    /// synonym. Those names are not added to the importing module.
    open: bool,
}

#[derive(Clone)]
struct Subst {
    ty: HashMap<TyId, TyId>,
    stack: HashMap<StackId, StackId>,
    effect: HashMap<EffectId, EffectId>,
}

struct Memo {
    ty: HashMap<TyId, TyId>,
    stack: HashMap<StackId, StackId>,
    effect: HashMap<EffectId, EffectId>,
}

#[derive(Clone)]
struct Scope {
    tys: HashMap<String, TyId>,
    tails: HashMap<String, StackId>,
    effects: HashMap<String, EffectId>,
    /// One omitted `!` for the whole scheme, shared with nested quotation types.
    implicit_effect: Option<EffectId>,
    quantified_tys: Vec<(String, TyId)>,
    quantified_tails: Vec<QuantTail>,
    quantified_effects: Vec<QuantEffect>,
    /// Nested quotation types. Their implicit tails and effects are not skolems.
    nested: bool,
}

/// A constructor word that is in scope, with the type it builds.
struct CtorWord {
    type_name: String,
    fields: usize,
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

    /// A public name may mention an exported type, a builtin, or an imported type.
    /// A type declared here and absent from `@` would be printed without a definition.
    fn check_closed_surface(&mut self, module: &Module) -> Result<(), Diagnostic> {
        let Some(list) = module.exports.list() else {
            return Ok(());
        };
        for item in &module.items {
            let (span, hidden) = match item {
                Item::Def(def) if list.has(&def.name) => {
                    (def.name_span, hidden_in_scheme(module, &def.scheme))
                }
                Item::Data(data) => {
                    let mut hidden = None;
                    for ctor in &data.ctors {
                        if !list.has(&ctor.name) {
                            continue;
                        }
                        for field in &ctor.fields {
                            if let Some(name) = hidden_type(module, &field.ty) {
                                hidden = Some(name);
                                break;
                            }
                        }
                    }
                    (data.name_span, hidden)
                }
                Item::Synonym(synonym) if list.has(&synonym.name) => {
                    (synonym.name_span, hidden_type(module, &synonym.rhs))
                }
                Item::Place(place) if list.has(&place.name) => {
                    (place.name_span, hidden_type(module, &place.ty))
                }
                Item::Class(class)
                    if list.has(&class.name)
                        || class.methods.iter().any(|method| list.has(&method.name)) =>
                {
                    let mut hidden = None;
                    for method in &class.methods {
                        if let Some(name) = hidden_in_scheme(module, &method.scheme) {
                            hidden = Some(name);
                            break;
                        }
                    }
                    (class.name_span, hidden)
                }
                _ => continue,
            };
            if let Some(name) = hidden {
                return Err(self.error(span, Error::PrivateInScheme(name)));
            }
        }
        Ok(())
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

    fn install_data(&mut self, data: &crate::ast::Data) -> Result<(), Diagnostic> {
        self.add_data(data, None, "", data.name_span)
    }

    /// `only` selects constructor words. `None` exports every constructor and
    /// rejects a data type that is already staged. An empty set stages the
    /// type for patterns without putting its constructors in scope.
    /// `origin` is the declaring file. A second file with the same name is a
    /// different type, so it is not the one already in `datas`.
    fn add_data(
        &mut self,
        data: &crate::ast::Data,
        only: Option<&HashSet<String>>,
        origin: &str,
        span: Span,
    ) -> Result<(), Diagnostic> {
        if self.builtin_types.contains(&data.name) {
            return Err(self.error(span, Error::CannotRedefineBuiltin(data.name.to_string())));
        }
        if let Some(stored) = self.datas.get(&data.name) {
            if stored.origin != origin || only.is_none() {
                return Err(self.error(span, Error::DuplicateDefinition(data.name.to_string())));
            }
            return self.export_ctors(&data.name, only, span);
        }
        if !self.installed.insert(data.name.clone()) {
            return Err(self.error(
                data.name_span,
                Error::DuplicateDefinition(data.name.to_string()),
            ));
        }
        let mut param_scope = Scope::new();
        for param in &data.params {
            if param_scope.tys.contains_key(param) {
                return Err(self.error(
                    data.name_span,
                    Error::DuplicateTypeVariable(param.to_string()),
                ));
            }
            let kind = self.kind_type();
            let id = self.ty_of_kind(kind);
            param_scope.tys.insert(param.clone(), id);
            param_scope.quantified_tys.push((param.clone(), id));
        }
        let params: Vec<TyId> = param_scope
            .quantified_tys
            .iter()
            .map(|(_, id)| *id)
            .collect();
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
            let result = self.ty_ctor(&data.name, params.clone());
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
            let export = match only {
                None => true,
                Some(names) => names.contains(&ctor.name),
            };
            if export {
                let word_span = if only.is_none() { ctor.span } else { span };
                self.export_word(&ctor.name, scheme.clone(), word_span)?;
                self.note_ctor(&data.name, &ctor.name, fields.len());
            }
            ctors.push(CtorInfo {
                name: ctor.name.clone(),
                names: ctor.fields.iter().map(|field| field.name.clone()).collect(),
                fields,
                word: Some(scheme),
            });
        }
        self.datas.insert(
            data.name.clone(),
            DataType {
                params,
                ctors,
                newtype: data.newtype,
                origin: origin.to_string(),
            },
        );
        Ok(())
    }

    fn register_synonym(&mut self, synonym: &Synonym) -> Result<(), Diagnostic> {
        if self.builtin_types.contains(&synonym.name) {
            return Err(self.error(
                synonym.name_span,
                Error::CannotRedefineBuiltin(synonym.name.to_string()),
            ));
        }
        if self.type_arity.contains_key(&synonym.name) {
            return Err(self.error(
                synonym.name_span,
                Error::DuplicateDefinition(synonym.name.to_string()),
            ));
        }
        self.type_arity
            .insert(synonym.name.clone(), synonym.params.len());
        self.synonyms
            .insert(synonym.name.clone(), SynBody::from(synonym, false));
        Ok(())
    }

    /// Every synonym is registered first, so a right-hand side may name another.
    fn check_synonym_bodies(&mut self, module: &Module) -> Result<(), Diagnostic> {
        let names: Vec<(String, usize, Span)> = module
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Synonym(synonym) => Some((
                    synonym.name.clone(),
                    synonym.params.len(),
                    synonym.name_span,
                )),
                _ => None,
            })
            .collect();
        for (name, count, span) in names {
            let mut args = Vec::with_capacity(count);
            for _ in 0..count {
                let kind = self.kind_type();
                args.push(self.ty_of_kind(kind));
            }
            let (ty, kind) = self.expand_synonym(&name, &args, span)?;
            self.demand_type(ty, kind, span)?;
        }
        Ok(())
    }

    fn export_ctors(
        &mut self,
        data_name: &str,
        only: Option<&HashSet<String>>,
        span: Span,
    ) -> Result<(), Diagnostic> {
        let stored = self.datas.get(data_name).cloned().expect("data was staged");
        for ctor in &stored.ctors {
            let export = match only {
                None => true,
                Some(names) => names.contains(&ctor.name),
            };
            if !export {
                continue;
            }
            let Some(scheme) = ctor.word.clone() else {
                continue;
            };
            self.export_word(&ctor.name, scheme, span)?;
            self.note_ctor(data_name, &ctor.name, ctor.fields.len());
        }
        Ok(())
    }

    fn note_ctor(&mut self, type_name: &str, ctor: &str, fields: usize) {
        self.ctor_words.insert(
            ctor.to_string(),
            CtorWord {
                type_name: type_name.to_string(),
                fields,
            },
        );
    }

    /// The name the provider published, when this spelling was renamed or aliased.
    fn canonical<'a>(&'a self, name: &'a str) -> &'a str {
        self.renamed.get(name).map(String::as_str).unwrap_or(name)
    }

    /// The constructor word in scope builds `type_name`.
    fn constructor_open(&self, type_name: &str, ctor: &str) -> Result<(), Error> {
        match self.ctor_words.get(ctor) {
            Some(word) if word.type_name == type_name => Ok(()),
            Some(_) => Err(Error::ConstructorNotOf {
                name: ctor.to_string(),
                type_name: type_name.to_string(),
            }),
            None => Err(Error::UndefinedWord(ctor.to_string())),
        }
    }

    fn export_ctors_named(
        &mut self,
        provider: &Module,
        remote: &str,
        local: &str,
        span: Span,
        origin: &str,
    ) -> Result<(), Diagnostic> {
        let data = data_of_ctor(provider, remote).expect("constructor was found");
        if let Some(stored) = self.datas.get(&data.name) {
            if stored.origin != origin {
                return Err(self.error(span, Error::DuplicateDefinition(data.name.to_string())));
            }
        } else {
            let none = HashSet::new();
            self.add_data(data, Some(&none), origin, span)?;
        }
        let stored = self
            .datas
            .get(&data.name)
            .cloned()
            .expect("data was staged");
        let Some(ctor) = stored.ctors.iter().find(|ctor| ctor.name == remote) else {
            return Ok(());
        };
        let Some(scheme) = ctor.word.clone() else {
            return Ok(());
        };
        self.export_word(local, scheme, span)?;
        self.note_ctor(&data.name, local, ctor.fields.len());
        Ok(())
    }

    fn export_word(&mut self, name: &str, scheme: SemScheme, span: Span) -> Result<(), Diagnostic> {
        if self.builtin_words.contains(name) {
            return Err(self.error(span, Error::CannotRedefineBuiltin(name.to_string())));
        }
        if self.words.contains_key(name) {
            return Err(self.error(span, Error::DuplicateDefinition(name.to_string())));
        }
        self.words.insert(name.to_string(), scheme);
        Ok(())
    }

    /// Bring the selected public names of `provider` into scope.
    /// `known` includes `provider` and the modules its signatures mention.
    /// The first missing name fails the check. `plylang check` uses this.
    pub(crate) fn import_resolved(
        &mut self,
        provider: &Module,
        import: &Import,
        known: &[KnownModule],
    ) -> Result<(), Diagnostic> {
        self.import_names(provider, import, known, false)
            .map(|_| ())
    }

    /// Editor path. A missing name is recorded and skipped. The names that
    /// are published still bind. Staging a type or a class still fails the check.
    fn import_noting(
        &mut self,
        provider: &Module,
        import: &Import,
        known: &[KnownModule],
    ) -> Result<Vec<Diagnostic>, Diagnostic> {
        self.import_names(provider, import, known, true)
    }

    fn import_names(
        &mut self,
        provider: &Module,
        import: &Import,
        known: &[KnownModule],
        noting: bool,
    ) -> Result<Vec<Diagnostic>, Diagnostic> {
        let saved = std::mem::take(&mut self.extra_arity);
        for known_module in known {
            for item in &known_module.module.items {
                match item {
                    Item::Data(data) => {
                        self.extra_arity
                            .entry(data.name.clone())
                            .or_insert(data.params.len());
                    }
                    Item::Synonym(synonym) => {
                        self.extra_arity
                            .entry(synonym.name.clone())
                            .or_insert(synonym.params.len());
                    }
                    Item::Def(_)
                    | Item::Class(_)
                    | Item::Instance(_)
                    | Item::Place(_)
                    | Item::Probe(_) => {}
                }
            }
        }
        let result = self.import_with_extra(provider, import, known, noting);
        self.extra_arity = saved;
        result
    }

    fn import_with_extra(
        &mut self,
        _provider: &Module,
        import: &Import,
        known: &[KnownModule],
        noting: bool,
    ) -> Result<Vec<Diagnostic>, Diagnostic> {
        self.stash_known_synonyms(known);
        let none = HashSet::new();
        for known_module in known {
            for item in &known_module.module.items {
                if let Item::Data(data) = item {
                    // A type absent from `@` stays in its file. A public constructor
                    // is staged when that name is imported.
                    if !type_is_public(&known_module.module, &data.name) {
                        continue;
                    }
                    self.add_data(data, Some(&none), &known_module.origin, import.span)?;
                }
            }
        }
        // A superclass module is installed before the class that extends it.
        // Within one module, source order still applies.
        for module in dependency_order(known) {
            for item in &module.items {
                if let Item::Class(class) = item {
                    self.ensure_class(class)?;
                }
            }
        }
        self.hide_unlisted_types(known);
        let origin = known
            .first()
            .map(|known_module| known_module.origin.as_str())
            .unwrap_or("");
        let surface = surface_names(origin, known);
        let mut noted = Vec::new();
        if import.alias.is_none() {
            for imported in &import.names {
                if surface.iter().any(|have| have == &imported.remote) {
                    continue;
                }
                let error = if noting {
                    self.missing_name(import, imported, origin, known)
                } else {
                    self.import_missing(import, &imported.remote)
                };
                if !noting {
                    return Err(error);
                }
                noted.push(error);
            }
        }
        for (remote, local) in import.bindings(&surface) {
            if let Err(error) =
                self.export_surface_name(origin, &remote, &local, &remote, import, known)
            {
                let error = if noting {
                    self.pin_missing(error, import, &local, &remote, origin, known)
                } else {
                    error
                };
                if !noting {
                    return Err(error);
                }
                noted.push(error);
            }
        }
        Ok(noted)
    }

    /// Instances of `known`, after this module's classes exist.
    /// A `#` in an imported file can implement a class declared here.
    pub(crate) fn import_instances(&mut self, known: &[KnownModule]) -> Result<(), Diagnostic> {
        let saved = std::mem::take(&mut self.extra_arity);
        for known_module in known {
            for item in &known_module.module.items {
                match item {
                    Item::Data(data) => {
                        self.extra_arity
                            .entry(data.name.clone())
                            .or_insert(data.params.len());
                    }
                    Item::Synonym(synonym) => {
                        self.extra_arity
                            .entry(synonym.name.clone())
                            .or_insert(synonym.params.len());
                    }
                    Item::Def(_)
                    | Item::Class(_)
                    | Item::Instance(_)
                    | Item::Place(_)
                    | Item::Probe(_) => {}
                }
            }
        }
        let origin = known
            .first()
            .map(|known_module| known_module.origin.as_str())
            .unwrap_or("");
        let result = self.import_instance_surface(origin, known);
        self.extra_arity = saved;
        result
    }

    /// Arity of every type and synonym in this file, before imports.
    /// An imported class scheme can name one of them.
    fn stage_local_types(&mut self, module: &Module) -> Result<(), Diagnostic> {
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
        Ok(())
    }

    fn register_local_classes(&mut self, module: &Module) -> Result<(), Diagnostic> {
        for item in &module.items {
            if let Item::Class(class) = item {
                self.register_class(class)?;
            }
        }
        Ok(())
    }

    /// Bring one published name into scope. `name` is what `origin` publishes.
    /// `local` is the spelling in the module being checked. A provider that
    /// renamed the name on its own import is followed by that import's remote.
    fn export_surface_name(
        &mut self,
        origin: &str,
        name: &str,
        local: &str,
        asked: &str,
        import: &Import,
        known: &[KnownModule],
    ) -> Result<(), Diagnostic> {
        let Some(known_module) = known_at(known, origin) else {
            return Err(self.import_missing(import, asked));
        };
        let module = &known_module.module;
        if !name_on_surface(module, name) {
            return Err(self.import_missing(import, asked));
        }
        if module_has_public(module, name) {
            return self.export_imported(module, name, local, import, origin);
        }
        for (index, child) in module.imports.iter().enumerate() {
            let Some(dep) = known_module.deps.get(index) else {
                continue;
            };
            let Some(remote) = child.remote_of(name) else {
                continue;
            };
            return self.export_surface_name(dep, remote, local, asked, import, known);
        }
        Err(self.import_missing(import, asked))
    }

    fn import_missing(&self, import: &Import, name: &str) -> Diagnostic {
        self.error(
            import.span,
            Error::ImportNotExported {
                path: import.path.to_string(),
                name: name.to_string(),
            },
        )
    }

    /// The editor underlines the imported name and jumps to the `@` that lost it.
    fn missing_name(
        &self,
        import: &Import,
        imported: &ImportedName,
        origin: &str,
        known: &[KnownModule],
    ) -> Diagnostic {
        let error = self.error(
            imported.span,
            Error::ImportNotExported {
                path: import.path.to_string(),
                name: imported.remote.clone(),
            },
        );
        match self.export_break(origin, &imported.remote, &imported.remote, known) {
            Some(related) => error.relate(related),
            None => error,
        }
    }

    fn pin_missing(
        &self,
        mut error: Diagnostic,
        import: &Import,
        local: &str,
        remote: &str,
        origin: &str,
        known: &[KnownModule],
    ) -> Diagnostic {
        if let Some(name) = import.names.iter().find(|item| item.local == local) {
            error.span = name.span;
        }
        if error.code == "PL0091" {
            if let Some(related) = self.export_break(origin, remote, remote, known) {
                error.related = Some(related);
            }
        }
        error
    }

    /// The module whose `@` drops `name`. A re-export is followed to that module.
    fn export_break(
        &self,
        origin: &str,
        name: &str,
        asked: &str,
        known: &[KnownModule],
    ) -> Option<Related> {
        self.export_break_seen(origin, name, asked, known, &mut HashSet::new())
    }

    fn export_break_seen(
        &self,
        origin: &str,
        name: &str,
        asked: &str,
        known: &[KnownModule],
        seen: &mut HashSet<String>,
    ) -> Option<Related> {
        if !seen.insert(origin.to_string()) {
            return None;
        }
        let known_module = known_at(known, origin)?;
        let module = &known_module.module;
        let here = Related {
            path: known_module.origin.clone(),
            span: public_mark(module),
            message: format!("does not export {asked}"),
        };
        if !name_on_surface(module, name) || module_has_public(module, name) {
            return Some(here);
        }
        for (index, child) in module.imports.iter().enumerate() {
            let Some(dep) = known_module.deps.get(index) else {
                continue;
            };
            let Some(remote) = child.remote_of(name) else {
                continue;
            };
            if let Some(found) = self.export_break_seen(dep, remote, asked, known, seen) {
                return Some(found);
            }
        }
        Some(here)
    }

    /// A published scheme may name a type from the import closure. A type that
    /// this package kept off the `@` list is not one of those.
    fn hide_unlisted_types(&mut self, known: &[KnownModule]) {
        let mut published = HashSet::new();
        let mut hidden = HashSet::new();
        for known_module in known {
            for item in &known_module.module.items {
                let name = match item {
                    Item::Data(data) => data.name.clone(),
                    Item::Synonym(synonym) => synonym.name.clone(),
                    _ => continue,
                };
                if type_is_public(&known_module.module, &name) {
                    published.insert(name);
                } else {
                    hidden.insert(name);
                }
            }
        }
        for name in hidden {
            if !published.contains(&name) {
                self.extra_arity.remove(&name);
            }
        }
    }

    fn check_export_list(&mut self, module: &Module) -> Result<(), Diagnostic> {
        let Some(list) = module.exports.list() else {
            return Ok(());
        };
        let mut seen = HashSet::new();
        for item in &list.names {
            if !seen.insert(item.name.clone()) {
                return Err(self.error(item.span, Error::DuplicateDefinition(item.name.clone())));
            }
            if crate::surface::defines(module, &item.name) || self.imported_name(&item.name) {
                continue;
            }
            return Err(self.error(item.span, Error::PublicName(item.name.clone())));
        }
        Ok(())
    }

    fn imported_name(&self, name: &str) -> bool {
        if self.builtin_words.contains(name) || self.builtin_types.contains(name) {
            return false;
        }
        self.words.contains_key(name)
            || self.type_arity.contains_key(name)
            || self.visible_classes.contains(name)
    }

    fn export_imported(
        &mut self,
        provider: &Module,
        remote: &str,
        local: &str,
        import: &Import,
        origin: &str,
    ) -> Result<(), Diagnostic> {
        if local != remote {
            self.renamed.insert(local.to_string(), remote.to_string());
        }
        let mut found = false;
        if let Some(data) = find_data(provider, remote) {
            self.publish_type(data, local, import.span)?;
            found = true;
        }
        if let Some(synonym) = find_synonym(provider, remote) {
            self.publish_synonym(synonym, local, import.span)?;
            found = true;
        }
        if data_of_ctor(provider, remote).is_some() {
            self.export_ctors_named(provider, remote, local, import.span, origin)?;
            found = true;
        }
        if let Some(def) = find_def(provider, remote) {
            let mut def = def.clone();
            def.name = local.to_string();
            def.name_span = import.span;
            let saved = self.relax_visibility;
            self.relax_visibility = true;
            let registered = self.register_def(&def);
            self.relax_visibility = saved;
            registered?;
            found = true;
        }
        if let Some(place) = find_place(provider, remote) {
            let mut place = place.clone();
            place.name = local.to_string();
            place.name_span = import.span;
            place.body.clear();
            let saved = self.relax_visibility;
            self.relax_visibility = true;
            let registered = self.register_place(&place);
            self.relax_visibility = saved;
            registered?;
            found = true;
        }
        if find_class_item(provider, remote).is_some() {
            self.visible_classes.insert(local.to_string());
            found = true;
        }
        if self.export_imported_method(provider, remote, local, import.span)? {
            found = true;
        }
        if !found {
            return Err(self.error(
                import.span,
                Error::ImportNotExported {
                    path: import.path.to_string(),
                    name: remote.to_string(),
                },
            ));
        }
        Ok(())
    }

    fn publish_type(
        &mut self,
        data: &crate::ast::Data,
        local: &str,
        span: Span,
    ) -> Result<(), Diagnostic> {
        if self.builtin_types.contains(local) {
            return Err(self.error(span, Error::CannotRedefineBuiltin(local.to_string())));
        }
        if self.type_arity.contains_key(local) {
            return Err(self.error(span, Error::DuplicateDefinition(local.to_string())));
        }
        self.type_arity.insert(local.to_string(), data.params.len());
        Ok(())
    }

    fn publish_synonym(
        &mut self,
        synonym: &Synonym,
        local: &str,
        span: Span,
    ) -> Result<(), Diagnostic> {
        if self.builtin_types.contains(local) {
            return Err(self.error(span, Error::CannotRedefineBuiltin(local.to_string())));
        }
        if self.type_arity.contains_key(local) {
            return Err(self.error(span, Error::DuplicateDefinition(local.to_string())));
        }
        self.type_arity
            .insert(local.to_string(), synonym.params.len());
        self.synonyms
            .entry(local.to_string())
            .or_insert_with(|| SynBody::from(synonym, true));
        Ok(())
    }

    fn stash_known_synonyms(&mut self, known: &[KnownModule]) {
        for known_module in known {
            for item in &known_module.module.items {
                if let Item::Synonym(synonym) = item {
                    if !type_is_public(&known_module.module, &synonym.name) {
                        continue;
                    }
                    self.synonyms
                        .entry(synonym.name.clone())
                        .or_insert_with(|| SynBody::from(synonym, true));
                }
            }
        }
    }

    fn syn_in_scope(&self, name: &str) -> bool {
        self.synonyms.contains_key(name)
            && (self.type_arity.contains_key(name)
                || self.extra_arity.contains_key(name)
                || self.hidden_type_visible())
    }

    /// An imported synonym is expanded in its declaring module. A name written
    /// in this module still has to be imported.
    fn hidden_type_visible(&self) -> bool {
        self.expanding
            .iter()
            .any(|name| self.synonyms.get(name).is_some_and(|body| body.open))
    }

    /// Elaborate a saturated synonym. The caller has already checked the arity.
    fn expand_synonym(
        &mut self,
        name: &str,
        args: &[TyId],
        span: Span,
    ) -> Result<(TyId, KindId), Diagnostic> {
        if self.expanding.iter().any(|have| have == name) {
            return Err(self.error(span, Error::CyclicType(name.to_string())));
        }
        let body = self
            .synonyms
            .get(name)
            .cloned()
            .expect("synonym is in scope");
        self.expanding.push(name.to_string());
        let mut scope = Scope::new();
        for (param, arg) in body.params.iter().zip(args) {
            scope.tys.insert(param.clone(), *arg);
            if !self.ty_kind.contains_key(arg) {
                let kind = self.kind_type();
                self.ty_kind.insert(*arg, kind);
            }
        }
        let elaborated = self.elab_ty(&body.rhs, &mut scope, span);
        self.expanding.pop();
        let (body_ty, kind) = elaborated?;
        let alias = self.push_ty(TyNode::Alias {
            name: name.to_string(),
            args: args.to_vec(),
            body: body_ty,
        });
        Ok((alias, kind))
    }

    fn register_def(&mut self, def: &crate::ast::Def) -> Result<(), Diagnostic> {
        if self.builtin_words.contains(&def.name) {
            return Err(self.error(
                def.name_span,
                Error::CannotRedefineBuiltin(def.name.to_string()),
            ));
        }
        if self.words.contains_key(&def.name) {
            return Err(self.error(
                def.name_span,
                Error::DuplicateDefinition(def.name.to_string()),
            ));
        }
        let scheme = self.elaborate_scheme(&def.scheme, def.name_span)?;
        self.words.insert(def.name.clone(), scheme);
        Ok(())
    }

    /// The reader is `( -- Type )`: one shared implicit tail, the same shape as
    /// a parsed `( -- a )`. `=name` and `=>name` are terms, not words.
    /// The stored type is elaborated as written, so a free variable is PL0058.
    fn register_place(&mut self, place: &Place) -> Result<(), Diagnostic> {
        if self.builtin_words.contains(&place.name) {
            return Err(self.error(
                place.name_span,
                Error::CannotRedefineBuiltin(place.name.clone()),
            ));
        }
        if self.words.contains_key(&place.name) {
            return Err(self.error(
                place.name_span,
                Error::DuplicateDefinition(place.name.clone()),
            ));
        }
        let mut scope = Scope::new();
        let ty = self.elab_type(&place.ty, &mut scope, place.name_span)?;
        // A fresh Empty would be `. -- . a` and would not unify with a word's
        // implicit tail. One quantified tail is `( ..s -- ..s a )`.
        let tail = self.fresh_tail(&mut scope, "", true);
        let effect = self.implicit_effect(&mut scope);
        let output = self.stack_cons(tail, ty);
        self.words.insert(
            place.name.clone(),
            SemScheme {
                tys: scope.quantified_tys,
                tails: scope.quantified_tails,
                constraints: Vec::new(),
                input: tail,
                output,
                effect_vars: scope.quantified_effects,
                effect,
            },
        );
        self.places.insert(place.name.clone());
        Ok(())
    }

    /// A fresh copy of the stored type, the same way a read instantiates it.
    fn instantiate_place(
        &mut self,
        span: Span,
        name: &str,
    ) -> Result<(TyId, EffectId), Diagnostic> {
        if !self.places.contains(name) {
            return Err(self.error(span, Error::UndefinedPlace(name.to_string())));
        }
        let scheme = self.words.get(name).cloned().expect("a place has a reader");
        let (_, output, effect, _) = self.instantiate_scheme(&scheme, false);
        self.join_effect(effect, span)?;
        let Some((_, ty)) = self.top_slot(output) else {
            panic!("place {name} has no output");
        };
        Ok((ty, effect))
    }

    fn check_place_set(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
    ) -> Result<StackId, Diagnostic> {
        let (ty, effect) = self.instantiate_place(span, name)?;
        let (rest, got) = self.pop_slot(stack, span)?;
        self.unify_ty(got, ty)
            .map_err(|message| self.error(span, message))?;
        self.pending_here = Some((stack, rest, effect));
        Ok(rest)
    }

    /// Value under the quotation. The quotation runs on the stack under that
    /// value, and its outputs are the result. The value is not restored.
    fn check_place_bind(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
    ) -> Result<StackId, Diagnostic> {
        let (place_ty, place_effect) = self.instantiate_place(span, name)?;
        let (below, func) = self.pop_slot(stack, span)?;
        let (rest, value) = self.pop_slot(below, span)?;
        self.unify_ty(value, place_ty)
            .map_err(|message| self.error(span, message))?;
        let func = self.expose(func);
        if !matches!(
            self.tys[func.0 as usize],
            TyNode::Var | TyNode::Fun { .. }
        ) {
            return Err(self.error(
                span,
                Error::TypeMismatch {
                    expected: "a quotation".to_string(),
                    found: self.show_ty(func),
                },
            ));
        }
        let output = self.stack_var();
        let effect = self.effect_var();
        let expected = self.ty_fun(rest, output, effect);
        self.unify_ty(func, expected)
            .map_err(|message| self.error(span, message))?;
        self.settle_ready_fields()?;
        self.settle_deferred_quotes()?;
        self.settle_ready_fields()?;
        self.join_effect(effect, span)?;
        let _ = place_effect;
        self.pending_here = Some((stack, output, effect));
        Ok(output)
    }

    fn reject_unready_place(
        &self,
        place: &Place,
        unready: &HashSet<String>,
        graph: &HashMap<String, BTreeSet<String>>,
    ) -> Result<(), Diagnostic> {
        if let Some((span, name)) = unready_mention(&place.body, unready, graph) {
            return Err(self.error(span, Error::PlaceNotReady(name)));
        }
        Ok(())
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

    /// Infer a quotation literal eagerly on a fresh tail to produce its
    /// principal row-polymorphic stack-effect type.
    ///
    /// When a quotation is self-referential (`[ dup call ]`, `[ dup2 call ]`) or
    /// uses an unknown higher-rank stack slot both polymorphically and
    /// monomorphically (`[ swapd [ call ] keep swapd test ]`), rolls back and
    /// defers checking until its consumer shapes the input stack.
    fn check_quote(
        &mut self,
        span: Span,
        terms: &[Term],
        outer_stack: StackId,
    ) -> Result<TyId, Diagnostic> {
        let trail_mark = self.trail.len();
        let saved_recording = self.recording;
        let saved_skolem_fail = self.saw_quote_skolem_fail;
        let saved_sites_len = self.sites.len();
        let saved_deferred_len = self.deferred.len();
        let saved_deferred_fields = self.deferred_fields.clone();
        let saved_dq_len = self.deferred_quotes.len();
        let saved_dq_checked: Vec<bool> = self.deferred_quotes.iter().map(|q| q.checked).collect();
        let saved_pending_arity = self.pending_arity.clone();
        let saved_bind_tys_len = self.bind_tys.len();
        let saved_quote_arities = self.quote_arities.clone();
        let saved_instantiated_quotes = self.instantiated_quotes.clone();
        let saved_stacks_len = self.stacks.len();

        self.recording = true;
        self.saw_quote_skolem_fail = false;

        let start = self.stack_var();
        let effect = self.effect_var();
        let saved_ambient = self.ambient.replace(effect);
        let arity_start = self.pending_arity.len();
        self.enclosing_stacks.push(outer_stack);
        self.enclosing_stacks.push(start);
        self.locals.push(HashMap::new());
        let checked = self.check_terms(terms, start);
        self.locals.pop();
        self.enclosing_stacks.pop();
        self.enclosing_stacks.pop();
        self.ambient = saved_ambient;

        let saw_skolem = self.saw_quote_skolem_fail;
        let has_unsettled_inner = self.deferred_quotes[saved_dq_len..]
            .iter()
            .any(|q| !q.checked);

        let should_defer = match &checked {
            Ok(_) => has_unsettled_inner,
            Err(diag) => diag.code == Error::OccursCheck.code() || saw_skolem,
        };

        if should_defer {
            self.undo(trail_mark);
            self.recording = saved_recording;
            self.saw_quote_skolem_fail = saved_skolem_fail;
            self.sites.truncate(saved_sites_len);
            self.deferred.truncate(saved_deferred_len);
            self.deferred_fields = saved_deferred_fields;
            self.deferred_quotes.truncate(saved_dq_len);
            for (i, flag) in saved_dq_checked.into_iter().enumerate() {
                self.deferred_quotes[i].checked = flag;
            }
            self.pending_arity = saved_pending_arity;
            self.bind_tys.truncate(saved_bind_tys_len);
            self.quote_arities = saved_quote_arities;
            self.instantiated_quotes = saved_instantiated_quotes;
            self.refinements.retain(|k, _| (*k as usize) < saved_stacks_len);

            let input = self.stack_var();
            let output = self.stack_var();
            let effect = self.effect_var();
            let fun = self.ty_fun(input, output, effect);
            if self.recording_sites {
                self.deferred_quotes.push(DeferredQuote {
                    span,
                    terms: terms.to_vec(),
                    input,
                    output,
                    effect,
                    locals: self.locals.clone(),
                    checked: false,
                });
            }
            return Ok(fun);
        }

        if !saved_recording {
            self.trail.truncate(trail_mark);
        }
        self.recording = saved_recording;
        self.saw_quote_skolem_fail = saved_skolem_fail || saw_skolem;

        let end = checked?;
        let quant = self.free_quote_tails(start, end, outer_stack);
        let fun = self.ty_fun_quant(quant.clone(), start, end, effect);
        if self.recording_sites && !quant.is_empty() && self.pending_arity.len() > arity_start {
            let mut owned = Vec::new();
            for index in arity_start..self.pending_arity.len() {
                if self.pending_arity[index].owner.is_none() {
                    let entry_fun = self.pending_arity[index].fun;
                    let entry_span = self.pending_arity[index].span;
                    if self.ty_mentions_any_stack(entry_fun, &quant) {
                        self.pending_arity[index].owner = Some(fun);
                        owned.push((entry_fun, entry_span));
                    }
                }
            }
            if !owned.is_empty() {
                self.quote_arities.insert(fun, owned);
            }
        }
        Ok(fun)
    }

    fn try_check_deferred_quote(
        &mut self,
        index: usize,
        allow_redefer: bool,
    ) -> Result<bool, Diagnostic> {
        let dq = self.deferred_quotes[index].clone();
        let trail_mark = self.trail.len();
        let saved_recording = self.recording;
        let saved_skolem_fail = self.saw_quote_skolem_fail;
        let saved_sites_len = self.sites.len();
        let saved_deferred_len = self.deferred.len();
        let saved_deferred_fields = self.deferred_fields.clone();
        let saved_dq_len = self.deferred_quotes.len();
        let saved_dq_checked: Vec<bool> = self.deferred_quotes.iter().map(|q| q.checked).collect();
        let saved_pending_arity = self.pending_arity.clone();
        let saved_bind_tys_len = self.bind_tys.len();
        let saved_quote_arities = self.quote_arities.clone();
        let saved_instantiated_quotes = self.instantiated_quotes.clone();
        let saved_stacks_len = self.stacks.len();
        let saved_ambient = self.ambient.replace(dq.effect);
        let saved_locals = std::mem::replace(&mut self.locals, dq.locals);

        self.recording = true;
        self.saw_quote_skolem_fail = false;
        self.deferred_quotes[index].checked = true;
        self.locals.push(HashMap::new());
        let checked = self.check_terms(&dq.terms, dq.input).and_then(|got| {
            self.unify_stack(got, dq.output)
                .map_err(|message| self.error(dq.span, message))
        });
        self.locals.pop();
        self.locals = saved_locals;
        self.ambient = saved_ambient;

        let saw_skolem = self.saw_quote_skolem_fail;
        let has_unsettled_inner = self.deferred_quotes[saved_dq_len..]
            .iter()
            .any(|q| !q.checked);

        let should_rollback = match &checked {
            Ok(()) => allow_redefer && has_unsettled_inner,
            Err(diag) => {
                allow_redefer && (diag.code == Error::OccursCheck.code() || saw_skolem)
            }
        };

        if should_rollback {
            self.undo(trail_mark);
            self.recording = saved_recording;
            self.saw_quote_skolem_fail = saved_skolem_fail;
            self.sites.truncate(saved_sites_len);
            self.deferred.truncate(saved_deferred_len);
            self.deferred_fields = saved_deferred_fields;
            self.deferred_quotes.truncate(saved_dq_len);
            for (i, flag) in saved_dq_checked.into_iter().enumerate() {
                self.deferred_quotes[i].checked = flag;
            }
            self.pending_arity = saved_pending_arity;
            self.bind_tys.truncate(saved_bind_tys_len);
            self.quote_arities = saved_quote_arities;
            self.instantiated_quotes = saved_instantiated_quotes;
            self.refinements.retain(|k, _| (*k as usize) < saved_stacks_len);
            return Ok(false);
        }

        if !saved_recording {
            self.trail.truncate(trail_mark);
        }
        self.recording = saved_recording;
        self.saw_quote_skolem_fail = saved_skolem_fail || saw_skolem;
        checked?;
        Ok(true)
    }

    pub(super) fn settle_deferred_quotes(&mut self) -> Result<(), Diagnostic> {
        loop {
            let mut progressed = false;
            let len = self.deferred_quotes.len();
            for index in 0..len {
                if self.deferred_quotes[index].checked {
                    continue;
                }
                let input = self.find_stack(self.deferred_quotes[index].input);
                if matches!(
                    self.stacks[input.0 as usize],
                    StackNode::Var | StackNode::Template
                ) {
                    continue;
                }
                if self.try_check_deferred_quote(index, true)? {
                    progressed = true;
                }
            }
            if !progressed {
                return Ok(());
            }
        }
    }

    pub(super) fn finish_deferred_quotes(&mut self) -> Result<(), Diagnostic> {
        self.settle_deferred_quotes()?;
        loop {
            let Some(index) = self.deferred_quotes.iter().position(|dq| !dq.checked) else {
                return Ok(());
            };
            self.try_check_deferred_quote(index, false)?;
            self.settle_deferred_quotes()?;
        }
    }

    /// Infer a quotation's polymorphic type without emitting hover sites or
    /// typeclass/arity obligations (used during lowering).
    pub(super) fn infer_quote_ty(
        &mut self,
        span: Span,
        terms: &[Term],
        outer_stack: StackId,
    ) -> Result<TyId, Diagnostic> {
        let saved_sites = self.recording_sites;
        let saved_deferred_len = self.deferred.len();
        let saved_dq_len = self.deferred_quotes.len();
        self.recording_sites = false;
        let result = self.check_quote(span, terms, outer_stack);
        self.deferred.truncate(saved_deferred_len);
        self.deferred_quotes.truncate(saved_dq_len);
        self.recording_sites = saved_sites;
        result
    }

    /// Free `StackNode::Var`s in `(start, end)` that are not referenced by the
    /// enclosing environment (`outer_stack`, `locals`, `enclosing_stacks`).
    fn free_quote_tails(
        &self,
        start: StackId,
        end: StackId,
        outer_stack: StackId,
    ) -> Vec<StackId> {
        let mut env = HashSet::new();
        let mut seen = Seen::default();
        self.collect_free_stack_vars_stack(outer_stack, &mut seen, &mut env);
        for stack in &self.enclosing_stacks {
            self.collect_free_stack_vars_stack(*stack, &mut seen, &mut env);
        }
        for frame in &self.locals {
            for scheme in frame.values() {
                self.collect_free_stack_vars_stack(scheme.input, &mut seen, &mut env);
                self.collect_free_stack_vars_stack(scheme.output, &mut seen, &mut env);
            }
        }
        let mut found = Vec::new();
        let mut qseen = Seen::default();
        self.collect_free_stack_vars_stack_ordered(start, &mut qseen, &mut found);
        self.collect_free_stack_vars_stack_ordered(end, &mut qseen, &mut found);
        found.into_iter().filter(|id| !env.contains(id)).collect()
    }

    fn collect_free_stack_vars_stack(
        &self,
        stack: StackId,
        seen: &mut Seen,
        out: &mut HashSet<StackId>,
    ) {
        let stack = self.find_stack(stack);
        if !seen.stack.insert(stack) {
            return;
        }
        match self.stacks[stack.0 as usize].clone() {
            StackNode::Var => {
                out.insert(stack);
            }
            StackNode::Cons(rest, ty) => {
                self.collect_free_stack_vars_stack(rest, seen, out);
                self.collect_free_stack_vars_ty(ty, seen, out);
            }
            StackNode::Link(next) => self.collect_free_stack_vars_stack(next, seen, out),
            StackNode::Empty | StackNode::Template | StackNode::Rigid { .. } => {}
        }
    }

    fn collect_free_stack_vars_ty(
        &self,
        ty: TyId,
        seen: &mut Seen,
        out: &mut HashSet<StackId>,
    ) {
        let ty = self.find_ty(ty);
        if !seen.ty.insert(ty) {
            return;
        }
        match self.tys[ty.0 as usize].clone() {
            TyNode::Ctor(_, args) => {
                for arg in args {
                    self.collect_free_stack_vars_ty(arg, seen, out);
                }
            }
            TyNode::App(head, args) => {
                self.collect_free_stack_vars_ty(head, seen, out);
                for arg in args {
                    self.collect_free_stack_vars_ty(arg, seen, out);
                }
            }
            TyNode::Fun {
                quant,
                input,
                output,
                ..
            } => {
                let bound: HashSet<StackId> = quant.into_iter().map(|s| self.find_stack(s)).collect();
                let mut inner = HashSet::new();
                let mut inner_seen = Seen::default();
                self.collect_free_stack_vars_stack(input, &mut inner_seen, &mut inner);
                self.collect_free_stack_vars_stack(output, &mut inner_seen, &mut inner);
                for id in inner {
                    if !bound.contains(&id) {
                        out.insert(id);
                    }
                }
            }
            TyNode::Alias { args, body, .. } => {
                for arg in args {
                    self.collect_free_stack_vars_ty(arg, seen, out);
                }
                self.collect_free_stack_vars_ty(body, seen, out);
            }
            TyNode::Link(next) => self.collect_free_stack_vars_ty(next, seen, out),
            TyNode::Var | TyNode::Rigid(_) | TyNode::Template => {}
        }
    }

    fn collect_free_stack_vars_stack_ordered(
        &self,
        stack: StackId,
        seen: &mut Seen,
        out: &mut Vec<StackId>,
    ) {
        let stack = self.find_stack(stack);
        if !seen.stack.insert(stack) {
            return;
        }
        match self.stacks[stack.0 as usize].clone() {
            StackNode::Var => {
                if !out.contains(&stack) {
                    out.push(stack);
                }
            }
            StackNode::Cons(rest, ty) => {
                self.collect_free_stack_vars_stack_ordered(rest, seen, out);
                self.collect_free_stack_vars_ty_ordered(ty, seen, out);
            }
            StackNode::Link(next) => self.collect_free_stack_vars_stack_ordered(next, seen, out),
            StackNode::Empty | StackNode::Template | StackNode::Rigid { .. } => {}
        }
    }

    fn collect_free_stack_vars_ty_ordered(
        &self,
        ty: TyId,
        seen: &mut Seen,
        out: &mut Vec<StackId>,
    ) {
        let ty = self.find_ty(ty);
        if !seen.ty.insert(ty) {
            return;
        }
        match self.tys[ty.0 as usize].clone() {
            TyNode::Ctor(_, args) => {
                for arg in args {
                    self.collect_free_stack_vars_ty_ordered(arg, seen, out);
                }
            }
            TyNode::App(head, args) => {
                self.collect_free_stack_vars_ty_ordered(head, seen, out);
                for arg in args {
                    self.collect_free_stack_vars_ty_ordered(arg, seen, out);
                }
            }
            TyNode::Fun {
                quant,
                input,
                output,
                ..
            } => {
                let bound: HashSet<StackId> = quant.into_iter().map(|s| self.find_stack(s)).collect();
                let mut inner = Vec::new();
                let mut inner_seen = Seen::default();
                self.collect_free_stack_vars_stack_ordered(input, &mut inner_seen, &mut inner);
                self.collect_free_stack_vars_stack_ordered(output, &mut inner_seen, &mut inner);
                for id in inner {
                    if !bound.contains(&id) && !out.contains(&id) {
                        out.push(id);
                    }
                }
            }
            TyNode::Alias { args, body, .. } => {
                for arg in args {
                    self.collect_free_stack_vars_ty_ordered(arg, seen, out);
                }
                self.collect_free_stack_vars_ty_ordered(body, seen, out);
            }
            TyNode::Link(next) => self.collect_free_stack_vars_ty_ordered(next, seen, out),
            TyNode::Var | TyNode::Rigid(_) | TyNode::Template => {}
        }
    }

    fn ty_mentions_any_stack(&self, ty: TyId, targets: &[StackId]) -> bool {
        let mut vars = HashSet::new();
        self.collect_free_stack_vars_ty(ty, &mut Seen::default(), &mut vars);
        targets
            .iter()
            .any(|target| vars.contains(&self.find_stack(*target)))
    }

    /// Generalize any newly returned `Fun` slots whose stack tail variables do
    /// not escape into the rest of the stack or enclosing scope (e.g. `cons`).
    pub(super) fn generalize_output_funs(
        &mut self,
        output: StackId,
        own_count: usize,
        arity_start: usize,
    ) {
        if own_count == 0 {
            return;
        }
        let mut cells = Vec::with_capacity(own_count);
        let mut current = self.find_stack(output);
        for _ in 0..own_count {
            match self.stacks[current.0 as usize].clone() {
                StackNode::Cons(rest, ty) => {
                    cells.push((current, rest, ty));
                    current = self.find_stack(rest);
                }
                _ => break,
            }
        }
        let below = current;
        for (cell_id, rest, ty) in cells {
            let exposed = self.expose(ty);
            let TyNode::Fun {
                quant,
                strict,
                input,
                output: fun_out,
                effect,
            } = self.tys[exposed.0 as usize].clone()
            else {
                continue;
            };
            let mut env = HashSet::new();
            let mut seen = Seen::default();
            self.collect_free_stack_vars_stack(below, &mut seen, &mut env);
            for stack in &self.enclosing_stacks {
                self.collect_free_stack_vars_stack(*stack, &mut seen, &mut env);
            }
            for frame in &self.locals {
                for scheme in frame.values() {
                    self.collect_free_stack_vars_stack(scheme.input, &mut seen, &mut env);
                    self.collect_free_stack_vars_stack(scheme.output, &mut seen, &mut env);
                }
            }
            let bound: HashSet<StackId> = quant.iter().map(|s| self.find_stack(*s)).collect();
            let mut found = Vec::new();
            let mut fseen = Seen::default();
            self.collect_free_stack_vars_stack_ordered(input, &mut fseen, &mut found);
            self.collect_free_stack_vars_stack_ordered(fun_out, &mut fseen, &mut found);
            let extra: Vec<StackId> = found
                .into_iter()
                .filter(|id| !bound.contains(id) && !env.contains(id))
                .collect();
            if extra.is_empty() {
                continue;
            }
            let mut new_quant = quant;
            new_quant.extend(extra.iter().copied());
            let gen_fun = self.ty_fun_strict(new_quant.clone(), strict, input, fun_out, effect);
            if self.recording {
                self.trail.push(Edit::Stack(
                    cell_id.0,
                    self.stacks[cell_id.0 as usize].clone(),
                ));
            }
            self.stacks[cell_id.0 as usize] = StackNode::Cons(rest, gen_fun);
            if self.recording_sites && self.pending_arity.len() > arity_start {
                let mut owned = Vec::new();
                for index in arity_start..self.pending_arity.len() {
                    if self.pending_arity[index].owner.is_none() {
                        let entry_fun = self.pending_arity[index].fun;
                        let entry_span = self.pending_arity[index].span;
                        if self.ty_mentions_any_stack(entry_fun, &new_quant) {
                            self.pending_arity[index].owner = Some(gen_fun);
                            owned.push((entry_fun, entry_span));
                        }
                    }
                }
                if !owned.is_empty() {
                    self.quote_arities.insert(gen_fun, owned);
                }
            }
        }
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

    /// Split a stack into its canonical bottom tail and cons items (bottom to top),
    /// following all union-find links.
    pub(super) fn split_stack(&self, stack: StackId) -> (StackId, Vec<TyId>) {
        let mut items = Vec::new();
        let mut current = self.find_stack(stack);
        loop {
            match &self.stacks[current.0 as usize] {
                StackNode::Cons(rest, ty) => {
                    items.push(*ty);
                    current = self.find_stack(*rest);
                }
                _ => {
                    items.reverse();
                    return (current, items);
                }
            }
        }
    }

    /// Canonical `(in_tail, in_items, out_tail, out_items)` of a function type.
    pub(super) fn fun_parts(&self, ty: TyId) -> Option<(StackId, Vec<TyId>, StackId, Vec<TyId>)> {
        let ty = self.expose(ty);
        let TyNode::Fun { input, output, .. } = self.tys[ty.0 as usize].clone() else {
            return None;
        };
        let (in_tail, in_items) = self.split_stack(input);
        let (out_tail, out_items) = self.split_stack(output);
        Some((in_tail, in_items, out_tail, out_items))
    }

    /// `call` needs a finite prefix whose elements are solved types.
    /// A function of two distinct tails has unknown arity.
    fn quotation_ready(&self, ty: TyId) -> bool {
        let Some(items) = self.fun_input_items(ty) else {
            return false;
        };
        items.iter().all(|item| self.solved(*item))
    }

    fn fun_input_items(&self, ty: TyId) -> Option<Vec<TyId>> {
        let (in_tail, in_items, out_tail, _) = self.fun_parts(ty)?;
        if in_tail != out_tail {
            return None;
        }
        Some(in_items)
    }

    fn finish_arity(&mut self) -> Result<(), Diagnostic> {
        let pending = std::mem::take(&mut self.pending_arity);
        for entry in pending {
            if let Some(owner) = entry.owner {
                if self.instantiated_quotes.contains(&owner) {
                    continue;
                }
            }
            if !self.quotation_ready(entry.fun) {
                return Err(self.error(entry.span, Error::QuotationArityUnknown));
            }
        }
        Ok(())
    }

    /// Remember quotation arities that the signature fixed, so lowering can
    /// `call` them without a wrapper word.
    fn harvest_bind_arity(&mut self) {
        let bound = std::mem::take(&mut self.bind_tys);
        for (span, name, ty) in bound {
            if let Some(arity) = self.fun_arity(ty) {
                self.bind_arity.insert((span, name), arity);
            }
        }
    }

    fn solved(&self, ty: TyId) -> bool {
        !matches!(
            &self.tys[self.expose(ty).0 as usize],
            TyNode::Var | TyNode::Template
        )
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

    /// `name>>` reads one field. A narrowed value reads that constructor.
    /// A field on every constructor, with one type, needs no match.
    /// When the base type is still an open variable (e.g. inside a quotation),
    /// the lookup is deferred until unification resolves the nominal type.
    fn project_field(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
    ) -> Result<StackId, Diagnostic> {
        let ctor = self.refinement_of(stack);
        let (rest, base_ty) = self.pop_slot(stack, span)?;
        let exposed = self.expose(base_ty);
        let field_ty = if matches!(self.tys[exposed.0 as usize], TyNode::Var | TyNode::Template) {
            let field_ty = self.ty_var();
            self.deferred_fields.push(DeferredField {
                span,
                base: base_ty,
                name: name.to_string(),
                field: field_ty,
                ctor,
            });
            field_ty
        } else {
            let Some(field_ty) = self.product_field(base_ty, name, span, ctor.as_deref())? else {
                return Err(self.error(span, Error::ExpectedDataType(self.show_ty(base_ty))));
            };
            field_ty
        };
        let output = self.stack_cons(rest, field_ty);
        let effect = match self.ambient {
            Some(effect) => effect,
            None => self.effect_var(),
        };
        self.pending_here = Some((stack, output, effect));
        Ok(output)
    }

    /// Resolve any deferred field constraints whose base type is already known,
    /// leaving still-open variables queued until later unification.
    pub(super) fn settle_ready_fields(&mut self) -> Result<(), Diagnostic> {
        loop {
            let pending = std::mem::take(&mut self.deferred_fields);
            let mut rest = Vec::new();
            let mut progressed = false;
            for item in pending {
                let exposed = self.expose(item.base);
                if matches!(self.tys[exposed.0 as usize], TyNode::Var | TyNode::Template) {
                    rest.push(item);
                    continue;
                }
                let Some(field_ty) = self.product_field(
                    item.base,
                    &item.name,
                    item.span,
                    item.ctor.as_deref(),
                )?
                else {
                    return Err(self.error(
                        item.span,
                        Error::ExpectedDataType(self.show_ty(item.base)),
                    ));
                };
                self.unify_ty(item.field, field_ty)
                    .map_err(|message| self.error(item.span, message))?;
                progressed = true;
            }
            self.deferred_fields = rest;
            if !progressed {
                return Ok(());
            }
        }
    }

    pub(super) fn finish_deferred_fields(&mut self) -> Result<(), Diagnostic> {
        self.settle_ready_fields()?;
        let remaining = std::mem::take(&mut self.deferred_fields);
        if let Some(first) = remaining.into_iter().next() {
            return Err(self.error(
                first.span,
                Error::ExpectedDataType(self.show_ty(first.base)),
            ));
        }
        Ok(())
    }

    /// Field `name`, or `None` when `ty` is not a data type.
    /// `ctor` reads that constructor only. Without it, the field must be on
    /// every constructor with one type.
    fn product_field(
        &mut self,
        ty: TyId,
        name: &str,
        span: Span,
        ctor: Option<&str>,
    ) -> Result<Option<TyId>, Diagnostic> {
        let ty = self.expose(ty);
        let TyNode::Ctor(data_name, args) = self.tys[ty.0 as usize].clone() else {
            return Ok(None);
        };
        let Some(data) = self.datas.get(&data_name).cloned() else {
            return Ok(None);
        };
        if args.len() != data.params.len() {
            return Err(self.error(span, Error::ExpectedDataType(self.show_ty(ty))));
        }
        if let Some(ctor_name) = ctor {
            if let Some(ctor) = data.ctors.iter().find(|item| item.name == ctor_name) {
                if self.constructor_open(&data_name, &ctor.name).is_err() {
                    return Err(self.error(span, Error::FieldsPrivate(data_name)));
                }
                let Some(index) = ctor
                    .names
                    .iter()
                    .position(|field| field.as_deref() == Some(name))
                else {
                    return Err(self.error(
                        span,
                        Error::NoSuchField {
                            type_name: ctor.name.clone(),
                            name: name.to_string(),
                        },
                    ));
                };
                let fields = self.instantiate_fields(&data.params, &args, &ctor.fields);
                return Ok(Some(fields[index]));
            }
        }
        if data.ctors.len() == 1 {
            let ctor = &data.ctors[0];
            if self.constructor_open(&data_name, &ctor.name).is_err() {
                return Err(self.error(span, Error::FieldsPrivate(data_name)));
            }
            let Some(index) = ctor
                .names
                .iter()
                .position(|field| field.as_deref() == Some(name))
            else {
                return Err(self.error(
                    span,
                    Error::NoSuchField {
                        type_name: data_name,
                        name: name.to_string(),
                    },
                ));
            };
            let fields = self.instantiate_fields(&data.params, &args, &ctor.fields);
            return Ok(Some(fields[index]));
        }
        if data.ctors.is_empty() {
            return Err(self.error(span, Error::FieldOfSeveralConstructors(name.to_string())));
        }
        let mut shared = None;
        for ctor in &data.ctors {
            if self.constructor_open(&data_name, &ctor.name).is_err() {
                return Err(self.error(span, Error::FieldsPrivate(data_name)));
            }
            let Some(index) = ctor
                .names
                .iter()
                .position(|field| field.as_deref() == Some(name))
            else {
                return Err(self.error(span, Error::FieldOfSeveralConstructors(name.to_string())));
            };
            let fields = self.instantiate_fields(&data.params, &args, &ctor.fields);
            let field = fields[index];
            if let Some(previous) = shared {
                if !self.congruent_ty(previous, field) {
                    return Err(
                        self.error(span, Error::FieldOfSeveralConstructors(name.to_string()))
                    );
                }
            } else {
                shared = Some(field);
            }
        }
        Ok(shared)
    }

    /// `>>name` replaces one field. The value is above the base. The result is a new value.
    fn set_field(&mut self, span: Span, name: &str, stack: StackId) -> Result<StackId, Diagnostic> {
        let (under, value_ty) = self.pop_slot(stack, span)?;
        let ctor = self.refinement_of(under);
        let (rest, base_ty) = self.pop_slot(under, span)?;
        let exposed = self.expose(base_ty);
        if matches!(self.tys[exposed.0 as usize], TyNode::Var | TyNode::Template) {
            self.deferred_fields.push(DeferredField {
                span,
                base: base_ty,
                name: name.to_string(),
                field: value_ty,
                ctor: ctor.clone(),
            });
        } else {
            let Some(field_ty) = self.product_field(base_ty, name, span, ctor.as_deref())? else {
                return Err(self.error(span, Error::ExpectedDataType(self.show_ty(base_ty))));
            };
            self.unify_ty(value_ty, field_ty)
                .map_err(|message| self.error(span, message))?;
        }
        let output = self.stack_cons(rest, base_ty);
        if let Some(ctor) = ctor {
            self.note_refine(output, &ctor);
        }
        let effect = match self.ambient {
            Some(effect) => effect,
            None => self.effect_var(),
        };
        self.pending_here = Some((stack, output, effect));
        Ok(output)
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
    fn stack_spine(&self, stack: StackId) -> Vec<(StackId, TyId)> {
        let mut items = Vec::new();
        let mut current = self.find_stack(stack);
        loop {
            match self.stacks[current.0 as usize] {
                StackNode::Cons(rest, ty) => {
                    items.push((current, ty));
                    current = self.find_stack(rest);
                }
                _ => break,
            }
        }
        items.reverse();
        items
    }

    fn shared_spine(before: &[(StackId, TyId)], after: &[(StackId, TyId)]) -> usize {
        let mut shared = 0;
        while shared < before.len() && shared < after.len() && before[shared].0 == after[shared].0 {
            shared += 1;
        }
        shared
    }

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

    fn instantiate_scheme(
        &mut self,
        scheme: &SemScheme,
        skolemize: bool,
    ) -> (StackId, StackId, EffectId, Vec<SemConstraint>) {
        let (in_pol, out_pol) = if skolemize {
            (Polarity::Neg, Polarity::Pos)
        } else {
            (Polarity::Pos, Polarity::Neg)
        };
        self.instantiate_scheme_pol(scheme, skolemize, in_pol, out_pol)
    }

    pub(super) fn instantiate_scheme_neutral(
        &mut self,
        scheme: &SemScheme,
    ) -> (StackId, StackId, EffectId, Vec<SemConstraint>) {
        self.instantiate_scheme_pol(scheme, false, Polarity::Neutral, Polarity::Neutral)
    }

    fn instantiate_scheme_pol(
        &mut self,
        scheme: &SemScheme,
        skolemize: bool,
        in_pol: Polarity,
        out_pol: Polarity,
    ) -> (StackId, StackId, EffectId, Vec<SemConstraint>) {
        let mut subst = Subst::default();
        for (name, id) in &scheme.tys {
            let fresh = if skolemize {
                self.ty_rigid(name)
            } else {
                self.ty_var()
            };
            if let Some(kind) = self.ty_kind.get(id).copied() {
                self.ty_kind.insert(fresh, kind);
            }
            subst.ty.insert(*id, fresh);
        }
        for tail in &scheme.tails {
            let fresh = if skolemize && tail.skolem {
                self.stack_rigid(&tail.name)
            } else {
                self.stack_var()
            };
            subst.stack.insert(tail.id, fresh);
        }
        let mut guarded = Vec::new();
        for effect in &scheme.effect_vars {
            let fresh = if skolemize && effect.skolem {
                self.effect_rigid(&effect.name)
            } else {
                self.effect_var()
            };
            if skolemize && !effect.skolem {
                guarded.push(fresh);
            }
            subst.effect.insert(effect.id, fresh);
        }
        if skolemize {
            self.guarded = guarded;
        }
        let input = self.copy_stack_pol(scheme.input, &subst, &mut Memo::default(), in_pol);
        let output = self.copy_stack_pol(scheme.output, &subst, &mut Memo::default(), out_pol);
        let effect = self.copy_effect(scheme.effect, &subst, &mut Memo::default());
        let mut c_memo = Memo::default();
        let constraints = scheme
            .constraints
            .iter()
            .map(|constraint| SemConstraint {
                class_name: constraint.class_name.clone(),
                args: constraint
                    .args
                    .iter()
                    .map(|arg| self.copy_ty(*arg, &subst, &mut c_memo))
                    .collect(),
            })
            .collect();
        (input, output, effect, constraints)
    }

    fn copy_ty(&mut self, id: TyId, subst: &Subst, memo: &mut Memo) -> TyId {
        self.copy_ty_pol(id, subst, memo, Polarity::Neutral)
    }

    fn copy_ty_pol(&mut self, id: TyId, subst: &Subst, memo: &mut Memo, pol: Polarity) -> TyId {
        let id = self.find_ty(id);
        if let Some(replaced) = subst.ty.get(&id) {
            return *replaced;
        }
        if let Some(copied) = memo.ty.get(&id) {
            return *copied;
        }
        match self.tys[id.0 as usize].clone() {
            TyNode::Template => {
                let fresh = self.ty_var();
                memo.ty.insert(id, fresh);
                fresh
            }
            TyNode::Var | TyNode::Rigid(_) => id,
            TyNode::Link(next) => self.copy_ty_pol(next, subst, memo, pol),
            TyNode::Ctor(name, args) => {
                let fresh = self.ty_var();
                memo.ty.insert(id, fresh);
                let args = args
                    .into_iter()
                    .map(|arg| self.copy_ty_pol(arg, subst, memo, pol))
                    .collect();
                self.tys[fresh.0 as usize] = TyNode::Ctor(name, args);
                fresh
            }
            TyNode::App(head, args) => {
                let fresh = self.ty_var();
                memo.ty.insert(id, fresh);
                let mut copied = self.copy_ty_pol(head, subst, memo, pol);
                for arg in args {
                    let arg = self.copy_ty_pol(arg, subst, memo, pol);
                    copied = self.type_app(copied, arg);
                }
                self.tys[fresh.0 as usize] = TyNode::Link(copied);
                fresh
            }
            TyNode::Fun {
                quant,
                strict,
                input,
                output,
                effect,
            } => {
                let fresh = self.ty_var();
                memo.ty.insert(id, fresh);
                let mut inner_subst = subst.clone();
                let mut new_quant = Vec::with_capacity(quant.len());
                for q in &quant {
                    let q_root = self.find_stack(*q);
                    let var = self.stack_var();
                    inner_subst.stack.insert(q_root, var);
                    new_quant.push(var);
                }
                let mut in_memo = Memo::default();
                let mut out_memo = Memo::default();
                let input = self.copy_stack_pol(input, &inner_subst, &mut in_memo, pol.flip());
                let output = self.copy_stack_pol(output, &inner_subst, &mut out_memo, pol);
                let effect = self.copy_effect(effect, &inner_subst, &mut out_memo);
                let new_strict = match pol {
                    Polarity::Pos => !new_quant.is_empty(),
                    Polarity::Neg => false,
                    Polarity::Neutral => strict,
                };
                self.tys[fresh.0 as usize] = TyNode::Fun {
                    quant: new_quant,
                    strict: new_strict,
                    input,
                    output,
                    effect,
                };
                fresh
            }
            TyNode::Alias { name, args, body } => {
                let fresh = self.ty_var();
                memo.ty.insert(id, fresh);
                let args = args
                    .into_iter()
                    .map(|arg| self.copy_ty_pol(arg, subst, memo, pol))
                    .collect();
                let body = self.copy_ty_pol(body, subst, memo, pol);
                self.tys[fresh.0 as usize] = TyNode::Alias { name, args, body };
                fresh
            }
        }
    }

    fn copy_effect(&mut self, id: EffectId, subst: &Subst, memo: &mut Memo) -> EffectId {
        let id = self.find_effect(id);
        if let Some(replaced) = subst.effect.get(&id) {
            return *replaced;
        }
        if let Some(copied) = memo.effect.get(&id) {
            return *copied;
        }
        match self.effects[id.0 as usize].clone() {
            EffectNode::Template => {
                let fresh = self.effect_var();
                memo.effect.insert(id, fresh);
                fresh
            }
            EffectNode::Var | EffectNode::Rigid(_) => id,
            EffectNode::Link(next) => self.copy_effect(next, subst, memo),
            EffectNode::Labels { labels, tail } => {
                let fresh = self.effect_var();
                memo.effect.insert(id, fresh);
                let tail = tail.map(|tail| self.copy_effect(tail, subst, memo));
                self.effects[fresh.0 as usize] = EffectNode::Labels { labels, tail };
                fresh
            }
        }
    }

    fn copy_stack(&mut self, id: StackId, subst: &Subst, memo: &mut Memo) -> StackId {
        self.copy_stack_pol(id, subst, memo, Polarity::Neutral)
    }

    fn copy_stack_pol(
        &mut self,
        id: StackId,
        subst: &Subst,
        memo: &mut Memo,
        pol: Polarity,
    ) -> StackId {
        let id = self.find_stack(id);
        if let Some(replaced) = subst.stack.get(&id) {
            return *replaced;
        }
        if let Some(copied) = memo.stack.get(&id) {
            return *copied;
        }
        match self.stacks[id.0 as usize].clone() {
            StackNode::Template => {
                let fresh = self.stack_var();
                memo.stack.insert(id, fresh);
                fresh
            }
            StackNode::Var | StackNode::Rigid { .. } | StackNode::Empty => id,
            StackNode::Link(next) => self.copy_stack_pol(next, subst, memo, pol),
            StackNode::Cons(rest, ty) => {
                let fresh = self.stack_var();
                memo.stack.insert(id, fresh);
                let rest = self.copy_stack_pol(rest, subst, memo, pol);
                let ty = self.copy_ty_pol(ty, subst, memo, pol);
                self.stacks[fresh.0 as usize] = StackNode::Cons(rest, ty);
                fresh
            }
        }
    }

    fn quantify_var(&mut self, scope: &mut Scope, name: String) {
        let kind = self.kind_var();
        let id = self.ty_of_kind(kind);
        scope.tys.insert(name.clone(), id);
        scope.quantified_tys.push((name, id));
    }

    fn elaborate_scheme(&mut self, scheme: &Scheme, span: Span) -> Result<SemScheme, Diagnostic> {
        self.elaborate_with(scheme, span, Scope::new(), 0)
    }

    /// `preset` quantified types keep the kind they already have. Later binders
    /// default an unsolved kind to `Type`.
    fn elaborate_with(
        &mut self,
        scheme: &Scheme,
        span: Span,
        mut scope: Scope,
        preset: usize,
    ) -> Result<SemScheme, Diagnostic> {
        for name in &scheme.vars {
            if scope.tys.contains_key(name) {
                return Err(self.error(span, Error::DuplicateTypeVariable(name.to_string())));
            }
            self.quantify_var(&mut scope, name.clone());
        }
        // A lowercase name written in the scheme is quantified for the whole
        // scheme. Class parameters and an explicit `a b.` list are already bound.
        // Effect tails and stack tails are not type variables.
        let mut inferred = Vec::new();
        collect_scheme_vars(scheme, &mut inferred);
        for name in inferred {
            if scope.tys.contains_key(&name) {
                continue;
            }
            self.quantify_var(&mut scope, name);
        }
        let (input, output, effect) = self.elab_effect(&scheme.effect, &mut scope, span)?;
        let mut constraints = Vec::new();
        for constraint in &scheme.constraints {
            constraints.push(self.elab_constraint(constraint, &mut scope, span)?);
        }
        for (_, id) in scope.quantified_tys.iter().skip(preset) {
            if let Some(kind) = self.ty_kind.get(id).copied() {
                self.default_kind(kind);
            }
        }
        Ok(SemScheme {
            tys: scope.quantified_tys,
            tails: scope.quantified_tails,
            constraints,
            input,
            output,
            effect_vars: scope.quantified_effects,
            effect,
        })
    }

    fn elab_effect(
        &mut self,
        effect: &StackEffect,
        scope: &mut Scope,
        span: Span,
    ) -> Result<(StackId, StackId, EffectId), Diagnostic> {
        let row = self.elab_effect_row(effect.effects.as_ref(), scope, span)?;
        let implicit = if matches!(effect.input.tail, StackTail::Implicit)
            || matches!(effect.output.tail, StackTail::Implicit)
        {
            Some(self.fresh_tail(scope, "", !scope.nested))
        } else {
            None
        };
        let input = self.elab_stack(&effect.input, implicit, scope, span)?;
        let output = self.elab_stack(&effect.output, implicit, scope, span)?;
        Ok((input, output, row))
    }

    fn elab_fun_effect(
        &mut self,
        effect: &StackEffect,
        scope: &mut Scope,
        span: Span,
    ) -> Result<(Vec<StackId>, StackId, StackId, EffectId), Diagnostic> {
        let row = self.elab_effect_row(effect.effects.as_ref(), scope, span)?;
        let mut quant = Vec::new();
        let implicit = if matches!(effect.input.tail, StackTail::Implicit)
            || matches!(effect.output.tail, StackTail::Implicit)
        {
            let id = self.push_stack(StackNode::Template);
            quant.push(id);
            Some(id)
        } else {
            None
        };
        let input = self.elab_stack(&effect.input, implicit, scope, span)?;
        let output = self.elab_stack(&effect.output, implicit, scope, span)?;
        Ok((quant, input, output, row))
    }

    /// Programs cannot write an effect row. A missing row is one open variable
    /// for the whole scheme.
    fn elab_effect_row(
        &mut self,
        row: Option<&EffectRow>,
        scope: &mut Scope,
        span: Span,
    ) -> Result<EffectId, Diagnostic> {
        let Some(row) = row else {
            return Ok(self.implicit_effect(scope));
        };
        let mut seen = HashSet::new();
        let mut labels = Vec::new();
        for label in &row.labels {
            if !seen.insert(label.clone()) {
                return Err(self.error(span, Error::DuplicateEffect(label.to_string())));
            }
            labels.push(label.clone());
        }
        let tail = match &row.tail {
            Some(name) => Some(self.named_effect(scope, name, span)?),
            None => None,
        };
        Ok(self.effect_labels(labels, tail))
    }

    fn named_effect(
        &mut self,
        scope: &mut Scope,
        name: &str,
        span: Span,
    ) -> Result<EffectId, Diagnostic> {
        if scope.tys.contains_key(name) {
            return Err(self.error(span, Error::DuplicateTypeVariable(name.to_string())));
        }
        if let Some(id) = scope.effects.get(name) {
            return Ok(*id);
        }
        Ok(self.fresh_effect(scope, name, true))
    }

    fn implicit_effect(&mut self, scope: &mut Scope) -> EffectId {
        if let Some(id) = scope.implicit_effect {
            return id;
        }
        let id = self.fresh_effect(scope, "", !scope.nested);
        scope.implicit_effect = Some(id);
        id
    }

    fn fresh_effect(&mut self, scope: &mut Scope, name: &str, skolem: bool) -> EffectId {
        let id = self.push_effect(EffectNode::Template);
        if !name.is_empty() {
            scope.effects.insert(name.to_string(), id);
        }
        scope.quantified_effects.push(QuantEffect {
            name: name.to_string(),
            id,
            skolem,
        });
        id
    }

    fn elab_stack(
        &mut self,
        stack: &Stack,
        implicit: Option<StackId>,
        scope: &mut Scope,
        span: Span,
    ) -> Result<StackId, Diagnostic> {
        let mut acc = match &stack.tail {
            StackTail::Empty => self.stack_empty(),
            StackTail::Var(name) => self.named_tail(scope, name),
            StackTail::Implicit => implicit.expect("implicit stack tail"),
        };
        for item in &stack.items {
            let ty = self.elab_type(item, scope, span)?;
            acc = self.stack_cons(acc, ty);
        }
        Ok(acc)
    }

    /// A stack slot. Kind must be `Type`.
    fn elab_type(&mut self, ty: &Type, scope: &mut Scope, span: Span) -> Result<TyId, Diagnostic> {
        let (id, kind) = self.elab_ty(ty, scope, span)?;
        self.demand_type(id, kind, span)?;
        Ok(id)
    }

    fn elab_ty(
        &mut self,
        ty: &Type,
        scope: &mut Scope,
        span: Span,
    ) -> Result<(TyId, KindId), Diagnostic> {
        match ty {
            Type::Var(name) => {
                let id = scope.tys.get(name).copied().ok_or_else(|| {
                    self.error(span, Error::TypeVariableNotQuantified(name.to_string()))
                })?;
                let kind = match self.ty_kind.get(&id).copied() {
                    Some(kind) => kind,
                    None => self.kind_type(),
                };
                Ok((id, kind))
            }
            Type::Ctor(name) => {
                let arity = self.arity_of(name, span)?;
                if arity == 0 && self.syn_in_scope(name) {
                    return self.expand_synonym(name, &[], span);
                }
                let canon = self.canonical(name).to_string();
                Ok((self.ty_ctor(&canon, Vec::new()), self.ctor_kind(arity)))
            }
            Type::App(head, args) => {
                if let Type::Ctor(name) = head.as_ref() {
                    let arity = self.arity_of(name, span)?;
                    if args.len() > arity {
                        return Err(self.arity_error(span, name, arity));
                    }
                    if args.len() == arity && self.syn_in_scope(name) {
                        let mut ids = Vec::with_capacity(args.len());
                        for arg in args {
                            let (arg_id, arg_kind) = self.elab_ty(arg, scope, span)?;
                            self.demand_type(arg_id, arg_kind, span)?;
                            ids.push(arg_id);
                        }
                        return self.expand_synonym(name, &ids, span);
                    }
                }
                let (mut id, mut kind) = self.elab_ty(head, scope, span)?;
                for arg in args {
                    let (arg_id, arg_kind) = self.elab_ty(arg, scope, span)?;
                    let result = self.kind_var();
                    let expect = self.kind_arrow(arg_kind, result);
                    self.unify_kind(kind, expect)
                        .map_err(|message| self.error(span, message))?;
                    id = self.type_app(id, arg_id);
                    kind = result;
                }
                Ok((id, kind))
            }
            Type::Fun(effect) => {
                let saved = scope.nested;
                scope.nested = true;
                let (quant, input, output, row) = self.elab_fun_effect(effect, scope, span)?;
                scope.nested = saved;
                Ok((self.ty_fun_quant(quant, input, output, row), self.kind_type()))
            }
        }
    }

    fn type_app(&mut self, head: TyId, arg: TyId) -> TyId {
        let head = self.expose(head);
        match self.tys[head.0 as usize].clone() {
            TyNode::Ctor(name, mut args) => {
                args.push(arg);
                self.ty_ctor(&name, args)
            }
            TyNode::App(spine, mut args) => {
                args.push(arg);
                self.push_ty(TyNode::App(spine, args))
            }
            _ => self.push_ty(TyNode::App(head, vec![arg])),
        }
    }

    fn demand_type(&mut self, ty: TyId, kind: KindId, span: Span) -> Result<(), Diagnostic> {
        let kind = self.find_kind(kind);
        match self.kinds[kind.0 as usize].clone() {
            KindNode::Type => Ok(()),
            KindNode::Var => {
                self.kinds[kind.0 as usize] = KindNode::Type;
                Ok(())
            }
            KindNode::Arrow(_, _) => {
                if let Some(message) = self.underapplied(ty) {
                    Err(self.error(span, message))
                } else {
                    Err(self.error(
                        span,
                        Error::KindMismatch {
                            expected: "Type".to_string(),
                            found: self.show_kind(kind),
                        },
                    ))
                }
            }
            KindNode::Link(next) => self.demand_type(ty, next, span),
        }
    }

    fn underapplied(&self, ty: TyId) -> Option<Error> {
        let TyNode::Ctor(name, args) = &self.tys[self.expose(ty).0 as usize] else {
            return None;
        };
        let arity = self
            .type_arity
            .get(name)
            .or_else(|| self.extra_arity.get(name))
            .copied()
            .or_else(|| self.datas.get(name).map(|data| data.params.len()))
            .or_else(|| self.synonyms.get(name).map(|body| body.params.len()))?;
        if args.len() < arity {
            Some(Error::TypeConstructorArity {
                name: name.to_string(),
                count: arity,
            })
        } else {
            None
        }
    }

    fn arity_of(&self, name: &str, span: Span) -> Result<usize, Diagnostic> {
        if let Some(arity) = self
            .type_arity
            .get(name)
            .or_else(|| self.extra_arity.get(name))
            .copied()
        {
            return Ok(arity);
        }
        if self.hidden_type_visible() {
            if let Some(data) = self.datas.get(name) {
                return Ok(data.params.len());
            }
            if let Some(body) = self.synonyms.get(name) {
                return Ok(body.params.len());
            }
        }
        Err(self.error(span, Error::UndefinedType(name.to_string())))
    }

    fn arity_error(&self, span: Span, name: &str, arity: usize) -> Diagnostic {
        self.error(
            span,
            Error::TypeConstructorArity {
                name: name.to_string(),
                count: arity,
            },
        )
    }

    fn named_tail(&mut self, scope: &mut Scope, name: &str) -> StackId {
        if let Some(id) = scope.tails.get(name) {
            return *id;
        }
        self.fresh_tail(scope, name, true)
    }

    fn fresh_tail(&mut self, scope: &mut Scope, name: &str, skolem: bool) -> StackId {
        let id = self.push_stack(StackNode::Template);
        if !name.is_empty() {
            scope.tails.insert(name.to_string(), id);
        }
        scope.quantified_tails.push(QuantTail {
            name: name.to_string(),
            id,
            skolem,
        });
        id
    }

    fn unify_ty(&mut self, have: TyId, need: TyId) -> Result<(), Error> {
        self.unify_ty_join(have, need).map(|_| ())
    }

    /// Unify two types. Returns `Some(joined)` when two polymorphic `Fun`s
    /// unify symmetrically into a more specific common `Fun` (e.g. `[ drop ]`
    /// meeting `[ nip ]` in `if` or `< ... >`) so the caller can update its
    /// slot without mutating any shared `dup` copy.
    fn unify_ty_join(&mut self, have: TyId, need: TyId) -> Result<Option<TyId>, Error> {
        let have = self.find_ty(have);
        let need = self.find_ty(need);
        if have == need {
            return Ok(None);
        }
        match (
            self.tys[have.0 as usize].clone(),
            self.tys[need.0 as usize].clone(),
        ) {
            (TyNode::Var, _) => self.bind_ty(have, need).map(|()| None),
            (_, TyNode::Var) => self.bind_ty(need, have).map(|()| None),
            (TyNode::Alias { body, .. }, _) => {
                let body = self.find_ty(body);
                if body == have {
                    return Err(self.ty_mismatch(have, need));
                }
                self.unify_ty_join(body, need)
            }
            (_, TyNode::Alias { body, .. }) => {
                let body = self.find_ty(body);
                if body == need {
                    return Err(self.ty_mismatch(have, need));
                }
                self.unify_ty_join(have, body)
            }
            (TyNode::Ctor(name, args), TyNode::Ctor(need_name, need_args))
                if name == need_name && args.len() == need_args.len() =>
            {
                for (have_arg, need_arg) in args.into_iter().zip(need_args) {
                    self.unify_ty(have_arg, need_arg)?;
                }
                Ok(None)
            }
            (TyNode::Fun { .. }, TyNode::Fun { .. }) => self.unify_fun(have, need),
            (TyNode::App(have_head, have_args), TyNode::App(need_head, need_args))
                if have_args.len() == need_args.len() =>
            {
                self.unify_ty(have_head, need_head)?;
                for (have_arg, need_arg) in have_args.into_iter().zip(need_args) {
                    self.unify_ty(have_arg, need_arg)?;
                }
                Ok(None)
            }
            (TyNode::App(head, app_args), TyNode::Ctor(name, ctor_args)) => self
                .unify_spine(have, need, head, app_args, &name, ctor_args, true)
                .map(|()| None),
            (TyNode::Ctor(name, ctor_args), TyNode::App(head, app_args)) => self
                .unify_spine(have, need, head, app_args, &name, ctor_args, false)
                .map(|()| None),
            _ => Err(self.ty_mismatch(have, need)),
        }
    }

    /// Instantiate a `Fun`'s locally quantified stack tails onto a fresh copy,
    /// leaving the original `Fun` node untouched for retained copies (`dup`).
    fn instantiate_fun_quant(
        &mut self,
        fun_id: TyId,
        quant: &[StackId],
        input: StackId,
        output: StackId,
        effect: EffectId,
    ) -> (StackId, StackId, EffectId, Vec<StackId>) {
        let mut subst = Subst::default();
        let mut fresh_vars = Vec::with_capacity(quant.len());
        for q in quant {
            let root = self.find_stack(*q);
            let fresh = self.stack_var();
            subst.stack.insert(root, fresh);
            fresh_vars.push(fresh);
            if self.recording_sites {
                if self.recording {
                    let prev = self.hover_tail_inst.get(&root).copied();
                    self.trail.push(Edit::HoverTail(root, prev));
                }
                self.hover_tail_inst
                    .entry(root)
                    .and_modify(|slot| *slot = None)
                    .or_insert(Some(fresh));
            }
        }
        let mut memo = Memo::default();
        let input = self.copy_stack(input, &subst, &mut memo);
        let output = self.copy_stack(output, &subst, &mut memo);
        let effect = self.copy_effect(effect, &subst, &mut memo);
        if self.recording_sites {
            self.instantiated_quotes.insert(fun_id);
            if let Some(arities) = self.quote_arities.get(&fun_id).cloned() {
                for (arity_fun, span) in arities {
                    let copied = self.copy_ty(arity_fun, &subst, &mut memo);
                    self.pending_arity.push(PendingArity {
                        fun: copied,
                        span,
                        owner: None,
                    });
                }
            }
        }
        (input, output, effect, fresh_vars)
    }

    fn skolemize_fun_quant(
        &mut self,
        quant: &[StackId],
        input: StackId,
        output: StackId,
        effect: EffectId,
    ) -> (StackId, StackId, EffectId) {
        let mut subst = Subst::default();
        for q in quant {
            let root = self.find_stack(*q);
            let skolem = self.stack_quote_skolem();
            subst.stack.insert(root, skolem);
        }
        let mut memo = Memo::default();
        let input = self.copy_stack(input, &subst, &mut memo);
        let output = self.copy_stack(output, &subst, &mut memo);
        let effect = self.copy_effect(effect, &subst, &mut memo);
        (input, output, effect)
    }

    fn unify_fun(&mut self, have: TyId, need: TyId) -> Result<Option<TyId>, Error> {
        let (
            TyNode::Fun {
                quant: q1,
                strict: strict1,
                input: in1,
                output: out1,
                effect: e1,
            },
            TyNode::Fun {
                quant: q2,
                strict: strict2,
                input: in2,
                output: out2,
                effect: e2,
            },
        ) = (
            self.tys[have.0 as usize].clone(),
            self.tys[need.0 as usize].clone(),
        )
        else {
            unreachable!("unify_fun called on non-Fun");
        };
        if !strict1 && strict2 && !q2.is_empty() {
            let (in1, out1, e1) = if q1.is_empty() {
                (in1, out1, e1)
            } else {
                let (i, o, e, _) = self.instantiate_fun_quant(have, &q1, in1, out1, e1);
                (i, o, e)
            };
            let (in2, out2, e2) = self.skolemize_fun_quant(&q2, in2, out2, e2);
            self.unify_stack(in2, in1)?;
            self.unify_stack(out1, out2)?;
            self.unify_effect(e1, e2)?;
            return Ok(None);
        }
        if strict1 && !strict2 && !q1.is_empty() {
            let (in1, out1, e1) = self.skolemize_fun_quant(&q1, in1, out1, e1);
            let (in2, out2, e2) = if q2.is_empty() {
                (in2, out2, e2)
            } else {
                let (i, o, e, _) = self.instantiate_fun_quant(need, &q2, in2, out2, e2);
                (i, o, e)
            };
            self.unify_stack(in2, in1)?;
            self.unify_stack(out1, out2)?;
            self.unify_effect(e1, e2)?;
            return Ok(None);
        }
        if strict1 && strict2 && !q1.is_empty() && !q2.is_empty() {
            if q1.len() == q2.len() {
                let mut subst1 = Subst::default();
                let mut subst2 = Subst::default();
                for (a, b) in q1.iter().zip(&q2) {
                    let skolem = self.stack_quote_skolem();
                    subst1.stack.insert(self.find_stack(*a), skolem);
                    subst2.stack.insert(self.find_stack(*b), skolem);
                }
                let mut memo1 = Memo::default();
                let in1 = self.copy_stack(in1, &subst1, &mut memo1);
                let out1 = self.copy_stack(out1, &subst1, &mut memo1);
                let e1 = self.copy_effect(e1, &subst1, &mut memo1);
                let mut memo2 = Memo::default();
                let in2 = self.copy_stack(in2, &subst2, &mut memo2);
                let out2 = self.copy_stack(out2, &subst2, &mut memo2);
                let e2 = self.copy_effect(e2, &subst2, &mut memo2);
                self.unify_stack(in2, in1)?;
                self.unify_stack(out1, out2)?;
                self.unify_effect(e1, e2)?;
                return Ok(None);
            } else {
                let (in1, out1, e1, _) = self.instantiate_fun_quant(have, &q1, in1, out1, e1);
                let (in2, out2, e2) = self.skolemize_fun_quant(&q2, in2, out2, e2);
                self.unify_stack(in2, in1)?;
                self.unify_stack(out1, out2)?;
                self.unify_effect(e1, e2)?;
                return Ok(None);
            }
        }
        match (q1.is_empty(), q2.is_empty()) {
            (true, true) => {
                self.unify_stack(in2, in1)?;
                self.unify_stack(out1, out2)?;
                self.unify_effect(e1, e2)?;
                Ok(None)
            }
            (false, true) => {
                let (in1, out1, e1, _) = self.instantiate_fun_quant(have, &q1, in1, out1, e1);
                self.unify_stack(in2, in1)?;
                self.unify_stack(out1, out2)?;
                self.unify_effect(e1, e2)?;
                Ok(None)
            }
            (true, false) => {
                let (in2, out2, e2, _) = self.instantiate_fun_quant(need, &q2, in2, out2, e2);
                self.unify_stack(in2, in1)?;
                self.unify_stack(out1, out2)?;
                self.unify_effect(e1, e2)?;
                Ok(None)
            }
            (false, false) => {
                let (in1, out1, e1, fresh1) = self.instantiate_fun_quant(have, &q1, in1, out1, e1);
                let (in2, out2, e2, fresh2) = self.instantiate_fun_quant(need, &q2, in2, out2, e2);
                self.unify_stack(in2, in1)?;
                self.unify_stack(out1, out2)?;
                self.unify_effect(e1, e2)?;
                let mut pool: HashSet<StackId> = HashSet::new();
                for id in fresh1.into_iter().chain(fresh2) {
                    let root = self.find_stack(id);
                    if matches!(self.stacks[root.0 as usize], StackNode::Var) {
                        pool.insert(root);
                    }
                }
                let mut found = Vec::new();
                let mut seen = Seen::default();
                self.collect_free_stack_vars_stack_ordered(in1, &mut seen, &mut found);
                self.collect_free_stack_vars_stack_ordered(out1, &mut seen, &mut found);
                let joined_quant: Vec<StackId> =
                    found.into_iter().filter(|id| pool.contains(id)).collect();
                let joined = self.ty_fun_quant(joined_quant, in1, out1, e1);
                Ok(Some(joined))
            }
        }
    }

    /// `(f a)` and `(Maybe Int)` are the same shape: `f` is the unsaturated
    /// constructor and `a` is its last argument. A shorter constructor cannot
    /// absorb a longer application.
    fn unify_spine(
        &mut self,
        have: TyId,
        need: TyId,
        app_head: TyId,
        app_args: Vec<TyId>,
        ctor_name: &str,
        mut ctor_args: Vec<TyId>,
        app_is_have: bool,
    ) -> Result<(), Error> {
        if ctor_args.len() < app_args.len() {
            return Err(self.ty_mismatch(have, need));
        }
        let prefix = ctor_args.len() - app_args.len();
        let rest = ctor_args.split_off(prefix);
        let head = self.ty_ctor(ctor_name, ctor_args);
        if app_is_have {
            self.unify_ty(app_head, head)?;
            for (app_arg, ctor_arg) in app_args.into_iter().zip(rest) {
                self.unify_ty(app_arg, ctor_arg)?;
            }
        } else {
            self.unify_ty(head, app_head)?;
            for (ctor_arg, app_arg) in rest.into_iter().zip(app_args) {
                self.unify_ty(ctor_arg, app_arg)?;
            }
        }
        Ok(())
    }

    /// Same type after links and synonyms. This does not unify, so it does not commit.
    fn congruent_ty(&self, left: TyId, right: TyId) -> bool {
        self.congruent_ty_seen(left, right, &mut HashSet::new(), &mut HashSet::new())
    }

    fn congruent_ty_seen(
        &self,
        left: TyId,
        right: TyId,
        types: &mut HashSet<(u32, u32)>,
        stacks: &mut HashSet<(u32, u32)>,
    ) -> bool {
        let left = self.expose(left);
        let right = self.expose(right);
        if left == right {
            return true;
        }
        let key = if left.0 < right.0 {
            (left.0, right.0)
        } else {
            (right.0, left.0)
        };
        if !types.insert(key) {
            return true;
        }
        match (&self.tys[left.0 as usize], &self.tys[right.0 as usize]) {
            (TyNode::Ctor(left_name, left_args), TyNode::Ctor(right_name, right_args)) => {
                left_name == right_name
                    && left_args.len() == right_args.len()
                    && left_args
                        .iter()
                        .zip(right_args)
                        .all(|(left, right)| self.congruent_ty_seen(*left, *right, types, stacks))
            }
            (TyNode::App(left_head, left_args), TyNode::App(right_head, right_args)) => {
                left_args.len() == right_args.len()
                    && self.congruent_ty_seen(*left_head, *right_head, types, stacks)
                    && left_args
                        .iter()
                        .zip(right_args)
                        .all(|(left, right)| self.congruent_ty_seen(*left, *right, types, stacks))
            }
            (
                TyNode::Fun {
                    quant: left_quant,
                    input: left_in,
                    output: left_out,
                    effect: left_effect,
                    ..
                },
                TyNode::Fun {
                    quant: right_quant,
                    input: right_in,
                    output: right_out,
                    effect: right_effect,
                    ..
                },
            ) => {
                if left_quant.len() != right_quant.len() {
                    return false;
                }
                for (l, r) in left_quant.iter().zip(right_quant) {
                    let l = self.find_stack(*l);
                    let r = self.find_stack(*r);
                    let key = if l.0 < r.0 { (l.0, r.0) } else { (r.0, l.0) };
                    stacks.insert(key);
                }
                self.congruent_stack(*left_in, *right_in, types, stacks)
                    && self.congruent_stack(*left_out, *right_out, types, stacks)
                    && self.congruent_effect(*left_effect, *right_effect)
            }
            (TyNode::Rigid(left_name), TyNode::Rigid(right_name)) => left_name == right_name,
            _ => false,
        }
    }

    fn congruent_stack(
        &self,
        left: StackId,
        right: StackId,
        types: &mut HashSet<(u32, u32)>,
        stacks: &mut HashSet<(u32, u32)>,
    ) -> bool {
        let left = self.find_stack(left);
        let right = self.find_stack(right);
        if left == right {
            return true;
        }
        let key = if left.0 < right.0 {
            (left.0, right.0)
        } else {
            (right.0, left.0)
        };
        if !stacks.insert(key) {
            return true;
        }
        match (
            &self.stacks[left.0 as usize],
            &self.stacks[right.0 as usize],
        ) {
            (StackNode::Cons(left_rest, left_ty), StackNode::Cons(right_rest, right_ty)) => {
                self.congruent_ty_seen(*left_ty, *right_ty, types, stacks)
                    && self.congruent_stack(*left_rest, *right_rest, types, stacks)
            }
            (StackNode::Empty, StackNode::Empty) => true,
            (
                StackNode::Rigid {
                    name: left_name, ..
                },
                StackNode::Rigid {
                    name: right_name, ..
                },
            ) => left_name == right_name,
            _ => false,
        }
    }

    fn congruent_effect(&self, left: EffectId, right: EffectId) -> bool {
        match (self.peel_effect(left), self.peel_effect(right)) {
            (Ok((left_labels, left_tail)), Ok((right_labels, right_tail))) => {
                left_labels == right_labels
                    && match (left_tail, right_tail) {
                        (None, None) => true,
                        (Some(left_tail), Some(right_tail)) => {
                            self.find_effect(left_tail) == self.find_effect(right_tail)
                        }
                        _ => false,
                    }
            }
            _ => false,
        }
    }

    fn ty_mismatch(&self, have: TyId, need: TyId) -> Error {
        Error::TypeMismatch {
            expected: self.show_ty(need),
            found: self.show_ty(have),
        }
    }

    fn unify_stack(&mut self, have: StackId, need: StackId) -> Result<(), Error> {
        let have = self.find_stack(have);
        let need = self.find_stack(need);
        if have == need {
            return Ok(());
        }
        match (
            self.stacks[have.0 as usize].clone(),
            self.stacks[need.0 as usize].clone(),
        ) {
            (StackNode::Cons(have_rest, have_ty), StackNode::Cons(need_rest, need_ty)) => {
                if let Some(joined) = self.unify_ty_join(have_ty, need_ty)? {
                    if self.recording {
                        self.trail.push(Edit::Stack(
                            need.0,
                            self.stacks[need.0 as usize].clone(),
                        ));
                    }
                    self.stacks[need.0 as usize] = StackNode::Cons(need_rest, joined);
                }
                self.unify_stack(have_rest, need_rest)
            }
            (StackNode::Var, _) => self.bind_stack(have, need),
            (_, StackNode::Var) => self.bind_stack(need, have),
            (StackNode::Empty, StackNode::Empty) => Ok(()),
            (
                StackNode::Rigid {
                    quote_skolem: true, ..
                },
                StackNode::Cons(_, _),
            ) if self.occurs_stack(have, need, &mut Seen::default()) => Err(Error::OccursCheck),
            (
                StackNode::Cons(_, _),
                StackNode::Rigid {
                    quote_skolem: true, ..
                },
            ) if self.occurs_stack(need, have, &mut Seen::default()) => Err(Error::OccursCheck),
            (StackNode::Empty, StackNode::Cons(_, _)) => Err(Error::StackUnderflow),
            (StackNode::Rigid { quote_skolem, .. }, StackNode::Cons(_, _)) => {
                if quote_skolem {
                    self.saw_quote_skolem_fail = true;
                }
                Err(Error::StackUnderflow)
            }
            (have_node, need_node) => {
                if matches!(
                    have_node,
                    StackNode::Rigid {
                        quote_skolem: true,
                        ..
                    }
                ) || matches!(
                    need_node,
                    StackNode::Rigid {
                        quote_skolem: true,
                        ..
                    }
                ) {
                    self.saw_quote_skolem_fail = true;
                }
                Err(Error::TypeMismatch {
                    expected: self.show_stack(need),
                    found: self.show_stack(have),
                })
            }
        }
    }

    /// Unify matched stack slots left-to-right (bottom to top) before unifying
    /// tails, so data arguments fix type variables before quotation arguments
    /// written to their right (e.g. `fs <> [ acc f -> ... ] reduce`).
    pub(super) fn unify_stack_ltr(&mut self, have: StackId, need: StackId) -> Result<(), Error> {
        let mut pairs = Vec::new();
        let mut h = self.find_stack(have);
        let mut n = self.find_stack(need);
        loop {
            if h == n {
                break;
            }
            match (
                self.stacks[h.0 as usize].clone(),
                self.stacks[n.0 as usize].clone(),
            ) {
                (StackNode::Cons(h_rest, h_ty), StackNode::Cons(n_rest, n_ty)) => {
                    pairs.push((n, n_rest, h_ty, n_ty));
                    h = self.find_stack(h_rest);
                    n = self.find_stack(n_rest);
                }
                _ => break,
            }
        }
        for (need_cell, need_rest, have_ty, need_ty) in pairs.into_iter().rev() {
            if let Some(joined) = self.unify_ty_join(have_ty, need_ty)? {
                if self.recording {
                    self.trail.push(Edit::Stack(
                        need_cell.0,
                        self.stacks[need_cell.0 as usize].clone(),
                    ));
                }
                self.stacks[need_cell.0 as usize] = StackNode::Cons(need_rest, joined);
            }
        }
        let have = self.find_stack(h);
        let need = self.find_stack(n);
        if have == need {
            return Ok(());
        }
        if matches!(
            (&self.stacks[have.0 as usize], &self.stacks[need.0 as usize]),
            (StackNode::Cons(_, _), StackNode::Cons(_, _))
        ) {
            return self.unify_stack_ltr(have, need);
        }
        self.unify_stack(have, need)
    }

    fn bind_ty(&mut self, var_id: TyId, target: TyId) -> Result<(), Error> {
        let var_id = self.find_ty(var_id);
        let target = self.find_ty(target);
        if var_id == target {
            return Ok(());
        }
        if self.frozen_ty.contains(&var_id) {
            return Err(Error::Frozen);
        }
        if self.occurs_ty(var_id, target, &mut Seen::default()) {
            return Err(Error::OccursCheck);
        }
        if self.recording {
            self.trail
                .push(Edit::Ty(var_id.0, self.tys[var_id.0 as usize].clone()));
        }
        self.tys[var_id.0 as usize] = TyNode::Link(target);
        Ok(())
    }

    fn bind_stack(&mut self, var_id: StackId, target: StackId) -> Result<(), Error> {
        let var_id = self.find_stack(var_id);
        let target = self.find_stack(target);
        if var_id == target {
            return Ok(());
        }
        if self.frozen_stack.contains(&var_id) {
            return Err(Error::Frozen);
        }
        if self.occurs_stack(var_id, target, &mut Seen::default()) {
            return Err(Error::OccursCheck);
        }
        if self.recording {
            self.trail.push(Edit::Stack(
                var_id.0,
                self.stacks[var_id.0 as usize].clone(),
            ));
        }
        self.stacks[var_id.0 as usize] = StackNode::Link(target);
        Ok(())
    }

    /// Effect rows are commutative and carry no types. An open tail absorbs
    /// labels the other side lacks. A skolem tail does not.
    fn unify_effect(&mut self, have: EffectId, need: EffectId) -> Result<(), Error> {
        let (have_labels, have_tail) = self.peel_effect(have)?;
        let (need_labels, need_tail) = self.peel_effect(need)?;
        let only_have: Vec<String> = have_labels.difference(&need_labels).cloned().collect();
        let only_need: Vec<String> = need_labels.difference(&have_labels).cloned().collect();
        let have_end = have_tail.map(|id| self.effect_end(id));
        let need_end = need_tail.map(|id| self.effect_end(id));
        match (have_end, need_end) {
            (None, None) => self.effect_same(&only_have, &only_need, need, have),
            (Some(EffectEnd::Flex(var)), None) => {
                if only_have.is_empty() {
                    self.bind_effect_labels(var, &only_need, None)
                } else {
                    self.effect_mismatch(need, have)
                }
            }
            (None, Some(EffectEnd::Flex(var))) => {
                if only_need.is_empty() {
                    self.bind_effect_labels(var, &only_have, None)
                } else {
                    self.effect_mismatch(need, have)
                }
            }
            (Some(EffectEnd::Flex(left)), Some(EffectEnd::Flex(right))) => {
                if left == right {
                    if only_have.is_empty() && only_need.is_empty() {
                        Ok(())
                    } else {
                        Err(Error::OccursCheck)
                    }
                } else {
                    let fresh = self.effect_var();
                    self.bind_effect_labels(left, &only_need, Some(fresh))?;
                    self.bind_effect_labels(right, &only_have, Some(fresh))
                }
            }
            (Some(EffectEnd::Skolem(_)), None) | (None, Some(EffectEnd::Skolem(_))) => {
                self.effect_mismatch(need, have)
            }
            (Some(EffectEnd::Skolem(_)), Some(EffectEnd::Flex(var))) => {
                if only_need.is_empty() {
                    let tail = have_tail.expect("skolem effect tail");
                    self.bind_effect_labels(var, &only_have, Some(tail))
                } else {
                    self.effect_mismatch(need, have)
                }
            }
            (Some(EffectEnd::Flex(var)), Some(EffectEnd::Skolem(_))) => {
                if only_have.is_empty() {
                    let tail = need_tail.expect("skolem effect tail");
                    self.bind_effect_labels(var, &only_need, Some(tail))
                } else {
                    self.effect_mismatch(need, have)
                }
            }
            (Some(EffectEnd::Skolem(left)), Some(EffectEnd::Skolem(right))) => {
                if left == right && only_have.is_empty() && only_need.is_empty() {
                    Ok(())
                } else if left == right {
                    Err(Error::OccursCheck)
                } else {
                    self.effect_mismatch(need, have)
                }
            }
        }
    }

    fn effect_same(
        &self,
        only_have: &[String],
        only_need: &[String],
        need: EffectId,
        have: EffectId,
    ) -> Result<(), Error> {
        if only_have.is_empty() && only_need.is_empty() {
            Ok(())
        } else {
            self.effect_mismatch(need, have)
        }
    }

    fn effect_mismatch(&self, need: EffectId, have: EffectId) -> Result<(), Error> {
        Err(Error::EffectMismatch {
            expected: self.show_effect_row(need),
            found: self.show_effect_row(have),
        })
    }

    fn bind_effect_labels(
        &mut self,
        var: EffectId,
        labels: &[String],
        tail: Option<EffectId>,
    ) -> Result<(), Error> {
        let target = if labels.is_empty() {
            match tail {
                Some(tail) => tail,
                None => self.effect_labels(Vec::new(), None),
            }
        } else {
            self.effect_labels(labels.to_vec(), tail)
        };
        self.bind_effect(var, target)
    }

    fn bind_effect(&mut self, var_id: EffectId, target: EffectId) -> Result<(), Error> {
        let var_id = self.find_effect(var_id);
        let target = self.find_effect(target);
        if self.frozen_effect.contains(&var_id) {
            return Err(Error::Frozen);
        }
        if !matches!(self.effects[var_id.0 as usize], EffectNode::Var) {
            panic!("binding a rigid effect");
        }
        if var_id == target {
            return Ok(());
        }
        if self.occurs_effect(var_id, target, &mut Seen::default()) {
            return Err(Error::OccursCheck);
        }
        if self.recording {
            self.trail.push(Edit::Effect(
                var_id.0,
                self.effects[var_id.0 as usize].clone(),
            ));
        }
        self.effects[var_id.0 as usize] = EffectNode::Link(target);
        Ok(())
    }

    fn peel_effect(&self, id: EffectId) -> Result<(BTreeSet<String>, Option<EffectId>), Error> {
        let mut labels = BTreeSet::new();
        let mut current = Some(id);
        let mut seen = HashSet::new();
        while let Some(effect) = current {
            let effect = self.find_effect(effect);
            if !seen.insert(effect) {
                return Err(Error::OccursCheck);
            }
            match &self.effects[effect.0 as usize] {
                EffectNode::Labels {
                    labels: found,
                    tail,
                } => {
                    for name in found {
                        if !labels.insert(name.clone()) {
                            return Err(Error::DuplicateEffect(name.to_string()));
                        }
                    }
                    current = *tail;
                }
                EffectNode::Link(next) => current = Some(*next),
                EffectNode::Var | EffectNode::Rigid(_) | EffectNode::Template => {
                    return Ok((labels, Some(effect)));
                }
            }
        }
        Ok((labels, None))
    }

    fn effect_end(&self, id: EffectId) -> EffectEnd {
        let id = self.find_effect(id);
        match &self.effects[id.0 as usize] {
            EffectNode::Var => EffectEnd::Flex(id),
            EffectNode::Rigid(_) | EffectNode::Template => EffectEnd::Skolem(id),
            other => panic!("effect tail is {other:?}"),
        }
    }

    fn occurs_effect(&self, var_id: EffectId, in_id: EffectId, seen: &mut Seen) -> bool {
        let in_id = self.find_effect(in_id);
        if in_id == var_id {
            return true;
        }
        if !seen.effect.insert(in_id) {
            return false;
        }
        match &self.effects[in_id.0 as usize] {
            EffectNode::Labels { tail, .. } => {
                tail.is_some_and(|tail| self.occurs_effect(var_id, tail, seen))
            }
            EffectNode::Link(next) => self.occurs_effect(var_id, *next, seen),
            _ => false,
        }
    }

    fn occurs_ty(&self, var_id: TyId, in_id: TyId, seen: &mut Seen) -> bool {
        let in_id = self.find_ty(in_id);
        if in_id == var_id {
            return true;
        }
        if !seen.ty.insert(in_id) {
            return false;
        }
        match self.tys[in_id.0 as usize].clone() {
            TyNode::Ctor(_, args) => args
                .into_iter()
                .any(|arg| self.occurs_ty(var_id, arg, seen)),
            TyNode::App(head, args) => {
                self.occurs_ty(var_id, head, seen)
                    || args
                        .into_iter()
                        .any(|arg| self.occurs_ty(var_id, arg, seen))
            }
            TyNode::Fun { input, output, .. } => {
                self.ty_in_stack(var_id, input, seen) || self.ty_in_stack(var_id, output, seen)
            }
            TyNode::Alias { args, body, .. } => {
                args.into_iter()
                    .any(|arg| self.occurs_ty(var_id, arg, seen))
                    || self.occurs_ty(var_id, body, seen)
            }
            TyNode::Link(next) => self.occurs_ty(var_id, next, seen),
            _ => false,
        }
    }

    fn ty_in_stack(&self, var_id: TyId, stack: StackId, seen: &mut Seen) -> bool {
        let stack = self.find_stack(stack);
        if !seen.stack.insert(stack) {
            return false;
        }
        match self.stacks[stack.0 as usize].clone() {
            StackNode::Cons(rest, ty) => {
                self.occurs_ty(var_id, ty, seen) || self.ty_in_stack(var_id, rest, seen)
            }
            StackNode::Link(next) => self.ty_in_stack(var_id, next, seen),
            _ => false,
        }
    }

    fn occurs_stack(&self, var_id: StackId, in_id: StackId, seen: &mut Seen) -> bool {
        let in_id = self.find_stack(in_id);
        if in_id == var_id {
            return true;
        }
        if !seen.stack.insert(in_id) {
            return false;
        }
        match self.stacks[in_id.0 as usize].clone() {
            StackNode::Cons(rest, ty) => {
                self.occurs_stack(var_id, rest, seen) || self.stack_in_ty(var_id, ty, seen)
            }
            StackNode::Link(next) => self.occurs_stack(var_id, next, seen),
            _ => false,
        }
    }

    fn stack_in_ty(&self, var_id: StackId, ty: TyId, seen: &mut Seen) -> bool {
        let ty = self.find_ty(ty);
        if !seen.ty.insert(ty) {
            return false;
        }
        match self.tys[ty.0 as usize].clone() {
            TyNode::Fun {
                quant,
                input,
                output,
                ..
            } => {
                if quant.iter().any(|q| self.find_stack(*q) == var_id) {
                    return false;
                }
                self.occurs_stack(var_id, input, seen) || self.occurs_stack(var_id, output, seen)
            }
            TyNode::Ctor(_, args) => args
                .into_iter()
                .any(|arg| self.stack_in_ty(var_id, arg, seen)),
            TyNode::App(head, args) => {
                self.stack_in_ty(var_id, head, seen)
                    || args
                        .into_iter()
                        .any(|arg| self.stack_in_ty(var_id, arg, seen))
            }
            TyNode::Alias { args, body, .. } => {
                args.into_iter()
                    .any(|arg| self.stack_in_ty(var_id, arg, seen))
                    || self.stack_in_ty(var_id, body, seen)
            }
            TyNode::Link(next) => self.stack_in_ty(var_id, next, seen),
            _ => false,
        }
    }

    fn show_ty(&self, id: TyId) -> String {
        self.show_ty_at(id, 0, false)
    }

    fn show_ty_at(&self, id: TyId, depth: usize, fold: bool) -> String {
        if depth > 32 {
            return "_".to_string();
        }
        match self.tys[self.find_ty(id).0 as usize].clone() {
            TyNode::Var | TyNode::Template => "_".to_string(),
            TyNode::Rigid(name) => name,
            TyNode::Link(next) => self.show_ty_at(next, depth + 1, fold),
            TyNode::Ctor(name, args) if args.is_empty() => name,
            TyNode::Ctor(name, args) => {
                let mut out = format!("({name}");
                for arg in args {
                    out.push(' ');
                    out.push_str(&self.show_ty_at(arg, depth + 1, fold));
                }
                out.push(')');
                out
            }
            TyNode::App(head, args) => {
                let mut out = format!("({}", self.show_ty_at(head, depth + 1, fold));
                for arg in args {
                    out.push(' ');
                    out.push_str(&self.show_ty_at(arg, depth + 1, fold));
                }
                out.push(')');
                out
            }
            TyNode::Fun {
                input,
                output,
                effect,
                ..
            } => {
                format!(
                    "({}{})",
                    self.show_effect(input, output, depth + 1, fold),
                    self.effect_suffix(effect)
                )
            }
            TyNode::Alias { name, args, body } => {
                if !fold {
                    return self.show_ty_at(body, depth + 1, false);
                }
                if args.is_empty() {
                    name
                } else {
                    let mut out = format!("({name}");
                    for arg in args {
                        out.push(' ');
                        out.push_str(&self.show_ty_at(arg, depth + 1, true));
                    }
                    out.push(')');
                    out
                }
            }
        }
    }

    fn show_effect(&self, input: StackId, output: StackId, depth: usize, fold: bool) -> String {
        let input = self.show_stack_at(input, depth, false, fold);
        let output = self.show_stack_at(output, depth, false, fold);
        match (input.is_empty(), output.is_empty()) {
            (true, true) => "--".to_string(),
            (true, false) => format!("-- {output}"),
            (false, true) => format!("{input} --"),
            (false, false) => format!("{input} -- {output}"),
        }
    }

    fn show_stack(&self, id: StackId) -> String {
        self.show_stack_at(id, 0, false, false)
    }

    /// Narrowing of each value, left to right. The top value is last.
    fn stack_ctors(&self, id: StackId) -> Vec<Option<String>> {
        let mut items = Vec::new();
        let mut current = self.find_stack(id);
        for _ in 0..64 {
            match self.stacks[current.0 as usize].clone() {
                StackNode::Cons(rest, _) => {
                    items.push(self.refinements.get(&current.0).cloned());
                    current = self.find_stack(rest);
                }
                _ => break,
            }
        }
        items.reverse();
        items
    }

    /// Like [`show_stack`], but a lone hidden signature tail is `.`
    /// and a `-` synonym prints by name.
    fn show_note(&self, id: StackId) -> String {
        let text = self.show_stack_at(id, 0, true, true);
        if text.is_empty() {
            ".".to_string()
        } else {
            text
        }
    }

    /// The stack before the word, then the stack after it. One block keeps both
    /// lines on one scrollbar. An effect row stays at the end of the second line.
    fn show_note_effect(&self, input: StackId, output: StackId, effect: EffectId) -> String {
        let input = self.show_note(input);
        let output = self.show_note(output);
        format!("{input}\n{output}{}", self.effect_suffix(effect))
    }

    /// A bare open row prints as nothing, so a pure word keeps `Int -- Int`.
    fn effect_suffix(&self, effect: EffectId) -> String {
        if self.effect_is_bare(effect) {
            String::new()
        } else {
            format!(" ! {}", self.show_effect_row(effect))
        }
    }

    fn effect_is_bare(&self, effect: EffectId) -> bool {
        match self.peel_effect(effect) {
            Ok((labels, Some(_))) => labels.is_empty(),
            _ => false,
        }
    }

    /// Labels are alphabetical. An unsolved tail is `| _`.
    fn show_effect_row(&self, id: EffectId) -> String {
        let Ok((labels, tail)) = self.peel_effect(id) else {
            return "_".to_string();
        };
        let tail = tail.map(|tail| self.show_effect_tail(tail));
        let labels: Vec<String> = labels.into_iter().collect();
        format_effect(&labels, tail.as_deref())
    }

    fn show_effect_tail(&self, id: EffectId) -> String {
        match &self.effects[self.find_effect(id).0 as usize] {
            EffectNode::Rigid(name) if !name.is_empty() => name.clone(),
            _ => "_".to_string(),
        }
    }

    fn render_sites(&self) -> Vec<StackAt> {
        self.sites
            .iter()
            .map(|site| StackAt {
                span: site.span,
                before: self.show_note(site.before),
                ctors: self.stack_ctors(site.before),
                after: site.after.map(|id| self.show_note(id)),
                here: site
                    .here
                    .map(|(input, output, effect)| self.show_note_effect(input, output, effect)),
            })
            .collect()
    }

    fn show_stack_at(
        &self,
        id: StackId,
        depth: usize,
        hide_lone_hidden: bool,
        fold: bool,
    ) -> String {
        let mut items = Vec::new();
        let mut current = self.find_stack(id);
        let mut guard = 0;
        let bottom = loop {
            guard += 1;
            if guard > 64 || depth > 32 {
                items.push(".._".to_string());
                break Bottom::Open;
            }
            match self.stacks[current.0 as usize].clone() {
                StackNode::Cons(rest, ty) => {
                    items.push(self.show_ty_at(ty, depth + 1, fold));
                    current = self.find_stack(rest);
                }
                StackNode::Empty => break Bottom::Empty,
                StackNode::Var if fold => {
                    if let Some(Some(target)) = self.hover_tail_inst.get(&current) {
                        let next = self.find_stack(*target);
                        if next != current {
                            current = next;
                            continue;
                        }
                    }
                    break Bottom::Open;
                }
                StackNode::Var | StackNode::Template | StackNode::Link(_) => break Bottom::Open,
                StackNode::Rigid {
                    quote_skolem: true, ..
                } => break Bottom::Open,
                StackNode::Rigid { name, hidden, .. } => {
                    break if hidden {
                        Bottom::Hidden
                    } else {
                        Bottom::Named(name)
                    };
                }
            }
        };
        items.reverse();
        let mut parts = Vec::new();
        match bottom {
            Bottom::Hidden if !items.is_empty() => {}
            Bottom::Hidden if hide_lone_hidden => {}
            // A note lists values. An open tail has no name, so it is not one of them.
            Bottom::Open if fold => {}
            Bottom::Hidden | Bottom::Open => parts.push(".._".to_string()),
            Bottom::Empty => parts.push(".".to_string()),
            Bottom::Named(name) => parts.push(format!("..{name}")),
        }
        parts.extend(items);
        parts.join(" ")
    }

    /// Follow links to a node that is not a link. A repeated id is a link cycle.
    /// A synonym stays here: the stack note prints its name.
    fn find_ty(&self, mut id: TyId) -> TyId {
        let mut seen = HashSet::new();
        loop {
            if !seen.insert(id) {
                return id;
            }
            match &self.tys[id.0 as usize] {
                TyNode::Link(next) => id = *next,
                _ => return id,
            }
        }
    }

    /// Follow links and `-` synonyms. Structural checks use this.
    /// A repeated id is a cycle and stays put.
    fn expose(&self, mut id: TyId) -> TyId {
        let mut seen = HashSet::new();
        loop {
            if !seen.insert(id) {
                return id;
            }
            match &self.tys[id.0 as usize] {
                TyNode::Link(next) => id = *next,
                TyNode::Alias { body, .. } => id = *body,
                _ => return id,
            }
        }
    }

    /// Follow links to a node that is not a link. A repeated id is a link cycle.
    fn find_stack(&self, mut id: StackId) -> StackId {
        let mut seen = HashSet::new();
        loop {
            if !seen.insert(id) {
                return id;
            }
            match &self.stacks[id.0 as usize] {
                StackNode::Link(next) => id = *next,
                _ => return id,
            }
        }
    }

    fn push_ty(&mut self, node: TyNode) -> TyId {
        let id = TyId(self.tys.len() as u32);
        self.tys.push(node);
        id
    }

    fn push_stack(&mut self, node: StackNode) -> StackId {
        let id = StackId(self.stacks.len() as u32);
        self.stacks.push(node);
        id
    }

    fn ty_var(&mut self) -> TyId {
        self.push_ty(TyNode::Var)
    }

    fn ty_rigid(&mut self, name: &str) -> TyId {
        self.push_ty(TyNode::Rigid(name.to_string()))
    }

    fn ty_ctor(&mut self, name: &str, args: Vec<TyId>) -> TyId {
        self.push_ty(TyNode::Ctor(name.to_string(), args))
    }

    fn ty_fun(&mut self, input: StackId, output: StackId, effect: EffectId) -> TyId {
        self.ty_fun_quant(Vec::new(), input, output, effect)
    }

    fn ty_fun_quant(
        &mut self,
        quant: Vec<StackId>,
        input: StackId,
        output: StackId,
        effect: EffectId,
    ) -> TyId {
        self.ty_fun_strict(quant, false, input, output, effect)
    }

    fn ty_fun_strict(
        &mut self,
        quant: Vec<StackId>,
        strict: bool,
        input: StackId,
        output: StackId,
        effect: EffectId,
    ) -> TyId {
        self.push_ty(TyNode::Fun {
            quant,
            strict,
            input,
            output,
            effect,
        })
    }

    fn push_effect(&mut self, node: EffectNode) -> EffectId {
        let id = EffectId(self.effects.len() as u32);
        self.effects.push(node);
        id
    }

    fn effect_var(&mut self) -> EffectId {
        self.push_effect(EffectNode::Var)
    }

    fn effect_rigid(&mut self, name: &str) -> EffectId {
        self.push_effect(EffectNode::Rigid(name.to_string()))
    }

    fn effect_labels(&mut self, labels: Vec<String>, tail: Option<EffectId>) -> EffectId {
        self.push_effect(EffectNode::Labels { labels, tail })
    }

    /// Follow links to a node that is not a link. A repeated id is a link cycle.
    fn find_effect(&self, mut id: EffectId) -> EffectId {
        let mut seen = HashSet::new();
        loop {
            if !seen.insert(id) {
                return id;
            }
            match &self.effects[id.0 as usize] {
                EffectNode::Link(next) => id = *next,
                _ => return id,
            }
        }
    }

    fn stack_var(&mut self) -> StackId {
        self.push_stack(StackNode::Var)
    }

    fn stack_rigid(&mut self, name: &str) -> StackId {
        self.push_stack(StackNode::Rigid {
            name: name.to_string(),
            hidden: name.is_empty(),
            quote_skolem: false,
        })
    }

    fn stack_quote_skolem(&mut self) -> StackId {
        self.push_stack(StackNode::Rigid {
            name: String::new(),
            hidden: true,
            quote_skolem: true,
        })
    }

    fn stack_empty(&mut self) -> StackId {
        if let Some(id) = self.empty {
            return id;
        }
        let id = self.push_stack(StackNode::Empty);
        self.empty = Some(id);
        id
    }

    fn stack_cons(&mut self, rest: StackId, ty: TyId) -> StackId {
        self.push_stack(StackNode::Cons(rest, ty))
    }

    fn kind_type(&mut self) -> KindId {
        if let Some(id) = self.type_kind {
            return id;
        }
        let id = self.push_kind(KindNode::Type);
        self.type_kind = Some(id);
        id
    }

    fn kind_var(&mut self) -> KindId {
        self.push_kind(KindNode::Var)
    }

    fn kind_arrow(&mut self, arg: KindId, result: KindId) -> KindId {
        self.push_kind(KindNode::Arrow(arg, result))
    }

    fn push_kind(&mut self, node: KindNode) -> KindId {
        let id = KindId(self.kinds.len() as u32);
        self.kinds.push(node);
        id
    }

    fn ty_of_kind(&mut self, kind: KindId) -> TyId {
        let id = self.push_ty(TyNode::Template);
        self.ty_kind.insert(id, kind);
        id
    }

    fn ctor_kind(&mut self, arity: usize) -> KindId {
        let mut kind = self.kind_type();
        for _ in 0..arity {
            let arg = self.kind_type();
            kind = self.kind_arrow(arg, kind);
        }
        kind
    }

    /// Follow links to a node that is not a link. A repeated id is a link cycle.
    fn find_kind(&self, mut id: KindId) -> KindId {
        let mut seen = HashSet::new();
        loop {
            if !seen.insert(id) {
                return id;
            }
            match &self.kinds[id.0 as usize] {
                KindNode::Link(next) => id = *next,
                _ => return id,
            }
        }
    }

    fn unify_kind(&mut self, have: KindId, need: KindId) -> Result<(), Error> {
        let have = self.find_kind(have);
        let need = self.find_kind(need);
        if have == need {
            return Ok(());
        }
        match (
            self.kinds[have.0 as usize].clone(),
            self.kinds[need.0 as usize].clone(),
        ) {
            (KindNode::Var, _) => self.bind_kind(have, need),
            (_, KindNode::Var) => self.bind_kind(need, have),
            (KindNode::Type, KindNode::Type) => Ok(()),
            (KindNode::Arrow(have_arg, have_ret), KindNode::Arrow(need_arg, need_ret)) => {
                self.unify_kind(have_arg, need_arg)?;
                self.unify_kind(have_ret, need_ret)
            }
            _ => Err(Error::KindMismatch {
                expected: self.show_kind(need),
                found: self.show_kind(have),
            }),
        }
    }

    fn bind_kind(&mut self, var_id: KindId, target: KindId) -> Result<(), Error> {
        if self.kind_occurs(var_id, target, &mut Seen::default()) {
            return Err(Error::OccursCheck);
        }
        self.kinds[var_id.0 as usize] = KindNode::Link(target);
        Ok(())
    }

    fn kind_occurs(&self, var_id: KindId, kind: KindId, seen: &mut Seen) -> bool {
        let kind = self.find_kind(kind);
        if kind == var_id {
            return true;
        }
        if !seen.kind.insert(kind) {
            return false;
        }
        match &self.kinds[kind.0 as usize] {
            KindNode::Arrow(arg, result) => {
                self.kind_occurs(var_id, *arg, seen) || self.kind_occurs(var_id, *result, seen)
            }
            KindNode::Link(next) => self.kind_occurs(var_id, *next, seen),
            _ => false,
        }
    }

    fn default_kind(&mut self, kind: KindId) {
        let kind = self.find_kind(kind);
        match self.kinds[kind.0 as usize].clone() {
            KindNode::Var => self.kinds[kind.0 as usize] = KindNode::Type,
            KindNode::Arrow(arg, result) => {
                self.default_kind(arg);
                self.default_kind(result);
            }
            _ => {}
        }
    }

    fn show_kind(&self, kind: KindId) -> String {
        self.show_kind_prec(kind, false)
    }

    fn show_kind_prec(&self, kind: KindId, atom: bool) -> String {
        match self.kinds[self.find_kind(kind).0 as usize].clone() {
            KindNode::Type => "Type".to_string(),
            KindNode::Var => "_".to_string(),
            KindNode::Link(next) => self.show_kind_prec(next, atom),
            KindNode::Arrow(arg, result) => {
                let text = format!(
                    "{} -> {}",
                    self.show_kind_prec(arg, true),
                    self.show_kind_prec(result, false)
                );
                if atom {
                    format!("({text})")
                } else {
                    text
                }
            }
        }
    }

    fn trial<T>(&mut self, body: impl FnOnce(&mut Self) -> Result<T, Error>) -> Result<T, Error> {
        let mark = self.trail.len();
        let saved = self.recording;
        self.recording = true;
        let result = body(self);
        if result.is_err() {
            self.undo(mark);
        } else if !saved {
            self.trail.truncate(mark);
        }
        self.recording = saved;
        result
    }

    fn undo(&mut self, mark: usize) {
        while self.trail.len() > mark {
            match self.trail.pop().unwrap() {
                Edit::Ty(id, node) => self.tys[id as usize] = node,
                Edit::Stack(id, node) => self.stacks[id as usize] = node,
                Edit::Effect(id, node) => self.effects[id as usize] = node,
                Edit::HoverTail(id, prev) => match prev {
                    Some(val) => {
                        self.hover_tail_inst.insert(id, val);
                    }
                    None => {
                        self.hover_tail_inst.remove(&id);
                    }
                },
            }
        }
    }

    fn freeze_ty(&mut self, ty: TyId) {
        let ty = self.find_ty(ty);
        match self.tys[ty.0 as usize].clone() {
            TyNode::Var => {
                self.frozen_ty.insert(ty);
            }
            TyNode::Ctor(_, args) => {
                for arg in args {
                    self.freeze_ty(arg);
                }
            }
            TyNode::App(head, args) => {
                self.freeze_ty(head);
                for arg in args {
                    self.freeze_ty(arg);
                }
            }
            TyNode::Fun {
                input,
                output,
                effect,
                ..
            } => {
                self.freeze_stack(input);
                self.freeze_stack(output);
                self.freeze_effect(effect);
            }
            TyNode::Alias { args, body, .. } => {
                for arg in args {
                    self.freeze_ty(arg);
                }
                self.freeze_ty(body);
            }
            _ => {}
        }
    }

    fn freeze_stack(&mut self, stack: StackId) {
        let stack = self.find_stack(stack);
        match self.stacks[stack.0 as usize].clone() {
            StackNode::Var => {
                self.frozen_stack.insert(stack);
            }
            StackNode::Cons(rest, ty) => {
                self.freeze_stack(rest);
                self.freeze_ty(ty);
            }
            _ => {}
        }
    }

    fn freeze_effect(&mut self, effect: EffectId) {
        let effect = self.find_effect(effect);
        match self.effects[effect.0 as usize].clone() {
            EffectNode::Var => {
                self.frozen_effect.insert(effect);
            }
            EffectNode::Labels { tail, .. } => {
                if let Some(tail) = tail {
                    self.freeze_effect(tail);
                }
            }
            _ => {}
        }
    }

    fn flexible(&self, ty: TyId, seen: &mut Seen) -> bool {
        let ty = self.find_ty(ty);
        if !seen.ty.insert(ty) {
            return false;
        }
        match self.tys[ty.0 as usize].clone() {
            TyNode::Var => true,
            TyNode::Ctor(_, args) => args.into_iter().any(|arg| self.flexible(arg, seen)),
            TyNode::App(head, args) => {
                self.flexible(head, seen) || args.into_iter().any(|arg| self.flexible(arg, seen))
            }
            TyNode::Fun { input, output, .. } => {
                self.flexible_stack(input, seen) || self.flexible_stack(output, seen)
            }
            TyNode::Alias { args, body, .. } => {
                args.into_iter().any(|arg| self.flexible(arg, seen)) || self.flexible(body, seen)
            }
            TyNode::Link(next) => self.flexible(next, seen),
            _ => false,
        }
    }

    fn flexible_stack(&self, stack: StackId, seen: &mut Seen) -> bool {
        let stack = self.find_stack(stack);
        if !seen.stack.insert(stack) {
            return false;
        }
        match self.stacks[stack.0 as usize].clone() {
            StackNode::Var => true,
            StackNode::Cons(rest, ty) => self.flexible_stack(rest, seen) || self.flexible(ty, seen),
            StackNode::Link(next) => self.flexible_stack(next, seen),
            _ => false,
        }
    }

    fn prefix_len(&self, current: StackId) -> usize {
        self.split_stack(current).1.len()
    }

    fn error(&self, span: Span, error: Error) -> Diagnostic {
        Diagnostic::new(span, error)
    }
}

/// Modules in an import closure, dependencies first.
/// The closure walk lists the provider first and is not a topological order:
/// a later import can be installed before the superclass it names.
fn dependency_order(known: &[KnownModule]) -> Vec<&Module> {
    let mut by_key = HashMap::new();
    for (index, known_module) in known.iter().enumerate() {
        by_key.insert(file_key(&known_module.origin), index);
    }
    let mut edges = vec![Vec::new(); known.len()];
    for (index, known_module) in known.iter().enumerate() {
        for import in &known_module.module.imports {
            let Some(dep) = by_key.get(&file_key(&import.path)).copied() else {
                continue;
            };
            if dep != index {
                edges[index].push(dep);
            }
        }
    }
    let mut seen = vec![false; known.len()];
    let mut order = Vec::with_capacity(known.len());
    for index in 0..known.len() {
        visit_dependency(index, &edges, &mut seen, &mut order);
    }
    order
        .into_iter()
        .map(|index| &known[index].module)
        .collect()
}

fn visit_dependency(index: usize, edges: &[Vec<usize>], seen: &mut [bool], order: &mut Vec<usize>) {
    if seen[index] {
        return;
    }
    seen[index] = true;
    for dep in &edges[index] {
        visit_dependency(*dep, edges, seen, order);
    }
    order.push(index);
}

/// `Ply/Applicable.ply`, `dist/Ply/Applicable.d.ply`, and `Ply/Applicable`
/// all key as `Applicable`. An interface path has to lose `.d.ply` whole.
/// Stripping `.ply` first leaves `Applicable.d`, and the superclass is missed.
fn file_key(path: &str) -> String {
    let name = path.rsplit(['/', '\\']).next().unwrap_or(path);
    if let Some(stem) = name.strip_suffix(".d.ply") {
        return stem.to_string();
    }
    name.strip_suffix(".ply").unwrap_or(name).to_string()
}

/// Free type variables in a scheme, in source order. Stack and effect tails
/// are not included: those names live in other spaces.
fn collect_scheme_vars(scheme: &Scheme, names: &mut Vec<String>) {
    for constraint in &scheme.constraints {
        for arg in &constraint.args {
            collect_ty_vars(arg, names);
        }
    }
    for item in scheme
        .effect
        .input
        .items
        .iter()
        .chain(&scheme.effect.output.items)
    {
        collect_ty_vars(item, names);
    }
}

/// Free type variables in an instance head, in source order.
fn collect_ty_vars(ty: &Type, names: &mut Vec<String>) {
    match ty {
        Type::Var(name) => {
            if !names.iter().any(|have| have == name) {
                names.push(name.clone());
            }
        }
        Type::Ctor(_) => {}
        Type::App(head, args) => {
            collect_ty_vars(head, names);
            for arg in args {
                collect_ty_vars(arg, names);
            }
        }
        Type::Fun(effect) => {
            for item in effect.input.items.iter().chain(&effect.output.items) {
                collect_ty_vars(item, names);
            }
        }
    }
}

impl Scope {
    fn new() -> Self {
        Self {
            tys: HashMap::new(),
            tails: HashMap::new(),
            effects: HashMap::new(),
            implicit_effect: None,
            quantified_tys: Vec::new(),
            quantified_tails: Vec::new(),
            quantified_effects: Vec::new(),
            nested: false,
        }
    }
}

impl Default for Subst {
    fn default() -> Self {
        Self {
            ty: HashMap::new(),
            stack: HashMap::new(),
            effect: HashMap::new(),
        }
    }
}

impl Default for Memo {
    fn default() -> Self {
        Self {
            ty: HashMap::new(),
            stack: HashMap::new(),
            effect: HashMap::new(),
        }
    }
}

enum EffectEnd {
    Flex(EffectId),
    Skolem(EffectId),
}

fn format_effect(labels: &[String], tail: Option<&str>) -> String {
    if labels.is_empty() && tail.is_none() {
        return "{}".to_string();
    }
    let mut out = String::from("{ ");
    out.push_str(&labels.join(", "));
    if let Some(name) = tail {
        if !labels.is_empty() {
            out.push(' ');
        }
        out.push_str("| ");
        out.push_str(name);
    }
    out.push_str(" }");
    out
}

enum Bottom {
    Empty,
    Hidden,
    Open,
    Named(String),
}

fn hidden_in_scheme(module: &Module, scheme: &Scheme) -> Option<String> {
    for constraint in &scheme.constraints {
        for arg in &constraint.args {
            if let Some(name) = hidden_type(module, arg) {
                return Some(name);
            }
        }
    }
    for ty in scheme
        .effect
        .input
        .items
        .iter()
        .chain(&scheme.effect.output.items)
    {
        if let Some(name) = hidden_type(module, ty) {
            return Some(name);
        }
    }
    None
}

/// `name` is a type or synonym declared in this module and absent from `@`.
fn hidden_type(module: &Module, ty: &Type) -> Option<String> {
    match ty {
        Type::Var(_) => None,
        Type::Ctor(name) => hidden_local(module, name),
        Type::App(head, args) => hidden_type(module, head)
            .or_else(|| args.iter().find_map(|arg| hidden_type(module, arg))),
        Type::Fun(effect) => hidden_in_stacks(module, effect),
    }
}

fn hidden_in_stacks(module: &Module, effect: &StackEffect) -> Option<String> {
    effect
        .input
        .items
        .iter()
        .chain(&effect.output.items)
        .find_map(|ty| hidden_type(module, ty))
}

fn hidden_local(module: &Module, name: &str) -> Option<String> {
    let local = module.items.iter().any(|item| match item {
        Item::Data(data) => data.name == name,
        Item::Synonym(synonym) => synonym.name == name,
        _ => false,
    });
    if local && !type_is_public(module, name) {
        Some(name.to_string())
    } else {
        None
    }
}

fn place_def(place: &Place) -> Def {
    Def {
        span: place.span,
        name_span: place.name_span,
        vis: Vis::PUBLIC,
        name: place.name.clone(),
        scheme: Scheme {
            vars: Vec::new(),
            constraints: Vec::new(),
            effect: StackEffect {
                input: Stack {
                    tail: StackTail::Empty,
                    items: Vec::new(),
                },
                output: Stack {
                    tail: StackTail::Empty,
                    items: vec![place.ty.clone()],
                },
                effects: None,
            },
        },
        body: place.body.clone(),
        clauses: Vec::new(),
        doc: place.doc.clone(),
    }
}

fn unready_mention(
    terms: &[Term],
    unready: &HashSet<String>,
    graph: &HashMap<String, BTreeSet<String>>,
) -> Option<(Span, String)> {
    for term in terms {
        match &term.node {
            TermNode::Word(name) | TermNode::PlaceSet(name) | TermNode::PlaceBind(name)
                if unready.contains(name) =>
            {
                return Some((term.span, name.clone()));
            }
            TermNode::Word(name) => {
                if let Some(places) = graph.get(name) {
                    if let Some(place) = places.iter().find(|place| unready.contains(*place)) {
                        return Some((term.span, place.clone()));
                    }
                }
            }
            TermNode::Quote(inner) | TermNode::Array(inner) => {
                if let Some(found) = unready_mention(inner, unready, graph) {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

/// Places a word can reach through its body and the words it calls.
fn place_graph(module: &Module) -> HashMap<String, BTreeSet<String>> {
    let place_names: HashSet<String> = module
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Place(place) => Some(place.name.clone()),
            _ => None,
        })
        .collect();
    let mut direct: HashMap<String, (BTreeSet<String>, BTreeSet<String>)> = HashMap::new();
    for item in &module.items {
        let Item::Def(def) = item else {
            continue;
        };
        let mut places = BTreeSet::new();
        let mut calls = BTreeSet::new();
        collect_place_uses(&def.body, &place_names, &mut places, &mut calls);
        for clause in &def.clauses {
            collect_place_uses(&clause.body, &place_names, &mut places, &mut calls);
        }
        direct.insert(def.name.clone(), (places, calls));
    }
    let mut graph = HashMap::new();
    for name in direct.keys() {
        let mut seen = HashSet::new();
        let mut found = BTreeSet::new();
        walk_places(name, &direct, &mut seen, &mut found);
        graph.insert(name.clone(), found);
    }
    graph
}

fn walk_places(
    name: &str,
    direct: &HashMap<String, (BTreeSet<String>, BTreeSet<String>)>,
    seen: &mut HashSet<String>,
    found: &mut BTreeSet<String>,
) {
    if !seen.insert(name.to_string()) {
        return;
    }
    let Some((places, calls)) = direct.get(name) else {
        return;
    };
    found.extend(places.iter().cloned());
    let calls: Vec<String> = calls.iter().cloned().collect();
    for call in calls {
        walk_places(&call, direct, seen, found);
    }
}

fn collect_place_uses(
    terms: &[Term],
    place_names: &HashSet<String>,
    places: &mut BTreeSet<String>,
    calls: &mut BTreeSet<String>,
) {
    for term in terms {
        match &term.node {
            TermNode::Word(name) | TermNode::PlaceSet(name) | TermNode::PlaceBind(name)
                if place_names.contains(name) =>
            {
                places.insert(name.clone());
            }
            TermNode::Word(name) => {
                calls.insert(name.clone());
            }
            TermNode::Quote(inner) | TermNode::Array(inner) => {
                collect_place_uses(inner, place_names, places, calls);
            }
            _ => {}
        }
    }
}

fn known_at<'a>(known: &'a [KnownModule], origin: &str) -> Option<&'a KnownModule> {
    known
        .iter()
        .find(|known_module| known_module.origin == origin)
}

fn instance_key(known_module: &KnownModule) -> String {
    if known_module.module_key.is_empty() {
        known_module.origin.clone()
    } else {
        known_module.module_key.clone()
    }
}

fn module_has_public(module: &Module, name: &str) -> bool {
    crate::surface::own_public_names(module)
        .iter()
        .any(|have| have == name)
}

/// `name` is on the surface an importer can ask for. A list that omits it is closed.
fn name_on_surface(module: &Module, name: &str) -> bool {
    match &module.exports {
        Exports::List(list) => list.has(name),
        Exports::Closed => false,
    }
}

/// The `@` token, or a zero-width span at the start when the file has no list.
fn public_mark(module: &Module) -> Span {
    match &module.exports {
        Exports::List(list) => list.span,
        Exports::Closed => Span::new(module.span.start as usize, module.span.start as usize),
    }
}

fn type_is_public(module: &Module, name: &str) -> bool {
    match &module.exports {
        Exports::List(list) => list.has(name),
        Exports::Closed => false,
    }
}

/// Names of `origin` an importer can ask for. That is the `@` list.
fn surface_names(origin: &str, known: &[KnownModule]) -> Vec<String> {
    let mut names = Vec::new();
    let mut seen = HashSet::new();
    let mut stack = HashSet::new();
    collect_surface(origin, known, &mut names, &mut seen, &mut stack);
    names
}

fn collect_surface(
    origin: &str,
    known: &[KnownModule],
    names: &mut Vec<String>,
    seen: &mut HashSet<String>,
    stack: &mut HashSet<String>,
) {
    if !stack.insert(origin.to_string()) {
        return;
    }
    let Some(known_module) = known_at(known, origin) else {
        stack.remove(origin);
        return;
    };
    match &known_module.module.exports {
        Exports::List(list) => {
            for item in &list.names {
                if seen.insert(item.name.clone()) {
                    names.push(item.name.clone());
                }
            }
        }
        Exports::Closed => {}
    }
    stack.remove(origin);
}

fn find_class_item<'a>(module: &'a Module, name: &str) -> Option<&'a Class> {
    module.items.iter().find_map(|item| match item {
        Item::Class(class) if class.name == name => Some(class),
        _ => None,
    })
}

impl SynBody {
    fn from(synonym: &Synonym, open: bool) -> Self {
        Self {
            params: synonym.params.clone(),
            rhs: synonym.rhs.clone(),
            open,
        }
    }
}

fn subst_type(ty: &Type, params: &[String], args: &[Type]) -> Type {
    match ty {
        Type::Var(name) => params
            .iter()
            .position(|param| param == name)
            .map(|index| args[index].clone())
            .unwrap_or_else(|| ty.clone()),
        Type::Ctor(_) => ty.clone(),
        Type::App(head, app_args) => Type::App(
            Box::new(subst_type(head, params, args)),
            app_args
                .iter()
                .map(|arg| subst_type(arg, params, args))
                .collect(),
        ),
        Type::Fun(effect) => Type::Fun(Box::new(StackEffect {
            input: subst_stack(&effect.input, params, args),
            output: subst_stack(&effect.output, params, args),
            effects: effect.effects.clone(),
        })),
    }
}

fn subst_stack(stack: &Stack, params: &[String], args: &[Type]) -> Stack {
    Stack {
        tail: stack.tail.clone(),
        items: stack
            .items
            .iter()
            .map(|ty| subst_type(ty, params, args))
            .collect(),
    }
}

fn find_synonym<'a>(module: &'a Module, name: &str) -> Option<&'a Synonym> {
    module.items.iter().find_map(|item| match item {
        Item::Synonym(synonym) if synonym.name == name => Some(synonym),
        _ => None,
    })
}

fn find_data<'a>(module: &'a Module, name: &str) -> Option<&'a crate::ast::Data> {
    module.items.iter().find_map(|item| match item {
        Item::Data(data) if data.name == name => Some(data),
        _ => None,
    })
}

fn data_of_ctor<'a>(module: &'a Module, name: &str) -> Option<&'a crate::ast::Data> {
    module.items.iter().find_map(|item| match item {
        Item::Data(data) if data.ctors.iter().any(|ctor| ctor.name == name) => Some(data),
        _ => None,
    })
}

fn find_def<'a>(module: &'a Module, name: &str) -> Option<&'a crate::ast::Def> {
    module.items.iter().find_map(|item| match item {
        Item::Def(def) if def.name == name => Some(def),
        _ => None,
    })
}

fn find_place<'a>(module: &'a Module, name: &str) -> Option<&'a Place> {
    module.items.iter().find_map(|item| match item {
        Item::Place(place) if place.name == name => Some(place),
        _ => None,
    })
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

#[cfg(test)]
mod tests {
    use super::check;
    use crate::parser::parse;
    use crate::paths::ParseMode;

    fn check_source(source: &str, mode: ParseMode) -> Result<(), String> {
        let module = parse(source, mode).map_err(|error| error.message)?;
        check(&module).map_err(|error| error.message)
    }

    fn ok(body: &str) {
        check_source(body, ParseMode::Source).unwrap_or_else(|error| panic!("{error}\n{body}"));
    }

    fn err(body: &str, message: &str) {
        let got = check_source(body, ParseMode::Source).expect_err(body);
        assert_eq!(got, message, "{body}");
    }

    fn checks(body: &str) -> String {
        format!("{}{body}", super::SERVICE_CHECKS)
    }

    #[test]
    fn checks_the_maybe_example() {
        let source = "; Maybe a = Nothing | Just a\n\n: fromMaybe ( a (Maybe a) -- a )\n  (Nothing ..) ->\n  (Just ..) -> nip\n\n: mapMaybe ( (Maybe a) (a -- b) -- (Maybe b) )\n  (Nothing ..) q -> q drop Nothing\n  (Just x) q -> x q call Just\n";
        check_source(source, ParseMode::Source).unwrap_or_else(|error| panic!("{error}\n{source}"));
    }

    #[test]
    fn named_fields_of_one_constructor() {
        ok("; Pair a b = Pair frs : a, snd : b\n\n: frs ( a b. (Pair a b) -- a )\n  frs>>\n");
        ok("; Entry = Entry id : Num, at : Num\n\n: get ( Entry -- Num )\n  at>>\n");
        ok("; Entry = Entry id : Num, at : Num\n\n: set ( Entry Num -- Entry )\n  >>at\n");
        ok("; Entry = Entry id : Num, at : Num\n\n: shift ( Entry -- Entry )\n  dup at>> over id>> drop >>at\n");
        ok("; Entry = Entry id : Num, at : Num\n\n: taken ( Entry Bool -- Num )\n  [ at>> ] [ id>> ] if\n");
        err(
            "; Shape = Circle Num | Rect w : Num, h : Num\n\n: width ( Shape -- Num )\n  w>>\n",
            "field w is not the same on every constructor",
        );
        err(
            "; Effect a = Effect ( -- a )\n\n: act ( a. (Effect a) -- ( -- a ) )\n  act>>\n",
            "Effect has no field act",
        );
        err(
            "; Entry = Entry id : Num, at : Num\n\n: city ( Entry -- Str )\n  city>>\n",
            "Entry has no field city",
        );
    }

    #[test]
    fn builtins_match_dip_and_if() {
        ok(": double ( Int -- Int )\n  dup drop");
        ok(": swapped ( a b. a b -- b a )\n  swap");
        ok(": nipped ( a b. a b -- b )\n  nip");
        ok(": overed ( a b. a b -- a b a )\n  over");
        ok(": wrap ( a. a -- (-- a) )\n  quote");
        ok(": held ( a. a -- a )\n  [ ] dip");
        ok(": held2 ( a b. a b -- a b )\n  [ ] dip");
        ok(": chosen ( a. a a Bool -- a )\n  [ nip ] [ nip ] if");
        ok(": either ( a. a a Bool -- a )\n  [ drop ] [ nip ] if");
        ok(": from_just ( a. a (Maybe a) -- a )\n  (Nothing ..) ->\n  (Just x) -> drop x\n\n; Maybe a = Nothing | Just a");
        ok(": fact ( Int -- Int )\n  fact");
        ok(": even ( Int -- Bool )\n  odd\n\n: odd ( Int -- Bool )\n  even");
        ok(": flag ( -- Bool )\n  true");
        ok(": label ( -- Str )\n  \"hi\"");
        ok(": half ( (Num) (Num) -- Num )\n  drop");
        ok(": unit_value ( -- Unit )\n  unit");
        ok(": match_unit ( Unit -- Int )\n  unit -> 1n");
        ok(": maybe_int ( (Maybe Int) -- Int )\n  (Nothing ..) -> 0n\n  (Just ..) ->\n\n; Maybe a = Nothing | Just a");
        ok(": foreign add ( (Int) (Int) -- Int )\n\n: use ( (Int) (Int) -- Int )\n  add");
        ok(": ignore_quote ( a. a -- a )\n  [ drop ] drop");
        ok(": run_dup ( a. a -- a a )\n  [ dup ] call");
        ok(": run_drop ( a. a -- )\n  [ drop ] call");
    }

    #[test]
    fn stack_words_follow_factor() {
        ok(": r ( a b c. a b c -- b c a )\n  rot");
        ok(": r ( a b c. a b c -- c a b )\n  unrot");
        ok(": r ( a b. a b -- a a b )\n  dupd");
        ok(": r ( a b c. a b c -- b a c )\n  swapd");
        ok(": r ( a b c. a b c -- a b c a )\n  pick");
        ok(": r ( a b. a b -- b a b )\n  tuck");
        ok(": r ( a b. a b -- a b a b )\n  dup2");
        ok(": r ( a b. a b -- )\n  drop2");
        ok(": r ( a b c. a b c -- c )\n  nip2");
        ok(": r ( a b c d. a b c d -- c d a b )\n  swap2");
        ok(": r ( a b c d. a b c d -- a b c d a b )\n  over2");
        ok(": r ( a b. a b -- a b )\n  [ ] dip2");
        ok(": r ( a b c. a b c -- a b c )\n  [ ] dip3");
        ok(": r ( a. a (a -- b) -- b a )\n  keep");
        ok(": r ( a b. a b (a b -- c) -- c a b )\n  keep2");
        ok(": r ( a. a (a -- b) (a -- c) -- b c )\n  bi");
        ok(": r ( a. a (a -- b) (a -- c) (a -- d) -- b c d )\n  tri");
        ok(": r ( a b. a b (a -- c) (b -- d) -- c d )\n  bis");
        ok(": r ( a. a a (a -- b) -- b b )\n  bia");
        ok(": r ( a. a (a -- b) -- ( -- b) )\n  cons");
        ok(": test ( a (a -- Bool) -- a (a -- Bool) Bool )\n  dup2 call");
        ok(": testLiteral ( a -- a (a -- Bool) Bool )\n  [ drop true ] dup2 call");

        ok(": testCons ( a (a -- Bool) -- Bool )\n  cons call");
        ok(": testConsCopy ( a (a -- Bool) -- ( -- Bool ) Bool )\n  cons dup call");
        ok(": testConsTwice ( a (a -- Bool) -- Bool Bool )\n  cons dup call swap call");

        ok(": r ( a b. b (a b -- c) -- (a -- c) )\n  cons");
        ok(": r ( a. a -- ( -- a) )\n  [ ] cons");
        ok(": r ( a. a -- ( -- a Num) )\n  [ 1 ] cons");
        err(
            ": bad ( a. (a -- b) -- ( -- b) )\n  cons",
            "stack underflow",
        );
        ok(
            ": foreign nmul ( Num Num -- Num )\n: foreign nadd ( Num Num -- Num )\n\n: both ( Num -- Num Num )\n  [ 2 nmul ] [ 3 nadd ] bi",
        );
        err(": bad ( a. a -- a )\n  rot", "stack underflow");
        err(
            ": bad ( Num -- Num )\n  [ dup ] [ drop ] bi",
            "occurs check failed",
        );
    }

    #[test]
    fn a_second_check_repeats_the_first() {
        let bad = ": bad ( Str -- Int )\n  dup drop";
        err(bad, "type mismatch: expected Int, found Str");
        err(bad, "type mismatch: expected Int, found Str");
        ok(": double ( Int -- Int )\n  dup drop");
        ok(": double ( Int -- Int )\n  dup drop");
    }

    #[test]
    fn rejects_the_spec_errors() {
        err(": bad ( ..s -- ..s )\n  drop", "stack underflow");
        err(": bad ( ..s -- ..s )\n  [ dup ] call", "stack underflow");
        err(
            ": bad ( Str -- Int )\n  dup drop",
            "type mismatch: expected Int, found Str",
        );
        err(
            "; Maybe a = Nothing | Just a\n\n: bad ( a. a (Maybe a) -- a )\n  (Nothing ..) ->",
            "non-exhaustive match: Just",
        );
        err(
            ": bad ( ..s -- ..s )\n  [ [ dup ] call ] drop",
            "quotation arity is not known",
        );
        ok(": run ( a b. a (a -- b) -- b )\n  [ call ] call");
        err(
            "; Person = Person name : Str, name : Int\n",
            "duplicate field name",
        );
        err(
            ": bad ( Int -- Int )\n  name>>",
            "type mismatch: expected a data type, found Int",
        );
        err(": bad ( Int -- Int )\n  nope", "undefined word nope");
        err(
            ": dup ( Int -- Int )\n  dup drop",
            "cannot redefine builtin dup",
        );
        err("; Int = Int", "cannot redefine builtin Int");
        err(
            ": bad ( Int -- Num )\n  dup drop",
            "type mismatch: expected Num, found Int",
        );
        err(
            ": bad ( Num -- Int )\n  dup drop",
            "type mismatch: expected Int, found Num",
        );
        err(
            ": bad ( Int -- Int ! {} )\n  dup drop",
            "unexpected character",
        );
        err(
            ": bad ( a b. a -- b )\n  dup drop",
            "type mismatch: expected b, found a",
        );
        err(
            ": bad ( (Int Int) -- Int )\n  drop",
            "type constructor Int expects 0 arguments",
        );
        err(
            "; Maybe a = Nothing | Just a\n\n: bad ( Maybe -- Maybe )\n  drop",
            "type constructor Maybe expects 1 argument",
        );
        err(
            ": bad ( a b f. (a -- b) (f a) -- (f b) )\n  drop",
            "type mismatch: expected (f b), found (.._ a -- .._ b)",
        );
        err(": bad ( Foo -- Foo )\n  drop", "undefined type Foo");
        ok(": id ( a -- a )\n  dup drop");
        err("; Box = Mk a", "type variable a is not quantified");
        err(": bad ( a. a -- a a )\n  [ dup ] dip", "stack underflow");
        err(
            ": bad ( Int -- Int )\n  (Nothing ..) ->",
            "type mismatch: expected a data type, found Int",
        );
        err(
            "; Maybe a = Nothing | Just a\n\n; Either a b = Left a | Right b\n\n: bad ( a. (Maybe a) -- a )\n  (Left ..) ->\n  (Nothing ..) ->\n  (Just ..) ->",
            "constructor Left is not a constructor of Maybe",
        );
        err(
            "; Maybe a = Nothing | Just a\n\n: bad ( a. (Maybe a) -- a )\n  (Nothing ..) ->\n  (Nothing ..) ->\n  (Just ..) ->",
            "redundant pattern",
        );
        err(
            "; Maybe a = Nothing | Just a\n\n: bad ( a. (Maybe a) -- a )\n  (Nothing x) ->\n  (Just ..) ->",
            "Nothing has no field x",
        );
        err(
            "; Maybe a = Nothing | Just a\n\n: bad ( a. (Maybe a) -- a )\n  (Nothing ..) ->\n  (Just x y) -> drop",
            "pattern Just expects 1 field",
        );
    }

    #[test]
    fn a_constructor_check_keeps_the_value() {
        ok("\
; Response = Sent status : Num, headers : Str, body : Str | Redirect status : Num, headers : Str, location : Str | Failure status : Num, headers : Str, message : Str
; Option a = None | Some a
; Entry = Entry id : Num, at : Num
; Effect a = Effect ( -- a )
; Cancel == Cancel (Effect Unit)
; Side = Left Str | Right Str

: emptied ( Response -- Response )
  Sent -> \"\" >>body
  Redirect ->
  Failure ->

: bodyOf ( Response -- Str )
  Sent -> body>>
  Redirect -> location>>
  Failure -> message>>

: headersOf ( Response -- Str )
  headers>>

: setStatus ( Response Num -- Response )
  >>status

: atOf ( (Option Entry) -- (Option Num) )
  (None ..) -> None
  (Some ..) -> at>> Some

: stop ( Cancel -- (Effect Unit) )
  (Cancel ..) ->

: again ( Response -- Response )
  (Sent ..) -> Sent
  (Redirect ..) -> Redirect
  (Failure ..) -> Failure

: named ( Response -- Str )
  (Sent headers) -> headers
  (Redirect location) -> location
  (Failure message) -> message

: one ( a. a (Option a) -- a )
  spare (Some text) -> text
  spare (None ..) -> spare

: nested ( (Option Side) -- Str )
  (Some (Right text)) -> text
  (Some (Left text)) -> text
  (None ..) -> \"\"

: kept ( Str Response -- Response )
  code reply -> reply

: copied ( Response -- Str Str )
  Sent -> dup body>> swap body>>
  Redirect -> location>> dup
  Failure -> message>> dup
");
        ok("\
; Person = Person name : Str, age : Num

: swapped ( Person -- Num Str )
  (Person age name) -> age name
");
        ok("\
; Age == Age Num

: kept ( Age -- Age )
  Age ->

: years ( Age -- Num )
  (Age ..) ->
");
        err(
            "; Page = Page id : Num, paths : Str\n\n: bad ( Page -- Num )\n  (Page a) -> a\n",
            "Page has no field a",
        );
        err(
            "; Page = Page id : Num, paths : Str\n\n: bad ( Page -- Page )\n  (Page) ->\n",
            "pattern Page needs a field name or ..",
        );
        err(
            "; Option a = None | Some a\n\n: bad ( a. (Option a) -- a )\n  (None a) -> a\n",
            "None has no field a",
        );
        err(
            &checks("; Option a = None | Some a\n\n: bad ( a. (Option a) -- a )\n  (Some (Array Num)) ->\n"),
            "non-exhaustive match: None, Some",
        );
        err(
            &checks(
                "; Option a = None | Some a\n\n: bad ( a. (Option a) -- a )\n  (Some Array) ->\n",
            ),
            "non-exhaustive match: None, Some",
        );
        err(
            "; Response = Sent status : Num, body : Str | Failure code : Num, message : Str\n\n: bad ( Response -- Str )\n  [ body>> ] call\n",
            "field body is not the same on every constructor",
        );
        err(
            "; Response = Sent status : Num, body : Str | Failure code : Num, message : Str\n\n: bad ( Response -- Str )\n  Sent -> [ body>> ] call\n  (Failure ..) -> \"\"\n",
            "field body is not the same on every constructor",
        );
        err(
            "; Response = Sent status : Num, body : Str | Failure code : Num, body : Num\n\n: bad ( Response -- Str )\n  body>>\n",
            "field body is not the same on every constructor",
        );
    }

    #[test]
    fn a_type_test_names_the_array() {
        ok(&checks(
            "\
; Option a = None | Some a

: normalizedItems ( (Option a) -- (Array Num) )
  (Some (Array Num) items) -> items
  (Some (Array Str) _) -> < 0 >
  _ -> drop < >

: strings ( (Option a) -- (Array Str) )
  (Some (Array Str) text) -> text
  _ -> drop < >

: amount ( (Option a) -- Num )
  (Some (Num) n) -> n
  _ -> drop 0

: code ( (Option a) -- Int )
  (Some (Int) n) -> n
  _ -> drop 0n

: anyArray ( (Option a) -- Bool )
  (Some (Array _) _) -> true
  _ -> drop false

: take ( (Option (Array Num)) -- (Array Num) )
  (Some (Array Num) items) -> items
  (None ..) -> < >

: both ( (Option a) -- (Array Num) )
  (Some (Array Num) items) -> items
  (Some (Array Num) _) -> < >
  _ -> drop < >
",
        ));
        ok(&checks(
            "\
; Option a = None | Some a
; Pair a b = Pair frs : a, snd : b
- Time Num

: saved ( (Option (Pair Num Str)) -- (Option (Pair Num Str)) )
  (Some (Pair Num Str) p) -> p Some
  (None ..) -> None

: time ( (Option a) -- Num )
  (Some (Time) n) -> n
  _ -> drop 0
",
        ));
        ok(&checks(
            "\
; Option a = None | Some a
; Person = Person who : (Option Str), age : Num

: years ( Person -- Num )
  (Person (Some _) (Num) n) -> n
  (Person (None ..) _) -> 0

: nested ( Person -- Str )
  (Person (Some name) age) -> age drop name
  (Person (None ..) _) -> \"\"
",
        ));
        err(
            &checks("; Option a = None | Some a\n\n: bad ( (Option a) -- (Array Num) )\n  (Some (Array Num) items) -> items\n"),
            "non-exhaustive match: None, Some",
        );
        err(
            &checks("; Option a = None | Some a\n\n: bad ( (Option (Array Str)) -- (Array Num) )\n  (Some (Array Num) items) -> items\n  (None ..) -> < >\n"),
            "type mismatch: expected (Array Str), found (Array Num)",
        );
        err(
            "; Option a = None | Some a\n\n: bad ( (Option a) -- (Option Num) )\n  (Some (Option Num) value) -> value\n  _ -> None\n",
            "pattern cannot test (Option Num)",
        );
        err(
            "; foreign StrMap a\n; Option a = None | Some a\n\n: bad ( (Option a) -- Num )\n  (Some (StrMap Num) value) -> 0\n  _ -> drop 0\n",
            "no instance for Unary StrMap",
        );
        ok(&checks(
            "; Option a = None | Some a\n\n: seen ( (Option a) -- Num )\n  (Some (Unit) _) -> 0\n  _ -> drop 1\n",
        ));
        err(
            "; Option a = None | Some a\n\n: bad ( (Option a) -- Num )\n  (Some (Array) value) -> 0\n  _ -> drop 0\n",
            "type constructor Array expects 1 argument",
        );
        err(
            "; Option a = None | Some a\n; Side = Left Str | Right Str\n\n: bad ( (Option Side) -- Str )\n  (Some (Right text) extra) -> text\n",
            "pattern Some needs a field name or ..",
        );
        err(
            &checks("; Option a = None | Some a\n\n: bad ( (Option (Array Num)) -- (Array Num) )\n  (Some (Array Num) items) -> items\n  (Some (Array Num) items) -> items\n  (None ..) -> < >\n"),
            "redundant pattern",
        );
    }

    #[test]
    fn a_type_test_spills_the_value() {
        ok(&checks(
            "\
; Option a = None | Some a
; Pair a b = Pair frs : a, snd : b
; Age == Age Num

: amount ( (Option a) -- Num )
  (Some (Num) ..) ->
  _ -> drop 0

: items ( (Option a) -- (Array Num) )
  (Some (Array Num) ..) ->
  _ -> drop < >

: halves ( a b. (Pair a b) -- Num Str )
  (Pair (Num) .. (Str) ..) ->
  _ -> drop 0 \"\"

: take ( (Option Num) -- Num )
  (Some (Num) ..) ->
  (None ..) -> 0

: years ( Age -- Num )
  (Age (Num) ..) ->

: checked ( (Option a) -- Num )
  (Some (Num) _) -> 1
  _ -> drop 0

: plain ( a. a (Option a) -- a )
  spare (Some ..) -> spare drop
  spare (None ..) -> spare
",
        ));
        err(
            &checks(
                "; Option a = None | Some a\n\n: bad ( (Option a) -- Num )\n  (Some (Num) ..) ->\n",
            ),
            "non-exhaustive match: None, Some",
        );
        err(
            "; Pair a b = Pair frs : a, snd : b\n\n: bad ( a b. (Pair a b) -- Num )\n  (Pair (Num) ..) -> 0\n",
            "pattern Pair needs a field name or ..",
        );
        err(
            "; Option a = None | Some a\n; Side = Left Str | Right Str\n\n: bad ( (Option Side) -- Str )\n  (Some (Right text) ..) -> text\n",
            "pattern Some needs a field name or ..",
        );
        err(
            "; Pair a b = Pair frs : a, snd : b\n\n: bad ( a b. (Pair a b) -- a )\n  (Pair x ..) -> x\n",
            "expected pattern",
        );
        err(
            "; Option a = None | Some a\n\n: bad ( (Option a) -- Num )\n  (Some (Num) n ..) -> n\n  _ -> drop 0\n",
            "expected pattern",
        );
        err(
            "; Option a = None | Some a\n\n: bad ( (Option a) -- Num )\n  (Some (Num) .. ..) ->\n  _ -> drop 0\n",
            "expected pattern",
        );
        err(
            "; Option a = None | Some a\n\n: bad ( (Option a) -- Num )\n  (Some (Array (Num) ..) xs) -> 0\n  _ -> drop 0\n",
            "pattern cannot test that pattern",
        );
    }

    #[test]
    fn a_shape_specializes_only_its_arm() {
        ok(&checks(
            "\
: held ( a. a -- a )
  Num ->
  x -> x

: fromNum ( -- Num )
  1 held

: fromStr ( -- Str )
  \"hi\" held

: foreign nadd ( Num Num -- Num )

: sum ( a. a a -- a )
  x Num -> x nadd
  x y -> x

: two ( -- Num )
  1 2 sum

: text ( -- Str )
  \"a\" \"b\" sum
",
        ));
        ok(&checks(
            "\
; Option a = None | Some a

: chosen ( a. a (Option a) -- a )
  spare (Some (Num) n) -> n
  spare (Some x) -> x
  spare (None ..) -> spare

: fromNum ( -- Num )
  0 1 Some chosen

: fromStr ( -- Str )
  \"z\" \"hi\" Some chosen
",
        ));
        err(
            &checks("; Option a = None | Some a\n\n: bad ( a. a (Option a) -- a )\n  spare (Some (Num) n) -> n\n  spare (Some x) -> x\n  spare (None ..) -> 0\n"),
            "type mismatch: expected a, found Num",
        );
        ok(&checks(
            "\
& Foldable f
  fold ( (f a) b (b a -- b) -- b )

: foreign foldArray ( (Array a) b (b a -- b) -- b )
: foreign size_array ( (Array a) -- Num )

# Foldable Array
  fold = foldArray

: size ( Foldable f => (f a) -- Num )
  Array -> size_array
  _ -> 0 [ drop ] fold

: counted ( (Array Num) -- Num )
  size

: take ( f a. (f a) -- (Array Num) )
  (Array Num) ->
  _ -> drop < >
",
        ));
        err(
            &checks("& Foldable f\n  fold ( (f a) b (b a -- b) -- b )\n\n: foreign foldArray ( (Array a) b (b a -- b) -- b )\n\n# Foldable Array\n  fold = foldArray\n\n: bad ( Foldable f => (f a) -- Num )\n  Array -> drop 0\n  _ -> fold\n"),
            "type mismatch: expected (.._ _ _ -- .._ _), found (f a)",
        );
        err(
            &checks("; Option a = None | Some a\n\n: bad ( a. (Option a) -- a )\n  Array ->\n  x -> x\n"),
            "type mismatch: expected (Option a), found (Array _)",
        );
        err(
            "; foreign StrMap a\n\n: bad ( a. (StrMap a) -- a )\n  StrMap ->\n  x -> x\n",
            "no instance for Unary StrMap",
        );
        ok(&checks(
            "\
: id ( Num -- Num )
  1 -> 1
  Num ->

: flag ( Bool -- Bool )
  Bool ->

: nothing ( Unit -- Unit )
  Unit ->

: same ( (Array a) -- (Array a) )
  Array ->
",
        ));
        err(
            &checks(": bad ( a. a -- a )\n  Num ->\n"),
            "non-exhaustive match: _",
        );
        err(
            &checks(": bad ( Num -- Num )\n  Num ->\n  _ -> drop 0\n"),
            "redundant pattern",
        );
        err(
            &checks(": foreign size_array ( (Array a) -- Num )\n\n: bad ( a. a -- Num )\n  (Array x) -> x\n  _ -> drop 0\n"),
            "undefined word x",
        );
        ok(&checks(
            "\
: foreign size_array ( (Array a) -- Num )

: size ( a. a -- Num )
  (Array _) -> size_array
  _ -> drop 0
",
        ));
        err(
            &checks(": bad ( a. a -- a )\n  Num ->\n  Num ->\n  _ ->\n"),
            "redundant pattern",
        );
        ok(&checks(
            "\
: kind ( a. a -- Num )
  Num -> drop 1
  Str -> drop 2
  _ -> drop 0
",
        ));
        err(
            ": bad ( a. a -- Bool )\n  checkNullary\n",
            "ambiguous constraint Nullary _",
        );
        err(
            "; foreign Buffer\n\n: bad ( a. a -- a )\n  Buffer ->\n  _ ->\n",
            "no instance for Nullary Buffer",
        );
        err(
            "; foreign Hub a\n; Option a = None | Some a\n\n: bad ( a. (Option a) -- Num )\n  (Some (Hub Num) value) -> 0\n  _ -> drop 0\n",
            "no instance for Unary Hub",
        );
        err(
            "; foreign Map k a\n; Option a = None | Some a\n\n: bad ( a. (Option a) -- Num )\n  (Some (Map Str) value) -> 0\n  _ -> drop 0\n",
            "type constructor Map expects 2 arguments",
        );
        err(
            "; foreign Map k a\n; Option a = None | Some a\n\n: bad ( a. (Option a) -- Num )\n  (Some (Map Str Num) value) -> 0\n  _ -> drop 0\n",
            "no instance for Binary Map",
        );
        ok(&checks(
            "\
; foreign Buffer
: foreign isBuffer ( b. b -- Bool )
: foreign sizeBuffer ( Buffer -- Num )
# Nullary Buffer
  checkNullary = isBuffer

: bytes ( b. b -- Num )
  Buffer -> sizeBuffer
  Array -> drop 0
  Num ->
  _ -> drop 0

: held ( a. a -- a )
  Num ->
  _ ->

; foreign Map k a
: foreign isMap ( b. b -- Bool )
: foreign keyMap ( k a. (Map k a) (k -- Bool) -- Bool )
: foreign valMap ( k a. (Map k a) (a -- Bool) -- Bool )
# Binary Map
  checkBinary = isMap
  checkBinary_1 = keyMap
  checkBinary_2 = valMap

: picked ( f a. (f a) -- Num )
  (Map Str Num) -> drop 1
  Map -> drop 2
  _ -> drop 0

: values ( a. (Map Str a) -- Num )
  (Map _ Num) -> drop 1
  _ -> drop 0
",
        ));
    }

    #[test]
    fn fields_read_a_product() {
        ok("; Person = Person name : Str, age : Num\n- Human Person\n\n: older ( Human -- Human )\n  37 >>age\n");
        ok("; Pair a b = Pair frs : a, snd : b\n\n: frs ( (Pair Int Str) -- Int )\n  frs>>\n");
        err(
            ": bad ( a. a -- Str )\n  name>>",
            "type mismatch: expected a data type, found a",
        );
        err(
            "- Time Num\n\n: bad ( Time -- Str )\n  name>>",
            "type mismatch: expected a data type, found Num",
        );
        err(
            ": bad ( Int -- Int )\n  1 >>age",
            "type mismatch: expected a data type, found Int",
        );
        err(
            ": bad ( -- Str )\n  { name: \"Ada\" }",
            "unexpected character",
        );
        err(": bad ( Int -- Int )\n  +city", "unexpected character");
        err(
            "; Person = Person name : Str, age : Num\n\n: bad ( Person -- Str )\n  age>>",
            "type mismatch: expected Str, found Num",
        );
    }

    #[test]
    fn checks_classes() {
        ok("& Show a\n  show ( a -- Str )\n");
        ok("& Eq a\n  eq ( a a -- Bool )\n\n: eqInt ( Int Int -- Bool )\n  drop drop true\n\n# Eq Int\n  eq = eqInt\n\n: use ( Int Int -- Bool )\n  eq\n\n: same ( a. Eq a => a a -- Bool )\n  eq\n\n: useSame ( Int Int -- Bool )\n  same\n\n: eqBool ( Bool Bool -- Bool )\n  drop drop true\n\n# Eq Bool\n  eq = eqBool\n");
        ok("; Maybe a = Nothing | Just a\n\n& Functor f\n  map ( a b. (f a) (a -- b) -- (f b) )\n\n: mapMaybe ( a b. (Maybe a) (a -- b) -- (Maybe b) )\n  (Nothing ..) q -> q drop Nothing\n  (Just x) q -> x q call Just\n\n# Functor Maybe\n  map = mapMaybe\n\n: use ( (Maybe Int) -- (Maybe Int) )\n  [ dup drop ] map\n");
        ok(": idf ( f a. (f a) -- (f a) )\n  dup drop");
        err("# Show Int\n  show = showInt", "undefined class Show");
        err(
            ": bad ( a. Show a => a -- a )\n  dup drop",
            "undefined class Show",
        );
        err(
            "& Eq\n  eq ( Int -- Int )\n",
            "class Eq expects a parameter",
        );
        err(
            "& Eq a\n  eq ( a a -- Bool )\n  differ ( a a -- Bool )\n\n: eqInt ( Int Int -- Bool )\n  drop drop true\n\n# Eq Int\n  eq = eqInt\n",
            "Eq Int is missing method differ",
        );
        err(
            "& Eq a\n  eq ( a a -- Bool )\n  differ ( a a -- Bool )\n\n# Eq Int\n",
            "Eq Int is missing methods eq, differ",
        );
        err(
            "& Eq a\n  eq ( a a -- Bool )\n\n& Show a\n  show ( a -- Str )\n\n# Eq, Show Int\n",
            "Eq Int is missing method eq",
        );
        err(
            "& Eq a\n  eq ( a a -- Bool )\n\n: bad ( Int -- Int )\n  dup drop\n\n# Eq Int\n  eq = bad\n",
            "Eq Int method eq: type mismatch: expected Bool, found Int",
        );
        err(
            "& Eq a\n  eq ( a a -- Bool )\n\n# Eq Int\n  eq = missing\n",
            "Eq Int method eq: undefined word missing",
        );
        ok("& Eq a\n  eq ( a a -- Bool )\n\n: eqInt ( Int Int -- Bool )\n  drop drop true\n\n# Eq Int\n  eq = eqInt\n");
        ok("& Eq a\n  eq ( a a -- Bool )\n\n: foreign eqInt ( Int Int -- Bool )\n\n# Eq Int\n  eq = eqInt\n");
        err(
            "& Eq a\n  eq ( a a -- Bool )\n\n: use ( Str Str -- Bool )\n  eq\n",
            "no instance for Eq Str",
        );
        err(
            "& Eq a\n  eq ( a a -- Bool )\n\n: eqInt ( Int Int -- Bool )\n  drop drop true\n\n# Eq Int\n  eq = eqInt\n\n# Eq Int\n  eq = eqInt\n",
            "incoherent instance Eq Int",
        );
        err(
            "& Eq a\n  eq ( a a -- Bool )\n\n; Maybe a = Nothing | Just a\n\n: eqMaybe ( a. (Maybe a) (Maybe a) -- Bool )\n  drop drop true\n\n# Eq (Maybe a)\n  eq = eqMaybe\n\n# Eq (Maybe Int)\n  eq = eqMaybe\n",
            "incoherent instance Eq (Maybe Int)",
        );
        err(
            "& Eq a\n  eq ( a a -- Bool )\n\n; Maybe a = Nothing | Just a\n\n: eqMaybe ( a. Eq (Maybe a) => (Maybe a) (Maybe a) -- Bool )\n  drop drop true\n\n# Eq (Maybe a)\n  eq = eqMaybe\n\n: use ( (Maybe Int) (Maybe Int) -- Bool )\n  eq\n",
            "cyclic instance: Eq (Maybe Int)",
        );
        err(
            "& Eq a\n  eq ( a a -- Bool )\n\n: eqWeird ( b. Eq b => Int Int -- Bool )\n  drop drop true\n\n# Eq Int\n  eq = eqWeird\n",
            "Eq Int method eq: ambiguous constraint Eq _",
        );
        err(
            "& Neutral a\n  empty ( -- a )\n\n: emptyString ( -- Str )\n  \"\"\n\n# Neutral Str\n  empty = emptyString\n\n: bad ( -- Int )\n  empty drop 1n\n",
            "ambiguous constraint Neutral _",
        );
    }

    #[test]
    fn bang_is_not_syntax() {
        err(
            ": bad ( Int -- Int ! {} )\n  dup drop",
            "unexpected character",
        );
        err(
            ": foreign print ( Str -- ! { console } )\n",
            "unexpected character",
        );
    }

    #[test]
    fn different_branch_effects_fail_the_occurs_check() {
        err(
            ": bad ( a. a Bool -- a )\n  [ drop ] [ dup ] if",
            "occurs check failed",
        );
    }

    #[test]
    fn interface_checks_signatures_only() {
        check_source("language 1\n: id ( a. a -- a )\n", ParseMode::Interface).unwrap();
        check_source(
            "language 1\n: foreign read ( -- Str )\n",
            ParseMode::Interface,
        )
        .unwrap();
        check_source(
            "language 1\n: private hidden ( Int -- Int )\n",
            ParseMode::Interface,
        )
        .unwrap_err();
    }

    #[test]
    fn occurs_check_rejects_a_tail_inside_itself() {
        let mut checker = super::Checker::new();
        let tail = checker.stack_var();
        let ty = checker.ty_var();
        let bigger = checker.stack_cons(tail, ty);
        let message = checker.unify_stack(tail, bigger).unwrap_err();
        assert_eq!(message.message(), "occurs check failed");
    }

    #[test]
    fn a_wild_slot_leaves_the_value() {
        ok(&checks(": kept ( a. a -- a )\n  Num ->\n  _ ->\n: fromNum ( -- Num )\n  1 kept\n: fromStr ( -- Str )\n  \"hi\" kept\n"));
        ok("; Option a = None | Some a\n: peek ( a. (Option a) -- Num )\n  (Some _) -> 0\n  (None ..) -> 1\n");
        err(
            ": bad ( a. a -- Num )\n  _ -> 0\n",
            "type mismatch: expected .._, found a",
        );
    }

    #[test]
    fn a_deep_acyclic_type_is_not_an_occurs_check() {
        let mut ty = "Int".to_string();
        for _ in 0..65 {
            ty = format!("(Maybe {ty})");
        }
        ok(&format!(
            "; Maybe a = Nothing | Just a\n\n: gone ( {ty} -- )\n  drop\n"
        ));
    }

    #[test]
    fn find_ty_follows_a_long_link_chain() {
        let mut checker = super::Checker::new();
        let end = checker.ty_ctor("Int", Vec::new());
        let mut id = end;
        for _ in 0..70 {
            id = checker.push_ty(super::TyNode::Link(id));
        }
        assert_eq!(checker.find_ty(id), end);
    }

    #[test]
    fn flexible_walks_a_deep_type() {
        let mut checker = super::Checker::new();
        let mut ty = checker.ty_ctor("Int", Vec::new());
        for _ in 0..70 {
            ty = checker.ty_ctor("Maybe", vec![ty]);
        }
        assert!(!checker.flexible(ty, &mut super::Seen::default()));
        let mut wrapped = checker.ty_var();
        for _ in 0..70 {
            wrapped = checker.ty_ctor("Maybe", vec![wrapped]);
        }
        assert!(checker.flexible(wrapped, &mut super::Seen::default()));
    }

    #[test]
    fn a_subclass_instance_follows_its_imported_superclass() {
        let comparable = parse(
            "@ Comparable, eq\n\n& Comparable a\n  eq ( a a -- Bool )\n",
            ParseMode::Source,
        )
        .unwrap();
        let ints = parse(
            "@\n~ \"Ply/Comparable\" Comparable\n\n: eqInt ( Int Int -- Bool )\n  drop drop true\n\n# Comparable Int\n  eq = eqInt\n",
            ParseMode::Source,
        )
        .unwrap();
        let hashable = parse(
            "@ Hashable, hash\n~ \"Ply/Comparable\" Comparable\n~ \"Ply/Int\"\n\n& Comparable a => Hashable a\n  hash ( a -- Int )\n\n: hashInt ( Int -- Int )\n  dup drop\n\n# Hashable Int\n  hash = hashInt\n",
            ParseMode::Source,
        )
        .unwrap();
        let consumer = parse(
            "~ \"Ply/Hashable\" hash\n\n: use ( Int -- Int )\n  hash\n",
            ParseMode::Source,
        )
        .unwrap();
        let comparable_known =
            super::KnownModule::new("Ply/Comparable.ply".to_string(), comparable);
        let mut ints_known = super::KnownModule::new("Ply/Int.ply".to_string(), ints);
        ints_known.deps = vec!["Ply/Comparable.ply".to_string()];
        let mut hashable_known =
            super::KnownModule::new("Ply/Hashable.ply".to_string(), hashable.clone());
        hashable_known.deps = vec!["Ply/Comparable.ply".to_string(), "Ply/Int.ply".to_string()];
        let known = vec![hashable_known, comparable_known, ints_known];
        super::check_with_imports(
            &consumer,
            &[super::ResolvedImport {
                provider: &hashable,
                import: &consumer.imports[0],
                known: &known,
            }],
        )
        .unwrap();
    }

    #[test]
    fn a_superclass_module_is_installed_before_the_subclass() {
        let mappable = parse(
            "@ Mappable\n\n& Mappable f\n  map ( a b. (f a) (a -- b) -- (f b) )\n",
            ParseMode::Source,
        )
        .unwrap();
        let applicable = parse(
            "@ Applicable\n~ \"Ply/Mappable\" Mappable\n\n& Mappable f => Applicable f\n  apply ( a b. (f a) (f (a -- b)) -- (f b) )\n",
            ParseMode::Source,
        )
        .unwrap();
        let flat = parse(
            "@ Flatmappable\n~ \"Ply/Applicable\" Applicable\n\n& Applicable f => Flatmappable f\n  flatmap ( a b. (f a) (a -- (f b)) -- (f b) )\n",
            ParseMode::Source,
        )
        .unwrap();
        let consumer = parse("~ \"Ply/Flatmappable\" Flatmappable\n", ParseMode::Source).unwrap();
        let known = vec![
            super::KnownModule::new("Ply/Flatmappable.ply".to_string(), flat.clone()),
            super::KnownModule::new("Ply/Mappable.ply".to_string(), mappable),
            super::KnownModule::new("Ply/Applicable.ply".to_string(), applicable),
        ];
        super::check_with_imports(
            &consumer,
            &[super::ResolvedImport {
                provider: &flat,
                import: &consumer.imports[0],
                known: &known,
            }],
        )
        .unwrap();
    }

    #[test]
    fn an_interface_file_installs_the_superclass_first() {
        let mappable = parse(
            "@ Mappable\n\n& Mappable f\n  map ( a b. (f a) (a -- b) -- (f b) )\n",
            ParseMode::Source,
        )
        .unwrap();
        let applicable = parse(
            "@ Applicable\n~ \"Ply/Mappable\" Mappable\n\n& Mappable f => Applicable f\n  apply ( a b. (f a) (f (a -- b)) -- (f b) )\n",
            ParseMode::Source,
        )
        .unwrap();
        let flat = parse(
            "@ Flatmappable\n~ \"Ply/Applicable\" Applicable\n\n& Applicable f => Flatmappable f\n  flatmap ( a b. (f a) (a -- (f b)) -- (f b) )\n",
            ParseMode::Source,
        )
        .unwrap();
        let consumer = parse("~ \"Ply/Flatmappable\" Flatmappable\n", ParseMode::Source).unwrap();
        let known = vec![
            super::KnownModule::new(
                "/deps/dist/Ply/Flatmappable.d.ply".to_string(),
                flat.clone(),
            ),
            super::KnownModule::new("/deps/dist/Ply/Mappable.d.ply".to_string(), mappable),
            super::KnownModule::new("/deps/dist/Ply/Applicable.d.ply".to_string(), applicable),
        ];
        super::check_with_imports(
            &consumer,
            &[super::ResolvedImport {
                provider: &flat,
                import: &consumer.imports[0],
                known: &known,
            }],
        )
        .unwrap();
    }

    #[test]
    fn an_instance_word_is_not_the_imported_method() {
        let comparable = parse(
            "@ Comparable, eq\n\n& Comparable a\n  eq ( a a -- Bool )\n",
            ParseMode::Source,
        )
        .unwrap();
        let number = parse(
            "~ \"Ply/Comparable\" Comparable\n\n: eq ( Num Num -- Bool )\n  drop drop true\n\n# Comparable Num\n  eq = eq\n",
            ParseMode::Source,
        )
        .unwrap();
        let consumer = parse(
            "~ \"Ply/Comparable\" Comparable, eq\n~ \"Ply/Number\"\n\n: use ( Num Num -- Bool )\n  eq\n",
            ParseMode::Source,
        )
        .unwrap();
        let known_number = vec![
            super::KnownModule::new("Ply/Number.ply".to_string(), number.clone()),
            super::KnownModule::new("Ply/Comparable.ply".to_string(), comparable.clone()),
        ];
        let known_comparable = vec![super::KnownModule::new(
            "Ply/Comparable.ply".to_string(),
            comparable.clone(),
        )];
        super::check_with_imports(
            &consumer,
            &[
                super::ResolvedImport {
                    provider: &comparable,
                    import: &consumer.imports[0],
                    known: &known_comparable,
                },
                super::ResolvedImport {
                    provider: &number,
                    import: &consumer.imports[1],
                    known: &known_number,
                },
            ],
        )
        .unwrap();
    }

    #[test]
    fn imports_are_selective() {
        let provider = parse(
            "@ Maybe, Nothing, Just, fromMaybe\n\n; Maybe a = Nothing | Just a\n\n: fromMaybe ( a. a (Maybe a) -- a )\n  (Nothing ..) ->\n  (Just ..) -> nip\n\n: hidden ( Int -- Int )\n  dup drop\n",
            ParseMode::Source,
        )
        .unwrap();
        let known = vec![super::KnownModule::new(
            "Data/Maybe".to_string(),
            provider.clone(),
        )];
        let check_import = |source: &str| {
            let module = parse(source, ParseMode::Source).unwrap();
            super::check_with_imports(
                &module,
                &[super::ResolvedImport {
                    provider: &provider,
                    import: &module.imports[0],
                    known: &known,
                }],
            )
        };
        check_import(
            "~ \"Data/Maybe\" fromMaybe, Nothing\n\n: use ( Int -- Int )\n  Nothing fromMaybe\n",
        )
        .unwrap();
        let missing_word =
            check_import("~ \"Data/Maybe\" Maybe\n\n: use ( a. -- (Maybe a) )\n  Nothing\n")
                .unwrap_err();
        assert_eq!(missing_word.message, "undefined word Nothing");
        let missing_type =
            check_import("~ \"Data/Maybe\" Nothing\n\n: use ( a. -- (Maybe a) )\n  Nothing\n")
                .unwrap_err();
        assert_eq!(missing_type.message, "undefined type Maybe");
        let hidden = check_import("~ \"Data/Maybe\" hidden\n\n: use ( Int -- Int )\n  hidden\n")
            .unwrap_err();
        assert_eq!(hidden.message, "~ \"Data/Maybe\" does not export hidden");
    }

    #[test]
    fn a_renamed_import_keeps_the_canonical_name() {
        let provider = parse(
            "@ Maybe, Nothing, Just, fromMaybe\n\n; Maybe a = Nothing | Just a\n\n: fromMaybe ( a. a (Maybe a) -- a )\n  (Nothing ..) ->\n  (Just ..) -> nip\n",
            ParseMode::Source,
        )
        .unwrap();
        let known = vec![super::KnownModule::new(
            "Data/Maybe".to_string(),
            provider.clone(),
        )];
        let check_import = |source: &str| {
            let module = parse(source, ParseMode::Source).unwrap();
            super::check_with_imports(
                &module,
                &[super::ResolvedImport {
                    provider: &provider,
                    import: &module.imports[0],
                    known: &known,
                }],
            )
        };
        let alias = check_import(
            "~ \"Data/Maybe\" : Bus\n\n: open ( (Bus:Maybe Int) -- Int )\n  (Bus:Just x) -> x\n  (Bus:Nothing ..) -> 0n\n\n: use ( Int -- Int )\n  Bus:Nothing Bus:fromMaybe\n",
        )
        .unwrap();
        let js = alias.anf.javascript();
        assert!(js.contains(".$$tag === \"Just\""), "{js}");
        assert!(js.contains("Bus$Nothing"), "{js}");
        assert!(js.contains("Bus$fromMaybe"), "{js}");
        assert!(!js.contains(".$$tag === \"Bus"), "{js}");
        let partial = check_import(
            "~ \"Data/Maybe\" : Bus\n\n: open ( (Bus:Maybe Int) -- Int )\n  (Bus:Just x) -> x\n",
        )
        .unwrap_err();
        assert_eq!(partial.message, "non-exhaustive match: Nothing");
        let hidden_type =
            check_import("~ \"Data/Maybe\" : Bus\n\n: use ( a. -- (Maybe a) )\n  Nothing\n")
                .unwrap_err();
        assert_eq!(hidden_type.message, "undefined type Maybe");
        let hidden_word = check_import(
            "~ \"Data/Maybe\" : Bus\n\n: use ( a. a (Bus:Maybe a) -- a )\n  Nothing Bus:fromMaybe\n",
        )
        .unwrap_err();
        assert_eq!(hidden_word.message, "undefined word Nothing");
        let renamed = check_import(
            "~ \"Data/Maybe\" Maybe : Option, Just : Yes, Nothing : No, fromMaybe\n\n: open ( (Option Int) -- Int )\n  (No ..) -> 0n\n  (Yes x) -> x\n\n: make ( Int -- (Option Int) )\n  Yes\n",
        )
        .unwrap();
        let renamed_js = renamed.anf.javascript();
        assert!(
            renamed_js.contains(".$$tag === \"Nothing\""),
            "{renamed_js}"
        );
        assert!(renamed_js.contains("Yes("), "{renamed_js}");
        assert!(!renamed_js.contains(".$$tag === \"Yes\""), "{renamed_js}");
        assert!(!renamed_js.contains(".$$tag === \"No\""), "{renamed_js}");
        check_import(
            "~ \"Data/Maybe\" Maybe, Nothing : a, Nothing : b\n\n: use ( -- (Maybe Int) (Maybe Int) )\n  a b\n",
        )
        .unwrap();
        let module = parse(
            "~ \"Data/Maybe\" : Bus\n~ \"Data/Maybe\" : Bus\n\n: open ( (Bus:Maybe Int) -- Int )\n  (Bus:Nothing ..) -> 0n\n  (Bus:Just x) -> x\n",
            ParseMode::Source,
        )
        .unwrap();
        let duplicate = super::check_with_imports(
            &module,
            &[
                super::ResolvedImport {
                    provider: &provider,
                    import: &module.imports[0],
                    known: &known,
                },
                super::ResolvedImport {
                    provider: &provider,
                    import: &module.imports[1],
                    known: &known,
                },
            ],
        )
        .unwrap_err();
        assert_eq!(duplicate.message, "duplicate definition Bus:Maybe");

        let equal = parse(
            "@ Equal, eq\n\n& Equal a\n  eq ( a a -- Bool )\n",
            ParseMode::Source,
        )
        .unwrap();
        let known_equal = vec![super::KnownModule::new("Equal".to_string(), equal.clone())];
        let caller = parse(
            "~ \"Equal\" Equal : Eq, eq : same\n\n: use ( Eq a => a a -- Bool )\n  same\n",
            ParseMode::Source,
        )
        .unwrap();
        let called = super::check_with_imports(
            &caller,
            &[super::ResolvedImport {
                provider: &equal,
                import: &caller.imports[0],
                known: &known_equal,
            }],
        )
        .unwrap();
        let method_js = called.anf.javascript();
        assert!(method_js.contains(".eq"), "{method_js}");
        assert!(!method_js.contains(".same"), "{method_js}");
    }

    #[test]
    fn a_data_type_keeps_the_file_that_declared_it() {
        let num = parse(
            "@ Box, Mk\n\n; Box a = Mk one : a, two : a\n",
            ParseMode::Source,
        )
        .unwrap();
        let other = parse(
            "@ Box, wrap\n\n; Box a = Box a\n\n: wrap ( a. a -- (Box a) )\n  Box\n",
            ParseMode::Source,
        )
        .unwrap();
        let known_num = vec![super::KnownModule::new("Num.ply".to_string(), num.clone())];
        let known_other = vec![super::KnownModule::new(
            "Other.ply".to_string(),
            other.clone(),
        )];
        let module = parse(
            "~ \"Num\" Mk\n~ \"Other\" wrap\n\n: id ( Int -- Int )\n  dup drop\n",
            ParseMode::Source,
        )
        .unwrap();
        let error = super::check_with_imports(
            &module,
            &[
                super::ResolvedImport {
                    provider: &num,
                    import: &module.imports[0],
                    known: &known_num,
                },
                super::ResolvedImport {
                    provider: &other,
                    import: &module.imports[1],
                    known: &known_other,
                },
            ],
        )
        .unwrap_err();
        assert_eq!(error.message, "duplicate definition Box");

        let twin = parse(
            "@ Box, Mk\n\n; Box a = Mk one : a, two : a\n",
            ParseMode::Source,
        )
        .unwrap();
        let known_twin = vec![super::KnownModule::new(
            "Twin.ply".to_string(),
            twin.clone(),
        )];
        let again = parse(
            "~ \"Num\" Box\n~ \"Twin\" Box\n\n: id ( Int -- Int )\n  dup drop\n",
            ParseMode::Source,
        )
        .unwrap();
        let error = super::check_with_imports(
            &again,
            &[
                super::ResolvedImport {
                    provider: &num,
                    import: &again.imports[0],
                    known: &known_num,
                },
                super::ResolvedImport {
                    provider: &twin,
                    import: &again.imports[1],
                    known: &known_twin,
                },
            ],
        )
        .unwrap_err();
        assert_eq!(error.message, "duplicate definition Box");

        let module = parse(
            "~ \"Num\" Box\n~ \"Num\" Mk\n\n: pair ( a. a a -- (Box a) )\n  Mk\n",
            ParseMode::Source,
        )
        .unwrap();
        super::check_with_imports(
            &module,
            &[
                super::ResolvedImport {
                    provider: &num,
                    import: &module.imports[0],
                    known: &known_num,
                },
                super::ResolvedImport {
                    provider: &num,
                    import: &module.imports[1],
                    known: &known_num,
                },
            ],
        )
        .unwrap();
    }

    #[test]
    fn an_unlisted_type_does_not_enter_the_importer() {
        let element = parse(
            "@ Prop, Mark\n\n; Prop = Mark key : Str, value : Str\n",
            ParseMode::Source,
        )
        .unwrap();
        let child = parse(
            "@ Child\n\n; Mark = Mark host : Int, walk : Int, data : Int\n\n; Child = Child\n",
            ParseMode::Source,
        )
        .unwrap();
        let known_element = vec![super::KnownModule::new(
            "Element".to_string(),
            element.clone(),
        )];
        let known_child = vec![super::KnownModule::new("Child".to_string(), child.clone())];
        let module = parse(
            "~ \"Element\" Prop, Mark\n~ \"Child\" Child\n\n: page ( Str Str -- Prop )\n  Mark\n",
            ParseMode::Source,
        )
        .unwrap();
        super::check_with_imports(
            &module,
            &[
                super::ResolvedImport {
                    provider: &element,
                    import: &module.imports[0],
                    known: &known_element,
                },
                super::ResolvedImport {
                    provider: &child,
                    import: &module.imports[1],
                    known: &known_child,
                },
            ],
        )
        .unwrap();
    }

    #[test]
    fn a_public_scheme_cannot_mention_a_private_type() {
        err(
            "@ show\n\n; Secret = Secret\n\n: show ( Secret -- Secret )\n  dup drop\n",
            "public scheme mentions private Secret",
        );
        ok("@\n\n; Secret = Secret\n\n: show ( Secret -- Secret )\n  dup drop\n");
    }

    #[test]
    fn fields_stay_with_the_constructor() {
        ok("@ Box\n\n; Box a = Mk one : a, two : a\n\n: read ( a. (Box a) -- a )\n  one>>\n");
        let provider = parse(
            "@ Box, Mk\n\n; Box a = Mk one : a, two : a\n",
            ParseMode::Source,
        )
        .unwrap();
        let known = vec![super::KnownModule::new(
            "Data/Box".to_string(),
            provider.clone(),
        )];
        let hidden = parse(
            "~ \"Data/Box\" Box\n\n: read ( a. (Box a) -- a )\n  one>>\n",
            ParseMode::Source,
        )
        .unwrap();
        let error = super::check_with_imports(
            &hidden,
            &[super::ResolvedImport {
                provider: &provider,
                import: &hidden.imports[0],
                known: &known,
            }],
        )
        .unwrap_err();
        assert_eq!(error.message, "fields of Box are private");
        let open = parse(
            "~ \"Data/Box\" Box, Mk\n\n: read ( a. (Box a) -- a )\n  one>>\n",
            ParseMode::Source,
        )
        .unwrap();
        super::check_with_imports(
            &open,
            &[super::ResolvedImport {
                provider: &provider,
                import: &open.imports[0],
                known: &known,
            }],
        )
        .unwrap();
    }

    #[test]
    fn a_data_type_does_not_receive_an_instance() {
        err(
            "\
& Setoid a
  eq ( a a -- Bool )

: eqInt ( Int Int -- Bool )
  drop drop true

# Setoid Int
  eq = eqInt

; Person = Person name : Int, age : Int

: same ( Person Person -- Bool )
  eq
",
            "no instance for Setoid Person",
        );
        err(
            "\
& Show a
  show ( a -- Str )

: showInt ( Int -- Str )
  drop \"n\"

# Show Int
  show = showInt

; Person = Person Int

: shown ( Person -- Str )
  show
",
            "no instance for Show Person",
        );
        err(
            "\
& Setoid a
  eq ( a a -- Bool )

& Setoid a => Ord a
  lte ( a a -- Bool )

: eqInt ( Int Int -- Bool )
  drop drop true

: lteInt ( Int Int -- Bool )
  drop drop true

# Setoid Int
  eq = eqInt

# Ord Int
  lte = lteInt

; Answer = No | Yes Int

: ordered ( Answer Answer -- Bool )
  lte
",
            "no instance for Ord Answer",
        );
        err(
            "\
& Setoid a
  eq ( a a -- Bool )

& Setoid a => Hash a
  hash ( a -- Int )

: eqInt ( Int Int -- Bool )
  drop drop true

: hashInt ( Int -- Int )
  dup drop

# Setoid Int
  eq = eqInt

# Hash Int
  hash = hashInt

; Person = Person name : Int, age : Int

: hashed ( Person -- Int )
  hash
",
            "no instance for Hash Person",
        );
        ok("\
& Show a
  show ( a -- Str )

: showInt ( Int -- Str )
  drop \"n\"

# Show Int
  show = showInt

; Person = Person Int

: showPerson ( Person -- Str )
  drop \"hand\"

# Show Person
  show = showPerson

: shown ( Person -- Str )
  show
");
    }

    #[test]
    fn checks_arrays_strings_and_maps() {
        ok(": none ( -- (Array Int) )\n  <>");
        ok(": nums ( -- (Array Num) )\n  < 1 2 3 >");
        ok(": paired ( -- (Array Num) )\n  < 1 dup >");
        ok(": kept ( -- (Array Num) )\n  < 1 9 drop 2 >");
        ok(": one ( -- Num )\n  1\n\n: two ( -- Num )\n  2\n\n: both ( -- (Array Num) )\n  < one two >");
        ok(": pair ( -- Num Num )\n  1 2\n\n: fromPair ( -- (Array Num) )\n  < pair >");
        ok(": ran ( -- (Array Num) )\n  < [ 1 ] call [ 2 ] call >");
        ok("; Maybe a = Nothing | Just a\n\n: opts ( -- (Array (Maybe Num)) )\n  < 1 Just Nothing >");
        ok(": grid ( -- (Array (Array Num)) )\n  < < 1 dup > < 3 > >");
        ok(": repeat ( Num -- (Array Num) )\n  n -> < n dup >");
        ok(": hidden ( Num -- (Array Num) )\n  drop < 1 >");
        ok(": quotes ( -- (Array (Num -- Num)) )\n  < [ dup drop ] [ dup drop ] >");
        err(": bad ( Num -- (Array Num) )\n  < dup >", "stack underflow");
        err(
            ": pair ( -- Num Str )\n  1 \"a\"\n\n: bad ( -- (Array Num) )\n  < pair >",
            "type mismatch: expected Num, found Str",
        );
        ok("; Person = Person name : Str, age : Num\n\n: person ( -- Person )\n  \"Ada\" 36 Person");
        ok("; Person = Person name : Str, age : Num\n\n: older ( Person -- Person )\n  37 >>age");
        ok(": text ( -- Str )\n  \"ab\"");
        ok("; foreign StrMap a\n\n: hold ( (StrMap Num) -- (StrMap Num) )\n  dup drop");
        err(
            ": bad ( -- (Array Num) )\n  < 1 \"a\" >",
            "type mismatch: expected Num, found Str",
        );
        err(
            "; Person = Person name : Str, age : Num\n\n: bad ( Person -- Person )\n  1 >>city",
            "Person has no field city",
        );
        err("; Array a = Mk a", "cannot redefine builtin Array");
        err(": bad ( Int Int -- Int )\n  iadd", "undefined word iadd");
        err(
            ": bad ( -- (Array Num) )\n  < 1 2 3 > [ dup drop ] amap",
            "undefined word amap",
        );
    }

    #[test]
    fn locals_are_captured_by_quotations() {
        ok(": addToAll ( Num (Array Num) -- (Array Num) )\n  n xs ->\n    xs [ n ] drop\n");
        ok(": curry ( a b c. a (a b -- c) -- (b -- c) )\n  x q ->\n    [ x swap q call ]\n");
        ok(": both ( Int Int -- Int Int )\n  y x ->\n    y x\n");
        ok(": shadow ( Int -- Int )\n  dup -> dup\n");
        ok(": inner ( Int Int -- Int )\n  x n ->\n    x\n    [ n ->\n      n ] call\n\n: quoted ( a b. a b -- b a )\n  [ x y -> y x ] call\n\n: one ( a. a -- a )\n  [ x -> x ] call\n");
        err(
            ": bad ( Int Int -- Int )\n  n n -> n\n",
            "duplicate definition n",
        );
        err(": bad ( -- Int )\n  n -> n\n", "stack underflow");
        err(": bad ( Int -- Int )\n  -> n", "expected term");
        err(": bad ( Int -- Int )\n  [ -> n ]", "expected term");
    }

    #[test]
    fn synonyms_expand_and_newtypes_stay_nominal() {
        ok("; Person = Person name : Str, age : Num\n- Human Person\n\n: older ( Human -- Human )\n  37 >>age\n");
        ok("; Pair a b = Pair left : a, right : b\n- Twin a (Pair a a)\n\n: id ( (Twin Int) -- (Pair Int Int) )\n  dup drop\n");
        ok("- Alias Int\n\n: use ( Alias -- Int )\n  dup drop\n");
        ok("; Maybe a = Nothing | Just a\n- Answer (Maybe Int)\n\n: get ( Answer -- Int )\n  (Nothing ..) -> 0n\n  (Just ..) ->\n");
        ok("& Eq a\n  eq ( a a -- Bool )\n\n; Person = Person name : Str, age : Num\n- Human Person\n\n: eqHuman ( Human Human -- Bool )\n  drop drop true\n\n# Eq Human\n  eq = eqHuman\n\n: same ( Human Human -- Bool )\n  eq\n");
        ok("; Person = Person Str\n- Alias Person\n\n& Eq a\n  eq ( a a -- Bool )\n\n: eqPerson ( Person Person -- Bool )\n  drop drop true\n\n# Eq Alias\n  eq = eqPerson\n");
        ok("; Age == Age Num\n\n: older ( Age -- Age )\n  (Age ..) -> Age\n");
        ok("; Age == Age Num\n\n& Eq a\n  eq ( a a -- Bool )\n\n: eqAge ( Age Age -- Bool )\n  drop drop true\n\n# Eq Age\n  eq = eqAge\n");
        err("- A A", "cyclic type A");
        err(
            "- A (Maybe A)\n\n; Maybe a = Nothing | Just a",
            "cyclic type A",
        );
        err("- A B\n\n- B A", "cyclic type A");
        err(
            "; Maybe a = Nothing | Just a\n\n- F Maybe",
            "type constructor Maybe expects 1 argument",
        );
        err("- Int Num", "cannot redefine builtin Int");
        err(
            "; Person = Person\n\n- Person Int",
            "duplicate definition Person",
        );
        err("- Pair a a a", "duplicate type variable a");
        err(
            "; Age == Age Num\n\n: bad ( Age -- Num )\n  dup drop\n",
            "type mismatch: expected Num, found Age",
        );
        err(
            "; Pair == Left Int | Right Int",
            "newtype expects one constructor",
        );
        err("; Unitish == Unitish", "newtype expects one field");
        err(
            "; Two == Two one : Int, two : Int",
            "newtype expects one field",
        );
        err(
            "& Eq a\n  eq ( a a -- Bool )\n\n; Person = Person name : Str, age : Num\n- Human Person\n\n: eqHuman ( Human Human -- Bool )\n  drop drop true\n\n: eqPerson ( Person Person -- Bool )\n  drop drop true\n\n# Eq Human\n  eq = eqHuman\n\n# Eq Person\n  eq = eqPerson\n",
            "incoherent instance Eq Person",
        );
    }

    #[test]
    fn a_foreign_type_is_indexed_by_its_parameter() {
        ok("\
; foreign Hub a

: foreign make ( a. -- (Hub a) )

: pass ( (Hub a) -- (Hub a) )
  hub -> hub

& Tag a
  tag ( a -- Str )

: tagHub ( a. (Hub a) -- Str )
  drop \"hub\"

# Tag (Hub a)
  tag = tagHub
");
        err(
            "; foreign Hub a\n\n: bad ( (Hub a) -- (Hub a) )\n  (Listeners ..) -> Listeners\n",
            "constructor Listeners is not a constructor of Hub",
        );
        err(
            "\
; foreign Hub a

: foreign num ( -- (Hub Num) )
: foreign text ( -- (Hub Str) )

: mix ( -- (Hub Num) )
  text
",
            "type mismatch: expected Num, found Str",
        );
    }

    #[test]
    fn braces_and_plus_are_not_syntax() {
        err(": bad ( -- Str )\n  {}", "unexpected character");
        err(": bad ( Int -- Int )\n  +name", "unexpected character");
        err(
            "; Person = Person name : Str, age : Num\n\n: bad ( Person -- Person )\n  \"Paris\" +city",
            "unexpected character",
        );
    }

    #[test]
    fn imports_publish_synonym_names() {
        let provider = parse(
            "@ Person, Human, older\n\n; Person = Person name : Str, age : Num\n- Human Person\n\n: older ( Human -- Human )\n  37 >>age\n",
            ParseMode::Source,
        )
        .unwrap();
        let known = vec![super::KnownModule::new(
            "Data/Person".to_string(),
            provider.clone(),
        )];
        let check_import = |source: &str| {
            let module = parse(source, ParseMode::Source).unwrap();
            super::check_with_imports(
                &module,
                &[super::ResolvedImport {
                    provider: &provider,
                    import: &module.imports[0],
                    known: &known,
                }],
            )
        };
        check_import("~ \"Data/Person\" older, Human\n\n: use ( Human -- Human )\n  older\n")
            .unwrap();
        check_import(
            "~ \"Data/Person\" : Person\n\n: use ( Person:Human -- Person:Human )\n  Person:older\n",
        )
        .unwrap();
        let missing =
            check_import("~ \"Data/Person\" older\n\n: use ( Human -- Human )\n  older\n")
                .unwrap_err();
        assert_eq!(missing.message, "undefined type Human");
        let hidden =
            check_import("~ \"Data/Person\" older, Human\n\n: use ( Person -- Person )\n  drop\n")
                .unwrap_err();
        assert_eq!(hidden.message, "undefined type Person");
        let sneak = check_import(
            "~ \"Data/Person\" older\n\n- Sneak Person\n\n: use ( Sneak -- Sneak )\n  drop\n",
        )
        .unwrap_err();
        assert_eq!(sneak.message, "undefined type Person");
    }

    #[test]
    fn clauses_match_literals_slots_and_nesting() {
        ok(": toString ( Bool -- Str )\n  true -> \"true\"\n  false -> \"false\"\n");
        ok(": fact ( Int -- Int )\n  0n -> 1n\n  n -> n\n");
        ok(
            "; Maybe a = Nothing | Just a\n\n: mapMaybe ( a b. (Maybe a) (a -- b) -- (Maybe b) )\n  (Nothing ..) q -> q drop Nothing\n  (Just x) q -> x q call Just\n\n: divInt ( Int Int -- (Maybe Int) )\n  x 0n -> Nothing\n  x y -> Nothing\n\n: fromMaybe ( a. a (Maybe a) -- a )\n  x (Nothing ..) -> x\n  x (Just y) -> y\n\n: flatten ( a. (Maybe (Maybe a)) -- (Maybe a) )\n  (Nothing ..) -> Nothing\n  (Just (Nothing ..)) -> Nothing\n  (Just (Just x)) -> x Just\n\n: fromJust ( (Maybe Int) -- Int )\n  (Nothing ..) -> 0n\n  (Just ..) ->\n\n: isJust ( a. (Maybe a) -- Bool )\n  (Nothing ..) -> false\n  (Just _) -> true\n",
        );
        ok(": addToAll ( Num (Array Num) -- (Array Num) )\n  n xs ->\n    xs [ n ] drop\n");
        ok(": id ( a. a -- a )\n  n -> n\n");
        ok(": swapped ( a b. a b -- b a )\n  x y -> y x\n");
        ok(": held ( a. a Bool -- a )\n  true ->\n  false ->\n");
        ok(
            "; Pair a b = Pair frs : a, snd : b\n\n: snd ( a b. (Pair a b) -- b )\n  (Pair _ y) -> y\n\n: both ( (Pair Bool Bool) -- Int )\n  (Pair true true) -> 1n\n  (Pair true false) -> 2n\n  (Pair false true) -> 3n\n  (Pair false false) -> 4n\n",
        );
        ok(
            "; Age == Age Num\n\n: years ( Age -- Num )\n  (Age n) -> n\n\n: bare ( Age -- Num )\n  (Age ..) ->\n",
        );
        ok(": bump ( Int -- Int )\n  0n -> 1n\n  n -> [ n ] call\n");
        err(
            ": bad ( Int -- Int )\n  0n -> 1n\n",
            "non-exhaustive match: Int",
        );
        err(
            ": bad ( Bool -- Int )\n  true -> 1n\n",
            "non-exhaustive match: false",
        );
        err(
            "; Maybe a = Nothing | Just a\n\n: bad ( (Maybe Int) -- Int )\n  (Just x) -> x\n",
            "non-exhaustive match: Nothing",
        );
        err(
            "; Maybe a = Nothing | Just a\n\n: bad ( a. (Maybe (Maybe a)) -- Int )\n  (Nothing ..) -> 0n\n  (Just (Nothing ..)) -> 0n\n",
            "non-exhaustive match: Just Just",
        );
        err(
            ": bad ( Bool -- Bool )\n  true -> true\n  false -> false\n  _ -> true\n",
            "redundant pattern",
        );
        err(
            ": bad ( Int -- Int )\n  0n -> 1n\n  0n -> 2n\n  n -> n\n",
            "redundant pattern",
        );
        err(
            ": bad ( Bool -- Bool )\n  _ -> true\n  true -> false\n",
            "redundant pattern",
        );
        err(
            ": bad ( Bool Bool -- Bool )\n  true -> true\n  false false -> false\n",
            "expected 1 pattern",
        );
        err(
            ": bad ( Bool Bool -- Bool )\n  true false -> true\n  x -> x\n",
            "expected 2 patterns",
        );
        err(": bad ( Int -- Int )\n  x y -> x\n", "stack underflow");
        err(
            ": bad ( Bool -- Bool )\n  0n -> true\n  b -> b\n",
            "type mismatch: expected Int, found Bool",
        );
        err(
            ": bad ( a. a -- a )\n  0n -> 0n\n  x -> x\n",
            "type mismatch: expected Int, found a",
        );
        err(
            "; Maybe a = Nothing | Just a\n\n: bad ( (Maybe Int) -- Int )\n  (Just) -> 0n\n  (Nothing ..) -> 0n\n",
            "pattern Just needs a field name or ..",
        );
        err(
            "; Maybe a = Nothing | Just a\n\n: bad ( (Maybe Int) -- Int )\n  (Foo ..) -> 0n\n",
            "constructor Foo is not a constructor of Maybe",
        );
        err(
            ": bad ( Int -- Int )\n  (Foo ..) -> 0n\n  n -> n\n",
            "type mismatch: expected a data type, found Int",
        );
        err(
            "; Pair a b = Pair frs : a, snd : b\n\n: bad ( (Pair Int Int) -- Int )\n  (Pair x x) -> x\n",
            "duplicate definition x",
        );
        err(
            "; Age == Age Num\n\n: bad ( Age -- Num )\n  (Age 0) -> 0\n",
            "non-exhaustive match: Age Num",
        );
    }

    #[test]
    fn a_branching_recursive_type_is_shared() {
        ok(
            "; Tree = Branch (Array Tree) | Left Tree | Right Tree | Leaf Str\n\n: label ( Tree -- Str )\n  (Branch _) -> \"\"\n  (Left (Leaf text)) -> text\n  (Left _) -> \"\"\n  (Right _) -> \"\"\n  (Leaf _) -> \"\"\n",
        );
        err(
            "; Tree = Branch (Array Tree) | Left Tree | Right Tree | Leaf Str\n\n: label ( Tree -- Str )\n  (Leaf text) -> text\n",
            "non-exhaustive match: Branch Array, Left Branch Array, Left Left Branch Array, Left Left Left Branch Array, Left Left Left Left Branch Array, Left Left Left Left Left Branch Array, Left Left Left Left Left Left Branch Array, Left Left Left Left Left Left Left Branch Array",
        );
    }

    #[test]
    fn a_deep_constructor_is_covered() {
        let mut ty = "Int".to_string();
        let mut pat = "n".to_string();
        for _ in 0..17 {
            ty = format!("(Box {ty})");
            pat = format!("(Mk {pat})");
        }
        ok(&format!(
            "; Box a = Mk a\n\n: unwrap ( {ty} -- Int )\n  {pat} -> n\n"
        ));
        let mut deep_ty = "Int".to_string();
        let mut deep_pat = "n".to_string();
        for _ in 0..18 {
            deep_ty = format!("(Box {deep_ty})");
            deep_pat = format!("(Mk {deep_pat})");
        }
        err(
            &format!("; Box a = Mk a\n\n: unwrap ( {deep_ty} -- Int )\n  {deep_pat} -> n\n"),
            "redundant pattern",
        );
        ok("; Rec = More Rec | Stop\n\n: kind ( Rec -- Int )\n  (Stop ..) -> 0n\n  (More _) -> 0n\n");
        let mut chain = String::from("(Stop ..) -> 0n\n");
        let mut nested = "(Stop ..)".to_string();
        for _ in 0..16 {
            nested = format!("(More {nested})");
            chain.push_str(&format!("  {nested} -> 0n\n"));
        }
        let mut missing = "More".to_string();
        for _ in 1..17 {
            missing = format!("More {missing}");
        }
        err(
            &format!("; Rec = More Rec | Stop\n\n: kind ( Rec -- Int )\n  {chain}"),
            &format!("non-exhaustive match: {missing}"),
        );
    }

    #[test]
    fn array_patterns_match_a_fixed_length() {
        ok(
            ": foreign imul ( Int Int -- Int )\n\n: isEmpty ( (Array a) -- Bool )\n  <> -> true\n  _ -> drop false\n\n: takeFive ( (Array Int) -- Int )\n  < 0n 1n a b _ > -> a b imul\n  _ -> drop 0n\n\n: flags ( (Array Bool) -- Bool )\n  < true > -> true\n  < false > -> false\n  _ -> drop false\n\n; Maybe a = Nothing | Just a\n\n: onlyJust ( (Array (Maybe Int)) -- Int )\n  < (Just x) > -> x\n  _ -> drop 0n\n\n: nested ( (Array (Array Num)) -- Num )\n  < < a > > -> a\n  _ -> drop 0\n\n- Ages (Array Int)\n\n: oneAge ( Ages -- Int )\n  < 1n > -> 1n\n  _ -> drop 0n\n\n: pair ( (Array Int) Bool -- Bool )\n  < 0n > true -> true\n  < 0n > false -> false\n  _ _ -> drop drop false\n",
        );
        err(
            ": bad ( (Array Int) -- Int )\n  <> -> 0n\n",
            "non-exhaustive match: Array",
        );
        err(
            ": bad ( (Array Int) -- Int )\n  < 0n > -> 0n\n  < 0n > -> 1n\n  _ -> drop 0n\n",
            "redundant pattern",
        );
        err(
            ": bad ( (Array Int) -- Int )\n  < a > -> a\n  < 0n > -> 0n\n  _ -> drop 0n\n",
            "redundant pattern",
        );
        err(
            ": bad ( (Array Bool) -- Bool )\n  < true > -> true\n  < false > -> false\n  < b > -> b\n",
            "redundant pattern",
        );
        err(
            ": bad ( (Array Int) Bool -- Bool )\n  < a > _ -> true\n  < 0n > true -> false\n",
            "redundant pattern",
        );
        ok(": wider ( (Array Int) -- Int )\n  < 0n > -> 0n\n  < a > -> a\n  _ -> drop 0n\n");
        err(
            ": bad ( (Array Int) -- Int )\n  < 0 > -> 0n\n  _ -> drop 0n\n",
            "type mismatch: expected Num, found Int",
        );
        err(
            ": bad ( Int -- Int )\n  <> -> 0n\n  n -> n\n",
            "type mismatch: expected (Array _), found Int",
        );
        err(
            ": bad ( (Array Int) -- Int )\n  < a a > -> a\n  _ -> drop 0n\n",
            "duplicate definition a",
        );
    }

    #[test]
    fn one_head_can_implement_several_classes() {
        ok(
            "; Box a = Mk a\n\n& Comparable a\n  eq ( a a -- Bool )\n\n& Sortable a\n  compare ( a a -- Bool )\n\n: eqBox ( (Box a) (Box a) -- Bool )\n  drop drop true\n\n: cmpBox ( (Box a) (Box a) -- Bool )\n  drop drop true\n\n# Comparable, Sortable (Box a)\n  eq = eqBox\n  compare = cmpBox\n\n: useEq ( (Box Int) (Box Int) -- Bool )\n  eq\n\n: useCmp ( (Box Int) (Box Int) -- Bool )\n  compare\n",
        );
        err(
            "; Box a = Mk a\n\n& Comparable a\n  eq ( a a -- Bool )\n\n& Mappable f\n  map ( (f a) (a -- b) -- (f b) )\n\n: eqBox ( (Box a) (Box a) -- Bool )\n  drop drop true\n\n: mapBox ( (Box a) (a -- b) -- (Box b) )\n  drop Mk\n\n# Comparable, Mappable (Box a)\n  eq = eqBox\n  map = mapBox\n",
            "kind mismatch: expected Type -> Type, found Type",
        );
    }

    #[test]
    fn an_instance_word_must_cover_the_method() {
        err(
            "; Pair a b = Pair frs : a, snd : b\n\n& Mappable f\n  map ( (f a) (a -- b) -- (f b) )\n\n: mapLeft ( (Pair a b) (a -- c) -- (Pair c b) )\n  (Pair x y) f ->\n    x f call y Pair\n\n# Mappable (Pair a)\n  map = mapLeft\n",
            "Mappable (Pair a) method map: type mismatch: expected _, found a",
        );
        ok(
            "; Pair a b = Pair frs : a, snd : b\n\n& Mappable f\n  map ( (f a) (a -- b) -- (f b) )\n\n: mapRight ( (Pair a b) (b -- c) -- (Pair a c) )\n  (Pair x y) f ->\n    x y f call Pair\n\n# Mappable (Pair a)\n  map = mapRight\n\n: use ( (Pair Int Str) (Str -- Bool) -- (Pair Int Bool) )\n  map\n",
        );
        err(
            "; Maybe a = Nothing | Just a\n\n& Comparable a\n  eq ( a a -- Bool )\n\n& Mappable f\n  map ( (f a) (a -- b) -- (f b) )\n\n: mapCmp ( Comparable b => (Maybe a) (a -- b) -- (Maybe b) )\n  drop drop Nothing\n\n# Mappable Maybe\n  map = mapCmp\n",
            "Mappable Maybe method map: ambiguous constraint Comparable b",
        );
    }

    #[test]
    fn a_superclass_constraint_brings_the_method() {
        ok(
            "& Eq a\n  eq ( a a -- Bool )\n\n& Eq a => Ord a\n  compare ( a a -- Bool )\n\n& Ord a => Sort a\n  sort ( a -- a )\n\n: eqInt ( Int Int -- Bool )\n  drop drop true\n\n: cmpInt ( Int Int -- Bool )\n  drop drop true\n\n: sortInt ( Int -- Int )\n  dup drop\n\n# Eq Int\n  eq = eqInt\n\n# Ord Int\n  compare = cmpInt\n\n# Sort Int\n  sort = sortInt\n\n: both ( Sort a => a a -- Bool )\n  eq\n\n: use ( Int Int -- Bool )\n  both\n\n: exact ( Eq a, Ord a => a a -- Bool )\n  eq\n",
        );
        ok(
            "& Eq a\n  eq ( a a -- Bool )\n\n& Show a\n  show ( a -- Str )\n\n& Eq a, Show a => Both a\n  id ( a -- a )\n\n: eqInt ( Int Int -- Bool )\n  drop drop true\n\n: showInt ( Int -- Str )\n  drop \"n\"\n\n: idInt ( Int -- Int )\n  dup drop\n\n# Eq Int\n  eq = eqInt\n\n# Show Int\n  show = showInt\n\n# Both Int\n  id = idInt\n\n: both ( Both a => a a -- Bool )\n  eq\n\n: shown ( Both a => a -- Str )\n  show\n",
        );
        ok(
            "; Box a = Mk a\n\n& Eq a\n  eq ( a a -- Bool )\n\n& Eq a => Ord a\n  compare ( a a -- Bool )\n\n: eqInt ( Int Int -- Bool )\n  drop drop true\n\n: eqBox ( Eq a => (Box a) (Box a) -- Bool )\n  drop drop true\n\n: cmpBox ( (Box a) (Box a) -- Bool )\n  drop drop true\n\n# Eq Int\n  eq = eqInt\n\n# Eq (Box a)\n  eq = eqBox\n\n# Ord (Box a)\n  compare = cmpBox\n\n: both ( Ord (Box a) => (Box a) (Box a) -- Bool )\n  eq\n\n: use ( (Box Int) (Box Int) -- Bool )\n  both\n",
        );
        ok(
            "& Liftable m\n  pure ( a -- (m a) )\n\n& Chainable m\n  bind ( (m a) (a -- (m b)) -- (m b) )\n\n: step ( Liftable m, Chainable m => a (a -- (m b)) -- (m b) )\n  swap pure swap bind\n\n: step2 ( Liftable m => Chainable m => a (a -- (m b)) -- (m b) )\n  swap pure swap bind\n",
        );
        err(
            "& Eq a\n  eq ( a a -- Bool )\n\n& Eq a => Ord a\n  compare ( a a -- Bool )\n\n: cmpInt ( Int Int -- Bool )\n  drop drop true\n\n# Ord Int\n  compare = cmpInt\n",
            "Ord Int has no instance for Eq Int",
        );
        err(
            "& Eq a\n  eq ( a a -- Bool )\n\n& Eq a => Ord a\n  compare ( a a -- Bool )\n\n: cmp ( a a -- Bool )\n  drop drop true\n\n# Ord a\n  compare = cmp\n",
            "Ord a has no instance for Eq a",
        );
        ok("\
& Mappable f
  map ( (f a) (a -- b) -- (f b) )

& Mappable f => Sequenceable f

; Box a = Mk a

: mapBox ( (Box a) (a -- b) -- (Box b) )
  (Mk x) f ->
    x f call Mk

# Mappable Box
  map = mapBox

# Sequenceable Box

: use ( Sequenceable f => (f Int) (Int -- Bool) -- (f Bool) )
  map
");
        ok("\
& Eq a
  eq ( a a -- Bool )

& Eq a => Law a

: eqInt ( Int Int -- Bool )
  drop drop true

# Eq Int
  eq = eqInt

# Law Int

: use ( Law a => a a -- Bool )
  eq
");
        err(
            "\
& Wrappable f
  wrap ( a -- (f a) )

; Box a = Mk a

: wrapBox ( a -- (Box a) )
  Mk

# Wrappable Box
  wrap = wrapBox

& Walk t
  step ( f a. Wrappable f => (t a) -- (f (t a)) )

: stepBox ( f a. (Box a) -- (f (Box a)) )
  drop Mk

# Walk Box
  step = stepBox
",
            "Walk Box method step: type mismatch: expected Wrappable f, found no constraint",
        );
        err(
            "\
& Eq a => Eq a
  eq ( a a -- Bool )
",
            "cyclic superclass: Eq",
        );
        err(
            "\
& Missing a => Ord a
  compare ( a a -- Bool )
",
            "undefined class Missing",
        );
        err(
            "\
& Eq a
  eq ( a a -- Bool )

& Eq b => Ord a
  compare ( a a -- Bool )
",
            "type variable b is not quantified",
        );
        err(
            "\
& Mappable f
  map ( (f a) (a -- b) -- (f b) )

& Mappable f => Bad f
  id ( f -- f )
",
            "kind mismatch: expected Type -> Type, found Type",
        );
        err(
            "\
& Eq a
  eq ( a a -- Bool )

& Eq a, Eq a => Ord a
  compare ( a a -- Bool )
",
            "duplicate definition Eq",
        );
        ok("\
& Mappable f
  map ( (f a) (a -- b) -- (f b) )

& Mappable f => Left f

& Mappable f => Right f

& Left f, Right f => Both f

; Box a = Mk a

: mapBox ( (Box a) (a -- b) -- (Box b) )
  (Mk x) f ->
    x f call Mk

# Mappable Box
  map = mapBox

# Left Box

# Right Box

# Both Box

: use ( Both f => (f Int) (Int -- Bool) -- (f Bool) )
  map
");
        err(
            "& Eq a\n  eq ( a a -- Bool )\n\n& Eq a => Ord a\n  compare ( a a -- Bool )\n\n& Eq a => Show a\n  show ( a -- Str )\n\n: bad ( Ord a, Show a => a a -- Bool )\n  eq\n",
            "incoherent instance",
        );
    }

    #[test]
    fn a_place_reads_writes_and_binds() {
        ok("\
= base Num
  10

: seed ( -- Num )
  base

= scale Num
  seed

: read ( -- Num )
  base

: write ( Num -- )
  =base

: around ( Num -- Num )
  [ base ] =>base

: poke ( Num -- Num )
  [ 4 =base ] =>base
  base

: nest ( -- Num )
  20 [ 3 [ base ] =>scale ] =>base
");
        err("= base Num\n  base\n", "place base is not ready");
        err(
            "= early Num\n  read\n\n: read ( -- Num )\n  early\n",
            "place early is not ready",
        );
        err(
            ": read ( -- Num )\n  later\n\n= early Num\n  read\n\n= later Num\n  1\n",
            "place later is not ready",
        );
        err(
            ": mid ( -- Num )\n  read\n\n: read ( -- Num )\n  early\n\n= early Num\n  mid\n",
            "place early is not ready",
        );
        ok("\
= base Num
  1

: read ( -- Num )
  base

= early Num
  read
");
        err("= base Num\n  [ base ] call\n", "place base is not ready");
        err("= base Num\n  1 =base\n", "place base is not ready");
        err(
            "= base Num\n  scale\n\n= scale Num\n  1\n",
            "place scale is not ready",
        );
        err(": w ( Num -- )\n  =missing\n", "no place missing");
        err(
            ": w ( Num ( -- Num ) -- Num )\n  =>missing\n",
            "no place missing",
        );
        err("= base a\n  0\n", "type variable a is not quantified");
    }

    #[test]
    fn an_imported_place_opens_its_writer_and_binder() {
        let provider = parse("@ base\n\n= base Num\n  10\n", ParseMode::Source).unwrap();
        let known = vec![super::KnownModule::new("Lib".to_string(), provider.clone())];
        let check_import = |source: &str| {
            let module = parse(source, ParseMode::Source).unwrap();
            super::check_with_imports(
                &module,
                &[super::ResolvedImport {
                    provider: &provider,
                    import: &module.imports[0],
                    known: &known,
                }],
            )
        };
        check_import("~ \"Lib\" base\n\n: use ( Num -- Num )\n  dup =base [ base ] =>base\n")
            .unwrap();
        check_import(
            "~ \"Lib\" base : floor\n\n: use ( Num -- Num )\n  dup =floor [ floor ] =>floor\n",
        )
        .unwrap();
        check_import(
            "~ \"Lib\" : Box\n\n: use ( Num -- Num )\n  dup =Box:base [ Box:base ] =>Box:base\n",
        )
        .unwrap();
        let missing = check_import("~ \"Lib\"\n\n: use ( Num -- )\n  =base\n").unwrap_err();
        assert_eq!(missing.message, "no place base");
    }

    #[test]
    fn quotation_arithmetic_follows_signatures() {
        // Row-polymorphic quotations survive dup / keep / dip / cons at multiple depths.
        ok(": dupKeep ( a (a -- Bool) -- a (a -- Bool) Bool a )\n  dup2 keep");
        ok(": dupCons ( Num -- ( -- Num ) ( -- Num Num ) )\n  [ 1 ] dup rot swap cons");
        ok(": dupConsCall ( a (a -- Bool) -- ( -- Bool ) Bool )\n  cons dup call");
        ok(": dupConsTwice ( a (a -- Bool) -- Bool Bool )\n  cons dup call swap call");
        ok(": nestedCall ( a b. a (a -- b) -- b )\n  [ [ call ] call ] call");
        ok(": compose ( a b c. (a -- b) (b -- c) -- (a -- c) )\n  f g -> [ f call g call ]");
        ok(": composeCons ( a b c. (a -- b) (b -- c) -- (a -- c) )\n  [ [ call ] dip call ] cons cons");
        ok(": higher ( a b. ((a -- b) -- b) (a -- b) -- b )\n  swap call\n\n: foreign nadd ( Num Num -- Num )\n: useHigher ( -- Num )\n  [ 1 swap call ] [ 2 nadd ] higher");

        // Framing: a narrower polymorphic quotation satisfies a wider frame, never the reverse.
        ok(": dropAsNip ( -- (Num Num -- Num) )\n  [ drop ]");
        ok(": liftParam ( (Num -- ) -- (Num Num -- Num) )\n  dup drop");
        ok(": liftBoth ( -- (Num -- ) (Num Num -- Num) )\n  [ drop ] dup");
        ok(": liftQuote ( Num -- (Num -- Num Num) )\n  quote");
        ok(": closedFromPoly ( (Num -- Num) -- ( . Num -- . Num ) )\n  dup drop");
        err(": bad ( -- (Num -- ) )\n  [ nip ]", "stack underflow");
        err(
            ": bad ( (Num Num -- Num) -- (Num -- ) )\n  dup drop",
            "stack underflow",
        );
        err(
            ": foreign takesDrop ( (Num -- ) -- Unit )\n: bad ( -- Unit )\n  [ nip ] takesDrop",
            "stack underflow",
        );
        err(
            ": bad ( ( . Num -- . Num ) -- (Num -- Num) )\n  dup drop",
            "type mismatch: expected ., found .._",
        );

        // Symmetric join in `if` and arrays, without mutating a retained `dup` copy.
        ok(": join1 ( Bool -- (Num Num -- Num) )\n  [ [ drop ] ] [ [ nip ] ] if");
        ok(": join2 ( Bool -- (Num Num -- Num) )\n  [ [ nip ] ] [ [ drop ] ] if");
        err(
            ": badJoin ( Bool -- (Num -- ) )\n  [ [ nip ] ] [ [ drop ] ] if",
            "stack underflow",
        );
        ok(": keepDup ( Bool -- (Num -- ) (Num Num -- Num) )\n  [ drop ] dup rot [ drop [ nip ] ] [ ] if");
        ok(": arr1 ( -- (Array (Num Num -- Num)) )\n  < [ drop ] [ nip ] >");
        ok(": arr2 ( -- (Array (Num Num -- Num)) )\n  < [ nip ] [ drop ] >");

        // Deferred field access inside quotations (chained, returned, mapped, updated).
        ok("; Person = Person name : Str, age : Num\n; Box = Box inner : Person, tag : Num\n: foreign amap ( (Array a) (a -- b) -- (Array b) )\n: foreign nadd ( Num Num -- Num )\n: chain ( Box -- Str )\n  [ inner>> name>> ] call\n: getter ( -- (Person -- Str) )\n  [ name>> ]\n: names ( (Array Person) -- (Array Str) )\n  [ name>> ] amap\n: bump ( Person -- Person )\n  [ dup age>> 1 nadd >>age ] call");

        // Uninstantiated `[ call ]` still fails arity check.
        err(
            ": bad ( ..s -- ..s )\n  [ call ] drop",
            "quotation arity is not known",
        );
        err(
            ": bad ( ..s (..s -- ..t) -- ..t )\n  call",
            "quotation arity is not known",
        );

        // Two branches calling HOFs that require row-polymorphic quotations do not leak skolems.
        ok("\
: foreign runA ( (Array a) (a -- b) Num Num -- (Array b) )
: foreign runB ( (Array a) (a -- b) Num -- (Array b) )
: chooseRun ( (Array a) (a -- b) Num Bool -- (Array b) )
  [ 0 swap runA ] [ runB ] if
: arrayRun ( -- (Array ((Array Num) (Num -- Num) Num -- (Array Num))) )
  < [ 0 swap runA ] [ runB ] >
");

        // Self-referential and higher-rank quotations defer until their consumer shapes the stack.
        ok("\
: loop ( a (a -- Bool) (a -- a) -- a )
  [ dup2 call ] dip swap
  [ swapd [ call ] keep swapd loop ]
  [ drop2 ] if

: dupCallFn ( -- (( -- Bool ) -- ( -- Bool ) Bool) )
  [ dup call ]

: nestedDefer ( -- Bool )
  [ true ] 1 [ [ dup call ] dip ] call drop nip
");
        err(": badSelf ( -- )\n  [ dup call ] drop", "occurs check failed");
        err(
            ": badNestedSelf ( -- )\n  [ [ dup call ] dip ] drop",
            "occurs check failed",
        );
        err(
            ": badSelfReturn ( -- (( -- Bool ) -- Bool) )\n  [ dup call ]",
            "occurs check failed",
        );
    }
}
