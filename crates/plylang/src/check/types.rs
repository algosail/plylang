use std::collections::{HashMap, HashSet};

use crate::ast::{Term, Type};
use crate::span::Span;

use super::{Checker, StackAt};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) struct TyId(pub(super) u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) struct StackId(pub(super) u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) struct EffectId(pub(super) u32);

#[derive(Clone, Debug)]
pub(super) enum TyNode {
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
pub(super) enum StackNode {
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
pub(super) enum EffectNode {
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
pub(super) struct QuantTail {
    pub(super) name: String,
    pub(super) id: StackId,
    /// Rigid when this scheme is the signature being checked.
    pub(super) skolem: bool,
}

#[derive(Clone, Debug)]
pub(super) struct QuantEffect {
    pub(super) name: String,
    pub(super) id: EffectId,
    /// Rigid when this scheme is the signature being checked.
    pub(super) skolem: bool,
}

#[derive(Clone, Debug)]
pub(super) struct SemScheme {
    pub(super) tys: Vec<(String, TyId)>,
    pub(super) tails: Vec<QuantTail>,
    pub(super) constraints: Vec<SemConstraint>,
    pub(super) input: StackId,
    pub(super) output: StackId,
    pub(super) effect_vars: Vec<QuantEffect>,
    pub(super) effect: EffectId,
}

#[derive(Clone, Debug)]
pub(super) struct SemConstraint {
    pub(super) class_name: String,
    pub(super) args: Vec<TyId>,
}

/// A use whose instance head was still flexible. Solved after the result type is known.
pub(super) struct DeferredUse {
    pub(super) span: Span,
    pub(super) constraints: Vec<SemConstraint>,
}

/// Constructor narrowing on a stack cell, recursively tracking narrowed fields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::check) struct Refinement {
    pub(in crate::check) tag: String,
    pub(in crate::check) fields: Vec<Option<Refinement>>,
}

/// A field read or update whose base type was still a variable inside a quotation.
#[derive(Clone)]
pub(super) struct DeferredField {
    pub(super) span: Span,
    pub(super) stack: StackId,
    pub(super) output: Option<StackId>,
    pub(super) base: TyId,
    pub(super) name: String,
    pub(super) field: TyId,
    pub(super) ctor: Option<Refinement>,
}

/// A quotation whose stack effect depends on a higher-rank or self-referential
/// input slot (e.g. `[ dup2 call ]`, `[ swapd [ call ] keep swapd test ]`),
/// checked once its consumer shapes `input`.
#[derive(Clone)]
pub(super) struct DeferredQuote {
    pub(super) span: Span,
    pub(super) terms: Vec<Term>,
    pub(super) clauses: Option<Vec<crate::ast::Clause>>,
    pub(super) input: StackId,
    pub(super) output: StackId,
    pub(super) effect: EffectId,
    pub(super) locals: Vec<HashMap<String, SemScheme>>,
    pub(super) local_vars: Vec<HashMap<String, TyId>>,
    pub(super) type_scope: Option<LocalTypeScope>,
    pub(super) checked: bool,
}

/// Synthetic private word synthesized for an inline `[ ... ]` method in a `#` instance.
#[derive(Clone)]
pub(super) struct SynthDef {
    pub(super) name: String,
    pub(super) name_span: Span,
    pub(super) scheme: SemScheme,
    pub(super) body: Vec<Term>,
    pub(super) clauses: Vec<crate::ast::Clause>,
}

/// A `call` site whose quotation arity or input types are verified after
/// unification. `owner` is the enclosing polymorphic quotation, if any.
#[derive(Clone, Debug)]
pub(super) struct PendingArity {
    pub(super) fun: TyId,
    pub(super) span: Span,
    pub(super) owner: Option<TyId>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Polarity {
    Pos,
    Neg,
    Neutral,
}

impl Polarity {
    pub(super) fn flip(self) -> Self {
        match self {
            Polarity::Pos => Polarity::Neg,
            Polarity::Neg => Polarity::Pos,
            Polarity::Neutral => Polarity::Neutral,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) struct KindId(pub(super) u32);

#[derive(Clone, Debug)]
pub(super) enum KindNode {
    Var,
    Link(KindId),
    Type,
    Arrow(KindId, KindId),
}

/// Nodes already walked. A repeat is sharing or a cycle, not a fresh occurrence.
#[derive(Default)]
pub(super) struct Seen {
    pub(super) ty: HashSet<TyId>,
    pub(super) stack: HashSet<StackId>,
    pub(super) effect: HashSet<EffectId>,
    pub(super) kind: HashSet<KindId>,
}

#[derive(Clone, Debug)]
pub(super) struct ClassInfo {
    pub(super) params: Vec<(String, TyId)>,
    pub(super) methods: Vec<ClassMethod>,
    /// Immediate superclasses. Arguments use this class's parameter types.
    pub(super) supers: Vec<SemConstraint>,
}

#[derive(Clone, Debug)]
pub(super) struct ClassMethod {
    pub(super) name: String,
    pub(super) scheme: SemScheme,
    /// Concrete stack prefix of the method. Dictionary arguments are not included.
    pub(super) arity: usize,
}

#[derive(Clone, Debug)]
pub(super) struct InstanceInfo {
    pub(super) class_name: String,
    pub(super) vars: Vec<(String, TyId)>,
    pub(super) tails: Vec<QuantTail>,
    /// Explicit constraints written on the `#` header, e.g. `# Number a => ...`.
    pub(super) context: Vec<SemConstraint>,
    pub(super) args: Vec<TyId>,
    pub(super) methods: Vec<InstanceMethod>,
    /// Target constraint when this instance forwards through a `newtype` (`==`).
    pub(super) forward: Option<SemConstraint>,
    /// Superclass constraints at this head. Type variables are this instance's.
    pub(super) supers: Vec<SemConstraint>,
    /// Module that wrote the `#` line. The same module twice is one instance.
    pub(super) origin: String,
}

#[derive(Clone, Debug)]
pub(super) struct InstanceMethod {
    pub(super) name: String,
    pub(super) word: String,
    /// Dictionaries fixed by the instance head. The call site does not pass them.
    pub(super) context: Vec<SemConstraint>,
    /// Method constraints after the class. The call site passes these dictionaries,
    /// because they mention the method's own variables rather than the head.
    pub(super) extra: usize,
    pub(super) arity: usize,
}

/// A solved constraint. `Assumption` is a dictionary parameter of the current def.
/// `Super` projects a superclass dictionary out of another dictionary.
/// Equality is structural, so one pure dictionary can be built once per module.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Dict {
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
    /// Forwarded `newtype` instance whose methods come from `base` while one or
    /// more superclass dictionaries are overridden by `supers`.
    Forward {
        base: Box<Dict>,
        methods: Vec<String>,
        supers: Vec<(String, Dict)>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct ResolvedMethod {
    pub(super) name: String,
    pub(super) word: String,
    /// Module key of the `#` that selected this word.
    pub(super) origin: String,
    pub(super) dicts: Vec<Dict>,
    pub(super) extra: usize,
    pub(super) arity: usize,
}

pub(super) enum Edit {
    Ty(u32, TyNode),
    Stack(u32, StackNode),
    Effect(u32, EffectNode),
    HoverTail(StackId, Option<Option<StackId>>),
}

#[derive(Clone, Debug)]
pub(super) struct CtorInfo {
    pub(super) name: String,
    pub(super) fields: Vec<TyId>,
    /// Parallel to `fields`. `None` is a positional field.
    pub(super) names: Vec<Option<String>>,
    /// Constructor word.
    pub(super) word: Option<SemScheme>,
    /// True when this constructor and its fields are exported by the declaring module.
    pub(super) public: bool,
}

#[derive(Clone, Debug)]
pub(super) struct DataType {
    pub(super) params: Vec<TyId>,
    pub(super) ctors: Vec<CtorInfo>,
    pub(super) newtype: bool,
    /// True when declared `..opaque` (constructors and fields stay private to the declaring module).
    pub(super) opaque: bool,
    /// File that declared the type. Empty for a type in the module being checked.
    pub(super) origin: String,
}

#[derive(Clone)]
pub(super) struct SynBody {
    pub(super) params: Vec<String>,
    pub(super) rhs: Type,
    /// The right-hand side may name types from the module that declared this
    /// synonym. Those names are not added to the importing module.
    pub(super) open: bool,
}

#[derive(Clone)]
pub(super) struct Subst {
    pub(super) ty: HashMap<TyId, TyId>,
    pub(super) stack: HashMap<StackId, StackId>,
    pub(super) effect: HashMap<EffectId, EffectId>,
}

pub(super) struct Memo {
    pub(super) ty: HashMap<TyId, TyId>,
    pub(super) stack: HashMap<StackId, StackId>,
    pub(super) effect: HashMap<EffectId, EffectId>,
}

#[derive(Clone)]
pub(super) struct Scope {
    pub(super) tys: HashMap<String, TyId>,
    pub(super) tails: HashMap<String, StackId>,
    pub(super) effects: HashMap<String, EffectId>,
    /// One omitted `!` for the whole scheme, shared with nested quotation types.
    pub(super) implicit_effect: Option<EffectId>,
    pub(super) quantified_tys: Vec<(String, TyId)>,
    pub(super) quantified_tails: Vec<QuantTail>,
    pub(super) quantified_effects: Vec<QuantEffect>,
    /// Nested quotation types. Their implicit tails and effects are not skolems.
    pub(super) nested: bool,
}

/// A constructor word that is in scope, with the type it builds.
#[derive(Clone)]
pub(super) struct CtorWord {
    pub(super) type_name: String,
    pub(super) fields: usize,
}

/// Lexical type/constructor name tables captured by a deferred or pending quotation.
#[derive(Clone)]
pub(super) struct LocalTypeScope {
    pub(super) type_arity: HashMap<String, usize>,
    pub(super) synonyms: HashMap<String, SynBody>,
    pub(super) local_type_names: HashMap<String, String>,
    pub(super) ctor_words: HashMap<String, CtorWord>,
}

/// Snapshot of type/constructor tables on entry to a local scope, restored on exit.
/// Nominal local `datas` entries (`Name$id`) stay registered until module end so
/// deferred field lookups and lowering passes can still resolve them after scope exit.
pub(super) struct LocalScopeMark {
    pub(super) saved_type_arity: HashMap<String, usize>,
    pub(super) saved_synonyms: HashMap<String, SynBody>,
    pub(super) saved_local_type_names: HashMap<String, String>,
    pub(super) saved_ctor_words: HashMap<String, CtorWord>,
    pub(super) saved_installed: HashSet<String>,
    pub(super) local_type_start: u32,
}


impl Checker {
    pub(super) fn show_ty(&self, id: TyId) -> String {
        let mut budget = 256;
        self.show_ty_at(id, 0, false, &mut budget)
    }

    pub(super) fn show_ty_at(
        &self,
        id: TyId,
        depth: usize,
        fold: bool,
        budget: &mut usize,
    ) -> String {
        if depth > 32 || *budget == 0 {
            return "_".to_string();
        }
        *budget -= 1;
        match self.tys[self.find_ty(id).0 as usize].clone() {
            TyNode::Var | TyNode::Template => "_".to_string(),
            TyNode::Rigid(name) => name,
            TyNode::Link(next) => self.show_ty_at(next, depth + 1, fold, budget),
            TyNode::Ctor(name, args) if args.is_empty() => self.display_ctor_name(&name),
            TyNode::Ctor(name, args) => {
                let mut out = format!("({}", self.display_ctor_name(&name));
                for arg in args {
                    out.push(' ');
                    out.push_str(&self.show_ty_at(arg, depth + 1, fold, budget));
                }
                out.push(')');
                out
            }
            TyNode::App(head, args) => {
                let mut out = format!("({}", self.show_ty_at(head, depth + 1, fold, budget));
                for arg in args {
                    out.push(' ');
                    out.push_str(&self.show_ty_at(arg, depth + 1, fold, budget));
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
                    self.show_effect(input, output, depth + 1, fold, budget),
                    self.effect_suffix(effect)
                )
            }
            TyNode::Alias { name, args, body } => {
                if !fold {
                    return self.show_ty_at(body, depth + 1, false, budget);
                }
                if args.is_empty() {
                    name
                } else {
                    let mut out = format!("({name}");
                    for arg in args {
                        out.push(' ');
                        out.push_str(&self.show_ty_at(arg, depth + 1, true, budget));
                    }
                    out.push(')');
                    out
                }
            }
        }
    }

    pub(super) fn show_effect(
        &self,
        input: StackId,
        output: StackId,
        depth: usize,
        fold: bool,
        budget: &mut usize,
    ) -> String {
        let input = self.show_stack_at(input, depth, false, fold, budget);
        let output = self.show_stack_at(output, depth, false, fold, budget);
        match (input.is_empty(), output.is_empty()) {
            (true, true) => "--".to_string(),
            (true, false) => format!("-- {output}"),
            (false, true) => format!("{input} --"),
            (false, false) => format!("{input} -- {output}"),
        }
    }

    pub(super) fn show_stack(&self, id: StackId) -> String {
        let mut budget = 256;
        self.show_stack_at(id, 0, false, false, &mut budget)
    }

    /// Narrowing of each value, left to right. The top value is last.
    /// Follows `hover_tail_inst` identically to `show_note` so slot indices stay
    /// aligned with `StackAt::before` inside quotations.
    pub(super) fn stack_ctors(&self, id: StackId) -> Vec<Option<String>> {
        let mut items = Vec::new();
        let mut current = self.find_stack(id);
        let mut visited_tails = HashSet::new();
        for _ in 0..64 {
            match self.stacks[current.0 as usize].clone() {
                StackNode::Cons(rest, _) => {
                    items.push(self.refinements.get(&current.0).map(|r| r.tag.clone()));
                    current = self.find_stack(rest);
                }
                StackNode::Var => {
                    if visited_tails.insert(current) {
                        if let Some(Some(target)) = self.hover_tail_inst.get(&current) {
                            let next = self.find_stack(*target);
                            if next != current {
                                current = next;
                                continue;
                            }
                        }
                    }
                    break;
                }
                _ => break,
            }
        }
        items.reverse();
        items
    }

    /// Like [`show_stack`], but a lone hidden signature tail is `.`
    /// and a `-` synonym prints by name.
    pub(super) fn show_note(&self, id: StackId) -> String {
        let mut budget = 256;
        let text = self.show_stack_at(id, 0, true, true, &mut budget);
        if text.is_empty() {
            ".".to_string()
        } else {
            text
        }
    }

    /// The stack before the word, then the stack after it. One block keeps both
    /// lines on one scrollbar. An effect row stays at the end of the second line.
    pub(super) fn show_note_effect(&self, input: StackId, output: StackId, effect: EffectId) -> String {
        let input = self.show_note(input);
        let output = self.show_note(output);
        format!("{input}\n{output}{}", self.effect_suffix(effect))
    }

    /// A bare open row prints as nothing, so a pure word keeps `Int -- Int`.
    pub(super) fn effect_suffix(&self, effect: EffectId) -> String {
        if self.effect_is_bare(effect) {
            String::new()
        } else {
            format!(" ! {}", self.show_effect_row(effect))
        }
    }

    pub(super) fn effect_is_bare(&self, effect: EffectId) -> bool {
        match self.peel_effect(effect) {
            Ok((labels, Some(_))) => labels.is_empty(),
            _ => false,
        }
    }

    /// Labels are alphabetical. An unsolved tail is `| _`.
    pub(super) fn show_effect_row(&self, id: EffectId) -> String {
        let Ok((labels, tail)) = self.peel_effect(id) else {
            return "_".to_string();
        };
        let tail = tail.map(|tail| self.show_effect_tail(tail));
        let labels: Vec<String> = labels.into_iter().collect();
        format_effect(&labels, tail.as_deref())
    }

    pub(super) fn show_effect_tail(&self, id: EffectId) -> String {
        match &self.effects[self.find_effect(id).0 as usize] {
            EffectNode::Rigid(name) if !name.is_empty() => name.clone(),
            _ => "_".to_string(),
        }
    }

    pub(super) fn render_sites(&self) -> Vec<StackAt> {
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

    pub(super) fn show_stack_at(
        &self,
        id: StackId,
        depth: usize,
        hide_lone_hidden: bool,
        fold: bool,
        budget: &mut usize,
    ) -> String {
        let mut items = Vec::new();
        let mut current = self.find_stack(id);
        let mut visited_tails = HashSet::new();
        let mut guard = 0;
        let bottom = loop {
            guard += 1;
            if guard > 64 || depth > 32 || *budget == 0 {
                items.push(".._".to_string());
                break Bottom::Open;
            }
            match self.stacks[current.0 as usize].clone() {
                StackNode::Cons(rest, ty) => {
                    items.push(self.show_ty_at(ty, depth + 1, fold, budget));
                    current = self.find_stack(rest);
                }
                StackNode::Empty => break Bottom::Empty,
                // Only substitute a quotation body's instantiated tail at the
                // top-level hover stack (`depth == 0`). Inside a `Fun` type
                // (`depth > 0`), the tail is locally bound and must never expand
                // into the call-site stack (which may hold a copy of the same
                // `Fun` after `dup` / `dup2`, causing exponential blowup).
                StackNode::Var if fold && depth == 0 => {
                    if visited_tails.insert(current) {
                        if let Some(Some(target)) = self.hover_tail_inst.get(&current) {
                            let next = self.find_stack(*target);
                            if next != current {
                                current = next;
                                continue;
                            }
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
    pub(super) fn find_ty(&self, mut id: TyId) -> TyId {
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
    pub(super) fn expose(&self, mut id: TyId) -> TyId {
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
    pub(super) fn find_stack(&self, mut id: StackId) -> StackId {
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

    pub(super) fn push_ty(&mut self, node: TyNode) -> TyId {
        let id = TyId(self.tys.len() as u32);
        self.tys.push(node);
        id
    }

    pub(super) fn push_stack(&mut self, node: StackNode) -> StackId {
        let id = StackId(self.stacks.len() as u32);
        self.stacks.push(node);
        id
    }

    pub(super) fn ty_var(&mut self) -> TyId {
        self.push_ty(TyNode::Var)
    }

    pub(super) fn ty_rigid(&mut self, name: &str) -> TyId {
        self.push_ty(TyNode::Rigid(name.to_string()))
    }

    pub(super) fn ty_ctor(&mut self, name: &str, args: Vec<TyId>) -> TyId {
        self.push_ty(TyNode::Ctor(name.to_string(), args))
    }

    pub(super) fn ty_fun(&mut self, input: StackId, output: StackId, effect: EffectId) -> TyId {
        self.ty_fun_quant(Vec::new(), input, output, effect)
    }

    pub(super) fn ty_fun_quant(
        &mut self,
        quant: Vec<StackId>,
        input: StackId,
        output: StackId,
        effect: EffectId,
    ) -> TyId {
        self.ty_fun_strict(quant, false, input, output, effect)
    }

    pub(super) fn ty_fun_strict(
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

    pub(super) fn push_effect(&mut self, node: EffectNode) -> EffectId {
        let id = EffectId(self.effects.len() as u32);
        self.effects.push(node);
        id
    }

    pub(super) fn effect_var(&mut self) -> EffectId {
        self.push_effect(EffectNode::Var)
    }

    pub(super) fn effect_rigid(&mut self, name: &str) -> EffectId {
        self.push_effect(EffectNode::Rigid(name.to_string()))
    }

    pub(super) fn effect_labels(&mut self, labels: Vec<String>, tail: Option<EffectId>) -> EffectId {
        self.push_effect(EffectNode::Labels { labels, tail })
    }

    /// Follow links to a node that is not a link. A repeated id is a link cycle.
    pub(super) fn find_effect(&self, mut id: EffectId) -> EffectId {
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

    pub(super) fn stack_var(&mut self) -> StackId {
        self.push_stack(StackNode::Var)
    }

    pub(super) fn stack_rigid(&mut self, name: &str) -> StackId {
        self.push_stack(StackNode::Rigid {
            name: name.to_string(),
            hidden: name.is_empty(),
            quote_skolem: false,
        })
    }

    pub(super) fn stack_quote_skolem(&mut self) -> StackId {
        self.push_stack(StackNode::Rigid {
            name: String::new(),
            hidden: true,
            quote_skolem: true,
        })
    }

    pub(super) fn stack_empty(&mut self) -> StackId {
        if let Some(id) = self.empty {
            return id;
        }
        let id = self.push_stack(StackNode::Empty);
        self.empty = Some(id);
        id
    }

    pub(super) fn stack_cons(&mut self, rest: StackId, ty: TyId) -> StackId {
        self.push_stack(StackNode::Cons(rest, ty))
    }

    pub(super) fn kind_type(&mut self) -> KindId {
        if let Some(id) = self.type_kind {
            return id;
        }
        let id = self.push_kind(KindNode::Type);
        self.type_kind = Some(id);
        id
    }

    pub(super) fn kind_var(&mut self) -> KindId {
        self.push_kind(KindNode::Var)
    }

    pub(super) fn kind_arrow(&mut self, arg: KindId, result: KindId) -> KindId {
        self.push_kind(KindNode::Arrow(arg, result))
    }

    pub(super) fn push_kind(&mut self, node: KindNode) -> KindId {
        let id = KindId(self.kinds.len() as u32);
        self.kinds.push(node);
        id
    }

    pub(super) fn ty_of_kind(&mut self, kind: KindId) -> TyId {
        let id = self.push_ty(TyNode::Template);
        self.ty_kind.insert(id, kind);
        id
    }

    pub(super) fn ctor_kind(&mut self, arity: usize) -> KindId {
        let mut kind = self.kind_type();
        for _ in 0..arity {
            let arg = self.kind_type();
            kind = self.kind_arrow(arg, kind);
        }
        kind
    }

    /// Follow links to a node that is not a link. A repeated id is a link cycle.
    pub(super) fn find_kind(&self, mut id: KindId) -> KindId {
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


    pub(super) fn show_kind(&self, kind: KindId) -> String {
        self.show_kind_prec(kind, false)
    }

    pub(super) fn show_kind_prec(&self, kind: KindId, atom: bool) -> String {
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


    pub(super) fn prefix_len(&self, current: StackId) -> usize {
        self.split_stack(current).1.len()
    }

}

impl Scope {
    pub(super) fn new() -> Self {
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

pub(super) enum EffectEnd {
    Flex(EffectId),
    Skolem(EffectId),
}

pub(super) fn format_effect(labels: &[String], tail: Option<&str>) -> String {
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

