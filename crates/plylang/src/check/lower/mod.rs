//! Lower a checked module to direct-style ANF.
//!
//! The operand stack is the concrete prefix. A word's own prefix is the cons
//! spine above its tail node; following that tail's link would pass the
//! caller's locals into the callee. A shuffle reuses those operands. A visible
//! quotation is inlined, so a tail it does not consume stays in the caller
//! even when two `if` branches were written with different arities.
//!
//! A quotation literal stays pending until the word that uses it has ascribed
//! its input. `cons` only records the captured value. The body is lowered
//! later, so `call` inside it sees that value's arity.

use std::collections::HashMap;

use crate::anf::{AnfCtor, AnfData, AnfDef, AnfModule, AnfVar, Expr, Let, LocalId, QuoteForm, Value};
use crate::ast::{Item, Lit, Module, Term, TermNode};
use crate::builtin::{self, Lowering};
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;

mod combinators;
mod dicts;
mod patterns;
#[cfg(test)]
mod tests;

use super::{Checker, DeferredField, EffectId, StackId, StackNode, SynthDef, TyId, TyNode};

pub(crate) fn to_anf(module: &Module) -> Result<AnfModule, Diagnostic> {
    super::with_checker(|checker| checker.lower_module(module))
}

pub fn javascript(module: &Module) -> Result<String, Diagnostic> {
    Ok(to_anf(module)?.javascript())
}

#[derive(Clone)]
pub(super) enum LocalEntry {
    /// Immutable named signature parameter (from `.name Type`). Pushes `LocalId` directly.
    Param(LocalId),
    /// Mutable local variable (from `.x :` / `.x =`). Reading snapshots via `Value::Read`.
    MutVar(LocalId),
    /// Local word (from `.f ( sig ) [ body ] ::` or `<expr> .f ( sig ) ::`).
    LocalWord {
        fun: LocalId,
        arity_in: usize,
        arity_out: usize,
    },
    /// Local `data` / `newtype` constructor (constructed inline via `Value::LocalCtor`).
    LocalCtor {
        tag: String,
        fields: usize,
        names: Vec<Option<String>>,
        newtype: bool,
    },
}

#[derive(Clone)]
pub(super) enum Operand {
    Local(LocalId),
    Quote(QuoteForm),
    /// The body waits until a use ascribes `input`.
    Pending(PendingForm),
}

#[derive(Clone)]
pub(super) struct PendingForm {
    span: Span,
    terms: Vec<Term>,
    clauses: Option<Vec<crate::ast::Clause>>,
    pub(super) env: Vec<HashMap<String, LocalEntry>>,
    /// Schemes in scope when the quotation was built. Realizing restores them
    /// so a name closed over by the body is still a word.
    locals: Vec<HashMap<String, super::SemScheme>>,
    local_vars: Vec<HashMap<String, TyId>>,
    type_scope: Option<super::LocalTypeScope>,
    /// Current polymorphic function type of this quotation (after any `cons`).
    fun_ty: TyId,
    effect: EffectId,
    /// Values `cons` pushed, first cons first. Stored as `Operand` so captured
    /// quotations inline when called instead of forcing premature closures.
    captures: Vec<(Operand, TyId)>,
}

pub(super) struct Frame {
    /// Bottom to top.
    pub(super) stack: Vec<Operand>,
    /// Inputs discovered from a flexible quotation tail, bottom to top.
    pub(super) params: Vec<LocalId>,
    pub(super) flexible: bool,
    pub(super) lets: Vec<Let>,
    env: Vec<HashMap<String, LocalEntry>>,
    /// True once execution in this frame has unconditionally thrown.
    pub(super) diverged: bool,
}

impl Frame {
    pub(super) fn find_env(&self, name: &str) -> Option<LocalEntry> {
        for map in self.env.iter().rev() {
            if let Some(entry) = map.get(name) {
                return Some(entry.clone());
            }
        }
        None
    }

    pub(super) fn prepend_params(&mut self, checker: &mut Checker, count: usize) {
        let mut extra = Vec::with_capacity(count);
        for _ in 0..count {
            extra.push(checker.fresh_local());
        }
        self.params.splice(0..0, extra.iter().copied());
        let operands = extra.into_iter().map(Operand::Local);
        self.stack.splice(0..0, operands);
    }

    pub(super) fn pop_n(&mut self, checker: &mut Checker, count: usize) -> Vec<Operand> {
        if self.stack.len() < count {
            let deficit = count - self.stack.len();
            if !self.flexible {
                panic!(
                    "stack underflow while lowering ({count} needed, {} present)",
                    self.stack.len()
                );
            }
            self.prepend_params(checker, deficit);
        }
        let at = self.stack.len() - count;
        self.stack.split_off(at)
    }

    pub(super) fn pop_one(&mut self, checker: &mut Checker) -> Operand {
        self.pop_n(checker, 1).pop().expect("pop one")
    }

    pub(super) fn force(&mut self, checker: &mut Checker, operand: Operand) -> Result<LocalId, Diagnostic> {
        self.force_as(checker, operand, None)
    }

    pub(super) fn force_as(
        &mut self,
        checker: &mut Checker,
        operand: Operand,
        expected: Option<TyId>,
    ) -> Result<LocalId, Diagnostic> {
        let target_arity = expected.and_then(|ty| checker.fun_arity(ty));
        match operand {
            Operand::Local(id) => {
                if let (Some((exp_in, exp_out)), Some((act_in, act_out))) =
                    (target_arity, checker.local_arity(id))
                {
                    if exp_in > act_in && exp_in - act_in == exp_out - act_out {
                        let shift = exp_in - act_in;
                        let form = checker.lift_local_fn(id, act_in, act_out, shift);
                        return self.emit_quote_form(checker, form, expected);
                    }
                }
                Ok(id)
            }
            Operand::Pending(pending) => {
                let quote = checker.realize_as(pending, expected)?;
                self.force_as(checker, Operand::Quote(quote), expected)
            }
            Operand::Quote(mut quote) => {
                if let Some((exp_in, exp_out)) = target_arity {
                    let act_in = quote.params.len();
                    let act_out = quote.body.result.len();
                    if (quote.body.diverges() && exp_in > act_in)
                        || (exp_in > act_in && exp_in - act_in == exp_out - act_out)
                    {
                        quote = checker.lift_quote_form(quote, exp_in - act_in);
                    }
                }
                self.emit_quote_form(checker, quote, expected)
            }
        }
    }

    fn emit_quote_form(
        &mut self,
        checker: &mut Checker,
        quote: QuoteForm,
        ty: Option<TyId>,
    ) -> Result<LocalId, Diagnostic> {
        let id = checker.fresh_local();
        let out_arity = if quote.body.diverges() {
            ty.and_then(|t| checker.fun_arity(t))
                .map(|(_, out)| out)
                .unwrap_or(quote.body.result.len())
        } else {
            quote.body.result.len()
        };
        checker
            .fn_arity
            .insert(id, (quote.params.len(), out_arity));
        if let Some(ty) = ty {
            checker.local_tys.insert(id, ty);
        }
        self.lets.push(Let {
            binds: vec![id],
            value: Value::Quote(quote),
        });
        Ok(id)
    }
}

impl Checker {
    fn lower_module(&mut self, module: &Module) -> Result<AnfModule, Diagnostic> {
        self.prepare(module)?;
        self.check_bodies(module)?;
        self.lower_prepared(module)
    }

    pub(crate) fn lower_prepared(&mut self, module: &Module) -> Result<AnfModule, Diagnostic> {
        let mut defs = Vec::new();
        let bodies: Vec<crate::ast::Def> = module
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Def(def)
                    if def.has_body || !def.body.is_empty() || !def.clauses.is_empty() =>
                {
                    Some(def.clone())
                }
                _ => None,
            })
            .collect();
        for def in &bodies {
            defs.push(self.lower_def(module, def)?);
        }
        let synths = self.synth_defs.clone();
        for synth in &synths {
            defs.push(self.lower_synth_def(synth)?);
        }
        let mut vars = Vec::new();
        for item in &module.items {
            let Item::Exec(terms) = item else {
                continue;
            };
            for term in terms {
                match &term.node {
                    TermNode::VarDecl { name, .. } => {
                        let standalone = self.module_key.is_empty() && !module.has_exports();
                        vars.push(AnfVar {
                            name: name.clone(),
                            export: standalone || var_is_exported(module, name),
                            is_fn: false,
                        });
                    }
                    TermNode::LocalDef(def) => {
                        let standalone = self.module_key.is_empty() && !module.has_exports();
                        vars.push(AnfVar {
                            name: def.name.clone(),
                            export: standalone || crate::surface::js_exports_def(module, def),
                            is_fn: true,
                        });
                    }
                    _ => {}
                }
            }
        }
        let init = if module.has_top_level_code() {
            Some(self.lower_init(module)?)
        } else {
            None
        };
        let datas = module
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Data(data) if !data.ctors.is_empty() => Some(AnfData {
                    ctors: data
                        .ctors
                        .iter()
                        .map(|ctor| AnfCtor {
                            name: ctor.name.clone(),
                            fields: ctor.fields.len(),
                            names: ctor.fields.iter().map(|field| field.name.clone()).collect(),
                            newtype: data.newtype,
                        })
                        .collect(),
                }),
                _ => None,
            })
            .collect();
        let checks = if self.check_probes {
            self.lower_checks(module)?
        } else {
            Vec::new()
        };
        let anf = AnfModule {
            datas,
            dicts: std::mem::take(&mut self.dict_lets),
            defs,
            vars,
            init,
            checks,
            method_homes: std::mem::take(&mut self.method_homes),
        };
        Ok(anf)
    }

    fn lower_init(&mut self, module: &Module) -> Result<AnfDef, Diagnostic> {
        self.lower_kept(|checker| checker.lower_init_pass(module))
    }

    fn lower_init_pass(&mut self, module: &Module) -> Result<AnfDef, Diagnostic> {
        self.assumption_locals.clear();
        self.assumptions.clear();
        let saved = self.ambient.take();
        self.deferred.clear();
        self.deferred_fields.clear();
        self.enclosing_stacks.clear();
        let mut frame = Frame {
            stack: Vec::new(),
            params: Vec::new(),
            flexible: false,
            lets: Vec::new(),
            env: vec![HashMap::new()],
            diverged: false,
        };
        let scope_mark = self.enter_local_scope(HashMap::new());
        self.at_module_top = true;
        let mut stack = self.stack_empty();
        let mut last_span = module.span;
        let mut lowered = Ok(stack);
        for item in &module.items {
            let Item::Exec(terms) = item else {
                continue;
            };
            if let Some(last) = terms.last() {
                last_span = last.span;
            }
            match self.lower_terms(terms, stack, &mut frame) {
                Ok(next) => {
                    stack = next;
                    lowered = Ok(next);
                }
                Err(error) => {
                    lowered = Err(error);
                    break;
                }
            }
        }
        self.at_module_top = false;
        let scope_ok = self.leave_local_scope(scope_mark, lowered.as_ref().ok().copied(), last_span);
        let end = match lowered.and_then(|s| scope_ok.map(|()| s)) {
            Ok(end) => end,
            Err(error) => {
                self.deferred.clear();
                self.deferred_fields.clear();
                self.enclosing_stacks.clear();
                self.ambient = saved;
                self.assumptions.clear();
                self.assumption_locals.clear();
                return Err(error);
            }
        };
        self.finish_deferred_fields()?;
        let result = drain_results_as(self, &mut frame, end)?;
        let finished = self.finish_deferred();
        self.ambient = saved;
        self.assumptions.clear();
        self.assumption_locals.clear();
        finished?;
        Ok(AnfDef {
            name: "ply$init".to_string(),
            export: false,
            params: Vec::new(),
            body: Expr {
                lets: frame.lets,
                result,
            },
        })
    }

    fn lower_synth_def(&mut self, synth: &SynthDef) -> Result<AnfDef, Diagnostic> {
        self.lower_kept(|checker| checker.lower_synth_def_pass(synth))
    }

    fn lower_synth_def_pass(&mut self, synth: &SynthDef) -> Result<AnfDef, Diagnostic> {
        let (input, output, effect, constraints, bound_vars) =
            self.instantiate_scheme_with_vars(&synth.scheme, true);
        let saved = self.ambient.replace(effect);
        self.assumption_locals.clear();
        let mut params = Vec::new();
        for _ in &constraints {
            let id = self.fresh_local();
            self.assumption_locals.push(id);
            params.push(id);
        }
        self.assumptions = constraints;
        self.deferred.clear();
        self.deferred_fields.clear();
        self.enclosing_stacks.clear();
        let mut stack = Vec::new();
        for ty in self.cons_tys(input) {
            let id = self.fresh_local();
            self.note_fn(id, ty);
            params.push(id);
            stack.push(Operand::Local(id));
        }
        let mut frame = Frame {
            stack,
            params: Vec::new(),
            flexible: false,
            lets: Vec::new(),
            env: vec![HashMap::new()],
            diverged: false,
        };
        self.scoped_ty_vars.push(bound_vars);
        let scope_mark = self.enter_local_scope(HashMap::new());
        let lowered = if synth.clauses.is_empty() {
            self.lower_terms(&synth.body, input, &mut frame)
        } else {
            self.lower_clauses(&synth.clauses, synth.name_span, input, output, &mut frame)
        };
        let scope_ok =
            self.leave_local_scope(scope_mark, lowered.as_ref().ok().copied(), synth.name_span);
        self.scoped_ty_vars.pop();
        let end = match lowered.and_then(|s| scope_ok.map(|()| s)) {
            Ok(end) => end,
            Err(error) => {
                self.deferred.clear();
                self.deferred_fields.clear();
                self.enclosing_stacks.clear();
                self.ambient = saved;
                self.assumptions.clear();
                self.assumption_locals.clear();
                return Err(error);
            }
        };
        if let Err(message) = self.unify_stack(end, output) {
            self.deferred.clear();
            self.deferred_fields.clear();
            self.enclosing_stacks.clear();
            self.ambient = saved;
            self.assumptions.clear();
            self.assumption_locals.clear();
            return Err(self.error(synth.name_span, message));
        }
        self.finish_deferred_fields()?;
        let result = drain_results_as(self, &mut frame, output)?;
        let finished = self.finish_deferred();
        self.ambient = saved;
        self.assumptions.clear();
        self.assumption_locals.clear();
        finished?;
        self.escaped_effect(synth.name_span)?;
        Ok(AnfDef {
            name: synth.name.clone(),
            export: true,
            params,
            body: Expr {
                lets: frame.lets,
                result,
            },
        })
    }

    /// Picture and program, each a function of no arguments. Source order.
    fn lower_checks(&mut self, module: &Module) -> Result<Vec<crate::anf::AnfCheck>, Diagnostic> {
        let mut checks = Vec::new();
        let probes: Vec<crate::ast::Probe> = module
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Probe(probe) => Some(probe.clone()),
                _ => None,
            })
            .collect();
        for (index, probe) in probes.iter().enumerate() {
            let want = self.lower_check_def(&format!("ply_want_{index}"), &probe.picture)?;
            let body = self.lower_check_def(&format!("ply_check_{index}"), &probe.body)?;
            if !want.body.diverges()
                && !body.body.diverges()
                && want.body.result.len() != body.body.result.len()
            {
                return Err(self.error(
                    probe.name_span,
                    Error::TypeMismatch {
                        expected: format!("{} values", want.body.result.len()),
                        found: format!("{} values", body.body.result.len()),
                    },
                ));
            }
            checks.push(crate::anf::AnfCheck { want, body });
        }
        Ok(checks)
    }

    fn lower_check_def(
        &mut self,
        name: &str,
        terms: &[crate::ast::Term],
    ) -> Result<AnfDef, Diagnostic> {
        self.lower_kept(|checker| checker.lower_check_pass(name, terms))
    }

    fn lower_check_pass(
        &mut self,
        name: &str,
        terms: &[crate::ast::Term],
    ) -> Result<AnfDef, Diagnostic> {
        self.assumption_locals.clear();
        self.assumptions.clear();
        let saved = self.ambient.take();
        self.deferred.clear();
        self.deferred_fields.clear();
        self.enclosing_stacks.clear();
        let mut frame = Frame {
            stack: Vec::new(),
            params: Vec::new(),
            flexible: false,
            lets: Vec::new(),
            env: vec![HashMap::new()],
            diverged: false,
        };
        let scope_mark = self.enter_local_scope(HashMap::new());
        let input = self.stack_empty();
        let lowered = self.lower_terms(terms, input, &mut frame);
        let span = terms.last().map(|t| t.span).unwrap_or(Span::new(0, 0));
        let scope_ok = self.leave_local_scope(scope_mark, lowered.as_ref().ok().copied(), span);
        let end = match lowered.and_then(|s| scope_ok.map(|()| s)) {
            Ok(end) => end,
            Err(error) => {
                self.deferred.clear();
                self.deferred_fields.clear();
                self.enclosing_stacks.clear();
                self.ambient = saved;
                self.assumptions.clear();
                self.assumption_locals.clear();
                return Err(error);
            }
        };
        self.finish_deferred_fields()?;
        let result = drain_results_as(self, &mut frame, end)?;
        let finished = self.finish_deferred();
        self.ambient = saved;
        self.assumptions.clear();
        self.assumption_locals.clear();
        finished?;
        Ok(AnfDef {
            name: name.to_string(),
            export: true,
            params: Vec::new(),
            body: Expr {
                lets: frame.lets,
                result,
            },
        })
    }

    fn lower_def(
        &mut self,
        module: &crate::ast::Module,
        def: &crate::ast::Def,
    ) -> Result<AnfDef, Diagnostic> {
        self.lower_kept(|checker| checker.lower_def_pass(module, def))
    }

    /// The first pass records dictionaries it could solve. A deferred use makes
    /// that pass disposable, so its constants are dropped before the second pass
    /// builds the ones that are actually emitted.
    fn lower_kept(
        &mut self,
        mut pass: impl FnMut(&mut Self) -> Result<AnfDef, Diagnostic>,
    ) -> Result<AnfDef, Diagnostic> {
        self.use_dicts.clear();
        self.deferred.clear();
        self.drop_pending_dicts();
        let first = match pass(self) {
            Ok(def) => def,
            Err(error) => {
                self.drop_pending_dicts();
                return Err(error);
            }
        };
        if self.use_dicts.is_empty() {
            self.commit_dicts();
            return Ok(first);
        }
        self.drop_pending_dicts();
        let second = match pass(self) {
            Ok(def) => def,
            Err(error) => {
                self.drop_pending_dicts();
                return Err(error);
            }
        };
        self.use_dicts.clear();
        self.commit_dicts();
        Ok(second)
    }

    fn lower_def_pass(
        &mut self,
        module: &crate::ast::Module,
        def: &crate::ast::Def,
    ) -> Result<AnfDef, Diagnostic> {
        let scheme = self.lookup(&def.name).expect("def was registered");
        let (input, output, effect, constraints, bound_vars) =
            self.instantiate_scheme_with_vars(&scheme, true);
        let saved = self.ambient.replace(effect);
        self.assumption_locals.clear();
        let mut params = Vec::new();
        for _ in &constraints {
            let id = self.fresh_local();
            self.assumption_locals.push(id);
            params.push(id);
        }
        self.assumptions = constraints;
        self.deferred.clear();
        self.deferred_fields.clear();
        self.enclosing_stacks.clear();
        let (tail, input_tys) = self.split_stack_spine(input);
        let mut body_input = tail;
        let mut stack = Vec::new();
        let mut initial_locals = HashMap::new();
        let mut initial_env = HashMap::new();
        for (index, ty) in input_tys.into_iter().enumerate() {
            let id = self.fresh_local();
            self.note_fn(id, ty);
            params.push(id);
            if let Some(Some((name, _))) = def.param_names.get(index) {
                initial_locals.insert(name.clone(), self.binding_scheme(ty));
                initial_env.insert(name.clone(), LocalEntry::Param(id));
            } else {
                body_input = self.stack_cons(body_input, ty);
                stack.push(Operand::Local(id));
            }
        }
        let mut frame = Frame {
            stack,
            params: Vec::new(),
            flexible: false,
            lets: Vec::new(),
            env: vec![initial_env],
            diverged: false,
        };
        self.scoped_ty_vars.push(bound_vars);
        let scope_mark = self.enter_local_scope(initial_locals);
        let lowered = if def.clauses.is_empty() {
            self.lower_terms(&def.body, body_input, &mut frame)
        } else {
            self.lower_clauses(&def.clauses, def.name_span, body_input, output, &mut frame)
        };
        let scope_ok =
            self.leave_local_scope(scope_mark, lowered.as_ref().ok().copied(), def.name_span);
        self.scoped_ty_vars.pop();
        let end = match lowered.and_then(|s| scope_ok.map(|()| s)) {
            Ok(end) => end,
            Err(error) => {
                self.deferred.clear();
                self.deferred_fields.clear();
                self.enclosing_stacks.clear();
                self.ambient = saved;
                self.assumptions.clear();
                self.assumption_locals.clear();
                return Err(error);
            }
        };
        if let Err(message) = self.unify_stack(end, output) {
            self.deferred.clear();
            self.deferred_fields.clear();
            self.enclosing_stacks.clear();
            self.ambient = saved;
            self.assumptions.clear();
            self.assumption_locals.clear();
            return Err(self.error(def.name_span, message));
        }
        self.finish_deferred_fields()?;
        let result = drain_results_as(self, &mut frame, output)?;
        let finished = self.finish_deferred();
        self.ambient = saved;
        self.assumptions.clear();
        self.assumption_locals.clear();
        finished?;
        self.escaped_effect(def.name_span)?;
        let concrete = self.cons_len(output);
        if !frame.diverged && result.len() != concrete {
            panic!(
                "{}: anf produced {} values, signature output has {concrete}",
                def.name,
                result.len()
            );
        }
        let standalone = self.module_key.is_empty() && !module.has_exports();
        Ok(AnfDef {
            name: def.name.clone(),
            export: standalone || crate::surface::js_exports_def(module, def),
            params,
            body: Expr {
                lets: frame.lets,
                result,
            },
        })
    }

    fn lower_terms(
        &mut self,
        terms: &[Term],
        mut stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        for term in terms {
            if frame.diverged {
                stack = self.check_term(term, stack)?;
                continue;
            }
            stack = self.lower_term(term, stack, frame)?;
        }
        Ok(stack)
    }

    fn lower_term(
        &mut self,
        term: &Term,
        stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        let output = match &term.node {
            TermNode::Word(name) => self.lower_word(term.span, name, stack, frame)?,
            TermNode::Lit(lit) => self.lower_lit(lit, stack, frame),
            TermNode::Quote(terms) => {
                let fun_ty = self.infer_quote_ty(term.span, terms, stack)?;
                let exposed = self.expose(fun_ty);
                let effect = match self.tys[exposed.0 as usize] {
                    TyNode::Fun { effect, .. } => effect,
                    _ => self.effect_var(),
                };
                frame.stack.push(Operand::Pending(PendingForm {
                    span: term.span,
                    terms: terms.clone(),
                    clauses: None,
                    env: frame.env.clone(),
                    locals: self.locals.clone(),
                    local_vars: self.local_vars.clone(),
                    type_scope: self.capture_local_type_scope(),
                    fun_ty,
                    effect,
                    captures: Vec::new(),
                }));
                self.stack_cons(stack, fun_ty)
            }
            TermNode::Match(clauses) => {
                let fun_ty = self.infer_match_quote_ty(term.span, clauses, stack)?;
                let exposed = self.expose(fun_ty);
                let effect = match self.tys[exposed.0 as usize] {
                    TyNode::Fun { effect, .. } => effect,
                    _ => self.effect_var(),
                };
                frame.stack.push(Operand::Pending(PendingForm {
                    span: term.span,
                    terms: Vec::new(),
                    clauses: Some(clauses.clone()),
                    env: frame.env.clone(),
                    locals: self.locals.clone(),
                    local_vars: self.local_vars.clone(),
                    type_scope: self.capture_local_type_scope(),
                    fun_ty,
                    effect,
                    captures: Vec::new(),
                }));
                self.stack_cons(stack, fun_ty)
            }
            TermNode::Field(name) => {
                let output = self.project_field(term.span, name, stack)?;
                let is_newtype = self
                    .top_slot(stack)
                    .is_some_and(|(_, ty)| self.is_newtype_ty(ty));
                let operand = frame.pop_one(self);
                let base = frame.force(self, operand)?;
                let id = if is_newtype {
                    base
                } else {
                    let id = self.fresh_local();
                    frame.lets.push(Let {
                        binds: vec![id],
                        value: Value::Prop {
                            base,
                            name: name.clone(),
                        },
                    });
                    id
                };
                // A field may be a quotation. `call` needs the arity on this local,
                // the same way a pattern bind and a parameter already record it.
                if let Some(ty) = self.cons_tys(output).last().copied() {
                    self.note_fn(id, ty);
                }
                frame.stack.push(Operand::Local(id));
                output
            }
            TermNode::Unpack(name) => self.lower_unpack(term.span, name, stack, frame)?,
            TermNode::FieldSet(name) => self.lower_set_field(term.span, name, stack, frame)?,
            TermNode::RecordConstruct {
                ctor,
                ctor_span,
                fields,
            } => self.lower_record_construct(term.span, ctor, *ctor_span, fields, stack, frame)?,
            TermNode::RecordUpdate { fields } => {
                self.lower_record_update(term.span, fields, stack, frame)?
            }
            TermNode::VarDecl {
                name,
                name_span,
                ty,
                mutable,
                ..
            } => self.lower_var_decl(*name_span, name, ty.as_ref(), *mutable, stack, frame)?,
            TermNode::VarSet { name, .. } => self.lower_var_set(term.span, name, stack, frame)?,
            TermNode::LocalDef(def) => self.lower_local_def(def, stack, frame)?,
            TermNode::LocalData(data) => self.lower_local_data(data, stack, frame)?,
            TermNode::LocalSynonym(syn) => {
                self.check_local_synonym(syn)?;
                stack
            }
            TermNode::Array(elements) => self.lower_array(elements, stack, frame)?,
        };
        let concrete = self.cons_len(output);
        if !frame.diverged && concrete != frame.stack.len() {
            panic!(
                "concrete stack {concrete}, operands {} after {:?}",
                frame.stack.len(),
                term.node
            );
        }
        Ok(output)
    }

    fn lower_lit(&mut self, lit: &Lit, stack: StackId, frame: &mut Frame) -> StackId {
        let ty = match lit {
            Lit::Int(_) => self.ty_ctor("Int", Vec::new()),
            Lit::Number(_) => self.ty_ctor("Num", Vec::new()),
            Lit::String(_) => self.ty_ctor("Str", Vec::new()),
            Lit::Bool(_) => self.ty_ctor("Bool", Vec::new()),
            Lit::Unit => self.ty_ctor("Unit", Vec::new()),
        };
        let id = self.fresh_local();
        frame.lets.push(Let {
            binds: vec![id],
            value: Value::Lit(lit.clone()),
        });
        frame.stack.push(Operand::Local(id));
        self.stack_cons(stack, ty)
    }

    fn lower_var_decl(
        &mut self,
        span: Span,
        name: &str,
        ann: Option<&crate::ast::Type>,
        mutable: bool,
        stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        let (_, slot_ty) = self.pop_slot(stack, span)?;
        let output = self.check_var_decl(span, name, ann, mutable, stack)?;
        let operand = frame.pop_one(self);
        let init_id = frame.force_as(self, operand, Some(slot_ty))?;
        if self.at_module_top && self.locals.len() == 1 {
            frame.lets.push(Let {
                binds: Vec::new(),
                value: Value::Call {
                    word: format!("ply_set_{name}"),
                    args: vec![init_id],
                },
            });
            return Ok(output);
        }
        let var_id = self.fresh_local();
        let var_ty = self
            .local_vars
            .last()
            .and_then(|m| m.get(name).copied())
            .unwrap_or(slot_ty);
        self.note_fn(var_id, var_ty);
        if !self.fn_arity.contains_key(&var_id) {
            if let Some(arity) = self.local_arity(init_id) {
                self.fn_arity.insert(var_id, arity);
            } else if let Some(arity) = self.bind_arity.get(&(span, name.to_string())) {
                self.fn_arity.insert(var_id, *arity);
            }
        }
        frame.lets.push(Let {
            binds: vec![var_id],
            value: Value::Var(init_id),
        });
        frame
            .env
            .last_mut()
            .expect("locals frame")
            .insert(name.to_string(), LocalEntry::MutVar(var_id));
        Ok(output)
    }

    fn lower_var_set(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        let expected = self
            .local_vars
            .iter()
            .rev()
            .find_map(|frame| frame.get(name).copied())
            .or_else(|| self.module_vars.get(name).copied());
        let output = self.check_var_set(span, name, stack)?;
        let operand = frame.pop_one(self);
        let value = frame.force_as(self, operand, expected)?;
        if let Some(LocalEntry::MutVar(target)) = frame.find_env(name) {
            frame.lets.push(Let {
                binds: Vec::new(),
                value: Value::Assign { target, value },
            });
        } else {
            frame.lets.push(Let {
                binds: Vec::new(),
                value: Value::Call {
                    word: format!("ply_set_{name}"),
                    args: vec![value],
                },
            });
        }
        Ok(output)
    }

    fn lower_local_def(
        &mut self,
        def: &crate::ast::Def,
        stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        let is_top = self.at_module_top && self.locals.len() == 1;
        let scheme = if is_top {
            self.words
                .get(&def.name)
                .cloned()
                .ok_or_else(|| self.error(def.name_span, Error::UndefinedWord(def.name.clone())))?
        } else {
            let mut scope = self.current_type_scope();
            if def.from_stack && def.scheme.effect.effects.is_none() && self.ambient.is_some() {
                scope.implicit_effect = self.ambient;
            }
            self.elaborate_with(&def.scheme, def.name_span, scope, 0)?
        };
        if def.from_stack {
            let (rest, slot_ty) = self.pop_slot(stack, def.span)?;
            let (input, output, effect, _) = self.instantiate_scheme(&scheme, true);
            let expected_fun = self.ty_fun(input, output, effect);
            let arity_in = self.own_len(input);
            let arity_out = self.own_len(output);
            self.unify_ty(slot_ty, expected_fun)
                .map_err(|message| self.error(def.name_span, message))?;
            let operand = frame.pop_one(self);
            let fun_id = frame.force_as(self, operand, Some(expected_fun))?;
            if is_top {
                frame.lets.push(Let {
                    binds: Vec::new(),
                    value: Value::Call {
                        word: format!("ply_set_{}", def.name),
                        args: vec![fun_id],
                    },
                });
            } else {
                let slot = self.locals.len() - 1;
                self.locals[slot].insert(def.name.clone(), scheme);
                frame.env.last_mut().expect("locals frame").insert(
                    def.name.clone(),
                    LocalEntry::LocalWord {
                        fun: fun_id,
                        arity_in,
                        arity_out,
                    },
                );
            }
            return Ok(rest);
        }
        let slot = self.locals.len() - 1;
        self.locals[slot].insert(def.name.clone(), scheme.clone());
        let (input, output, effect, constraints, bound_vars) =
            self.instantiate_scheme_with_vars(&scheme, true);
        let arity_in = self.cons_len(input);
        let arity_out = self.cons_len(output);
        let fun_id = self.fresh_local();
        frame.env.last_mut().expect("locals frame").insert(
            def.name.clone(),
            LocalEntry::LocalWord {
                fun: fun_id,
                arity_in,
                arity_out,
            },
        );
        let saved_ambient = self.ambient.replace(effect);
        let saved_assumptions = self.assumptions.clone();
        let saved_assumption_locals = self.assumption_locals.clone();
        let saved_top = self.at_module_top;
        self.at_module_top = false;
        let mut fn_params = Vec::new();
        for constraint in constraints {
            let id = self.fresh_local();
            self.assumptions.push(constraint);
            self.assumption_locals.push(id);
            fn_params.push(id);
        }
        let (tail, input_tys) = self.split_stack_spine(input);
        let mut body_input = tail;
        let mut sub_stack = Vec::new();
        let mut param_locals = HashMap::new();
        let mut param_env = HashMap::new();
        for (index, ty) in input_tys.into_iter().enumerate() {
            let id = self.fresh_local();
            self.note_fn(id, ty);
            fn_params.push(id);
            if let Some(Some((name, _))) = def.param_names.get(index) {
                param_locals.insert(name.clone(), self.binding_scheme(ty));
                param_env.insert(name.clone(), LocalEntry::Param(id));
            } else {
                body_input = self.stack_cons(body_input, ty);
                sub_stack.push(Operand::Local(id));
            }
        }
        let mut sub_env = frame.env.clone();
        sub_env.push(param_env);
        let mut sub_frame = Frame {
            stack: sub_stack,
            params: Vec::new(),
            flexible: false,
            lets: Vec::new(),
            env: sub_env,
            diverged: false,
        };
        self.scoped_ty_vars.push(bound_vars);
        let scope_mark = self.enter_local_scope(param_locals);
        let lowered = if def.clauses.is_empty() {
            self.lower_terms(&def.body, body_input, &mut sub_frame)
        } else {
            self.lower_clauses(&def.clauses, def.name_span, body_input, output, &mut sub_frame)
        };
        let scope_ok =
            self.leave_local_scope(scope_mark, lowered.as_ref().ok().copied(), def.name_span);
        self.scoped_ty_vars.pop();
        self.at_module_top = saved_top;
        self.ambient = saved_ambient;
        self.assumptions = saved_assumptions;
        self.assumption_locals = saved_assumption_locals;
        let end = lowered.and_then(|s| scope_ok.map(|()| s))?;
        self.unify_stack(end, output)
            .map_err(|message| self.error(def.name_span, message))?;
        let result = drain_results_as(self, &mut sub_frame, output)?;
        frame.lets.push(Let {
            binds: vec![fun_id],
            value: Value::LocalFn {
                params: fn_params,
                body: Expr {
                    lets: sub_frame.lets,
                    result,
                },
            },
        });
        Ok(stack)
    }

    fn lower_local_data(
        &mut self,
        data: &crate::ast::Data,
        stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        self.check_local_data(data)?;
        let env = frame.env.last_mut().expect("locals frame");
        for ctor in &data.ctors {
            env.insert(
                ctor.name.clone(),
                LocalEntry::LocalCtor {
                    tag: ctor.name.clone(),
                    fields: ctor.fields.len(),
                    names: ctor.fields.iter().map(|f| f.name.clone()).collect(),
                    newtype: data.newtype,
                },
            );
        }
        Ok(stack)
    }

    fn lower_unpack(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        let narrowed = self.refinement_of(stack);
        let (_, data, ctor) =
            self.resolve_unpack(span, name, narrowed.as_ref().map(|r| r.tag.as_str()))?;
        let output = self.unpack_ctor(span, name, stack)?;
        let operand = frame.pop_one(self);
        let base = frame.force(self, operand)?;
        let width = ctor.fields.len();
        let all_out_tys = self.cons_tys(output);
        let field_tys = &all_out_tys[all_out_tys.len().saturating_sub(width)..];
        if data.newtype {
            if let Some(ty) = field_tys.first().copied() {
                self.note_fn(base, ty);
            }
            frame.stack.push(Operand::Local(base));
            return Ok(output);
        }
        for (index, field_ty) in field_tys.iter().copied().enumerate() {
            let step = Self::field_step(index, width, ctor.names.get(index));
            let id = self.materialize(frame, base, &[step]);
            self.note_fn(id, field_ty);
            frame.stack.push(Operand::Local(id));
        }
        Ok(output)
    }

    fn lower_set_field(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        let output = self.set_field(span, name, stack)?;
        let is_newtype = self
            .top_slot(stack)
            .and_then(|(under, _)| self.top_slot(under))
            .is_some_and(|(_, ty)| self.is_newtype_ty(ty));
        let value = frame.pop_one(self);
        let base = frame.pop_one(self);
        let value = frame.force(self, value)?;
        let base = frame.force(self, base)?;
        let id = if is_newtype {
            value
        } else {
            let id = self.fresh_local();
            frame.lets.push(Let {
                binds: vec![id],
                value: Value::SetProp {
                    base,
                    name: name.to_string(),
                    value,
                },
            });
            id
        };
        frame.stack.push(Operand::Local(id));
        Ok(output)
    }

    fn lower_record_construct(
        &mut self,
        _span: Span,
        ctor_name: &str,
        ctor_span: Span,
        fields: &[crate::ast::RecordField],
        mut stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        let (data_name, data, ctor) = self.resolve_record_ctor(ctor_span, ctor_name)?;
        let indices = self.validate_record_ctor_fields(ctor_span, &ctor, fields)?;
        let type_args: Vec<TyId> = data.params.iter().map(|_| self.ty_var()).collect();
        let field_tys = self.instantiate_fields(&data.params, &type_args, &ctor.fields);
        let mut ordered: Vec<Option<LocalId>> = vec![None; ctor.fields.len()];
        for (field, index) in fields.iter().zip(indices) {
            if frame.diverged {
                stack = self.check_terms(&field.terms, stack)?;
                let (rest, val_ty) = self.pop_slot(stack, field.name_span)?;
                self.unify_ty(val_ty, field_tys[index])
                    .map_err(|message| self.error(field.name_span, message))?;
                stack = rest;
                continue;
            }
            stack = self.lower_terms(&field.terms, stack, frame)?;
            let (rest, val_ty) = self.pop_slot(stack, field.name_span)?;
            self.unify_ty(val_ty, field_tys[index])
                .map_err(|message| self.error(field.name_span, message))?;
            self.settle_ready_fields()?;
            if !frame.diverged {
                let operand = frame.pop_one(self);
                let id = frame.force_as(self, operand, Some(field_tys[index]))?;
                ordered[index] = Some(id);
            }
            stack = rest;
        }
        let result_ty = self.ty_ctor(&data_name, type_args);
        let output = self.stack_cons(stack, result_ty);
        if frame.diverged {
            return Ok(output);
        }
        let args: Vec<LocalId> = ordered
            .into_iter()
            .map(|slot| slot.expect("validated record field"))
            .collect();
        if let Some(LocalEntry::LocalCtor {
            tag,
            names,
            newtype,
            ..
        }) = frame
            .env
            .iter()
            .rev()
            .find_map(|scope| scope.get(ctor_name))
            .cloned()
        {
            if newtype {
                frame.stack.push(Operand::Local(args[0]));
            } else {
                let id = self.fresh_local();
                frame.lets.push(Let {
                    binds: vec![id],
                    value: Value::LocalCtor {
                        tag,
                        fields: args,
                        names,
                        newtype,
                    },
                });
                frame.stack.push(Operand::Local(id));
            }
        } else {
            let id = self.fresh_local();
            frame.lets.push(Let {
                binds: vec![id],
                value: Value::Ctor {
                    name: ctor_name.to_string(),
                    fields: args,
                },
            });
            frame.stack.push(Operand::Local(id));
        }
        Ok(output)
    }

    fn lower_record_update(
        &mut self,
        span: Span,
        fields: &[crate::ast::RecordField],
        mut stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        let mut collected = Vec::with_capacity(fields.len());
        for field in fields {
            if frame.diverged {
                stack = self.check_terms(&field.terms, stack)?;
                let (rest, val_ty) = self.pop_slot(stack, field.name_span)?;
                collected.push((field.name.clone(), field.name_span, None, val_ty, None));
                stack = rest;
                continue;
            }
            stack = self.lower_terms(&field.terms, stack, frame)?;
            let val_ref = self.refinement_of(stack);
            let (rest, val_ty) = self.pop_slot(stack, field.name_span)?;
            let operand = if frame.diverged {
                None
            } else {
                Some(frame.pop_one(self))
            };
            collected.push((field.name.clone(), field.name_span, operand, val_ty, val_ref));
            stack = rest;
        }
        let mut ctor = self.refinement_of(stack);
        let (rest, base_ty) = self.pop_slot(stack, span)?;
        let exposed = self.expose(base_ty);
        let mut lowered_fields = Vec::with_capacity(collected.len());
        if matches!(self.tys[exposed.0 as usize], TyNode::Var | TyNode::Template) {
            for (name, name_span, operand, val_ty, _) in collected {
                self.deferred_fields.push(DeferredField {
                    span: name_span,
                    stack,
                    output: None,
                    base: base_ty,
                    name: name.clone(),
                    field: val_ty,
                    ctor: ctor.clone(),
                });
                if let Some(op) = operand {
                    let id = frame.force_as(self, op, Some(val_ty))?;
                    lowered_fields.push((name, id));
                }
            }
        } else {
            for (name, name_span, operand, val_ty, val_ref) in collected {
                let Some((field_ty, field_idx)) = self.product_field(
                    base_ty,
                    &name,
                    name_span,
                    ctor.as_ref().map(|r| r.tag.as_str()),
                )?
                else {
                    return Err(self.error(span, Error::ExpectedDataType(self.show_ty(base_ty))));
                };
                self.unify_ty(val_ty, field_ty)
                    .map_err(|message| self.error(name_span, message))?;
                if let (Some(ref mut r), Some(idx)) = (&mut ctor, field_idx) {
                    if idx < r.fields.len() {
                        r.fields[idx] = val_ref;
                    }
                }
                if let Some(op) = operand {
                    let id = frame.force_as(self, op, Some(field_ty))?;
                    lowered_fields.push((name, id));
                }
            }
        }
        let output = self.stack_cons(rest, base_ty);
        if let Some(ctor) = ctor {
            self.note_refine(output, ctor);
        }
        if frame.diverged {
            return Ok(output);
        }
        let base_op = frame.pop_one(self);
        let base = frame.force(self, base_op)?;
        let id = self.fresh_local();
        frame.lets.push(Let {
            binds: vec![id],
            value: Value::SetProps {
                base,
                fields: lowered_fields,
            },
        });
        frame.stack.push(Operand::Local(id));
        Ok(output)
    }

    /// The body runs on its own empty stack. Locals of the caller stay visible.
    /// The values left on that stack are the elements, bottom first.
    fn lower_array(
        &mut self,
        terms: &[Term],
        stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        let mut inner = Frame {
            stack: Vec::new(),
            params: Vec::new(),
            flexible: false,
            lets: Vec::new(),
            env: frame.env.clone(),
            diverged: false,
        };
        let mut acc = self.stack_empty();
        let mut spans = Vec::new();
        for term in terms {
            if inner.diverged {
                acc = self.check_term(term, acc)?;
                continue;
            }
            let before = self.stack_spine(acc);
            acc = self.lower_term(term, acc, &mut inner)?;
            let after = self.stack_spine(acc);
            let shared = Self::shared_spine(&before, &after);
            spans.truncate(shared);
            spans.extend(std::iter::repeat(term.span).take(after.len() - shared));
        }
        if inner.diverged {
            frame.lets.extend(inner.lets);
            frame.stack.clear();
            frame.diverged = true;
            let elem = self.ty_var();
            let ty = self.ty_ctor("Array", vec![elem]);
            return Ok(self.stack_cons(stack, ty));
        }
        let tys = self.cons_tys(acc);
        if tys.len() != inner.stack.len() || tys.len() != spans.len() {
            panic!(
                "array left {} values, {} operands, {} spans",
                tys.len(),
                inner.stack.len(),
                spans.len()
            );
        }
        let mut elem_ty = None;
        for (ty, span) in tys.into_iter().zip(spans) {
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
        let mut items = Vec::with_capacity(inner.stack.len());
        for operand in std::mem::take(&mut inner.stack) {
            items.push(inner.force_as(self, operand, Some(elem_ty))?);
        }
        frame.lets.extend(inner.lets);
        let id = self.fresh_local();
        frame.lets.push(Let {
            binds: vec![id],
            value: Value::Array(items),
        });
        frame.stack.push(Operand::Local(id));
        let ty = self.ty_ctor("Array", vec![elem_ty]);
        Ok(self.stack_cons(stack, ty))
    }

    /// Lower a `PendingForm` into a standalone JS `QuoteForm` matching
    /// `target_ty` (when its arity is known) or the quotation's own `fun_ty`.
    fn realize_as(
        &mut self,
        pending: PendingForm,
        target_ty: Option<TyId>,
    ) -> Result<QuoteForm, Diagnostic> {
        let own_parts = self.fun_parts(pending.fun_ty);
        let chosen = target_ty
            .and_then(|ty| self.fun_parts(ty))
            .filter(|(in_t, in_tys, out_t, _)| {
                in_t == out_t
                    && match &own_parts {
                        Some((oi, oin, oo, _)) if oi == oo => in_tys.len() >= oin.len(),
                        _ => true,
                    }
            })
            .or_else(|| own_parts.filter(|(in_t, _, out_t, _)| in_t == out_t));
        let Some((_, param_tys, _, expected_out_tys)) = chosen else {
            return Err(self.error(pending.span, Error::QuotationArityUnknown));
        };
        let tail = self.stack_var();
        let mut stack_ty = tail;
        let mut params = Vec::with_capacity(param_tys.len());
        let mut stack = Vec::with_capacity(param_tys.len() + pending.captures.len());
        for ty in param_tys {
            let id = self.fresh_local();
            self.note_fn(id, ty);
            params.push(id);
            stack.push(Operand::Local(id));
            stack_ty = self.stack_cons(stack_ty, ty);
        }
        for (cap_op, cap_ty) in pending.captures.into_iter().rev() {
            stack.push(cap_op);
            stack_ty = self.stack_cons(stack_ty, cap_ty);
        }
        let mut expected_stack = tail;
        for ty in &expected_out_tys {
            expected_stack = self.stack_cons(expected_stack, *ty);
        }
        let saved_ambient = self.ambient.replace(pending.effect);
        let saved_locals = std::mem::replace(&mut self.locals, pending.locals);
        let saved_local_vars = std::mem::replace(&mut self.local_vars, pending.local_vars);
        let saved_type_scope = pending
            .type_scope
            .map(|ts| self.swap_local_type_scope(ts));
        let mut env = pending.env;
        env.push(HashMap::new());
        let mut frame = Frame {
            stack,
            params,
            flexible: false,
            lets: Vec::new(),
            env,
            diverged: false,
        };
        let scope_mark = self.enter_local_scope(HashMap::new());
        let lowered = if let Some(clauses) = &pending.clauses {
            self.lower_clauses(clauses, pending.span, stack_ty, expected_stack, &mut frame)
        } else {
            self.lower_terms(&pending.terms, stack_ty, &mut frame)
        };
        let scope_ok =
            self.leave_local_scope(scope_mark, lowered.as_ref().ok().copied(), pending.span);
        if let Some(ts) = saved_type_scope {
            let _ = self.swap_local_type_scope(ts);
        }
        self.locals = saved_locals;
        self.local_vars = saved_local_vars;
        self.ambient = saved_ambient;
        let end_stack = lowered.and_then(|s| scope_ok.map(|()| s))?;
        let _ = self.unify_stack(end_stack, expected_stack);
        let result = drain_results_as_tys(self, &mut frame, &expected_out_tys)?;
        let body = Expr {
            lets: frame.lets,
            result,
        };
        Ok(QuoteForm {
            params: frame.params,
            body,
        })
    }

    /// Evaluate a quotation operand directly against `frame.stack` (inlining
    /// `Pending` and `Quote`, or emitting `Value::Apply` for a runtime `Local`).
    fn eval_in_place(
        &mut self,
        operand: Operand,
        stack_before: StackId,
        frame: &mut Frame,
        span: Span,
    ) -> Result<StackId, Diagnostic> {
        match operand {
            Operand::Pending(pending) => {
                let saved_ambient = self.ambient.replace(pending.effect);
                let saved_locals = std::mem::replace(&mut self.locals, pending.locals);
                let saved_local_vars = std::mem::replace(&mut self.local_vars, pending.local_vars);
                let saved_type_scope = pending
                    .type_scope
                    .map(|ts| self.swap_local_type_scope(ts));
                let saved_env = std::mem::replace(&mut frame.env, pending.env);
                frame.env.push(HashMap::new());
                let scope_mark = self.enter_local_scope(HashMap::new());
                let mut run_stack = stack_before;
                for (cap_op, cap_ty) in pending.captures.into_iter().rev() {
                    frame.stack.push(cap_op);
                    run_stack = self.stack_cons(run_stack, cap_ty);
                }
                let lowered = if let Some(clauses) = &pending.clauses {
                    let out_stack = self.stack_var();
                    self.lower_clauses(clauses, pending.span, run_stack, out_stack, frame)
                } else {
                    self.lower_terms(&pending.terms, run_stack, frame)
                };
                let scope_ok =
                    self.leave_local_scope(scope_mark, lowered.as_ref().ok().copied(), pending.span);
                frame.env.pop();
                if let Some(ts) = saved_type_scope {
                    let _ = self.swap_local_type_scope(ts);
                }
                self.locals = saved_locals;
                self.local_vars = saved_local_vars;
                self.ambient = saved_ambient;
                frame.env = saved_env;
                lowered.and_then(|s| scope_ok.map(|()| s))
            }
            Operand::Quote(quote) => {
                let arity = quote.params.len();
                let args = frame.pop_n(self, arity);
                let args = force_all(self, frame, args)?;
                let mut map = HashMap::new();
                for (param, arg) in quote.params.iter().zip(args) {
                    map.insert(*param, arg);
                }
                let body = self.freshen_expr(&quote.body, &mut map);
                let diverges = body.diverges();
                frame.lets.extend(body.lets);
                if diverges {
                    frame.stack.clear();
                    frame.diverged = true;
                    return Ok(self.stack_var());
                }
                frame
                    .stack
                    .extend(body.result.into_iter().map(Operand::Local));
                let mut current = stack_before;
                for _ in 0..arity {
                    if let Some((rest, _)) = self.top_slot(current) {
                        current = rest;
                    }
                }
                for _ in 0..quote.body.result.len() {
                    let ty = self.ty_var();
                    current = self.stack_cons(current, ty);
                }
                Ok(current)
            }
            Operand::Local(fun) => {
                let Some((arity_in, arity_out)) = self.local_arity(fun) else {
                    return Err(self.error(span, Error::QuotationArityUnknown));
                };
                let args = frame.pop_n(self, arity_in);
                let expected_in_tys = self
                    .local_tys
                    .get(&fun)
                    .copied()
                    .and_then(|ty| self.fun_parts(ty))
                    .filter(|(in_t, in_tys, out_t, _)| in_t == out_t && in_tys.len() == arity_in)
                    .map(|(_, in_tys, _, _)| in_tys);
                let args = match expected_in_tys {
                    Some(tys) => force_all_as(self, frame, args, &tys)?,
                    None => force_all(self, frame, args)?,
                };
                let binds = self.fresh_vec(arity_out);
                frame.lets.push(Let {
                    binds: binds.clone(),
                    value: Value::Apply { fun, args },
                });
                frame.stack.extend(binds.into_iter().map(Operand::Local));
                let mut current = stack_before;
                for _ in 0..arity_in {
                    if let Some((rest, _)) = self.top_slot(current) {
                        current = rest;
                    }
                }
                for _ in 0..arity_out {
                    let ty = self.ty_var();
                    current = self.stack_cons(current, ty);
                }
                Ok(current)
            }
        }
    }


    fn lower_word(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        if let Some(entry) = frame.find_env(name) {
            match entry {
                LocalEntry::Param(param_id) => {
                    let output = self.instantiate_word(span, name, stack)?.1;
                    frame.stack.push(Operand::Local(param_id));
                    self.note_returned(output, frame);
                    return Ok(output);
                }
                LocalEntry::MutVar(var_id) => {
                    let output = self.instantiate_word(span, name, stack)?.1;
                    let snap = self.fresh_local();
                    if let Some(ty) = self.local_tys.get(&var_id).copied() {
                        self.note_fn(snap, ty);
                    }
                    if let Some(arity) = self.fn_arity.get(&var_id).copied() {
                        self.fn_arity.insert(snap, arity);
                    }
                    frame.lets.push(Let {
                        binds: vec![snap],
                        value: Value::Read(var_id),
                    });
                    frame.stack.push(Operand::Local(snap));
                    self.note_returned(output, frame);
                    return Ok(output);
                }
                LocalEntry::LocalWord {
                    fun,
                    arity_in,
                    arity_out,
                } => {
                    let (input, output, constraints) = self.instantiate_use(span, name, stack)?;
                    let expected_args = self.own_tys(input);
                    let args = frame.pop_n(self, arity_in);
                    let args = force_all_as(self, frame, args, &expected_args)?;
                    let mut call_args = if let Some(dicts) = self.dicts_for_use(&constraints, span)? {
                        self.materialize_dicts(&dicts, frame)
                    } else {
                        Vec::new()
                    };
                    call_args.extend(args);
                    let binds = self.fresh_vec(arity_out);
                    frame.lets.push(Let {
                        binds: binds.clone(),
                        value: Value::Apply {
                            fun,
                            args: call_args,
                        },
                    });
                    frame.stack.extend(binds.into_iter().map(Operand::Local));
                    self.note_returned(output, frame);
                    return Ok(output);
                }
                LocalEntry::LocalCtor {
                    tag,
                    fields,
                    names,
                    newtype,
                } => {
                    let (input, output, _) = self.instantiate_use(span, name, stack)?;
                    let expected_args = self.own_tys(input);
                    let args = frame.pop_n(self, fields);
                    let args = force_all_as(self, frame, args, &expected_args)?;
                    if newtype {
                        frame.stack.push(Operand::Local(args[0]));
                    } else {
                        let id = self.fresh_local();
                        frame.lets.push(Let {
                            binds: vec![id],
                            value: Value::LocalCtor {
                                tag,
                                fields: args,
                                names,
                                newtype,
                            },
                        });
                        frame.stack.push(Operand::Local(id));
                    }
                    return Ok(output);
                }
            }
        }
        let (input, output, constraints) = self.instantiate_use(span, name, stack)?;
        let lowering = builtin::word(name).map(|word| word.lowering);
        match lowering {
            Some(Lowering::Call) => {
                let (under, _) = self.top_slot(stack).expect("call stack");
                let quote = frame.pop_one(self);
                let produced_before = frame.stack.len();
                let out_ty = self.eval_in_place(quote, under, frame, span)?;
                let _ = self.unify_stack(out_ty, output);
                let produced = frame.stack.len().saturating_sub(
                    produced_before.saturating_sub(self.cons_len(under)),
                );
                let _ = produced;
                self.note_produced(output, frame.stack.len(), frame);
                return Ok(output);
            }
            Some(Lowering::Dip { under }) => {
                self.lower_dip(span, stack, output, frame, under as usize)?;
                return Ok(output);
            }
            Some(Lowering::Keep { keep }) => {
                self.lower_keep(span, stack, output, frame, keep as usize)?;
                return Ok(output);
            }
            Some(Lowering::Cleave { vals, quots }) => {
                self.lower_cleave(span, stack, output, frame, vals as usize, quots as usize)?;
                return Ok(output);
            }
            Some(Lowering::Spread { n }) => {
                self.lower_spread(span, stack, output, frame, n as usize)?;
                return Ok(output);
            }
            Some(Lowering::Each { n }) => {
                self.lower_each(span, stack, output, frame, n as usize)?;
                return Ok(output);
            }
            Some(Lowering::If) => {
                self.lower_if(span, stack, output, frame)?;
                return Ok(output);
            }
            Some(Lowering::Quote) => {
                self.lower_quote_word(frame)?;
                return Ok(output);
            }
            Some(Lowering::Cons) => {
                self.lower_cons(span, stack, input, output, frame)?;
                return Ok(output);
            }
            Some(Lowering::Shuffle { take, put }) => {
                self.lower_shuffle(frame, take, put);
                return Ok(output);
            }
            Some(Lowering::Throw) => {
                let message = frame.pop_one(self);
                let message = frame.force(self, message)?;
                frame.lets.push(Let {
                    binds: Vec::new(),
                    value: Value::Throw(message),
                });
                frame.stack.clear();
                frame.diverged = true;
                return Ok(output);
            }
            None => {}
        }
        let expected_args = self.own_tys(input);
        let consumed = expected_args.len();
        let produced = self.own_len(output);
        let args = frame.pop_n(self, consumed);
        let args = force_all_as(self, frame, args, &expected_args)?;
        if let Some(width) = self.ctor_width(name) {
            if width != args.len() {
                panic!(
                    "{name}: constructor has {width} fields, lowered with {}",
                    args.len()
                );
            }
            let id = self.fresh_local();
            frame.lets.push(Let {
                binds: vec![id],
                value: Value::Ctor {
                    name: name.to_string(),
                    fields: args,
                },
            });
            frame.stack.push(Operand::Local(id));
            return Ok(output);
        }
        let dicts = self.dicts_for_use(&constraints, span)?;
        if let Some(dicts) = dicts {
            if self.is_class_method(name) {
                self.emit_method(name, &dicts, args, produced, frame);
            } else {
                self.emit_word(name, &dicts, args, produced, frame);
            }
        } else {
            // The head is still flexible. The second pass emits the solved call.
            self.emit_call(name, args, produced, frame);
        }
        self.note_returned(output, frame);
        Ok(output)
    }

    fn instantiate_use(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
    ) -> Result<(StackId, StackId, Vec<super::SemConstraint>), Diagnostic> {
        let Some(scheme) = self.lookup(name) else {
            return Err(self.error(span, Error::UndefinedWord(name.to_string())));
        };
        let (input, output, effect, constraints) = self.instantiate_scheme(&scheme, false);
        let own_out = self.own_len(output);
        let aligned = self.align_refine(input, stack);
        self.paint_refine_in_funs(input, &aligned);
        self.unify_stack_ltr(stack, input)
            .map_err(|message| self.error(span, message))?;
        self.carry_refinements(stack, input);
        self.settle_ready_fields()?;
        self.generalize_output_funs(output, own_out, self.pending_arity.len());
        self.paint_refine(output, &aligned);
        self.join_effect(effect, span)?;
        Ok((input, output, constraints))
    }


    fn instantiate_word(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
    ) -> Result<(StackId, StackId), Diagnostic> {
        let Some(scheme) = self.lookup(name) else {
            return Err(self.error(span, Error::UndefinedWord(name.to_string())));
        };
        let (input, output, effect, _) = self.instantiate_scheme(&scheme, false);
        self.unify_stack(stack, input)
            .map_err(|message| self.error(span, message))?;
        self.settle_ready_fields()?;
        self.join_effect(effect, span)?;
        Ok((input, output))
    }


    fn note_fn(&mut self, id: LocalId, ty: TyId) {
        self.local_tys.insert(id, ty);
        if !self.fn_arity.contains_key(&id) {
            if let Some(arity) = self.fun_arity(ty) {
                self.fn_arity.insert(id, arity);
            }
        }
    }

    fn local_arity(&self, id: LocalId) -> Option<(usize, usize)> {
        self.fn_arity
            .get(&id)
            .copied()
            .or_else(|| self.local_tys.get(&id).and_then(|ty| self.fun_arity(*ty)))
    }


    fn ctor_width(&self, name: &str) -> Option<usize> {
        self.ctor_words.get(name).map(|ctor| ctor.fields)
    }

    fn fresh_local(&mut self) -> LocalId {
        let id = self.next_local;
        self.next_local += 1;
        id
    }

    fn fresh_vec(&mut self, count: usize) -> Vec<LocalId> {
        (0..count).map(|_| self.fresh_local()).collect()
    }

    /// Cons cells of a stack, bottom to top, following links.
    fn cons_tys(&self, stack: StackId) -> Vec<TyId> {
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
                    return items;
                }
            }
        }
    }

    pub(crate) fn concrete_input_len(&mut self, name: &str) -> Option<usize> {
        let scheme = self.words.get(name)?.clone();
        let (input, _, _, constraints) = self.instantiate_scheme(&scheme, true);
        Some(self.cons_len(input) + constraints.len())
    }

    fn cons_len(&self, stack: StackId) -> usize {
        self.cons_tys(stack).len()
    }

    /// Prefix length that stops at the tail node instead of following its link.
    pub(in crate::check) fn own_len(&self, mut current: StackId) -> usize {
        let mut count = 0;
        loop {
            match &self.stacks[current.0 as usize] {
                StackNode::Cons(rest, _) => {
                    count += 1;
                    current = *rest;
                }
                _ => return count,
            }
        }
    }

    /// Types of the prefix [`own_len`] counts, bottom to top.
    fn own_tys(&self, mut current: StackId) -> Vec<TyId> {
        let mut items = Vec::new();
        loop {
            match &self.stacks[current.0 as usize] {
                StackNode::Cons(rest, ty) => {
                    items.push(*ty);
                    current = *rest;
                }
                _ => {
                    items.reverse();
                    return items;
                }
            }
        }
    }

    /// The top `produced` locals are `call`'s results. `output` is the whole
    /// stack after the call, including values the quotation left in place.
    fn note_produced(&mut self, output: StackId, produced: usize, frame: &Frame) {
        if produced == 0 || frame.stack.len() < produced {
            return;
        }
        let types = self.cons_tys(output);
        if types.len() < produced {
            return;
        }
        let type_start = types.len() - produced;
        let stack_start = frame.stack.len() - produced;
        for (operand, ty) in frame.stack[stack_start..].iter().zip(&types[type_start..]) {
            let Operand::Local(id) = operand else {
                continue;
            };
            self.note_fn(*id, *ty);
        }
    }

    /// A word result is a fresh local. Remember when that local is a quotation,
    /// so a later `call` can apply it. Inline quotes already record this in `force`.
    fn note_returned(&mut self, output: StackId, frame: &Frame) {
        let types = self.own_tys(output);
        if types.len() > frame.stack.len() {
            return;
        }
        let start = frame.stack.len() - types.len();
        for (operand, ty) in frame.stack[start..].iter().zip(types) {
            let Operand::Local(id) = operand else {
                continue;
            };
            self.note_fn(*id, ty);
        }
    }

    /// Exact arity `(in_n, out_n)` of a function type, computed algebraically
    /// by splitting input and output above their canonical bottom tails.
    /// Two distinct tails mean the arity is not fixed (`None`).
    pub(crate) fn fun_arity(&self, ty: TyId) -> Option<(usize, usize)> {
        let (in_tail, in_items, out_tail, out_items) = self.fun_parts(ty)?;
        if in_tail != out_tail {
            return None;
        }
        Some((in_items.len(), out_items.len()))
    }
}


pub(super) fn drain_results(checker: &mut Checker, frame: &mut Frame) -> Result<Vec<LocalId>, Diagnostic> {
    let operands: Vec<_> = frame.stack.drain(..).collect();
    force_all(checker, frame, operands)
}

pub(super) fn drain_results_as(
    checker: &mut Checker,
    frame: &mut Frame,
    expected_stack: StackId,
) -> Result<Vec<LocalId>, Diagnostic> {
    let tys = checker.cons_tys(expected_stack);
    drain_results_as_tys(checker, frame, &tys)
}

pub(super) fn drain_results_as_tys(
    checker: &mut Checker,
    frame: &mut Frame,
    expected_tys: &[TyId],
) -> Result<Vec<LocalId>, Diagnostic> {
    let operands: Vec<_> = frame.stack.drain(..).collect();
    if expected_tys.len() >= operands.len() {
        let start = expected_tys.len() - operands.len();
        force_all_as(checker, frame, operands, &expected_tys[start..])
    } else {
        force_all(checker, frame, operands)
    }
}

pub(super) fn force_all(
    checker: &mut Checker,
    frame: &mut Frame,
    operands: Vec<Operand>,
) -> Result<Vec<LocalId>, Diagnostic> {
    let mut ids = Vec::with_capacity(operands.len());
    for operand in operands {
        ids.push(frame.force(checker, operand)?);
    }
    Ok(ids)
}

pub(super) fn force_all_as(
    checker: &mut Checker,
    frame: &mut Frame,
    operands: Vec<Operand>,
    expected_tys: &[TyId],
) -> Result<Vec<LocalId>, Diagnostic> {
    let mut ids = Vec::with_capacity(operands.len());
    for (index, operand) in operands.into_iter().enumerate() {
        let expected = expected_tys.get(index).copied();
        ids.push(frame.force_as(checker, operand, expected)?);
    }
    Ok(ids)
}

fn var_is_exported(module: &crate::ast::Module, name: &str) -> bool {
    match &module.exports {
        crate::ast::Exports::List(list) => list.has(name),
        crate::ast::Exports::Closed => false,
    }
}

