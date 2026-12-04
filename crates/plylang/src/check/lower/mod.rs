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

use crate::anf::{js_ident, AnfCtor, AnfData, AnfDef, AnfModule, AnfPlace, Expr, Let, LocalId, QuoteForm, Value};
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

use super::{Checker, EffectId, StackId, StackNode, TyId, TyNode};

pub(crate) fn to_anf(module: &Module) -> Result<AnfModule, Diagnostic> {
    super::with_checker(|checker| checker.lower_module(module))
}

pub fn javascript(module: &Module) -> Result<String, Diagnostic> {
    Ok(to_anf(module)?.javascript())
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
    pub(super) env: Vec<HashMap<String, LocalId>>,
    /// Schemes in scope when the quotation was built. Realizing restores them
    /// so a name closed over by the body is still a word.
    locals: Vec<HashMap<String, super::SemScheme>>,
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
    env: Vec<HashMap<String, LocalId>>,
}

impl Frame {
    pub(super) fn find_env(&self, name: &str) -> Option<LocalId> {
        for map in self.env.iter().rev() {
            if let Some(id) = map.get(name) {
                return Some(*id);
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
                    if exp_in > act_in && exp_in - act_in == exp_out - act_out {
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
        checker
            .fn_arity
            .insert(id, (quote.params.len(), quote.body.result.len()));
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
                Item::Def(def) if !def.body.is_empty() || !def.clauses.is_empty() => {
                    Some(def.clone())
                }
                _ => None,
            })
            .collect();
        for def in &bodies {
            defs.push(self.lower_def(module, def)?);
        }
        let mut places = Vec::new();
        for item in &module.items {
            let Item::Place(place) = item else {
                continue;
            };
            if place.body.is_empty() {
                continue;
            }
            let mut init = self.lower_def(module, &super::place_def(place))?;
            init.name = format!("ply$init${}", js_ident(&place.name));
            init.export = false;
            places.push(AnfPlace {
                name: place.name.clone(),
                export: place_is_exported(module, &place.name),
                init,
            });
        }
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
            places,
            checks,
            method_homes: std::mem::take(&mut self.method_homes),
        };
        Ok(anf)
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
            if want.body.result.len() != body.body.result.len() {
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
        };
        self.locals.push(HashMap::new());
        let input = self.stack_empty();
        let lowered = self.lower_terms(terms, input, &mut frame);
        self.locals.pop();
        let end = match lowered {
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
        let (input, output, effect, constraints) = self.instantiate_scheme(&scheme, true);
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
        };
        self.locals.push(HashMap::new());
        let lowered = if def.clauses.is_empty() {
            self.lower_terms(&def.body, input, &mut frame)
        } else {
            self.lower_clauses(def, input, output, &mut frame)
        };
        self.locals.pop();
        let end = match lowered {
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
        if result.len() != concrete {
            panic!(
                "{}: anf produced {} values, signature output has {concrete}",
                def.name,
                result.len()
            );
        }
        Ok(AnfDef {
            name: def.name.clone(),
            export: crate::surface::js_exports_def(module, def),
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
                    env: frame.env.clone(),
                    locals: self.locals.clone(),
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
            TermNode::PlaceSet(name) => self.lower_place_set(term.span, name, stack, frame)?,
            TermNode::PlaceBind(name) => self.lower_place_bind(term.span, name, stack, frame)?,
            TermNode::Array(elements) => self.lower_array(elements, stack, frame)?,
            TermNode::Bind(names) => self.lower_bind(term.span, names, stack, frame)?,
        };
        let concrete = self.cons_len(output);
        if concrete != frame.stack.len() {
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

    fn lower_place_set(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        let output = self.check_place_set(span, name, stack)?;
        let value = frame.pop_one(self);
        let value = frame.force(self, value)?;
        frame.lets.push(Let {
            binds: Vec::new(),
            value: Value::Call {
                word: format!("ply_set_{name}"),
                args: vec![value],
            },
        });
        Ok(output)
    }

    /// The quotation runs under a new frame. Its body stays inside the thunk,
    /// so the helper restores the previous frame when that body throws.
    fn lower_place_bind(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        let output = self.check_place_bind(span, name, stack)?;
        let (below_q, _) = self.top_slot(stack).expect("place bind quote");
        let (under_val, _) = self.top_slot(below_q).expect("place bind value");
        let quote = frame.pop_one(self);
        let value = frame.pop_one(self);
        let value = frame.force(self, value)?;
        let arity_in = match &quote {
            Operand::Pending(p) => self.fun_arity(p.fun_ty).map(|(i, _)| i),
            Operand::Quote(q) => Some(q.params.len()),
            Operand::Local(id) => self.local_arity(*id).map(|(i, _)| i),
        };
        let take = arity_in.unwrap_or(frame.stack.len()).min(frame.stack.len());
        let args = frame.pop_n(self, take);
        let below_count = frame.stack.len();
        let all_in_tys = self.cons_tys(under_val);
        let mut thunk_in_ty = self.stack_var();
        let start_in = all_in_tys.len().saturating_sub(take);
        for ty in &all_in_tys[start_in..] {
            thunk_in_ty = self.stack_cons(thunk_in_ty, *ty);
        }
        let mut thunk_frame = Frame {
            stack: args,
            params: Vec::new(),
            flexible: false,
            lets: Vec::new(),
            env: frame.env.clone(),
        };
        let thunk_out_ty = self.eval_in_place(quote, thunk_in_ty, &mut thunk_frame, span)?;
        let mut rebuilt = self.stack_var();
        for ty in &all_in_tys[..start_in] {
            rebuilt = self.stack_cons(rebuilt, *ty);
        }
        for ty in self.cons_tys(thunk_out_ty) {
            rebuilt = self.stack_cons(rebuilt, ty);
        }
        let _ = self.unify_stack(rebuilt, output);
        let out_tys = self.cons_tys(output);
        let expected_inner: Vec<TyId> = if out_tys.len() >= below_count {
            out_tys[below_count..].to_vec()
        } else {
            self.cons_tys(thunk_out_ty)
        };
        let inner = drain_results_as_tys(self, &mut thunk_frame, &expected_inner)?;
        let thunk = self.fresh_local();
        frame.lets.push(Let {
            binds: vec![thunk],
            value: Value::Quote(QuoteForm {
                params: Vec::new(),
                body: Expr {
                    lets: thunk_frame.lets,
                    result: inner.clone(),
                },
            }),
        });
        let outer = self.fresh_vec(inner.len());
        for (from, to) in inner.iter().zip(&outer) {
            if let Some(ty) = self.local_tys.get(from).copied() {
                self.note_fn(*to, ty);
            }
            if let Some(arity) = self.fn_arity.get(from).copied() {
                self.fn_arity.insert(*to, arity);
            }
        }
        frame.lets.push(Let {
            binds: outer.clone(),
            value: Value::Call {
                word: format!("ply_bind_{name}"),
                args: vec![value, thunk],
            },
        });
        let produced = outer.len();
        frame.stack.extend(outer.into_iter().map(Operand::Local));
        self.note_produced(output, produced, frame);
        Ok(output)
    }

    fn lower_unpack(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        let narrowed = self.refinement_of(stack);
        let (_, data, ctor) = self.resolve_unpack(span, name, narrowed.as_deref())?;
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
        };
        let mut acc = self.stack_empty();
        let mut spans = Vec::new();
        for term in terms {
            let before = self.stack_spine(acc);
            acc = self.lower_term(term, acc, &mut inner)?;
            let after = self.stack_spine(acc);
            let shared = Self::shared_spine(&before, &after);
            spans.truncate(shared);
            spans.extend(std::iter::repeat(term.span).take(after.len() - shared));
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
        let mut stack_ty = self.stack_var();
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
        let saved_ambient = self.ambient.replace(pending.effect);
        let saved_locals = std::mem::replace(&mut self.locals, pending.locals);
        let mut env = pending.env;
        env.push(HashMap::new());
        let mut frame = Frame {
            stack,
            params,
            flexible: false,
            lets: Vec::new(),
            env,
        };
        self.locals.push(HashMap::new());
        let lowered = self.lower_terms(&pending.terms, stack_ty, &mut frame);
        self.locals.pop();
        self.locals = saved_locals;
        self.ambient = saved_ambient;
        let end_stack = lowered?;
        let mut expected_stack = self.stack_var();
        for ty in &expected_out_tys {
            expected_stack = self.stack_cons(expected_stack, *ty);
        }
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
                let saved_env = std::mem::replace(&mut frame.env, pending.env);
                frame.env.push(HashMap::new());
                self.locals.push(HashMap::new());
                let mut run_stack = stack_before;
                for (cap_op, cap_ty) in pending.captures.into_iter().rev() {
                    frame.stack.push(cap_op);
                    run_stack = self.stack_cons(run_stack, cap_ty);
                }
                let lowered = self.lower_terms(&pending.terms, run_stack, frame);
                self.locals.pop();
                frame.env.pop();
                self.locals = saved_locals;
                self.ambient = saved_ambient;
                frame.env = saved_env;
                lowered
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
                frame.lets.extend(body.lets);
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


    /// Quotation header `x y ->` binds the deepest value to `x` and the top to `y`.
    fn lower_bind(
        &mut self,
        span: Span,
        names: &[String],
        stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        let slot = self.locals.len() - 1;
        for name in names {
            if self.locals[slot].contains_key(name) {
                return Err(self.error(span, Error::DuplicateDefinition(name.to_string())));
            }
        }
        let mut current = stack;
        let mut bound = Vec::with_capacity(names.len());
        for name in names.iter().rev() {
            let (rest, ty) = self.pop_slot(current, span)?;
            current = rest;
            let operand = frame.pop_one(self);
            let id = frame.force(self, operand)?;
            self.note_fn(id, ty);
            if !self.fn_arity.contains_key(&id) {
                if let Some(arity) = self.bind_arity.get(&(span, name.clone())) {
                    self.fn_arity.insert(id, *arity);
                }
            }
            let scheme = self.binding_scheme(ty);
            bound.push((name.clone(), id, scheme));
        }
        bound.reverse();
        {
            let env = frame.env.last_mut().expect("locals frame");
            for (name, id, _) in &bound {
                env.insert(name.clone(), *id);
            }
        }
        for (name, _, scheme) in bound {
            self.locals[slot].insert(name, scheme);
        }
        Ok(current)
    }

    fn lower_word(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        if let Some(id) = frame.find_env(name) {
            let output = self.instantiate_word(span, name, stack)?.1;
            frame.stack.push(Operand::Local(id));
            return Ok(output);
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
        self.unify_stack_ltr(stack, input)
            .map_err(|message| self.error(span, message))?;
        self.generalize_output_funs(output, own_out, self.pending_arity.len());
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

fn place_is_exported(module: &crate::ast::Module, name: &str) -> bool {
    match &module.exports {
        crate::ast::Exports::List(list) => list.has(name),
        crate::ast::Exports::Closed => true,
    }
}

