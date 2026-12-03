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

use crate::anf::{
    js_ident, Access, AnfCtor, AnfData, AnfDef, AnfModule, AnfPlace, Choice, Cond, DictField,
    DictValue, Expr, Let, LocalId, MethodHome, ParamTest, PatTest, QuoteForm, ShapeTest, Value,
};
use crate::ast::{Item, Lit, Module, Pattern, Term, TermNode};
use crate::builtin::{self, Lowering};
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;

use super::clauses::{group_type_tests, FieldMatch, SlotPat};
use super::{Checker, Dict, EffectId, StackId, StackNode, TyId, TyNode};

pub(crate) fn to_anf(module: &Module) -> Result<AnfModule, Diagnostic> {
    super::with_checker(|checker| checker.lower_module(module))
}

pub fn javascript(module: &Module) -> Result<String, Diagnostic> {
    Ok(to_anf(module)?.javascript())
}

#[derive(Clone)]
enum Operand {
    Local(LocalId),
    Quote(QuoteForm),
    /// The body waits until a use ascribes `input`.
    Pending(PendingForm),
}

#[derive(Clone)]
struct PendingForm {
    span: Span,
    terms: Vec<Term>,
    env: Vec<HashMap<String, LocalId>>,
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

struct Frame {
    /// Bottom to top.
    stack: Vec<Operand>,
    /// Inputs discovered from a flexible quotation tail, bottom to top.
    params: Vec<LocalId>,
    flexible: bool,
    lets: Vec<Let>,
    env: Vec<HashMap<String, LocalId>>,
}

impl Frame {
    fn find_env(&self, name: &str) -> Option<LocalId> {
        for map in self.env.iter().rev() {
            if let Some(id) = map.get(name) {
                return Some(*id);
            }
        }
        None
    }

    fn prepend_params(&mut self, checker: &mut Checker, count: usize) {
        let mut extra = Vec::with_capacity(count);
        for _ in 0..count {
            extra.push(checker.fresh_local());
        }
        self.params.splice(0..0, extra.iter().copied());
        let operands = extra.into_iter().map(Operand::Local);
        self.stack.splice(0..0, operands);
    }

    fn pop_n(&mut self, checker: &mut Checker, count: usize) -> Vec<Operand> {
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

    fn pop_one(&mut self, checker: &mut Checker) -> Operand {
        self.pop_n(checker, 1).pop().expect("pop one")
    }

    fn force(&mut self, checker: &mut Checker, operand: Operand) -> Result<LocalId, Diagnostic> {
        self.force_as(checker, operand, None)
    }

    fn force_as(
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
                let operand = frame.pop_one(self);
                let base = frame.force(self, operand)?;
                let id = self.fresh_local();
                frame.lets.push(Let {
                    binds: vec![id],
                    value: Value::Prop {
                        base,
                        name: name.clone(),
                    },
                });
                // A field may be a quotation. `call` needs the arity on this local,
                // the same way a pattern bind and a parameter already record it.
                if let Some(ty) = self.cons_tys(output).last().copied() {
                    self.note_fn(id, ty);
                }
                frame.stack.push(Operand::Local(id));
                output
            }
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

    fn lower_set_field(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        let output = self.set_field(span, name, stack)?;
        let value = frame.pop_one(self);
        let base = frame.pop_one(self);
        let value = frame.force(self, value)?;
        let base = frame.force(self, base)?;
        let id = self.fresh_local();
        frame.lets.push(Let {
            binds: vec![id],
            value: Value::SetProp {
                base,
                name: name.to_string(),
                value,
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

    /// Frame-lift a `QuoteForm` of arity `(m, n)` by `shift` pass-through values
    /// underneath it, producing arity `(m + shift, n + shift)`.
    fn lift_quote_form(&mut self, form: QuoteForm, shift: usize) -> QuoteForm {
        if shift == 0 {
            return form;
        }
        let pad = self.fresh_vec(shift);
        let mut params = pad.clone();
        params.extend(form.params);
        let mut result = pad;
        result.extend(form.body.result);
        QuoteForm {
            params,
            body: Expr {
                lets: form.body.lets,
                result,
            },
        }
    }

    /// Frame-lift a runtime JS function `fun` of arity `(arity_in, arity_out)`
    /// by `shift` pass-through values underneath it.
    fn lift_local_fn(
        &mut self,
        fun: LocalId,
        arity_in: usize,
        arity_out: usize,
        shift: usize,
    ) -> QuoteForm {
        let pad = self.fresh_vec(shift);
        let args = self.fresh_vec(arity_in);
        let binds = self.fresh_vec(arity_out);
        let mut params = pad.clone();
        params.extend(args.iter().copied());
        let mut result = pad;
        result.extend(binds.iter().copied());
        QuoteForm {
            params,
            body: Expr {
                lets: vec![Let {
                    binds,
                    value: Value::Apply { fun, args },
                }],
                result,
            },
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

    /// A method is a field of its dictionary. A known instance calls the word.
    fn emit_method(
        &mut self,
        name: &str,
        dicts: &[Dict],
        stack_args: Vec<LocalId>,
        produced: usize,
        frame: &mut Frame,
    ) {
        let canon = self.canonical(name).to_string();
        let Some((dict, extras)) = dicts.split_first() else {
            self.emit_word(name, dicts, stack_args, produced, frame);
            return;
        };
        match dict {
            Dict::Assumption(index) => {
                let base = self.assumption_locals[*index];
                let mut args = self.materialize_dicts(extras, frame);
                args.extend(stack_args);
                self.emit_prop_apply(base, &canon, args, produced, frame);
            }
            Dict::Super { .. } => {
                let base = self.materialize_dict(dict, frame);
                let mut args = self.materialize_dicts(extras, frame);
                args.extend(stack_args);
                self.emit_prop_apply(base, &canon, args, produced, frame);
            }
            Dict::Instance { methods, .. } => {
                let method = methods
                    .iter()
                    .find(|method| method.name == canon)
                    .expect("class dictionary contains the method");
                let mut args = self.materialize_dicts(&method.dicts, frame);
                args.extend(self.materialize_dicts(extras, frame));
                args.extend(stack_args);
                let word = self.note_method_home(&method.word, &method.origin);
                self.emit_call(&word, args, produced, frame);
            }
        }
    }

    fn materialize_dicts(&mut self, dicts: &[Dict], frame: &mut Frame) -> Vec<LocalId> {
        dicts
            .iter()
            .map(|dict| self.materialize_dict(dict, frame))
            .collect()
    }

    fn emit_word(
        &mut self,
        name: &str,
        dicts: &[Dict],
        stack_args: Vec<LocalId>,
        produced: usize,
        frame: &mut Frame,
    ) {
        let mut args = Vec::new();
        for dict in dicts {
            args.push(self.materialize_dict(dict, frame));
        }
        args.extend(stack_args);
        self.emit_call(name, args, produced, frame);
    }

    /// JavaScript name of an instance word. The same word from the same module
    /// keeps one name. A second module's word is renamed so the import is that module.
    fn note_method_home(&mut self, remote: &str, origin: &str) -> String {
        if let Some(found) = self
            .method_homes
            .iter()
            .find(|home| home.remote == remote && home.origin == origin)
        {
            return found.local.clone();
        }
        let plain_taken = self.method_homes.iter().any(|home| home.local == remote);
        let local = if origin == self.module_key || !plain_taken {
            remote.to_string()
        } else {
            format!("{remote}${}", self.method_homes.len())
        };
        self.method_homes.push(MethodHome {
            local: local.clone(),
            remote: remote.to_string(),
            origin: origin.to_string(),
        });
        local
    }

    /// The arm calls the instance word. An importer pulls that word from the
    /// module that wrote the `#`, even when the source did not name it.
    fn plant_shape(&mut self, shape: &ShapeTest) -> ShapeTest {
        let mut params = Vec::with_capacity(shape.params.len());
        for param in &shape.params {
            params.push(ParamTest {
                index: param.index,
                word: self.note_method_home(&param.word, &param.origin),
                origin: param.origin.clone(),
                inner: Box::new(self.plant_shape(&param.inner)),
            });
        }
        ShapeTest {
            word: self.note_method_home(&shape.word, &shape.origin),
            ctor: shape.ctor.clone(),
            arity: shape.arity,
            params,
            origin: shape.origin.clone(),
        }
    }

    fn emit_call(&mut self, word: &str, args: Vec<LocalId>, produced: usize, frame: &mut Frame) {
        let binds = self.fresh_vec(produced);
        frame.lets.push(Let {
            binds: binds.clone(),
            value: Value::Call {
                word: word.to_string(),
                args,
            },
        });
        frame.stack.extend(binds.into_iter().map(Operand::Local));
    }

    fn emit_prop_apply(
        &mut self,
        base: LocalId,
        name: &str,
        args: Vec<LocalId>,
        produced: usize,
        frame: &mut Frame,
    ) {
        let fun = self.fresh_local();
        frame.lets.push(Let {
            binds: vec![fun],
            value: Value::Prop {
                base,
                name: name.to_string(),
            },
        });
        let binds = self.fresh_vec(produced);
        frame.lets.push(Let {
            binds: binds.clone(),
            value: Value::Apply { fun, args },
        });
        frame.stack.extend(binds.into_iter().map(Operand::Local));
    }

    fn dict_is_pure(dict: &Dict) -> bool {
        match dict {
            Dict::Assumption(_) => false,
            Dict::Super { base, .. } => Self::dict_is_pure(base),
            Dict::Instance { methods, supers } => {
                methods
                    .iter()
                    .all(|method| method.dicts.iter().all(Self::dict_is_pure))
                    && supers.iter().all(|(_, nested)| Self::dict_is_pure(nested))
            }
        }
    }

    /// A dictionary with no assumption is the same object on every call, including
    /// a call inside a branch or a quotation. It is built once, as a module constant.
    /// A dictionary that closes over a parameter stays in the frame that built it:
    /// that local is not in scope in another arm, or after the quotation returns.
    fn materialize_dict(&mut self, dict: &Dict, frame: &mut Frame) -> LocalId {
        if let Some(id) = self.cached_pure(dict) {
            return id;
        }
        match dict {
            Dict::Assumption(index) => self.assumption_locals[*index],
            Dict::Super { base, field } => {
                let base = self.materialize_dict(base, frame);
                let id = self.fresh_local();
                self.keep_dict(
                    dict,
                    id,
                    Value::Prop {
                        base,
                        name: field.clone(),
                    },
                    frame,
                );
                id
            }
            Dict::Instance { methods, supers } => {
                let mut fields = Vec::new();
                for method in methods {
                    let word = self.note_method_home(&method.word, &method.origin);
                    let value = if method.dicts.is_empty() {
                        DictValue::Word(word)
                    } else {
                        let mut dicts = Vec::new();
                        for nested in &method.dicts {
                            dicts.push(self.materialize_dict(nested, frame));
                        }
                        DictValue::Closure {
                            params: self.fresh_vec(method.extra + method.arity),
                            dicts,
                            word,
                        }
                    };
                    fields.push(DictField {
                        name: method.name.clone(),
                        value,
                    });
                }
                for (name, nested) in supers {
                    fields.push(DictField {
                        name: name.clone(),
                        value: DictValue::Local(self.materialize_dict(nested, frame)),
                    });
                }
                let id = self.fresh_local();
                self.keep_dict(dict, id, Value::Dict { fields }, frame);
                id
            }
        }
    }

    fn keep_dict(&mut self, dict: &Dict, id: LocalId, value: Value, frame: &mut Frame) {
        if Self::dict_is_pure(dict) {
            self.pending_dict_ids.insert(dict.clone(), id);
            self.pending_dict_lets.push(Let {
                binds: vec![id],
                value,
            });
        } else {
            frame.lets.push(Let {
                binds: vec![id],
                value,
            });
        }
    }

    fn cached_pure(&self, dict: &Dict) -> Option<LocalId> {
        self.dict_ids
            .get(dict)
            .or_else(|| self.pending_dict_ids.get(dict))
            .copied()
    }

    fn drop_pending_dicts(&mut self) {
        self.pending_dict_ids.clear();
        self.pending_dict_lets.clear();
    }

    fn commit_dicts(&mut self) {
        self.dict_ids.extend(self.pending_dict_ids.drain());
        self.dict_lets.append(&mut self.pending_dict_lets);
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

    fn lower_shuffle(&mut self, frame: &mut Frame, take: u8, put: &[u8]) {
        let items = frame.pop_n(self, take as usize);
        for index in put {
            frame.stack.push(items[*index as usize].clone());
        }
    }

    fn lower_quote_word(&mut self, frame: &mut Frame) -> Result<(), Diagnostic> {
        let value = frame.pop_one(self);
        let id = frame.force(self, value)?;
        frame.stack.push(Operand::Quote(QuoteForm {
            params: Vec::new(),
            body: Expr {
                lets: Vec::new(),
                result: vec![id],
            },
        }));
        Ok(())
    }

    /// `X [P] cons` lowers to `[X P]`. For a `PendingForm`, `X` is captured
    /// without forcing, so captured quotations still inline when called.
    fn lower_cons(
        &mut self,
        span: Span,
        stack_before: StackId,
        input: StackId,
        output: StackId,
        frame: &mut Frame,
    ) -> Result<(), Diagnostic> {
        let quote = frame.pop_one(self);
        let value = frame.pop_one(self);
        let value_ty = self
            .top_slot(stack_before)
            .and_then(|(below_q, _)| self.top_slot(below_q))
            .map(|(_, ty)| ty)
            .or_else(|| {
                self.top_slot(input)
                    .and_then(|(below_q, _)| self.top_slot(below_q))
                    .map(|(_, ty)| ty)
            })
            .unwrap_or_else(|| self.ty_var());
        let expected_val_ty = self
            .top_slot(input)
            .and_then(|(below_q, _)| self.top_slot(below_q))
            .map(|(_, ty)| ty);
        let built = match quote {
            Operand::Pending(mut pending) => {
                let Some((_, result_quote_ty)) = self.top_slot(output) else {
                    return Err(self.error(span, Error::QuotationArityUnknown));
                };
                pending.fun_ty = result_quote_ty;
                let exposed = self.expose(result_quote_ty);
                if let TyNode::Fun { effect, .. } = self.tys[exposed.0 as usize] {
                    pending.effect = effect;
                }
                pending.captures.push((value, value_ty));
                Operand::Pending(pending)
            }
            Operand::Quote(form) => {
                let value = frame.force_as(self, value, expected_val_ty)?;
                self.cons_quote(form, value)
            }
            Operand::Local(fun) => {
                let value = frame.force_as(self, value, expected_val_ty)?;
                self.cons_fun(span, fun, value)?
            }
        };
        frame.stack.push(built);
        Ok(())
    }

    fn cons_quote(&mut self, mut form: QuoteForm, value: LocalId) -> Operand {
        let mut map = HashMap::new();
        if let Some(top) = form.params.pop() {
            map.insert(top, value);
            let body = self.freshen_expr(&form.body, &mut map);
            return Operand::Quote(QuoteForm {
                params: form.params,
                body,
            });
        }
        let mut body = self.freshen_expr(&form.body, &mut map);
        body.result.insert(0, value);
        Operand::Quote(QuoteForm {
            params: form.params,
            body,
        })
    }

    fn cons_fun(
        &mut self,
        span: Span,
        fun: LocalId,
        value: LocalId,
    ) -> Result<Operand, Diagnostic> {
        let Some((arity_in, arity_out)) = self.local_arity(fun) else {
            return Err(self.error(span, Error::QuotationArityUnknown));
        };
        if arity_in == 0 {
            let binds = self.fresh_vec(arity_out);
            let mut result = vec![value];
            result.extend(binds.iter().copied());
            return Ok(Operand::Quote(QuoteForm {
                params: Vec::new(),
                body: Expr {
                    lets: vec![Let {
                        binds,
                        value: Value::Apply {
                            fun,
                            args: Vec::new(),
                        },
                    }],
                    result,
                },
            }));
        }
        let params = self.fresh_vec(arity_in - 1);
        let mut args = params.clone();
        args.push(value);
        let binds = self.fresh_vec(arity_out);
        Ok(Operand::Quote(QuoteForm {
            params,
            body: Expr {
                lets: vec![Let {
                    binds: binds.clone(),
                    value: Value::Apply { fun, args },
                }],
                result: binds,
            },
        }))
    }

    fn lower_dip(
        &mut self,
        span: Span,
        stack_before: StackId,
        output: StackId,
        frame: &mut Frame,
        under: usize,
    ) -> Result<(), Diagnostic> {
        let quote = frame.pop_one(self);
        let hidden = frame.pop_n(self, under);
        let (mut run_stack, _) = self.top_slot(stack_before).expect("dip quote");
        for _ in 0..under {
            run_stack = self.top_slot(run_stack).expect("dip hidden").0;
        }
        let out_ty = self.eval_in_place(quote, run_stack, frame, span)?;
        let mut out_body = output;
        for _ in 0..under {
            out_body = self.top_slot(out_body).expect("dip output hidden").0;
        }
        let _ = self.unify_stack(out_ty, out_body);
        frame.stack.extend(hidden);
        self.note_produced(output, frame.stack.len(), frame);
        Ok(())
    }

    fn lower_keep(
        &mut self,
        span: Span,
        stack_before: StackId,
        output: StackId,
        frame: &mut Frame,
        keep: usize,
    ) -> Result<(), Diagnostic> {
        let quote = frame.pop_one(self);
        let saved = frame.pop_n(self, keep);
        let (run_stack, _) = self.top_slot(stack_before).expect("keep quote");
        frame.stack.extend(saved.iter().cloned());
        let out_ty = self.eval_in_place(quote, run_stack, frame, span)?;
        let mut out_body = output;
        for _ in 0..keep {
            out_body = self.top_slot(out_body).expect("keep output saved").0;
        }
        let _ = self.unify_stack(out_ty, out_body);
        frame.stack.extend(saved);
        self.note_produced(output, frame.stack.len(), frame);
        Ok(())
    }

    /// Run a quotation in an isolated sub-frame over `vals` inputs (bottom to top),
    /// returning the single value it leaves and its inferred type.
    fn eval_isolated_one(
        &mut self,
        span: Span,
        frame: &mut Frame,
        quote: Operand,
        vals: Vec<(Operand, TyId)>,
    ) -> Result<(Operand, Option<TyId>), Diagnostic> {
        let mut sub_stack = Vec::with_capacity(vals.len());
        let mut sub_ty = self.stack_var();
        for (op, ty) in vals {
            sub_stack.push(op);
            sub_ty = self.stack_cons(sub_ty, ty);
        }
        let mut sub = Frame {
            stack: sub_stack,
            params: Vec::new(),
            flexible: false,
            lets: Vec::new(),
            env: frame.env.clone(),
        };
        let sub_out_ty = self.eval_in_place(quote, sub_ty, &mut sub, span)?;
        frame.lets.extend(sub.lets);
        if sub.stack.len() != 1 {
            panic!("combinator quotation left {} values", sub.stack.len());
        }
        let res_ty = self.top_slot(sub_out_ty).map(|(_, ty)| ty);
        Ok((sub.stack.pop().unwrap(), res_ty))
    }

    fn unify_top_output_tys(&mut self, output: StackId, produced_tys: &[Option<TyId>]) {
        let mut cur = output;
        let mut slots = Vec::with_capacity(produced_tys.len());
        for _ in 0..produced_tys.len() {
            let Some((rest, ty)) = self.top_slot(cur) else {
                return;
            };
            slots.push(ty);
            cur = rest;
        }
        slots.reverse();
        for (got, expected) in produced_tys.iter().zip(slots) {
            if let Some(got_ty) = got {
                let _ = self.unify_ty(*got_ty, expected);
            }
        }
    }

    fn lower_cleave(
        &mut self,
        span: Span,
        stack_before: StackId,
        output: StackId,
        frame: &mut Frame,
        vals: usize,
        quots: usize,
    ) -> Result<(), Diagnostic> {
        let quotes = frame.pop_n(self, quots);
        let values = frame.pop_n(self, vals);
        let mut cur = stack_before;
        for _ in 0..quots {
            cur = self.top_slot(cur).expect("cleave quote").0;
        }
        let mut val_tys = Vec::with_capacity(vals);
        for _ in 0..vals {
            let (rest, ty) = self.top_slot(cur).expect("cleave val");
            val_tys.push(ty);
            cur = rest;
        }
        val_tys.reverse();
        let mut outputs = Vec::with_capacity(quots);
        let mut output_tys = Vec::with_capacity(quots);
        for quote in quotes {
            let input_vals = values
                .iter()
                .cloned()
                .zip(val_tys.iter().copied())
                .collect();
            let (op, ty) = self.eval_isolated_one(span, frame, quote, input_vals)?;
            outputs.push(op);
            output_tys.push(ty);
        }
        self.unify_top_output_tys(output, &output_tys);
        frame.stack.extend(outputs);
        self.note_produced(output, quots, frame);
        Ok(())
    }

    fn lower_spread(
        &mut self,
        span: Span,
        stack_before: StackId,
        output: StackId,
        frame: &mut Frame,
        n: usize,
    ) -> Result<(), Diagnostic> {
        let quotes = frame.pop_n(self, n);
        let values = frame.pop_n(self, n);
        let mut cur = stack_before;
        for _ in 0..n {
            cur = self.top_slot(cur).expect("spread quote").0;
        }
        let mut val_tys = Vec::with_capacity(n);
        for _ in 0..n {
            let (rest, ty) = self.top_slot(cur).expect("spread val");
            val_tys.push(ty);
            cur = rest;
        }
        val_tys.reverse();
        let mut outputs = Vec::with_capacity(n);
        let mut output_tys = Vec::with_capacity(n);
        for ((value, ty), quote) in values.into_iter().zip(val_tys).zip(quotes) {
            let (op, res_ty) = self.eval_isolated_one(span, frame, quote, vec![(value, ty)])?;
            outputs.push(op);
            output_tys.push(res_ty);
        }
        self.unify_top_output_tys(output, &output_tys);
        frame.stack.extend(outputs);
        self.note_produced(output, n, frame);
        Ok(())
    }

    fn lower_each(
        &mut self,
        span: Span,
        stack_before: StackId,
        output: StackId,
        frame: &mut Frame,
        n: usize,
    ) -> Result<(), Diagnostic> {
        let quote = frame.pop_one(self);
        let values = frame.pop_n(self, n);
        let mut cur = self.top_slot(stack_before).expect("each quote").0;
        let mut val_tys = Vec::with_capacity(n);
        for _ in 0..n {
            let (rest, ty) = self.top_slot(cur).expect("each val");
            val_tys.push(ty);
            cur = rest;
        }
        val_tys.reverse();
        let mut outputs = Vec::with_capacity(n);
        let mut output_tys = Vec::with_capacity(n);
        for (value, ty) in values.into_iter().zip(val_tys) {
            let (op, res_ty) =
                self.eval_isolated_one(span, frame, quote.clone(), vec![(value, ty)])?;
            outputs.push(op);
            output_tys.push(res_ty);
        }
        self.unify_top_output_tys(output, &output_tys);
        frame.stack.extend(outputs);
        self.note_produced(output, n, frame);
        Ok(())
    }

    fn lower_if(
        &mut self,
        span: Span,
        stack_before: StackId,
        output: StackId,
        frame: &mut Frame,
    ) -> Result<(), Diagnostic> {
        let else_quote = frame.pop_one(self);
        let then_quote = frame.pop_one(self);
        let cond = frame.pop_one(self);
        let cond = frame.force(self, cond)?;
        let (below_else, _) = self.top_slot(stack_before).expect("if else");
        let (below_then, _) = self.top_slot(below_else).expect("if then");
        let (under_bool, _) = self.top_slot(below_then).expect("if bool");
        let base = drain_results(self, frame)?;

        let mut yes_frame = Frame {
            stack: base.iter().copied().map(Operand::Local).collect(),
            params: Vec::new(),
            flexible: false,
            lets: Vec::new(),
            env: frame.env.clone(),
        };
        let yes_out = self.eval_in_place(then_quote, under_bool, &mut yes_frame, span)?;
        let _ = self.unify_stack(yes_out, output);
        let yes_result = drain_results_as(self, &mut yes_frame, output)?;

        let mut no_frame = Frame {
            stack: base.into_iter().map(Operand::Local).collect(),
            params: Vec::new(),
            flexible: false,
            lets: Vec::new(),
            env: frame.env.clone(),
        };
        let no_out = self.eval_in_place(else_quote, under_bool, &mut no_frame, span)?;
        let _ = self.unify_stack(no_out, output);
        let no_result = drain_results_as(self, &mut no_frame, output)?;

        if yes_result.len() != no_result.len() {
            panic!(
                "if branches produced {} and {} values",
                yes_result.len(),
                no_result.len()
            );
        }
        let binds = self.fresh_vec(yes_result.len());
        frame.lets.push(Let {
            binds: binds.clone(),
            value: Value::If {
                cond,
                yes: Expr {
                    lets: yes_frame.lets,
                    result: yes_result,
                },
                no: Expr {
                    lets: no_frame.lets,
                    result: no_result,
                },
            },
        });
        let produced = binds.len();
        frame.stack = binds.into_iter().map(Operand::Local).collect();
        self.note_produced(output, produced, frame);
        Ok(())
    }

    fn lower_clauses(
        &mut self,
        def: &crate::ast::Def,
        input: StackId,
        output: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        let prepared = self.prepare_clauses(&def.clauses, input, def.name_span)?;
        let operands = frame.pop_n(self, prepared.slots.len());
        let mut roots = Vec::with_capacity(operands.len());
        for operand in operands {
            roots.push(frame.force(self, operand)?);
        }
        let below = frame.stack.clone();
        let mut choices = Vec::new();
        for clause in &def.clauses {
            let mut conds = Vec::new();
            let mut binds = HashMap::new();
            let mut schemes = HashMap::new();
            let mut learned = HashMap::new();
            let mut arm_stack = prepared.rest;
            let mut arm = Frame {
                stack: below.clone(),
                params: Vec::new(),
                flexible: false,
                lets: Vec::new(),
                env: frame.env.clone(),
            };
            for (pattern, (ty, root)) in clause
                .patterns
                .iter()
                .zip(prepared.slots.iter().copied().zip(&roots))
            {
                if matches!(pattern, Pattern::Wild) {
                    let id = self.materialize(&mut arm, *root, &[]);
                    self.note_fn(id, ty);
                    arm_stack = self.stack_cons(arm_stack, ty);
                    arm.stack.push(Operand::Local(id));
                    continue;
                }
                self.lower_pattern(
                    pattern,
                    ty,
                    *root,
                    &[],
                    &mut conds,
                    &mut binds,
                    &mut schemes,
                    &mut learned,
                    &mut arm_stack,
                    &mut arm,
                    clause.span,
                )?;
            }
            let subst = super::clauses::arm_subst(&learned);
            let saved = self.assumptions.clone();
            let mut memo = super::Memo::default();
            self.assumptions = saved
                .iter()
                .map(|constraint| super::SemConstraint {
                    class_name: constraint.class_name.clone(),
                    args: constraint
                        .args
                        .iter()
                        .map(|arg| self.copy_ty(*arg, &subst, &mut memo))
                        .collect(),
                })
                .collect();
            arm_stack = self.copy_refined_stack(arm_stack, &subst, &mut memo);
            let schemes = schemes
                .into_iter()
                .map(|(name, scheme)| {
                    let field = self.binding_top(&scheme);
                    let field = self.copy_ty(field, &subst, &mut memo);
                    (name, self.binding_scheme(field))
                })
                .collect();
            arm.env.push(binds);
            self.locals.push(schemes);
            let checked = self.lower_terms(&clause.body, arm_stack, &mut arm);
            self.locals.pop();
            let checked = match checked {
                Ok(checked) => checked,
                Err(error) => {
                    self.assumptions = saved;
                    return Err(error);
                }
            };
            let expected = self.copy_stack(output, &subst, &mut memo);
            if let Err(message) = self.unify_stack(checked, expected) {
                self.assumptions = saved;
                return Err(self.error(clause.span, message));
            }
            self.assumptions = saved;
            let result = drain_results_as(self, &mut arm, expected)?;
            choices.push(Choice {
                conds,
                body: Expr {
                    lets: arm.lets,
                    result,
                },
            });
        }
        let width = choices
            .first()
            .map(|choice| choice.body.result.len())
            .unwrap_or(0);
        for choice in &choices {
            if choice.body.result.len() != width {
                panic!(
                    "{}: clauses produced {} and {width} values",
                    def.name,
                    choice.body.result.len()
                );
            }
        }
        let binds = self.fresh_vec(width);
        frame.lets.push(Let {
            binds: binds.clone(),
            value: Value::Choose { arms: choices },
        });
        frame.stack = binds.into_iter().map(Operand::Local).collect();
        Ok(output)
    }

    /// Copy the arm and keep constructor notes. `>>field` reads those notes.
    fn copy_refined_stack(
        &mut self,
        id: StackId,
        subst: &super::Subst,
        memo: &mut super::Memo,
    ) -> StackId {
        let from = self.find_stack(id);
        let to = self.copy_stack(from, subst, memo);
        self.carry_refinements(from, to);
        to
    }

    fn carry_refinements(&mut self, mut from: StackId, mut to: StackId) {
        for _ in 0..64 {
            from = self.find_stack(from);
            to = self.find_stack(to);
            if let Some(ctor) = self.refinements.get(&from.0).cloned() {
                self.refinements.insert(to.0, ctor);
            }
            match (
                self.stacks[from.0 as usize].clone(),
                self.stacks[to.0 as usize].clone(),
            ) {
                (StackNode::Cons(from_rest, _), StackNode::Cons(to_rest, _)) => {
                    from = from_rest;
                    to = to_rest;
                }
                _ => break,
            }
        }
    }

    /// The value a pattern name stands for. A binding scheme stores it above a template tail.
    fn binding_top(&self, scheme: &super::SemScheme) -> TyId {
        match &self.stacks[self.find_stack(scheme.output).0 as usize] {
            StackNode::Cons(_, ty) => *ty,
            _ => panic!("pattern binding has no value"),
        }
    }

    fn lower_pattern(
        &mut self,
        pattern: &Pattern,
        ty: TyId,
        root: LocalId,
        steps: &[Access],
        conds: &mut Vec<Cond>,
        binds: &mut HashMap<String, LocalId>,
        schemes: &mut HashMap<String, super::SemScheme>,
        learned: &mut HashMap<TyId, TyId>,
        arm_stack: &mut StackId,
        arm: &mut Frame,
        span: Span,
    ) -> Result<(), Diagnostic> {
        match pattern {
            Pattern::Wild => Ok(()),
            Pattern::Spill => Err(self.error(span, Error::ExpectedPattern)),
            Pattern::Bind(_, name) => {
                if binds.contains_key(name) {
                    return Err(self.error(span, Error::DuplicateDefinition(name.to_string())));
                }
                let id = self.materialize(arm, root, steps);
                self.note_fn(id, ty);
                binds.insert(name.clone(), id);
                schemes.insert(name.clone(), self.binding_scheme(ty));
                Ok(())
            }
            Pattern::Lit(lit) => {
                conds.push(Cond {
                    root,
                    steps: steps.to_vec(),
                    test: pat_test(lit),
                });
                Ok(())
            }
            Pattern::Unpack(name) => match self.ctor_shape(name, ty, span) {
                Ok(shape) => {
                    if !shape.newtype {
                        conds.push(Cond {
                            root,
                            steps: steps.to_vec(),
                            test: pat_tag(&shape.tag),
                        });
                    }
                    let id = self.materialize(arm, root, steps);
                    self.note_fn(id, ty);
                    *arm_stack = self.stack_cons(*arm_stack, ty);
                    self.note_refine(*arm_stack, &shape.tag);
                    arm.stack.push(Operand::Local(id));
                    Ok(())
                }
                Err(error) => match self.decide_check(pattern, span)? {
                    super::clauses::CheckDecision::Use(_) => self.lower_host(
                        pattern, ty, root, steps, conds, learned, arm_stack, arm, span,
                    ),
                    super::clauses::CheckDecision::NotCheck => Err(error),
                },
            },
            Pattern::Open(name) => {
                self.spill_ctor(name, ty, root, steps, conds, arm_stack, arm, span)
            }
            Pattern::Ctor(name, patterns) => {
                let shape = match self.ctor_shape(name, ty, span) {
                    Ok(shape) => shape,
                    Err(error) => match self.decide_check(pattern, span)? {
                        super::clauses::CheckDecision::Use(_) => {
                            return self.lower_host(
                                pattern, ty, root, steps, conds, learned, arm_stack, arm, span,
                            );
                        }
                        super::clauses::CheckDecision::NotCheck => return Err(error),
                    },
                };
                if let Some(groups) = group_type_tests(patterns, shape.fields.len()) {
                    if self.type_test_heads(&groups) {
                        return self.lower_type_tests(
                            &shape, &groups, root, steps, conds, binds, schemes, learned,
                            arm_stack, arm, span,
                        );
                    }
                }
                let mode = self.ctor_match(name, &shape, patterns, span)?;
                let newtype = shape.newtype;
                if !newtype {
                    conds.push(Cond {
                        root,
                        steps: steps.to_vec(),
                        test: pat_tag(&shape.tag),
                    });
                }
                let width = shape.fields.len();
                let names = shape.names.clone();
                let paired: Vec<(usize, TyId)> = match mode {
                    FieldMatch::Positional => shape.fields.iter().copied().enumerate().collect(),
                    FieldMatch::Named(indexes) => indexes
                        .into_iter()
                        .map(|index| (index, shape.fields[index]))
                        .collect(),
                };
                for (pattern, (index, field)) in patterns.iter().zip(paired) {
                    let mut child = steps.to_vec();
                    if !newtype {
                        child.push(Self::field_step(index, width, names.get(index)));
                    }
                    self.lower_pattern(
                        pattern, field, root, &child, conds, binds, schemes, learned, arm_stack,
                        arm, span,
                    )?;
                }
                Ok(())
            }
            Pattern::Array(patterns) => {
                let elem = self.array_elem(ty, span)?;
                conds.push(Cond {
                    root,
                    steps: steps.to_vec(),
                    test: PatTest::Length(patterns.len()),
                });
                for (index, pattern) in patterns.iter().enumerate() {
                    let mut child = steps.to_vec();
                    child.push(Access::Index(index));
                    self.lower_pattern(
                        pattern, elem, root, &child, conds, binds, schemes, learned, arm_stack,
                        arm, span,
                    )?;
                }
                Ok(())
            }
        }
    }

    /// Tag first, then a witness on each tested field. A name is the field type.
    /// The arm substitution rewrites it before the body. `..` pushes that value now.
    fn lower_type_tests(
        &mut self,
        shape: &super::clauses::CtorShape,
        groups: &[SlotPat],
        root: LocalId,
        steps: &[Access],
        conds: &mut Vec<Cond>,
        binds: &mut HashMap<String, LocalId>,
        schemes: &mut HashMap<String, super::SemScheme>,
        learned: &mut HashMap<TyId, TyId>,
        arm_stack: &mut StackId,
        arm: &mut Frame,
        span: Span,
    ) -> Result<(), Diagnostic> {
        if !shape.newtype {
            conds.push(Cond {
                root,
                steps: steps.to_vec(),
                test: pat_tag(&shape.tag),
            });
        }
        let width = shape.fields.len();
        for (index, group) in groups.iter().enumerate() {
            let mut child = steps.to_vec();
            if !shape.newtype {
                child.push(Self::field_step(index, width, shape.names.get(index)));
            }
            match group {
                SlotPat::Plain(pattern) => {
                    self.lower_pattern(
                        pattern,
                        shape.fields[index],
                        root,
                        &child,
                        conds,
                        binds,
                        schemes,
                        learned,
                        arm_stack,
                        arm,
                        span,
                    )?;
                }
                SlotPat::Test { ty, bind } => {
                    let witness = self.check_type_test(ty, shape.fields[index], span, learned)?;
                    if let Some(test) = witness.test {
                        conds.push(Cond {
                            root,
                            steps: child.clone(),
                            test: PatTest::Shape(self.plant_shape(&test)),
                        });
                    }
                    match bind {
                        Pattern::Bind(_, name) => {
                            if binds.contains_key(name) {
                                return Err(
                                    self.error(span, Error::DuplicateDefinition(name.clone()))
                                );
                            }
                            let id = self.materialize(arm, root, &child);
                            self.note_fn(id, witness.ty);
                            binds.insert(name.clone(), id);
                            schemes.insert(name.clone(), self.binding_scheme(witness.ty));
                        }
                        Pattern::Spill => {
                            let id = self.materialize(arm, root, &child);
                            self.note_fn(id, witness.ty);
                            *arm_stack = self.stack_cons(*arm_stack, witness.ty);
                            arm.stack.push(Operand::Local(id));
                        }
                        _ => {}
                    }
                }
            }
        }
        Ok(())
    }

    /// A shape test leaves the value. No constructor tag is recorded.
    fn lower_host(
        &mut self,
        pattern: &Pattern,
        ty: TyId,
        root: LocalId,
        steps: &[Access],
        conds: &mut Vec<Cond>,
        learned: &mut HashMap<TyId, TyId>,
        arm_stack: &mut StackId,
        arm: &mut Frame,
        span: Span,
    ) -> Result<(), Diagnostic> {
        let super::clauses::CheckDecision::Use(shape) = self.decide_check(pattern, span)? else {
            return Err(self.error(span, Error::ExpectedPattern));
        };
        if let Some(test) = self.match_host(ty, &shape, span, learned)? {
            conds.push(Cond {
                root,
                steps: steps.to_vec(),
                test: PatTest::Shape(self.plant_shape(&test)),
            });
        }
        let id = self.materialize(arm, root, steps);
        self.note_fn(id, ty);
        *arm_stack = self.stack_cons(*arm_stack, ty);
        arm.stack.push(Operand::Local(id));
        Ok(())
    }

    /// `(Name ..)` puts every field on the stack. A newtype's one field is the value.
    fn spill_ctor(
        &mut self,
        name: &str,
        ty: TyId,
        root: LocalId,
        steps: &[Access],
        conds: &mut Vec<Cond>,
        arm_stack: &mut StackId,
        arm: &mut Frame,
        span: Span,
    ) -> Result<(), Diagnostic> {
        let shape = self.ctor_shape(name, ty, span)?;
        let newtype = shape.newtype;
        if !newtype {
            conds.push(Cond {
                root,
                steps: steps.to_vec(),
                test: pat_tag(&shape.tag),
            });
        }
        let width = shape.fields.len();
        let names = shape.names;
        for (index, field) in shape.fields.into_iter().enumerate() {
            let id = if newtype {
                self.materialize(arm, root, steps)
            } else {
                let mut child = steps.to_vec();
                child.push(Self::field_step(index, width, names.get(index)));
                self.materialize(arm, root, &child)
            };
            self.note_fn(id, field);
            *arm_stack = self.stack_cons(*arm_stack, field);
            arm.stack.push(Operand::Local(id));
        }
        Ok(())
    }

    /// A named field is `obj.name`. A positional field is `obj.value` or `obj.valueN`.
    fn field_step(index: usize, width: usize, name: Option<&Option<String>>) -> Access {
        match name.cloned().flatten() {
            Some(name) => Access::Prop(name),
            None => Access::Field { index, width },
        }
    }

    /// Follow constructor fields and array indexes. An empty path is the root local itself.
    fn materialize(&mut self, frame: &mut Frame, root: LocalId, steps: &[Access]) -> LocalId {
        if steps.is_empty() {
            return root;
        }
        let mut base = root;
        for step in steps {
            let id = self.fresh_local();
            let value = match step {
                Access::Field { index, width } => Value::Field {
                    base,
                    index: *index,
                    width: *width,
                },
                Access::Index(index) => Value::Index {
                    base,
                    index: *index,
                },
                Access::Prop(name) => Value::Prop {
                    base,
                    name: name.clone(),
                },
            };
            frame.lets.push(Let {
                binds: vec![id],
                value,
            });
            base = id;
        }
        base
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

    fn freshen_expr(&mut self, expr: &Expr, map: &mut HashMap<LocalId, LocalId>) -> Expr {
        let mut lets = Vec::new();
        for let_ in &expr.lets {
            let binds = self.fresh_vec(let_.binds.len());
            for (old, new) in let_.binds.iter().zip(&binds) {
                map.insert(*old, *new);
                if let Some(ty) = self.local_tys.get(old).copied() {
                    self.note_fn(*new, ty);
                }
                if let Some(arity) = self.fn_arity.get(old).copied() {
                    self.fn_arity.insert(*new, arity);
                }
            }
            lets.push(Let {
                binds,
                value: self.freshen_value(&let_.value, map),
            });
        }
        Expr {
            lets,
            result: expr
                .result
                .iter()
                .map(|id| map.get(id).copied().unwrap_or(*id))
                .collect(),
        }
    }

    fn freshen_value(&mut self, value: &Value, map: &mut HashMap<LocalId, LocalId>) -> Value {
        let local = |id: &LocalId| map.get(id).copied().unwrap_or(*id);
        match value {
            Value::Lit(lit) => Value::Lit(lit.clone()),
            Value::Quote(quote) => {
                let mut inner = map.clone();
                let mut params = Vec::new();
                for old in &quote.params {
                    let new = self.fresh_local();
                    inner.insert(*old, new);
                    if let Some(ty) = self.local_tys.get(old).copied() {
                        self.note_fn(new, ty);
                    }
                    if let Some(arity) = self.fn_arity.get(old).copied() {
                        self.fn_arity.insert(new, arity);
                    }
                    params.push(new);
                }
                Value::Quote(QuoteForm {
                    params,
                    body: self.freshen_expr(&quote.body, &mut inner),
                })
            }
            Value::Ctor { name, fields } => Value::Ctor {
                name: name.clone(),
                fields: fields.iter().map(local).collect(),
            },
            Value::Call { word, args } => Value::Call {
                word: word.clone(),
                args: args.iter().map(local).collect(),
            },
            Value::Apply { fun, args } => Value::Apply {
                fun: local(fun),
                args: args.iter().map(local).collect(),
            },
            Value::Field { base, index, width } => Value::Field {
                base: local(base),
                index: *index,
                width: *width,
            },
            Value::Index { base, index } => Value::Index {
                base: local(base),
                index: *index,
            },
            Value::Prop { base, name } => Value::Prop {
                base: local(base),
                name: name.clone(),
            },
            Value::SetProp { base, name, value } => Value::SetProp {
                base: local(base),
                name: name.clone(),
                value: local(value),
            },
            Value::Array(items) => Value::Array(items.iter().map(local).collect()),
            Value::Dict { fields } => Value::Dict {
                fields: fields
                    .iter()
                    .map(|field| DictField {
                        name: field.name.clone(),
                        value: match &field.value {
                            DictValue::Word(word) => DictValue::Word(word.clone()),
                            DictValue::Local(id) => DictValue::Local(local(id)),
                            DictValue::Closure {
                                params,
                                dicts,
                                word,
                            } => DictValue::Closure {
                                params: params.iter().map(|_| self.fresh_local()).collect(),
                                dicts: dicts.iter().map(local).collect(),
                                word: word.clone(),
                            },
                        },
                    })
                    .collect(),
            },
            Value::If { cond, yes, no } => Value::If {
                cond: local(cond),
                yes: self.freshen_expr(yes, map),
                no: self.freshen_expr(no, map),
            },
            Value::Choose { arms } => {
                let mut choices = Vec::with_capacity(arms.len());
                for arm in arms {
                    let conds = arm
                        .conds
                        .iter()
                        .map(|cond| Cond {
                            root: map.get(&cond.root).copied().unwrap_or(cond.root),
                            steps: cond.steps.clone(),
                            test: cond.test.clone(),
                        })
                        .collect();
                    choices.push(Choice {
                        conds,
                        body: self.freshen_expr(&arm.body, map),
                    });
                }
                Value::Choose { arms: choices }
            }
        }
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
    pub(super) fn own_len(&self, mut current: StackId) -> usize {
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

fn pat_tag(tag: &str) -> PatTest {
    PatTest::Tag(tag.to_string())
}

fn pat_test(lit: &Lit) -> PatTest {
    match lit {
        Lit::Bool(value) => PatTest::Bool(*value),
        Lit::Unit => PatTest::Undefined,
        Lit::Int(lexeme) => PatTest::Int(lexeme.clone()),
        Lit::Number(lexeme) => PatTest::Number(lexeme.clone()),
        Lit::String(value) => PatTest::String(value.clone()),
    }
}

fn drain_results(checker: &mut Checker, frame: &mut Frame) -> Result<Vec<LocalId>, Diagnostic> {
    let operands: Vec<_> = frame.stack.drain(..).collect();
    force_all(checker, frame, operands)
}

fn drain_results_as(
    checker: &mut Checker,
    frame: &mut Frame,
    expected_stack: StackId,
) -> Result<Vec<LocalId>, Diagnostic> {
    let tys = checker.cons_tys(expected_stack);
    drain_results_as_tys(checker, frame, &tys)
}

fn drain_results_as_tys(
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

fn force_all(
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

fn force_all_as(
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

#[cfg(test)]
mod tests {
    use std::fs;
    use std::process::Command;

    use super::{javascript, to_anf};
    use crate::parser::parse;
    use crate::paths::ParseMode;

    fn module(body: &str) -> crate::ast::Module {
        parse(body, ParseMode::Source).unwrap_or_else(|error| panic!("{}\n{body}", error.message))
    }

    fn anf(body: &str) -> String {
        let module = module(body);
        to_anf(&module)
            .unwrap_or_else(|error| panic!("{}\n{body}", error.message))
            .to_string()
    }

    fn js(body: &str) -> String {
        let module = module(body);
        javascript(&module).unwrap_or_else(|error| panic!("{}\n{body}", error.message))
    }

    /// JavaScript for the foreign words in `SERVICE_CHECKS`.
    const CHECK_JS: &str = r#"
function isNum(v) { return typeof v === "number" }
function isInt(v) { return typeof v === "bigint" }
function isStr(v) { return typeof v === "string" }
function isBool(v) { return typeof v === "boolean" }
function isUnit(v) { return v === undefined }
function isArray(v) { return Array.isArray(v) }
function everyArray(xs, pred) {
  for (let i = 0; i < xs.length; i += 1) {
    if (!pred(xs[i])) return false
  }
  return true
}
"#;

    fn checks(body: &str) -> String {
        format!("{}{body}", super::super::SERVICE_CHECKS)
    }

    fn js_err(body: &str) -> String {
        let module = module(body);
        javascript(&module).expect_err(body).message
    }

    fn next_js_test() -> u64 {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT: AtomicU64 = AtomicU64::new(0);
        NEXT.fetch_add(1, Ordering::Relaxed)
    }

    fn run(body: &str, footer: &str) {
        let code = js(body);
        let dir = std::env::temp_dir().join(format!("plylang-js-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let path = dir.join(format!("mod-{}.mjs", next_js_test()));
        fs::write(&path, format!("{code}\n{footer}")).unwrap();
        let output = Command::new("node").arg(&path).output().unwrap();
        assert!(
            output.status.success(),
            "js:\n{code}\nstderr:\n{}\nstdout:\n{}",
            String::from_utf8_lossy(&output.stderr),
            String::from_utf8_lossy(&output.stdout)
        );
    }

    #[test]
    fn double_reuses_one_value() {
        assert_eq!(
            anf(": double ( Int -- Int )\n  dup drop"),
            "def double(v0) {\n  return v0\n}"
        );
        assert_eq!(
            js(": double ( Int -- Int )\n  dup drop"),
            "export function double(v0) {\n  return v0;\n}\n"
        );
    }

    /// `docs/Algebra.md`. A shuffle reuses the operands already on the stack, so
    /// an inverse pair disappears. A quotation written at its use is inlined.
    /// The assertion renumbers locals, so a quotation that was inlined matches
    /// the same body written on its own.
    #[test]
    fn stack_algebra_cancels() {
        fn renumber(code: &str) -> String {
            let mut map = std::collections::HashMap::<String, usize>::new();
            let mut next = 0usize;
            let chars: Vec<char> = code.chars().collect();
            let mut out = String::with_capacity(code.len());
            let mut index = 0;
            while index < chars.len() {
                let boundary = index == 0 || !chars[index - 1].is_ascii_alphanumeric();
                if boundary && chars[index] == 'v' {
                    let mut end = index + 1;
                    if end < chars.len() && chars[end].is_ascii_digit() {
                        while end < chars.len() && chars[end].is_ascii_digit() {
                            end += 1;
                        }
                        let name: String = chars[index..end].iter().collect();
                        let id = *map.entry(name).or_insert_with(|| {
                            let id = next;
                            next += 1;
                            id
                        });
                        out.push_str(&format!("v{id}"));
                        index = end;
                        continue;
                    }
                }
                out.push(chars[index]);
                index += 1;
            }
            out
        }

        fn canonical(body: &str) -> String {
            renumber(&js(body))
        }

        let same = |left: &str, right: &str| {
            assert_eq!(canonical(left), canonical(right), "\n{left}\n---\n{right}");
        };

        let identity = |scheme: &str, body: &str, signature: &str, returned: &str| {
            let source = format!(": restored {scheme}\n  {body}");
            let code = canonical(&source);
            assert_eq!(
                code,
                format!("export function restored{signature} {{\n{returned}}}\n"),
                "{body}\n{code}"
            );
            assert!(!code.contains("=>"), "{body}\n{code}");
        };

        identity(
            "( Int Int -- Int Int )",
            "swap swap",
            "(v0, v1)",
            "  return [v0, v1];\n",
        );
        identity("( Int -- Int )", "dup drop", "(v0)", "  return v0;\n");
        identity("( Int -- Int )", "quote call", "(v0)", "  return v0;\n");
        identity("( Int -- Int )", "[ ] call", "(v0)", "  return v0;\n");
        identity("( Int -- Int )", "[ ] dip", "(v0)", "  return v0;\n");
        identity("( Int -- Int )", "[ drop ] keep", "(v0)", "  return v0;\n");
        identity(
            "( Int -- Int )",
            "dup [ drop ] dip",
            "(v0)",
            "  return v0;\n",
        );
        identity(
            "( Int Int Int -- Int Int Int )",
            "rot unrot",
            "(v0, v1, v2)",
            "  return [v0, v1, v2];\n",
        );
        identity(
            "( Int Int Int -- Int Int Int )",
            "unrot rot",
            "(v0, v1, v2)",
            "  return [v0, v1, v2];\n",
        );
        identity(
            "( Int Int Int -- Int Int Int )",
            "[ swap swap ] dip",
            "(v0, v1, v2)",
            "  return [v0, v1, v2];\n",
        );
        identity(
            "( Int Int -- Int Int )",
            "[ swap swap ] call",
            "(v0, v1)",
            "  return [v0, v1];\n",
        );

        let top = "export function restored(v0, v1) {\n  return v1;\n}\n";
        assert_eq!(canonical(": restored ( Int Int -- Int )\n  nip"), top);
        assert_eq!(canonical(": restored ( Int Int -- Int )\n  swap drop"), top);
        assert_eq!(
            canonical(": restored ( Int Int -- Int )\n  [ drop ] dip"),
            top
        );

        let copied = "export function restored(v0, v1) {\n  return [v0, v1, v0];\n}\n";
        assert_eq!(
            canonical(": restored ( Int Int -- Int Int Int )\n  over"),
            copied
        );
        assert_eq!(
            canonical(": restored ( Int Int -- Int Int Int )\n  dupd swap"),
            copied
        );

        let tucked = "export function restored(v0, v1) {\n  return [v1, v0, v1];\n}\n";
        assert_eq!(
            canonical(": restored ( Int Int -- Int Int Int )\n  tuck"),
            tucked
        );
        assert_eq!(
            canonical(": restored ( Int Int -- Int Int Int )\n  swap over"),
            tucked
        );

        let gone = "export function restored(v0, v1) {\n}\n";
        assert_eq!(canonical(": restored ( Int Int -- )\n  drop drop"), gone);
        assert_eq!(canonical(": restored ( Int Int -- )\n  drop2"), gone);

        let foreign = ": foreign iadd ( Int Int -- Int )\n";
        same(
            &format!("{foreign}: restored ( Int Int -- Int )\n  iadd"),
            &format!("{foreign}: restored ( Int Int -- Int )\n  [ iadd ] call"),
        );
        let added = canonical(&format!("{foreign}: restored ( Int Int -- Int )\n  iadd"));
        assert_eq!(
            added,
            "export function restored(v0, v1) {\n  const v2 = iadd(v0, v1);\n  return v2;\n}\n"
        );

        same(
            ": restored ( -- Int )\n  5n",
            ": restored ( -- Int )\n  5n quote call",
        );

        let next = ": foreign next ( -- Int )\n";
        let once = format!("{next}: restored ( -- Int )\n  next");
        same(
            &once,
            &format!("{next}: restored ( -- Int )\n  next dup drop"),
        );
        same(
            &once,
            &format!("{next}: restored ( -- Int )\n  next quote call"),
        );
        same(
            &once,
            &format!("{next}: restored ( -- Int )\n  [ next ] call"),
        );
        assert_eq!(canonical(&once).matches("next(").count(), 1);

        let ordered = ": foreign left ( -- Int )\n: foreign right ( -- Int )\n";
        same(
            &format!("{ordered}: restored ( -- Int Int )\n  left right"),
            &format!("{ordered}: restored ( -- Int Int )\n  left right swap swap"),
        );
        let order = canonical(&format!("{ordered}: restored ( -- Int Int )\n  left right"));
        assert_eq!(
            order,
            "export function restored() {\n  const v0 = left();\n  const v1 = right();\n  return [v0, v1];\n}\n"
        );

        assert_eq!(
            canonical(": restored ( -- ( Int Int -- Int Int ) )\n  [ swap swap ]"),
            "export function restored() {\n  const v0 = (v1, v2) => [v1, v2];\n  return v0;\n}\n"
        );
        assert_eq!(
            canonical(": restored ( Int Int -- ( -- Int Int ) )\n  [ swap swap ] cons cons"),
            "export function restored(v0, v1) {\n  const v2 = () => [v0, v1];\n  return v2;\n}\n"
        );

        let defined = canonical(
            ": exchange ( a b. a b -- b a )\n  swap\n: restored ( Int Int -- Int Int )\n  exchange exchange",
        );
        assert_eq!(
            defined,
            "export function exchange(v0, v1) {\n  return [v1, v0];\n}\n\nexport function restored(v2, v3) {\n  const [v4, v5] = exchange(v2, v3);\n  const [v6, v7] = exchange(v4, v5);\n  return [v6, v7];\n}\n"
        );

        let dynamic = canonical(": restored ( a b. a b (a b -- b a) -- b a )\n  call");
        assert_eq!(
            dynamic,
            "export function restored(v0, v1, v2) {\n  const [v3, v4] = v2(v0, v1);\n  return [v3, v4];\n}\n"
        );

        let both = canonical(
            ": foreign twice ( Int -- Int )\n: foreign thrice ( Int -- Int )\n: restored ( Int -- Int Int )\n  [ twice ] [ thrice ] bi",
        );
        assert_eq!(
            both,
            "export function restored(v0) {\n  const v1 = twice(v0);\n  const v2 = thrice(v0);\n  return [v1, v2];\n}\n"
        );

        let branch = canonical(": restored ( Int Int Bool -- Int )\n  [ drop ] [ nip ] if");
        assert_eq!(
            branch,
            "export function restored(v0, v1, v2) {\n  let v3;\n  if (v2) {\n    v3 = v0;\n  } else {\n    v3 = v1;\n  }\n  return v3;\n}\n"
        );
    }

    #[test]
    fn javascript_runs_the_fragment() {
        run(
            r#"
: foreign iadd ( Int Int -- Int )
: foreign isub ( Int Int -- Int )
: foreign imul ( Int Int -- Int )
: foreign ieq ( Int Int -- Bool )
: foreign not ( Bool -- Bool )
: foreign nadd ( Num Num -- Num )

; Maybe a = Nothing | Just a
; Pair a b = Pair frs : a, snd : b

: double ( Int -- Int )
  dup iadd

: fromMaybe ( a. a (Maybe a) -- a )
  (Nothing ..) ->
  (Just ..) -> nip

: mapMaybe ( a b. (Maybe a) (a -- b) -- (Maybe b) )
  (Nothing ..) q -> q drop Nothing
  (Just x) q -> x q call Just

: bumpUnder ( (Int) (Int) -- (Int) (Int) )
  [ 1n iadd ] dip

: held ( a. a -- a )
  [ ] dip

: twice ( a. a (a -- a) -- a )
  call

: runDup ( a. a -- a a )
  [ dup ] call

: chosen ( a. a a Bool -- a )
  [ drop ] [ nip ] if

: fact ( Int -- Int )
  dup 0n ieq [ drop 1n ] [ dup 1n isub fact imul ] if

: takeSnd ( (Pair a b) -- b )
  (Pair _ y) -> y

: pairSnd ( a b. a b -- b )
  Pair takeSnd

: lone ( -- Unit )
  unit

: label ( -- Str )
  "hi"

: flag ( Bool -- Bool )
  not

: sub ( (Int) (Int) -- Int )
  isub

: wrapCall ( a. a -- a )
  quote call

: addn ( (Num) (Num) -- Num )
  nadd

: under ( a b. a b (a -- b) -- b b )
  dip

: choose ( a. a a (Bool) (a a -- a) (a a -- a) -- a )
  if

: fromRight ( a b. b (Either a b) -- b )
  (Left ..) -> drop
  (Right ..) -> nip

; Either a b = Left a | Right b
"#,
            r#"
function iadd(a, b) { return a + b; }
function isub(a, b) { return a - b; }
function imul(a, b) { return a * b; }
function ieq(a, b) { return a === b; }
function not(a) { return !a; }
function nadd(a, b) { return a + b; }
const [lo, hi] = bumpUnder(20n, 5n);
const [a, b] = runDup(7n);
const wrapped = pairSnd(1n, 2n);
if (double(21n) !== 42n) throw new Error("double");
if (fromMaybe(1n, Nothing) !== 1n) throw new Error("from nothing");
if (fromMaybe(1n, Just(2n)) !== 2n) throw new Error("from just");
if (mapMaybe(Nothing, double).$$tag !== "Nothing") throw new Error("map nothing");
const mapped = mapMaybe(Just(21n), double);
if (mapped.$$tag !== "Just" || mapped.value !== 42n) throw new Error("map just");
if (lo !== 21n || hi !== 5n) throw new Error("dip " + lo + " " + hi);
if (held(7n) !== 7n) throw new Error("held");
if (twice(21n, double) !== 42n) throw new Error("call");
if (a !== 7n || b !== 7n) throw new Error("runDup");
if (chosen(1n, 2n, true) !== 1n) throw new Error("chosen true");
if (chosen(1n, 2n, false) !== 2n) throw new Error("chosen false");
if (fact(0n) !== 1n) throw new Error("fact0");
if (fact(5n) !== 120n) throw new Error("fact5 " + fact(5n));
if (wrapped !== 2n) throw new Error("pair");
const pair = Pair(1n, 2n);
if (pair.frs !== 1n || pair.snd !== 2n || pair.value0 !== undefined) throw new Error("pair fields");
if (lone() !== undefined) throw new Error("unit");
if (label() !== "hi") throw new Error("string");
if (flag(true) !== false) throw new Error("not");
if (sub(5n, 1n) !== 4n) throw new Error("sub");
if (wrapCall(9n) !== 9n) throw new Error("quote");
if (addn(1.5, 2) !== 3.5) throw new Error("number");
const dipped = under(3n, 1n, (n) => n + n);
if (dipped[0] !== 6n || dipped[1] !== 1n) throw new Error("dynamic dip");
const keepBottom = (x, y) => x;
const keepTop = (x, y) => y;
if (choose(1n, 2n, true, keepBottom, keepTop) !== 1n) throw new Error("dynamic if");
if (choose(1n, 2n, false, keepBottom, keepTop) !== 2n) throw new Error("dynamic if false");
if (fromRight(0n, Left(1n)) !== 0n) throw new Error("left");
if (fromRight(0n, Right(2n)) !== 2n) throw new Error("right");
console.log("ok");
"#,
        );
    }

    #[test]
    fn javascript_runs_stack_words() {
        let source = r#"
: foreign iadd ( Int Int -- Int )
: foreign imul ( Int Int -- Int )
: foreign nadd ( Num Num -- Num )
: foreign nmul ( Num Num -- Num )

: rotated ( Int Int Int -- Int Int Int )
  rot

: unrotated ( Int Int Int -- Int Int Int )
  unrot

: doubled ( Int Int -- Int Int Int Int )
  dup2

: tucked ( Int Int -- Int Int Int )
  tuck

: dipped ( Int Int Int -- Int Int Int )
  [ 1n iadd ] dip2

: kept ( Int -- Int Int )
  [ 1n iadd ] keep

: both ( Num -- Num Num )
  [ 2 nmul ] [ 3 nadd ] bi

: each ( Num Num -- Num Num )
  [ 1 nadd ] bia

: spread ( Int Int -- Int Int )
  [ 1n iadd ] [ 2n imul ] bis

: three ( Int -- Int Int Int )
  [ 1n iadd ] [ 2n imul ] [ 3n iadd ] tri

: applyBi ( Num (Num -- Num) (Num -- Num) -- Num Num )
  bi

: hold ( Int (Int -- Int) -- Int Int )
  keep

: added ( Num -- Num )
  [ 1 nadd ] cons call

: pushed ( Num -- Num Num )
  [ 1 ] cons call

: summed ( Num Num -- Num )
  [ nadd ] cons call

: wrapped ( Num -- Num )
  [ ] cons call

: closed ( Num (Num -- Num) -- ( -- Num ) )
  cons

: closed2 ( Num (Num Num -- Num) -- ( Num -- Num ) )
  cons

: applied ( Num (Num -- Num) -- Num )
  [ call ] cons call

: applied2 ( Num Num (Num Num -- Num) -- Num )
  [ call ] cons call

: choose ( Num Num Bool -- Num )
  [ drop ] [ nip ] [ if ] cons cons call
"#;
        let code = js(source);
        assert!(!code.contains("rot("), "shuffle became a call:\n{code}");
        assert!(!code.contains("cons("), "cons became a call:\n{code}");
        assert_eq!(
            js(": rotated ( Int Int Int -- Int Int Int )\n  rot"),
            "export function rotated(v0, v1, v2) {\n  return [v1, v2, v0];\n}\n"
        );
        run(
            source,
            r#"
function iadd(a, b) { return a + b; }
function imul(a, b) { return a * b; }
function nadd(a, b) { return a + b; }
function nmul(a, b) { return a * b; }
const [rb, rc, ra] = rotated(1n, 2n, 3n);
if (ra !== 1n || rb !== 2n || rc !== 3n) throw new Error("rot " + [ra, rb, rc]);
const [uc, ua, ub] = unrotated(1n, 2n, 3n);
if (uc !== 3n || ua !== 1n || ub !== 2n) throw new Error("unrot " + [uc, ua, ub]);
const [d0, d1, d2, d3] = doubled(4n, 5n);
if (d0 !== 4n || d1 !== 5n || d2 !== 4n || d3 !== 5n) throw new Error("dup2");
const [t0, t1, t2] = tucked(8n, 9n);
if (t0 !== 9n || t1 !== 8n || t2 !== 9n) throw new Error("tuck " + [t0, t1, t2]);
const [x, y, z] = dipped(10n, 20n, 30n);
if (x !== 11n || y !== 20n || z !== 30n) throw new Error("dip2 " + [x, y, z]);
const [k0, k1] = kept(5n);
if (k0 !== 6n || k1 !== 5n) throw new Error("keep " + [k0, k1]);
const [b0, b1] = both(5);
if (b0 !== 10 || b1 !== 8) throw new Error("bi " + [b0, b1]);
const [e0, e1] = each(4, 5);
if (e0 !== 5 || e1 !== 6) throw new Error("bia " + [e0, e1]);
const [s0, s1] = spread(3n, 4n);
if (s0 !== 4n || s1 !== 8n) throw new Error("bis " + [s0, s1]);
const [h0, h1, h2] = three(3n);
if (h0 !== 4n || h1 !== 6n || h2 !== 6n) throw new Error("tri " + [h0, h1, h2]);
const [p, q] = applyBi(5, (n) => n * 2, (n) => n + 3);
if (p !== 10 || q !== 8) throw new Error("dynamic bi " + [p, q]);
const [held, saved] = hold(5n, (n) => n + 1n);
if (held !== 6n || saved !== 5n) throw new Error("dynamic keep " + [held, saved]);
if (added(5) !== 6) throw new Error("cons add " + added(5));
const [p0, p1] = pushed(5);
if (p0 !== 5 || p1 !== 1) throw new Error("cons push " + [p0, p1]);
if (summed(3, 5) !== 8) throw new Error("cons sum " + summed(3, 5));
if (wrapped(5) !== 5) throw new Error("cons wrap " + wrapped(5));
const f = closed(5, (n) => n + 1);
if (f() !== 6) throw new Error("cons fun " + f());
const g = closed2(5, (a, b) => a * 10 + b);
if (g(3) !== 35) throw new Error("cons fun2 " + g(3));
if (applied(5, (n) => n + 1) !== 6) throw new Error("applied " + applied(5, (n) => n + 1));
if (applied2(3, 5, (a, b) => a * 10 + b) !== 35) throw new Error("applied2");
if (choose(1, 2, true) !== 1) throw new Error("choose true " + choose(1, 2, true));
if (choose(1, 2, false) !== 2) throw new Error("choose false " + choose(1, 2, false));
"#,
        );
    }

    #[test]
    fn javascript_runs_the_maybe_example() {
        let source = "; Maybe a = Nothing | Just a\n\n: fromMaybe ( a (Maybe a) -- a )\n  (Nothing ..) ->\n  (Just ..) -> nip\n\n: mapMaybe ( (Maybe a) (a -- b) -- (Maybe b) )\n  (Nothing ..) q -> q drop Nothing\n  (Just x) q -> x q call Just\n";
        let module = parse(source, ParseMode::Source).unwrap();
        let code = javascript(&module).unwrap_or_else(|error| panic!("{}", error.message));
        let dir = std::env::temp_dir().join(format!("plylang-maybe-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let path = dir.join("mod.mjs");
        fs::write(
            &path,
            format!(
                "{code}\n{}",
                r#"
const double = (n) => n + n;
if (fromMaybe(1n, Nothing) !== 1n) throw new Error("from nothing");
if (fromMaybe(1n, Just(2n)) !== 2n) throw new Error("from just");
if (mapMaybe(Nothing, double).$$tag !== "Nothing") throw new Error("map nothing");
const mapped = mapMaybe(Just(21n), double);
if (mapped.$$tag !== "Just" || mapped.value !== 42n) throw new Error("map just " + mapped.value);
"#
            ),
        )
        .unwrap();
        let output = Command::new("node").arg(&path).output().unwrap();
        assert!(
            output.status.success(),
            "js:\n{code}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }

    #[test]
    fn javascript_runs_a_type_test() {
        let code = js(&checks(
            r#"
; Option a = None | Some a

: take ( (Option (Array Num)) -- (Array Num) )
  (Some (Array Num) items) -> items
  (None ..) -> < >
"#,
        ));
        assert!(
            !code.contains("isArray") && !code.contains("isNum") && !code.contains("everyArray"),
            "{code}"
        );
        let code = js(&checks(
            r#"
; Option a = None | Some a

: normalized ( (Option a) -- (Array Num) )
  (Some (Array Num) items) -> items
  (Some (Array (Array Num)) _) -> < >
  _ -> drop < >
"#,
        ));
        assert!(
            code.contains("isArray(v0.value)")
                && code.contains("everyArray(v0.value, isNum)")
                && code.contains("everyArray(e0, isNum)")
                && !code.contains(".every")
                && !code.contains("typeof"),
            "{code}"
        );
        run(
            &checks(
                r#"
; Option a = None | Some a

: normalized ( (Option a) -- (Array Num) )
  (Some (Array Num) items) -> items
  (Some (Array Str) _) -> < 1 >
  _ -> drop < 2 >

: kind ( (Option a) -- Num )
  (Some (Bool) _) -> 1
  (Some (Int) _) -> 2
  (Some (Str) _) -> 3
  (Some (Num) _) -> 4
  (Some (Array (Array Num)) _) -> 5
  _ -> drop 0
"#,
            ),
            &format!(
                "{CHECK_JS}{}",
                r#"
const nums = normalized(Some([1, 2]));
if (nums.length !== 2 || nums[0] !== 1 || nums[1] !== 2) throw new Error("nums " + nums);
if (normalized(Some([])).length !== 0) throw new Error("empty");
const strs = normalized(Some(["a"]));
if (strs.length !== 1 || strs[0] !== 1) throw new Error("strs " + strs);
const mixed = normalized(Some([1, "a"]));
if (mixed.length !== 1 || mixed[0] !== 2) throw new Error("mixed " + mixed);
const none = normalized(None);
if (none.length !== 1 || none[0] !== 2) throw new Error("none " + none);
const other = normalized(Some(true));
if (other.length !== 1 || other[0] !== 2) throw new Error("other " + other);
const big = normalized(Some([1n]));
if (big.length !== 1 || big[0] !== 2) throw new Error("bigint elem " + big);
if (kind(Some(true)) !== 1) throw new Error("bool");
if (kind(Some(false)) !== 1) throw new Error("bool false");
if (kind(Some(1n)) !== 2) throw new Error("int");
if (kind(Some("a")) !== 3) throw new Error("str");
if (kind(Some(1)) !== 4) throw new Error("num");
if (kind(Some(NaN)) !== 4) throw new Error("nan");
if (kind(Some([[1, 2]])) !== 5) throw new Error("grid");
if (kind(Some([["a"]])) !== 0) throw new Error("grid str");
if (kind(Some([1, 2])) !== 0) throw new Error("flat");
if (kind(None) !== 0) throw new Error("kind none");
"#
            ),
        );
    }

    #[test]
    fn javascript_tests_a_host_shape() {
        let unit = js(": both ( Unit Bool -- Bool )\n  unit true -> true\n  unit false -> false\n");
        assert!(unit.contains("=== undefined"), "{unit}");
        assert!(!unit.contains(".tag"), "{unit}");
        run(
            &checks(
                r#"
: held ( a. a -- a )
  Num ->
  x -> x

: kind ( a. a -- Num )
  Num -> drop 1
  Int -> drop 2
  Str -> drop 3
  Bool -> drop 4
  Array -> drop 5
  Unit -> drop 6
  _ -> drop 0

: nums ( a. a -- Num )
  (Array Num) -> drop 1
  _ -> drop 0
"#,
            ),
            &format!(
                "{CHECK_JS}{}",
                r#"
if (held(1) !== 1) throw new Error("held num");
if (held("hi") !== "hi") throw new Error("held str");
if (kind(1) !== 1) throw new Error("num");
if (kind(1n) !== 2) throw new Error("int");
if (kind("a") !== 3) throw new Error("str");
if (kind(true) !== 4) throw new Error("bool");
if (kind(false) !== 4) throw new Error("bool false");
if (kind([1, "a"]) !== 5) throw new Error("array");
if (kind(undefined) !== 6) throw new Error("unit");
if (kind(null) !== 0) throw new Error("null");
if (nums([1, 2]) !== 1) throw new Error("nums");
if (nums([1, "a"]) !== 0) throw new Error("mixed");
if (nums("a") !== 0) throw new Error("not array");
"#
            ),
        );
    }

    #[test]
    fn javascript_runs_a_spilled_type_test() {
        let concrete = js(&checks(
            r#"
; Option a = None | Some a
; Age == Age Num

: take ( (Option Num) -- Num )
  (Some (Num) ..) ->
  (None ..) -> 0

: years ( Age -- Num )
  (Age (Num) ..) ->
"#,
        ));
        assert!(
            !concrete.contains("isNum") && !concrete.contains("everyArray"),
            "{concrete}"
        );
        run(
            &checks(
                r#"
; Option a = None | Some a
; Pair a b = Pair frs : a, snd : b
; Age == Age Num

: amount ( (Option a) -- Num )
  (Some (Num) ..) ->
  _ -> drop 0

: items ( (Option a) -- (Array Num) )
  (Some (Array Num) ..) ->
  _ -> drop < 0 >

: halves ( a b. (Pair a b) -- Num Str )
  (Pair (Num) .. (Str) ..) ->
  _ -> drop 0 ""

: take ( (Option Num) -- Num )
  (Some (Num) ..) ->
  (None ..) -> 0

: years ( Age -- Num )
  (Age (Num) ..) ->
"#,
            ),
            &format!(
                "{CHECK_JS}{}",
                r#"
if (amount(Some(1)) !== 1) throw new Error("one");
if (amount(Some("a")) !== 0) throw new Error("str");
if (amount(None) !== 0) throw new Error("none");
if (!Number.isNaN(amount(Some(NaN)))) throw new Error("nan");
const empty = items(Some([]));
if (empty.length !== 0) throw new Error("empty " + empty);
const nums = items(Some([1, 2]));
if (nums.length !== 2 || nums[0] !== 1 || nums[1] !== 2) throw new Error("nums " + nums);
const other = items(Some(["a"]));
if (other.length !== 1 || other[0] !== 0) throw new Error("other " + other);
const mixed = items(Some([1, "a"]));
if (mixed.length !== 1 || mixed[0] !== 0) throw new Error("mixed " + mixed);
if (items(None).length !== 1 || items(None)[0] !== 0) throw new Error("items none");
const both = halves(Pair(1, "a"));
if (both[0] !== 1 || both[1] !== "a") throw new Error("both " + both);
const bad = halves(Pair("a", 1));
if (bad[0] !== 0 || bad[1] !== "") throw new Error("bad " + bad);
if (take(Some(4)) !== 4) throw new Error("take");
if (take(None) !== 0) throw new Error("take none");
if (years(36) !== 36) throw new Error("years");
"#
            ),
        );
    }

    #[test]
    fn javascript_leaves_a_wild_slot() {
        run(
            &checks(
                r#"
: kept ( a. a -- a )
  Num ->
  _ ->
: tag ( a. a -- Num )
  Num -> drop 1
  _ -> drop 0
"#,
            ),
            &format!(
                "{CHECK_JS}{}",
                r#"
if (kept(1) !== 1) throw new Error("num");
if (kept("hi") !== "hi") throw new Error("str");
if (tag(1) !== 1) throw new Error("tag num");
if (tag("hi") !== 0) throw new Error("tag str");
if (tag(null) !== 0) throw new Error("tag null");
"#
            ),
        );
    }

    #[test]
    fn javascript_calls_a_buffer_check() {
        let code = js(&checks(
            r#"
; foreign Buffer
: foreign isBuffer ( b. b -- Bool )
: foreign sizeBuffer ( Buffer -- Num )
# Nullary Buffer
  checkNullary = isBuffer

: bytes ( b. b -- Num )
  Buffer -> sizeBuffer
  _ -> drop 0
"#,
        ));
        assert!(code.contains("isBuffer("), "{code}");
        assert!(!code.contains("typeof"), "{code}");
    }

    #[test]
    fn javascript_calls_a_binary_check() {
        let code = js(&checks(
            r#"
; foreign Map k a
: foreign isMap ( b. b -- Bool )
: foreign keyMap ( k a. (Map k a) (k -- Bool) -- Bool )
: foreign valMap ( k a. (Map k a) (a -- Bool) -- Bool )
# Binary Map
  checkBinary = isMap
  checkBinary_1 = keyMap
  checkBinary_2 = valMap

: picked ( b. b -- Num )
  (Map Str Num) -> drop 1
  _ -> drop 0
"#,
        ));
        assert!(
            code.contains("isMap(")
                && code.contains("keyMap(")
                && code.contains("valMap(")
                && code.contains("isStr")
                && code.contains("isNum")
                && !code.contains(".every")
                && !code.contains("typeof"),
            "{code}"
        );
    }

    #[test]
    fn javascript_runs_based_literals() {
        run(
            r#"
: bin ( -- Num )
  0b1010

: oct ( -- Num )
  0o10

: hex ( -- Num )
  0xFF

: grouped ( -- Num )
  1_000

: frac ( -- Num )
  1.5_0

: exp ( -- Num )
  1e1_2

: bits ( -- Int )
  0b1010n

: wide ( -- Int )
  -0x10n

: mask ( -- Int )
  0xFF_FFn

: seen ( Num -- Num )
  0b1010 -> 1
  0x10 -> 2
  _ -> drop 0

: seenInt ( Int -- Int )
  0o10n -> 1n
  _ -> drop 0n
"#,
            r#"
if (bin() !== 10) throw new Error("bin");
if (oct() !== 8) throw new Error("oct");
if (hex() !== 255) throw new Error("hex");
if (grouped() !== 1000) throw new Error("grouped");
if (frac() !== 1.5) throw new Error("frac");
if (exp() !== 1e12) throw new Error("exp");
if (bits() !== 10n) throw new Error("bits");
if (wide() !== -16n) throw new Error("wide");
if (mask() !== 65535n) throw new Error("mask");
if (seen(10) !== 1) throw new Error("seen bin");
if (seen(16) !== 2) throw new Error("seen hex");
if (seen(3) !== 0) throw new Error("seen other");
if (seenInt(8n) !== 1n) throw new Error("seen int");
if (seenInt(9n) !== 0n) throw new Error("seen int other");
"#,
        );
    }

    #[test]
    fn javascript_runs_a_three_arm_match() {
        run(
            r#"
; Color = Red | Green | Blue

: code ( Color -- Int )
  (Red ..) -> 1n
  (Green ..) -> 2n
  (Blue ..) -> 3n
"#,
            r#"
if (code(Red) !== 1n) throw new Error("red");
if (code(Green) !== 2n) throw new Error("green");
if (code(Blue) !== 3n) throw new Error("blue");
"#,
        );
    }

    #[test]
    fn class_method_calls_the_instance_word() {
        let body = r#"
: foreign ieq ( Int Int -- Bool )
: foreign ineg ( Int -- Int )
: foreign idiv ( Int Int -- Int )

; Maybe a = Nothing | Just a

& Eq a
  eq ( a a -- Bool )

: eqInt ( Int Int -- Bool )
  ieq

# Eq Int
  eq = eqInt

: use ( Int Int -- Bool )
  eq

: same ( a. Eq a => a a -- Bool )
  eq

: useSame ( Int Int -- Bool )
  same

& Functor f
  map ( a b. (f a) (a -- b) -- (f b) )

: mapMaybe ( a b. (Maybe a) (a -- b) -- (Maybe b) )
  (Nothing ..) q -> q drop Nothing
  (Just x) q -> x q call Just

# Functor Maybe
  map = mapMaybe

: negate ( (Maybe Int) -- (Maybe Int) )
  [ ineg ] map

: divInt ( Int Int -- (Maybe Int) )
  dup 0n ieq [ drop drop Nothing ] [ idiv Just ] if
"#;
        let code = js(body);
        assert!(code.contains("eqInt("), "{code}");
        assert!(!code.contains("function eq("), "{code}");
        assert!(code.contains(".eq"), "{code}");
        assert!(code.contains("eq: eqInt"), "{code}");
        assert!(code.contains("mapMaybe("), "{code}");
        assert!(!code.contains("function map("), "{code}");
        run(
            body,
            r#"
function ieq(a, b) { return a === b; }
function ineg(a) { return -a; }
function idiv(a, b) { return a / b; }
if (use(1n, 1n) !== true) throw new Error("eq");
if (use(1n, 2n) !== false) throw new Error("neq");
if (useSame(1n, 1n) !== true) throw new Error("same");
const negated = negate(Just(3n));
if (negated.$$tag !== "Just" || negated.value !== -3n) throw new Error("map");
if (negate(Nothing).$$tag !== "Nothing") throw new Error("map nothing");
const quotient = divInt(6n, 2n);
if (quotient.$$tag !== "Just" || quotient.value !== 3n) throw new Error("div");
if (divInt(1n, 0n).$$tag !== "Nothing") throw new Error("div0");
"#,
        );
    }

    #[test]
    fn maybe_equality_closes_over_the_inner_dictionary() {
        let body = r#"
: foreign ieq ( Int Int -- Bool )

; Maybe a = Nothing | Just a

& Eq a
  eq ( a a -- Bool )

: eqInt ( Int Int -- Bool )
  ieq

# Eq Int
  eq = eqInt

: eqMaybe ( a. Eq a => (Maybe a) (Maybe a) -- Bool )
  (Nothing ..) (Nothing ..) -> true
  (Just _) (Nothing ..) -> false
  (Nothing ..) (Just _) -> false
  (Just x) (Just y) -> x y eq

# Eq (Maybe a)
  eq = eqMaybe

: same ( a. Eq a => a a -- Bool )
  eq

: useEq ( (Maybe Int) (Maybe Int) -- Bool )
  eq

: useSame ( (Maybe Int) (Maybe Int) -- Bool )
  same
"#;
        let code = js(body);
        assert!(code.contains("eqMaybe("), "{code}");
        assert!(code.contains("eq: eqInt"), "{code}");
        assert!(code.contains("=>"), "{code}");
        run(
            body,
            r#"
function ieq(a, b) { return a === b; }
const yes = Just(1n);
const no = Just(2n);
if (useEq(yes, yes) !== true) throw new Error("jj");
if (useEq(yes, no) !== false) throw new Error("jne");
if (useEq(Nothing, Nothing) !== true) throw new Error("nn");
if (useEq(Nothing, yes) !== false) throw new Error("nj");
if (useEq(yes, Nothing) !== false) throw new Error("jn");
if (useSame(yes, no) !== false) throw new Error("same");
if (useSame(Nothing, Nothing) !== true) throw new Error("same nn");
"#,
        );
    }

    #[test]
    fn a_superclass_dictionary_carries_the_parent() {
        let body = r#"
: foreign ieq ( Int Int -- Bool )

& Eq a
  eq ( a a -- Bool )

& Eq a => Ord a
  compare ( a a -- Bool )

: eqInt ( Int Int -- Bool )
  ieq

: cmpInt ( Int Int -- Bool )
  drop drop true

# Eq Int
  eq = eqInt

# Ord Int
  compare = cmpInt

: both ( Ord a => a a -- Bool )
  eq

: use ( Int Int -- Bool )
  eq

: useBoth ( Int Int -- Bool )
  both
"#;
        let code = js(body);
        assert!(code.contains("eqInt("), "{code}");
        assert!(code.contains("Eq:"), "{code}");
        assert!(code.contains(".eq"), "{code}");
        run(
            body,
            r#"
function ieq(a, b) { return a === b; }
if (use(1n, 1n) !== true) throw new Error("eq");
if (use(1n, 2n) !== false) throw new Error("neq");
if (useBoth(1n, 1n) !== true) throw new Error("both");
if (useBoth(1n, 2n) !== false) throw new Error("both neq");
"#,
        );
    }

    #[test]
    fn a_concrete_dictionary_is_shared_at_module_scope() {
        let body = r#"
: foreign ieq ( Int Int -- Bool )

& Eq a
  eq ( a a -- Bool )

: eqInt ( Int Int -- Bool )
  ieq

# Eq Int
  eq = eqInt

: same ( a. Eq a => a a -- Bool )
  eq

: once ( Int Int -- Bool )
  same

: twice ( Int Int Int Int -- Bool Bool )
  [ same ] dip2 same

: branch ( Int Int Bool -- Bool )
  [ same ] [ same ] if

: later ( Int Int -- ( -- Bool ) )
  [ same ] cons cons

: open ( a. Eq a => a a -- Bool )
  same

; Maybe a = Nothing | Just a

: eqMaybe ( a. Eq a => (Maybe a) (Maybe a) -- Bool )
  (Nothing ..) (Nothing ..) -> true
  (Just _) (Nothing ..) -> false
  (Nothing ..) (Just _) -> false
  (Just x) (Just y) -> x y eq

# Eq (Maybe a)
  eq = eqMaybe

: useOpen ( a. Eq a => (Maybe a) (Maybe a) -- Bool )
  same

: useInt ( (Maybe Int) (Maybe Int) -- Bool )
  same
"#;
        let code = js(body);
        assert_eq!(code.matches("({ eq: eqInt })").count(), 1, "{code}");
        let head = code
            .split("export function")
            .next()
            .unwrap_or(code.as_str());
        assert!(head.contains("({ eq: eqInt })"), "{code}");
        assert!(head.contains("eqMaybe("), "{code}");
        let body_of = |name: &str| -> String {
            let marker = format!("function {name}");
            let rest = code
                .split(&marker)
                .nth(1)
                .unwrap_or_else(|| panic!("missing {name}\n{code}"));
            rest.split("\nexport function ").next().unwrap().to_string()
        };
        let dict_at = |text: &str, at: usize| -> String {
            let rest = &text[at + "same(".len()..];
            let end = rest
                .find(|ch: char| ch == ',' || ch == ')')
                .unwrap_or_else(|| panic!("same call\n{text}"));
            rest[..end].to_string()
        };
        let same_dicts = |name: &str| -> Vec<String> {
            let text = body_of(name);
            text.match_indices("same(")
                .map(|(at, _)| dict_at(&text, at))
                .collect()
        };
        let shared = same_dicts("once");
        assert_eq!(shared.len(), 1, "{code}");
        let shared = &shared[0];
        for name in ["twice", "branch", "later"] {
            let dicts = same_dicts(name);
            assert!(!dicts.is_empty(), "{name}\n{code}");
            assert!(
                dicts.iter().all(|dict| dict == shared),
                "{name} {dicts:?}\n{code}"
            );
        }
        for name in ["once", "twice", "branch", "later", "useInt"] {
            assert!(
                !body_of(name).contains("({"),
                "{name} rebuilt a dictionary\n{code}"
            );
        }
        let open = body_of("open");
        assert!(!open.contains("({"), "{open}");
        assert_ne!(
            dict_at(&open, open.find("same(").expect("open same")),
            *shared
        );
        let use_open = body_of("useOpen");
        assert!(use_open.contains("({"), "{use_open}");
        assert!(use_open.contains("eqMaybe("), "{use_open}");
        assert!(!use_open.contains("eqInt"), "{use_open}");
        let maybe = &same_dicts("useInt")[0];
        assert_ne!(maybe, shared);
        assert!(head.contains(&format!("eqMaybe({shared},")), "{code}");
        let lowered = to_anf(&module(body)).expect("anf");
        let names = crate::anf::referenced_words(&lowered);
        assert!(names.iter().any(|name| name == "eqInt"), "{names:?}");
        assert!(names.iter().any(|name| name == "eqMaybe"), "{names:?}");
        run(
            body,
            r#"
function ieq(a, b) { return a === b; }
if (once(1n, 1n) !== true) throw new Error("once");
if (once(1n, 2n) !== false) throw new Error("once ne");
const pair = twice(1n, 1n, 2n, 3n);
if (pair[0] !== true || pair[1] !== false) throw new Error("twice " + pair);
if (branch(1n, 1n, true) !== true) throw new Error("branch yes");
if (branch(1n, 2n, false) !== false) throw new Error("branch no");
if (later(4n, 4n)() !== true) throw new Error("later");
if (open({ eq: ieq }, 1n, 2n) !== false) throw new Error("open");
if (useOpen({ eq: ieq }, Nothing, Nothing) !== true) throw new Error("open nothing");
if (useOpen({ eq: ieq }, Just(1n), Just(1n)) !== true) throw new Error("open just");
if (useOpen({ eq: ieq }, Just(1n), Just(2n)) !== false) throw new Error("open ne");
if (useOpen({ eq: ieq }, Nothing, Just(1n)) !== false) throw new Error("open mixed");
if (useInt(Just(1n), Just(1n)) !== true) throw new Error("useInt");
if (useInt(Nothing, Nothing) !== true) throw new Error("useInt nothing");
if (useInt(Just(1n), Nothing) !== false) throw new Error("useInt mixed");
"#,
        );
    }

    #[test]
    fn result_type_picks_empty_and_pure() {
        let body = r#"
: foreign scat ( Str Str -- Str )
: foreign iadd ( Int Int -- Int )

& Neutral a
  empty ( -- a )

& Appendable a
  append ( a a -- a )

& Liftable f
  pure ( a -- (f a) )

& Chainable m
  bind ( (m a) (a -- (m b)) -- (m b) )

: emptyString ( -- Str )
  ""

: appendString ( Str Str -- Str )
  scat

# Neutral Str
  empty = emptyString

# Appendable Str
  append = appendString

: blank ( -- Str )
  empty

: beside ( Str -- Str )
  empty swap append

; Maybe a = Nothing | Just a

: pureMaybe ( a -- (Maybe a) )
  Just

: bindMaybe ( (Maybe a) (a -- (Maybe b)) -- (Maybe b) )
  (Nothing ..) _ -> drop Nothing
  (Just x) f -> x f call

# Liftable Maybe
  pure = pureMaybe

# Chainable Maybe
  bind = bindMaybe

: wrapped ( Int -- (Maybe Int) )
  pure

: chainInc ( (Maybe Int) -- (Maybe Int) )
  [ 1n iadd pure ] bind
"#;
        let code = js(body);
        assert!(code.contains("emptyString("), "{code}");
        assert!(code.contains("pureMaybe("), "{code}");
        assert!(code.contains("bindMaybe("), "{code}");
        run(
            body,
            r#"
function scat(a, b) { return a + b; }
function iadd(a, b) { return a + b; }
if (blank() !== "") throw new Error("blank");
if (beside("a") !== "a") throw new Error("beside");
const one = wrapped(1n);
if (one.$$tag !== "Just" || one.value !== 1n) throw new Error("pure");
const inc = chainInc(Just(2n));
if (inc.$$tag !== "Just" || inc.value !== 3n) throw new Error("chain");
if (chainInc(Nothing).$$tag !== "Nothing") throw new Error("chain nothing");
"#,
        );
    }

    #[test]
    fn a_product_field_is_property_access() {
        assert_eq!(
            js("; Person = Person name : Str, age : Num\n\n: nameOf ( Person -- Str )\n  name>>"),
            "export const Person = (v0, v1) => ({ $$tag: \"Person\", name: v0, age: v1 });\n\nexport function nameOf(v0) {\n  const v1 = v0.name;\n  return v1;\n}\n"
        );
    }

    #[test]
    fn named_constructor_field_is_a_property() {
        assert_eq!(
            js("; Entry = Entry id : Num, at : Num\n\n: get ( Entry -- Num )\n  at>>\n"),
            "export const Entry = (v0, v1) => ({ $$tag: \"Entry\", id: v0, at: v1 });\n\nexport function get(v0) {\n  const v1 = v0.at;\n  return v1;\n}\n"
        );
        run(
            r#"
: foreign nadd ( Num Num -- Num )

; Entry = Entry id : Num, at : Num

: shift ( Entry -- Entry )
  dup at>> 1 nadd >>at
"#,
            r#"
function nadd(a, b) { return a + b; }
const first = Entry(1, 10);
const next = shift(first);
if (first.at !== 10 || first.id !== 1) throw new Error("old " + JSON.stringify(first));
if (next.at !== 11 || next.id !== 1 || next.$$tag !== "Entry") throw new Error("next " + JSON.stringify(next));
"#,
        );
        let tagged = js(
            "; Entry = Entry tag : Num, at : Num | Nope\n\n: read ( Entry -- Num )\n  (Entry n _) -> n\n  (Nope ..) -> 0\n",
        );
        assert!(tagged.contains("$$tag: \"Entry\""), "{tagged}");
        assert!(tagged.contains("tag: v0"), "{tagged}");
        assert!(tagged.contains(".$$tag === \"Entry\""), "{tagged}");
        assert!(tagged.contains(".tag"), "{tagged}");
        // `$tag:` is a substring of `$$tag:`. The old rename was a space or a dot before one `$`.
        assert!(!tagged.contains(" $tag:"), "{tagged}");
        assert!(!tagged.contains(".$tag"), "{tagged}");
        run(
            r#"
; Entry = Entry tag : Num, at : Num | Nope

: kind ( Entry -- Int )
  (Entry _ _) -> 0n
  (Nope ..) -> 1n

: read ( Entry -- Num )
  (Entry n _) -> n
  (Nope ..) -> 0
"#,
            r#"
const row = Entry(7, 10);
if (row.$$tag !== "Entry" || row.tag !== 7 || row.at !== 10) throw new Error("stored " + JSON.stringify(row));
if (kind(row) !== 0n) throw new Error("kind " + kind(row));
if (kind(Nope) !== 1n) throw new Error("nope");
if (read(row) !== 7) throw new Error("read");
"#,
        );
        run(
            r#"
; Row = Row tag : Num, at : Num

: read ( Row -- Num )
  tag>>

: move ( Row Num -- Row )
  >>tag
"#,
            r#"
const row = Row(7, 10);
if (row.$$tag !== "Row" || row.tag !== 7 || row.at !== 10) throw new Error("stored " + JSON.stringify(row));
if (read(row) !== 7) throw new Error("read");
const next = move(row, 8);
if (row.tag !== 7 || next.tag !== 8 || next.$$tag !== "Row" || next.at !== 10) throw new Error("moved " + JSON.stringify(next));
"#,
        );
    }

    #[test]
    fn a_bare_constructor_keeps_and_updates_its_value() {
        let source = "\
; Response = Sent status : Num, body : Str | Redirect status : Num, location : Str

: emptied ( Response -- Response )
  Sent -> \"\" >>body
  Redirect ->

: bodyOf ( Response -- Str )
  Sent -> body>>
  Redirect -> location>>

: spill ( Response -- Num Str )
  (Sent ..) ->
  (Redirect ..) ->
";
        let code = js(source);
        assert!(code.contains(".$$tag === \"Sent\""), "{code}");
        assert!(code.contains("body:"), "{code}");
        run(
            source,
            r#"
const sent = Sent(200, "hello");
const cleared = emptied(sent);
if (sent.body !== "hello") throw new Error("old " + JSON.stringify(sent));
if (cleared.$$tag !== "Sent" || cleared.body !== "" || cleared.status !== 200) {
  throw new Error("cleared " + JSON.stringify(cleared));
}
if (bodyOf(sent) !== "hello") throw new Error("body");
const redirect = Redirect(301, "/away");
if (emptied(redirect) !== redirect && JSON.stringify(emptied(redirect)) !== JSON.stringify(redirect)) {
  throw new Error("redirect " + JSON.stringify(emptied(redirect)));
}
const spilled = spill(sent);
if (spilled[0] !== 200 || spilled[1] !== "hello") throw new Error("spill " + JSON.stringify(spilled));
"#,
        );
    }

    #[test]
    fn javascript_reads_product_fields() {
        run(
            r#"
; Person = Person name : Str, age : Int

: foreign person ( -- Person )

: nameOf ( Person -- Str )
  name>>

: ageOf ( Person -- Int )
  age>>

: keepName ( Person -- Person Str )
  dup name>>

: quoted ( Person -- Str )
  [ name>> ] call

: personName ( -- Str )
  person name>>
"#,
            r#"
function person() { return { $$tag: "Person", name: "Ada", age: 36n }; }
const value = { $$tag: "Person", name: "Ada", age: 36n };
if (nameOf(value) !== "Ada") throw new Error("name");
if (ageOf(value) !== 36n) throw new Error("age");
const both = keepName(value);
if (both[0].name !== "Ada" || both[1] !== "Ada") throw new Error("dup");
if (quoted(value) !== "Ada") throw new Error("quote");
if (personName() !== "Ada") throw new Error("foreign");
"#,
        );
    }

    #[test]
    fn javascript_runs_a_local_captured_by_a_quotation() {
        run(
            r#"
: foreign nadd ( Num Num -- Num )
: foreign amap ( (Array a) (a -- b) -- (Array b) )

: addToAll ( Num (Array Num) -- (Array Num) )
  n xs ->
    xs [ n nadd ] amap

: curry ( a b c. a (a b -- c) -- (b -- c) )
  x q ->
    [ x swap q call ]

: addOne ( Num -- Num )
  1 [ nadd ] curry call
"#,
            r#"
function nadd(a, b) { return a + b; }
function amap(arr, fn) { return arr.map(fn); }
const summed = addToAll(10, [1, 2, 3]);
if (summed.join(",") !== "11,12,13") throw new Error("addToAll " + summed);

const addTwo = curry(2, (x, y) => x + y);
if (addTwo(3) !== 5) throw new Error("curry " + addTwo(3));
if (addOne(4) !== 5) throw new Error("addOne");
"#,
        );
    }

    #[test]
    fn call_runs_a_quotation_returned_by_call() {
        run(
            r#"
: applyTo ( a b. ( -- a ) ( -- (a -- b) ) -- b )
  act getF ->
    act call getF call call

: later ( a b. ( -- a ) ( -- (a -- b) ) -- ( -- b ) )
  act getF ->
    [ act call getF call call ]
"#,
            r#"
const result = applyTo(() => 1, () => (n) => n + 1);
if (result !== 2) throw new Error("applyTo " + result);
const suspended = later(() => 1, () => (n) => n + 1);
if (suspended() !== 2) throw new Error("later " + suspended());
"#,
        );
    }

    #[test]
    fn reserved_name_is_exported_as_the_ply_word() {
        assert_eq!(
            js(": new ( Num -- Num )\n  dup drop"),
            "\
function ply_new(v0) {
  return v0;
}
export { ply_new as new };
"
        );
    }

    #[test]
    fn call_runs_each_step_of_a_curried_quotation() {
        run(
            r#"
: foreign nadd ( Num Num -- Num )

: curry ( a b c d. (a b c -- d) -- (a -- (b -- (c -- d))) )
  f ->
    [ a -> [ b -> [ c -> a b c f call ] ] ]

: use ( -- Num )
  3 2 1 [ nadd nadd ] curry call call call
"#,
            r#"
function nadd(a, b) { return a + b; }
if (use() !== 6) throw new Error("curry " + use());
"#,
        );
    }

    #[test]
    fn call_uses_function_arity_without_a_binder() {
        js(r#"
: foreign nadd ( Num Num -- Num )
: run ( Num (Num -- Num) -- Num )
  [ call ] call
: use ( -- Num )
  2 [ 3 nadd ] run
"#);
    }

    #[test]
    fn call_runs_a_function_bound_in_the_quotation() {
        run(
            r#"
: foreign nadd ( Num Num -- Num )
: foreign reduce ( a b. (Array a) b (b a -- b) -- b )
: foreign push ( (Array a) a -- (Array a) )

: run ( Num (Num -- Num) -- Num )
  [ call ] call

: applyArray ( a b. (Array a) (Array (a -- b)) -- (Array b) )
  xs fs ->
    fs <> [ acc f -> xs acc [ ys x -> ys x f call push ] reduce ] reduce

: use ( -- Num )
  2 [ 3 nadd ] run

: both ( -- (Array Num) )
  < 1 2 > < [ 10 nadd ] [ 20 nadd ] > applyArray
"#,
            r#"
function nadd(a, b) { return a + b; }
function reduce(arr, acc, fn) {
  for (const x of arr) acc = fn(acc, x);
  return acc;
}
function push(arr, x) { return arr.concat([x]); }
if (use() !== 5) throw new Error("run " + use());
const got = both().join(",");
if (got !== "11,12,21,22") throw new Error("apply " + got);
"#,
        );
    }

    #[test]
    fn call_runs_a_function_read_from_a_field() {
        run(
            r#"
; Task = Task (Num -- Num)

: runTask ( Task Num -- Num )
  (Task go) n -> n go call

: later ( Task Num -- ( -- Num ) )
  (Task go) n -> n go [ call ] cons cons
"#,
            r#"
const task = Task((n) => n + 1);
if (runTask(task, 3) !== 4) throw new Error("runTask");
if (later(task, 3)() !== 4) throw new Error("later");
"#,
        );
    }

    #[test]
    fn call_runs_a_function_synonym() {
        run(
            "\
- Task ( Num -- Num )

: run ( Num Task -- Num )
  call
",
            "\
const inc = (n) => n + 1;
if (run(3, inc) !== 4) throw new Error(\"run \" + run(3, inc));
",
        );
    }

    #[test]
    fn call_runs_a_quotation_returned_by_a_word() {
        assert_eq!(
            js(
                ": foreign print ( Str -- )\n\n: printer ( -- (Str --) )\n  [ print ]\n\n: say ( Str -- )\n  printer call\n"
            ),
            "\
export function printer() {
  const v1 = (v0) => {
    print(v0);
  };
  return v1;
}

export function say(v2) {
  const v3 = printer();
  v3(v2);
}
"
        );
    }

    #[test]
    fn io_foreign_stays_a_plain_call() {
        assert_eq!(
            js(": foreign read ( -- Str )\n\n: line ( -- Str )\n  read\n"),
            "export function line() {\n  const v0 = read();\n  return v0;\n}\n"
        );
    }

    #[test]
    fn javascript_reports_checker_errors() {
        assert_eq!(
            js_err(": bad ( Str -- Int )\n  dup drop"),
            "type mismatch: expected Int, found Str"
        );
        assert_eq!(
            js_err(": bad ( ..s -- ..s )\n  [ [ dup ] call ] drop"),
            "quotation arity is not known"
        );
    }

    #[test]
    fn javascript_runs_arrays_and_products() {
        run(
            r#"
: foreign nadd ( Num Num -- Num )
: foreign iadd ( Int Int -- Int )
: foreign amap ( (Array a) (a -- b) -- (Array b) )
: foreign push ( (Array a) a -- (Array a) )

: one ( -- Num )
  1

: two ( -- Num )
  2

: paired ( -- (Array Num) )
  < 1 dup >

: summed ( -- (Array Num) )
  < 1 2 nadd >

: bothWords ( -- (Array Num) )
  < one two >

: twin ( -- Num Num )
  4 5

: fromTwin ( -- (Array Num) )
  < twin >

: kept ( -- (Array Num) )
  < 1 9 drop 2 >

: repeat ( Num -- (Array Num) )
  n -> < n dup >

: hidden ( Num -- (Array Num) )
  drop < 4 dup >

: shift ( -- (Array Num) )
  < 1 2 3 > [ 1 nadd ] amap

: exact ( -- (Array Int) )
  < 1n 2n 3n > [ 1n iadd ] amap

: nums ( -- (Array Num) )
  < 1 2 >

: grow ( (Array Num) -- (Array Num) )
  3 push

; Person = Person name : Str, age : Num

: person ( -- Person )
  "Ada" 36 Person

: older ( Person -- Person )
  37 >>age

: bump ( Num Num -- Num Num )
  [ 1 nadd ] dip
"#,
            r#"
function nadd(a, b) { return a + b; }
function iadd(a, b) { return a + b; }
function amap(arr, fn) { return arr.map(fn); }
function push(arr, elt) { return [...arr, elt]; }
const shifted = shift();
if (shifted.join(",") !== "2,3,4") throw new Error("shift " + shifted);
const ints = exact();
if (ints[0] !== 2n || ints[2] !== 4n) throw new Error("exact");
const base = nums();
const grown = grow(base);
if (base.length !== 2 || grown.length !== 3 || grown[2] !== 3) throw new Error("push");
if (paired().join(",") !== "1,1") throw new Error("paired");
if (summed().join(",") !== "3") throw new Error("summed");
if (bothWords().join(",") !== "1,2") throw new Error("words");
if (fromTwin().join(",") !== "4,5") throw new Error("fromTwin");
if (kept().join(",") !== "1,2") throw new Error("kept");
if (repeat(5).join(",") !== "5,5") throw new Error("repeat");
if (hidden(9).join(",") !== "4,4") throw new Error("hidden");
const p = person();
const q = older(p);
if (p.age !== 36 || q.age !== 37 || q.name !== "Ada" || p.$$tag !== "Person") throw new Error("product");
const pair = bump(20, 5);
if (pair[0] !== 21 || pair[1] !== 5) throw new Error("dip " + pair);
"#,
        );
    }

    #[test]
    fn javascript_rejects_a_record() {
        let braces =
            parse(": bad ( -- Str )\n  { name: \"Ada\" }\n", ParseMode::Source).unwrap_err();
        assert_eq!(braces.message, "unexpected character");
        let plus = parse(": bad ( Int -- Int )\n  +city\n", ParseMode::Source).unwrap_err();
        assert_eq!(plus.message, "unexpected character");
    }

    #[test]
    fn at_is_an_ordinary_call() {
        let indexed =
            js(": foreign at ( (Array a) Num -- a )\n\n: second ( (Array Num) -- Num )\n  1 at\n");
        assert!(indexed.contains("at(v"));
        assert!(!indexed.contains("function at"));
        assert!(!indexed.contains("array index out of range"));
    }

    #[test]
    fn a_foreign_type_emits_nothing() {
        let code =
            js("; foreign Hub a\n; Box = Box\n\n: pass ( (Hub a) -- (Hub a) )\n  hub -> hub\n");
        assert_eq!(
            code,
            "export const Box = { $$tag: \"Box\" };\n\nexport function pass(v0) {\n  let v1;\n  v1 = v0;\n  return v1;\n}\n"
        );
        run(
            r#"
; foreign Box a

: foreign make ( a. a -- (Box a) )
: foreign open ( a. (Box a) -- a )

: round ( a. a -- a )
  make open
"#,
            r#"
function make(value) { return { value }; }
function open(box) { return box.value; }
if (round(7) !== 7) throw new Error("round");
"#,
        );
    }

    #[test]
    fn javascript_erases_a_newtype_and_expands_a_synonym() {
        let code = js("; Age == Age Num\n\n: older ( Age -- Age )\n  (Age ..) -> Age\n");
        assert!(code.contains("export const Age = (value) => value;"));
        assert!(!code.contains("tag: \"Age\""));
        run(
            r#"
: foreign nadd ( Num Num -- Num )

; Person = Person name : Str, age : Num
- Human Person

: olderPerson ( Human -- Human )
  37 >>age

; Age == Age Num

: olderAge ( Age -- Age )
  (Age ..) -> 1 nadd Age
"#,
            r#"
function nadd(a, b) { return a + b; }
const person = Person("Ada", 36);
const older = olderPerson(person);
if (person.age !== 36 || older.name !== "Ada" || older.age !== 37) throw new Error("synonym");
if (Age(36) !== 36) throw new Error("identity");
if (olderAge(36) !== 37) throw new Error("age");
"#,
        );
    }

    #[test]
    fn javascript_runs_clauses() {
        let code = js(
            ": foreign at ( (Array a) Num -- a )\n\n; Maybe a = Nothing | Just a\n\n: second ( (Maybe (Array Num)) -- Num )\n  (Nothing ..) -> 0\n  (Just xs) -> xs 0 at\n",
        );
        assert!(code.contains("at("), "{code}");
        assert!(!code.contains("function at"), "{code}");
        run(
            r#"
: foreign isub ( Int Int -- Int )
: foreign imul ( Int Int -- Int )
: foreign idiv ( Int Int -- Int )
: foreign iadd ( Int Int -- Int )
: foreign at ( (Array a) Num -- a )

; Maybe a = Nothing | Just a

: toString ( Bool -- Str )
  true -> "true"
  false -> "false"

: fact ( Int -- Int )
  0n -> 1n
  n -> n dup 1n isub fact imul

: mapMaybe ( a b. (Maybe a) (a -- b) -- (Maybe b) )
  (Nothing ..) q -> q drop Nothing
  (Just x) q -> x q call Just

: divInt ( Int Int -- (Maybe Int) )
  x 0n -> Nothing
  x y -> x y idiv Just

: fromMaybe ( a. a (Maybe a) -- a )
  x (Nothing ..) -> x
  x (Just y) -> y

: flatten ( a. (Maybe (Maybe a)) -- (Maybe a) )
  (Nothing ..) -> Nothing
  (Just (Nothing ..)) -> Nothing
  (Just (Just x)) -> x Just

: fromJust ( (Maybe Int) -- Int )
  (Nothing ..) -> 0n
  (Just ..) ->

: isJust ( a. (Maybe a) -- Bool )
  (Nothing ..) -> false
  (Just _) -> true

: swapped ( a b. a b -- b a )
  x y -> y x

: bump ( Int -- Int )
  0n -> 1n
  n -> [ n 1n iadd ] call

; Age == Age Num

: years ( Age -- Num )
  (Age n) -> n

: second ( (Maybe (Array Num)) -- Num )
  (Nothing ..) -> 0
  (Just xs) -> xs 0 at

: isEmpty ( (Array a) -- Bool )
  <> -> true
  _ -> drop false

: takeFive ( (Array Int) -- Int )
  < 0n 1n a b _ > -> a b imul
  _ -> drop 0n

: onlyJust ( (Array (Maybe Int)) -- Int )
  < (Just x) > -> x
  _ -> drop 0n

: nested ( (Array (Array Num)) -- Num )
  < < a > > -> a
  _ -> drop 0
"#,
            r#"
function isub(a, b) { return a - b; }
function imul(a, b) { return a * b; }
function idiv(a, b) { return a / b; }
function iadd(a, b) { return a + b; }
function at(arr, i) { return arr[i]; }
const double = (n) => n + n;
if (toString(true) !== "true" || toString(false) !== "false") throw new Error("bool");
if (fact(0n) !== 1n || fact(5n) !== 120n) throw new Error("fact " + fact(5n));
if (mapMaybe(Nothing, double).$$tag !== "Nothing") throw new Error("map nothing");
const mapped = mapMaybe(Just(21n), double);
if (mapped.$$tag !== "Just" || mapped.value !== 42n) throw new Error("map just");
if (divInt(4n, 0n).$$tag !== "Nothing") throw new Error("div zero");
const quarter = divInt(4n, 2n);
if (quarter.$$tag !== "Just" || quarter.value !== 2n) throw new Error("div");
if (fromMaybe(1n, Nothing) !== 1n) throw new Error("from nothing");
if (fromMaybe(1n, Just(2n)) !== 2n) throw new Error("from just");
if (flatten(Nothing).$$tag !== "Nothing") throw new Error("flat nothing");
if (flatten(Just(Nothing)).$$tag !== "Nothing") throw new Error("flat just nothing");
const flat = flatten(Just(Just(3n)));
if (flat.$$tag !== "Just" || flat.value !== 3n) throw new Error("flat just just");
if (fromJust(Nothing) !== 0n) throw new Error("fromJust nothing");
if (fromJust(Just(4n)) !== 4n) throw new Error("fromJust");
if (isJust(Nothing) !== false || isJust(Just(1n)) !== true) throw new Error("isJust");
const pair = swapped(1n, 2n);
if (pair[0] !== 2n || pair[1] !== 1n) throw new Error("swap");
if (bump(0n) !== 1n || bump(4n) !== 5n) throw new Error("bump");
if (years(41) !== 41) throw new Error("age");
if (second(Nothing) !== 0) throw new Error("second nothing");
if (second(Just([9, 8])) !== 9) throw new Error("second");
if (isEmpty([]) !== true || isEmpty([1]) !== false) throw new Error("empty");
if (takeFive([0n, 1n, 2n, 3n, 4n]) !== 6n) throw new Error("take five " + takeFive([0n, 1n, 2n, 3n, 4n]));
if (takeFive([1n, 2n, 3n, 4n, 5n]) !== 0n) throw new Error("take other");
if (takeFive([]) !== 0n) throw new Error("take empty");
if (takeFive([0n, 1n, 2n, 3n, 4n, 5n]) !== 0n) throw new Error("take long");
if (onlyJust([Just(4n)]) !== 4n) throw new Error("just");
if (onlyJust([Nothing]) !== 0n || onlyJust([]) !== 0n) throw new Error("just miss");
if (nested([[7]]) !== 7) throw new Error("nested");
if (nested([[]]) !== 0 || nested([]) !== 0 || nested([[1, 2]]) !== 0) throw new Error("nested miss");
"#,
        );
        assert_eq!(
            js_err(": bad ( Int -- Int )\n  0n -> 1n\n"),
            "non-exhaustive match: Int"
        );
    }

    #[test]
    fn javascript_runs_named_field_patterns() {
        let code = js(
            "; Person = Person name : Str, year : Int\n\n: nameOf ( Person -- Str )\n  (Person n _) -> n\n",
        );
        assert!(code.contains(".name"), "{code}");
        assert!(!code.contains(".value"), "{code}");
        run(
            r#"
; Person = Person name : Str, year : Int

: nameOf ( Person -- Str )
  (Person n _) -> n

: born ( Person -- Str )
  (Person n 1815n) -> n
  (Person n _) -> n
"#,
            r#"
const ada = Person("Ada", 36n);
if (nameOf(ada) !== "Ada") throw new Error("name");
if (born(Person("Ada", 1815n)) !== "Ada") throw new Error("ada");
if (born(Person("Grace", 1906n)) !== "Grace") throw new Error("grace");
"#,
        );
    }

    #[test]
    fn a_method_constraint_is_passed_at_the_call() {
        run(
            r#"
& Comparable a
  eq ( a a -- Bool )

: eqInt ( Int Int -- Bool )
  drop drop true

# Comparable Int
  eq = eqInt

& Wrappable f
  wrap ( a -- (f a) )

; Box a = Mk a

: wrapBox ( a -- (Box a) )
  Mk

# Wrappable Box
  wrap = wrapBox

& Walk t
  step ( f. Wrappable f => (t Int) -- (f (t Int)) )

: stepBox ( f. Comparable Int, Wrappable f => (Box Int) -- (f (Box Int)) )
  wrap

# Walk Box
  step = stepBox

: use ( (Box Int) -- (Box (Box Int)) )
  step

: usePoly ( t f. Walk t, Wrappable f => (t Int) -- (f (t Int)) )
  step

: useVia ( (Box Int) -- (Box (Box Int)) )
  usePoly
"#,
            r#"
const once = use(Mk(1n));
if (once.$$tag !== "Mk" || once.value.$$tag !== "Mk" || once.value.value !== 1n) {
  throw new Error("use " + JSON.stringify(once));
}
const twice = useVia(Mk(2n));
if (twice.$$tag !== "Mk" || twice.value.$$tag !== "Mk" || twice.value.value !== 2n) {
  throw new Error("via " + JSON.stringify(twice));
}
"#,
        );
    }

    #[test]
    fn javascript_runs_a_place() {
        run(
            r#"
: foreign nadd ( Num Num -- Num )
: foreign nmul ( Num Num -- Num )
: foreign boom ( -- Num )

= base Num
  10

: seed ( -- Num )
  base

= scale Num
  seed

: bumped ( -- Num )
  base 1 nadd dup =base

: held ( Num -- Num )
  [ base ] =>base

: poke ( Num -- Num )
  [ 4 =base ] =>base
  base

: nest ( -- Num )
  20 [ 3 [ base scale nmul ] =>scale ] =>base

: addTo ( Num Num -- Num )
  [ base nadd ] =>base

: explode ( Num ( -- Num ) -- Num )
  =>base

: outer ( -- Num )
  base

: scaled ( -- Num )
  scale
"#,
            r#"
function nadd(a, b) { return a + b; }
function nmul(a, b) { return a * b; }
function boom() { throw new Error("boom"); }
if (base() !== 10) throw new Error("init " + base());
if (scale() !== 10) throw new Error("scale init " + scale());
if (held(4) !== 4) throw new Error("held " + held(4));
if (base() !== 10) throw new Error("held leaked " + base());
if (poke(20) !== 10) throw new Error("poke");
if (base() !== 10) throw new Error("poke leaked " + base());
if (nest() !== 60) throw new Error("nest " + nest());
if (base() !== 10 || scale() !== 10) throw new Error("nest leaked");
if (addTo(3, 20) !== 23) throw new Error("add " + addTo(3, 20));
if (base() !== 10) throw new Error("add leaked " + base());
let threw = false;
try { explode(5, boom); } catch (e) { threw = e.message === "boom"; }
if (!threw) throw new Error("no throw");
if (base() !== 10) throw new Error("throw leaked " + base());
if (bumped() !== 11) throw new Error("bumped " + bumped());
if (base() !== 11) throw new Error("stored " + base());
if (outer() !== 11) throw new Error("outer " + outer());
if (scaled() !== 10) throw new Error("scale stayed " + scaled());
"#,
        );
    }

    #[test]
    fn javascript_runs_quotation_arithmetic() {
        run(
            r#"
: foreign nadd ( Num Num -- Num )
: foreign nmul ( Num Num -- Num )
: foreign amap ( (Array a) (a -- b) -- (Array b) )

; Person = Person name : Str, age : Num
; Box = Box inner : Person, tag : Num

: dup2Call ( Num (Num -- Num) -- Num (Num -- Num) Num )
  dup2 call

: dup2Lit ( Num -- Num (Num -- Num) Num )
  [ 10 nadd ] dup2 call

: consCopy ( Num (Num -- Num) -- ( -- Num ) Num )
  cons dup call

: consTwice ( Num (Num -- Num) -- Num Num )
  cons dup call swap call

: dupConsZero ( Num -- ( -- Num ) ( -- Num Num ) )
  [ 1 ] dup rot swap cons

: multiCons ( Num Num Num -- Num )
  [ nadd nadd ] cons cons cons call

: nestedCall ( Num (Num -- Num) -- Num )
  [ [ call ] call ] call

: compose ( a b c. (a -- b) (b -- c) -- (a -- c) )
  f g -> [ f call g call ]

: composeCons ( a b c. (a -- b) (b -- c) -- (a -- c) )
  [ [ call ] dip call ] cons cons

: higher ( a b. ((a -- b) -- b) (a -- b) -- b )
  swap call

: useHigher ( -- Num )
  [ 1 swap call ] [ 2 nadd ] higher

: dropAsNip ( -- (Num Num -- Num) )
  [ drop ]

: liftParam ( (Num -- ) -- (Num Num -- Num) )
  dup drop

: liftBoth ( -- (Num -- ) (Num Num -- Num) )
  [ drop ] dup

: liftQuote ( Num -- (Num -- Num Num) )
  quote

: run2 ( Num Num (Num Num -- Num) -- Num )
  call

: passLifted ( (Num -- ) -- Num )
  10 20 rot run2

: join1 ( Bool -- (Num Num -- Num) )
  [ [ drop ] ] [ [ nip ] ] if

: join2 ( Bool -- (Num Num -- Num) )
  [ [ nip ] ] [ [ drop ] ] if

: dynChoose ( Num Num Bool (Num -- ) (Num Num -- Num) -- Num )
  [ if ] cons cons call

: arrFns ( -- (Array (Num Num -- Num)) )
  < [ drop ] [ nip ] >

: chainField ( Box -- Str )
  [ inner>> name>> ] call

: getter ( -- (Person -- Str) )
  [ name>> ]

: allNames ( (Array Person) -- (Array Str) )
  [ name>> ] amap

: bumpAge ( Person -- Person )
  [ dup age>> 1 nadd >>age ] call

: foreign nsub ( Num Num -- Num )
: foreign ngt ( Num Num -- Bool )

: loopRec ( a (a -- Bool) (a -- a) -- a )
  [ dup2 call ] dip swap
  [ swapd [ call ] keep swapd loopRec ]
  [ drop2 ] if

: countDown ( Num -- Num )
  [ 0 ngt ] [ 1 nsub ] loopRec

: dupCallFn ( -- (( -- Bool ) -- ( -- Bool ) Bool) )
  [ dup call ]

& Boxable f
  wrap ( a -- (f a) )

# Boxable Array
  wrap = wrapArr

: foreign wrapArr ( a -- (Array a) )
: foreign aconcat ( (Array a) (Array a) -- (Array a) )

: dipResolvesClass ( Num (Array Num) -- (Array Num) )
  [ [ wrap ] call ] dip aconcat
"#,
            r#"
function nadd(a, b) { return a + b; }
function nmul(a, b) { return a * b; }
function nsub(a, b) { return a - b; }
function ngt(a, b) { return a > b; }
function amap(xs, f) { return xs.map(f); }
function wrapArr(x) { return [x]; }
function aconcat(a, b) { return a.concat(b); }

const [d0, df, d1] = dup2Call(5, (x) => x * 2);
if (d0 !== 5 || d1 !== 10 || df(7) !== 14) throw new Error("dup2Call");

const [l0, lf, l1] = dup2Lit(5);
if (l0 !== 5 || l1 !== 15 || lf(2) !== 12) throw new Error("dup2Lit");

const [cf, cv] = consCopy(5, (x) => x + 3);
if (cv !== 8 || cf() !== 8) throw new Error("consCopy");

const [t0, t1] = consTwice(5, (x) => x + 3);
if (t0 !== 8 || t1 !== 8) throw new Error("consTwice");

const [z0, z1] = dupConsZero(42);
if (z0() !== 1) throw new Error("dupConsZero z0 " + z0());
const [za, zb] = z1();
if (za !== 42 || zb !== 1) throw new Error("dupConsZero z1 " + [za, zb]);

if (multiCons(1, 2, 3) !== 6) throw new Error("multiCons");
if (nestedCall(4, (x) => x + 5) !== 9) throw new Error("nestedCall");

const c1 = compose((x) => x + 1, (x) => x * 3);
if (c1(4) !== 15) throw new Error("compose " + c1(4));

const c2 = composeCons((x) => x + 1, (x) => x * 3);
if (c2(4) !== 15) throw new Error("composeCons " + c2(4));

if (useHigher() !== 3) throw new Error("useHigher " + useHigher());
if (dropAsNip()(10, 20) !== 10) throw new Error("dropAsNip");

let seen = 0;
const lifted = liftParam((x) => { seen = x; });
if (lifted(10, 20) !== 10 || seen !== 20) throw new Error("liftParam " + seen);

const [lb0, lb1] = liftBoth();
if (lb0(99) !== undefined || lb1(10, 20) !== 10) throw new Error("liftBoth");

const [lq0, lq1] = liftQuote(99)(10);
if (lq0 !== 10 || lq1 !== 99) throw new Error("liftQuote " + [lq0, lq1]);

let seen2 = 0;
if (passLifted((x) => { seen2 = x; }) !== 10 || seen2 !== 20) throw new Error("passLifted " + seen2);

if (join1(true)(10, 20) !== 10 || join1(false)(10, 20) !== 20) throw new Error("join1");
if (join2(true)(10, 20) !== 20 || join2(false)(10, 20) !== 10) throw new Error("join2");

let seen3 = 0;
const rTrue = dynChoose(10, 20, true, (x) => { seen3 = x; }, (a, b) => b);
const rFalse = dynChoose(10, 20, false, (x) => { seen3 = x; }, (a, b) => b);
if (rTrue !== 10 || seen3 !== 20 || rFalse !== 20) throw new Error("dynChoose");

const fns = arrFns();
if (fns[0](10, 20) !== 10 || fns[1](10, 20) !== 20) throw new Error("arrFns");

const ada = Person("Ada", 36);
const bob = Person("Bob", 40);
if (chainField(Box(ada, 1)) !== "Ada") throw new Error("chainField");
if (getter()(ada) !== "Ada") throw new Error("getter");
if (allNames([ada, bob]).join(",") !== "Ada,Bob") throw new Error("allNames");
if (bumpAge(ada).age !== 37 || ada.age !== 36) throw new Error("bumpAge");
if (countDown(5) !== 0 || countDown(0) !== 0 || countDown(-2) !== -2) throw new Error("countDown");
const [dcFn, dcRes] = dupCallFn()(() => true);
if (dcRes !== true || dcFn() !== true) throw new Error("dupCallFn");
if (dipResolvesClass(1, [2, 3]).join(",") !== "1,2,3") throw new Error("dipResolvesClass");
"#,
        );
    }
}
