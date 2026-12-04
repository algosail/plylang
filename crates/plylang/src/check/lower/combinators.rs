use std::collections::HashMap;

use crate::anf::{Expr, Let, LocalId, QuoteForm, Value};
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;

use super::super::{Checker, Refinement, StackId, TyId, TyNode};
use super::{drain_results, drain_results_as, Frame, Operand};

impl Checker {
    /// Frame-lift a `QuoteForm` of arity `(m, n)` by `shift` pass-through values
    /// underneath it, producing arity `(m + shift, n + shift)`.
    pub(super) fn lift_quote_form(&mut self, form: QuoteForm, shift: usize) -> QuoteForm {
        if shift == 0 {
            return form;
        }
        let diverges = form.body.diverges();
        let pad = self.fresh_vec(shift);
        let mut params = pad.clone();
        params.extend(form.params);
        let result = if diverges {
            Vec::new()
        } else {
            let mut result = pad;
            result.extend(form.body.result);
            result
        };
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
    pub(super) fn lift_local_fn(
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


    pub(super) fn lower_shuffle(&mut self, frame: &mut Frame, take: u8, put: &[u8]) {
        let items = frame.pop_n(self, take as usize);
        for index in put {
            frame.stack.push(items[*index as usize].clone());
        }
    }

    pub(super) fn lower_quote_word(&mut self, frame: &mut Frame) -> Result<(), Diagnostic> {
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
    pub(super) fn lower_cons(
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

    pub(super) fn cons_quote(&mut self, mut form: QuoteForm, value: LocalId) -> Operand {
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
        if !body.diverges() {
            body.result.insert(0, value);
        }
        Operand::Quote(QuoteForm {
            params: form.params,
            body,
        })
    }

    pub(super) fn cons_fun(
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

    pub(super) fn lower_dip(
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
        if frame.diverged {
            return Ok(());
        }
        let mut out_body = output;
        for _ in 0..under {
            out_body = self.top_slot(out_body).expect("dip output hidden").0;
        }
        let _ = self.unify_stack(out_ty, out_body);
        frame.stack.extend(hidden);
        self.note_produced(output, frame.stack.len(), frame);
        Ok(())
    }

    pub(super) fn lower_keep(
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
        if frame.diverged {
            return Ok(());
        }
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
    /// returning the single value it leaves and its inferred type, or `None` if it diverged.
    pub(super) fn eval_isolated_one(
        &mut self,
        span: Span,
        frame: &mut Frame,
        quote: Operand,
        vals: Vec<(Operand, TyId, Option<Refinement>)>,
    ) -> Result<Option<(Operand, Option<TyId>)>, Diagnostic> {
        let mut sub_stack = Vec::with_capacity(vals.len());
        let mut sub_ty = self.stack_var();
        for (op, ty, refine) in vals {
            sub_stack.push(op);
            sub_ty = self.stack_cons(sub_ty, ty);
            if let Some(refine) = refine {
                self.note_refine(sub_ty, refine);
            }
        }
        let mut sub = Frame {
            stack: sub_stack,
            params: Vec::new(),
            flexible: false,
            lets: Vec::new(),
            env: frame.env.clone(),
            diverged: false,
        };
        let sub_out_ty = self.eval_in_place(quote, sub_ty, &mut sub, span)?;
        frame.lets.extend(sub.lets);
        if sub.diverged {
            frame.stack.clear();
            frame.diverged = true;
            return Ok(None);
        }
        if sub.stack.len() != 1 {
            panic!("combinator quotation left {} values", sub.stack.len());
        }
        let res_ty = self.top_slot(sub_out_ty).map(|(_, ty)| ty);
        Ok(Some((sub.stack.pop().unwrap(), res_ty)))
    }

    pub(super) fn unify_top_output_tys(&mut self, output: StackId, produced_tys: &[Option<TyId>]) {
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

    pub(super) fn lower_cleave(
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
        let mut val_refs = Vec::with_capacity(vals);
        for _ in 0..vals {
            let refine = self.refinement_of(cur);
            let (rest, ty) = self.top_slot(cur).expect("cleave val");
            val_tys.push(ty);
            val_refs.push(refine);
            cur = rest;
        }
        val_tys.reverse();
        val_refs.reverse();
        let mut outputs = Vec::with_capacity(quots);
        let mut output_tys = Vec::with_capacity(quots);
        for quote in quotes {
            let input_vals = values
                .iter()
                .cloned()
                .zip(val_tys.iter().copied())
                .zip(val_refs.iter().cloned())
                .map(|((op, ty), r)| (op, ty, r))
                .collect();
            let Some((op, ty)) = self.eval_isolated_one(span, frame, quote, input_vals)? else {
                return Ok(());
            };
            outputs.push(op);
            output_tys.push(ty);
        }
        self.unify_top_output_tys(output, &output_tys);
        frame.stack.extend(outputs);
        self.note_produced(output, quots, frame);
        Ok(())
    }

    pub(super) fn lower_spread(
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
        let mut val_refs = Vec::with_capacity(n);
        for _ in 0..n {
            let refine = self.refinement_of(cur);
            let (rest, ty) = self.top_slot(cur).expect("spread val");
            val_tys.push(ty);
            val_refs.push(refine);
            cur = rest;
        }
        val_tys.reverse();
        val_refs.reverse();
        let mut outputs = Vec::with_capacity(n);
        let mut output_tys = Vec::with_capacity(n);
        for (((value, ty), refine), quote) in values
            .into_iter()
            .zip(val_tys)
            .zip(val_refs)
            .zip(quotes)
        {
            let Some((op, res_ty)) =
                self.eval_isolated_one(span, frame, quote, vec![(value, ty, refine)])?
            else {
                return Ok(());
            };
            outputs.push(op);
            output_tys.push(res_ty);
        }
        self.unify_top_output_tys(output, &output_tys);
        frame.stack.extend(outputs);
        self.note_produced(output, n, frame);
        Ok(())
    }

    pub(super) fn lower_each(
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
        let mut val_refs = Vec::with_capacity(n);
        for _ in 0..n {
            let refine = self.refinement_of(cur);
            let (rest, ty) = self.top_slot(cur).expect("each val");
            val_tys.push(ty);
            val_refs.push(refine);
            cur = rest;
        }
        val_tys.reverse();
        val_refs.reverse();
        let mut outputs = Vec::with_capacity(n);
        let mut output_tys = Vec::with_capacity(n);
        for ((value, ty), refine) in values.into_iter().zip(val_tys).zip(val_refs) {
            let Some((op, res_ty)) =
                self.eval_isolated_one(span, frame, quote.clone(), vec![(value, ty, refine)])?
            else {
                return Ok(());
            };
            outputs.push(op);
            output_tys.push(res_ty);
        }
        self.unify_top_output_tys(output, &output_tys);
        frame.stack.extend(outputs);
        self.note_produced(output, n, frame);
        Ok(())
    }

    pub(super) fn lower_if(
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
            diverged: false,
        };
        let yes_out = self.eval_in_place(then_quote, under_bool, &mut yes_frame, span)?;
        let _ = self.unify_stack(yes_out, output);
        let yes_result = if yes_frame.diverged {
            Vec::new()
        } else {
            drain_results_as(self, &mut yes_frame, output)?
        };

        let mut no_frame = Frame {
            stack: base.into_iter().map(Operand::Local).collect(),
            params: Vec::new(),
            flexible: false,
            lets: Vec::new(),
            env: frame.env.clone(),
            diverged: false,
        };
        let no_out = self.eval_in_place(else_quote, under_bool, &mut no_frame, span)?;
        let _ = self.unify_stack(no_out, output);
        let no_result = if no_frame.diverged {
            Vec::new()
        } else {
            drain_results_as(self, &mut no_frame, output)?
        };

        let width = match (yes_frame.diverged, no_frame.diverged) {
            (true, true) => 0,
            (true, false) => no_result.len(),
            (false, true) => yes_result.len(),
            (false, false) => {
                if yes_result.len() != no_result.len() {
                    panic!(
                        "if branches produced {} and {} values",
                        yes_result.len(),
                        no_result.len()
                    );
                }
                yes_result.len()
            }
        };
        let binds = self.fresh_vec(width);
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
        if yes_frame.diverged && no_frame.diverged {
            frame.stack.clear();
            frame.diverged = true;
            return Ok(());
        }
        let produced = binds.len();
        frame.stack = binds.into_iter().map(Operand::Local).collect();
        self.note_produced(output, produced, frame);
        Ok(())
    }

}
