use std::collections::{HashMap, HashSet};

use crate::ast::Term;
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;

use super::{
    Checker, DeferredField, DeferredQuote, Edit, Seen, StackId, StackNode, TyId, TyNode,
};

impl Checker {
    /// Infer a quotation literal eagerly on a fresh tail to produce its
    /// principal row-polymorphic stack-effect type.
    ///
    /// When a quotation is self-referential (`[ dup call ]`, `[ dup2 call ]`) or
    /// uses an unknown higher-rank stack slot both polymorphically and
    /// monomorphically (`[ swapd [ call ] keep swapd test ]`), rolls back and
    /// defers checking until its consumer shapes the input stack.
    pub(super) fn check_quote(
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
        let scope_mark = self.enter_local_scope(HashMap::new());
        let checked = self.check_terms(terms, start);
        let scope_ok = self.leave_local_scope(scope_mark, checked.as_ref().ok().copied(), span);
        let checked = checked.and_then(|end| scope_ok.map(|()| end));
        self.enclosing_stacks.pop();
        self.enclosing_stacks.pop();
        self.ambient = saved_ambient;

        let saw_skolem = self.saw_quote_skolem_fail;
        let has_unsettled_inner = self.deferred_quotes[saved_dq_len..]
            .iter()
            .any(|q| !q.checked);

        let should_defer = match &checked {
            Ok(_) => has_unsettled_inner,
            Err(diag) => {
                diag.code == Error::OccursCheck.code()
                    || diag.code == Error::UnpackOfSeveralConstructors(String::new()).code()
                    || diag.code == Error::FieldOfSeveralConstructors(String::new()).code()
                    || saw_skolem
            }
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
                    clauses: None,
                    input,
                    output,
                    effect,
                    locals: self.locals.clone(),
                    local_vars: self.local_vars.clone(),
                    type_scope: self.capture_local_type_scope(),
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

    /// Infer a first-class match quotation `[ pat -> body, ... ]`.
    pub(super) fn check_match_quote(
        &mut self,
        span: Span,
        clauses: &[crate::ast::Clause],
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
        let output = self.stack_var();
        let effect = self.effect_var();
        let saved_ambient = self.ambient.replace(effect);
        let arity_start = self.pending_arity.len();
        self.enclosing_stacks.push(outer_stack);
        self.enclosing_stacks.push(start);
        let checked = self.check_match_clauses(clauses, start, output, span);
        self.enclosing_stacks.pop();
        self.enclosing_stacks.pop();
        self.ambient = saved_ambient;

        let saw_skolem = self.saw_quote_skolem_fail;
        let has_unsettled_inner = self.deferred_quotes[saved_dq_len..]
            .iter()
            .any(|q| !q.checked);

        let should_defer = match &checked {
            Ok(_) => has_unsettled_inner,
            Err(diag) => {
                diag.code == Error::OccursCheck.code()
                    || diag.code == Error::UnpackOfSeveralConstructors(String::new()).code()
                    || diag.code == Error::FieldOfSeveralConstructors(String::new()).code()
                    || saw_skolem
            }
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
            self.refinements
                .retain(|k, _| (*k as usize) < saved_stacks_len);

            let input = self.stack_var();
            let output = self.stack_var();
            let effect = self.effect_var();
            let fun = self.ty_fun(input, output, effect);
            if self.recording_sites {
                self.deferred_quotes.push(DeferredQuote {
                    span,
                    terms: Vec::new(),
                    clauses: Some(clauses.to_vec()),
                    input,
                    output,
                    effect,
                    locals: self.locals.clone(),
                    local_vars: self.local_vars.clone(),
                    type_scope: self.capture_local_type_scope(),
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

    pub(super) fn try_check_deferred_quote(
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
        let saved_local_vars = std::mem::replace(&mut self.local_vars, dq.local_vars);
        let saved_type_scope = dq.type_scope.map(|ts| self.swap_local_type_scope(ts));

        self.recording = true;
        self.saw_quote_skolem_fail = false;
        self.deferred_quotes[index].checked = true;
        let checked = if let Some(clauses) = &dq.clauses {
            self.check_match_clauses(clauses, dq.input, dq.output, dq.span)
                .map(|_| ())
        } else {
            let scope_mark = self.enter_local_scope(HashMap::new());
            let inner = self.check_terms(&dq.terms, dq.input);
            let scope_ok = self.leave_local_scope(scope_mark, inner.as_ref().ok().copied(), dq.span);
            inner.and_then(|got| {
                scope_ok?;
                self.unify_stack(got, dq.output)
                    .map_err(|message| self.error(dq.span, message))
            })
        };
        if let Some(ts) = saved_type_scope {
            let _ = self.swap_local_type_scope(ts);
        }
        self.locals = saved_locals;
        self.local_vars = saved_local_vars;
        self.ambient = saved_ambient;

        let saw_skolem = self.saw_quote_skolem_fail;
        let has_unsettled_inner = self.deferred_quotes[saved_dq_len..]
            .iter()
            .any(|q| !q.checked);

        let should_rollback = match &checked {
            Ok(()) => allow_redefer && has_unsettled_inner,
            Err(diag) => {
                allow_redefer
                    && (diag.code == Error::OccursCheck.code()
                        || diag.code == Error::UnpackOfSeveralConstructors(String::new()).code()
                        || diag.code == Error::FieldOfSeveralConstructors(String::new()).code()
                        || saw_skolem)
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

    pub(super) fn infer_match_quote_ty(
        &mut self,
        span: Span,
        clauses: &[crate::ast::Clause],
        outer_stack: StackId,
    ) -> Result<TyId, Diagnostic> {
        let saved_sites = self.recording_sites;
        let saved_deferred_len = self.deferred.len();
        let saved_dq_len = self.deferred_quotes.len();
        self.recording_sites = false;
        let result = self.check_match_quote(span, clauses, outer_stack);
        self.deferred.truncate(saved_deferred_len);
        self.deferred_quotes.truncate(saved_dq_len);
        self.recording_sites = saved_sites;
        result
    }

    /// Free `StackNode::Var`s in `(start, end)` that are not referenced by the
    /// enclosing environment (`outer_stack`, `locals`, `enclosing_stacks`).
    pub(super) fn free_quote_tails(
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

    pub(super) fn collect_free_stack_vars_stack(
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

    pub(super) fn collect_free_stack_vars_ty(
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

    pub(super) fn collect_free_stack_vars_stack_ordered(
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

    pub(super) fn collect_free_stack_vars_ty_ordered(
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

    pub(super) fn ty_mentions_any_stack(&self, ty: TyId, targets: &[StackId]) -> bool {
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
    pub(super) fn quotation_ready(&self, ty: TyId) -> bool {
        let Some(items) = self.fun_input_items(ty) else {
            return false;
        };
        items.iter().all(|item| self.solved(*item))
    }

    pub(super) fn fun_input_items(&self, ty: TyId) -> Option<Vec<TyId>> {
        let (in_tail, in_items, out_tail, _) = self.fun_parts(ty)?;
        if in_tail != out_tail {
            return None;
        }
        Some(in_items)
    }

    pub(super) fn finish_arity(&mut self) -> Result<(), Diagnostic> {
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
    pub(super) fn harvest_bind_arity(&mut self) {
        let bound = std::mem::take(&mut self.bind_tys);
        for (span, name, ty) in bound {
            if let Some(arity) = self.fun_arity(ty) {
                self.bind_arity.insert((span, name), arity);
            }
        }
    }

    pub(super) fn solved(&self, ty: TyId) -> bool {
        !matches!(
            &self.tys[self.expose(ty).0 as usize],
            TyNode::Var | TyNode::Template
        )
    }


    /// `name>>` reads one field. A narrowed value reads that constructor.
    /// A field on every constructor, with one type, needs no match.
    /// When the base type is still an open variable (e.g. inside a quotation),
    /// the lookup is deferred until unification resolves the nominal type.
    /// `Ctor>>` unpacks a single-constructor data type or newtype onto the stack
    /// (`Sum>>`, `Pair>>`). On a multi-constructor type, it is allowed only when
    /// the slot was narrowed to `Ctor` by an enclosing clause pattern.
    pub(super) fn unpack_ctor(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
    ) -> Result<StackId, Diagnostic> {
        let narrowed = self.refinement_of(stack);
        let (data_name, data, ctor) =
            self.resolve_unpack(span, name, narrowed.as_ref().map(|r| r.tag.as_str()))?;
        let (rest, base_ty) = self.pop_slot(stack, span)?;
        let args: Vec<TyId> = data.params.iter().map(|_| self.ty_var()).collect();
        let expected_ty = self.ty_ctor(&data_name, args.clone());
        self.unify_ty(base_ty, expected_ty)
            .map_err(|message| self.error(span, message))?;
        self.settle_ready_fields()?;
        self.settle_deferred_quotes()?;
        self.settle_ready_fields()?;
        let fields = self.instantiate_fields(&data.params, &args, &ctor.fields);
        let mut output = rest;
        for (index, field_ty) in fields.into_iter().enumerate() {
            output = self.stack_cons(output, field_ty);
            if let Some(child_ref) = narrowed
                .as_ref()
                .and_then(|r| r.fields.get(index))
                .and_then(|opt| opt.as_ref())
            {
                self.note_refine(output, child_ref.clone());
            }
        }
        let effect = match self.ambient {
            Some(effect) => effect,
            None => self.effect_var(),
        };
        self.pending_here = Some((stack, output, effect));
        Ok(output)
    }

    /// Resolve `Ctor>>` to its owning data declaration and constructor info.
    pub(super) fn resolve_unpack(
        &self,
        span: Span,
        name: &str,
        narrowed: Option<&str>,
    ) -> Result<(String, super::DataType, super::CtorInfo), Diagnostic> {
        let Some(word) = self.ctor_words.get(name) else {
            return Err(self.error(span, Error::UndefinedWord(name.to_string())));
        };
        let data_name = word.type_name.clone();
        let Some(data) = self.datas.get(&data_name).cloned() else {
            return Err(self.error(span, Error::UndefinedWord(name.to_string())));
        };
        let canon = self.canonical(name);
        let Some(ctor) = data.ctors.iter().find(|item| item.name == canon).cloned() else {
            return Err(self.error(span, Error::UndefinedWord(name.to_string())));
        };
        if data.ctors.len() != 1 && narrowed != Some(canon) {
            return Err(self.error(
                span,
                Error::UnpackOfSeveralConstructors(name.to_string()),
            ));
        }
        Ok((data_name, data, ctor))
    }

    pub(super) fn is_newtype_ty(&self, ty: TyId) -> bool {
        let exposed = self.expose(ty);
        let TyNode::Ctor(ref data_name, _) = self.tys[exposed.0 as usize] else {
            return false;
        };
        self.datas.get(data_name).is_some_and(|data| data.newtype)
    }

    pub(super) fn project_field(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
    ) -> Result<StackId, Diagnostic> {
        let ctor = self.refinement_of(stack);
        let (rest, base_ty) = self.pop_slot(stack, span)?;
        let exposed = self.expose(base_ty);
        let (field_ty, field_ref, defer_idx) =
            if matches!(self.tys[exposed.0 as usize], TyNode::Var | TyNode::Template) {
                let field_ty = self.ty_var();
                let idx = self.deferred_fields.len();
                self.deferred_fields.push(DeferredField {
                    span,
                    stack,
                    output: None,
                    base: base_ty,
                    name: name.to_string(),
                    field: field_ty,
                    ctor,
                });
                (field_ty, None, Some(idx))
            } else {
                let Some((field_ty, field_idx)) = self.product_field(
                    base_ty,
                    name,
                    span,
                    ctor.as_ref().map(|r| r.tag.as_str()),
                )?
                else {
                    return Err(self.error(span, Error::ExpectedDataType(self.show_ty(base_ty))));
                };
                let child_ref = field_idx.and_then(|idx| {
                    ctor.as_ref()
                        .and_then(|r| r.fields.get(idx))
                        .and_then(|opt| opt.clone())
                });
                (field_ty, child_ref, None)
            };
        let output = self.stack_cons(rest, field_ty);
        if let Some(idx) = defer_idx {
            self.deferred_fields[idx].output = Some(output);
        }
        if let Some(child_ref) = field_ref {
            self.note_refine(output, child_ref);
        }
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
                let narrowed = item.ctor.clone().or_else(|| self.refinement_of(item.stack));
                let Some((field_ty, field_idx)) = self.product_field(
                    item.base,
                    &item.name,
                    item.span,
                    narrowed.as_ref().map(|r| r.tag.as_str()),
                )?
                else {
                    return Err(self.error(
                        item.span,
                        Error::ExpectedDataType(self.show_ty(item.base)),
                    ));
                };
                self.unify_ty(item.field, field_ty)
                    .map_err(|message| self.error(item.span, message))?;
                if let (Some(out), Some(idx)) = (item.output, field_idx) {
                    if let Some(child_ref) = narrowed
                        .as_ref()
                        .and_then(|r| r.fields.get(idx))
                        .and_then(|opt| opt.as_ref())
                    {
                        self.note_refine(out, child_ref.clone());
                    }
                }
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
    pub(super) fn product_field(
        &mut self,
        ty: TyId,
        name: &str,
        span: Span,
        ctor: Option<&str>,
    ) -> Result<Option<(TyId, Option<usize>)>, Diagnostic> {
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
                    let hint = format!(
                        "hint: import {} (or its constructor {}) to access its fields",
                        data_name, ctor.name
                    );
                    return Err(self.error(span, Error::FieldsPrivate(data_name)).with_note(hint));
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
                return Ok(Some((fields[index], Some(index))));
            }
        }
        if data.ctors.len() == 1 {
            let ctor = &data.ctors[0];
            if self.constructor_open(&data_name, &ctor.name).is_err() {
                let hint = format!(
                    "hint: import {} (or its constructor {}) to access its fields",
                    data_name, ctor.name
                );
                return Err(self.error(span, Error::FieldsPrivate(data_name)).with_note(hint));
            }
            let Some(index) = ctor
                .names
                .iter()
                .position(|field| field.as_deref() == Some(name))
            else {
                return Err(self.error(
                    span,
                    Error::NoSuchField {
                        type_name: self.display_ctor_name(&data_name),
                        name: name.to_string(),
                    },
                ));
            };
            let fields = self.instantiate_fields(&data.params, &args, &ctor.fields);
            return Ok(Some((fields[index], Some(index))));
        }
        if data.ctors.is_empty() {
            return Err(self.error(span, Error::FieldOfSeveralConstructors(name.to_string())));
        }
        let mut shared = None;
        for ctor in &data.ctors {
            if self.constructor_open(&data_name, &ctor.name).is_err() {
                let hint = format!(
                    "hint: import {} (or its constructor {}) to access its fields",
                    data_name, ctor.name
                );
                return Err(self.error(span, Error::FieldsPrivate(data_name)).with_note(hint));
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
        Ok(shared.map(|ty| (ty, None)))
    }

    /// `>>name` replaces one field. The value is above the base. The result is a new value.
    pub(super) fn set_field(&mut self, span: Span, name: &str, stack: StackId) -> Result<StackId, Diagnostic> {
        let value_ref = self.refinement_of(stack);
        let (under, value_ty) = self.pop_slot(stack, span)?;
        let mut ctor = self.refinement_of(under);
        let (rest, base_ty) = self.pop_slot(under, span)?;
        let exposed = self.expose(base_ty);
        if matches!(self.tys[exposed.0 as usize], TyNode::Var | TyNode::Template) {
            self.deferred_fields.push(DeferredField {
                span,
                stack: under,
                output: None,
                base: base_ty,
                name: name.to_string(),
                field: value_ty,
                ctor: ctor.clone(),
            });
        } else {
            let Some((field_ty, field_idx)) = self.product_field(
                base_ty,
                name,
                span,
                ctor.as_ref().map(|r| r.tag.as_str()),
            )?
            else {
                return Err(self.error(span, Error::ExpectedDataType(self.show_ty(base_ty))));
            };
            self.unify_ty(value_ty, field_ty)
                .map_err(|message| self.error(span, message))?;
            if let (Some(ref mut r), Some(idx)) = (&mut ctor, field_idx) {
                if idx < r.fields.len() {
                    r.fields[idx] = value_ref;
                }
            }
        }
        let output = self.stack_cons(rest, base_ty);
        if let Some(ctor) = ctor {
            self.note_refine(output, ctor);
        }
        let effect = match self.ambient {
            Some(effect) => effect,
            None => self.effect_var(),
        };
        self.pending_here = Some((stack, output, effect));
        Ok(output)
    }

    /// Resolve a constructor name for `{ ... } Ctor` construction.
    pub(super) fn resolve_record_ctor(
        &self,
        ctor_span: Span,
        name: &str,
    ) -> Result<(String, super::DataType, super::CtorInfo), Diagnostic> {
        let Some(word) = self.ctor_words.get(name) else {
            return Err(self.error(ctor_span, Error::UndefinedWord(name.to_string())));
        };
        let data_name = word.type_name.clone();
        let Some(data) = self.datas.get(&data_name).cloned() else {
            return Err(self.error(ctor_span, Error::UndefinedWord(name.to_string())));
        };
        let canon = self.canonical(name);
        let Some(ctor) = data.ctors.iter().find(|item| item.name == canon).cloned() else {
            return Err(self.error(ctor_span, Error::UndefinedWord(name.to_string())));
        };
        if self.constructor_open(&data_name, &ctor.name).is_err() {
            let hint = format!(
                "hint: import {} (or its constructor {}) to access its fields",
                data_name, ctor.name
            );
            return Err(self
                .error(ctor_span, Error::FieldsPrivate(data_name))
                .with_note(hint));
        }
        Ok((data_name, data, ctor))
    }

    /// Validate that `fields` cover every declared named field of `ctor` with no unknown fields.
    pub(super) fn validate_record_ctor_fields(
        &self,
        ctor_span: Span,
        ctor: &super::CtorInfo,
        fields: &[crate::ast::RecordField],
    ) -> Result<Vec<usize>, Diagnostic> {
        let mut indices = Vec::with_capacity(fields.len());
        let mut covered = vec![false; ctor.fields.len()];
        for field in fields {
            let Some(index) = ctor
                .names
                .iter()
                .position(|declared| declared.as_deref() == Some(field.name.as_str()))
            else {
                return Err(self.error(
                    field.name_span,
                    Error::NoSuchField {
                        type_name: ctor.name.clone(),
                        name: field.name.clone(),
                    },
                ));
            };
            covered[index] = true;
            indices.push(index);
        }
        let mut missing = Vec::new();
        for (index, was_covered) in covered.iter().enumerate() {
            if !was_covered {
                let label = ctor
                    .names
                    .get(index)
                    .and_then(|n| n.clone())
                    .unwrap_or_else(|| format!("field#{index}"));
                missing.push(label);
            }
        }
        if !missing.is_empty() {
            return Err(self.error(
                ctor_span,
                Error::MissingRecordFields {
                    ctor: ctor.name.clone(),
                    fields: missing,
                },
            ));
        }
        Ok(indices)
    }

    /// `{ expr .field ... } Ctor` evaluates each field expression against the current stack,
    /// pops its value, checks completeness and types, and pushes the constructed record.
    pub(super) fn check_record_construct(
        &mut self,
        _span: Span,
        ctor_name: &str,
        ctor_span: Span,
        fields: &[crate::ast::RecordField],
        stack_in: StackId,
    ) -> Result<StackId, Diagnostic> {
        let (data_name, data, ctor) = self.resolve_record_ctor(ctor_span, ctor_name)?;
        let indices = self.validate_record_ctor_fields(ctor_span, &ctor, fields)?;
        let type_args: Vec<TyId> = data.params.iter().map(|_| self.ty_var()).collect();
        let field_tys = self.instantiate_fields(&data.params, &type_args, &ctor.fields);
        let mut stack = stack_in;
        for (field, index) in fields.iter().zip(indices) {
            stack = self.check_terms(&field.terms, stack)?;
            let (rest, val_ty) = self.pop_slot(stack, field.name_span)?;
            self.unify_ty(val_ty, field_tys[index])
                .map_err(|message| self.error(field.name_span, message))?;
            self.settle_ready_fields()?;
            self.settle_deferred_quotes()?;
            self.settle_ready_fields()?;
            stack = rest;
        }
        let result_ty = self.ty_ctor(&data_name, type_args);
        let output = self.stack_cons(stack, result_ty);
        let effect = match self.ambient {
            Some(effect) => effect,
            None => self.effect_var(),
        };
        self.pending_here = Some((stack_in, output, effect));
        Ok(output)
    }

    /// `{ expr .field ... } >>` evaluates each field expression against the current stack
    /// (with the target record accessible on top), pops each field value, then updates the
    /// target record in one shot.
    pub(super) fn check_record_update(
        &mut self,
        span: Span,
        fields: &[crate::ast::RecordField],
        stack_in: StackId,
    ) -> Result<StackId, Diagnostic> {
        let mut stack = stack_in;
        let mut evaluated = Vec::with_capacity(fields.len());
        for field in fields {
            stack = self.check_terms(&field.terms, stack)?;
            let val_ref = self.refinement_of(stack);
            let (rest, val_ty) = self.pop_slot(stack, field.name_span)?;
            evaluated.push((field.name.clone(), field.name_span, val_ty, val_ref));
            stack = rest;
        }
        let mut ctor = self.refinement_of(stack);
        let (rest, base_ty) = self.pop_slot(stack, span)?;
        let exposed = self.expose(base_ty);
        if matches!(self.tys[exposed.0 as usize], TyNode::Var | TyNode::Template) {
            for (name, name_span, val_ty, _) in evaluated {
                self.deferred_fields.push(DeferredField {
                    span: name_span,
                    stack,
                    output: None,
                    base: base_ty,
                    name,
                    field: val_ty,
                    ctor: ctor.clone(),
                });
            }
        } else {
            for (name, name_span, val_ty, val_ref) in evaluated {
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
            }
        }
        let output = self.stack_cons(rest, base_ty);
        if let Some(ctor) = ctor {
            self.note_refine(output, ctor);
        }
        let effect = match self.ambient {
            Some(effect) => effect,
            None => self.effect_var(),
        };
        self.pending_here = Some((stack_in, output, effect));
        Ok(output)
    }


    pub(super) fn stack_spine(&self, stack: StackId) -> Vec<(StackId, TyId)> {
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

    pub(super) fn shared_spine(before: &[(StackId, TyId)], after: &[(StackId, TyId)]) -> usize {
        let mut shared = 0;
        while shared < before.len() && shared < after.len() && before[shared].0 == after[shared].0 {
            shared += 1;
        }
        shared
    }

}
