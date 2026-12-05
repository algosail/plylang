use std::collections::{BTreeSet, HashSet};

use crate::codes::Error;

use super::{
    Checker, Edit, EffectEnd, EffectId, EffectNode, KindId, KindNode, Memo, PendingArity, Seen,
    StackId, StackNode, Subst, TyId, TyNode,
};

impl Checker {
    pub(super) fn unify_ty(&mut self, have: TyId, need: TyId) -> Result<(), Error> {
        self.unify_ty_join(have, need).map(|_| ())
    }

    /// Unify two types. Returns `Some(joined)` when two polymorphic `Fun`s
    /// unify symmetrically into a more specific common `Fun` (e.g. `[ drop ]`
    /// meeting `[ nip ]` in `if` or `< ... >`) so the caller can update its
    /// slot without mutating any shared `dup` copy.
    pub(super) fn unify_ty_join(&mut self, have: TyId, need: TyId) -> Result<Option<TyId>, Error> {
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
    pub(super) fn instantiate_fun_quant(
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
        let new_input = self.copy_stack(input, &subst, &mut memo);
        self.carry_refinements(input, new_input);
        let input = new_input;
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

    pub(super) fn skolemize_fun_quant(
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
        let new_input = self.copy_stack(input, &subst, &mut memo);
        self.carry_refinements(input, new_input);
        let input = new_input;
        let output = self.copy_stack(output, &subst, &mut memo);
        let effect = self.copy_effect(effect, &subst, &mut memo);
        (input, output, effect)
    }

    pub(super) fn unify_fun(&mut self, have: TyId, need: TyId) -> Result<Option<TyId>, Error> {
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
    pub(super) fn unify_spine(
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
    pub(super) fn congruent_ty(&self, left: TyId, right: TyId) -> bool {
        self.congruent_ty_seen(left, right, &mut HashSet::new(), &mut HashSet::new())
    }

    pub(super) fn congruent_ty_seen(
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
                let mut added = Vec::new();
                for (l, r) in left_quant.iter().zip(right_quant) {
                    let l = self.find_stack(*l);
                    let r = self.find_stack(*r);
                    let key = if l.0 < r.0 { (l.0, r.0) } else { (r.0, l.0) };
                    if stacks.insert(key) {
                        added.push(key);
                    }
                }
                let ok = self.congruent_stack(*left_in, *right_in, types, stacks)
                    && self.congruent_stack(*left_out, *right_out, types, stacks)
                    && self.congruent_effect(*left_effect, *right_effect);
                for key in added {
                    stacks.remove(&key);
                }
                ok
            }
            (TyNode::Rigid(left_name), TyNode::Rigid(right_name)) => left_name == right_name,
            _ => false,
        }
    }

    pub(super) fn congruent_stack(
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

    pub(super) fn congruent_effect(&self, left: EffectId, right: EffectId) -> bool {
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

    pub(super) fn ty_mismatch(&self, have: TyId, need: TyId) -> Error {
        Error::TypeMismatch {
            expected: self.show_ty(need),
            found: self.show_ty(have),
        }
    }

    pub(super) fn unify_stack(&mut self, have: StackId, need: StackId) -> Result<(), Error> {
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
    ///
    /// In editor hover mode (`recording_sites && !recording`), if a slot fails
    /// (for example an `if` branch mismatch), we still finish unifying the
    /// remaining slots and tails so quotations inside every branch see the
    /// concrete stack beneath them before returning the first error.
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
        let mut first_err: Option<Error> = None;
        let continue_for_hover = self.recording_sites && !self.recording;
        for (need_cell, need_rest, have_ty, need_ty) in pairs.into_iter().rev() {
            match self.unify_ty_join(have_ty, need_ty) {
                Ok(Some(joined)) => {
                    if self.recording {
                        self.trail.push(Edit::Stack(
                            need_cell.0,
                            self.stacks[need_cell.0 as usize].clone(),
                        ));
                    }
                    self.stacks[need_cell.0 as usize] = StackNode::Cons(need_rest, joined);
                }
                Ok(None) => {}
                Err(err) => {
                    if continue_for_hover {
                        if first_err.is_none() {
                            first_err = Some(err);
                        }
                    } else {
                        return Err(err);
                    }
                }
            }
        }
        let have = self.find_stack(h);
        let need = self.find_stack(n);
        if let Some(err) = first_err {
            if have != need {
                self.unify_stack_best_effort(have, need);
            }
            return Err(err);
        }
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

    /// Best-effort stack unification used only on editor hover error paths so
    /// a single mismatched slot does not leave deeper stack slots as `_`.
    fn unify_stack_best_effort(&mut self, mut have: StackId, mut need: StackId) {
        for _ in 0..64 {
            have = self.find_stack(have);
            need = self.find_stack(need);
            if have == need {
                return;
            }
            match (
                self.stacks[have.0 as usize].clone(),
                self.stacks[need.0 as usize].clone(),
            ) {
                (StackNode::Cons(h_rest, h_ty), StackNode::Cons(n_rest, n_ty)) => {
                    let _ = self.unify_ty(h_ty, n_ty);
                    have = h_rest;
                    need = n_rest;
                }
                (StackNode::Var, _) => {
                    let _ = self.bind_stack(have, need);
                    return;
                }
                (_, StackNode::Var) => {
                    let _ = self.bind_stack(need, have);
                    return;
                }
                _ => return,
            }
        }
    }

    pub(super) fn bind_ty(&mut self, var_id: TyId, target: TyId) -> Result<(), Error> {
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

    pub(super) fn bind_stack(&mut self, var_id: StackId, target: StackId) -> Result<(), Error> {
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
    pub(super) fn unify_effect(&mut self, have: EffectId, need: EffectId) -> Result<(), Error> {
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

    pub(super) fn effect_same(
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

    pub(super) fn effect_mismatch(&self, need: EffectId, have: EffectId) -> Result<(), Error> {
        Err(Error::EffectMismatch {
            expected: self.show_effect_row(need),
            found: self.show_effect_row(have),
        })
    }

    pub(super) fn bind_effect_labels(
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

    pub(super) fn bind_effect(&mut self, var_id: EffectId, target: EffectId) -> Result<(), Error> {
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

    pub(super) fn peel_effect(&self, id: EffectId) -> Result<(BTreeSet<String>, Option<EffectId>), Error> {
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

    pub(super) fn effect_end(&self, id: EffectId) -> EffectEnd {
        let id = self.find_effect(id);
        match &self.effects[id.0 as usize] {
            EffectNode::Var => EffectEnd::Flex(id),
            EffectNode::Rigid(_) | EffectNode::Template => EffectEnd::Skolem(id),
            other => panic!("effect tail is {other:?}"),
        }
    }

    pub(super) fn occurs_effect(&self, var_id: EffectId, in_id: EffectId, seen: &mut Seen) -> bool {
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

    pub(super) fn occurs_ty(&self, var_id: TyId, in_id: TyId, seen: &mut Seen) -> bool {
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

    pub(super) fn ty_in_stack(&self, var_id: TyId, stack: StackId, seen: &mut Seen) -> bool {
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

    pub(super) fn occurs_stack(&self, var_id: StackId, in_id: StackId, seen: &mut Seen) -> bool {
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

    pub(super) fn stack_in_ty(&self, var_id: StackId, ty: TyId, seen: &mut Seen) -> bool {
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


    pub(super) fn unify_kind(&mut self, have: KindId, need: KindId) -> Result<(), Error> {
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

    pub(super) fn bind_kind(&mut self, var_id: KindId, target: KindId) -> Result<(), Error> {
        if self.kind_occurs(var_id, target, &mut Seen::default()) {
            return Err(Error::OccursCheck);
        }
        self.kinds[var_id.0 as usize] = KindNode::Link(target);
        Ok(())
    }

    pub(super) fn kind_occurs(&self, var_id: KindId, kind: KindId, seen: &mut Seen) -> bool {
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

    pub(super) fn default_kind(&mut self, kind: KindId) {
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


    pub(super) fn trial<T>(&mut self, body: impl FnOnce(&mut Self) -> Result<T, Error>) -> Result<T, Error> {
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

    pub(super) fn undo(&mut self, mark: usize) {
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

    pub(super) fn freeze_ty(&mut self, ty: TyId) {
        self.freeze_ty_seen(ty, &mut Seen::default(), &HashSet::new());
    }

    fn freeze_ty_seen(&mut self, ty: TyId, seen: &mut Seen, bound: &HashSet<StackId>) {
        let ty = self.find_ty(ty);
        if !seen.ty.insert(ty) {
            return;
        }
        match self.tys[ty.0 as usize].clone() {
            TyNode::Var => {
                self.frozen_ty.insert(ty);
            }
            TyNode::Ctor(_, args) => {
                for arg in args {
                    self.freeze_ty_seen(arg, seen, bound);
                }
            }
            TyNode::App(head, args) => {
                self.freeze_ty_seen(head, seen, bound);
                for arg in args {
                    self.freeze_ty_seen(arg, seen, bound);
                }
            }
            TyNode::Fun {
                quant,
                input,
                output,
                effect,
                ..
            } => {
                let mut inner_bound = bound.clone();
                for q in quant {
                    inner_bound.insert(self.find_stack(q));
                }
                self.freeze_stack_seen(input, seen, &inner_bound);
                self.freeze_stack_seen(output, seen, &inner_bound);
                self.freeze_effect_seen(effect, seen);
            }
            TyNode::Alias { args, body, .. } => {
                for arg in args {
                    self.freeze_ty_seen(arg, seen, bound);
                }
                self.freeze_ty_seen(body, seen, bound);
            }
            _ => {}
        }
    }

    fn freeze_stack_seen(&mut self, stack: StackId, seen: &mut Seen, bound: &HashSet<StackId>) {
        let stack = self.find_stack(stack);
        if !seen.stack.insert(stack) {
            return;
        }
        match self.stacks[stack.0 as usize].clone() {
            StackNode::Var => {
                if !bound.contains(&stack) {
                    self.frozen_stack.insert(stack);
                }
            }
            StackNode::Cons(rest, ty) => {
                self.freeze_stack_seen(rest, seen, bound);
                self.freeze_ty_seen(ty, seen, bound);
            }
            _ => {}
        }
    }

    fn freeze_effect_seen(&mut self, effect: EffectId, seen: &mut Seen) {
        let effect = self.find_effect(effect);
        if !seen.effect.insert(effect) {
            return;
        }
        match self.effects[effect.0 as usize].clone() {
            EffectNode::Var => {
                self.frozen_effect.insert(effect);
            }
            EffectNode::Labels { tail, .. } => {
                if let Some(tail) = tail {
                    self.freeze_effect_seen(tail, seen);
                }
            }
            _ => {}
        }
    }

    pub(super) fn flexible(&self, ty: TyId, seen: &mut Seen) -> bool {
        self.flexible_bound(ty, seen, &HashSet::new())
    }

    fn flexible_bound(&self, ty: TyId, seen: &mut Seen, bound: &HashSet<StackId>) -> bool {
        let ty = self.find_ty(ty);
        if !seen.ty.insert(ty) {
            return false;
        }
        match self.tys[ty.0 as usize].clone() {
            TyNode::Var => true,
            TyNode::Ctor(_, args) => args
                .into_iter()
                .any(|arg| self.flexible_bound(arg, seen, bound)),
            TyNode::App(head, args) => {
                self.flexible_bound(head, seen, bound)
                    || args
                        .into_iter()
                        .any(|arg| self.flexible_bound(arg, seen, bound))
            }
            TyNode::Fun {
                quant,
                input,
                output,
                ..
            } => {
                if quant.is_empty() {
                    self.flexible_stack_bound(input, seen, bound)
                        || self.flexible_stack_bound(output, seen, bound)
                } else {
                    let mut inner_bound = bound.clone();
                    for q in quant {
                        inner_bound.insert(self.find_stack(q));
                    }
                    let mut inner_seen = Seen::default();
                    self.flexible_stack_bound(input, &mut inner_seen, &inner_bound)
                        || self.flexible_stack_bound(output, &mut inner_seen, &inner_bound)
                }
            }
            TyNode::Alias { args, body, .. } => {
                args.into_iter()
                    .any(|arg| self.flexible_bound(arg, seen, bound))
                    || self.flexible_bound(body, seen, bound)
            }
            TyNode::Link(next) => self.flexible_bound(next, seen, bound),
            _ => false,
        }
    }

    fn flexible_stack_bound(
        &self,
        stack: StackId,
        seen: &mut Seen,
        bound: &HashSet<StackId>,
    ) -> bool {
        let stack = self.find_stack(stack);
        if bound.contains(&stack) {
            return false;
        }
        if !seen.stack.insert(stack) {
            return false;
        }
        match self.stacks[stack.0 as usize].clone() {
            StackNode::Var => true,
            StackNode::Cons(rest, ty) => {
                self.flexible_stack_bound(rest, seen, bound)
                    || self.flexible_bound(ty, seen, bound)
            }
            StackNode::Link(next) => self.flexible_stack_bound(next, seen, bound),
            _ => false,
        }
    }

}
