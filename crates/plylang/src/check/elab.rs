use std::collections::HashSet;

use crate::ast::{EffectRow, Scheme, Stack, StackEffect, StackTail, Type};
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;

use super::{
    Checker, EffectId, EffectNode, KindId, KindNode, Memo, Polarity, QuantEffect, QuantTail, Scope,
    SemConstraint, SemScheme, StackId, StackNode, Subst, TyId, TyNode,
};

impl Checker {
    pub(super) fn instantiate_scheme(
        &mut self,
        scheme: &SemScheme,
        skolemize: bool,
    ) -> (StackId, StackId, EffectId, Vec<SemConstraint>) {
        let (input, output, effect, constraints, _) =
            self.instantiate_scheme_with_vars(scheme, skolemize);
        (input, output, effect, constraints)
    }

    pub(super) fn instantiate_scheme_with_vars(
        &mut self,
        scheme: &SemScheme,
        skolemize: bool,
    ) -> (
        StackId,
        StackId,
        EffectId,
        Vec<SemConstraint>,
        std::collections::HashMap<String, TyId>,
    ) {
        let (in_pol, out_pol) = if skolemize {
            (Polarity::Neg, Polarity::Pos)
        } else {
            (Polarity::Pos, Polarity::Neg)
        };
        self.instantiate_scheme_pol_with_vars(scheme, skolemize, in_pol, out_pol)
    }

    pub(super) fn instantiate_scheme_neutral(
        &mut self,
        scheme: &SemScheme,
    ) -> (StackId, StackId, EffectId, Vec<SemConstraint>) {
        let (input, output, effect, constraints, _) = self.instantiate_scheme_pol_with_vars(
            scheme,
            false,
            Polarity::Neutral,
            Polarity::Neutral,
        );
        (input, output, effect, constraints)
    }

    pub(super) fn instantiate_scheme_pol_with_vars(
        &mut self,
        scheme: &SemScheme,
        skolemize: bool,
        in_pol: Polarity,
        out_pol: Polarity,
    ) -> (
        StackId,
        StackId,
        EffectId,
        Vec<SemConstraint>,
        std::collections::HashMap<String, TyId>,
    ) {
        let mut subst = Subst::default();
        let mut bound_vars = std::collections::HashMap::new();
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
            if !name.is_empty() {
                bound_vars.insert(name.clone(), fresh);
            }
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
        (input, output, effect, constraints, bound_vars)
    }

    pub(super) fn copy_ty(&mut self, id: TyId, subst: &Subst, memo: &mut Memo) -> TyId {
        self.copy_ty_pol(id, subst, memo, Polarity::Neutral)
    }

    pub(super) fn copy_ty_pol(&mut self, id: TyId, subst: &Subst, memo: &mut Memo, pol: Polarity) -> TyId {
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

    pub(super) fn copy_effect(&mut self, id: EffectId, subst: &Subst, memo: &mut Memo) -> EffectId {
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

    pub(super) fn copy_stack(&mut self, id: StackId, subst: &Subst, memo: &mut Memo) -> StackId {
        self.copy_stack_pol(id, subst, memo, Polarity::Neutral)
    }

    pub(super) fn copy_stack_pol(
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

    pub(super) fn quantify_var(&mut self, scope: &mut Scope, name: String) {
        let kind = self.kind_var();
        let id = self.ty_of_kind(kind);
        scope.tys.insert(name.clone(), id);
        scope.quantified_tys.push((name, id));
    }

    pub(super) fn elaborate_scheme(&mut self, scheme: &Scheme, span: Span) -> Result<SemScheme, Diagnostic> {
        self.elaborate_with(scheme, span, Scope::new(), 0)
    }

    /// `preset` quantified types keep the kind they already have. Later binders
    /// default an unsolved kind to `Type`.
    pub(super) fn elaborate_with(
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

    pub(super) fn elab_effect(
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

    pub(super) fn elab_fun_effect(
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
    pub(super) fn elab_effect_row(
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

    pub(super) fn named_effect(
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

    pub(super) fn implicit_effect(&mut self, scope: &mut Scope) -> EffectId {
        if let Some(id) = scope.implicit_effect {
            return id;
        }
        let id = self.fresh_effect(scope, "", !scope.nested);
        scope.implicit_effect = Some(id);
        id
    }

    pub(super) fn fresh_effect(&mut self, scope: &mut Scope, name: &str, skolem: bool) -> EffectId {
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

    pub(super) fn elab_stack(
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
    pub(super) fn elab_type(&mut self, ty: &Type, scope: &mut Scope, span: Span) -> Result<TyId, Diagnostic> {
        let (id, kind) = self.elab_ty(ty, scope, span)?;
        self.demand_type(id, kind, span)?;
        Ok(id)
    }

    pub(super) fn elab_ty(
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
                let canon = self.canonical_type(name).to_string();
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

    pub(super) fn type_app(&mut self, head: TyId, arg: TyId) -> TyId {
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

    pub(super) fn demand_type(&mut self, ty: TyId, kind: KindId, span: Span) -> Result<(), Diagnostic> {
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

    pub(super) fn underapplied(&self, ty: TyId) -> Option<Error> {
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

    pub(super) fn arity_of(&self, name: &str, span: Span) -> Result<usize, Diagnostic> {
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

    pub(super) fn arity_error(&self, span: Span, name: &str, arity: usize) -> Diagnostic {
        self.error(
            span,
            Error::TypeConstructorArity {
                name: name.to_string(),
                count: arity,
            },
        )
    }

    pub(super) fn named_tail(&mut self, scope: &mut Scope, name: &str) -> StackId {
        if let Some(id) = scope.tails.get(name) {
            return *id;
        }
        self.fresh_tail(scope, name, true)
    }

    pub(super) fn fresh_tail(&mut self, scope: &mut Scope, name: &str, skolem: bool) -> StackId {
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

}

/// Free type variables in a scheme, in source order. Stack and effect tails
/// are not included: those names live in other spaces.
pub(super) fn collect_scheme_vars(scheme: &Scheme, names: &mut Vec<String>) {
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
pub(super) fn collect_ty_vars(ty: &Type, names: &mut Vec<String>) {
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

