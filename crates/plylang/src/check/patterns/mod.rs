//! Pattern matching for equation clauses. Patterns inspect and narrow stack
//! slots without mutating the stack: every matched slot stays in place.

mod exhaust;
mod shape;

use std::collections::HashMap;

use crate::anf::ShapeTest;
use crate::ast::{Clause, Pattern};
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;

use super::{Checker, Refinement, StackId, Subst, TyId, TyNode};

pub(in crate::check) struct ClauseInfo {
    /// One entry per matched stack slot, bottom to top: the slot type and its
    /// optional recursive constructor refinement.
    pub slots: Vec<(TyId, Option<Refinement>)>,
    /// Signature variables this arm learned. Not applied to the live skolems.
    pub subst: HashMap<TyId, TyId>,
}

pub(in crate::check) struct PreparedClauses {
    pub rest: StackId,
    pub slots: Vec<TyId>,
    pub infos: Vec<ClauseInfo>,
}

pub(in crate::check) struct CtorShape {
    pub fields: Vec<TyId>,
    pub names: Vec<Option<String>>,
    pub newtype: bool,
    /// Tag stored on the value. A renamed pattern still matches the defining name.
    pub tag: String,
}

/// A pattern is a service-class test, or it is some other pattern.
pub(in crate::check) enum CheckDecision {
    Use(ShapeTest),
    NotCheck,
}

impl Checker {
    pub(in crate::check) fn check_match_clauses(
        &mut self,
        clauses: &[Clause],
        input: StackId,
        output: StackId,
        report: Span,
    ) -> Result<StackId, Diagnostic> {
        let collect_all = self.recording_sites && !self.recording;
        let (prepared, exhaust_err) = if collect_all {
            self.prepare_clauses_recovering(clauses, input, report)?
        } else {
            (self.prepare_clauses(clauses, input, report)?, None)
        };
        let mut errors: Vec<Diagnostic> = Vec::new();
        if let Some(error) = exhaust_err {
            errors.push(error);
        }
        for (clause, info) in clauses.iter().zip(&prepared.infos) {
            if let Err(error) = self.check_clause(clause, info, prepared.rest, output) {
                if collect_all {
                    errors.push(error);
                } else {
                    return Err(error);
                }
            }
        }
        if let Some(last) = errors.pop() {
            // Push earlier errors first so `self.body_errors` stays in exact
            // priority order when the caller appends the returned `Err(last)`.
            self.body_errors.extend(errors);
            return Err(last);
        }
        Ok(output)
    }

    /// One arm against the signature, with this arm's variables filled in.
    /// The live skolems stay as the caller sees them.
    fn check_clause(
        &mut self,
        clause: &Clause,
        info: &ClauseInfo,
        rest: StackId,
        output: StackId,
    ) -> Result<(), Diagnostic> {
        let subst = arm_subst(&info.subst);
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
        let mut arm = self.copy_stack(rest, &subst, &mut memo);
        for (ty, refine) in &info.slots {
            let ty = self.copy_ty(*ty, &subst, &mut memo);
            arm = self.stack_cons(arm, ty);
            if let Some(refine) = refine {
                self.note_refine(arm, refine.clone());
            }
        }
        let type_mark = self.enter_local_scope(HashMap::new());
        let checked = self.check_terms(&clause.body, arm);
        let scope_ok =
            self.leave_local_scope(type_mark, checked.as_ref().ok().copied(), clause.span);
        let checked = match checked {
            Ok(checked) => {
                if let Err(error) = scope_ok {
                    self.assumptions = saved;
                    return Err(error);
                }
                checked
            }
            Err(error) => {
                self.assumptions = saved;
                return Err(error);
            }
        };
        let expected = self.copy_stack(output, &subst, &mut memo);
        let unified = self
            .unify_stack(checked, expected)
            .map_err(|message| self.error(clause.span, message));
        self.assumptions = saved;
        unified
    }

    /// Type-check every pattern and decide coverage. Both `check` and `javascript`
    /// call this: lowering never goes through `check_bodies`.
    pub(in crate::check) fn prepare_clauses(
        &mut self,
        clauses: &[Clause],
        input: StackId,
        report: Span,
    ) -> Result<PreparedClauses, Diagnostic> {
        let (prepared, exhaust_err) = self.prepare_clauses_recovering(clauses, input, report)?;
        if let Some(error) = exhaust_err {
            return Err(error);
        }
        Ok(prepared)
    }

    fn prepare_clauses_recovering(
        &mut self,
        clauses: &[Clause],
        input: StackId,
        report: Span,
    ) -> Result<(PreparedClauses, Option<Diagnostic>), Diagnostic> {
        let count = clauses[0].patterns.len();
        if count == 0 {
            return Err(self.error(clauses[0].span, Error::ExpectedPattern));
        }
        for clause in clauses.iter().skip(1) {
            if clause.patterns.len() != count {
                return Err(self.error(clause.span, Error::ExpectedPatternCount(count)));
            }
        }
        let (rest, slots) = self.take_top(input, count, clauses[0].span)?;
        let mut infos = Vec::new();
        for clause in clauses {
            let mut slot_infos = Vec::with_capacity(slots.len());
            let mut subst = HashMap::new();
            for (pattern, ty) in clause.patterns.iter().zip(&slots) {
                let refine = self.check_pattern(pattern, *ty, clause.span, &mut subst)?;
                slot_infos.push((*ty, refine));
            }
            infos.push(ClauseInfo {
                slots: slot_infos,
                subst,
            });
        }
        let exhaust_err = self.exhaust(clauses, &slots, report).err();
        Ok((PreparedClauses { rest, slots, infos }, exhaust_err))
    }

    fn take_top(
        &mut self,
        stack: StackId,
        count: usize,
        span: Span,
    ) -> Result<(StackId, Vec<TyId>), Diagnostic> {
        let mut current = stack;
        let mut top_first = Vec::with_capacity(count);
        for _ in 0..count {
            let (rest, ty) = self.pop_slot(current, span)?;
            top_first.push(ty);
            current = rest;
        }
        top_first.reverse();
        Ok((current, top_first))
    }

    /// Type-check a pattern against `ty`, recording host type narrowings in `subst`
    /// and returning any recursive constructor refinement learned for this slot.
    fn check_pattern(
        &mut self,
        pattern: &Pattern,
        ty: TyId,
        span: Span,
        subst: &mut HashMap<TyId, TyId>,
    ) -> Result<Option<Refinement>, Diagnostic> {
        match pattern {
            Pattern::Wild => Ok(None),
            Pattern::Lit(lit) => {
                let need = self.lit_ty(lit);
                self.unify_ty(ty, need)
                    .map_err(|message| self.error(span, message))?;
                Ok(None)
            }
            Pattern::Unpack(name) => match self.ctor_shape(name, ty, span) {
                Ok(shape) => Ok(Some(Refinement {
                    tag: shape.tag,
                    fields: vec![None; shape.fields.len()],
                })),
                Err(error) => match self.decide_check(pattern, span)? {
                    CheckDecision::Use(shape) => {
                        self.match_host(ty, &shape, span, subst)?;
                        Ok(None)
                    }
                    CheckDecision::NotCheck => Err(error),
                },
            },
            Pattern::Ctor(name, patterns) => {
                let shape = match self.ctor_shape(name, ty, span) {
                    Ok(shape) => shape,
                    Err(error) => match self.decide_check(pattern, span)? {
                        CheckDecision::Use(shape) => {
                            self.match_host(ty, &shape, span, subst)?;
                            return Ok(None);
                        }
                        CheckDecision::NotCheck => return Err(error),
                    },
                };
                if patterns.len() != shape.fields.len() {
                    if patterns.is_empty() {
                        return Err(self.error(span, Error::PatternForm(name.to_string())));
                    }
                    return Err(self.error(
                        span,
                        Error::PatternArity {
                            name: name.to_string(),
                            count: shape.fields.len(),
                        },
                    ));
                }
                let mut field_refs = Vec::with_capacity(shape.fields.len());
                for (pat, field) in patterns.iter().zip(&shape.fields) {
                    field_refs.push(self.check_pattern(pat, *field, span, subst)?);
                }
                Ok(Some(Refinement {
                    tag: shape.tag,
                    fields: field_refs,
                }))
            }
            Pattern::Array(patterns) => {
                let elem = self.array_elem(ty, span)?;
                for pat in patterns {
                    self.check_pattern(pat, elem, span, subst)?;
                }
                Ok(None)
            }
        }
    }

    /// Element type of an array pattern. A flexible slot becomes `(Array _)`.
    pub(in crate::check) fn array_elem(&mut self, ty: TyId, span: Span) -> Result<TyId, Diagnostic> {
        let found = self.expose(ty);
        if let TyNode::Ctor(name, args) = self.tys[found.0 as usize].clone() {
            if name == "Array" && args.len() == 1 {
                return Ok(args[0]);
            }
        }
        let elem = self.ty_var();
        let arr = self.ty_ctor("Array", vec![elem]);
        self.unify_ty(ty, arr)
            .map_err(|message| self.error(span, message))?;
        Ok(self.find_ty(elem))
    }

    /// Field types of `name` applied to `ty`, the field names, and whether the data is a newtype.
    pub(in crate::check) fn ctor_shape(
        &mut self,
        name: &str,
        ty: TyId,
        span: Span,
    ) -> Result<CtorShape, Diagnostic> {
        let ty = self.expose(ty);
        let (data_name, args) = match self.tys[ty.0 as usize].clone() {
            TyNode::Ctor(data_name, args) => (data_name, args),
            TyNode::Var => {
                let Some(cw) = self.ctor_words.get(name) else {
                    return Err(self.error(span, Error::ExpectedDataType(self.show_ty(ty))));
                };
                let data_name = cw.type_name.clone();
                let Some(data) = self.datas.get(&data_name).cloned() else {
                    return Err(self.error(span, Error::ExpectedDataType(self.show_ty(ty))));
                };
                let args: Vec<TyId> = data.params.iter().map(|_| self.ty_var()).collect();
                let expected = self.ty_ctor(&data_name, args.clone());
                self.unify_ty(ty, expected)
                    .map_err(|message| self.error(span, message))?;
                (data_name, args)
            }
            _ => {
                return Err(self.error(span, Error::ExpectedDataType(self.show_ty(ty))));
            }
        };
        let Some(data) = self.datas.get(&data_name).cloned() else {
            return Err(self.error(span, Error::ExpectedDataType(self.show_ty(ty))));
        };
        if args.len() != data.params.len() {
            return Err(self.error(span, Error::ExpectedDataType(self.show_ty(ty))));
        }
        let written = name.to_string();
        let name = self.canonical(name).to_string();
        let Some(ctor) = data.ctors.iter().find(|ctor| ctor.name == name) else {
            return Err(self.error(
                span,
                Error::ConstructorNotOf {
                    name: written,
                    type_name: data_name.to_string(),
                },
            ));
        };
        if let Err(error) = self.constructor_open(&data_name, &written) {
            return Err(self.error(span, error));
        }
        let fields = self.instantiate_fields(&data.params, &args, &ctor.fields);
        Ok(CtorShape {
            fields,
            names: ctor.names.clone(),
            newtype: data.newtype,
            tag: name,
        })
    }
}

pub(in crate::check) fn arm_subst(map: &HashMap<TyId, TyId>) -> Subst {
    Subst {
        ty: map.clone(),
        stack: HashMap::new(),
        effect: HashMap::new(),
    }
}
