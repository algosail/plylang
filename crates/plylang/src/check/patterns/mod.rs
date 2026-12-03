//! Pattern matching for equation clauses on a word. Patterns line up with the
//! signature: the leftmost pattern is the deepest of the matched slots, the
//! rightmost is the top. A name is a local; `_` matches any slot and leaves the value.

mod exhaust;
mod shape;

use std::collections::HashMap;

use crate::anf::ShapeTest;
use crate::ast::{Clause, Def, Pattern};
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;

use super::{Checker, StackId, Subst, TyId, TyNode};

pub(in crate::check) struct ClauseInfo {
    pub binds: Vec<(String, TyId)>,
    /// Values the pattern puts back, and the constructor a kept value is narrowed to.
    /// A shape test has no constructor. The types here are the signature's types.
    /// [`ClauseInfo::subst`] rewrites them for this arm only.
    pub pushes: Vec<(TyId, Option<String>)>,
    /// Signature variables this arm learned. Not applied to the live skolems.
    pub subst: HashMap<TyId, TyId>,
}

/// How `(Name …)` lines up with the constructor's fields.
pub(in crate::check) enum FieldMatch {
    /// Zip patterns with fields in declaration order. A nullary `(None)` is this.
    Positional,
    /// Each pattern is a bind. The index is that pattern's field.
    Named(Vec<usize>),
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

/// One field of a grouped constructor pattern.
pub(in crate::check) enum SlotPat<'a> {
    Plain(&'a Pattern),
    /// A parenthesized type, then a name, `_`, or `..`.
    Test {
        ty: &'a Pattern,
        bind: &'a Pattern,
    },
}

/// The type the binder has, and the witness to emit. `test` is absent when the
/// field is already that type.
pub(in crate::check) struct TypeWitness {
    pub ty: TyId,
    pub test: Option<ShapeTest>,
}

/// A pattern is a service-class test, or it is some other pattern.
pub(in crate::check) enum CheckDecision {
    Use(ShapeTest),
    NotCheck,
}


impl Checker {
    pub(in crate::check) fn check_clauses(
        &mut self,
        def: &Def,
        input: StackId,
        output: StackId,
    ) -> Result<StackId, Diagnostic> {
        let prepared = self.prepare_clauses(&def.clauses, input, def.name_span)?;
        for (clause, info) in def.clauses.iter().zip(&prepared.infos) {
            self.check_clause(clause, info, prepared.rest, output)?;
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
        for (ty, ctor) in &info.pushes {
            let ty = self.copy_ty(*ty, &subst, &mut memo);
            arm = self.stack_cons(arm, ty);
            if let Some(ctor) = ctor {
                self.note_refine(arm, ctor);
            }
        }
        let mut frame = HashMap::new();
        for (name, ty) in &info.binds {
            let ty = self.copy_ty(*ty, &subst, &mut memo);
            frame.insert(name.clone(), self.binding_scheme(ty));
        }
        self.locals.push(frame);
        let checked = self.check_terms(&clause.body, arm);
        self.locals.pop();
        let checked = match checked {
            Ok(checked) => checked,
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
            let mut binds = Vec::new();
            let mut pushes = Vec::new();
            let mut subst = HashMap::new();
            for (pattern, ty) in clause.patterns.iter().zip(&slots) {
                if matches!(pattern, Pattern::Wild) {
                    pushes.push((*ty, None));
                    continue;
                }
                self.pattern_effect(
                    pattern,
                    *ty,
                    clause.span,
                    &mut binds,
                    &mut pushes,
                    &mut subst,
                )?;
            }
            infos.push(ClauseInfo {
                binds,
                pushes,
                subst,
            });
        }
        self.exhaust(clauses, &slots, report)?;
        Ok(PreparedClauses { rest, slots, infos })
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

    /// The name is not a word, and the slot is already off the stack. The note is
    /// the type alone: a hidden tail under it prints as nothing.
    pub(super) fn note_pattern_bind(&mut self, span: Span, ty: TyId) {
        let tail = self.stack_rigid("");
        let stack = self.stack_cons(tail, ty);
        self.sites.push(super::RawSite {
            span,
            before: stack,
            after: None,
            here: None,
        });
    }

    fn pattern_effect(
        &mut self,
        pattern: &Pattern,
        ty: TyId,
        span: Span,
        binds: &mut Vec<(String, TyId)>,
        pushes: &mut Vec<(TyId, Option<String>)>,
        subst: &mut HashMap<TyId, TyId>,
    ) -> Result<(), Diagnostic> {
        match pattern {
            // A field `_` is not a stack slot. The slot form is restored in `prepare_clauses`.
            Pattern::Wild => Ok(()),
            Pattern::Spill => Err(self.error(span, Error::ExpectedPattern)),
            Pattern::Bind(name_span, name) => {
                if binds.iter().any(|(bound, _)| bound == name) {
                    return Err(self.error(span, Error::DuplicateDefinition(name.to_string())));
                }
                binds.push((name.clone(), ty));
                self.note_pattern_bind(*name_span, ty);
                Ok(())
            }
            Pattern::Lit(lit) => {
                let need = self.lit_ty(lit);
                self.unify_ty(ty, need)
                    .map_err(|message| self.error(span, message))?;
                Ok(())
            }
            Pattern::Unpack(name) => match self.ctor_shape(name, ty, span) {
                Ok(shape) => {
                    pushes.push((ty, Some(shape.tag)));
                    Ok(())
                }
                Err(error) => match self.decide_check(pattern, span)? {
                    CheckDecision::Use(_) => self.effect_host(pattern, ty, span, pushes, subst),
                    CheckDecision::NotCheck => Err(error),
                },
            },
            Pattern::Open(name) => {
                let shape = self.ctor_shape(name, ty, span)?;
                for field in shape.fields {
                    pushes.push((field, None));
                }
                Ok(())
            }
            Pattern::Ctor(name, patterns) => {
                let shape = match self.ctor_shape(name, ty, span) {
                    Ok(shape) => shape,
                    Err(error) => match self.decide_check(pattern, span)? {
                        CheckDecision::Use(_) => {
                            return self.effect_host(pattern, ty, span, pushes, subst);
                        }
                        CheckDecision::NotCheck => return Err(error),
                    },
                };
                if let Some(groups) = group_type_tests(patterns, shape.fields.len()) {
                    if self.type_test_heads(&groups) {
                        return self.effect_type_tests(&shape, &groups, span, binds, pushes, subst);
                    }
                }
                match self.ctor_match(name, &shape, patterns, span)? {
                    FieldMatch::Positional => {
                        for (pattern, field) in patterns.iter().zip(&shape.fields) {
                            self.pattern_effect(pattern, *field, span, binds, pushes, subst)?;
                        }
                    }
                    FieldMatch::Named(indexes) => {
                        for (pattern, index) in patterns.iter().zip(&indexes) {
                            self.pattern_effect(
                                pattern,
                                shape.fields[*index],
                                span,
                                binds,
                                pushes,
                                subst,
                            )?;
                        }
                    }
                }
                Ok(())
            }
            Pattern::Array(patterns) => {
                let elem = self.array_elem(ty, span)?;
                for pattern in patterns {
                    self.pattern_effect(pattern, elem, span, binds, pushes, subst)?;
                }
                Ok(())
            }
        }
    }

    /// A shape test leaves the value. The signature variables are recorded in `subst`.
    fn effect_host(
        &mut self,
        pattern: &Pattern,
        ty: TyId,
        span: Span,
        pushes: &mut Vec<(TyId, Option<String>)>,
        subst: &mut HashMap<TyId, TyId>,
    ) -> Result<(), Diagnostic> {
        let CheckDecision::Use(shape) = self.decide_check(pattern, span)? else {
            return Err(self.error(span, Error::ExpectedPattern));
        };
        self.match_host(ty, &shape, span, subst)?;
        pushes.push((ty, None));
        Ok(())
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

    /// `(Name)` with fields is an error. A full list of patterns is positional,
    /// such as `(Person l0 l1)` and `(Sent _ headers _ _ _)`.
    /// A full list of distinct field names, and any shorter list of names, binds
    /// those fields. Order does not matter. An unknown name is `no field`.
    pub(in crate::check) fn ctor_match(
        &self,
        name: &str,
        shape: &CtorShape,
        patterns: &[Pattern],
        span: Span,
    ) -> Result<FieldMatch, Diagnostic> {
        if patterns.is_empty() {
            if shape.fields.is_empty() {
                return Ok(FieldMatch::Positional);
            }
            return Err(self.error(span, Error::PatternForm(name.to_string())));
        }
        // `..` here was not the binder of a type test. `(Pair (Num) ..)` is this.
        if patterns
            .iter()
            .any(|pattern| matches!(pattern, Pattern::Spill))
        {
            return Err(self.error(span, Error::PatternForm(name.to_string())));
        }
        let all_binds = patterns
            .iter()
            .all(|pattern| matches!(pattern, Pattern::Bind(..)));
        let all_named = shape.names.iter().all(|field| field.is_some());
        let by_name = all_binds
            && all_named
            && (patterns.len() != shape.fields.len() || binds_name_fields(patterns, &shape.names));
        if by_name {
            let mut indexes = Vec::with_capacity(patterns.len());
            for pattern in patterns {
                let Pattern::Bind(_, field) = pattern else {
                    return Err(self.error(span, Error::PatternForm(name.to_string())));
                };
                let Some(index) = shape
                    .names
                    .iter()
                    .position(|have| have.as_deref() == Some(field.as_str()))
                else {
                    return Err(self.error(
                        span,
                        Error::NoSuchField {
                            type_name: name.to_string(),
                            name: field.clone(),
                        },
                    ));
                };
                indexes.push(index);
            }
            return Ok(FieldMatch::Named(indexes));
        }
        if patterns.len() == shape.fields.len() {
            return Ok(FieldMatch::Positional);
        }
        if all_binds {
            let count = shape.fields.len();
            return Err(self.error(
                span,
                Error::PatternArity {
                    name: name.to_string(),
                    count,
                },
            ));
        }
        Err(self.error(span, Error::PatternForm(name.to_string())))
    }

}

/// `(Some (Array Num) items)` is two patterns for one field: a parenthesized
/// type, then a name, `_`, or `..`. Grouping runs only when the counts differ, so
/// `(Person (Some name) age)` stays two positional fields.
pub(in crate::check) fn group_type_tests<'a>(
    patterns: &'a [Pattern],
    slots: usize,
) -> Option<Vec<SlotPat<'a>>> {
    if patterns.len() == slots {
        return None;
    }
    let grouped = partition_slots(patterns, slots)?;
    if grouped
        .iter()
        .any(|slot| matches!(slot, SlotPat::Test { .. }))
    {
        Some(grouped)
    } else {
        None
    }
}

fn partition_slots<'a>(patterns: &'a [Pattern], slots: usize) -> Option<Vec<SlotPat<'a>>> {
    if slots == 0 {
        return if patterns.is_empty() {
            Some(Vec::new())
        } else {
            None
        };
    }
    if patterns.len() < slots {
        return None;
    }
    if patterns.len() > slots {
        if let Some(head) = type_test_at(patterns) {
            if let Some(mut rest) = partition_slots(&patterns[2..], slots - 1) {
                rest.insert(0, head);
                return Some(rest);
            }
        }
    }
    let mut rest = partition_slots(&patterns[1..], slots - 1)?;
    rest.insert(0, SlotPat::Plain(&patterns[0]));
    Some(rest)
}

fn type_test_at<'a>(patterns: &'a [Pattern]) -> Option<SlotPat<'a>> {
    let (head, tail) = patterns.split_first()?;
    let Pattern::Ctor(_, _) = head else {
        return None;
    };
    let (bind, _) = tail.split_first()?;
    if matches!(bind, Pattern::Bind(..) | Pattern::Wild | Pattern::Spill) {
        Some(SlotPat::Test { ty: head, bind })
    } else {
        None
    }
}

/// Every bind is a different field of this constructor.
fn binds_name_fields(patterns: &[Pattern], names: &[Option<String>]) -> bool {
    let mut seen = std::collections::HashSet::new();
    for pattern in patterns {
        let Pattern::Bind(_, name) = pattern else {
            return false;
        };
        if !names
            .iter()
            .any(|field| field.as_deref() == Some(name.as_str()))
        {
            return false;
        }
        if !seen.insert(name.as_str()) {
            return false;
        }
    }
    true
}


pub(in crate::check) fn arm_subst(map: &HashMap<TyId, TyId>) -> Subst {
    Subst {
        ty: map.clone(),
        stack: HashMap::new(),
        effect: HashMap::new(),
    }
}
