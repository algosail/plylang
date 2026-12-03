use std::collections::HashMap;

use crate::anf::{Access, Choice, Cond, Expr, Let, LocalId, PatTest, Value};
use crate::ast::{Lit, Pattern};
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;

use super::super::patterns::{arm_subst, group_type_tests, CheckDecision, CtorShape, FieldMatch, SlotPat};
use super::super::{Checker, Memo, SemConstraint, SemScheme, StackId, StackNode, Subst, TyId};
use super::{drain_results_as, Frame, Operand};

impl Checker {
    pub(super) fn lower_clauses(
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
            let subst = arm_subst(&learned);
            let saved = self.assumptions.clone();
            let mut memo = Memo::default();
            self.assumptions = saved
                .iter()
                .map(|constraint| SemConstraint {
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
    pub(super) fn copy_refined_stack(
        &mut self,
        id: StackId,
        subst: &Subst,
        memo: &mut Memo,
    ) -> StackId {
        let from = self.find_stack(id);
        let to = self.copy_stack(from, subst, memo);
        self.carry_refinements(from, to);
        to
    }

    pub(super) fn carry_refinements(&mut self, mut from: StackId, mut to: StackId) {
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
    pub(super) fn binding_top(&self, scheme: &SemScheme) -> TyId {
        match &self.stacks[self.find_stack(scheme.output).0 as usize] {
            StackNode::Cons(_, ty) => *ty,
            _ => panic!("pattern binding has no value"),
        }
    }

    pub(super) fn lower_pattern(
        &mut self,
        pattern: &Pattern,
        ty: TyId,
        root: LocalId,
        steps: &[Access],
        conds: &mut Vec<Cond>,
        binds: &mut HashMap<String, LocalId>,
        schemes: &mut HashMap<String, SemScheme>,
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
                    CheckDecision::Use(_) => self.lower_host(
                        pattern, ty, root, steps, conds, learned, arm_stack, arm, span,
                    ),
                    CheckDecision::NotCheck => Err(error),
                },
            },
            Pattern::Open(name) => {
                self.spill_ctor(name, ty, root, steps, conds, arm_stack, arm, span)
            }
            Pattern::Ctor(name, patterns) => {
                let shape = match self.ctor_shape(name, ty, span) {
                    Ok(shape) => shape,
                    Err(error) => match self.decide_check(pattern, span)? {
                        CheckDecision::Use(_) => {
                            return self.lower_host(
                                pattern, ty, root, steps, conds, learned, arm_stack, arm, span,
                            );
                        }
                        CheckDecision::NotCheck => return Err(error),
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
    pub(super) fn lower_type_tests(
        &mut self,
        shape: &CtorShape,
        groups: &[SlotPat],
        root: LocalId,
        steps: &[Access],
        conds: &mut Vec<Cond>,
        binds: &mut HashMap<String, LocalId>,
        schemes: &mut HashMap<String, SemScheme>,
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
    pub(super) fn lower_host(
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
        let CheckDecision::Use(shape) = self.decide_check(pattern, span)? else {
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
    pub(super) fn spill_ctor(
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
    pub(super) fn field_step(index: usize, width: usize, name: Option<&Option<String>>) -> Access {
        match name.cloned().flatten() {
            Some(name) => Access::Prop(name),
            None => Access::Field { index, width },
        }
    }

    /// Follow constructor fields and array indexes. An empty path is the root local itself.
    pub(super) fn materialize(&mut self, frame: &mut Frame, root: LocalId, steps: &[Access]) -> LocalId {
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

