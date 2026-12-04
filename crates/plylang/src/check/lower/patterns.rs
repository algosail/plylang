use std::collections::HashMap;

use crate::anf::{Access, Choice, Cond, Expr, Let, LocalId, PatTest, ShapeTest, Value};
use crate::ast::{Lit, Pattern};
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;

use super::super::patterns::{arm_subst, CheckDecision};
use super::super::{Checker, Memo, SemConstraint, StackId, StackNode, Subst, TyId};
use super::{drain_results_as, Frame, Operand};

impl Checker {
    pub(super) fn lower_clauses(
        &mut self,
        clauses: &[crate::ast::Clause],
        span: Span,
        input: StackId,
        output: StackId,
        frame: &mut Frame,
    ) -> Result<StackId, Diagnostic> {
        let prepared = self.prepare_clauses(clauses, input, span)?;
        let operands = frame.pop_n(self, prepared.slots.len());
        let mut roots = Vec::with_capacity(operands.len());
        for operand in operands {
            roots.push(frame.force(self, operand)?);
        }
        let below = frame.stack.clone();
        let mut choices = Vec::new();
        let mut arm_diverged = Vec::new();
        for (clause, info) in clauses.iter().zip(&prepared.infos) {
            let mut conds = Vec::new();
            let mut learned = HashMap::new();
            for (pattern, (ty, root)) in clause
                .patterns
                .iter()
                .zip(prepared.slots.iter().copied().zip(&roots))
            {
                self.lower_pattern(pattern, ty, *root, &[], &mut conds, &mut learned, clause.span)?;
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
            let mut arm_stack = self.copy_refined_stack(prepared.rest, &subst, &mut memo);
            let mut arm = Frame {
                stack: below.clone(),
                params: Vec::new(),
                flexible: false,
                lets: Vec::new(),
                env: frame.env.clone(),
                diverged: false,
            };
            for ((ty, refine), root) in info.slots.iter().zip(&roots) {
                let ty = self.copy_ty(*ty, &subst, &mut memo);
                self.note_fn(*root, ty);
                arm_stack = self.stack_cons(arm_stack, ty);
                if let Some(refine) = refine {
                    self.note_refine(arm_stack, refine.clone());
                }
                arm.stack.push(Operand::Local(*root));
            }
            arm.env.push(HashMap::new());
            let scope_mark = self.enter_local_scope(HashMap::new());
            let checked = self.lower_terms(&clause.body, arm_stack, &mut arm);
            let scope_ok =
                self.leave_local_scope(scope_mark, checked.as_ref().ok().copied(), clause.span);
            let checked = match checked.and_then(|s| scope_ok.map(|()| s)) {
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
            let result = if arm.diverged {
                Vec::new()
            } else {
                drain_results_as(self, &mut arm, expected)?
            };
            arm_diverged.push(arm.diverged);
            choices.push(Choice {
                conds,
                body: Expr {
                    lets: arm.lets,
                    result,
                },
            });
        }
        let mut width: Option<usize> = None;
        let mut all_diverged = !choices.is_empty();
        for (choice, &diverged) in choices.iter().zip(&arm_diverged) {
            if !diverged {
                all_diverged = false;
                match width {
                    None => width = Some(choice.body.result.len()),
                    Some(expected_width) if choice.body.result.len() != expected_width => {
                        panic!(
                            "clauses produced {} and {expected_width} values",
                            choice.body.result.len()
                        );
                    }
                    Some(_) => {}
                }
            }
        }
        let width = width.unwrap_or(0);
        let binds = self.fresh_vec(width);
        frame.lets.push(Let {
            binds: binds.clone(),
            value: Value::Choose { arms: choices },
        });
        if all_diverged {
            frame.stack.clear();
            frame.diverged = true;
            return Ok(output);
        }
        frame.stack = binds.into_iter().map(Operand::Local).collect();
        self.note_produced(output, width, frame);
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

    pub(in crate::check) fn carry_refinements(&mut self, mut from: StackId, mut to: StackId) {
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

    /// Emit runtime guard conditions and record host type narrowings in `learned`.
    /// Patterns never modify `arm.stack` or introduce bindings.
    pub(super) fn lower_pattern(
        &mut self,
        pattern: &Pattern,
        ty: TyId,
        root: LocalId,
        steps: &[Access],
        conds: &mut Vec<Cond>,
        learned: &mut HashMap<TyId, TyId>,
        span: Span,
    ) -> Result<(), Diagnostic> {
        match pattern {
            Pattern::Wild => Ok(()),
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
                    Ok(())
                }
                Err(error) => match self.decide_check(pattern, span)? {
                    CheckDecision::Use(shape) => {
                        self.lower_host_cond(ty, &shape, root, steps, conds, learned, span)
                    }
                    CheckDecision::NotCheck => Err(error),
                },
            },
            Pattern::Ctor(name, patterns) => {
                let shape = match self.ctor_shape(name, ty, span) {
                    Ok(shape) => shape,
                    Err(error) => match self.decide_check(pattern, span)? {
                        CheckDecision::Use(shape) => {
                            return self.lower_host_cond(
                                ty, &shape, root, steps, conds, learned, span,
                            );
                        }
                        CheckDecision::NotCheck => return Err(error),
                    },
                };
                if patterns.len() != shape.fields.len() {
                    return Err(self.error(span, Error::PatternForm(name.to_string())));
                }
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
                for (index, (pat, field)) in patterns.iter().zip(shape.fields).enumerate() {
                    let mut child = steps.to_vec();
                    if !newtype {
                        child.push(Self::field_step(index, width, names.get(index)));
                    }
                    self.lower_pattern(pat, field, root, &child, conds, learned, span)?;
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
                for (index, pat) in patterns.iter().enumerate() {
                    let mut child = steps.to_vec();
                    child.push(Access::Index(index));
                    self.lower_pattern(pat, elem, root, &child, conds, learned, span)?;
                }
                Ok(())
            }
        }
    }

    fn lower_host_cond(
        &mut self,
        ty: TyId,
        shape: &ShapeTest,
        root: LocalId,
        steps: &[Access],
        conds: &mut Vec<Cond>,
        learned: &mut HashMap<TyId, TyId>,
        span: Span,
    ) -> Result<(), Diagnostic> {
        if let Some(test) = self.match_host(ty, shape, span, learned)? {
            conds.push(Cond {
                root,
                steps: steps.to_vec(),
                test: PatTest::Shape(self.plant_shape(&test)),
            });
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

fn pat_test(lit: &Lit) -> PatTest {
    match lit {
        Lit::Bool(value) => PatTest::Bool(*value),
        Lit::Int(lexeme) => PatTest::Int(lexeme.clone()),
        Lit::Number(lexeme) => PatTest::Number(lexeme.clone()),
        Lit::String(value) => PatTest::String(value.clone()),
        Lit::Unit => PatTest::Undefined,
    }
}

fn pat_tag(name: &str) -> PatTest {
    PatTest::Tag(name.to_string())
}
