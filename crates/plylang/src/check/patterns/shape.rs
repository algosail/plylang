use std::collections::{HashMap, HashSet};

use crate::anf::{ParamTest, ShapeTest};
use crate::ast::Pattern;
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;

use super::super::{Checker, StackId, StackNode, TyId, TyNode};
use super::{CheckDecision, CtorShape, SlotPat, TypeWitness};

/// The part of a pattern `Nullary`, `Unary`, or `Binary` can read.
/// A spill or a literal is absent.
enum CheckView<'a> {
    /// `Num` or `Array`.
    Unpack(&'a str),
    /// `(Num)`. `(Array)` is an arity error, not this check.
    Nullary(&'a str),
    /// `(Array Num)`, `(Array _)`, `(Map Str Num)`.
    Applied { name: &'a str, args: &'a [Pattern] },
}

/// One service instance whose head is the unsaturated constructor.
struct OpenCheck {
    pub(super) ctor: String,
    pub(super) arity: usize,
    word: String,
    origin: String,
    /// Parameter words, in index order. `checkUnary_1` is index 0.
    params: Vec<(String, String)>,
}

/// Constructor of a visible service head.
pub(super) struct OpenHead {
    pub(super) ctor: String,
    pub(super) arity: usize,
}

/// One named parameter of a service pattern.
#[derive(Clone, Debug)]
pub(super) struct SeenParam {
    pub(super) index: usize,
    pub(super) inner: Box<SeenCheck>,
}

/// A service pattern already accepted on a variable slot.
#[derive(Clone, Debug)]
pub(super) struct SeenCheck {
    pub(super) ctor: String,
    pub(super) params: Vec<SeenParam>,
}

/// The class a head of this arity implements. Arity above two has none.
#[derive(Clone, Copy)]
struct Service {
    class: &'static str,
    method: &'static str,
    params: &'static [&'static str],
}

fn service_for(arity: usize) -> Option<Service> {
    match arity {
        0 => Some(Service {
            class: "Nullary",
            method: "checkNullary",
            params: &[],
        }),
        1 => Some(Service {
            class: "Unary",
            method: "checkUnary",
            params: &["checkUnary_1"],
        }),
        2 => Some(Service {
            class: "Binary",
            method: "checkBinary",
            params: &["checkBinary_1", "checkBinary_2"],
        }),
        _ => None,
    }
}

impl<'a> CheckView<'a> {
    fn name(&self) -> &'a str {
        match self {
            CheckView::Unpack(name) | CheckView::Nullary(name) => name,
            CheckView::Applied { name, .. } => name,
        }
    }

    /// The pattern names a parameter, such as `(Hub Num)`. `_` and a binder do not.
    fn names_parameter(&self) -> bool {
        match self {
            CheckView::Applied { args, .. } => args
                .iter()
                .any(|arg| !matches!(arg, Pattern::Wild | Pattern::Bind(..))),
            _ => false,
        }
    }
}


impl Checker {
    /// `(Some (Array Num) items)` binds `items` at the field. The arm's
    /// substitution turns that field into `(Array Num)`. The live skolem stays.
    pub(super) fn effect_type_tests(
        &mut self,
        shape: &CtorShape,
        groups: &[SlotPat],
        span: Span,
        binds: &mut Vec<(String, TyId)>,
        pushes: &mut Vec<(TyId, Option<String>)>,
        subst: &mut HashMap<TyId, TyId>,
    ) -> Result<(), Diagnostic> {
        for (index, group) in groups.iter().enumerate() {
            match group {
                SlotPat::Plain(pattern) => {
                    self.pattern_effect(pattern, shape.fields[index], span, binds, pushes, subst)?;
                }
                SlotPat::Test { ty, bind } => {
                    let witness = self.check_type_test(ty, shape.fields[index], span, subst)?;
                    self.bind_type_test(bind, witness.ty, span, binds, pushes)?;
                }
            }
        }
        Ok(())
    }

    /// A parenthesized type, then the name of that value. `test` is absent when
    /// the field is already that type. The bound type is the field, so the arm
    /// substitution and the name stay one variable.
    pub(in crate::check) fn check_type_test(
        &mut self,
        pattern: &Pattern,
        field: TyId,
        span: Span,
        subst: &mut HashMap<TyId, TyId>,
    ) -> Result<TypeWitness, Diagnostic> {
        if let CheckDecision::Use(shape) = self.decide_check(pattern, span)? {
            let exposed = self.expose(field);
            if matches!(self.tys[exposed.0 as usize], TyNode::Ctor(..)) {
                let pattern_ty = self.pattern_type(pattern, span)?;
                if !self.types_overlap(field, pattern_ty) {
                    return Err(self.error(span, self.ty_mismatch(pattern_ty, field)));
                }
            }
            let test = self.match_host(field, &shape, span, subst)?;
            return Ok(TypeWitness { ty: field, test });
        }
        let ty = self.pattern_type(pattern, span)?;
        if !self.types_overlap(field, ty) {
            return Err(self.error(span, self.ty_mismatch(ty, field)));
        }
        if self.same_ground(field, ty) {
            return Ok(TypeWitness { ty, test: None });
        }
        match self.shape_of_ty(ty) {
            Some(test) => Ok(TypeWitness {
                ty,
                test: Some(test),
            }),
            None => Err(self.error(span, Error::PatternCannotTest(self.show_ty(ty)))),
        }
    }

    fn bind_type_test(
        &mut self,
        bind: &Pattern,
        ty: TyId,
        span: Span,
        binds: &mut Vec<(String, TyId)>,
        pushes: &mut Vec<(TyId, Option<String>)>,
    ) -> Result<(), Diagnostic> {
        match bind {
            Pattern::Wild => Ok(()),
            Pattern::Spill => {
                pushes.push((ty, None));
                Ok(())
            }
            Pattern::Bind(name_span, name) => {
                if binds.iter().any(|(bound, _)| bound == name) {
                    return Err(self.error(span, Error::DuplicateDefinition(name.to_string())));
                }
                binds.push((name.clone(), ty));
                self.note_pattern_bind(*name_span, ty);
                Ok(())
            }
            _ => unreachable!("a type test binder is a name, _, or .."),
        }
    }

    /// The head of every type test is a type. A value constructor falls through
    /// to the ordinary pattern, so `(Some (Right text) extra)` stays an error.
    pub(in crate::check) fn type_test_heads(&self, groups: &[SlotPat]) -> bool {
        groups.iter().all(|group| match group {
            SlotPat::Plain(_) => true,
            SlotPat::Test { ty, .. } => match ty {
                Pattern::Ctor(name, _) | Pattern::Unpack(name) => self.type_known(name),
                _ => false,
            },
        })
    }

    fn type_known(&self, name: &str) -> bool {
        self.type_arity.contains_key(name)
            || self.extra_arity.contains_key(name)
            || (self.hidden_type_visible()
                && (self.datas.contains_key(name) || self.synonyms.contains_key(name)))
    }

    fn known_arity(&self, name: &str) -> Option<usize> {
        self.type_arity
            .get(name)
            .or_else(|| self.extra_arity.get(name))
            .copied()
    }

    fn pattern_type(&mut self, pattern: &Pattern, span: Span) -> Result<TyId, Diagnostic> {
        match pattern {
            Pattern::Bind(..) | Pattern::Wild => Ok(self.ty_var()),
            Pattern::Unpack(name) => self.pattern_ctor(name, Vec::new(), span),
            Pattern::Ctor(name, args) => {
                let mut ids = Vec::with_capacity(args.len());
                for arg in args {
                    ids.push(self.pattern_type(arg, span)?);
                }
                self.pattern_ctor(name, ids, span)
            }
            _ => Err(self.error(span, Error::PatternCannotTest("that pattern".into()))),
        }
    }

    fn pattern_ctor(
        &mut self,
        name: &str,
        args: Vec<TyId>,
        span: Span,
    ) -> Result<TyId, Diagnostic> {
        let arity = self.arity_of(name, span)?;
        if args.len() != arity {
            return Err(self.arity_error(span, name, arity));
        }
        if self.syn_in_scope(name) {
            let (id, kind) = self.expand_synonym(name, &args, span)?;
            self.demand_type(id, kind, span)?;
            return Ok(id);
        }
        let canon = self.canonical(name).to_string();
        Ok(self.ty_ctor(&canon, args))
    }

    /// A variable on either side still overlaps. This does not bind it.
    fn types_overlap(&self, left: TyId, right: TyId) -> bool {
        self.overlap_ty(left, right, &mut HashSet::new())
    }

    fn overlap_ty(&self, left: TyId, right: TyId, seen: &mut HashSet<(u32, u32)>) -> bool {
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
        if !seen.insert(key) {
            return true;
        }
        match (&self.tys[left.0 as usize], &self.tys[right.0 as usize]) {
            (TyNode::Var | TyNode::Rigid(_) | TyNode::Template, _)
            | (_, TyNode::Var | TyNode::Rigid(_) | TyNode::Template) => true,
            (TyNode::Ctor(left_name, left_args), TyNode::Ctor(right_name, right_args)) => {
                left_name == right_name
                    && left_args.len() == right_args.len()
                    && left_args
                        .iter()
                        .zip(right_args)
                        .all(|(left, right)| self.overlap_ty(*left, *right, seen))
            }
            _ => false,
        }
    }

    fn same_ground(&self, left: TyId, right: TyId) -> bool {
        self.type_is_ground(left) && self.type_is_ground(right) && self.congruent_ty(left, right)
    }

    fn type_is_ground(&self, ty: TyId) -> bool {
        self.ground_ty(ty, &mut HashSet::new())
    }

    fn ground_ty(&self, ty: TyId, seen: &mut HashSet<u32>) -> bool {
        let ty = self.expose(ty);
        if !seen.insert(ty.0) {
            return true;
        }
        match &self.tys[ty.0 as usize] {
            TyNode::Var | TyNode::Rigid(_) | TyNode::Template => false,
            TyNode::Ctor(_, args) => args.iter().all(|arg| self.ground_ty(*arg, seen)),
            TyNode::App(head, args) => {
                self.ground_ty(*head, seen) && args.iter().all(|arg| self.ground_ty(*arg, seen))
            }
            TyNode::Fun { input, output, .. } => {
                self.ground_stack(*input, seen) && self.ground_stack(*output, seen)
            }
            TyNode::Link(_) | TyNode::Alias { .. } => true,
        }
    }

    fn ground_stack(&self, stack: StackId, seen: &mut HashSet<u32>) -> bool {
        match &self.stacks[self.find_stack(stack).0 as usize] {
            StackNode::Cons(rest, ty) => {
                self.ground_ty(*ty, seen) && self.ground_stack(*rest, seen)
            }
            StackNode::Empty => true,
            StackNode::Var | StackNode::Rigid { .. } | StackNode::Template | StackNode::Link(_) => {
                false
            }
        }
    }

    /// A visible `# Nullary`, `# Unary`, or `# Binary` whose head is unsaturated.
    fn open_service(&self, name: &str, service: Service) -> Option<OpenCheck> {
        let name = self.canonical(name);
        for inst in &self.instances {
            if inst.class_name != service.class || inst.args.len() != 1 {
                continue;
            }
            let arg = self.expose(inst.args[0]);
            let TyNode::Ctor(ctor, params) = &self.tys[arg.0 as usize] else {
                continue;
            };
            if ctor != name || !params.is_empty() {
                continue;
            }
            let Some(method) = inst
                .methods
                .iter()
                .find(|method| method.name == service.method)
            else {
                continue;
            };
            let mut words = Vec::with_capacity(service.params.len());
            let mut complete = true;
            for param_name in service.params {
                let Some(found) = inst
                    .methods
                    .iter()
                    .find(|method| method.name == *param_name)
                else {
                    complete = false;
                    break;
                };
                words.push((found.word.clone(), inst.origin.clone()));
            }
            if !complete {
                continue;
            }
            let Some(arity) = self.known_arity(ctor) else {
                continue;
            };
            return Some(OpenCheck {
                ctor: ctor.clone(),
                arity,
                word: method.word.clone(),
                origin: inst.origin.clone(),
                params: words,
            });
        }
        None
    }

    fn param_open(&self, id: TyId) -> bool {
        let id = self.expose(id);
        matches!(
            self.tys[id.0 as usize],
            TyNode::Var | TyNode::Template | TyNode::Rigid(_)
        )
    }

    pub(super) fn open_heads(&self) -> Vec<OpenHead> {
        let mut heads = Vec::new();
        let mut seen = HashSet::new();
        for inst in &self.instances {
            let class_arity = match inst.class_name.as_str() {
                "Nullary" => 0,
                "Unary" => 1,
                "Binary" => 2,
                _ => continue,
            };
            if inst.args.len() != 1 {
                continue;
            }
            let arg = self.expose(inst.args[0]);
            let TyNode::Ctor(ctor, params) = &self.tys[arg.0 as usize] else {
                continue;
            };
            if !params.is_empty() {
                continue;
            }
            let Some(arity) = self.known_arity(ctor) else {
                continue;
            };
            if arity != class_arity || !seen.insert(ctor.clone()) {
                continue;
            }
            heads.push(OpenHead {
                ctor: ctor.clone(),
                arity,
            });
        }
        heads
    }

    fn data_with_constructors(&self, name: &str) -> bool {
        self.datas
            .get(name)
            .is_some_and(|data| !data.ctors.is_empty())
    }

    /// `Name ->` and `(Array Num)` select a visible service instance.
    /// A data type with constructors and no instance stays a constructor pattern.
    pub(in crate::check) fn decide_check(
        &mut self,
        pattern: &Pattern,
        span: Span,
    ) -> Result<CheckDecision, Diagnostic> {
        let Some(view) = check_view(pattern) else {
            return Ok(CheckDecision::NotCheck);
        };
        let name = view.name().to_string();
        if !self.type_known(&name) {
            return Ok(CheckDecision::NotCheck);
        }
        if self.syn_in_scope(&name) {
            let ty = self.pattern_type(pattern, span)?;
            return self.decide_ty(ty, span);
        }
        self.decide_view(&view, span)
    }

    /// A visible service instance for this unsaturated head.
    /// `None` means the pattern is not a check. A named parameter of an arity
    /// the service classes do not cover is `has no element test`. A head with
    /// no constructors and no instance is `no instance`.
    fn take_service(
        &self,
        name: &str,
        arity: usize,
        named: bool,
        span: Span,
    ) -> Result<Option<OpenCheck>, Diagnostic> {
        let Some(service) = service_for(arity) else {
            if named && !self.data_with_constructors(name) {
                return Err(self.error(span, Error::NoElementTest(name.to_string())));
            }
            return Ok(None);
        };
        // A visible instance is the check, including when the type has constructors.
        let Some(open) = self.open_service(name, service) else {
            if self.data_with_constructors(name) {
                return Ok(None);
            }
            return Err(self.error(
                span,
                Error::NoInstance {
                    constraint: format!("{} {name}", service.class),
                    needed_by: String::new(),
                },
            ));
        };
        Ok(Some(open))
    }

    fn decide_view(
        &mut self,
        view: &CheckView<'_>,
        span: Span,
    ) -> Result<CheckDecision, Diagnostic> {
        let name = view.name();
        // `(Num)` is the check. `(Array)` still asks for one argument.
        if matches!(view, CheckView::Nullary(_)) && self.known_arity(name) != Some(0) {
            return Ok(CheckDecision::NotCheck);
        }
        let Some(arity) = self.known_arity(name) else {
            return Ok(CheckDecision::NotCheck);
        };
        if let CheckView::Applied { args, .. } = view {
            if args.len() != arity {
                return Ok(CheckDecision::NotCheck);
            }
        }
        let Some(open) = self.take_service(name, arity, view.names_parameter(), span)? else {
            return Ok(CheckDecision::NotCheck);
        };
        let Some(params) = self.param_tests(view, &open, span)? else {
            return Ok(CheckDecision::NotCheck);
        };
        Ok(CheckDecision::Use(shape_from(&open, params)))
    }

    /// Named parameters become tests. `_` and a binder add none, and bind nothing.
    /// `None` means an argument is not itself a check, so the pattern is not one.
    fn param_tests(
        &mut self,
        view: &CheckView<'_>,
        open: &OpenCheck,
        span: Span,
    ) -> Result<Option<Vec<ParamTest>>, Diagnostic> {
        let CheckView::Applied { args, .. } = view else {
            return Ok(Some(Vec::new()));
        };
        let mut params = Vec::new();
        for (index, arg) in args.iter().enumerate() {
            if matches!(arg, Pattern::Wild | Pattern::Bind(..)) {
                continue;
            }
            let CheckDecision::Use(inner) = self.decide_check(arg, span)? else {
                return Ok(None);
            };
            let Some((word, origin)) = open.params.get(index) else {
                return Err(self.error(span, Error::NoElementTest(open.ctor.clone())));
            };
            params.push(ParamTest {
                index,
                word: word.clone(),
                origin: origin.clone(),
                inner: Box::new(inner),
            });
        }
        Ok(Some(params))
    }

    fn decide_ty(&mut self, ty: TyId, span: Span) -> Result<CheckDecision, Diagnostic> {
        let ty = self.expose(ty);
        let TyNode::Ctor(name, args) = self.tys[ty.0 as usize].clone() else {
            return Ok(CheckDecision::NotCheck);
        };
        if !self.type_known(&name) {
            return Ok(CheckDecision::NotCheck);
        }
        let Some(arity) = self.known_arity(&name) else {
            return Ok(CheckDecision::NotCheck);
        };
        if !args.is_empty() && args.len() != arity {
            return Ok(CheckDecision::NotCheck);
        }
        let named = args.iter().copied().any(|arg| !self.param_open(arg));
        let Some(open) = self.take_service(&name, arity, named, span)? else {
            return Ok(CheckDecision::NotCheck);
        };
        let mut params = Vec::new();
        for (index, arg) in args.iter().copied().enumerate() {
            if self.param_open(arg) {
                continue;
            }
            let CheckDecision::Use(inner) = self.decide_ty(arg, span)? else {
                return Ok(CheckDecision::NotCheck);
            };
            let Some((word, origin)) = open.params.get(index) else {
                return Err(self.error(span, Error::NoElementTest(name)));
            };
            params.push(ParamTest {
                index,
                word: word.clone(),
                origin: origin.clone(),
                inner: Box::new(inner),
            });
        }
        Ok(CheckDecision::Use(shape_from(&open, params)))
    }

    /// The elaborated type of a field that is already a constructor, when the
    /// pattern itself was not a `Check` form. A variable element is any array.
    fn shape_of_ty(&mut self, ty: TyId) -> Option<ShapeTest> {
        let decided = self.decide_ty(ty, Span::new(0, 0)).ok()?;
        match decided {
            CheckDecision::Use(shape) => Some(shape),
            CheckDecision::NotCheck => None,
        }
    }

    /// Learn what this shape says about `slot`. The returned test is what
    /// JavaScript must check. `None` means the slot is already that shape.
    /// A signature variable is recorded in `subst`. It is not unified in place.
    pub(in crate::check) fn match_host(
        &mut self,
        slot: TyId,
        shape: &ShapeTest,
        span: Span,
        subst: &mut HashMap<TyId, TyId>,
    ) -> Result<Option<ShapeTest>, Diagnostic> {
        let slot = self.expose(slot);
        match self.tys[slot.0 as usize].clone() {
            TyNode::Rigid(_) => self.match_rigid(slot, shape, span, subst),
            TyNode::Var | TyNode::Template => self.match_flexible(slot, shape, span),
            TyNode::App(head, args) => self.match_app(head, &args, shape, span, subst),
            TyNode::Ctor(name, args) => self.match_known(&name, &args, shape, span, subst),
            _ => {
                let message = self.host_mismatch(shape, slot);
                Err(self.error(span, message))
            }
        }
    }

    /// `a := Num`, or `a := (Array b)` with a fresh element.
    fn match_rigid(
        &mut self,
        slot: TyId,
        shape: &ShapeTest,
        span: Span,
        subst: &mut HashMap<TyId, TyId>,
    ) -> Result<Option<ShapeTest>, Diagnostic> {
        let slot = self.find_ty(slot);
        if let Some(prev) = subst.get(&slot).copied() {
            return self.refine_bound(prev, shape, span, subst);
        }
        subst.insert(slot, self.host_image(shape));
        Ok(Some(shape.clone()))
    }

    /// A variable this match introduced, such as the element of `Array ->`.
    /// Linking it is safe: it is not a skolem of the signature.
    fn match_flexible(
        &mut self,
        slot: TyId,
        shape: &ShapeTest,
        span: Span,
    ) -> Result<Option<ShapeTest>, Diagnostic> {
        let image = self.host_image(shape);
        self.bind_ty(slot, image)
            .map_err(|message| self.error(span, message))?;
        Ok(Some(shape.clone()))
    }

    /// `(f a)` matches a head that is no shorter than the application.
    /// The prefix of the head becomes `f`. A named prefix parameter is part of
    /// that head. The remaining parameters line up with the application.
    fn match_app(
        &mut self,
        head: TyId,
        args: &[TyId],
        shape: &ShapeTest,
        span: Span,
        subst: &mut HashMap<TyId, TyId>,
    ) -> Result<Option<ShapeTest>, Diagnostic> {
        let head = self.expose(head);
        let flexible = matches!(
            self.tys[head.0 as usize],
            TyNode::Rigid(_) | TyNode::Var | TyNode::Template
        );
        if !flexible || shape.arity < args.len() {
            let slot = self.expose_app(head, args);
            let message = self.host_mismatch(shape, slot);
            return Err(self.error(span, message));
        }
        let prefix = shape.arity - args.len();
        self.bind_unsaturated(head, shape, prefix, span, subst)?;
        for (offset, arg) in args.iter().copied().enumerate() {
            let index = prefix + offset;
            if let Some(param) = shape.params.iter().find(|param| param.index == index) {
                self.match_host(arg, &param.inner, span, subst)?;
            }
        }
        Ok(Some(shape.clone()))
    }

    fn expose_app(&mut self, head: TyId, args: &[TyId]) -> TyId {
        let mut id = self.expose(head);
        for arg in args {
            id = self.type_app(id, *arg);
        }
        id
    }

    /// `f` becomes the unsaturated head. A named prefix parameter is that
    /// argument. A second pattern refines the stored image. It does not build
    /// another one: two fresh variables would not match.
    fn bind_unsaturated(
        &mut self,
        head: TyId,
        shape: &ShapeTest,
        prefix: usize,
        span: Span,
        subst: &mut HashMap<TyId, TyId>,
    ) -> Result<(), Diagnostic> {
        let head = self.find_ty(head);
        if matches!(self.tys[head.0 as usize], TyNode::Rigid(_)) {
            if let Some(prev) = subst.get(&head).copied() {
                if self.refine_prefix(prev, shape, prefix, span, subst)? {
                    return Ok(());
                }
                let image = self.head_prefix(shape, prefix);
                let message = self.ty_mismatch(image, prev);
                return Err(self.error(span, message));
            }
            subst.insert(head, self.head_prefix(shape, prefix));
            return Ok(());
        }
        let image = self.head_prefix(shape, prefix);
        self.bind_ty(head, image)
            .map_err(|message| self.error(span, message))?;
        Ok(())
    }

    /// The unsaturated head. A named prefix parameter uses that test's image.
    fn head_prefix(&mut self, shape: &ShapeTest, prefix: usize) -> TyId {
        let mut params = Vec::with_capacity(prefix);
        for index in 0..prefix {
            if let Some(param) = shape.params.iter().find(|param| param.index == index) {
                params.push(self.host_image(&param.inner));
            } else {
                params.push(self.ty_var());
            }
        }
        self.ty_ctor(&shape.ctor, params)
    }

    /// Same constructor and the same prefix length. Named prefix arguments
    /// refine the variables already stored.
    fn refine_prefix(
        &mut self,
        prev: TyId,
        shape: &ShapeTest,
        prefix: usize,
        span: Span,
        subst: &mut HashMap<TyId, TyId>,
    ) -> Result<bool, Diagnostic> {
        let prev = self.expose(prev);
        let TyNode::Ctor(name, args) = self.tys[prev.0 as usize].clone() else {
            return Ok(false);
        };
        if name != shape.ctor || args.len() != prefix {
            return Ok(false);
        }
        for index in 0..prefix {
            if let Some(param) = shape.params.iter().find(|param| param.index == index) {
                let Some(arg) = args.get(index).copied() else {
                    return Ok(false);
                };
                self.match_host(arg, &param.inner, span, subst)?;
            }
        }
        Ok(true)
    }

    /// The slot is already a constructor. Fill a parameter variable, or reject
    /// a different type. A parameter that was already known drops out of the
    /// test. No test when every parameter was already known.
    fn match_known(
        &mut self,
        name: &str,
        args: &[TyId],
        shape: &ShapeTest,
        span: Span,
        subst: &mut HashMap<TyId, TyId>,
    ) -> Result<Option<ShapeTest>, Diagnostic> {
        if name == shape.ctor && args.len() == shape.arity {
            if shape.params.is_empty() {
                return Ok(None);
            }
            let mut kept = Vec::new();
            for param in &shape.params {
                let Some(arg) = args.get(param.index).copied() else {
                    let slot = self.ty_ctor(name, args.to_vec());
                    let message = self.host_mismatch(shape, slot);
                    return Err(self.error(span, message));
                };
                if let Some(inner) = self.match_host(arg, &param.inner, span, subst)? {
                    kept.push(ParamTest {
                        index: param.index,
                        word: param.word.clone(),
                        origin: param.origin.clone(),
                        inner: Box::new(inner),
                    });
                }
            }
            if kept.is_empty() {
                return Ok(None);
            }
            let mut next = shape.clone();
            next.params = kept;
            return Ok(Some(next));
        }
        let slot = self.ty_ctor(name, args.to_vec());
        let message = self.host_mismatch(shape, slot);
        Err(self.error(span, message))
    }

    /// `a` was already learned. The same head agrees. A tighter parameter fills
    /// the variable stored in that image. A fresh image would fail congruence.
    fn refine_bound(
        &mut self,
        prev: TyId,
        shape: &ShapeTest,
        span: Span,
        subst: &mut HashMap<TyId, TyId>,
    ) -> Result<Option<ShapeTest>, Diagnostic> {
        let prev = self.expose(prev);
        let TyNode::Ctor(name, args) = self.tys[prev.0 as usize].clone() else {
            let message = self.host_mismatch(shape, prev);
            return Err(self.error(span, message));
        };
        if name != shape.ctor || args.len() != shape.arity {
            let message = self.host_mismatch(shape, prev);
            return Err(self.error(span, message));
        }
        for param in &shape.params {
            if let Some(arg) = args.get(param.index).copied() {
                self.match_host(arg, &param.inner, span, subst)?;
            }
        }
        Ok(Some(shape.clone()))
    }

    fn host_image(&mut self, shape: &ShapeTest) -> TyId {
        let mut params = Vec::with_capacity(shape.arity);
        for index in 0..shape.arity {
            if let Some(param) = shape.params.iter().find(|param| param.index == index) {
                params.push(self.host_image(&param.inner));
            } else {
                params.push(self.ty_var());
            }
        }
        self.ty_ctor(&shape.ctor, params)
    }

    fn host_mismatch(&mut self, shape: &ShapeTest, slot: TyId) -> Error {
        let found = self.host_image(shape);
        self.ty_mismatch(found, slot)
    }

}

/// `Num`, `(Array Num)`, `(Array _)`, `(Map _ Num)`. A spill is not a check.
/// `(Array x)` does not bind `x`.
fn check_view(pattern: &Pattern) -> Option<CheckView<'_>> {
    match pattern {
        Pattern::Unpack(name) => Some(CheckView::Unpack(name)),
        Pattern::Ctor(name, args) if args.is_empty() => Some(CheckView::Nullary(name)),
        Pattern::Ctor(name, args) if args.iter().all(is_check_arg) => {
            Some(CheckView::Applied { name, args })
        }
        _ => None,
    }
}

fn is_check_arg(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Wild | Pattern::Bind(..) => true,
        other => check_view(other).is_some(),
    }
}

fn shape_from(open: &OpenCheck, params: Vec<ParamTest>) -> ShapeTest {
    ShapeTest {
        word: open.word.clone(),
        ctor: open.ctor.clone(),
        arity: open.arity,
        params,
        origin: open.origin.clone(),
    }
}

/// The check a coverage walk can see. The word and its module are not needed here.
pub(super) fn check_shape(pattern: &Pattern, heads: &[OpenHead]) -> Option<SeenCheck> {
    let view = check_view(pattern)?;
    let name = view.name();
    let head = heads.iter().find(|head| head.ctor == name)?;
    let params = match &view {
        CheckView::Nullary(_) if head.arity != 0 => return None,
        CheckView::Unpack(_) | CheckView::Nullary(_) => Vec::new(),
        CheckView::Applied { args, .. } => {
            if args.len() != head.arity {
                return None;
            }
            let mut params = Vec::new();
            for (index, arg) in args.iter().enumerate() {
                if matches!(arg, Pattern::Wild | Pattern::Bind(..)) {
                    continue;
                }
                params.push(SeenParam {
                    index,
                    inner: Box::new(check_shape(arg, heads)?),
                });
            }
            params
        }
    };
    Some(SeenCheck {
        ctor: name.to_string(),
        params,
    })
}


/// A head with no parameter tests covers a later tighter head.
/// A tighter head does not cover a later wider one.
pub(super) fn covers(prev: &SeenCheck, next: &SeenCheck) -> bool {
    if prev.ctor != next.ctor {
        return false;
    }
    prev.params.iter().all(|test| {
        next.params
            .iter()
            .any(|other| other.index == test.index && covers(&test.inner, &other.inner))
    })
}

