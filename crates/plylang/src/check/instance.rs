//! Classes, instances, and the dictionaries they select.

use std::collections::HashSet;

use crate::ast::{type_string, Class, Instance, Item, MethodImpl, Module, TermNode, Type};
use crate::builtin;
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;

use super::{
    collect_ty_vars, find_def, instance_key, known_at, subst_type, Checker, ClassInfo, ClassMethod,
    DeferredUse, Dict, EffectId, InstanceInfo, InstanceMethod, KnownModule, Memo, ResolvedMethod,
    Scope, Seen, SemConstraint, SemScheme, StackId, StackNode, Subst, TyId, TyNode,
};

impl Checker {
    pub(super) fn register_class(&mut self, class: &Class) -> Result<(), Diagnostic> {
        if self.classes.contains_key(&class.name) {
            return Err(self.error(
                class.name_span,
                Error::DuplicateDefinition(class.name.to_string()),
            ));
        }
        self.install_class(class, true)
    }

    pub(super) fn ensure_class(&mut self, class: &Class) -> Result<(), Diagnostic> {
        if self.classes.contains_key(&class.name) {
            return Ok(());
        }
        self.install_class(class, false)
    }

    /// `Nullary`, `Unary`, and `Binary` are part of the language. Every module
    /// sees them. They are not defined by the module, so the orphan rule stays.
    pub(super) fn install_service_classes(&mut self) {
        const SOURCE: &str = "\
.class Nullary a .checkNullary ( b. b -- Bool ) ;
.class Unary f
  .checkUnary ( a. (f a) -- Bool )
  .checkUnary_1 ( a. (f a) (a -- Bool) -- Bool )
;
.class Binary f
  .checkBinary ( a b. (f a b) -- Bool )
  .checkBinary_1 ( a b. (f a b) (a -- Bool) -- Bool )
  .checkBinary_2 ( a b. (f a b) (b -- Bool) -- Bool )
;
";
        let module = crate::parser::parse(SOURCE, crate::paths::ParseMode::Source)
            .unwrap_or_else(|error| panic!("service classes: {}", error.message));
        for item in &module.items {
            let Item::Class(class) = item else {
                continue;
            };
            self.install_class(class, true)
                .unwrap_or_else(|error| panic!("service class {}: {}", class.name, error.message));
            self.defined_classes.remove(&class.name);
        }
    }

    fn install_class(&mut self, class: &Class, export_methods: bool) -> Result<(), Diagnostic> {
        if class.params.is_empty() {
            return Err(self.error(
                class.name_span,
                Error::ClassNeedsParameter(class.name.to_string()),
            ));
        }
        let mut params = Vec::new();
        for param in &class.params {
            if params.iter().any(|(name, _)| name == param) {
                return Err(self.error(
                    class.name_span,
                    Error::DuplicateTypeVariable(param.to_string()),
                ));
            }
            let kind = self.kind_var();
            params.push((param.clone(), self.ty_of_kind(kind)));
        }
        // Reinstalling a class from an import closure elaborates constraints
        // on classes that are installed but not named in this import list.
        let saved_relax = self.relax_visibility;
        if !export_methods {
            self.relax_visibility = true;
        }
        let methods = self.elaborate_methods(class, &params, export_methods);
        self.relax_visibility = saved_relax;
        let methods = methods?;
        // A methodless class learns its parameter kind from the superclasses.
        // Defaulting first would turn that variable into `Type`.
        let supers = self.elaborate_supers(class, &params, export_methods)?;
        for (_, id) in &params {
            if let Some(kind) = self.ty_kind.get(id).copied() {
                self.default_kind(kind);
            }
        }
        if export_methods {
            self.visible_classes.insert(class.name.clone());
            self.defined_classes.insert(class.name.clone());
        }
        self.classes.insert(
            class.name.clone(),
            ClassInfo {
                params,
                methods,
                supers,
            },
        );
        Ok(())
    }

    fn elaborate_methods(
        &mut self,
        class: &Class,
        params: &[(String, TyId)],
        export_methods: bool,
    ) -> Result<Vec<ClassMethod>, Diagnostic> {
        let mut methods = Vec::new();
        for method in &class.methods {
            if methods
                .iter()
                .any(|have: &ClassMethod| have.name == method.name)
            {
                return Err(self.error(
                    method.name_span,
                    Error::DuplicateDefinition(method.name.to_string()),
                ));
            }
            let mut scope = Scope::new();
            for (name, id) in params {
                scope.tys.insert(name.clone(), *id);
                scope.quantified_tys.push((name.clone(), *id));
            }
            let preset = scope.quantified_tys.len();
            let mut scheme =
                self.elaborate_with(&method.scheme, method.name_span, scope, preset)?;
            scheme.constraints.insert(
                0,
                SemConstraint {
                    class_name: class.name.clone(),
                    args: params.iter().map(|(_, id)| *id).collect(),
                },
            );
            let arity = self.prefix_len(scheme.input);
            if export_methods {
                self.export_word(&method.name, scheme.clone(), method.name_span)?;
                self.class_methods.insert(method.name.clone());
            }
            methods.push(ClassMethod {
                name: method.name.clone(),
                scheme,
                arity,
            });
        }
        Ok(methods)
    }

    /// Superclass arguments are the class parameters. A free name is not quantified.
    /// An unsolved parameter kind is still a variable here. It is defaulted to
    /// `Type` after the superclasses have been elaborated.
    fn elaborate_supers(
        &mut self,
        class: &Class,
        params: &[(String, TyId)],
        local: bool,
    ) -> Result<Vec<SemConstraint>, Diagnostic> {
        let mut scope = Scope::new();
        for (name, id) in params {
            scope.tys.insert(name.clone(), *id);
        }
        let saved = self.relax_visibility;
        // Re-installing an imported class sees superclasses that are installed
        // but not named in this import list.
        if !local {
            self.relax_visibility = true;
        }
        let mut seen = HashSet::new();
        let mut supers = Vec::new();
        for constraint in &class.supers {
            if constraint.class_name == class.name
                || self.superclass_reaches(&constraint.class_name, &class.name)
            {
                self.relax_visibility = saved;
                return Err(self.error(
                    class.name_span,
                    Error::CyclicSuperclass(class.name.to_string()),
                ));
            }
            if !seen.insert(constraint.class_name.clone()) {
                self.relax_visibility = saved;
                return Err(self.error(
                    class.name_span,
                    Error::DuplicateDefinition(constraint.class_name.to_string()),
                ));
            }
            match self.elab_constraint(constraint, &mut scope, class.name_span) {
                Ok(sem) => supers.push(sem),
                Err(error) => {
                    self.relax_visibility = saved;
                    return Err(error);
                }
            }
        }
        self.relax_visibility = saved;
        Ok(supers)
    }

    fn superclass_reaches(&self, start: &str, target: &str) -> bool {
        let mut seen = HashSet::new();
        let mut stack = vec![start.to_string()];
        while let Some(name) = stack.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let Some(class) = self.classes.get(&name) else {
                continue;
            };
            for sup in &class.supers {
                if sup.class_name == target {
                    return true;
                }
                stack.push(sup.class_name.clone());
            }
        }
        false
    }

    pub(super) fn elab_constraint(
        &mut self,
        constraint: &crate::ast::Constraint,
        scope: &mut Scope,
        span: Span,
    ) -> Result<SemConstraint, Diagnostic> {
        let written = constraint.class_name.clone();
        if !self.relax_visibility && !self.visible_classes.contains(&written) {
            return Err(self.error(span, Error::UndefinedClass(written)));
        }
        let canon = self.canonical(&written).to_string();
        let class = self
            .classes
            .get(&canon)
            .cloned()
            .ok_or_else(|| self.error(span, Error::UndefinedClass(written.clone())))?;
        if constraint.args.len() != class.params.len() {
            let count = class.params.len();
            return Err(self.error(
                span,
                Error::ClassArity {
                    name: written,
                    count,
                },
            ));
        }
        let mut args = Vec::new();
        for (arg, (_, param)) in constraint.args.iter().zip(&class.params) {
            let (ty, kind) = self.elab_ty(arg, scope, span)?;
            let expect = match self.ty_kind.get(param).copied() {
                Some(kind) => kind,
                None => self.kind_type(),
            };
            self.unify_kind(kind, expect)
                .map_err(|message| self.error(span, message))?;
            args.push(ty);
        }
        Ok(SemConstraint {
            class_name: canon,
            args,
        })
    }

    pub(super) fn export_imported_method(
        &mut self,
        provider: &Module,
        remote: &str,
        local: &str,
        span: Span,
    ) -> Result<bool, Diagnostic> {
        let Some(class) = provider.items.iter().find_map(|item| match item {
            Item::Class(class) if class.methods.iter().any(|method| method.name == remote) => {
                Some(class.clone())
            }
            _ => None,
        }) else {
            return Ok(false);
        };
        self.ensure_class(&class)?;
        let scheme = self
            .classes
            .get(&class.name)
            .and_then(|info| {
                info.methods
                    .iter()
                    .find(|method| method.name == remote)
                    .map(|method| method.scheme.clone())
            })
            .expect("class method was installed");
        self.export_word(local, scheme, span)?;
        self.class_methods.insert(local.to_string());
        Ok(true)
    }

    /// Instances written in `origin`, plus instances reached through its imports.
    /// Imports are walked first, so a superclass instance is present before the
    /// subclass instance that needs it. A module is entered once. Dropping it
    /// from the path afterwards walked every path and copied each instance again.
    pub(super) fn import_instance_surface(
        &mut self,
        origin: &str,
        known: &[KnownModule],
        raw_known: &[KnownModule],
    ) -> Result<(), Diagnostic> {
        if self.seen_instances.contains(origin) {
            return Ok(());
        }
        let Some(known_module) = known_at(known, origin) else {
            return Ok(());
        };
        let raw_module = known_at(raw_known, origin);
        self.seen_instances.insert(origin.to_string());
        let key = instance_key(known_module);
        // A superclass instance often lives in an imported module. Declare those
        // first. The module is already marked seen, so a cycle cannot re-enter.
        for (index, _) in known_module.module.imports.iter().enumerate() {
            let Some(dep) = known_module.deps.get(index) else {
                continue;
            };
            self.import_instance_surface(dep, known, raw_known)?;
        }
        for (item_idx, item) in known_module.module.items.iter().enumerate() {
            if let Item::Instance(instance) = item {
                // A head this file kept off `@` is not a type the importer can
                // name. The interface omits that instance. Importing it would
                // look the hidden type up in the importer.
                if crate::surface::instance_head_is_hidden(&known_module.module, instance) {
                    continue;
                }
                let raw_instance = raw_module
                    .and_then(|rm| match rm.module.items.get(item_idx) {
                        Some(Item::Instance(inst)) => Some(inst),
                        _ => None,
                    })
                    .unwrap_or(instance);
                self.declare_instance(
                    instance,
                    raw_instance,
                    &known_module.module,
                    false,
                    &key,
                    known,
                    &known_module.origin,
                )?;
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn declare_instance(
        &mut self,
        instance: &Instance,
        raw_instance: &Instance,
        module: &Module,
        local: bool,
        origin: &str,
        known: &[KnownModule],
        file: &str,
    ) -> Result<(), Diagnostic> {
        let mut seen_classes = HashSet::new();
        let mut canonical_names = Vec::with_capacity(instance.class_names.len());
        for name in &instance.class_names {
            let canon = if local {
                self.canonical(name).to_string()
            } else {
                name.clone()
            };
            if !seen_classes.insert(canon.clone()) {
                return Err(self.error(instance.span, Error::DuplicateDefinition(name.to_string())));
            }
            canonical_names.push(canon);
        }
        let mut classes = Vec::new();
        for (written, canon) in instance.class_names.iter().zip(&canonical_names) {
            let class = self.classes.get(canon).cloned().ok_or_else(|| {
                self.error(instance.span, Error::UndefinedClass(written.to_string()))
            })?;
            classes.push(class);
        }
        let mut seen = HashSet::new();
        for binding in &instance.methods {
            if !seen.insert(binding.name.clone()) {
                return Err(self.error(
                    binding.name_span,
                    Error::DuplicateDefinition(binding.name.to_string()),
                ));
            }
            let owners: Vec<&str> = instance
                .class_names
                .iter()
                .zip(&classes)
                .filter(|(_, class)| {
                    class
                        .methods
                        .iter()
                        .any(|method| method.name == binding.name)
                })
                .map(|(name, _)| name.as_str())
                .collect();
            if owners.len() != 1 {
                let error = if owners.is_empty() {
                    Error::MethodNotOf {
                        name: binding.name.to_string(),
                        classes: instance.class_names.join(", "),
                    }
                } else {
                    Error::MethodOfSeveral {
                        name: binding.name.to_string(),
                        owners: owners.join(" and "),
                    }
                };
                return Err(self.error(binding.name_span, error));
            }
        }
        for (name, class) in canonical_names.iter().zip(&classes) {
            self.declare_class_instance(
                instance,
                raw_instance,
                module,
                local,
                name,
                class,
                origin,
                known,
                file,
            )?;
        }
        Ok(())
    }

    /// One class from an instance declaration. The head is elaborated again so
    /// each class sees the argument kinds afresh.
    #[allow(clippy::too_many_arguments)]
    fn declare_class_instance(
        &mut self,
        instance: &Instance,
        raw_instance: &Instance,
        module: &Module,
        local: bool,
        class_name: &str,
        class: &ClassInfo,
        origin: &str,
        known: &[KnownModule],
        file: &str,
    ) -> Result<(), Diagnostic> {
        if local && self.orphan(class_name, &instance.args) {
            return Err(with_head(
                self.error(instance.span, Error::OrphanInstance),
                &written_head(class_name, &instance.args),
            ));
        }
        if instance.args.len() != class.params.len() {
            let count = class.params.len();
            return Err(self.error(
                instance.span,
                Error::ClassArity {
                    name: class_name.to_string(),
                    count,
                },
            ));
        }
        let mut names = Vec::new();
        for arg in &instance.args {
            collect_ty_vars(arg, &mut names);
        }
        let mut scope = Scope::new();
        for name in &names {
            let kind = self.kind_var();
            let id = self.ty_of_kind(kind);
            scope.tys.insert(name.clone(), id);
            scope.quantified_tys.push((name.clone(), id));
        }
        let mut head = Vec::new();
        for (arg, (_, param)) in instance.args.iter().zip(&class.params) {
            let (ty, kind) = self.elab_ty(arg, &mut scope, instance.span)?;
            let expect = match self.ty_kind.get(param).copied() {
                Some(kind) => kind,
                None => self.kind_type(),
            };
            self.unify_kind(kind, expect)
                .map_err(|message| self.error(instance.span, message))?;
            head.push(ty);
        }
        let saved_relax = self.relax_visibility;
        if !local {
            self.relax_visibility = true;
        }
        let mut inst_context = Vec::with_capacity(instance.constraints.len());
        for constraint in &instance.constraints {
            match self.elab_constraint(constraint, &mut scope, instance.span) {
                Ok(sem) => inst_context.push(sem),
                Err(error) => {
                    self.relax_visibility = saved_relax;
                    return Err(error);
                }
            }
        }
        self.relax_visibility = saved_relax;
        for (_, id) in &scope.quantified_tys {
            if let Some(kind) = self.ty_kind.get(id).copied() {
                self.default_kind(kind);
            }
        }
        let head_text = written_head(class_name, &instance.args);
        let mut methods = Vec::new();
        let mut forward = None;
        if instance.newtype {
            let target = self.unwrap_newtype_head(
                class_name,
                &head_text,
                &head,
                instance,
                module,
                local,
            )?;
            if local {
                let saved_assumptions =
                    std::mem::replace(&mut self.assumptions, inst_context.clone());
                let checked = self.solve_one(&target, instance.span).map(|_| ()).map_err(|error| {
                    if error.code == "PL0088" {
                        self.error(
                            instance.span,
                            Error::NoInstance {
                                constraint: self
                                    .show_constraint_named(&target, &scope.quantified_tys, &[]),
                                needed_by: head_text.clone(),
                            },
                        )
                    } else {
                        error
                    }
                });
                self.assumptions = saved_assumptions;
                checked?;
            }
            forward = Some(target);
        } else {
            let bound: HashSet<&str> = instance
                .methods
                .iter()
                .map(|binding| binding.name.as_str())
                .collect();
            let missing: Vec<String> = class
                .methods
                .iter()
                .filter(|method| !bound.contains(method.name.as_str()))
                .map(|method| method.name.clone())
                .collect();
            if !missing.is_empty() {
                return Err(self.error(
                    instance.span,
                    Error::MissingMethod {
                        head: head_text,
                        names: missing,
                    },
                ));
            }
            for method in &class.methods {
                let binding = instance
                    .methods
                    .iter()
                    .find(|binding| binding.name == method.name)
                    .expect("method was checked");
                match &binding.body {
                    MethodImpl::Word(word_name) => {
                        let word = self
                            .lookup_word_scheme(
                                module,
                                word_name,
                                binding.name_span,
                                local,
                                known,
                                file,
                            )
                            .map_err(|diag| with_method(diag, &head_text, &method.name))?;
                        let (context, extra) = self
                            .check_impl(class, method, &word, &head, binding.name_span)
                            .map_err(|diag| with_method(diag, &head_text, &method.name))?;
                        if local && !inst_context.is_empty() {
                            let saved_assumptions =
                                std::mem::replace(&mut self.assumptions, inst_context.clone());
                            let checked = (|| -> Result<(), Diagnostic> {
                                for mc in &context {
                                    if self.solve_one(mc, binding.name_span).is_err() {
                                        return Err(self.error(
                                            binding.name_span,
                                            Error::NoInstance {
                                                constraint: self.show_constraint_named(
                                                    mc,
                                                    &scope.quantified_tys,
                                                    &[],
                                                ),
                                                needed_by: String::new(),
                                            },
                                        ));
                                    }
                                }
                                Ok(())
                            })();
                            self.assumptions = saved_assumptions;
                            checked.map_err(|diag| with_method(diag, &head_text, &method.name))?;
                        }
                        methods.push(InstanceMethod {
                            name: method.name.clone(),
                            word: word_name.clone(),
                            context,
                            extra,
                            arity: method.arity,
                        });
                    }
                    MethodImpl::Quote(quote_term) => {
                        let synth_name =
                            crate::surface::inline_method_word(raw_instance, &method.name);
                        let (synth_scheme, extra) = self.synthesize_inline_method_scheme(
                            class,
                            method,
                            &head,
                            &scope.quantified_tys,
                            &inst_context,
                        );
                        if local {
                            let (body, clauses) = match &quote_term.node {
                                TermNode::Match(clauses) => (Vec::new(), clauses.clone()),
                                TermNode::Quote(terms) => (terms.clone(), Vec::new()),
                                _ => (vec![quote_term.clone()], Vec::new()),
                            };
                            self.words.insert(synth_name.clone(), synth_scheme.clone());
                            self.synth_defs.push(super::SynthDef {
                                name: synth_name.clone(),
                                name_span: binding.name_span,
                                scheme: synth_scheme,
                                body,
                                clauses,
                            });
                        }
                        methods.push(InstanceMethod {
                            name: method.name.clone(),
                            word: synth_name,
                            context: inst_context.clone(),
                            extra,
                            arity: method.arity,
                        });
                    }
                }
            }
        }
        let supers = self.substitute_constraints(&class.params, &head, &class.supers);
        self.require_superclass_instances(
            &head_text,
            &scope.quantified_tys,
            &supers,
            instance.span,
        )?;
        let info = InstanceInfo {
            class_name: class_name.to_string(),
            vars: scope.quantified_tys,
            tails: scope.quantified_tails,
            context: inst_context,
            args: head,
            methods,
            forward,
            supers,
            origin: origin.to_string(),
        };
        for existing in self.instances.clone() {
            if self.overlaps(&existing, &info) {
                // The same instance from the same module is idempotent. A second
                // `#` in this file is still incoherent.
                if !local && existing.origin == info.origin {
                    return Ok(());
                }
                return Err(with_head(
                    self.error(instance.span, Error::IncoherentInstance),
                    &written_head(class_name, &instance.args),
                ));
            }
        }
        self.instances.push(info);
        Ok(())
    }

    /// Build the concrete `SemScheme` for an inline `#` method quotation `[ ... ]`
    /// by instantiating the class method's signature at `head` and attaching `inst_context`.
    fn synthesize_inline_method_scheme(
        &mut self,
        class: &ClassInfo,
        method: &ClassMethod,
        head: &[TyId],
        head_vars: &[(String, TyId)],
        inst_context: &[SemConstraint],
    ) -> (SemScheme, usize) {
        let mut subst = Subst::default();
        let class_param_ids: HashSet<TyId> = class.params.iter().map(|(_, id)| *id).collect();
        for ((_, param_id), &arg_id) in class.params.iter().zip(head) {
            subst.ty.insert(*param_id, arg_id);
        }
        let mut tys = head_vars.to_vec();
        for (name, id) in &method.scheme.tys {
            if class_param_ids.contains(id) {
                continue;
            }
            let kind = self.ty_kind.get(id).copied().unwrap_or_else(|| self.kind_type());
            let fresh = self.ty_of_kind(kind);
            subst.ty.insert(*id, fresh);
            tys.push((name.clone(), fresh));
        }
        let mut tails = Vec::with_capacity(method.scheme.tails.len());
        for tail in &method.scheme.tails {
            let fresh = self.push_stack(StackNode::Template);
            subst.stack.insert(tail.id, fresh);
            tails.push(super::QuantTail {
                name: tail.name.clone(),
                id: fresh,
                skolem: tail.skolem,
            });
        }
        let mut effect_vars = Vec::with_capacity(method.scheme.effect_vars.len());
        for eff in &method.scheme.effect_vars {
            let fresh = self.push_effect(super::EffectNode::Template);
            subst.effect.insert(eff.id, fresh);
            effect_vars.push(super::QuantEffect {
                name: eff.name.clone(),
                id: fresh,
                skolem: eff.skolem,
            });
        }
        let mut memo = Memo::default();
        let input = self.copy_stack(method.scheme.input, &subst, &mut memo);
        let output = self.copy_stack(method.scheme.output, &subst, &mut memo);
        let effect = self.copy_effect(method.scheme.effect, &subst, &mut memo);
        let extra_constraints: Vec<SemConstraint> = method
            .scheme
            .constraints
            .iter()
            .skip(1)
            .map(|c| SemConstraint {
                class_name: c.class_name.clone(),
                args: c
                    .args
                    .iter()
                    .map(|arg| self.copy_ty(*arg, &subst, &mut memo))
                    .collect(),
            })
            .collect();
        let extra = extra_constraints.len();
        let mut constraints = inst_context.to_vec();
        constraints.extend(extra_constraints);
        (
            SemScheme {
                tys,
                tails,
                constraints,
                input,
                output,
                effect_vars,
                effect,
            },
            extra,
        )
    }

    fn unwrap_newtype_head(
        &mut self,
        class_name: &str,
        head_text: &str,
        head: &[TyId],
        instance: &Instance,
        module: &Module,
        local: bool,
    ) -> Result<SemConstraint, Diagnostic> {
        if head.is_empty() {
            return Err(self.error(instance.span, Error::NotNewtypeInstance(head_text.to_string())));
        }
        let last = head.len() - 1;
        if let Some(inner) =
            self.unwrap_newtype_ty(head[last], head_text, instance, module, local)?
        {
            let mut args = head.to_vec();
            args[last] = inner;
            return Ok(SemConstraint {
                class_name: class_name.to_string(),
                args,
            });
        }
        if head.len() > 1 {
            let mut found = None;
            for (index, &arg) in head[..last].iter().enumerate() {
                if let Some(inner) =
                    self.unwrap_newtype_ty(arg, head_text, instance, module, local)?
                {
                    if found.is_some() {
                        return Err(self.error(
                            instance.span,
                            Error::NotNewtypeInstance(head_text.to_string()),
                        ));
                    }
                    found = Some((index, inner));
                }
            }
            if let Some((index, inner)) = found {
                let mut args = head.to_vec();
                args[index] = inner;
                return Ok(SemConstraint {
                    class_name: class_name.to_string(),
                    args,
                });
            }
        }
        Err(self.error(instance.span, Error::NotNewtypeInstance(head_text.to_string())))
    }

    fn unwrap_newtype_ty(
        &mut self,
        ty: TyId,
        head_text: &str,
        instance: &Instance,
        module: &Module,
        local: bool,
    ) -> Result<Option<TyId>, Diagnostic> {
        let exposed = self.expose(ty);
        match self.tys[exposed.0 as usize].clone() {
            TyNode::Ctor(data_name, args) => {
                let Some(data) = self.datas.get(&data_name).cloned() else {
                    return Ok(None);
                };
                if !data.newtype || data.ctors.len() != 1 || data.ctors[0].fields.len() != 1 {
                    return Ok(None);
                }
                let ctor = &data.ctors[0];
                if local {
                    if !self.has_open_ctor(&data_name, &ctor.name) {
                        return Err(self.error(
                            instance.span,
                            Error::NewtypeInstancePrivateCtor {
                                head: head_text.to_string(),
                                ctor: ctor.name.clone(),
                            },
                        ));
                    }
                    if data.origin.is_empty()
                        && !crate::surface::instance_head_is_hidden(module, instance)
                    {
                        if let Some(list) = module.exports.list() {
                            let is_opaque = module.items.iter().any(|item| {
                                matches!(item, Item::Data(d) if d.name == data_name && d.opaque)
                            });
                            if is_opaque || !list.has(&ctor.name) {
                                return Err(self.error(
                                    instance.span,
                                    Error::NewtypeInstancePrivateCtor {
                                        head: head_text.to_string(),
                                        ctor: ctor.name.clone(),
                                    },
                                ));
                            }
                        }
                    }
                }
                let field_ty = ctor.fields[0];
                if args.len() == data.params.len() {
                    let inner = self.instantiate_fields(&data.params, &args, &[field_ty])[0];
                    Ok(Some(inner))
                } else if args.len() < data.params.len() {
                    let trailing: Vec<TyId> = data.params[args.len()..]
                        .iter()
                        .map(|_| self.ty_var())
                        .collect();
                    let mut full_args = args;
                    full_args.extend(&trailing);
                    let sub_field =
                        self.instantiate_fields(&data.params, &full_args, &[field_ty])[0];
                    Ok(self.eta_strip(sub_field, &trailing))
                } else {
                    Ok(None)
                }
            }
            TyNode::App(base, extra) => {
                let Some(inner_base) =
                    self.unwrap_newtype_ty(base, head_text, instance, module, local)?
                else {
                    return Ok(None);
                };
                let inner_exposed = self.expose(inner_base);
                let combined = match self.tys[inner_exposed.0 as usize].clone() {
                    TyNode::Ctor(name, mut c_args) => {
                        c_args.extend(extra);
                        self.ty_ctor(&name, c_args)
                    }
                    _ => self.push_ty(TyNode::App(inner_base, extra)),
                };
                Ok(Some(combined))
            }
            _ => Ok(None),
        }
    }

    fn eta_strip(&mut self, mut ty: TyId, trailing: &[TyId]) -> Option<TyId> {
        let targets: Vec<TyId> = trailing.iter().map(|id| self.find_ty(*id)).collect();
        for &need in targets.iter().rev() {
            let exposed = self.expose(ty);
            ty = match self.tys[exposed.0 as usize].clone() {
                TyNode::Ctor(name, mut args) => {
                    let last = args.pop()?;
                    if self.find_ty(last) != need {
                        return None;
                    }
                    self.ty_ctor(&name, args)
                }
                TyNode::App(base, mut args) => {
                    let last = args.pop()?;
                    if self.find_ty(last) != need {
                        return None;
                    }
                    if args.is_empty() {
                        base
                    } else {
                        self.push_ty(TyNode::App(base, args))
                    }
                }
                _ => return None,
            };
        }
        if self.ty_mentions_any(ty, &targets) {
            return None;
        }
        Some(ty)
    }

    fn ty_mentions_any(&mut self, ty: TyId, targets: &[TyId]) -> bool {
        let id = self.find_ty(ty);
        if targets.contains(&id) {
            return true;
        }
        match self.tys[id.0 as usize].clone() {
            TyNode::Ctor(_, args) => args.into_iter().any(|arg| self.ty_mentions_any(arg, targets)),
            TyNode::App(base, args) => {
                self.ty_mentions_any(base, targets)
                    || args.into_iter().any(|arg| self.ty_mentions_any(arg, targets))
            }
            TyNode::Alias { body, .. } => self.ty_mentions_any(body, targets),
            TyNode::Fun { input, output, .. } => {
                self.stack_mentions_any(input, targets) || self.stack_mentions_any(output, targets)
            }
            TyNode::Template | TyNode::Var | TyNode::Rigid(_) | TyNode::Link(_) => false,
        }
    }

    fn stack_mentions_any(&mut self, stack: StackId, targets: &[TyId]) -> bool {
        let id = self.find_stack(stack);
        match self.stacks[id.0 as usize].clone() {
            StackNode::Cons(rest, top) => {
                self.ty_mentions_any(top, targets) || self.stack_mentions_any(rest, targets)
            }
            StackNode::Template
            | StackNode::Var
            | StackNode::Rigid { .. }
            | StackNode::Link(_)
            | StackNode::Empty => false,
        }
    }

    fn orphan(&self, class_name: &str, args: &[Type]) -> bool {
        if self.defined_classes.contains(class_name) {
            return false;
        }
        !args
            .iter()
            .any(|ty| self.defines_type(ty) || self.builtin_in(ty))
    }

    /// Any builtin constructor in the head counts, including under another type.
    fn builtin_in(&self, ty: &Type) -> bool {
        self.builtin_in_seen(ty, &mut Vec::new())
    }

    fn builtin_in_seen(&self, ty: &Type, seen: &mut Vec<String>) -> bool {
        if let Some((name, rhs)) = self.expand_ast(ty, seen) {
            seen.push(name);
            let found = self.builtin_in_seen(&rhs, seen);
            seen.pop();
            return found;
        }
        match ty {
            Type::Ctor(name) => builtin::builtin_type(name),
            Type::App(head, args) => {
                self.builtin_in_seen(head, seen)
                    || args.iter().any(|arg| self.builtin_in_seen(arg, seen))
            }
            Type::Fun(effect) => effect
                .input
                .items
                .iter()
                .chain(&effect.output.items)
                .any(|ty| self.builtin_in_seen(ty, seen)),
            Type::Var(_) => false,
        }
    }

    fn defines_type(&self, ty: &Type) -> bool {
        self.defines_type_seen(ty, &mut Vec::new())
    }

    /// A synonym expands before the orphan rule, so it is not its own head.
    fn defines_type_seen(&self, ty: &Type, seen: &mut Vec<String>) -> bool {
        if let Some((name, rhs)) = self.expand_ast(ty, seen) {
            seen.push(name);
            let owns = self.defines_type_seen(&rhs, seen);
            seen.pop();
            return owns;
        }
        match ty {
            Type::Ctor(name) => self.defined_data.contains(name),
            Type::App(head, args) => {
                self.defines_type_seen(head, seen)
                    || args.iter().any(|arg| self.defines_type_seen(arg, seen))
            }
            Type::Fun(effect) => effect
                .input
                .items
                .iter()
                .chain(&effect.output.items)
                .any(|ty| self.defines_type_seen(ty, seen)),
            Type::Var(_) => false,
        }
    }

    fn expand_ast(&self, ty: &Type, seen: &[String]) -> Option<(String, Type)> {
        let (name, args) = match ty {
            Type::Ctor(name) => (name, Vec::new()),
            Type::App(head, args) => {
                let Type::Ctor(name) = head.as_ref() else {
                    return None;
                };
                (name, args.clone())
            }
            _ => return None,
        };
        if seen.iter().any(|have| have == name) || !self.syn_in_scope(name) {
            return None;
        }
        let body = self.synonyms.get(name)?;
        if args.len() != body.params.len() {
            return None;
        }
        Some((name.clone(), subst_type(&body.rhs, &body.params, &args)))
    }

    fn lookup_word_scheme(
        &mut self,
        module: &Module,
        name: &str,
        span: Span,
        local: bool,
        known: &[KnownModule],
        file: &str,
    ) -> Result<SemScheme, Diagnostic> {
        // The provider's own definition is the instance. An importer often
        // already has the class method under that name, and that scheme is
        // not the implementation. A word brought in by the instance module
        // keeps the scheme of the module that defined it.
        if let Some(def) = find_def(module, name) {
            let saved = self.relax_visibility;
            self.relax_visibility = true;
            let result = self.elaborate_scheme(&def.scheme, def.name_span);
            self.relax_visibility = saved;
            return result;
        }
        if let Some(scheme) = self.scheme_along_imports(module, name, known, file, span)? {
            return Ok(scheme);
        }
        if local {
            if let Some(scheme) = self.lookup(name) {
                return Ok(scheme);
            }
        }
        Err(self.error(span, Error::UndefinedWord(name.to_string())))
    }

    /// The scheme of `name` as the instance module imported it.
    /// The search follows a re-export. It does not read the importer's scope.
    fn scheme_along_imports(
        &mut self,
        module: &Module,
        name: &str,
        known: &[KnownModule],
        origin: &str,
        span: Span,
    ) -> Result<Option<SemScheme>, Diagnostic> {
        let mut seen = HashSet::new();
        self.scheme_along(module, name, known, origin, span, &mut seen)
    }

    fn scheme_along(
        &mut self,
        module: &Module,
        name: &str,
        known: &[KnownModule],
        origin: &str,
        span: Span,
        seen: &mut HashSet<(String, String)>,
    ) -> Result<Option<SemScheme>, Diagnostic> {
        let Some(known_module) = known_at(known, origin) else {
            return Ok(None);
        };
        for (index, import) in module.imports.iter().enumerate() {
            let Some(remote) = import.remote_of(name) else {
                continue;
            };
            let Some(dep) = known_module.deps.get(index) else {
                continue;
            };
            if !seen.insert((dep.clone(), remote.to_string())) {
                continue;
            }
            let Some(provider) = known_at(known, dep) else {
                continue;
            };
            if let Some(def) = find_def(&provider.module, remote) {
                let saved = self.relax_visibility;
                self.relax_visibility = true;
                let result = self.elaborate_scheme(&def.scheme, span);
                self.relax_visibility = saved;
                return result.map(Some);
            }
            if let Some(found) =
                self.scheme_along(&provider.module, remote, known, dep, span, seen)?
            {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    /// The implementation word lists head dictionaries first and the method's own
    /// constraints last. A head dictionary is solved when the instance dictionary
    /// is built. A method constraint mentions a variable of the method, so the
    /// call site passes that dictionary.
    fn check_impl(
        &mut self,
        class: &ClassInfo,
        method: &ClassMethod,
        word: &SemScheme,
        head: &[TyId],
        span: Span,
    ) -> Result<(Vec<SemConstraint>, usize), Diagnostic> {
        let (need_in, need_out, need_effect, skolems, extras) =
            self.method_at_head(class, method, head);
        let (have_in, have_out, have_effect, context) = self.instantiate_scheme_neutral(word);
        self.unify_stack(have_in, need_in)
            .map_err(|message| self.error(span, message))?;
        self.unify_stack(have_out, need_out)
            .map_err(|message| self.error(span, message))?;
        self.unify_effect(have_effect, need_effect)
            .map_err(|message| self.error(span, message))?;
        if context.len() < extras.len() {
            return Err(self.error(
                span,
                Error::TypeMismatch {
                    expected: self.show_constraints(&extras),
                    found: self.show_constraints(&context),
                },
            ));
        }
        let split = context.len() - extras.len();
        for (have, need) in context[split..].iter().zip(&extras) {
            if have.class_name != need.class_name || have.args.len() != need.args.len() {
                return Err(self.error(
                    span,
                    Error::TypeMismatch {
                        expected: self.show_constraint(need),
                        found: self.show_constraint(have),
                    },
                ));
            }
            for (have_arg, need_arg) in have.args.iter().zip(&need.args) {
                self.unify_ty(*have_arg, *need_arg)
                    .map_err(|message| self.error(span, message))?;
            }
        }
        let mut kept = Vec::new();
        for constraint in &context[..split] {
            let shown = self.show_constraint(constraint);
            if constraint
                .args
                .iter()
                .any(|arg| self.ty_has_skolem(*arg, &skolems, &mut Seen::default()))
            {
                return Err(self.error(span, Error::AmbiguousConstraint(shown)));
            }
            for arg in &constraint.args {
                if self.flexible(*arg, &mut Seen::default()) {
                    return Err(self.error(span, Error::AmbiguousConstraint(shown)));
                }
            }
            kept.push(constraint.clone());
        }
        Ok((kept, extras.len()))
    }

    /// A method variable that is not the class parameter. The implementation
    /// must work for every such variable, so a constraint still mentioning it
    /// is not determined by the instance head.
    fn ty_has_skolem(&self, ty: TyId, skolems: &[TyId], seen: &mut Seen) -> bool {
        let ty = self.find_ty(ty);
        if skolems.contains(&ty) {
            return true;
        }
        if !seen.ty.insert(ty) {
            return false;
        }
        match self.tys[ty.0 as usize].clone() {
            TyNode::Ctor(_, args) => args
                .into_iter()
                .any(|arg| self.ty_has_skolem(arg, skolems, seen)),
            TyNode::App(head, args) => {
                self.ty_has_skolem(head, skolems, seen)
                    || args
                        .into_iter()
                        .any(|arg| self.ty_has_skolem(arg, skolems, seen))
            }
            TyNode::Fun { input, output, .. } => {
                self.stack_has_skolem(input, skolems, seen)
                    || self.stack_has_skolem(output, skolems, seen)
            }
            TyNode::Alias { args, body, .. } => {
                args.into_iter()
                    .any(|arg| self.ty_has_skolem(arg, skolems, seen))
                    || self.ty_has_skolem(body, skolems, seen)
            }
            TyNode::Link(next) => self.ty_has_skolem(next, skolems, seen),
            _ => false,
        }
    }

    fn stack_has_skolem(&self, stack: StackId, skolems: &[TyId], seen: &mut Seen) -> bool {
        let stack = self.find_stack(stack);
        if !seen.stack.insert(stack) {
            return false;
        }
        match self.stacks[stack.0 as usize].clone() {
            StackNode::Cons(rest, ty) => {
                self.stack_has_skolem(rest, skolems, seen) || self.ty_has_skolem(ty, skolems, seen)
            }
            StackNode::Link(next) => self.stack_has_skolem(next, skolems, seen),
            _ => false,
        }
    }

    fn method_at_head(
        &mut self,
        class: &ClassInfo,
        method: &ClassMethod,
        head: &[TyId],
    ) -> (StackId, StackId, EffectId, Vec<TyId>, Vec<SemConstraint>) {
        let mut subst = Subst::default();
        let mut skolems = Vec::new();
        for ((_, param), arg) in class.params.iter().zip(head) {
            subst.ty.insert(*param, *arg);
        }
        for (name, id) in &method.scheme.tys {
            if subst.ty.contains_key(id) {
                continue;
            }
            let fresh = self.ty_rigid(name);
            skolems.push(fresh);
            if let Some(kind) = self.ty_kind.get(id).copied() {
                self.ty_kind.insert(fresh, kind);
            }
            subst.ty.insert(*id, fresh);
        }
        for tail in &method.scheme.tails {
            subst.stack.insert(tail.id, self.stack_var());
        }
        for effect in &method.scheme.effect_vars {
            let fresh = if effect.skolem {
                self.effect_rigid(&effect.name)
            } else {
                self.effect_var()
            };
            subst.effect.insert(effect.id, fresh);
        }
        let mut memo = Memo::default();
        let input = self.copy_stack(method.scheme.input, &subst, &mut memo);
        let output = self.copy_stack(method.scheme.output, &subst, &mut memo);
        let effect = self.copy_effect(method.scheme.effect, &subst, &mut memo);
        // The first constraint is the class itself, inserted when the class was installed.
        let extras = if method.scheme.constraints.is_empty() {
            Vec::new()
        } else {
            self.copy_constraints(&method.scheme.constraints[1..], &subst, &mut memo)
        };
        (input, output, effect, skolems, extras)
    }

    fn overlaps(&mut self, left: &InstanceInfo, right: &InstanceInfo) -> bool {
        if left.class_name != right.class_name || left.args.len() != right.args.len() {
            return false;
        }
        let (left_args, _, _, _, _) = self.copy_instance(left);
        let (right_args, _, _, _, _) = self.copy_instance(right);
        self.trial(|checker| {
            for (left_arg, right_arg) in left_args.iter().zip(&right_args) {
                checker.unify_ty(*left_arg, *right_arg)?;
            }
            Ok(())
        })
        .is_ok()
    }

    fn copy_instance(
        &mut self,
        inst: &InstanceInfo,
    ) -> (
        Vec<TyId>,
        Vec<SemConstraint>,
        Vec<InstanceMethod>,
        Option<SemConstraint>,
        Vec<SemConstraint>,
    ) {
        let mut subst = Subst::default();
        for (_, id) in &inst.vars {
            subst.ty.insert(*id, self.ty_var());
        }
        for tail in &inst.tails {
            subst.stack.insert(tail.id, self.stack_var());
        }
        let mut memo = Memo::default();
        let args = inst
            .args
            .iter()
            .map(|arg| self.copy_ty(*arg, &subst, &mut memo))
            .collect();
        let context = self.copy_constraints(&inst.context, &subst, &mut memo);
        let methods = inst
            .methods
            .iter()
            .map(|method| InstanceMethod {
                name: method.name.clone(),
                word: method.word.clone(),
                arity: method.arity,
                extra: method.extra,
                context: self.copy_constraints(&method.context, &subst, &mut memo),
            })
            .collect();
        let forward = inst.forward.as_ref().map(|target| SemConstraint {
            class_name: target.class_name.clone(),
            args: target
                .args
                .iter()
                .map(|arg| self.copy_ty(*arg, &subst, &mut memo))
                .collect(),
        });
        let supers = self.copy_constraints(&inst.supers, &subst, &mut memo);
        (args, context, methods, forward, supers)
    }

    fn copy_constraints(
        &mut self,
        constraints: &[SemConstraint],
        subst: &Subst,
        memo: &mut Memo,
    ) -> Vec<SemConstraint> {
        constraints
            .iter()
            .map(|constraint| SemConstraint {
                class_name: constraint.class_name.clone(),
                args: constraint
                    .args
                    .iter()
                    .map(|arg| self.copy_ty(*arg, subst, memo))
                    .collect(),
            })
            .collect()
    }

    /// Class parameters are replaced by `args`. The arguments stay the same ids.
    fn substitute_constraints(
        &mut self,
        params: &[(String, TyId)],
        args: &[TyId],
        constraints: &[SemConstraint],
    ) -> Vec<SemConstraint> {
        let mut subst = Subst::default();
        for ((_, param), arg) in params.iter().zip(args) {
            subst.ty.insert(*param, *arg);
        }
        let mut memo = Memo::default();
        self.copy_constraints(constraints, &subst, &mut memo)
    }

    /// Solve now when the head is concrete. `empty` and `pure` pin it from the
    /// result, which is not known until the body has been unified.
    pub(super) fn solve_or_defer(
        &mut self,
        constraints: &[SemConstraint],
        span: Span,
    ) -> Result<(), Diagnostic> {
        if self.constraints_flexible(constraints) {
            self.deferred.push(DeferredUse {
                span,
                constraints: constraints.to_vec(),
            });
            return Ok(());
        }
        self.solve_all(constraints, span)?;
        Ok(())
    }

    fn constraints_flexible(&self, constraints: &[SemConstraint]) -> bool {
        constraints.iter().any(|constraint| {
            constraint
                .args
                .iter()
                .any(|ty| self.flexible(*ty, &mut Seen::default()))
        })
    }

    pub(super) fn dicts_for_use(
        &mut self,
        constraints: &[SemConstraint],
        span: Span,
    ) -> Result<Option<Vec<Dict>>, Diagnostic> {
        if let Some(dicts) = self.use_dicts.get(&span) {
            return Ok(Some(dicts.clone()));
        }
        if self.constraints_flexible(constraints) {
            self.deferred.push(DeferredUse {
                span,
                constraints: constraints.to_vec(),
            });
            return Ok(None);
        }
        Ok(Some(self.solve_all(constraints, span)?))
    }

    pub(super) fn finish_deferred(&mut self) -> Result<(), Diagnostic> {
        self.finish_deferred_fields()?;
        let pending = std::mem::take(&mut self.deferred);
        for item in pending {
            if let Some(constraint) = item.constraints.iter().find(|constraint| {
                constraint
                    .args
                    .iter()
                    .any(|ty| self.flexible(*ty, &mut Seen::default()))
            }) {
                let shown = self.show_constraint(constraint);
                return Err(self.error(item.span, Error::AmbiguousConstraint(shown)));
            }
            let dicts = self.solve_all(&item.constraints, item.span)?;
            self.use_dicts.insert(item.span, dicts);
        }
        Ok(())
    }

    fn solve_all(
        &mut self,
        constraints: &[SemConstraint],
        span: Span,
    ) -> Result<Vec<Dict>, Diagnostic> {
        let mut dicts = Vec::new();
        for constraint in constraints {
            dicts.push(self.solve_one(constraint, span)?);
        }
        Ok(dicts)
    }

    fn solve_one(&mut self, constraint: &SemConstraint, span: Span) -> Result<Dict, Diagnostic> {
        let key = self.show_constraint(constraint);
        if self.solving.iter().any(|seen| seen == &key) {
            return Err(self.error(span, Error::CyclicInstance(key)));
        }
        if let Some(index) = self.match_assumption(constraint) {
            return Ok(Dict::Assumption(index));
        }
        if let Some(dict) = self.entail(constraint, span)? {
            return Ok(dict);
        }
        self.solving.push(key);
        let saved = (
            self.frozen_ty.clone(),
            self.frozen_stack.clone(),
            self.frozen_effect.clone(),
        );
        for arg in &constraint.args {
            self.freeze_ty(*arg);
        }
        let instances = self.instances.clone();
        let mut found = None;
        let mut failure = None;
        for inst in &instances {
            if inst.class_name != constraint.class_name {
                continue;
            }
            let Ok((context, methods, forward, supers)) =
                self.match_instance(inst, &constraint.args)
            else {
                continue;
            };
            let mut skip = false;
            if let Err(error) = self.solve_all(&context, span) {
                if error.code == "PL0088" {
                    skip = true;
                } else {
                    failure = Some(error);
                }
            }
            if failure.is_some() {
                break;
            }
            if skip {
                continue;
            }
            let dict = if let Some(target) = forward {
                let inner = match self.solve_one(&target, span) {
                    Ok(dict) => dict,
                    Err(error) if error.code == "PL0088" => {
                        continue;
                    }
                    Err(error) => {
                        failure = Some(error);
                        break;
                    }
                };
                let mut super_dicts = Vec::new();
                for sup in &supers {
                    match self.solve_one(sup, span) {
                        Ok(dict) => super_dicts.push((sup.class_name.clone(), dict)),
                        Err(error) if error.code == "PL0088" => {
                            skip = true;
                            break;
                        }
                        Err(error) => {
                            failure = Some(error);
                            break;
                        }
                    }
                }
                if failure.is_some() {
                    break;
                }
                if skip {
                    continue;
                }
                if super_dicts.is_empty() {
                    inner
                } else {
                    match inner {
                        Dict::Instance { methods, .. } => Dict::Instance {
                            methods,
                            supers: super_dicts,
                        },
                        other => {
                            let matches_inner = super_dicts.iter().all(|(name, sup_dict)| {
                                matches!(
                                    sup_dict,
                                    Dict::Super { base, field }
                                        if field == name && base.as_ref() == &other
                                )
                            });
                            if matches_inner {
                                other
                            } else {
                                let method_names = self
                                    .classes
                                    .get(&inst.class_name)
                                    .map(|c| c.methods.iter().map(|m| m.name.clone()).collect())
                                    .unwrap_or_default();
                                Dict::Forward {
                                    base: Box::new(other),
                                    methods: method_names,
                                    supers: super_dicts,
                                }
                            }
                        }
                    }
                }
            } else {
                let mut resolved = Vec::new();
                for method in &methods {
                    match self.solve_all(&method.context, span) {
                        Ok(dicts) => resolved.push(ResolvedMethod {
                            name: method.name.clone(),
                            word: method.word.clone(),
                            origin: inst.origin.clone(),
                            dicts,
                            extra: method.extra,
                            arity: method.arity,
                        }),
                        Err(error) if error.code == "PL0088" => {
                            skip = true;
                            break;
                        }
                        Err(error) => {
                            failure = Some(error);
                            break;
                        }
                    }
                }
                if failure.is_some() {
                    break;
                }
                if skip {
                    continue;
                }
                let mut super_dicts = Vec::new();
                for sup in &supers {
                    match self.solve_one(sup, span) {
                        Ok(dict) => super_dicts.push((sup.class_name.clone(), dict)),
                        Err(error) if error.code == "PL0088" => {
                            skip = true;
                            break;
                        }
                        Err(error) => {
                            failure = Some(error);
                            break;
                        }
                    }
                }
                if failure.is_some() {
                    break;
                }
                if skip {
                    continue;
                }
                Dict::Instance {
                    methods: resolved,
                    supers: super_dicts,
                }
            };
            if found.is_some() {
                failure = Some(self.error(span, Error::IncoherentInstance));
                break;
            }
            found = Some(dict);
        }
        self.frozen_ty = saved.0;
        self.frozen_stack = saved.1;
        self.frozen_effect = saved.2;
        self.solving.pop();
        if let Some(error) = failure {
            return Err(error);
        }
        found.ok_or_else(|| {
            self.error(
                span,
                Error::NoInstance {
                    constraint: self.show_constraint(constraint),
                    needed_by: String::new(),
                },
            )
        })
    }

    fn match_assumption(&mut self, wanted: &SemConstraint) -> Option<usize> {
        let assumptions = self.assumptions.clone();
        for (index, assumption) in assumptions.iter().enumerate() {
            if assumption.class_name != wanted.class_name
                || assumption.args.len() != wanted.args.len()
            {
                continue;
            }
            let saved = (
                self.frozen_ty.clone(),
                self.frozen_stack.clone(),
                self.frozen_effect.clone(),
            );
            for arg in assumption.args.iter().chain(&wanted.args) {
                self.freeze_ty(*arg);
            }
            let ok = self
                .trial(|checker| {
                    for (have, need) in assumption.args.iter().zip(&wanted.args) {
                        checker.unify_ty(*have, *need)?;
                    }
                    Ok(())
                })
                .is_ok();
            self.frozen_ty = saved.0;
            self.frozen_stack = saved.1;
            self.frozen_effect = saved.2;
            if ok {
                return Some(index);
            }
        }
        None
    }

    fn match_instance(
        &mut self,
        inst: &InstanceInfo,
        wanted: &[TyId],
    ) -> Result<
        (
            Vec<SemConstraint>,
            Vec<InstanceMethod>,
            Option<SemConstraint>,
            Vec<SemConstraint>,
        ),
        Error,
    > {
        if inst.args.len() != wanted.len() {
            return Err(Error::Arity);
        }
        let (args, context, methods, forward, supers) = self.copy_instance(inst);
        let saved = (
            self.frozen_ty.clone(),
            self.frozen_stack.clone(),
            self.frozen_effect.clone(),
        );
        for arg in wanted {
            self.freeze_ty(*arg);
        }
        let result = self.trial(|checker| {
            for (got, need) in args.iter().zip(wanted) {
                checker.unify_ty(*got, *need)?;
            }
            Ok((context, methods, forward, supers))
        });
        self.frozen_ty = saved.0;
        self.frozen_stack = saved.1;
        self.frozen_effect = saved.2;
        result
    }

    /// The subclass instance needs each superclass instance for the same head.
    /// A matching head is enough: its method context is solved when the
    /// dictionary is built, which is how `Comparable (Box a)` keeps `Comparable a`.
    fn require_superclass_instances(
        &mut self,
        head: &str,
        names: &[(String, TyId)],
        constraints: &[SemConstraint],
        span: Span,
    ) -> Result<(), Diagnostic> {
        let instances = self.instances.clone();
        for constraint in constraints {
            let matched = instances.iter().any(|inst| {
                inst.class_name == constraint.class_name
                    && self.instance_head_matches(inst, &constraint.args)
            });
            if !matched {
                return Err(self.error(
                    span,
                    Error::NoInstance {
                        constraint: self.show_constraint_named(constraint, names, &[]),
                        needed_by: head.to_string(),
                    },
                ));
            }
        }
        Ok(())
    }

    fn instance_head_matches(&mut self, inst: &InstanceInfo, wanted: &[TyId]) -> bool {
        if inst.args.len() != wanted.len() {
            return false;
        }
        let (args, _, _, _, _) = self.copy_instance(inst);
        let saved = (
            self.frozen_ty.clone(),
            self.frozen_stack.clone(),
            self.frozen_effect.clone(),
        );
        for arg in wanted {
            self.freeze_ty(*arg);
        }
        let mark = self.trail.len();
        let recording = self.recording;
        self.recording = true;
        let mut ok = true;
        for (got, need) in args.iter().zip(wanted) {
            if self.unify_ty(*got, *need).is_err() {
                ok = false;
                break;
            }
        }
        self.undo(mark);
        self.recording = recording;
        self.frozen_ty = saved.0;
        self.frozen_stack = saved.1;
        self.frozen_effect = saved.2;
        ok
    }

    /// An assumption's superclasses cover `wanted`. The projection is one chain
    /// of fields. Several paths from one assumption are the same dictionary, so
    /// the shortest chain is enough. A second assumption that also covers
    /// `wanted` is incoherent.
    fn entail(&mut self, wanted: &SemConstraint, span: Span) -> Result<Option<Dict>, Diagnostic> {
        let assumptions = self.assumptions.clone();
        let mut found = None;
        for (index, assumption) in assumptions.iter().enumerate() {
            let paths = self.entail_paths(
                &assumption.class_name,
                &assumption.args,
                wanted,
                &HashSet::new(),
            )?;
            if paths.is_empty() {
                continue;
            }
            if found.is_some() {
                return Err(self.error(span, Error::IncoherentInstance));
            }
            let path = paths
                .iter()
                .min_by_key(|path| path.len())
                .expect("a non-empty path list has a shortest path");
            let mut dict = Dict::Assumption(index);
            for field in path {
                dict = Dict::Super {
                    base: Box::new(dict),
                    field: field.clone(),
                };
            }
            found = Some(dict);
        }
        Ok(found)
    }

    fn entail_paths(
        &mut self,
        class_name: &str,
        args: &[TyId],
        wanted: &SemConstraint,
        seen: &HashSet<String>,
    ) -> Result<Vec<Vec<String>>, Diagnostic> {
        if seen.contains(class_name) {
            return Ok(Vec::new());
        }
        let Some(class) = self.classes.get(class_name).cloned() else {
            return Ok(Vec::new());
        };
        let supers = self.substitute_constraints(&class.params, args, &class.supers);
        let mut next_seen = seen.clone();
        next_seen.insert(class_name.to_string());
        let mut paths = Vec::new();
        for sup in &supers {
            if self.constraints_match(sup, wanted) {
                paths.push(vec![sup.class_name.clone()]);
            }
            for mut path in self.entail_paths(&sup.class_name, &sup.args, wanted, &next_seen)? {
                path.insert(0, sup.class_name.clone());
                paths.push(path);
            }
        }
        Ok(paths)
    }

    /// True when both constraints are the same class and the arguments already agree.
    /// Links made by the comparison are dropped: entailment does not instantiate.
    fn constraints_match(&mut self, have: &SemConstraint, need: &SemConstraint) -> bool {
        if have.class_name != need.class_name || have.args.len() != need.args.len() {
            return false;
        }
        let saved = self.frozen_ty.clone();
        for arg in have.args.iter().chain(&need.args) {
            self.freeze_ty(*arg);
        }
        let mark = self.trail.len();
        let recording = self.recording;
        self.recording = true;
        let mut ok = true;
        for (have_arg, need_arg) in have.args.iter().zip(&need.args) {
            if self.unify_ty(*have_arg, *need_arg).is_err() {
                ok = false;
                break;
            }
        }
        self.undo(mark);
        self.recording = recording;
        self.frozen_ty = saved;
        ok
    }

    fn show_constraint(&self, constraint: &SemConstraint) -> String {
        let mut out = constraint.class_name.clone();
        for arg in &constraint.args {
            out.push(' ');
            out.push_str(&self.show_ty(*arg));
        }
        out
    }

    /// Like [`Self::show_constraint`], but a quantified variable keeps its name.
    pub(super) fn show_constraint_named(
        &self,
        constraint: &SemConstraint,
        names: &[(String, TyId)],
        tails: &[(String, StackId)],
    ) -> String {
        let mut out = constraint.class_name.clone();
        for arg in &constraint.args {
            out.push(' ');
            out.push_str(&self.show_ty_named(*arg, names, tails));
        }
        out
    }

    pub(super) fn show_ty_named(
        &self,
        id: TyId,
        names: &[(String, TyId)],
        tails: &[(String, StackId)],
    ) -> String {
        let id = self.find_ty(id);
        if let Some((name, _)) = names.iter().find(|(_, var)| self.find_ty(*var) == id) {
            if matches!(
                self.tys[id.0 as usize],
                TyNode::Var | TyNode::Template | TyNode::Rigid(_)
            ) {
                return name.clone();
            }
        }
        match self.tys[id.0 as usize].clone() {
            TyNode::Ctor(name, args) if args.is_empty() => self.display_ctor_name(&name),
            TyNode::Ctor(name, args) => {
                let mut out = format!("({}", self.display_ctor_name(&name));
                for arg in args {
                    out.push(' ');
                    out.push_str(&self.show_ty_named(arg, names, tails));
                }
                out.push(')');
                out
            }
            TyNode::App(head, args) => {
                let mut out = format!("({}", self.show_ty_named(head, names, tails));
                for arg in args {
                    out.push(' ');
                    out.push_str(&self.show_ty_named(arg, names, tails));
                }
                out.push(')');
                out
            }
            TyNode::Fun {
                input,
                output,
                effect,
                ..
            } => {
                let in_tail = self.stack_tail(input);
                let out_tail = self.stack_tail(output);
                let omit_tail = (in_tail == out_tail
                    && !tails.iter().any(|(_, tid)| *tid == in_tail))
                .then_some(in_tail);
                let in_str = self.show_stack_named(input, names, tails, omit_tail);
                let out_str = self.show_stack_named(output, names, tails, omit_tail);
                let body = match (in_str.is_empty(), out_str.is_empty()) {
                    (true, true) => "--".to_string(),
                    (true, false) => format!("-- {out_str}"),
                    (false, true) => format!("{in_str} --"),
                    (false, false) => format!("{in_str} -- {out_str}"),
                };
                format!("({body}{})", self.effect_suffix(effect))
            }
            TyNode::Alias { body, .. } => self.show_ty_named(body, names, tails),
            TyNode::Link(next) => self.show_ty_named(next, names, tails),
            TyNode::Rigid(name) => name,
            TyNode::Var | TyNode::Template => self.show_ty(id),
        }
    }

    fn show_constraints(&self, constraints: &[SemConstraint]) -> String {
        if constraints.is_empty() {
            return "no constraint".to_string();
        }
        constraints
            .iter()
            .map(|constraint| self.show_constraint(constraint))
            .collect::<Vec<_>>()
            .join(", ")
    }

    pub(super) fn is_class_method(&self, name: &str) -> bool {
        self.class_methods.contains(name)
    }
}

/// The class and the types written on the instance: `Eq (Maybe a)`.
fn written_head(class: &str, args: &[Type]) -> String {
    let mut out = class.to_string();
    for arg in args {
        out.push(' ');
        out.push_str(&type_string(arg));
    }
    out
}

fn with_head(diag: Diagnostic, head: &str) -> Diagnostic {
    Diagnostic::with_code(diag.span, diag.code, format!("{} {head}", diag.message))
}

fn with_method(diag: Diagnostic, head: &str, method: &str) -> Diagnostic {
    Diagnostic::with_code(
        diag.span,
        diag.code,
        format!("{head} method {method}: {}", diag.message),
    )
}
