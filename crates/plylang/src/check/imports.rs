use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

use crate::ast::{
    Class, Exports, Import, ImportKind, ImportedName, Item, Module, Scheme, Stack, StackEffect,
    Synonym, Term, TermNode, Type, Var,
};
use crate::codes::Error;
use crate::diagnostic::{Diagnostic, Related};
use crate::is_upper;
use crate::span::Span;

use super::{
    file_key, Checker, CtorInfo, CtorWord, DataType, KindId, KnownModule, Scope, SemScheme,
    StackId, SynBody, TyId, TyNode,
};

impl Checker {
    /// A public name may mention an exported type, a builtin, or an imported type.
    /// A type declared here and absent from `@` would be printed without a definition.
    pub(super) fn check_closed_surface(&mut self, module: &Module) -> Result<(), Diagnostic> {
        let Some(list) = module.exports.list() else {
            return Ok(());
        };
        for item in &module.items {
            let (span, hidden) = match item {
                Item::Def(def) if list.has(&def.name) => {
                    (def.name_span, hidden_in_scheme(module, &def.scheme))
                }
                Item::Data(data) => {
                    let mut hidden = None;
                    if !data.opaque {
                        for ctor in &data.ctors {
                            if !list.has(&ctor.name) {
                                continue;
                            }
                            for field in &ctor.fields {
                                if let Some(name) = hidden_type(module, &field.ty) {
                                    hidden = Some(name);
                                    break;
                                }
                            }
                        }
                    }
                    (data.name_span, hidden)
                }
                Item::Synonym(synonym) if list.has(&synonym.name) => {
                    (synonym.name_span, hidden_type(module, &synonym.rhs))
                }
                Item::Var(var) if list.has(&var.name) => {
                    (var.name_span, hidden_type(module, &var.ty))
                }
                Item::Exec(terms) => {
                    let mut hidden = None;
                    let mut span = module.span;
                    for term in terms {
                        match &term.node {
                            TermNode::VarDecl {
                                name,
                                name_span,
                                ty: Some(ty),
                                ..
                            } if list.has(name) => {
                                if let Some(h) = hidden_type(module, ty) {
                                    hidden = Some(h);
                                    span = *name_span;
                                    break;
                                }
                            }
                            TermNode::LocalDef(def) if list.has(&def.name) => {
                                if let Some(h) = hidden_in_scheme(module, &def.scheme) {
                                    hidden = Some(h);
                                    span = def.name_span;
                                    break;
                                }
                            }
                            _ => {}
                        }
                    }
                    (span, hidden)
                }
                Item::Class(class)
                    if list.has(&class.name)
                        || class.methods.iter().any(|method| list.has(&method.name)) =>
                {
                    let mut hidden = None;
                    for method in &class.methods {
                        if let Some(name) = hidden_in_scheme(module, &method.scheme) {
                            hidden = Some(name);
                            break;
                        }
                    }
                    (class.name_span, hidden)
                }
                _ => continue,
            };
            if let Some(name) = hidden {
                return Err(self.error(span, Error::PrivateInScheme(name)));
            }
        }
        Ok(())
    }


    pub(super) fn install_data(&mut self, data: &crate::ast::Data) -> Result<(), Diagnostic> {
        self.add_data(data, None, "", None, data.name_span)
    }

    /// `only` selects constructor words. `None` exports every constructor and
    /// rejects a data type that is already staged. An empty set stages the
    /// type for patterns without putting its constructors in scope.
    /// `origin` is the declaring file. A second file with the same name is a
    /// different type, so it is not the one already in `datas`.
    pub(super) fn add_data(
        &mut self,
        data: &crate::ast::Data,
        only: Option<&HashSet<String>>,
        origin: &str,
        provider: Option<&Module>,
        span: Span,
    ) -> Result<(), Diagnostic> {
        if self.builtin_types.contains(&data.name) {
            return Err(self.error(span, Error::CannotRedefineBuiltin(data.name.to_string())));
        }
        if let Some(stored) = self.datas.get(&data.name) {
            if stored.origin != origin || only.is_none() {
                return Err(self.error(span, Error::DuplicateDefinition(data.name.to_string())));
            }
            return self.export_ctors(&data.name, only, span);
        }
        if !self.installed.insert(data.name.clone()) {
            return Err(self.error(
                data.name_span,
                Error::DuplicateDefinition(data.name.to_string()),
            ));
        }
        let mut param_scope = Scope::new();
        for param in &data.params {
            if param_scope.tys.contains_key(param) {
                return Err(self.error(
                    data.name_span,
                    Error::DuplicateTypeVariable(param.to_string()),
                ));
            }
            let kind = self.kind_type();
            let id = self.ty_of_kind(kind);
            param_scope.tys.insert(param.clone(), id);
            param_scope.quantified_tys.push((param.clone(), id));
        }
        let params: Vec<TyId> = param_scope
            .quantified_tys
            .iter()
            .map(|(_, id)| *id)
            .collect();
        let mut ctors = Vec::new();
        for ctor in &data.ctors {
            let mut scope = Scope {
                tys: param_scope.tys.clone(),
                tails: HashMap::new(),
                effects: HashMap::new(),
                implicit_effect: None,
                quantified_tys: param_scope.quantified_tys.clone(),
                quantified_tails: Vec::new(),
                quantified_effects: Vec::new(),
                nested: false,
            };
            let mut fields = Vec::new();
            for field in &ctor.fields {
                fields.push(self.elab_type(&field.ty, &mut scope, ctor.span)?);
            }
            let tail = self.fresh_tail(&mut scope, "", false);
            let effect = self.fresh_effect(&mut scope, "", true);
            let mut input = tail;
            for field in &fields {
                input = self.stack_cons(input, *field);
            }
            let result = self.ty_ctor(&data.name, params.clone());
            let output = self.stack_cons(tail, result);
            let scheme = SemScheme {
                tys: scope.quantified_tys,
                tails: scope.quantified_tails,
                constraints: Vec::new(),
                input,
                output,
                effect_vars: scope.quantified_effects,
                effect,
            };
            let export = match only {
                None => true,
                Some(names) => names.contains(&ctor.name),
            };
            if export {
                let word_span = if only.is_none() { ctor.span } else { span };
                self.export_word(&ctor.name, scheme.clone(), word_span)?;
                self.note_ctor(&data.name, &ctor.name, fields.len());
            }
            let public = match provider {
                Some(module) => ctor_is_public(module, data, &ctor.name),
                None => !data.opaque,
            };
            ctors.push(CtorInfo {
                name: ctor.name.clone(),
                names: ctor.fields.iter().map(|field| field.name.clone()).collect(),
                fields,
                word: Some(scheme),
                public,
            });
        }
        self.datas.insert(
            data.name.clone(),
            DataType {
                params,
                ctors,
                newtype: data.newtype,
                opaque: data.opaque,
                origin: origin.to_string(),
            },
        );
        Ok(())
    }

    pub(super) fn register_synonym(&mut self, synonym: &Synonym) -> Result<(), Diagnostic> {
        if self.builtin_types.contains(&synonym.name) {
            return Err(self.error(
                synonym.name_span,
                Error::CannotRedefineBuiltin(synonym.name.to_string()),
            ));
        }
        if self.type_arity.contains_key(&synonym.name) {
            return Err(self.error(
                synonym.name_span,
                Error::DuplicateDefinition(synonym.name.to_string()),
            ));
        }
        self.type_arity
            .insert(synonym.name.clone(), synonym.params.len());
        self.synonyms
            .insert(synonym.name.clone(), SynBody::from(synonym, false));
        Ok(())
    }

    /// Every synonym is registered first, so a right-hand side may name another.
    pub(super) fn check_synonym_bodies(&mut self, module: &Module) -> Result<(), Diagnostic> {
        let names: Vec<(String, usize, Span)> = module
            .items
            .iter()
            .filter_map(|item| match item {
                Item::Synonym(synonym) => Some((
                    synonym.name.clone(),
                    synonym.params.len(),
                    synonym.name_span,
                )),
                _ => None,
            })
            .collect();
        for (name, count, span) in names {
            let mut args = Vec::with_capacity(count);
            for _ in 0..count {
                let kind = self.kind_type();
                args.push(self.ty_of_kind(kind));
            }
            let (ty, kind) = self.expand_synonym(&name, &args, span)?;
            self.demand_type(ty, kind, span)?;
        }
        Ok(())
    }

    pub(super) fn export_ctors(
        &mut self,
        data_name: &str,
        only: Option<&HashSet<String>>,
        span: Span,
    ) -> Result<(), Diagnostic> {
        let stored = self.datas.get(data_name).cloned().expect("data was staged");
        for ctor in &stored.ctors {
            let export = match only {
                None => true,
                Some(names) => names.contains(&ctor.name),
            };
            if !export {
                continue;
            }
            let Some(scheme) = ctor.word.clone() else {
                continue;
            };
            self.export_word(&ctor.name, scheme, span)?;
            self.note_ctor(data_name, &ctor.name, ctor.fields.len());
        }
        Ok(())
    }

    pub(super) fn note_ctor(&mut self, type_name: &str, ctor: &str, fields: usize) {
        self.ctor_words.insert(
            ctor.to_string(),
            CtorWord {
                type_name: type_name.to_string(),
                fields,
            },
        );
    }

    /// The name the provider published, when this spelling was renamed or aliased.
    pub(super) fn canonical<'a>(&'a self, name: &'a str) -> &'a str {
        self.renamed.get(name).map(String::as_str).unwrap_or(name)
    }

    /// The constructor word in scope builds `type_name`.
    pub(super) fn constructor_open(&self, type_name: &str, ctor: &str) -> Result<(), Error> {
        match self.ctor_words.get(ctor) {
            Some(word) if word.type_name == type_name => Ok(()),
            Some(_) => Err(Error::ConstructorNotOf {
                name: ctor.to_string(),
                type_name: type_name.to_string(),
            }),
            None => Err(Error::UndefinedWord(ctor.to_string())),
        }
    }

    /// True when any visible constructor spelling (unqualified, qualified, or renamed)
    /// builds `type_name` with canonical constructor name `ctor`.
    pub(super) fn has_open_ctor(&self, type_name: &str, ctor: &str) -> bool {
        self.ctor_words
            .iter()
            .any(|(local, word)| word.type_name == type_name && self.canonical(local) == ctor)
    }

    pub(super) fn export_ctors_named(
        &mut self,
        provider: &Module,
        remote: &str,
        local: &str,
        span: Span,
        origin: &str,
    ) -> Result<(), Diagnostic> {
        let data = data_of_ctor(provider, remote).expect("constructor was found");
        if let Some(stored) = self.datas.get(&data.name) {
            if stored.origin != origin {
                return Err(self.error(span, Error::DuplicateDefinition(data.name.to_string())));
            }
        } else {
            let none = HashSet::new();
            self.add_data(data, Some(&none), origin, Some(provider), span)?;
        }
        let stored = self
            .datas
            .get(&data.name)
            .cloned()
            .expect("data was staged");
        let Some(ctor) = stored.ctors.iter().find(|ctor| ctor.name == remote) else {
            return Ok(());
        };
        let Some(scheme) = ctor.word.clone() else {
            return Ok(());
        };
        self.export_word(local, scheme, span)?;
        self.note_ctor(&data.name, local, ctor.fields.len());
        Ok(())
    }

    pub(super) fn export_word(&mut self, name: &str, scheme: SemScheme, span: Span) -> Result<(), Diagnostic> {
        if self.builtin_words.contains(name) {
            return Err(self.error(span, Error::CannotRedefineBuiltin(name.to_string())));
        }
        if self.words.contains_key(name) {
            return Err(self.error(span, Error::DuplicateDefinition(name.to_string())));
        }
        self.words.insert(name.to_string(), scheme);
        Ok(())
    }

    /// Bring the selected public names of `provider` into scope.
    /// `known` includes `provider` and the modules its signatures mention.
    /// The first missing name fails the check. `plylang check` uses this.
    pub(crate) fn import_resolved(
        &mut self,
        provider: &Module,
        import: &Import,
        known: &[KnownModule],
    ) -> Result<(), Diagnostic> {
        self.import_names(provider, import, known, false)
            .map(|_| ())
    }

    /// Editor path. A missing name is recorded and skipped. The names that
    /// are published still bind. Staging a type or a class still fails the check.
    pub(super) fn import_noting(
        &mut self,
        provider: &Module,
        import: &Import,
        known: &[KnownModule],
    ) -> Result<Vec<Diagnostic>, Diagnostic> {
        self.import_names(provider, import, known, true)
    }

    pub(super) fn import_names(
        &mut self,
        provider: &Module,
        import: &Import,
        known: &[KnownModule],
        noting: bool,
    ) -> Result<Vec<Diagnostic>, Diagnostic> {
        let canonical = self.canonicalize_known(known);
        let known = canonical.as_slice();
        let saved = self.enter_known_arities(known);
        let result = self.import_with_extra(provider, import, known, noting);
        self.leave_known_arities(saved);
        result
    }

    fn enter_known_arities(&mut self, known: &[KnownModule]) -> HashMap<String, usize> {
        for known_module in known {
            if !known_module.origin.is_empty()
                && !self.seen_arity_origins.insert(known_module.origin.clone())
            {
                continue;
            }
            for item in &known_module.module.items {
                match item {
                    Item::Data(data) => {
                        self.known_extra_arity
                            .entry(data.name.clone())
                            .or_insert(data.params.len());
                    }
                    Item::Synonym(synonym) => {
                        self.known_extra_arity
                            .entry(synonym.name.clone())
                            .or_insert(synonym.params.len());
                    }
                    Item::Def(_)
                    | Item::Class(_)
                    | Item::Instance(_)
                    | Item::Var(_)
                    | Item::Exec(_)
                    | Item::Probe(_) => {}
                }
            }
        }
        let saved = std::mem::take(&mut self.extra_arity);
        std::mem::swap(&mut self.extra_arity, &mut self.known_extra_arity);
        saved
    }

    fn leave_known_arities(&mut self, saved: HashMap<String, usize>) {
        std::mem::swap(&mut self.extra_arity, &mut self.known_extra_arity);
        self.extra_arity = saved;
    }

    pub(super) fn import_with_extra(
        &mut self,
        _provider: &Module,
        import: &Import,
        known: &[KnownModule],
        noting: bool,
    ) -> Result<Vec<Diagnostic>, Diagnostic> {
        let unseen: Vec<KnownModule> = known
            .iter()
            .filter(|km| km.origin.is_empty() || !self.seen_type_origins.contains(&km.origin))
            .cloned()
            .collect();
        if !unseen.is_empty() {
            self.stash_known_synonyms(&unseen);
            let none = HashSet::new();
            for known_module in &unseen {
                for item in &known_module.module.items {
                    if let Item::Data(data) = item {
                        // A type absent from `@` stays in its file. A public constructor
                        // is staged when that name is imported.
                        if !type_is_public(&known_module.module, &data.name) {
                            continue;
                        }
                        self.add_data(
                            data,
                            Some(&none),
                            &known_module.origin,
                            Some(&known_module.module),
                            import.span,
                        )?;
                    }
                }
            }
            // A superclass module is installed before the class that extends it.
            // Within one module, source order still applies.
            for module in dependency_order(&unseen) {
                for item in &module.items {
                    if let Item::Class(class) = item {
                        self.ensure_class(class)?;
                    }
                }
            }
            self.hide_unlisted_types(&unseen);
            for km in &unseen {
                if !km.origin.is_empty() {
                    self.seen_type_origins.insert(km.origin.clone());
                }
            }
        }
        let origin = known
            .first()
            .map(|known_module| known_module.origin.as_str())
            .unwrap_or("");
        let by_origin: HashMap<&str, &KnownModule> = known
            .iter()
            .map(|km| (km.origin.as_str(), km))
            .collect();
        let mut surfaces: HashMap<&str, (Vec<String>, HashSet<String>)> = HashMap::new();
        let surface = cached_surface(origin, &by_origin, &mut surfaces).0.clone();
        let surface_set = cached_surface(origin, &by_origin, &mut surfaces).1.clone();
        let mut noted = Vec::new();
        if let ImportKind::List(names) = &import.kind {
            for imported in names {
                if surface_set.contains(&imported.remote) {
                    continue;
                }
                let error = if noting {
                    self.missing_name(import, imported, origin, known)
                } else {
                    self.import_missing(import, &imported.remote)
                };
                if !noting {
                    return Err(error);
                }
                noted.push(error);
            }
        }
        if import.reexport {
            for (_remote, exported) in import.bindings(&surface) {
                let span = import
                    .names()
                    .iter()
                    .find(|item| item.local == exported)
                    .map(|item| item.span)
                    .unwrap_or(import.span);
                if self.reexported_names.contains_key(&exported) {
                    let error = self.error(span, Error::DuplicateDefinition(exported));
                    if !noting {
                        return Err(error);
                    }
                    noted.push(error);
                } else {
                    self.reexported_names.insert(exported, span);
                }
            }
        }
        for (remote, local) in import.bindings(&surface) {
            if let Err(error) = self.export_surface_name(
                origin,
                &remote,
                &local,
                &remote,
                import,
                &by_origin,
                &mut surfaces,
                &mut HashSet::new(),
            ) {
                let error = if noting {
                    self.pin_missing(error, import, &local, &remote, origin, known)
                } else {
                    error
                };
                if !noting {
                    return Err(error);
                }
                noted.push(error);
            }
        }
        Ok(noted)
    }

    /// Instances of `known`, after this module's classes exist.
    /// A `#` in an imported file can implement a class declared here.
    pub(crate) fn import_instances(&mut self, known: &[KnownModule]) -> Result<(), Diagnostic> {
        let origin = known
            .first()
            .map(|known_module| known_module.origin.as_str())
            .unwrap_or("");
        if !origin.is_empty() && self.seen_instances.contains(origin) {
            return Ok(());
        }
        let raw_known = known;
        let canonical = self.canonicalize_known(known);
        let known = canonical.as_slice();
        let saved = self.enter_known_arities(known);
        let result = self.import_instance_surface(origin, known, raw_known);
        self.leave_known_arities(saved);
        result
    }

    /// Arity of every type and synonym in this file, before imports.
    /// An imported class scheme can name one of them.
    pub(super) fn stage_local_types(&mut self, module: &Module) -> Result<(), Diagnostic> {
        for item in &module.items {
            match item {
                Item::Data(data) => {
                    if !self.builtin_types.contains(&data.name) {
                        self.type_arity.insert(data.name.clone(), data.params.len());
                    }
                }
                Item::Synonym(synonym) => {
                    if !self.synonyms.contains_key(&synonym.name) {
                        self.register_synonym(synonym)?;
                    }
                }
                Item::Def(_)
                | Item::Class(_)
                | Item::Instance(_)
                | Item::Var(_)
                | Item::Exec(_)
                | Item::Probe(_) => {}
            }
        }
        Ok(())
    }

    pub(super) fn register_local_classes(&mut self, module: &Module) -> Result<(), Diagnostic> {
        for item in &module.items {
            if let Item::Class(class) = item {
                self.register_class(class)?;
            }
        }
        Ok(())
    }

    /// Bring one published name into scope. `name` is what `origin` publishes.
    /// `local` is the spelling in the module being checked. A provider that
    /// renamed the name on its own import or re-export is followed by that remote.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn export_surface_name<'k>(
        &mut self,
        origin: &'k str,
        name: &str,
        local: &str,
        asked: &str,
        import: &Import,
        by_origin: &HashMap<&'k str, &'k KnownModule>,
        surfaces: &mut HashMap<&'k str, (Vec<String>, HashSet<String>)>,
        seen: &mut HashSet<(String, String)>,
    ) -> Result<(), Diagnostic> {
        if !seen.insert((origin.to_string(), name.to_string())) {
            return Err(self.import_missing(import, asked));
        }
        let Some(known_module) = by_origin.get(origin).copied() else {
            return Err(self.import_missing(import, asked));
        };
        let module = &known_module.module;
        if module_has_public(module, name) {
            return self.export_imported(module, name, local, import, origin);
        }
        for (index, child) in module.imports.iter().enumerate() {
            if !child.reexport {
                continue;
            }
            let Some(dep) = known_module.deps.get(index) else {
                continue;
            };
            let Some(remote) = child.remote_of(name) else {
                continue;
            };
            if !cached_surface(dep.as_str(), by_origin, surfaces)
                .1
                .contains(remote)
            {
                continue;
            }
            return self.export_surface_name(
                dep.as_str(),
                remote,
                local,
                asked,
                import,
                by_origin,
                surfaces,
                seen,
            );
        }
        if name_on_surface(module, name) {
            for (index, child) in module.imports.iter().enumerate() {
                if child.reexport {
                    continue;
                }
                let Some(dep) = known_module.deps.get(index) else {
                    continue;
                };
                let Some(remote) = child.remote_of(name) else {
                    continue;
                };
                if !cached_surface(dep.as_str(), by_origin, surfaces)
                    .1
                    .contains(remote)
                {
                    continue;
                }
                return self.export_surface_name(
                    dep.as_str(),
                    remote,
                    local,
                    asked,
                    import,
                    by_origin,
                    surfaces,
                    seen,
                );
            }
        }
        Err(self.import_missing(import, asked))
    }

    pub(super) fn import_missing(&self, import: &Import, name: &str) -> Diagnostic {
        self.error(
            import.span,
            Error::ImportNotExported {
                path: import.path.to_string(),
                name: name.to_string(),
            },
        )
    }

    /// The editor underlines the imported name and jumps to the `@` that lost it.
    pub(super) fn missing_name(
        &self,
        import: &Import,
        imported: &ImportedName,
        origin: &str,
        known: &[KnownModule],
    ) -> Diagnostic {
        let error = self.error(
            imported.span,
            Error::ImportNotExported {
                path: import.path.to_string(),
                name: imported.remote.clone(),
            },
        );
        match self.export_break(origin, &imported.remote, &imported.remote, known) {
            Some(related) => error.relate(related),
            None => error,
        }
    }

    pub(super) fn pin_missing(
        &self,
        mut error: Diagnostic,
        import: &Import,
        local: &str,
        remote: &str,
        origin: &str,
        known: &[KnownModule],
    ) -> Diagnostic {
        if let Some(name) = import.names().iter().find(|item| item.local == local) {
            error.span = name.span;
        }
        if error.code == "PL0091" {
            if let Some(related) = self.export_break(origin, remote, remote, known) {
                error.related = Some(related);
            }
        }
        error
    }

    /// The module whose `@` drops `name`. A re-export is followed to that module.
    pub(super) fn export_break(
        &self,
        origin: &str,
        name: &str,
        asked: &str,
        known: &[KnownModule],
    ) -> Option<Related> {
        self.export_break_seen(origin, name, asked, known, &mut HashSet::new())
    }

    pub(super) fn export_break_seen(
        &self,
        origin: &str,
        name: &str,
        asked: &str,
        known: &[KnownModule],
        seen: &mut HashSet<String>,
    ) -> Option<Related> {
        if !seen.insert(origin.to_string()) {
            return None;
        }
        let known_module = known_at(known, origin)?;
        let module = &known_module.module;
        let here = Related {
            path: known_module.origin.clone(),
            span: public_mark(module),
            message: format!("does not export {asked}"),
        };
        if module_has_public(module, name) {
            return Some(here);
        }
        for (index, child) in module.imports.iter().enumerate() {
            if !child.reexport {
                continue;
            }
            if child.is_all() {
                continue;
            }
            let Some(dep) = known_module.deps.get(index) else {
                continue;
            };
            let Some(remote) = child.remote_of(name) else {
                continue;
            };
            if let Some(found) = self.export_break_seen(dep, remote, asked, known, seen) {
                return Some(found);
            }
        }
        if !name_on_surface(module, name) {
            return Some(here);
        }
        for (index, child) in module.imports.iter().enumerate() {
            if child.reexport || child.is_all() {
                continue;
            }
            let Some(dep) = known_module.deps.get(index) else {
                continue;
            };
            let Some(remote) = child.remote_of(name) else {
                continue;
            };
            if let Some(found) = self.export_break_seen(dep, remote, asked, known, seen) {
                return Some(found);
            }
        }
        Some(here)
    }

    /// A published scheme may name a type from the import closure. A type that
    /// this package kept off the `@` list is not one of those.
    pub(super) fn hide_unlisted_types(&mut self, known: &[KnownModule]) {
        let mut published = HashSet::new();
        let mut hidden = HashSet::new();
        for known_module in known {
            for item in &known_module.module.items {
                let name = match item {
                    Item::Data(data) => data.name.clone(),
                    Item::Synonym(synonym) => synonym.name.clone(),
                    _ => continue,
                };
                if type_is_public(&known_module.module, &name) {
                    published.insert(name);
                } else {
                    hidden.insert(name);
                }
            }
        }
        for name in hidden {
            if !published.contains(&name) {
                self.extra_arity.remove(&name);
            }
        }
    }

    pub(super) fn check_export_list(&mut self, module: &Module) -> Result<(), Diagnostic> {
        let Some(list) = module.exports.list() else {
            return Ok(());
        };
        let mut seen = HashSet::new();
        for item in &list.names {
            if !seen.insert(item.name.clone()) || self.reexported_names.contains_key(&item.name) {
                return Err(self.error(item.span, Error::DuplicateDefinition(item.name.clone())));
            }
            if crate::surface::defines(module, &item.name) || self.imported_name(&item.name) {
                continue;
            }
            return Err(self.error(item.span, Error::PublicName(item.name.clone())));
        }
        Ok(())
    }

    pub(super) fn imported_name(&self, name: &str) -> bool {
        if self.builtin_words.contains(name) || self.builtin_types.contains(name) {
            return false;
        }
        self.words.contains_key(name)
            || self.type_arity.contains_key(name)
            || self.visible_classes.contains(name)
    }

    pub(super) fn export_imported(
        &mut self,
        provider: &Module,
        remote: &str,
        local: &str,
        import: &Import,
        origin: &str,
    ) -> Result<(), Diagnostic> {
        if local != remote {
            self.renamed.insert(local.to_string(), remote.to_string());
        }
        let mut found = false;
        if let Some(data) = find_data(provider, remote) {
            self.publish_type(data, local, import.span)?;
            found = true;
        }
        if let Some(synonym) = find_synonym(provider, remote) {
            self.publish_synonym(synonym, local, import.span)?;
            found = true;
        }
        if data_of_ctor(provider, remote).is_some() {
            self.export_ctors_named(provider, remote, local, import.span, origin)?;
            found = true;
        }
        if let Some(def) = find_def(provider, remote) {
            let mut def = def.clone();
            def.name = local.to_string();
            def.name_span = import.span;
            let saved = self.relax_visibility;
            self.relax_visibility = true;
            let registered = self.register_def(&def);
            self.relax_visibility = saved;
            registered?;
            found = true;
        }
        if let Some((var_ty, var_span, mutable)) = find_var_type(provider, remote) {
            let saved = self.relax_visibility;
            self.relax_visibility = true;
            let registered = self.register_var_ast(local, var_span, &var_ty, mutable);
            self.relax_visibility = saved;
            registered?;
            found = true;
        }
        if find_class_item(provider, remote).is_some() {
            self.visible_classes.insert(local.to_string());
            found = true;
        }
        if self.export_imported_method(provider, remote, local, import.span)? {
            found = true;
        }
        if !found {
            return Err(self.error(
                import.span,
                Error::ImportNotExported {
                    path: import.path.to_string(),
                    name: remote.to_string(),
                },
            ));
        }
        Ok(())
    }

    pub(super) fn publish_type(
        &mut self,
        data: &crate::ast::Data,
        local: &str,
        span: Span,
    ) -> Result<(), Diagnostic> {
        if self.builtin_types.contains(local) {
            return Err(self.error(span, Error::CannotRedefineBuiltin(local.to_string())));
        }
        if self.type_arity.contains_key(local) {
            return Err(self.error(span, Error::DuplicateDefinition(local.to_string())));
        }
        self.type_arity.insert(local.to_string(), data.params.len());
        Ok(())
    }

    pub(super) fn publish_synonym(
        &mut self,
        synonym: &Synonym,
        local: &str,
        span: Span,
    ) -> Result<(), Diagnostic> {
        if self.builtin_types.contains(local) {
            return Err(self.error(span, Error::CannotRedefineBuiltin(local.to_string())));
        }
        if self.type_arity.contains_key(local) {
            return Err(self.error(span, Error::DuplicateDefinition(local.to_string())));
        }
        self.type_arity
            .insert(local.to_string(), synonym.params.len());
        self.synonyms
            .entry(local.to_string())
            .or_insert_with(|| SynBody::from(synonym, true));
        Ok(())
    }

    pub(super) fn stash_known_synonyms(&mut self, known: &[KnownModule]) {
        for known_module in known {
            for item in &known_module.module.items {
                if let Item::Synonym(synonym) = item {
                    if !type_is_public(&known_module.module, &synonym.name) {
                        continue;
                    }
                    self.synonyms
                        .entry(synonym.name.clone())
                        .or_insert_with(|| SynBody::from(synonym, true));
                }
            }
        }
    }

    pub(super) fn syn_in_scope(&self, name: &str) -> bool {
        self.synonyms.contains_key(name)
            && (self.type_arity.contains_key(name)
                || self.extra_arity.contains_key(name)
                || self.hidden_type_visible())
    }

    /// An imported synonym is expanded in its declaring module. A name written
    /// in this module still has to be imported.
    pub(super) fn hidden_type_visible(&self) -> bool {
        self.expanding
            .iter()
            .any(|name| self.synonyms.get(name).is_some_and(|body| body.open))
    }

    /// Elaborate a saturated synonym. The caller has already checked the arity.
    pub(super) fn expand_synonym(
        &mut self,
        name: &str,
        args: &[TyId],
        span: Span,
    ) -> Result<(TyId, KindId), Diagnostic> {
        if self.expanding.iter().any(|have| have == name) {
            return Err(self.error(span, Error::CyclicType(name.to_string())));
        }
        let body = self
            .synonyms
            .get(name)
            .cloned()
            .expect("synonym is in scope");
        self.expanding.push(name.to_string());
        let mut scope = Scope::new();
        for (param, arg) in body.params.iter().zip(args) {
            scope.tys.insert(param.clone(), *arg);
            if !self.ty_kind.contains_key(arg) {
                let kind = self.kind_type();
                self.ty_kind.insert(*arg, kind);
            }
        }
        let elaborated = self.elab_ty(&body.rhs, &mut scope, span);
        self.expanding.pop();
        let (body_ty, kind) = elaborated?;
        let alias = self.push_ty(TyNode::Alias {
            name: name.to_string(),
            args: args.to_vec(),
            body: body_ty,
        });
        Ok((alias, kind))
    }

    pub(super) fn register_def(&mut self, def: &crate::ast::Def) -> Result<(), Diagnostic> {
        if self.builtin_words.contains(&def.name) {
            return Err(self.error(
                def.name_span,
                Error::CannotRedefineBuiltin(def.name.to_string()),
            ));
        }
        if self.words.contains_key(&def.name) {
            return Err(self.error(
                def.name_span,
                Error::DuplicateDefinition(def.name.to_string()),
            ));
        }
        let scheme = self.elaborate_scheme(&def.scheme, def.name_span)?;
        self.words.insert(def.name.clone(), scheme);
        Ok(())
    }

    /// Register a module variable whose AST type is known (interface `.d.ply` or explicit annotation).
    pub(super) fn register_var_ast(
        &mut self,
        name: &str,
        span: Span,
        ty_ast: &Type,
        mutable: bool,
    ) -> Result<(), Diagnostic> {
        let mut scope = Scope::new();
        let ty = self.elab_type(ty_ast, &mut scope, span)?;
        self.register_module_var(name, span, ty, mutable)
    }

    pub(super) fn register_module_var(
        &mut self,
        name: &str,
        span: Span,
        ty: TyId,
        mutable: bool,
    ) -> Result<(), Diagnostic> {
        if self.builtin_words.contains(name) {
            return Err(self.error(span, Error::CannotRedefineBuiltin(name.to_string())));
        }
        if self.words.contains_key(name) {
            return Err(self.error(span, Error::DuplicateDefinition(name.to_string())));
        }
        let scheme = self.binding_scheme(ty);
        self.words.insert(name.to_string(), scheme);
        self.module_vars.insert(name.to_string(), ty);
        if !mutable {
            self.immutable_vars.insert(name.to_string());
        }
        Ok(())
    }

    pub(super) fn check_var_set(
        &mut self,
        span: Span,
        name: &str,
        stack: StackId,
    ) -> Result<StackId, Diagnostic> {
        let var_ty = if let Some(ty) = self
            .local_vars
            .iter()
            .rev()
            .find_map(|frame| frame.get(name).copied())
        {
            ty
        } else if let Some(&ty) = self.module_vars.get(name) {
            if self.immutable_vars.contains(name) {
                return Err(self.error(span, Error::ImmutableVar(name.to_string())));
            }
            ty
        } else {
            return Err(self.error(span, Error::UndefinedPlace(name.to_string())));
        };
        let (rest, got) = self.pop_slot(stack, span)?;
        self.unify_ty(got, var_ty)
            .map_err(|message| self.error(span, message))?;
        let effect = self.effect_var();
        self.pending_here = Some((stack, rest, effect));
        Ok(rest)
    }

}

/// Modules in an import closure, dependencies first.
/// The closure walk lists the provider first and is not a topological order:
/// a later import can be installed before the superclass it names.
pub(super) fn dependency_order(known: &[KnownModule]) -> Vec<&Module> {
    let mut by_key = HashMap::new();
    for (index, known_module) in known.iter().enumerate() {
        by_key.insert(file_key(&known_module.origin), index);
    }
    let mut edges = vec![Vec::new(); known.len()];
    for (index, known_module) in known.iter().enumerate() {
        for import in &known_module.module.imports {
            let Some(dep) = by_key.get(&file_key(&import.path)).copied() else {
                continue;
            };
            if dep != index {
                edges[index].push(dep);
            }
        }
    }
    let mut seen = vec![false; known.len()];
    let mut order = Vec::with_capacity(known.len());
    for index in 0..known.len() {
        visit_dependency(index, &edges, &mut seen, &mut order);
    }
    order
        .into_iter()
        .map(|index| known[index].module.as_ref())
        .collect()
}

pub(super) fn visit_dependency(index: usize, edges: &[Vec<usize>], seen: &mut [bool], order: &mut Vec<usize>) {
    if seen[index] {
        return;
    }
    seen[index] = true;
    for dep in &edges[index] {
        visit_dependency(*dep, edges, seen, order);
    }
    order.push(index);
}

/// `Ply/Applicable.ply`, `dist/Ply/Applicable.d.ply`, and `Ply/Applicable`
/// all key as `Applicable`. An interface path has to lose `.d.ply` whole.
/// Stripping `.ply` first leaves `Applicable.d`, and the superclass is missed.

pub(super) fn hidden_in_scheme(module: &Module, scheme: &Scheme) -> Option<String> {
    for constraint in &scheme.constraints {
        for arg in &constraint.args {
            if let Some(name) = hidden_type(module, arg) {
                return Some(name);
            }
        }
    }
    for ty in scheme
        .effect
        .input
        .items
        .iter()
        .chain(&scheme.effect.output.items)
    {
        if let Some(name) = hidden_type(module, ty) {
            return Some(name);
        }
    }
    None
}

/// `name` is a type or synonym declared in this module and absent from `@`.
pub(super) fn hidden_type(module: &Module, ty: &Type) -> Option<String> {
    match ty {
        Type::Var(_) => None,
        Type::Ctor(name) => hidden_local(module, name),
        Type::App(head, args) => hidden_type(module, head)
            .or_else(|| args.iter().find_map(|arg| hidden_type(module, arg))),
        Type::Fun(effect) => hidden_in_stacks(module, effect),
    }
}

pub(super) fn hidden_in_stacks(module: &Module, effect: &StackEffect) -> Option<String> {
    effect
        .input
        .items
        .iter()
        .chain(&effect.output.items)
        .find_map(|ty| hidden_type(module, ty))
}

pub(super) fn hidden_local(module: &Module, name: &str) -> Option<String> {
    let local = module.items.iter().any(|item| match item {
        Item::Data(data) => data.name == name,
        Item::Synonym(synonym) => synonym.name == name,
        _ => false,
    });
    if local && !type_is_public(module, name) {
        Some(name.to_string())
    } else {
        None
    }
}

pub(super) fn unready_mention(
    terms: &[Term],
    unready: &HashSet<String>,
    graph: &HashMap<String, BTreeSet<String>>,
) -> Option<(Span, String)> {
    for term in terms {
        match &term.node {
            TermNode::Word(name) | TermNode::VarSet { name, .. } if unready.contains(name) => {
                return Some((term.span, name.clone()));
            }
            TermNode::Word(name) => {
                if let Some(vars) = graph.get(name) {
                    if let Some(var) = vars.iter().find(|var| unready.contains(*var)) {
                        return Some((term.span, var.clone()));
                    }
                }
            }
            TermNode::Quote(inner) | TermNode::Array(inner) => {
                if let Some(found) = unready_mention(inner, unready, graph) {
                    return Some(found);
                }
            }
            TermNode::RecordConstruct { fields, .. } | TermNode::RecordUpdate { fields } => {
                for field in fields {
                    if let Some(found) = unready_mention(&field.terms, unready, graph) {
                        return Some(found);
                    }
                }
            }
            TermNode::Match(clauses) => {
                for clause in clauses {
                    if let Some(found) = unready_mention(&clause.body, unready, graph) {
                        return Some(found);
                    }
                }
            }
            _ => {}
        }
    }
    None
}

/// Module variables a word can reach through its body and the words it calls.
pub(super) fn var_graph(module: &Module) -> HashMap<String, BTreeSet<String>> {
    let var_names: HashSet<String> = module
        .top_var_decls()
        .into_iter()
        .map(|(name, _, _, _)| name.to_string())
        .collect();
    let mut direct: HashMap<String, (BTreeSet<String>, BTreeSet<String>)> = HashMap::new();
    for item in &module.items {
        let Item::Def(def) = item else {
            continue;
        };
        let mut vars = BTreeSet::new();
        let mut calls = BTreeSet::new();
        collect_var_uses(&def.body, &var_names, &mut vars, &mut calls);
        for clause in &def.clauses {
            collect_var_uses(&clause.body, &var_names, &mut vars, &mut calls);
        }
        direct.insert(def.name.clone(), (vars, calls));
    }
    let mut graph = HashMap::new();
    for name in direct.keys() {
        let mut seen = HashSet::new();
        let mut found = BTreeSet::new();
        walk_vars(name, &direct, &mut seen, &mut found);
        graph.insert(name.clone(), found);
    }
    graph
}

pub(super) fn walk_vars(
    name: &str,
    direct: &HashMap<String, (BTreeSet<String>, BTreeSet<String>)>,
    seen: &mut HashSet<String>,
    found: &mut BTreeSet<String>,
) {
    if !seen.insert(name.to_string()) {
        return;
    }
    let Some((vars, calls)) = direct.get(name) else {
        return;
    };
    found.extend(vars.iter().cloned());
    let calls: Vec<String> = calls.iter().cloned().collect();
    for call in calls {
        walk_vars(&call, direct, seen, found);
    }
}

pub(super) fn collect_var_uses(
    terms: &[Term],
    var_names: &HashSet<String>,
    vars: &mut BTreeSet<String>,
    calls: &mut BTreeSet<String>,
) {
    for term in terms {
        match &term.node {
            TermNode::Word(name) | TermNode::VarSet { name, .. } if var_names.contains(name) => {
                vars.insert(name.clone());
            }
            TermNode::Word(name) => {
                calls.insert(name.clone());
            }
            TermNode::Quote(inner) | TermNode::Array(inner) => {
                collect_var_uses(inner, var_names, vars, calls);
            }
            TermNode::RecordConstruct { fields, .. } | TermNode::RecordUpdate { fields } => {
                for field in fields {
                    collect_var_uses(&field.terms, var_names, vars, calls);
                }
            }
            TermNode::Match(clauses) => {
                for clause in clauses {
                    collect_var_uses(&clause.body, var_names, vars, calls);
                }
            }
            TermNode::LocalDef(def) => {
                collect_var_uses(&def.body, var_names, vars, calls);
                for clause in &def.clauses {
                    collect_var_uses(&clause.body, var_names, vars, calls);
                }
            }
            _ => {}
        }
    }
}

pub(super) fn known_at<'a>(known: &'a [KnownModule], origin: &str) -> Option<&'a KnownModule> {
    known
        .iter()
        .find(|known_module| known_module.origin == origin)
}

pub(super) fn instance_key(known_module: &KnownModule) -> String {
    if known_module.module_key.is_empty() {
        known_module.origin.clone()
    } else {
        known_module.module_key.clone()
    }
}

pub(super) fn module_has_public(module: &Module, name: &str) -> bool {
    name_on_surface(module, name) && crate::surface::defines(module, name)
}

/// `name` is on the surface an importer can ask for. A list that omits it is closed.
pub(super) fn name_on_surface(module: &Module, name: &str) -> bool {
    match &module.exports {
        Exports::List(list) => list.has(name),
        Exports::Closed => false,
    }
}

/// The `@` token, or a zero-width span at the start when the file has no list.
pub(super) fn public_mark(module: &Module) -> Span {
    match &module.exports {
        Exports::List(list) => list.span,
        Exports::Closed => Span::new(module.span.start as usize, module.span.start as usize),
    }
}

pub(super) fn type_is_public(module: &Module, name: &str) -> bool {
    match &module.exports {
        Exports::List(list) => list.has(name),
        Exports::Closed => false,
    }
}

pub(super) fn ctor_is_public(module: &Module, data: &crate::ast::Data, ctor_name: &str) -> bool {
    !data.opaque && type_is_public(module, ctor_name)
}

/// Cached names of `origin` an importer can ask for, computed once per origin.
pub(super) fn cached_surface<'k, 'm>(
    origin: &'k str,
    by_origin: &HashMap<&'k str, &'k KnownModule>,
    cache: &'m mut HashMap<&'k str, (Vec<String>, HashSet<String>)>,
) -> &'m (Vec<String>, HashSet<String>) {
    if !cache.contains_key(origin) {
        let mut names = Vec::new();
        let mut seen = HashSet::new();
        let mut stack = HashSet::new();
        collect_surface_cached(origin, by_origin, cache, &mut names, &mut seen, &mut stack);
        cache.insert(origin, (names, seen));
    }
    cache.get(origin).expect("inserted above")
}

fn collect_surface_cached<'k>(
    origin: &'k str,
    by_origin: &HashMap<&'k str, &'k KnownModule>,
    cache: &mut HashMap<&'k str, (Vec<String>, HashSet<String>)>,
    names: &mut Vec<String>,
    seen: &mut HashSet<String>,
    stack: &mut HashSet<&'k str>,
) {
    if let Some((cached_names, _)) = cache.get(origin) {
        for name in cached_names {
            if seen.insert(name.clone()) {
                names.push(name.clone());
            }
        }
        return;
    }
    if !stack.insert(origin) {
        return;
    }
    let Some(known_module) = by_origin.get(origin).copied() else {
        stack.remove(origin);
        return;
    };
    match &known_module.module.exports {
        Exports::List(list) => {
            for item in &list.names {
                if seen.insert(item.name.clone()) {
                    names.push(item.name.clone());
                }
            }
        }
        Exports::Closed => {}
    }
    for (index, child) in known_module.module.imports.iter().enumerate() {
        if !child.reexport {
            continue;
        }
        let Some(dep) = known_module.deps.get(index) else {
            continue;
        };
        let mut dep_names = Vec::new();
        let mut dep_seen = HashSet::new();
        collect_surface_cached(
            dep.as_str(),
            by_origin,
            cache,
            &mut dep_names,
            &mut dep_seen,
            stack,
        );
        if stack.is_empty() || !stack.contains(dep.as_str()) {
            cache
                .entry(dep.as_str())
                .or_insert_with(|| (dep_names.clone(), dep_seen));
        }
        for (_, exported) in child.bindings(&dep_names) {
            if seen.insert(exported.clone()) {
                names.push(exported);
            }
        }
    }
    stack.remove(origin);
}

pub(super) fn find_class_item<'a>(module: &'a Module, name: &str) -> Option<&'a Class> {
    module.items.iter().find_map(|item| match item {
        Item::Class(class) if class.name == name => Some(class),
        _ => None,
    })
}

impl SynBody {
    pub(super) fn from(synonym: &Synonym, open: bool) -> Self {
        Self {
            params: synonym.params.clone(),
            rhs: synonym.rhs.clone(),
            open,
        }
    }
}

pub(super) fn subst_type(ty: &Type, params: &[String], args: &[Type]) -> Type {
    match ty {
        Type::Var(name) => params
            .iter()
            .position(|param| param == name)
            .map(|index| args[index].clone())
            .unwrap_or_else(|| ty.clone()),
        Type::Ctor(_) => ty.clone(),
        Type::App(head, app_args) => Type::App(
            Box::new(subst_type(head, params, args)),
            app_args
                .iter()
                .map(|arg| subst_type(arg, params, args))
                .collect(),
        ),
        Type::Fun(effect) => Type::Fun(Box::new(StackEffect {
            input: subst_stack(&effect.input, params, args),
            output: subst_stack(&effect.output, params, args),
            effects: effect.effects.clone(),
        })),
    }
}

pub(super) fn subst_stack(stack: &Stack, params: &[String], args: &[Type]) -> Stack {
    Stack {
        tail: stack.tail.clone(),
        items: stack
            .items
            .iter()
            .map(|ty| subst_type(ty, params, args))
            .collect(),
    }
}

pub(super) fn find_synonym<'a>(module: &'a Module, name: &str) -> Option<&'a Synonym> {
    module.items.iter().find_map(|item| match item {
        Item::Synonym(synonym) if synonym.name == name => Some(synonym),
        _ => None,
    })
}

pub(super) fn find_data<'a>(module: &'a Module, name: &str) -> Option<&'a crate::ast::Data> {
    module.items.iter().find_map(|item| match item {
        Item::Data(data) if data.name == name => Some(data),
        _ => None,
    })
}

pub(super) fn data_of_ctor<'a>(module: &'a Module, name: &str) -> Option<&'a crate::ast::Data> {
    module.items.iter().find_map(|item| match item {
        Item::Data(data) if !data.opaque && data.ctors.iter().any(|ctor| ctor.name == name) => {
            Some(data)
        }
        _ => None,
    })
}

pub(super) fn find_def<'a>(module: &'a Module, name: &str) -> Option<&'a crate::ast::Def> {
    module.top_defs().into_iter().find(|def| def.name == name)
}

pub(super) fn find_var_type(module: &Module, name: &str) -> Option<(Type, Span, bool)> {
    for item in &module.items {
        match item {
            Item::Var(var) if var.name == name => {
                return Some((var.ty.clone(), var.name_span, var.mutable));
            }
            Item::Exec(terms) => {
                for term in terms {
                    if let TermNode::VarDecl {
                        name: vname,
                        name_span,
                        ty: Some(ty),
                        mutable,
                        ..
                    } = &term.node
                    {
                        if vname == name {
                            return Some((ty.clone(), *name_span, *mutable));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    None
}

#[allow(dead_code)]
pub(super) fn find_var<'a>(module: &'a Module, name: &str) -> Option<&'a Var> {
    module.items.iter().find_map(|item| match item {
        Item::Var(var) if var.name == name => Some(var),
        _ => None,
    })
}

fn module_defines_type_or_class(module: &Module, name: &str) -> bool {
    module.items.iter().any(|item| match item {
        Item::Data(data) => data.name == name,
        Item::Synonym(synonym) => synonym.name == name,
        Item::Class(class) => class.name == name,
        _ => false,
    })
}

fn collect_type_names<'a>(ty: &'a Type, out: &mut HashSet<&'a str>) {
    match ty {
        Type::Ctor(name) => {
            out.insert(name.as_str());
        }
        Type::Var(_) => {}
        Type::App(head, args) => {
            collect_type_names(head, out);
            for arg in args {
                collect_type_names(arg, out);
            }
        }
        Type::Fun(effect) => collect_effect_type_names(effect, out),
    }
}

fn collect_effect_type_names<'a>(effect: &'a StackEffect, out: &mut HashSet<&'a str>) {
    for ty in &effect.input.items {
        collect_type_names(ty, out);
    }
    for ty in &effect.output.items {
        collect_type_names(ty, out);
    }
}

fn collect_scheme_type_names<'a>(scheme: &'a Scheme, out: &mut HashSet<&'a str>) {
    for constraint in &scheme.constraints {
        out.insert(constraint.class_name.as_str());
        for arg in &constraint.args {
            collect_type_names(arg, out);
        }
    }
    collect_effect_type_names(&scheme.effect, out);
}

fn collect_module_type_names<'a>(module: &'a Module) -> HashSet<&'a str> {
    let mut out = HashSet::new();
    for item in &module.items {
        match item {
            Item::Def(def) => collect_scheme_type_names(&def.scheme, &mut out),
            Item::Var(var) => collect_type_names(&var.ty, &mut out),
            Item::Exec(terms) => {
                for term in terms {
                    match &term.node {
                        TermNode::LocalDef(def) => collect_scheme_type_names(&def.scheme, &mut out),
                        TermNode::VarDecl { ty: Some(ty), .. } => collect_type_names(ty, &mut out),
                        _ => {}
                    }
                }
            }
            Item::Data(data) => {
                for ctor in &data.ctors {
                    for field in &ctor.fields {
                        collect_type_names(&field.ty, &mut out);
                    }
                }
            }
            Item::Synonym(synonym) => collect_type_names(&synonym.rhs, &mut out),
            Item::Class(class) => {
                for super_c in &class.supers {
                    out.insert(super_c.class_name.as_str());
                    for arg in &super_c.args {
                        collect_type_names(arg, &mut out);
                    }
                }
                for method in &class.methods {
                    collect_scheme_type_names(&method.scheme, &mut out);
                }
            }
            Item::Instance(inst) => {
                for constraint in &inst.constraints {
                    out.insert(constraint.class_name.as_str());
                    for arg in &constraint.args {
                        collect_type_names(arg, &mut out);
                    }
                }
                for class_name in &inst.class_names {
                    out.insert(class_name.as_str());
                }
                for arg in &inst.args {
                    collect_type_names(arg, &mut out);
                }
            }
            Item::Probe(_) => {}
        }
    }
    out
}

fn resolve_defining_name<'k>(
    origin: &'k str,
    name: &str,
    by_origin: &HashMap<&'k str, &'k KnownModule>,
    surfaces: &mut HashMap<&'k str, (Vec<String>, HashSet<String>)>,
    seen: &mut HashSet<(String, String)>,
) -> String {
    if !seen.insert((origin.to_string(), name.to_string())) {
        return name.to_string();
    }
    let Some(km) = by_origin.get(origin).copied() else {
        return name.to_string();
    };
    let module = &km.module;
    if module_defines_type_or_class(module, name) {
        return name.to_string();
    }
    for (idx, import) in module.imports.iter().enumerate() {
        if !import.reexport {
            continue;
        }
        let Some(remote) = import.remote_of(name) else {
            continue;
        };
        let Some(dep) = km.deps.get(idx) else {
            continue;
        };
        let remote = remote.to_string();
        if cached_surface(dep.as_str(), by_origin, surfaces)
            .1
            .contains(&remote)
        {
            return resolve_defining_name(dep.as_str(), &remote, by_origin, surfaces, seen);
        }
    }
    if name_on_surface(module, name) {
        for (idx, import) in module.imports.iter().enumerate() {
            if import.reexport {
                continue;
            }
            let Some(remote) = import.remote_of(name) else {
                continue;
            };
            let Some(dep) = km.deps.get(idx) else {
                continue;
            };
            let remote = remote.to_string();
            if cached_surface(dep.as_str(), by_origin, surfaces)
                .1
                .contains(&remote)
            {
                return resolve_defining_name(dep.as_str(), &remote, by_origin, surfaces, seen);
            }
        }
    }
    name.to_string()
}

fn build_module_type_renames<'k>(
    km: &'k KnownModule,
    by_origin: &HashMap<&'k str, &'k KnownModule>,
    surfaces: &mut HashMap<&'k str, (Vec<String>, HashSet<String>)>,
) -> (HashMap<String, String>, HashSet<String>) {
    let used_types = collect_module_type_names(&km.module);
    if used_types.is_empty() {
        return (HashMap::new(), HashSet::new());
    }
    let mut local_decls = HashSet::new();
    for item in &km.module.items {
        match item {
            Item::Data(data) => {
                local_decls.insert(data.name.as_str());
            }
            Item::Synonym(synonym) => {
                local_decls.insert(synonym.name.as_str());
            }
            Item::Class(class) => {
                local_decls.insert(class.name.as_str());
            }
            _ => {}
        }
    }

    let mut renames = HashMap::new();
    let mut alias_prefixes = HashSet::new();
    for (idx, import) in km.module.imports.iter().enumerate() {
        match &import.kind {
            ImportKind::Alias { name: alias, .. } => {
                let prefix = format!("{alias}/");
                let mut matched_any = false;
                for &used in &used_types {
                    let Some(remote) = used.strip_prefix(&prefix) else {
                        continue;
                    };
                    if !is_upper(remote) {
                        continue;
                    }
                    matched_any = true;
                    if let Some(dep) = km.deps.get(idx) {
                        if by_origin.contains_key(dep.as_str())
                            && cached_surface(dep.as_str(), by_origin, surfaces)
                                .1
                                .contains(remote)
                        {
                            let canon = resolve_defining_name(
                                dep.as_str(),
                                remote,
                                by_origin,
                                surfaces,
                                &mut HashSet::new(),
                            );
                            renames.insert(used.to_string(), canon);
                        }
                    }
                }
                if matched_any {
                    alias_prefixes.insert(alias.clone());
                }
            }
            ImportKind::List(items) => {
                for item in items {
                    if !is_upper(&item.local)
                        || local_decls.contains(item.local.as_str())
                        || !used_types.contains(item.local.as_str())
                    {
                        continue;
                    }
                    let canon = match km.deps.get(idx) {
                        Some(dep) => resolve_defining_name(
                            dep.as_str(),
                            &item.remote,
                            by_origin,
                            surfaces,
                            &mut HashSet::new(),
                        ),
                        None => item.remote.clone(),
                    };
                    if canon != item.local {
                        renames.insert(item.local.clone(), canon);
                    }
                }
            }
            ImportKind::All => {
                if let Some(dep) = km.deps.get(idx) {
                    if by_origin.contains_key(dep.as_str()) {
                        let candidates: Vec<&str> = used_types
                            .iter()
                            .copied()
                            .filter(|&name| is_upper(name) && !local_decls.contains(name))
                            .collect();
                        if candidates.is_empty() {
                            continue;
                        }
                        for remote in candidates {
                            if !cached_surface(dep.as_str(), by_origin, surfaces)
                                .1
                                .contains(remote)
                            {
                                continue;
                            }
                            let canon = resolve_defining_name(
                                dep.as_str(),
                                remote,
                                by_origin,
                                surfaces,
                                &mut HashSet::new(),
                            );
                            if canon != remote {
                                renames.insert(remote.to_string(), canon);
                            }
                        }
                    }
                }
            }
        }
    }
    (renames, alias_prefixes)
}

fn rewrite_type_name(
    name: &mut String,
    renames: &HashMap<String, String>,
    alias_prefixes: &HashSet<String>,
) {
    if let Some(canon) = renames.get(name.as_str()) {
        *name = canon.clone();
    } else if let Some((prefix, member)) = name.split_once('/') {
        if alias_prefixes.contains(prefix) {
            *name = member.to_string();
        }
    }
}

fn rewrite_type(
    ty: &mut Type,
    renames: &HashMap<String, String>,
    alias_prefixes: &HashSet<String>,
) {
    match ty {
        Type::Var(_) => {}
        Type::Ctor(name) => rewrite_type_name(name, renames, alias_prefixes),
        Type::App(head, args) => {
            rewrite_type(head, renames, alias_prefixes);
            for arg in args {
                rewrite_type(arg, renames, alias_prefixes);
            }
        }
        Type::Fun(effect) => {
            for item in &mut effect.input.items {
                rewrite_type(item, renames, alias_prefixes);
            }
            for item in &mut effect.output.items {
                rewrite_type(item, renames, alias_prefixes);
            }
        }
    }
}

fn rewrite_constraint(
    constraint: &mut crate::ast::Constraint,
    renames: &HashMap<String, String>,
    alias_prefixes: &HashSet<String>,
) {
    rewrite_type_name(&mut constraint.class_name, renames, alias_prefixes);
    for arg in &mut constraint.args {
        rewrite_type(arg, renames, alias_prefixes);
    }
}

fn rewrite_scheme(
    scheme: &mut crate::ast::Scheme,
    renames: &HashMap<String, String>,
    alias_prefixes: &HashSet<String>,
) {
    for constraint in &mut scheme.constraints {
        rewrite_constraint(constraint, renames, alias_prefixes);
    }
    for item in &mut scheme.effect.input.items {
        rewrite_type(item, renames, alias_prefixes);
    }
    for item in &mut scheme.effect.output.items {
        rewrite_type(item, renames, alias_prefixes);
    }
}

fn rewrite_module_types(
    module: &mut Module,
    renames: &HashMap<String, String>,
    alias_prefixes: &HashSet<String>,
) {
    for item in &mut module.items {
        match item {
            Item::Def(def) => rewrite_scheme(&mut def.scheme, renames, alias_prefixes),
            Item::Var(var) => rewrite_type(&mut var.ty, renames, alias_prefixes),
            Item::Exec(terms) => {
                for term in terms {
                    match &mut term.node {
                        TermNode::LocalDef(def) => {
                            rewrite_scheme(&mut def.scheme, renames, alias_prefixes);
                        }
                        TermNode::VarDecl { ty: Some(ty), .. } => {
                            rewrite_type(ty, renames, alias_prefixes);
                        }
                        _ => {}
                    }
                }
            }
            Item::Data(data) => {
                for ctor in &mut data.ctors {
                    for field in &mut ctor.fields {
                        rewrite_type(&mut field.ty, renames, alias_prefixes);
                    }
                }
            }
            Item::Synonym(synonym) => {
                rewrite_type(&mut synonym.rhs, renames, alias_prefixes);
            }
            Item::Class(class) => {
                for super_c in &mut class.supers {
                    rewrite_constraint(super_c, renames, alias_prefixes);
                }
                for method in &mut class.methods {
                    rewrite_scheme(&mut method.scheme, renames, alias_prefixes);
                }
            }
            Item::Instance(inst) => {
                for constraint in &mut inst.constraints {
                    rewrite_constraint(constraint, renames, alias_prefixes);
                }
                for class_name in &mut inst.class_names {
                    rewrite_type_name(class_name, renames, alias_prefixes);
                }
                for arg in &mut inst.args {
                    rewrite_type(arg, renames, alias_prefixes);
                }
            }
            Item::Probe(_) => {}
        }
    }
}

impl Checker {
    /// Canonicalizes module-local type/class aliases (e.g. `R/Stream`) and renamed
    /// imports inside each `KnownModule`'s signatures so importers do not need to
    /// re-declare the provider's local aliases. Cached per non-empty `origin`
    /// across all imports in the same check pass.
    pub(super) fn canonicalize_known(&mut self, known: &[KnownModule]) -> Vec<KnownModule> {
        if known
            .iter()
            .all(|km| !km.origin.is_empty() && self.canonical_cache.contains_key(&km.origin))
        {
            return known
                .iter()
                .map(|km| self.canonical_cache[&km.origin].clone())
                .collect();
        }
        let by_origin: HashMap<&str, &KnownModule> = known
            .iter()
            .map(|km| (km.origin.as_str(), km))
            .collect();
        let mut surfaces: HashMap<&str, (Vec<String>, HashSet<String>)> = HashMap::new();
        let mut rewritten = Vec::with_capacity(known.len());
        for km in known {
            if !km.origin.is_empty() {
                if let Some(hit) = self.canonical_cache.get(&km.origin) {
                    rewritten.push(hit.clone());
                    continue;
                }
            }
            let (renames, prefixes) = build_module_type_renames(km, &by_origin, &mut surfaces);
            let mut copy = km.clone();
            if !renames.is_empty() || !prefixes.is_empty() {
                rewrite_module_types(Arc::make_mut(&mut copy.module), &renames, &prefixes);
            }
            if !km.origin.is_empty() {
                self.canonical_cache.insert(km.origin.clone(), copy.clone());
            }
            rewritten.push(copy);
        }
        rewritten
    }
}

