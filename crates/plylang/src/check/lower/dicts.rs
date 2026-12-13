use std::collections::HashMap;

use crate::anf::{
    Choice, Cond, DictField, DictValue, Expr, Let, LocalId, MethodHome, ParamTest, QuoteForm,
    ShapeTest, Value,
};

use super::super::{Checker, Dict};
use super::{Frame, Operand};

impl Checker {
    /// A method is a field of its dictionary. A known instance calls the word.
    pub(super) fn emit_method(
        &mut self,
        name: &str,
        dicts: &[Dict],
        stack_args: Vec<LocalId>,
        produced: usize,
        frame: &mut Frame,
    ) {
        let canon = self.canonical(name).to_string();
        let Some((dict, extras)) = dicts.split_first() else {
            self.emit_word(name, dicts, stack_args, produced, frame);
            return;
        };
        match dict {
            Dict::Assumption(index) => {
                let base = self.assumption_locals[*index];
                let mut args = self.materialize_dicts(extras, frame);
                args.extend(stack_args);
                self.emit_prop_apply(base, &canon, args, produced, frame);
            }
            Dict::Super { .. } => {
                let base = self.materialize_dict(dict, frame);
                let mut args = self.materialize_dicts(extras, frame);
                args.extend(stack_args);
                self.emit_prop_apply(base, &canon, args, produced, frame);
            }
            Dict::Forward { base, .. } => {
                let base = self.materialize_dict(base, frame);
                let mut args = self.materialize_dicts(extras, frame);
                args.extend(stack_args);
                self.emit_prop_apply(base, &canon, args, produced, frame);
            }
            Dict::Instance { methods, .. } => {
                let method = methods
                    .iter()
                    .find(|method| method.name == canon)
                    .expect("class dictionary contains the method");
                let mut args = self.materialize_dicts(&method.dicts, frame);
                args.extend(self.materialize_dicts(extras, frame));
                args.extend(stack_args);
                let word = self.note_method_home(&method.word, &method.origin);
                self.emit_call(&word, args, produced, frame);
            }
        }
    }

    pub(super) fn materialize_dicts(&mut self, dicts: &[Dict], frame: &mut Frame) -> Vec<LocalId> {
        dicts
            .iter()
            .map(|dict| self.materialize_dict(dict, frame))
            .collect()
    }

    pub(super) fn emit_word(
        &mut self,
        name: &str,
        dicts: &[Dict],
        stack_args: Vec<LocalId>,
        produced: usize,
        frame: &mut Frame,
    ) {
        let mut args = Vec::new();
        for dict in dicts {
            args.push(self.materialize_dict(dict, frame));
        }
        args.extend(stack_args);
        self.emit_call(name, args, produced, frame);
    }

    /// JavaScript name of an instance word. The same word from the same module
    /// keeps one name. A second module's word is renamed so the import is that module.
    pub(super) fn note_method_home(&mut self, remote: &str, origin: &str) -> String {
        if let Some(found) = self
            .method_homes
            .iter()
            .find(|home| home.remote == remote && home.origin == origin)
        {
            return found.local.clone();
        }
        let plain_taken = self.method_homes.iter().any(|home| home.local == remote);
        let local = if origin == self.module_key || !plain_taken {
            remote.to_string()
        } else {
            format!("{remote}${}", self.method_homes.len())
        };
        self.method_homes.push(MethodHome {
            local: local.clone(),
            remote: remote.to_string(),
            origin: origin.to_string(),
        });
        local
    }

    /// The arm calls the instance word. An importer pulls that word from the
    /// module that wrote the `#`, even when the source did not name it.
    pub(super) fn plant_shape(&mut self, shape: &ShapeTest) -> ShapeTest {
        let mut params = Vec::with_capacity(shape.params.len());
        for param in &shape.params {
            params.push(ParamTest {
                index: param.index,
                word: self.note_method_home(&param.word, &param.origin),
                origin: param.origin.clone(),
                inner: Box::new(self.plant_shape(&param.inner)),
            });
        }
        ShapeTest {
            word: self.note_method_home(&shape.word, &shape.origin),
            ctor: shape.ctor.clone(),
            arity: shape.arity,
            params,
            origin: shape.origin.clone(),
        }
    }

    pub(super) fn emit_call(&mut self, word: &str, args: Vec<LocalId>, produced: usize, frame: &mut Frame) {
        let binds = self.fresh_vec(produced);
        frame.lets.push(Let {
            binds: binds.clone(),
            value: Value::Call {
                word: word.to_string(),
                args,
            },
        });
        frame.stack.extend(binds.into_iter().map(Operand::Local));
    }

    pub(super) fn emit_prop_apply(
        &mut self,
        base: LocalId,
        name: &str,
        args: Vec<LocalId>,
        produced: usize,
        frame: &mut Frame,
    ) {
        let fun = self.fresh_local();
        frame.lets.push(Let {
            binds: vec![fun],
            value: Value::Prop {
                base,
                name: name.to_string(),
            },
        });
        let binds = self.fresh_vec(produced);
        frame.lets.push(Let {
            binds: binds.clone(),
            value: Value::Apply { fun, args },
        });
        frame.stack.extend(binds.into_iter().map(Operand::Local));
    }

    pub(super) fn dict_is_pure(dict: &Dict) -> bool {
        match dict {
            Dict::Assumption(_) => false,
            Dict::Super { base, .. } => Self::dict_is_pure(base),
            Dict::Instance { methods, supers } => {
                methods
                    .iter()
                    .all(|method| method.dicts.iter().all(Self::dict_is_pure))
                    && supers.iter().all(|(_, nested)| Self::dict_is_pure(nested))
            }
            Dict::Forward { base, supers, .. } => {
                Self::dict_is_pure(base)
                    && supers.iter().all(|(_, nested)| Self::dict_is_pure(nested))
            }
        }
    }

    /// A dictionary with no assumption is the same object on every call, including
    /// a call inside a branch or a quotation. It is built once, as a module constant.
    /// A dictionary that closes over a parameter stays in the frame that built it:
    /// that local is not in scope in another arm, or after the quotation returns.
    pub(super) fn materialize_dict(&mut self, dict: &Dict, frame: &mut Frame) -> LocalId {
        if let Some(id) = self.cached_pure(dict) {
            return id;
        }
        match dict {
            Dict::Assumption(index) => self.assumption_locals[*index],
            Dict::Super { base, field } => {
                let base = self.materialize_dict(base, frame);
                let id = self.fresh_local();
                self.keep_dict(
                    dict,
                    id,
                    Value::Prop {
                        base,
                        name: field.clone(),
                    },
                    frame,
                );
                id
            }
            Dict::Instance { methods, supers } => {
                let mut fields = Vec::new();
                for method in methods {
                    let word = self.note_method_home(&method.word, &method.origin);
                    let value = if method.dicts.is_empty() {
                        DictValue::Word(word)
                    } else {
                        let mut dicts = Vec::new();
                        for nested in &method.dicts {
                            dicts.push(self.materialize_dict(nested, frame));
                        }
                        DictValue::Closure {
                            params: self.fresh_vec(method.extra + method.arity),
                            dicts,
                            word,
                        }
                    };
                    fields.push(DictField {
                        name: method.name.clone(),
                        value,
                    });
                }
                for (name, nested) in supers {
                    fields.push(DictField {
                        name: name.clone(),
                        value: DictValue::Local(self.materialize_dict(nested, frame)),
                    });
                }
                let id = self.fresh_local();
                self.keep_dict(dict, id, Value::Dict { fields }, frame);
                id
            }
            Dict::Forward {
                base,
                methods,
                supers,
            } => {
                let base_id = self.materialize_dict(base, frame);
                let pure = Self::dict_is_pure(dict);
                let mut fields = Vec::new();
                for method_name in methods {
                    let prop_id = self.fresh_local();
                    let let_ = Let {
                        binds: vec![prop_id],
                        value: Value::Prop {
                            base: base_id,
                            name: method_name.clone(),
                        },
                    };
                    if pure {
                        self.pending_dict_lets.push(let_);
                    } else {
                        frame.lets.push(let_);
                    }
                    fields.push(DictField {
                        name: method_name.clone(),
                        value: DictValue::Local(prop_id),
                    });
                }
                for (name, nested) in supers {
                    fields.push(DictField {
                        name: name.clone(),
                        value: DictValue::Local(self.materialize_dict(nested, frame)),
                    });
                }
                let id = self.fresh_local();
                self.keep_dict(dict, id, Value::Dict { fields }, frame);
                id
            }
        }
    }

    pub(super) fn keep_dict(&mut self, dict: &Dict, id: LocalId, value: Value, frame: &mut Frame) {
        if Self::dict_is_pure(dict) {
            self.pending_dict_ids.insert(dict.clone(), id);
            self.pending_dict_lets.push(Let {
                binds: vec![id],
                value,
            });
        } else {
            frame.lets.push(Let {
                binds: vec![id],
                value,
            });
        }
    }

    pub(super) fn cached_pure(&self, dict: &Dict) -> Option<LocalId> {
        self.dict_ids
            .get(dict)
            .or_else(|| self.pending_dict_ids.get(dict))
            .copied()
    }

    pub(super) fn drop_pending_dicts(&mut self) {
        self.pending_dict_ids.clear();
        self.pending_dict_lets.clear();
    }

    pub(super) fn commit_dicts(&mut self) {
        self.dict_ids.extend(self.pending_dict_ids.drain());
        self.dict_lets.append(&mut self.pending_dict_lets);
    }


    pub(super) fn freshen_expr(&mut self, expr: &Expr, map: &mut HashMap<LocalId, LocalId>) -> Expr {
        let mut lets = Vec::new();
        for let_ in &expr.lets {
            let binds = self.fresh_vec(let_.binds.len());
            for (old, new) in let_.binds.iter().zip(&binds) {
                map.insert(*old, *new);
                if let Some(ty) = self.local_tys.get(old).copied() {
                    self.note_fn(*new, ty);
                }
                if let Some(arity) = self.fn_arity.get(old).copied() {
                    self.fn_arity.insert(*new, arity);
                }
            }
            lets.push(Let {
                binds,
                value: self.freshen_value(&let_.value, map),
            });
        }
        Expr {
            lets,
            result: expr
                .result
                .iter()
                .map(|id| map.get(id).copied().unwrap_or(*id))
                .collect(),
        }
    }

    pub(super) fn freshen_value(&mut self, value: &Value, map: &mut HashMap<LocalId, LocalId>) -> Value {
        let local = |id: &LocalId| map.get(id).copied().unwrap_or(*id);
        match value {
            Value::Lit(lit) => Value::Lit(lit.clone()),
            Value::Quote(quote) => {
                let mut inner = map.clone();
                let mut params = Vec::new();
                for old in &quote.params {
                    let new = self.fresh_local();
                    inner.insert(*old, new);
                    if let Some(ty) = self.local_tys.get(old).copied() {
                        self.note_fn(new, ty);
                    }
                    if let Some(arity) = self.fn_arity.get(old).copied() {
                        self.fn_arity.insert(new, arity);
                    }
                    params.push(new);
                }
                Value::Quote(QuoteForm {
                    params,
                    body: self.freshen_expr(&quote.body, &mut inner),
                })
            }
            Value::Ctor { name, fields } => Value::Ctor {
                name: name.clone(),
                fields: fields.iter().map(local).collect(),
            },
            Value::Call { word, args } => Value::Call {
                word: word.clone(),
                args: args.iter().map(local).collect(),
            },
            Value::Apply { fun, args } => Value::Apply {
                fun: local(fun),
                args: args.iter().map(local).collect(),
            },
            Value::Field { base, index, width } => Value::Field {
                base: local(base),
                index: *index,
                width: *width,
            },
            Value::Index { base, index } => Value::Index {
                base: local(base),
                index: *index,
            },
            Value::Prop { base, name } => Value::Prop {
                base: local(base),
                name: name.clone(),
            },
            Value::SetProp { base, name, value } => Value::SetProp {
                base: local(base),
                name: name.clone(),
                value: local(value),
            },
            Value::SetProps { base, fields } => Value::SetProps {
                base: local(base),
                fields: fields
                    .iter()
                    .map(|(name, id)| (name.clone(), local(id)))
                    .collect(),
            },
            Value::Array(items) => Value::Array(items.iter().map(local).collect()),
            Value::Dict { fields } => Value::Dict {
                fields: fields
                    .iter()
                    .map(|field| DictField {
                        name: field.name.clone(),
                        value: match &field.value {
                            DictValue::Word(word) => DictValue::Word(word.clone()),
                            DictValue::Local(id) => DictValue::Local(local(id)),
                            DictValue::Closure {
                                params,
                                dicts,
                                word,
                            } => DictValue::Closure {
                                params: params.iter().map(|_| self.fresh_local()).collect(),
                                dicts: dicts.iter().map(local).collect(),
                                word: word.clone(),
                            },
                        },
                    })
                    .collect(),
            },
            Value::If { cond, yes, no } => Value::If {
                cond: local(cond),
                yes: self.freshen_expr(yes, map),
                no: self.freshen_expr(no, map),
            },
            Value::Choose { arms } => {
                let mut choices = Vec::with_capacity(arms.len());
                for arm in arms {
                    let conds = arm
                        .conds
                        .iter()
                        .map(|cond| Cond {
                            root: map.get(&cond.root).copied().unwrap_or(cond.root),
                            steps: cond.steps.clone(),
                            test: cond.test.clone(),
                        })
                        .collect();
                    choices.push(Choice {
                        conds,
                        body: self.freshen_expr(&arm.body, map),
                    });
                }
                Value::Choose { arms: choices }
            }
            Value::Var(init) => Value::Var(local(init)),
            Value::Read(src) => Value::Read(local(src)),
            Value::Assign { target, value } => Value::Assign {
                target: local(target),
                value: local(value),
            },
            Value::LocalFn { params, body } => {
                let mut inner = map.clone();
                let mut new_params = Vec::with_capacity(params.len());
                for old in params {
                    let new = self.fresh_local();
                    inner.insert(*old, new);
                    if let Some(ty) = self.local_tys.get(old).copied() {
                        self.note_fn(new, ty);
                    }
                    if let Some(arity) = self.fn_arity.get(old).copied() {
                        self.fn_arity.insert(new, arity);
                    }
                    new_params.push(new);
                }
                Value::LocalFn {
                    params: new_params,
                    body: self.freshen_expr(body, &mut inner),
                }
            }
            Value::LocalCtor {
                tag,
                fields,
                names,
                newtype,
            } => Value::LocalCtor {
                tag: tag.clone(),
                fields: fields.iter().map(local).collect(),
                names: names.clone(),
                newtype: *newtype,
            },
            Value::Throw(message) => Value::Throw(local(message)),
        }
    }

}
