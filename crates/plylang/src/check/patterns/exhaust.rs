use std::collections::HashMap;
use std::rc::Rc;

use crate::ast::{Clause, Lit, Pattern};
use crate::codes::Error;
use crate::diagnostic::Diagnostic;
use crate::span::Span;

use super::super::{Checker, TyId, TyNode};
use super::shape::{check_shape, covers, OpenHead, SeenCheck};
use super::{group_type_tests, SlotPat};

/// What a slot can still be. `Open` is an infinite scalar with some literals removed.
/// `Array` is every length when `open`, except lengths listed in `apart`.
/// An apart length with no rows is covered. `open: false` means only those lengths remain.
/// `Deep` is a data type the walk did not enter. `Any` is a type the walk did see
/// and does not know, such as a variable; a constructor does not cover `Any`.
/// A child is an [`Rc`], so cloning a node copies one layer. The same type at the
/// same depth is built once. Past [`NEED_DEPTH`], or after [`NEED_NODES`] shapes,
/// the walk stops at `Deep` instead of copying a recursive type down every field.
/// A wildcard covers that slot. A constructor does not, because the other
/// constructors were not built.
#[derive(Clone, Debug)]
enum Need {
    Any,
    /// A variable slot after one or more service patterns. The same head again
    /// is redundant. A different head still overlaps, because the tests are not
    /// proved disjoint.
    Screened {
        seen: Vec<SeenCheck>,
    },
    /// The walk stopped. A wildcard or a binding covers the slot.
    Deep,
    Bool {
        yes: bool,
        no: bool,
    },
    /// The one value `unit`.
    Unit,
    Open {
        name: String,
        excluded: Vec<Lit>,
    },
    Exact(Lit),
    Data {
        ctors: Vec<CtorNeed>,
    },
    Array {
        elem: Rc<Need>,
        open: bool,
        apart: Vec<Apart>,
    },
}

/// One fixed length that is no longer the plain open element.
#[derive(Clone, Debug)]
struct Apart {
    len: usize,
    rows: Vec<Vec<Need>>,
}

#[derive(Clone, Debug)]
struct CtorNeed {
    name: String,
    /// `None` means this constructor is already covered.
    fields: Option<Vec<Rc<Need>>>,
}

const NEED_DEPTH: usize = 16;
/// Distinct shapes in one coverage walk. A recursive type reuses a shape.
const NEED_NODES: usize = 65_536;
const EXAMPLE_CAP: usize = 8;

/// Identity of a type term. Field instantiations copy a term into a fresh id,
/// so coverage shares nodes by this shape rather than by that id.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum TypeKey {
    Other,
    Ctor(String, Vec<TypeKey>),
}

struct NeedMemo {
    nodes: HashMap<(TypeKey, usize), Rc<Need>>,
    keys: HashMap<TyId, TypeKey>,
    built: usize,
}


impl Checker {
    pub(super) fn exhaust(
        &mut self,
        clauses: &[Clause],
        slots: &[TyId],
        report: Span,
    ) -> Result<(), Diagnostic> {
        let clauses = self.canonical_clauses(clauses);
        let heads = self.open_heads();
        let mut memo = NeedMemo {
            nodes: HashMap::new(),
            keys: HashMap::new(),
            built: 0,
        };
        let mut rows = vec![slots
            .iter()
            .map(|ty| self.need_of(*ty, 0, &mut memo))
            .collect::<Vec<_>>()];
        for clause in clauses {
            if !rows
                .iter()
                .any(|row| row_hit(row, &clause.patterns, &heads))
            {
                return Err(self.error(clause.span, Error::RedundantPattern));
            }
            let mut next = Vec::new();
            for row in rows {
                if row_hit(&row, &clause.patterns, &heads) {
                    next.extend(subtract_row(&row, &clause.patterns, &heads));
                } else {
                    next.push(row);
                }
            }
            rows = next;
        }
        if rows.is_empty() {
            return Ok(());
        }
        let examples = explain(&rows);
        let error = if examples.is_empty() {
            Error::NonExhaustive
        } else {
            Error::NonExhaustiveExamples(examples)
        };
        Err(self.error(report, error))
    }

    /// Exhaustiveness compares pattern names with the constructors of the data type.
    fn canonical_clauses(&self, clauses: &[Clause]) -> Vec<Clause> {
        clauses
            .iter()
            .map(|clause| {
                let mut clause = clause.clone();
                for pattern in &mut clause.patterns {
                    self.canonical_pattern(pattern);
                }
                clause
            })
            .collect()
    }

    fn canonical_pattern(&self, pattern: &mut Pattern) {
        match pattern {
            Pattern::Unpack(name) | Pattern::Open(name) => {
                *name = self.canonical(name).to_string();
            }
            Pattern::Ctor(name, fields) => {
                *name = self.canonical(name).to_string();
                for field in fields {
                    self.canonical_pattern(field);
                }
            }
            Pattern::Array(items) => {
                for item in items {
                    self.canonical_pattern(item);
                }
            }
            Pattern::Wild | Pattern::Spill | Pattern::Bind(_, _) | Pattern::Lit(_) => {}
        }
    }

    /// One shape per type structure and depth. A later field of the same type shares it.
    fn need_of(&mut self, ty: TyId, depth: usize, memo: &mut NeedMemo) -> Need {
        let ty = self.expose(ty);
        let key = self.type_key(ty, &mut memo.keys);
        if let Some(found) = memo.nodes.get(&(key.clone(), depth)) {
            return (**found).clone();
        }
        if depth > NEED_DEPTH || memo.built >= NEED_NODES {
            let deep = Need::Deep;
            memo.nodes.insert((key, depth), Rc::new(Need::Deep));
            return deep;
        }
        memo.built += 1;
        let built = self.need_shape(ty, depth, memo);
        memo.nodes.insert((key, depth), Rc::new(built.clone()));
        built
    }

    fn type_key(&self, ty: TyId, keys: &mut HashMap<TyId, TypeKey>) -> TypeKey {
        let ty = self.expose(ty);
        if let Some(found) = keys.get(&ty) {
            return found.clone();
        }
        keys.insert(ty, TypeKey::Other);
        let built = match self.tys[ty.0 as usize].clone() {
            TyNode::Ctor(name, args) => {
                let args = args
                    .into_iter()
                    .map(|arg| self.type_key(arg, keys))
                    .collect();
                TypeKey::Ctor(name, args)
            }
            _ => TypeKey::Other,
        };
        keys.insert(ty, built.clone());
        built
    }

    fn need_shape(&mut self, ty: TyId, depth: usize, memo: &mut NeedMemo) -> Need {
        let TyNode::Ctor(name, args) = self.tys[ty.0 as usize].clone() else {
            return Need::Any;
        };
        if args.is_empty() {
            match name.as_str() {
                "Bool" => {
                    return Need::Bool {
                        yes: true,
                        no: true,
                    }
                }
                "Int" => {
                    return Need::Open {
                        name: "Int".to_string(),
                        excluded: Vec::new(),
                    };
                }
                "Num" => {
                    return Need::Open {
                        name: "Num".to_string(),
                        excluded: Vec::new(),
                    };
                }
                "Str" => {
                    return Need::Open {
                        name: "Str".to_string(),
                        excluded: Vec::new(),
                    };
                }
                "Unit" => return Need::Unit,
                _ => {}
            }
        }
        if name == "Array" && args.len() == 1 {
            return Need::Array {
                elem: Rc::new(self.need_of(args[0], depth + 1, memo)),
                open: true,
                apart: Vec::new(),
            };
        }
        let Some(data) = self.datas.get(&name).cloned() else {
            return Need::Open {
                name,
                excluded: Vec::new(),
            };
        };
        if args.len() != data.params.len() {
            return Need::Any;
        }
        if data.ctors.is_empty() {
            return Need::Open {
                name,
                excluded: Vec::new(),
            };
        }
        let mut ctors = Vec::new();
        for ctor in &data.ctors {
            let fields = self.instantiate_fields(&data.params, &args, &ctor.fields);
            let mut needs = Vec::new();
            for field in fields {
                needs.push(Rc::new(self.need_of(field, depth + 1, memo)));
            }
            ctors.push(CtorNeed {
                name: ctor.name.clone(),
                fields: Some(needs),
            });
        }
        Need::Data { ctors }
    }
}


fn row_hit(row: &[Need], patterns: &[Pattern], heads: &[OpenHead]) -> bool {
    patterns
        .iter()
        .zip(row)
        .all(|(pattern, need)| overlaps(pattern, need, heads))
}

fn overlaps(pattern: &Pattern, need: &Need, heads: &[OpenHead]) -> bool {
    if matches!(need, Need::Any) {
        return true;
    }
    if let Some(rel) = host_coverage(pattern, need, heads) {
        return rel != Rel::Miss;
    }
    if matches!(need, Need::Screened { .. }) {
        return !matches!(pattern, Pattern::Spill);
    }
    match pattern {
        Pattern::Wild | Pattern::Bind(..) => true,
        Pattern::Spill => false,
        Pattern::Lit(Lit::Unit) => matches!(need, Need::Unit),
        Pattern::Lit(Lit::Bool(true)) => match need {
            Need::Bool { yes, .. } => *yes,
            Need::Exact(Lit::Bool(true)) => true,
            _ => false,
        },
        Pattern::Lit(Lit::Bool(false)) => match need {
            Need::Bool { no, .. } => *no,
            Need::Exact(Lit::Bool(false)) => true,
            _ => false,
        },
        Pattern::Lit(lit) => match need {
            Need::Open { name, excluded } => {
                lit_name(lit) == Some(name.as_str()) && !excluded.iter().any(|item| item == lit)
            }
            Need::Exact(other) => other == lit,
            _ => false,
        },
        Pattern::Unpack(name) | Pattern::Open(name) => live_ctor(need, name).is_some(),
        Pattern::Ctor(name, patterns) => {
            let Some(fields) = live_ctor(need, name) else {
                return false;
            };
            if let Some(groups) = group_type_tests(patterns, fields.len()) {
                return groups
                    .iter()
                    .zip(fields)
                    .all(|(group, field)| group_overlaps(group, field, heads));
            }
            // A named subset covers the constructor. Its binds are irrefutable.
            if patterns.len() != fields.len() {
                return true;
            }
            patterns
                .iter()
                .zip(fields)
                .all(|(pattern, field)| overlaps(pattern, field, heads))
        }
        Pattern::Array(patterns) => match need {
            Need::Array { elem, open, apart } => match part_of(apart, patterns.len()) {
                Some(part) => part.rows.iter().any(|row| row_hit(row, patterns, heads)),
                None => {
                    *open
                        && patterns
                            .iter()
                            .all(|pattern| overlaps(pattern, elem, heads))
                }
            },
            _ => false,
        },
    }
}

fn live_ctor<'a>(need: &'a Need, name: &str) -> Option<&'a [Rc<Need>]> {
    let Need::Data { ctors } = need else {
        return None;
    };
    ctors.iter().find_map(|ctor| {
        if ctor.name == name {
            ctor.fields.as_deref()
        } else {
            None
        }
    })
}

/// Rows that remain after this pattern. An empty result means the row is covered.
/// The first slot splits into "missed by this pattern" and "hit, then the tail".
fn subtract_row(row: &[Need], patterns: &[Pattern], heads: &[OpenHead]) -> Vec<Vec<Need>> {
    if patterns.is_empty() {
        return Vec::new();
    }
    if !overlaps(&patterns[0], &row[0], heads) {
        return vec![row.to_vec()];
    }
    let mut out = Vec::new();
    for left in subtract_slot(&row[0], &patterns[0], heads) {
        let mut next = vec![left];
        next.extend(row[1..].iter().cloned());
        out.push(next);
    }
    if let Some(covered) = covered_slot(&patterns[0], &row[0], heads) {
        for tail in subtract_row(&row[1..], &patterns[1..], heads) {
            let mut next = vec![covered.clone()];
            next.extend(tail);
            out.push(next);
        }
    }
    out
}

fn subtract_slot(need: &Need, pattern: &Pattern, heads: &[OpenHead]) -> Vec<Need> {
    if !overlaps(pattern, need, heads) {
        return vec![need.clone()];
    }
    if let Some(rel) = host_coverage(pattern, need, heads) {
        return match rel {
            Rel::Hit => Vec::new(),
            Rel::Partial => vec![screen_check(need, pattern, heads)],
            Rel::Miss => vec![need.clone()],
        };
    }
    match pattern {
        Pattern::Wild | Pattern::Bind(..) => Vec::new(),
        Pattern::Spill => vec![need.clone()],
        _ if matches!(need, Need::Any) => vec![Need::Any],
        Pattern::Lit(Lit::Unit) => match need {
            Need::Unit => Vec::new(),
            _ => vec![need.clone()],
        },
        Pattern::Lit(Lit::Bool(true)) => match need {
            Need::Bool { no: true, .. } => vec![Need::Bool {
                yes: false,
                no: true,
            }],
            _ => Vec::new(),
        },
        Pattern::Lit(Lit::Bool(false)) => match need {
            Need::Bool { yes: true, .. } => vec![Need::Bool {
                yes: true,
                no: false,
            }],
            _ => Vec::new(),
        },
        Pattern::Lit(lit) => match need {
            Need::Open { name, excluded } => {
                let mut excluded = excluded.clone();
                excluded.push(lit.clone());
                vec![Need::Open {
                    name: name.clone(),
                    excluded,
                }]
            }
            Need::Exact(_) => Vec::new(),
            _ => vec![need.clone()],
        },
        Pattern::Unpack(name) | Pattern::Open(name) => without_ctor(need, name),
        Pattern::Ctor(name, patterns) => match need {
            Need::Data { ctors } => {
                let mut others = Vec::new();
                let mut target = None;
                for ctor in ctors {
                    if ctor.name == *name && ctor.fields.is_some() && target.is_none() {
                        target = Some(ctor.clone());
                    } else if ctor.fields.is_some() {
                        others.push(ctor.clone());
                    }
                }
                let Some(target) = target else {
                    return vec![need.clone()];
                };
                let Some(fields) = target.fields else {
                    return vec![need.clone()];
                };
                if let Some(groups) = group_type_tests(patterns, fields.len()) {
                    return subtract_grouped(need, name, &fields, &groups, others, heads);
                }
                if patterns.len() != fields.len() {
                    return without_ctor(need, name);
                }
                assemble(name, others, subtract_fields(&fields, patterns, heads))
            }
            _ => vec![need.clone()],
        },
        Pattern::Array(patterns) => subtract_array(need, patterns, heads),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Rel {
    Miss,
    Partial,
    Hit,
}


/// A constructor of this need wins over a check of the same name.
/// `Num ->` on `Num` is a check, because `Num` has no constructors.
fn host_coverage(pattern: &Pattern, need: &Need, heads: &[OpenHead]) -> Option<Rel> {
    let shape = check_shape(pattern, heads)?;
    let name = match pattern {
        Pattern::Unpack(name) | Pattern::Open(name) | Pattern::Ctor(name, _) => name.as_str(),
        _ => return None,
    };
    if live_ctor(need, name).is_some() {
        return None;
    }
    Some(shape_rel(&shape, need))
}


/// A check on a variable slot remembers the head. A concrete slot stays as it is.
fn screen_check(need: &Need, pattern: &Pattern, heads: &[OpenHead]) -> Need {
    let Some(shape) = check_shape(pattern, heads) else {
        return need.clone();
    };
    match need {
        Need::Any => Need::Screened { seen: vec![shape] },
        Need::Screened { seen } => {
            let mut seen = seen.clone();
            seen.push(shape);
            Need::Screened { seen }
        }
        _ => need.clone(),
    }
}


fn type_rel(pattern: &Pattern, need: &Need, heads: &[OpenHead]) -> Rel {
    if let Some(rel) = host_coverage(pattern, need, heads) {
        return rel;
    }
    // A data type is accepted only when the field is already that type.
    match need {
        Need::Any | Need::Deep | Need::Screened { .. } => Rel::Partial,
        _ => Rel::Hit,
    }
}

fn shape_rel(shape: &SeenCheck, need: &Need) -> Rel {
    let open = shape.params.is_empty();
    match need {
        Need::Any | Need::Deep => Rel::Partial,
        Need::Screened { seen } => {
            if seen.iter().any(|item| covers(item, shape)) {
                Rel::Miss
            } else {
                Rel::Partial
            }
        }
        Need::Open { name, .. } if name == &shape.ctor => {
            if open {
                Rel::Hit
            } else {
                Rel::Partial
            }
        }
        Need::Exact(Lit::Number(_)) if shape.ctor == "Num" && open => Rel::Hit,
        Need::Exact(Lit::Int(_)) if shape.ctor == "Int" && open => Rel::Hit,
        Need::Exact(Lit::String(_)) if shape.ctor == "Str" && open => Rel::Hit,
        Need::Bool { .. } | Need::Exact(Lit::Bool(_)) if shape.ctor == "Bool" && open => Rel::Hit,
        Need::Unit if shape.ctor == "Unit" && open => Rel::Hit,
        Need::Array { elem, .. } if shape.ctor == "Array" => {
            match shape.params.iter().find(|param| param.index == 0) {
                None => Rel::Hit,
                Some(param) => shape_rel(&param.inner, elem),
            }
        }
        _ => Rel::Miss,
    }
}

fn group_overlaps(group: &SlotPat, field: &Need, heads: &[OpenHead]) -> bool {
    match group {
        SlotPat::Plain(pattern) => overlaps(pattern, field, heads),
        SlotPat::Test { ty, .. } => type_rel(ty, field, heads) != Rel::Miss,
    }
}

/// The test can fail, so the constructor stays in the uncovered set.
fn group_partial_test(group: &SlotPat, field: &Need, heads: &[OpenHead]) -> bool {
    match group {
        SlotPat::Test { ty, .. } => type_rel(ty, field, heads) == Rel::Partial,
        SlotPat::Plain(_) => false,
    }
}

fn slot_as_cover(group: &SlotPat) -> Pattern {
    match group {
        SlotPat::Plain(pattern) => (*pattern).clone(),
        SlotPat::Test { .. } => Pattern::Wild,
    }
}

fn subtract_grouped(
    need: &Need,
    name: &str,
    fields: &[Rc<Need>],
    groups: &[SlotPat],
    others: Vec<CtorNeed>,
    heads: &[OpenHead],
) -> Vec<Need> {
    if groups
        .iter()
        .zip(fields)
        .any(|(group, field)| !group_overlaps(group, field, heads))
    {
        return vec![need.clone()];
    }
    if groups
        .iter()
        .zip(fields)
        .any(|(group, field)| group_partial_test(group, field, heads))
    {
        return vec![need.clone()];
    }
    let flat: Vec<Pattern> = groups.iter().map(slot_as_cover).collect();
    assemble(name, others, subtract_fields(fields, &flat, heads))
}

fn subtract_fields(
    fields: &[Rc<Need>],
    patterns: &[Pattern],
    heads: &[OpenHead],
) -> Vec<Vec<Need>> {
    let owned: Vec<Need> = fields.iter().map(|field| (**field).clone()).collect();
    subtract_row(&owned, patterns, heads)
}

fn assemble(name: &str, others: Vec<CtorNeed>, remainders: Vec<Vec<Need>>) -> Vec<Need> {
    let mut out = Vec::new();
    if !others.is_empty() {
        out.push(Need::Data { ctors: others });
    }
    for remainder in remainders {
        out.push(Need::Data {
            ctors: vec![CtorNeed {
                name: name.to_string(),
                fields: Some(remainder.into_iter().map(Rc::new).collect()),
            }],
        });
    }
    out
}

fn covered_fields(
    name: &str,
    fields: &[Rc<Need>],
    patterns: &[Pattern],
    heads: &[OpenHead],
) -> Option<Need> {
    let mut covered = Vec::new();
    for (pattern, field) in patterns.iter().zip(fields) {
        covered.push(Rc::new(covered_slot(pattern, field, heads)?));
    }
    Some(Need::Data {
        ctors: vec![CtorNeed {
            name: name.to_string(),
            fields: Some(covered),
        }],
    })
}

fn without_ctor(need: &Need, name: &str) -> Vec<Need> {
    let Need::Data { ctors } = need else {
        return vec![need.clone()];
    };
    let left: Vec<_> = ctors
        .iter()
        .filter(|ctor| ctor.name != name && ctor.fields.is_some())
        .cloned()
        .collect();
    if left.is_empty() {
        Vec::new()
    } else {
        vec![Need::Data { ctors: left }]
    }
}

fn covered_ctor(need: &Need, name: &str) -> Option<Need> {
    let Need::Data { ctors } = need else {
        return None;
    };
    let ctor = ctors
        .iter()
        .find(|ctor| ctor.name == name && ctor.fields.is_some())?;
    Some(Need::Data {
        ctors: vec![ctor.clone()],
    })
}

fn part_of(apart: &[Apart], len: usize) -> Option<&Apart> {
    apart.iter().find(|part| part.len == len)
}

/// Element rows of this length. `None` when a closed set of lengths does not include it.
fn rows_for(elem: &Need, open: bool, apart: &[Apart], len: usize) -> Option<Vec<Vec<Need>>> {
    if let Some(part) = part_of(apart, len) {
        return Some(part.rows.clone());
    }
    if open {
        Some(vec![vec![elem.clone(); len]])
    } else {
        None
    }
}

fn subtract_array(need: &Need, patterns: &[Pattern], heads: &[OpenHead]) -> Vec<Need> {
    let Need::Array { elem, open, apart } = need else {
        return vec![need.clone()];
    };
    let len = patterns.len();
    let Some(base) = rows_for(elem, *open, apart, len) else {
        return vec![need.clone()];
    };
    let remainders: Vec<Vec<Need>> = base
        .iter()
        .flat_map(|row| subtract_row(row, patterns, heads))
        .collect();
    let mut next: Vec<Apart> = apart
        .iter()
        .filter(|part| part.len != len)
        .cloned()
        .collect();
    next.push(Apart {
        len,
        rows: remainders,
    });
    if !*open && next.iter().all(|part| part.rows.is_empty()) {
        return Vec::new();
    }
    vec![Need::Array {
        elem: elem.clone(),
        open: *open,
        apart: next,
    }]
}

fn covered_slot(pattern: &Pattern, need: &Need, heads: &[OpenHead]) -> Option<Need> {
    if let Some(rel) = host_coverage(pattern, need, heads) {
        return match rel {
            Rel::Hit => Some(need.clone()),
            Rel::Partial | Rel::Miss => None,
        };
    }
    match pattern {
        Pattern::Wild | Pattern::Bind(..) => Some(need.clone()),
        Pattern::Spill => None,
        _ if matches!(need, Need::Any) => None,
        Pattern::Lit(Lit::Unit) => match need {
            Need::Unit => Some(Need::Unit),
            _ => None,
        },
        Pattern::Lit(Lit::Bool(true)) => match need {
            Need::Bool { yes: true, .. } => Some(Need::Bool {
                yes: true,
                no: false,
            }),
            Need::Exact(Lit::Bool(true)) => Some(need.clone()),
            _ => None,
        },
        Pattern::Lit(Lit::Bool(false)) => match need {
            Need::Bool { no: true, .. } => Some(Need::Bool {
                yes: false,
                no: true,
            }),
            Need::Exact(Lit::Bool(false)) => Some(need.clone()),
            _ => None,
        },
        Pattern::Lit(lit) => match need {
            Need::Open { name, excluded }
                if lit_name(lit) == Some(name.as_str())
                    && !excluded.iter().any(|item| item == lit) =>
            {
                Some(Need::Exact(lit.clone()))
            }
            Need::Exact(other) if other == lit => Some(Need::Exact(lit.clone())),
            _ => None,
        },
        Pattern::Unpack(name) | Pattern::Open(name) => covered_ctor(need, name),
        Pattern::Ctor(name, patterns) => {
            let Need::Data { ctors } = need else {
                return None;
            };
            let ctor = ctors
                .iter()
                .find(|ctor| ctor.name == *name && ctor.fields.is_some())?;
            let fields = ctor.fields.as_ref()?;
            if let Some(groups) = group_type_tests(patterns, fields.len()) {
                if groups
                    .iter()
                    .zip(fields.iter())
                    .any(|(group, field)| group_partial_test(group, field, heads))
                {
                    return None;
                }
                if !groups
                    .iter()
                    .zip(fields.iter())
                    .all(|(group, field)| group_overlaps(group, field, heads))
                {
                    return None;
                }
                let flat: Vec<Pattern> = groups.iter().map(slot_as_cover).collect();
                return covered_fields(name, fields, &flat, heads);
            }
            if patterns.len() != fields.len() {
                return covered_ctor(need, name);
            }
            covered_fields(name, fields, patterns, heads)
        }
        Pattern::Array(patterns) => {
            let Need::Array { elem, open, apart } = need else {
                return None;
            };
            let len = patterns.len();
            let Some(base) = rows_for(elem, *open, apart, len) else {
                return None;
            };
            let mut hit = Vec::new();
            for row in &base {
                if !row_hit(row, patterns, heads) {
                    continue;
                }
                let mut covered = Vec::new();
                let mut ok = true;
                for (pattern, slot) in patterns.iter().zip(row) {
                    match covered_slot(pattern, slot, heads) {
                        Some(need) => covered.push(need),
                        None => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok {
                    hit.push(covered);
                }
            }
            if hit.is_empty() {
                return None;
            }
            Some(Need::Array {
                elem: elem.clone(),
                open: false,
                apart: vec![Apart { len, rows: hit }],
            })
        }
    }
}

fn lit_name(lit: &Lit) -> Option<&str> {
    match lit {
        Lit::Int(_) => Some("Int"),
        Lit::Number(_) => Some("Num"),
        Lit::String(_) => Some("Str"),
        Lit::Bool(_) | Lit::Unit => None,
    }
}

fn explain(rows: &[Vec<Need>]) -> String {
    let mut examples = Vec::new();
    for row in rows {
        for example in render_row(row) {
            examples.push(example);
            if examples.len() == EXAMPLE_CAP {
                return examples.join(", ");
            }
        }
    }
    examples.join(", ")
}

fn render_row(row: &[Need]) -> Vec<String> {
    let mut acc = vec![String::new()];
    for slot in row {
        let parts = render_need(slot);
        if parts.is_empty() {
            return Vec::new();
        }
        let mut next = Vec::new();
        for prefix in &acc {
            for part in &parts {
                if next.len() == EXAMPLE_CAP {
                    break;
                }
                let mut text = prefix.clone();
                if !text.is_empty() {
                    text.push(' ');
                }
                text.push_str(part);
                next.push(text);
            }
        }
        acc = next;
    }
    acc
}

fn render_need(need: &Need) -> Vec<String> {
    match need {
        Need::Any | Need::Deep | Need::Screened { .. } => vec!["_".to_string()],
        Need::Unit => vec!["unit".to_string()],
        Need::Bool { yes, no } => {
            let mut parts = Vec::new();
            if *yes {
                parts.push("true".to_string());
            }
            if *no {
                parts.push("false".to_string());
            }
            parts
        }
        Need::Open { name, .. } => vec![name.clone()],
        Need::Exact(lit) => vec![show_lit(lit)],
        Need::Data { ctors } => {
            let mut parts = Vec::new();
            for ctor in ctors {
                let Some(fields) = &ctor.fields else {
                    continue;
                };
                parts.extend(render_ctor(&ctor.name, fields));
                if parts.len() >= EXAMPLE_CAP {
                    parts.truncate(EXAMPLE_CAP);
                    break;
                }
            }
            parts
        }
        Need::Array { .. } => vec!["Array".to_string()],
    }
}

fn render_ctor(name: &str, fields: &[Rc<Need>]) -> Vec<String> {
    if fields.is_empty() {
        return vec![name.to_string()];
    }
    let field_examples: Vec<Vec<String>> = fields.iter().map(|field| render_need(field)).collect();
    if field_examples
        .iter()
        .all(|examples| examples.len() == 1 && examples[0] == "_")
    {
        return vec![name.to_string()];
    }
    let mut acc = vec![name.to_string()];
    for examples in &field_examples {
        let mut next = Vec::new();
        for prefix in &acc {
            for example in examples {
                if next.len() == EXAMPLE_CAP {
                    break;
                }
                next.push(format!("{prefix} {example}"));
            }
        }
        acc = next;
    }
    acc.into_iter()
        .map(|text| text.strip_suffix(" _").unwrap_or(&text).to_string())
        .collect()
}

fn show_lit(lit: &Lit) -> String {
    match lit {
        Lit::Int(lexeme) => format!("{lexeme}n"),
        Lit::Number(lexeme) => lexeme.clone(),
        Lit::Bool(value) => value.to_string(),
        Lit::Unit => "unit".to_string(),
        Lit::String(value) => {
            let escaped = value.replace('\\', "\\\\").replace('"', "\\\"");
            format!("\"{escaped}\"")
        }
    }
}
