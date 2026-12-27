//! First-order structural matching in a single interned arena. An edit
//! carries no evidence of mathematical equivalence or domain preservation.

use crate::{Budget, Builder, Error, Id, Namespace, Term, op};
use std::collections::{HashMap, HashSet};

type Substitution = HashMap<Id, Id>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Replacement {
    pub root: Id,
    /// Number of distinct matched nodes, independent of edge multiplicity.
    pub matches: usize,
}

struct Template {
    root: Id,
    order: Vec<Id>,
    holes: HashSet<Id>,
}

impl Builder {
    /// Replace outermost matches in the original DAG exactly once. Heads
    /// are literal. A pattern name is a hole only inside `op::PATTERN`.
    /// No replacement can introduce a binder or descend into a closure.
    pub fn replace_all(
        &mut self,
        subject: Id,
        pattern: Id,
        template: Id,
        b: &mut Budget,
    ) -> Result<Replacement, Error> {
        let lhs = self.template(pattern, b)?;
        let rhs = self.template(template, b)?;
        if !rhs.holes.is_subset(&lhs.holes) {
            return Err(Error::InvalidRule);
        }
        let source = self.template(subject, b)?;
        if !source.holes.is_empty() {
            return Err(Error::InvalidRule);
        }
        let mut todo = vec![(subject, false)];
        let mut done = HashMap::new();
        let mut matches = 0;
        while let Some((id, exit)) = todo.pop() {
            b.work(1)?;
            if done.contains_key(&id) {
                continue;
            }
            b.reserve(128)?;
            if exit {
                let fresh = self.rebuild(id, &done, b)?;
                done.insert(id, fresh);
                continue;
            }
            if let Some(subst) = self.unify(id, &lhs, b)? {
                matches += 1;
                done.insert(id, self.instantiate(&rhs, subst, b)?);
            } else if let Term::Apply { args, .. } = self.term(id)? {
                b.reserve(args.len().saturating_mul(64))?;
                todo.push((id, true));
                todo.extend(args.iter().rev().map(|&arg| (arg, false)));
            } else {
                done.insert(id, id);
            }
        }
        let root = *done.get(&subject).ok_or(Error::InvalidRule)?;
        Ok(Replacement { root, matches })
    }

    fn template(&self, root: Id, b: &mut Budget) -> Result<Template, Error> {
        let order = self.snapshot(root, b)?.postorder(b)?;
        let mut holes = HashSet::new();
        for &id in &order {
            b.work(1)?;
            let Term::Apply { head, args } = self.term(id)? else {
                continue;
            };
            let Term::Symbol(ns, name) = self.term(*head)? else {
                return Err(Error::InvalidRule);
            };
            if *ns == Namespace::User {
                continue;
            }
            match name.as_ref() {
                op::PATTERN => {
                    let [param] = args.as_ref() else {
                        return Err(Error::InvalidRule);
                    };
                    if self.term(*param)?.as_user().is_none() {
                        return Err(Error::InvalidRule);
                    }
                    b.reserve(64)?;
                    holes.insert(id);
                }
                op::LET
                | op::LAMBDA
                | op::REPLACE
                | op::MAP
                | "Rule"
                | "If"
                | "Differentiate"
                | "Compose"
                | "Sum"
                | "Product"
                | "Simplify" => return Err(Error::InvalidRule),
                _ => {}
            }
        }
        Ok(Template { root, order, holes })
    }

    fn unify(
        &self,
        subject: Id,
        lhs: &Template,
        b: &mut Budget,
    ) -> Result<Option<Substitution>, Error> {
        let mut subst = HashMap::new();
        let mut seen = HashSet::new();
        b.reserve(128)?;
        let mut pending = vec![(subject, lhs.root)];
        while let Some((value, pattern)) = pending.pop() {
            b.work(1)?;
            if value == pattern || !seen.insert((value, pattern)) {
                continue;
            }
            b.reserve(128)?;
            if lhs.holes.contains(&pattern) {
                if subst
                    .insert(pattern, value)
                    .is_some_and(|prev| prev != value)
                {
                    return Ok(None);
                }
                continue;
            }
            match (self.term(value)?, self.term(pattern)?) {
                (Term::Apply { head: a, args: xs }, Term::Apply { head: d, args: ys })
                    if a == d && xs.len() == ys.len() =>
                {
                    b.reserve(xs.len().saturating_mul(64))?;
                    pending.extend(xs.iter().copied().zip(ys.iter().copied()));
                }
                _ => return Ok(None),
            }
        }
        Ok(Some(subst))
    }

    fn rebuild(&mut self, id: Id, done: &Substitution, b: &mut Budget) -> Result<Id, Error> {
        let Term::Apply { head, args } = self.term(id)?.clone() else {
            return Ok(id);
        };
        b.work(args.len() as u64)?;
        b.reserve(size_of_val(args.as_ref()))?;
        let fresh = args
            .iter()
            .map(|a| done.get(a).copied().ok_or(Error::InvalidRule))
            .collect::<Result<Vec<_>, _>>()?;
        if fresh.as_slice() == args.as_ref() {
            Ok(id)
        } else {
            self.apply(head, &fresh, b)
        }
    }

    fn instantiate(
        &mut self,
        rhs: &Template,
        mut subst: Substitution,
        b: &mut Budget,
    ) -> Result<Id, Error> {
        if rhs.holes.is_empty() {
            return Ok(rhs.root);
        }
        b.reserve(rhs.order.len().saturating_mul(96))?;
        for &id in &rhs.order {
            b.work(1)?;
            if !rhs.holes.contains(&id) {
                let part = self.rebuild(id, &subst, b)?;
                subst.insert(id, part);
            }
        }
        subst.get(&rhs.root).copied().ok_or(Error::InvalidRule)
    }
}
