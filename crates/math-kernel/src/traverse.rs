//! Iterative traversals. Repeated occurrences of a shared node are visited
//! once here. A renderer must separately charge for the actual emitted text.

use crate::{Budget, Builder, Edge, Error, Expr, Id, Namespace, Term};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

impl Expr {
    pub fn select(&self, path: &[Edge], budget: &mut Budget) -> Result<Self, Error> {
        let mut id = self.root();
        for edge in path {
            budget.work(1)?;
            id = self.term(id)?.child(*edge).ok_or(Error::InvalidPath)?;
        }
        self.at(id)
    }

    /// Reachable nodes in child-before-parent order. Unused builder entries
    /// are deliberately excluded, including superseded intermediate roots.
    pub fn postorder(&self, budget: &mut Budget) -> Result<Vec<Id>, Error> {
        budget.depth(self.depth())?;
        let mut todo = vec![self.root()];
        let mut seen = BTreeSet::new();
        while let Some(id) = todo.pop() {
            budget.work(1)?;
            if !seen.insert(id) {
                continue;
            }
            budget.reserve(4 * size_of::<Id>())?;
            if let Term::Apply { head, args } = self.term(id)? {
                budget.reserve(size_of_val(args.as_ref()).saturating_add(size_of::<Id>()))?;
                todo.push(*head);
                todo.extend(args.iter().copied());
            }
        }
        Ok(seen.into_iter().collect())
    }

    /// Syntactic occurrences of user names, including heads and binders.
    /// Determining free variables also requires interpreting binding heads.
    pub fn names(&self, budget: &mut Budget) -> Result<BTreeSet<Arc<str>>, Error> {
        let mut names = BTreeSet::new();
        for id in self.postorder(budget)? {
            if let Term::Symbol(Namespace::User, name) = self.term(id)? {
                budget.work(name.len() as u64)?;
                budget.reserve(4 * size_of::<Arc<str>>())?;
                names.insert(Arc::clone(name));
            }
        }
        Ok(names)
    }

    /// Compare syntax across arenas without expanding a shared graph to a tree.
    pub fn structural_eq(&self, other: &Self, budget: &mut Budget) -> Result<bool, Error> {
        budget.depth(self.depth().max(other.depth()))?;
        let mut todo = vec![(self.root(), other.root())];
        let mut seen = HashSet::new();
        while let Some((a, b)) = todo.pop() {
            budget.work(1)?;
            if a == b || !seen.insert((a, b)) {
                continue;
            }
            budget.reserve(5 * size_of::<Id>())?;
            match (self.term(a)?, other.term(b)?) {
                (Term::Apply { head: x, args: xs }, Term::Apply { head: y, args: ys })
                    if xs.len() == ys.len() =>
                {
                    budget.reserve(size_of_val(xs.as_ref()).saturating_mul(2))?;
                    todo.push((*x, *y));
                    todo.extend(xs.iter().copied().zip(ys.iter().copied()));
                }
                (Term::Number(x), Term::Number(y)) if x == y => budget.work(x.len() as u64)?,
                (Term::Symbol(s, x), Term::Symbol(t, y)) if s == t && x == y => {
                    budget.work(x.len() as u64)?
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }
}

impl Builder {
    /// Explicit import prevents a local index from being used in a sibling arena.
    pub fn import(&mut self, expr: &Expr, budget: &mut Budget) -> Result<Id, Error> {
        let order = expr.postorder(budget)?;
        budget.reserve(order.len().saturating_mul(4 * size_of::<Id>()))?;
        let mut remap: HashMap<Id, Id> = HashMap::with_capacity(order.len());
        for id in order {
            let resolve = |key: &Id| remap.get(key).copied().ok_or(Error::ForeignId);
            let fresh = match expr.term(id)? {
                Term::Number(text) => self.number(text, budget)?,
                Term::Symbol(ns, name) => self.symbol(*ns, name, budget)?,
                Term::Apply { head, args } => {
                    budget.reserve(size_of_val(args.as_ref()))?;
                    let children = args.iter().map(resolve).collect::<Result<Vec<_>, _>>()?;
                    self.apply(resolve(head)?, &children, budget)?
                }
            };
            remap.insert(id, fresh);
        }
        remap.get(&expr.root()).copied().ok_or(Error::ForeignId)
    }
}
