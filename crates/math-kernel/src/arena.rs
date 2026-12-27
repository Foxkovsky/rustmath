//! Interned terms in topological order. Only a builder can mint a node id.

use crate::{Budget, Resource};
use std::collections::HashMap;
use std::fmt;
use std::sync::{
    Arc,
    atomic::{AtomicU64, Ordering},
};

static NEXT_ARENA: AtomicU64 = AtomicU64::new(1);

/// Opaque. The index is meaningful only in the arena which issued it.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct Id {
    arena: u64,
    index: u32,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum Namespace {
    System,
    User,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum Term {
    /// An exact nonnegative base-ten literal. Negation is an application.
    Number(Arc<str>),
    Symbol(Namespace, Arc<str>),
    /// A head can be another application, e.g. a function returned by f(x).
    Apply {
        head: Id,
        args: Arc<[Id]>,
    },
}

impl Term {
    pub fn as_user(&self) -> Option<&str> {
        match self {
            Self::Symbol(Namespace::User, name) => Some(name),
            _ => None,
        }
    }

    pub fn as_system(&self) -> Option<&str> {
        match self {
            Self::Symbol(Namespace::System, name) => Some(name),
            _ => None,
        }
    }

    pub fn child(&self, edge: Edge) -> Option<Id> {
        let Self::Apply { head, args } = self else {
            return None;
        };
        match edge {
            Edge::Head => Some(*head),
            Edge::Arg(i) => args.get(i).copied(),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Edge {
    Head,
    Arg(usize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    Resource(Resource),
    ForeignId,
    InvalidPath,
    InvalidNumber,
    InvalidSymbol,
    InvalidOrigin,
    InvalidRule,
    Capacity,
}

impl From<Resource> for Error {
    fn from(value: Resource) -> Self {
        Self::Resource(value)
    }
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Resource(limit) => write!(f, "limit reached ({limit})"),
            Self::ForeignId => f.write_str("node belongs to a different graph"),
            Self::InvalidPath => f.write_str("the occurrence path does not exist"),
            Self::InvalidNumber => f.write_str("expected an unsigned decimal literal"),
            Self::InvalidSymbol => f.write_str("invalid symbol"),
            Self::InvalidRule => {
                f.write_str("expected a first-order structural rule with bound placeholders")
            }
            Self::InvalidOrigin => f.write_str("source occurrence does not match the expression"),
            Self::Capacity => f.write_str("graph storage exhausted"),
        }
    }
}
impl std::error::Error for Error {}

#[derive(Clone, Debug)]
struct Entry {
    term: Term,
    depth: usize,
}

#[derive(Clone, Debug)]
struct Arena {
    id: u64,
    nodes: Vec<Entry>,
}

impl Arena {
    fn entry(&self, id: Id) -> Result<&Entry, Error> {
        if self.id != id.arena {
            return Err(Error::ForeignId);
        }
        self.nodes.get(id.index as usize).ok_or(Error::ForeignId)
    }
}

/// A builder has exactly one writer. Freezing consumes it, discarding the
/// interning index while retaining immutable shared nodes.
#[derive(Debug)]
pub struct Builder {
    arena: Arena,
    interned: HashMap<Term, Id>,
}

impl Builder {
    pub fn new() -> Result<Self, Error> {
        let mut id = NEXT_ARENA.load(Ordering::Relaxed);
        loop {
            let next = id.checked_add(1).ok_or(Error::Capacity)?;
            match NEXT_ARENA.compare_exchange_weak(id, next, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => break,
                Err(actual) => id = actual,
            }
        }
        Ok(Self {
            arena: Arena {
                id,
                nodes: Vec::new(),
            },
            interned: HashMap::new(),
        })
    }

    pub fn term(&self, id: Id) -> Result<&Term, Error> {
        Ok(&self.arena.entry(id)?.term)
    }
    pub fn node_count(&self) -> usize {
        self.arena.nodes.len()
    }

    fn intern(&mut self, term: Term, depth: usize, budget: &mut Budget) -> Result<Id, Error> {
        budget.work(1)?;
        budget.depth(depth)?;
        if let Some(id) = self.interned.get(&term) {
            return Ok(*id);
        }
        let index = u32::try_from(self.node_count()).map_err(|_| Error::Capacity)?;
        budget.node()?;
        // Reserve for both the contiguous store and the temporary hash index.
        budget.reserve(2 * (size_of::<Entry>() + size_of::<(Term, Id)>()))?;
        self.arena
            .nodes
            .try_reserve(1)
            .map_err(|_| Error::Capacity)?;
        self.interned.try_reserve(1).map_err(|_| Error::Capacity)?;
        let id = Id {
            arena: self.arena.id,
            index,
        };
        self.arena.nodes.push(Entry {
            term: term.clone(),
            depth,
        });
        self.interned.insert(term, id);
        Ok(id)
    }

    pub fn number(&mut self, text: &str, budget: &mut Budget) -> Result<Id, Error> {
        budget.work(text.len() as u64)?;
        let (whole, frac) = text.split_once('.').unwrap_or((text, ""));
        if whole.is_empty()
            || text.ends_with('.')
            || !whole
                .bytes()
                .chain(frac.bytes())
                .all(|b| b.is_ascii_digit())
        {
            return Err(Error::InvalidNumber);
        }
        let whole = whole.trim_start_matches('0');
        let whole = if whole.is_empty() { "0" } else { whole };
        let frac = frac.trim_end_matches('0');
        budget.reserve(text.len().saturating_mul(2).saturating_add(32))?;
        let normalized = if frac.is_empty() {
            Arc::from(whole)
        } else {
            Arc::from(format!("{whole}.{frac}"))
        };
        self.intern(Term::Number(normalized), 1, budget)
    }

    pub fn symbol(&mut self, ns: Namespace, name: &str, budget: &mut Budget) -> Result<Id, Error> {
        budget.work(name.len() as u64)?;
        if name.is_empty() || name.chars().any(|c| c.is_control() || c.is_whitespace()) {
            return Err(Error::InvalidSymbol);
        }
        budget.reserve(name.len().saturating_add(32))?;
        self.intern(Term::Symbol(ns, Arc::from(name)), 1, budget)
    }

    pub fn user(&mut self, name: &str, budget: &mut Budget) -> Result<Id, Error> {
        self.symbol(Namespace::User, name, budget)
    }

    pub fn call(&mut self, op: &str, args: &[Id], budget: &mut Budget) -> Result<Id, Error> {
        let head = self.symbol(Namespace::System, op, budget)?;
        self.apply(head, args, budget)
    }

    pub fn apply(&mut self, head: Id, args: &[Id], budget: &mut Budget) -> Result<Id, Error> {
        budget.work(args.len() as u64)?;
        let mut max = self.arena.entry(head)?.depth;
        for arg in args {
            max = max.max(self.arena.entry(*arg)?.depth);
        }
        budget.reserve(size_of_val(args).saturating_add(32))?;
        self.intern(
            Term::Apply {
                head,
                args: Arc::from(args),
            },
            max + 1,
            budget,
        )
    }

    /// Copy the path from the replaced occurrence to the root. Other
    /// references to the original subtree retain their original meaning.
    pub fn replace(
        &mut self,
        root: Id,
        path: &[Edge],
        replacement: Id,
        budget: &mut Budget,
    ) -> Result<Id, Error> {
        self.arena.entry(root)?;
        self.arena.entry(replacement)?;
        budget.depth(path.len().saturating_add(1))?;
        budget.reserve(path.len().saturating_mul(size_of::<(Id, Edge)>()))?;
        let mut ancestors = Vec::with_capacity(path.len());
        let mut current = root;
        for &edge in path {
            budget.work(1)?;
            ancestors.push((current, edge));
            current = self.term(current)?.child(edge).ok_or(Error::InvalidPath)?;
        }
        let mut node = replacement;
        for (ancestor, edge) in ancestors.into_iter().rev() {
            let Term::Apply { head, args } = self.term(ancestor)?.clone() else {
                return Err(Error::InvalidPath);
            };
            node = match edge {
                Edge::Head => self.apply(node, &args, budget)?,
                Edge::Arg(i) => {
                    budget.reserve(size_of_val(args.as_ref()))?;
                    let mut children = args.to_vec();
                    *children.get_mut(i).ok_or(Error::InvalidPath)? = node;
                    self.apply(head, &children, budget)?
                }
            };
        }
        Ok(node)
    }

    /// Publish an immutable prefix of this append-only builder. A later
    /// node is never valid in the snapshot. Child arrays remain shared.
    pub fn snapshot(&self, root: Id, b: &mut Budget) -> Result<Expr, Error> {
        self.arena.entry(root)?;
        let n = root.index as usize + 1;
        b.work(n as u64)?;
        b.reserve(n.saturating_mul(size_of::<Entry>()).saturating_add(64))?;
        Ok(Expr {
            arena: Arc::new(Arena {
                id: self.arena.id,
                nodes: self.arena.nodes[..n].to_vec(),
            }),
            root,
        })
    }

    pub fn freeze(self, root: Id) -> Result<Expr, Error> {
        self.arena.entry(root)?;
        Ok(Expr {
            arena: Arc::new(self.arena),
            root,
        })
    }
}

/// A cheap snapshot. Root and backing storage travel together.
#[derive(Clone, Debug)]
pub struct Expr {
    arena: Arc<Arena>,
    root: Id,
}

impl Expr {
    pub fn root(&self) -> Id {
        self.root
    }
    pub fn term(&self, id: Id) -> Result<&Term, Error> {
        Ok(&self.arena.entry(id)?.term)
    }
    pub fn node_count(&self) -> usize {
        self.arena.nodes.len()
    }
    pub fn depth(&self) -> usize {
        self.arena.nodes[self.root.index as usize].depth
    }
    pub fn at(&self, id: Id) -> Result<Self, Error> {
        self.arena.entry(id)?;
        Ok(Self {
            arena: Arc::clone(&self.arena),
            root: id,
        })
    }
    pub fn system_call(&self, id: Id) -> Option<(&str, &[Id])> {
        let Term::Apply { head, args } = self.term(id).ok()? else {
            return None;
        };
        Some((self.term(*head).ok()?.as_system()?, args))
    }
}
