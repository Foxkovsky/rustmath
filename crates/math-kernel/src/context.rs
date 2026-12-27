//! Immutable session inputs. A fork starts with the same snapshot. Adding a
//! premise always creates a new context and never changes the parent.

use crate::{Budget, Error, Expr, Limits};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Interpretation {
    #[default]
    School,
    Programmable,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Profile {
    Mobile,
    #[default]
    Interactive,
    Batch,
}

impl Profile {
    pub const fn limits(self) -> Limits {
        match self {
            Self::Mobile => Limits::MOBILE,
            Self::Interactive => Limits::INTERACTIVE,
            Self::Batch => Limits::BATCH,
        }
    }
}

pub struct Definition {
    parameters: Box<[Arc<str>]>,
    body: Expr,
    captured: Option<Context>,
    height: usize,
}

// A captured binding may refer to a shared forest of older bindings. Do not
// expand that forest recursively when a caller inspects a session.
impl std::fmt::Debug for Definition {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Definition")
            .field("parameters", &self.parameters)
            .field("body", &self.body)
            .field("delayed", &self.is_delayed())
            .finish_non_exhaustive()
    }
}

impl Definition {
    pub fn parameters(&self) -> &[Arc<str>] {
        &self.parameters
    }
    pub fn body(&self) -> &Expr {
        &self.body
    }
    pub fn is_delayed(&self) -> bool {
        self.captured.is_none()
    }
    /// The lexical globals of this definition, or the dynamic snapshot for
    /// a delayed definition. Caller-local variables never enter this scope.
    pub fn globals<'a>(&'a self, dynamic: &'a Context) -> &'a Context {
        self.captured.as_ref().unwrap_or(dynamic)
    }
}

#[derive(Clone, Debug)]
struct Snapshot {
    mode: Interpretation,
    profile: Profile,
    assumptions: Arc<[Expr]>,
    bindings: Arc<BTreeMap<Arc<str>, Arc<Definition>>>,
}

/// The kernel records statements. An algebra or proof operation must
/// establish their consistency before drawing conclusions from them.
#[derive(Clone, Debug)]
pub struct Context(Arc<Snapshot>);

impl Default for Context {
    fn default() -> Self {
        Self::new(Interpretation::default(), Profile::default())
    }
}

impl Context {
    pub fn new(mode: Interpretation, profile: Profile) -> Self {
        Self(Arc::new(Snapshot {
            mode,
            profile,
            assumptions: Arc::from([]),
            bindings: Arc::new(BTreeMap::new()),
        }))
    }
    pub fn mode(&self) -> Interpretation {
        self.0.mode
    }
    pub fn profile(&self) -> Profile {
        self.0.profile
    }
    pub fn assumptions(&self) -> &[Expr] {
        &self.0.assumptions
    }
    pub fn binding(&self, name: &str) -> Option<&Definition> {
        self.0.bindings.get(name).map(AsRef::as_ref)
    }
    pub fn bindings(&self) -> impl Iterator<Item = (&str, &Definition)> {
        self.0
            .bindings
            .iter()
            .map(|(k, v)| (k.as_ref(), v.as_ref()))
    }
    pub fn same_snapshot(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    pub fn assuming(&self, condition: Expr, budget: &mut Budget) -> Result<Self, Error> {
        let n = self.assumptions().len().saturating_add(1);
        budget.work(n as u64)?;
        budget.reserve(
            n.saturating_mul(2 * size_of::<Expr>())
                .saturating_add(size_of::<Snapshot>()),
        )?;
        let mut assumptions = Vec::with_capacity(n);
        assumptions.extend_from_slice(self.assumptions());
        assumptions.push(condition);
        Ok(Self(Arc::new(Snapshot {
            assumptions: assumptions.into(),
            ..(*self.0).clone()
        })))
    }

    // Keep only reachable globals, including free names of delayed
    // references. An older lexical definition already owns its own scope.
    // In particular, replacing an unrelated variable cannot retain every
    // historical value and every assumption of the session.
    fn capture(
        &self,
        body: &Expr,
        parameters: &BTreeSet<&str>,
        b: &mut Budget,
    ) -> Result<(Self, usize), Error> {
        let mut pending = body.names(b)?;
        pending.retain(|name| !parameters.contains(name.as_ref()));
        let mut kept = BTreeMap::new();
        let mut height = 1;
        while let Some(name) = pending.pop_first() {
            b.work(1)?;
            let Some(binding) = self.0.bindings.get(&name) else {
                continue;
            };
            if kept.contains_key(&name) {
                continue;
            }
            height = height.max(binding.height.saturating_add(1));
            b.depth(height)?;
            b.reserve(128)?;
            kept.insert(name, Arc::clone(binding));
            if binding.is_delayed() {
                let mut free = binding.body.names(b)?;
                for parameter in &binding.parameters {
                    b.work(1)?;
                    free.remove(parameter);
                }
                pending.extend(free);
            }
        }
        b.reserve(size_of::<Snapshot>())?;
        let scope = Self(Arc::new(Snapshot {
            mode: self.mode(),
            profile: self.profile(),
            assumptions: Arc::from([]),
            bindings: Arc::new(kept),
        }));
        Ok((scope, height))
    }

    pub fn define(
        &self,
        name: &str,
        parameters: &[&str],
        body: Expr,
        delayed: bool,
        budget: &mut Budget,
    ) -> Result<Self, Error> {
        let n = self.0.bindings.len().saturating_add(1);
        budget.reserve(n.saturating_mul(128).saturating_add(size_of::<Snapshot>()))?;
        budget.reserve(parameters.len().saturating_mul(128))?;
        budget.work(n as u64)?;
        let valid = |text: &str| {
            !text.is_empty() && !text.chars().any(|c| c.is_control() || c.is_whitespace())
        };
        if !valid(name) {
            return Err(Error::InvalidSymbol);
        }
        budget.reserve(name.len())?;
        let mut distinct = BTreeSet::new();
        let mut params = Vec::with_capacity(parameters.len());
        for &param in parameters {
            budget.work(param.len() as u64)?;
            budget.reserve(param.len())?;
            if !valid(param) || !distinct.insert(param) {
                return Err(Error::InvalidSymbol);
            }
            params.push(Arc::from(param));
        }
        let (captured, height) = if delayed {
            (None, 1)
        } else {
            let (scope, height) = self.capture(&body, &distinct, budget)?;
            (Some(scope), height)
        };
        let mut bindings = (*self.0.bindings).clone();
        bindings.insert(
            Arc::from(name),
            Arc::new(Definition {
                parameters: params.into_boxed_slice(),
                body,
                captured,
                height,
            }),
        );
        Ok(Self(Arc::new(Snapshot {
            bindings: Arc::new(bindings),
            ..(*self.0).clone()
        })))
    }
}
