//! Exact elimination over a polynomial parameter. A nonzero rational
//! linear pivot leaves a quadratic A u² + B u + C = 0. Its leading
//! coefficient must also be a nonzero constant. No parameter-dependent
//! division or lost exceptional fiber is permitted.

use super::{MultiPoly as M, UniPoly};
use crate::ast::{
    Expr, FuncKind, RelOp, SymbolId,
    parameter_opt::{Relation, Task},
};
use crate::num::Rat;

/// v is determined by u. The two possible u values have this sum and
/// product, and exist precisely when all guards hold.
pub(crate) struct Fiber {
    pub sum: M,
    pub product: M,
    pub discriminant: M,
    pub guards: Vec<(RelOp, UniPoly)>,
    second: M,
    auxiliary: Option<(SymbolId, M)>,
}

fn diff(a: &Expr, b: &Expr) -> Option<M> {
    M::from_expr(a)
        .ok()??
        .checked_sub(&M::from_expr(b).ok()??)
        .ok()
}

fn equation(e: &Expr) -> Option<M> {
    let Expr::Rel(RelOp::Eq, a, b) = e else {
        return None;
    };
    diff(a, b)
}

fn solve_for(eq: &M, v: &SymbolId) -> Option<M> {
    if eq.degree_in(v) != 1 {
        return None;
    }
    let c = eq.coeffs_in(v);
    let pivot = c.get(&1)?.as_constant()?;
    c.get(&0)
        .cloned()
        .unwrap_or_else(M::zero)
        .checked_scale(&pivot.checked_recip().ok()?.neg_val())
        .ok()
}

fn monic(eq: &M, u: &SymbolId) -> Option<(M, M)> {
    if eq.degree_in(u) != 2 {
        return None;
    }
    let c = eq.coeffs_in(u);
    let inv = c.get(&2)?.as_constant()?.checked_recip().ok()?;
    let coefficient = |k| {
        c.get(&k)
            .cloned()
            .unwrap_or_else(M::zero)
            .checked_scale(&inv)
            .ok()
    };
    Some((coefficient(1)?.checked_neg().ok()?, coefficient(0)?))
}

impl Fiber {
    pub fn read(task: &mut Task<'_>) -> Option<Self> {
        if let Some(result) = Self::oriented(task) {
            return Some(result);
        }
        if matches!(task.relation, Relation::Pair(..)) {
            task.pair.swap(0, 1);
            return Self::oriented(task);
        }
        None
    }

    fn oriented(task: &Task<'_>) -> Option<Self> {
        let [u, v] = &task.pair;
        let t = task.targets.first()?.parameter;
        let mut auxiliary = None;
        let (second, sum, product) = match &task.relation {
            Relation::Roots {
                unknown,
                equation: eq,
            } => {
                if eq.free_symbols().iter().any(|s| s != t && s != unknown) {
                    return None;
                }
                let z = SymbolId::new("$coefficient");
                if [u, v, t, unknown].contains(&&z) {
                    return None;
                }
                let mut rad = None;
                let lifted = lift(eq, &z, &mut rad)?;
                if let Some(q) = rad {
                    let p = M::from_expr(q).ok()??;
                    UniPoly::from_sparse(&p, t).ok()?;
                    auxiliary = Some((z, p));
                }
                let (s, p) = monic(&equation(&lifted)?, unknown)?;
                (s.checked_sub(&M::var(u.clone())).ok()?, s, p)
            }
            Relation::Pair(first, second) => {
                let (a, b) = (equation(first)?, equation(second)?);
                let (linear, other) = solve_for(&a, v)
                    .map(|h| (h, &b))
                    .or_else(|| solve_for(&b, v).map(|h| (h, &a)))?;
                let (s, p) = monic(&other.substitute_var(v, &linear).ok()?, u)?;
                (linear, s, p)
            }
        };
        let discriminant = sum
            .checked_pow(2)
            .ok()?
            .checked_sub(&product.checked_scale(&Rat::from_i64(4)).ok()?)
            .ok()?;
        let mut f = Self {
            second,
            sum,
            product,
            discriminant,
            auxiliary,
            guards: Vec::new(),
        };
        f.guards.push((RelOp::Ge, f.parameter(&f.discriminant, t)?));
        if let Some((_, rad)) = &f.auxiliary {
            f.guards
                .push((RelOp::Ge, UniPoly::from_sparse(rad, t).ok()?));
        }
        f.restrict(&task.restrictions, t)?;
        Some(f)
    }

    fn restrict(&mut self, rows: &[&Expr], t: &SymbolId) -> Option<()> {
        for row in rows {
            let Expr::Rel(op, a, b) = row else {
                return None;
            };
            if row.free_symbols().iter().any(|s| s != t) {
                return None;
            }
            self.guards
                .push((*op, UniPoly::from_sparse(&diff(a, b)?, t).ok()?));
        }
        Some(())
    }

    /// All parameters of a constant objective, including any exclusions.
    pub fn domain(&self, t: &SymbolId) -> Expr {
        let rows = self
            .guards
            .iter()
            .map(|(op, q)| Expr::rel(*op, q.to_expr(t), Expr::int(0)))
            .collect();
        Expr::func_call(
            SymbolId::new("set_builder"),
            0,
            vec![Expr::Symbol(t.clone()), Expr::system(rows)],
        )
    }

    pub fn substitute(&self, task: &Task<'_>, goal: &Expr) -> Option<M> {
        M::from_expr(goal)
            .ok()??
            .substitute_var(&task.pair[1], &self.second)
            .ok()
    }

    /// Any remaining dependence on a square root or a coordinate must
    /// be rejected, even when only one branch is visible at a sample.
    pub fn parameter(&self, p: &M, t: &SymbolId) -> Option<UniPoly> {
        if let Some((z, q)) = &self.auxiliary {
            return UniPoly::from_sparse(&reduce_square(p, z, q)?, t).ok();
        }
        UniPoly::from_sparse(p, t).ok()
    }
}

/// Remainder modulo x² − q. The replacement is independent of x.
pub(crate) fn reduce_square(p: &M, x: &SymbolId, q: &M) -> Option<M> {
    if q.degree_in(x) != 0 {
        return None;
    }
    let mut sum = M::zero();
    for (degree, c) in p.coeffs_in(x) {
        let mut term = c.checked_mul(&q.checked_pow(degree / 2).ok()?).ok()?;
        if degree % 2 == 1 {
            term = term.checked_mul(&M::var(x.clone())).ok()?;
        }
        sum = sum.checked_add(&term).ok()?;
    }
    Some(sum)
}

/// One polynomial square root in a coefficient. Lift all occurrences
/// to the same fresh symbol and retain its original domain separately.
fn lift<'a>(e: &'a Expr, z: &SymbolId, rad: &mut Option<&'a Expr>) -> Option<Expr> {
    Some(match e {
        Expr::Func(FuncKind::Sqrt, args) => {
            let [q] = args.as_slice() else { return None };
            if rad.is_some_and(|r| r != q) {
                return None;
            }
            *rad = Some(q);
            Expr::Symbol(z.clone())
        }
        Expr::Rel(op, l, r) => Expr::rel(*op, lift(l, z, rad)?, lift(r, z, rad)?),
        Expr::Pow(base, exponent) => Expr::pow(lift(base, z, rad)?, lift(exponent, z, rad)?),
        Expr::Add(xs) => Expr::add(xs.iter().map(|x| lift(x, z, rad)).collect::<Option<_>>()?),
        Expr::Mul(xs) => Expr::mul(xs.iter().map(|x| lift(x, z, rad)).collect::<Option<_>>()?),
        Expr::Symbol(_) | Expr::Int(_) | Expr::Rat(_) => e.clone(),
        _ => return None,
    })
}
