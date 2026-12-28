//! Two real coordinates, a total polynomial objective and simultaneous
//! constraints. One equality may be represented as a disjunction of its
//! factors. Every other row remains a guard on every component.
use super::{MAX_POLY_DEGREE, MultiPoly as M, UniPoly as U, bivariate::BiPoly};
use crate::ast::{Expr, FuncKind, RelOp, SymbolId, binders::call_args};

pub(crate) type Dense = BiPoly<MAX_POLY_DEGREE>;
pub(crate) type Guards = [(RelOp, U)];

pub(crate) struct Problem {
    pub vars: [SymbolId; 2],
    pub minimum: bool,
    pub objective: M,
    /// Absolute value of a polynomial is supported on equality graphs.
    pub absolute: bool,
    pub conditions: Vec<(RelOp, M)>,
    pub factors: Vec<M>,
}

fn diff(l: &Expr, r: &Expr) -> Option<M> {
    M::from_expr(l)
        .ok()??
        .checked_sub(&M::from_expr(r).ok()??)
        .ok()
}

fn factors(e: &Expr) -> Option<Vec<M>> {
    if !matches!(e, Expr::Mul(_) | Expr::Pow(..)) {
        return None;
    }
    // An identically zero product is a tautology. Removing zero factors
    // would incorrectly restrict the original domain.
    let mut polys = Vec::new();
    let mut terms = e.product_factors();
    while let Some(t) = terms.pop() {
        // Totality was checked on the complete equation before splitting.
        if let Expr::Pow(base, n) = t
            && matches!(n.as_ref(), Expr::Int(k) if k.is_positive())
        {
            terms.extend(base.product_factors());
            continue;
        }
        let p = M::from_expr(t).ok()??;
        if p.is_zero() {
            return None;
        }
        if p.as_constant().is_none() && !polys.contains(&p) {
            polys.push(p);
        }
    }
    (!polys.is_empty()).then_some(polys)
}

fn objective(e: &Expr) -> Option<(M, bool)> {
    if let Some(p) = M::from_expr(e).ok()? {
        return Some((p, false));
    }
    let parts = e.product_factors();
    let mut k = crate::num::Rat::one();
    let mut arg = None;
    for part in parts {
        if let Expr::Func(FuncKind::Abs, args) = part {
            let [inner] = args.as_slice() else {
                return None;
            };
            if arg.replace(M::from_expr(inner).ok()??).is_some() {
                return None;
            }
        } else {
            k = k
                .checked_mul(M::from_expr(part).ok()??.as_constant()?)
                .ok()?;
        }
    }
    k.is_positive()
        .then_some((arg?.checked_scale(&k).ok()?, true))
}

fn mode(e: &Expr) -> Option<(bool, &[Expr])> {
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = e
    else {
        return None;
    };
    match name.as_str() {
        "opt_min" => Some((true, args)),
        "opt_max" => Some((false, args)),
        _ => None,
    }
}

fn collect<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::System(xs) = e {
        for x in xs {
            collect(x, out);
        }
    } else {
        out.push(e);
    }
}

struct Input<'a> {
    vars: [SymbolId; 2],
    minimum: bool,
    target: &'a Expr,
    rows: Vec<&'a Expr>,
}

impl<'a> Input<'a> {
    fn read(e: &'a Expr) -> Option<Self> {
        if let Expr::System(xs) = e {
            let (last, body) = xs.split_last()?;
            let (minimum, [pair, goal]) = mode(last)? else {
                return None;
            };
            let [Expr::Symbol(x), Expr::Symbol(y)] = call_args(pair, "tuple_expr", 2)? else {
                return None;
            };
            if x == y {
                return None;
            }
            let mut rows = Vec::new();
            for row in body {
                collect(row, &mut rows);
            }
            return Self::explicit([x.clone(), y.clone()], minimum, goal, rows);
        }
        let (minimum, target, domain) = if let Some([tag, domain]) = call_args(e, "eval_where", 2) {
            let Expr::Mul(parts) = tag else { return None };
            let [Expr::Symbol(k), obj] = parts.as_slice() else {
                return None;
            };
            if !matches!(k.as_str(), "min" | "max") {
                return None;
            }
            (k.as_str() == "min", obj, domain)
        } else {
            let (minimum, [set]) = mode(e)? else {
                return None;
            };
            let [obj, domain] = call_args(set, "set_builder", 2)? else {
                return None;
            };
            (minimum, obj, domain)
        };
        let mut names = target.free_symbols();
        names.extend(domain.free_symbols());
        let vars = names.into_iter().collect::<Vec<_>>().try_into().ok()?;
        let mut rows = Vec::new();
        collect(domain, &mut rows);
        Some(Self {
            vars,
            minimum,
            target,
            rows,
        })
    }

    fn explicit(
        vars: [SymbolId; 2],
        minimum: bool,
        goal: &'a Expr,
        mut rows: Vec<&'a Expr>,
    ) -> Option<Self> {
        let mut target = goal;
        if let Expr::Symbol(t) = goal
            && !vars.contains(t)
        {
            let i = rows
                .iter()
                .position(|row| matches!(row,Expr::Rel(RelOp::Eq,a,b) if **a==*goal||**b==*goal))?;
            let Expr::Rel(_, a, b) = rows.remove(i) else {
                return None;
            };
            target = if **a == *goal { b.as_ref() } else { a.as_ref() };
        }
        // A fresh name assigned a pair of total coordinate expressions
        // places no condition on the coordinates. Reject aliases, repeated
        // assignments and references to other auxiliary names.
        let mut seen = std::collections::BTreeSet::new();
        let mut guards = Vec::new();
        for row in rows {
            if let Expr::Rel(RelOp::Eq, l, r) = row
                && let Some(pair) = call_args(r, "tuple_expr", 2)
            {
                let Expr::Symbol(label) = l.as_ref() else {
                    return None;
                };
                if **l == *goal || vars.contains(label) || !seen.insert(label) {
                    return None;
                }
                for term in pair {
                    if !term.free_symbols().iter().all(|s| vars.contains(s)) {
                        return None;
                    }
                    M::from_expr(term).ok()??;
                }
            } else {
                guards.push(row);
            }
        }
        Some(Self {
            vars,
            minimum,
            target,
            rows: guards,
        })
    }
}

impl Problem {
    pub fn read(e: &Expr) -> Option<Self> {
        let Input {
            vars,
            minimum,
            target,
            rows,
        } = Input::read(e)?;
        let in_plane = |s: &SymbolId| vars.contains(s);
        if rows.is_empty() || !target.free_symbols().iter().all(in_plane) {
            return None;
        }
        let (objective, absolute) = objective(target)?;
        let mut conditions = Vec::new();
        let mut split = None;
        for row in rows {
            let Expr::Rel(op, l, r) = row else {
                return None;
            };
            if !row.free_symbols().iter().all(in_plane) {
                return None;
            }
            let p = diff(l, r)?;
            if *op == RelOp::Eq && split.is_none() && !p.is_zero() {
                let parts = if M::from_expr(r).ok()??.is_zero() {
                    factors(l)
                } else if M::from_expr(l).ok()??.is_zero() {
                    factors(r)
                } else {
                    None
                };
                if let Some(fs) = parts {
                    split = Some(fs);
                    continue;
                }
            }
            conditions.push((*op, p));
        }
        // A single linear pivot covers the equation globally, even if
        // another condition is nonlinear or strict.
        if split.is_none()
            && let Some(i) = conditions.iter().position(|(op, p)| {
                *op == RelOp::Eq
                    && vars.iter().any(|s| {
                        p.degree_in(s) == 1
                            && p.coeffs_in(s).get(&1).and_then(M::as_constant).is_some()
                    })
            })
        {
            split = Some(vec![conditions.remove(i).1]);
        }
        Some(Self {
            vars,
            minimum,
            objective,
            absolute,
            conditions,
            factors: split.unwrap_or_default(),
        })
    }

    pub fn dense(&self, p: &M, axis: usize) -> Option<Dense> {
        Dense::from_multi(p, &self.vars[1 - axis], &self.vars[axis])
    }
}
