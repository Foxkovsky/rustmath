//! Coordinate changes for finite two-variable systems. Signed powers
//! compress polynomial and Laurent supports before the expensive projection.
//! A pair of radicals of affine functions uses the same finite lift.
#![forbid(unsafe_code)]

use malachite::base::num::arithmetic::traits::Gcd;
use std::collections::BTreeSet;

use crate::ast::{Confidence, Constraint, Expr, Opts, RelOp, SubProof, SymbolId};
use crate::canon::{QuadSurd, canon};
use crate::num::Rat;
use crate::poly::{MultiPoly, factor::real_power_roots, multivar::Monomial};

use super::kernels::KernelOutcome;
use super::m2_sys_nonlinear_atoms_rw::{
    Radicals, affine_coeffs, detect_radical_pair, rewrite_radicals,
};
use super::m2_sys_nonlinear_ext2::{Tuple, tuple_satisfies};
use super::m2_sys_nonlinear_steps::{extract_tuples, lift};

type Rows = [(MultiPoly, MultiPoly); 2];
type Pair = (QuadSurd, QuadSurd);

/// Solve just one smaller system. Its two temporary coordinates also
/// prevent a second entry while the proof of that system is constructed.
fn substitute(
    vars: &[SymbolId; 2],
    guards: &[Constraint],
    rows: impl FnOnce(&[SymbolId; 2]) -> Option<Vec<Expr>>,
    preimage: impl Fn(&QuadSurd, &QuadSurd) -> Option<Vec<Pair>>,
) -> Option<KernelOutcome> {
    let uv = [SymbolId::new("u_s"), SymbolId::new("v_s")];
    if uv.iter().any(|id| vars.contains(id)) {
        return None;
    }
    let system = Expr::system(rows(&uv)?);
    if system.free_symbols() != uv.iter().cloned().collect() {
        return None;
    }
    let sol = crate::solve(&system, &Opts::new()).ok()?;
    if sol.confidence != Confidence::Proved || sol.steps.len() > 32 {
        return None;
    }
    let mut out = BTreeSet::new();
    for point in extract_tuples(&sol.answer, &uv)? {
        let value = |i: usize| QuadSurd::try_from_expr(point.get(&uv[i])?).ok()?;
        for (x, y) in preimage(&value(0)?, &value(1)?)? {
            out.insert(Tuple::from([
                (vars[0].clone(), canon(&x.to_expr()).ok()?),
                (vars[1].clone(), canon(&y.to_expr()).ok()?),
            ]));
        }
    }
    (out.len() <= 8).then(|| {
        lift(
            SubProof::eliminated(sol),
            &uv[0],
            guards.to_vec(),
            vars,
            out.into_iter().collect(),
        )
    })
}

#[derive(Clone, Copy)]
struct Axis {
    stride: u32,
    punctured: bool,
    inverse: bool,
}

impl Axis {
    fn rejects(self, u: &QuadSurd) -> Option<bool> {
        Some(
            (self.punctured && u.is_zero())
                || (self.stride.is_multiple_of(2) && u.sign_real().ok()?.is_lt()),
        )
    }

    fn roots(self, u: &QuadSurd) -> Option<Vec<QuadSurd>> {
        if self.inverse {
            real_power_roots(
                &QuadSurd::from_rat(&Rat::one()).checked_div(u).ok()?,
                self.stride,
            )
        } else {
            real_power_roots(u, self.stride)
        }
    }

    /// A monomial factor is a unit only on a punctured axis. For an
    /// inverse coordinate reflect the powers about their maximum.
    fn origin(self, p: &MultiPoly, v: &SymbolId) -> u32 {
        if self.inverse {
            p.degree_in(v)
        } else if self.punctured {
            p.terms().keys().map(|m| exponent(m, v)).min().unwrap_or(0)
        } else {
            0
        }
    }
}

fn exponent(m: &Monomial, v: &SymbolId) -> u32 {
    m.get(v).copied().unwrap_or(0)
}

fn axis(rows: &Rows, v: &SymbolId) -> Option<Axis> {
    let punctured = rows.iter().any(|(_, d)| d.degree_in(v) > 0);
    let mut ax = Axis {
        stride: 0,
        punctured,
        inverse: false,
    };
    for (p, _) in rows {
        let origin = ax.origin(p, v);
        for m in p.terms().keys() {
            ax.stride = ax.stride.gcd(exponent(m, v) - origin);
        }
    }
    (ax.stride != 0).then_some(ax)
}

fn remap<'a>(
    axes: [Axis; 2],
    p: &MultiPoly,
    vars: &'a [SymbolId; 2],
) -> impl Fn(&Monomial) -> [u32; 2] + 'a {
    let shifts = [0, 1].map(|i| axes[i].origin(p, &vars[i]));
    move |m| [0, 1].map(|i| exponent(m, &vars[i]).abs_diff(shifts[i]) / axes[i].stride)
}

/// Minimize the maximum total degree, then the sum of degrees.
fn coordinates(rows: &Rows, vars: &[SymbolId; 2]) -> Option<[Axis; 2]> {
    if rows.iter().any(|(p, d)| {
        d.terms().len() != 1
            || [p, d].into_iter().any(|f| {
                f.terms()
                    .keys()
                    .any(|m| m.keys().any(|v| !vars.contains(v)))
            })
    }) {
        return None;
    }
    let axes = [axis(rows, &vars[0])?, axis(rows, &vars[1])?];
    if axes.iter().all(|a| a.stride == 1 && !a.punctured) {
        return None;
    }
    (0u8..4)
        .filter_map(|mask| {
            let mut a = axes;
            for (i, axis) in a.iter_mut().enumerate() {
                axis.inverse = mask & (1 << i) != 0;
                if axis.inverse && !axis.punctured {
                    return None;
                }
            }
            let [p, q] = rows.each_ref().map(|(f, _)| {
                f.terms()
                    .keys()
                    .map(remap(a, f, vars))
                    .map(|[x, y]| x + y)
                    .max()
                    .unwrap_or(0)
            });
            Some(((p.max(q), p + q, mask.count_ones()), a))
        })
        .min_by_key(|(score, _)| *score)
        .map(|(_, a)| a)
}

pub(super) fn solve_powers(
    rows: &Rows,
    vars: &[SymbolId; 2],
    guards: &[Constraint],
) -> Option<KernelOutcome> {
    let axes = coordinates(rows, vars)?;
    let reduce = |uv: &[SymbolId; 2]| {
        rows.iter()
            .map(|(p, _)| {
                let powers = remap(axes, p, vars);
                let terms = p
                    .terms()
                    .iter()
                    .map(|(m, c)| {
                        let key = uv
                            .iter()
                            .cloned()
                            .zip(powers(m))
                            .filter(|(_, e)| *e > 0)
                            .collect();
                        (key, c.clone())
                    })
                    .collect();
                let poly = MultiPoly::from_terms(terms).ok()?;
                canon(&Expr::rel(RelOp::Eq, poly.to_expr(), Expr::int(0))).ok()
            })
            .collect()
    };
    substitute(vars, guards, reduce, |u, v| {
        if axes[0].rejects(u)? || axes[1].rejects(v)? {
            return Some(vec![]);
        }
        let mut pairs = Vec::new();
        let ys = axes[1].roots(v)?;
        for x in axes[0].roots(u)? {
            pairs.extend(ys.iter().map(|y| (x.clone(), y.clone())));
        }
        Some(pairs)
    })
}

pub(super) fn solve_two_atom(
    problem: &Expr,
    rows: &[Expr],
    vars: &[SymbolId; 2],
) -> Option<KernelOutcome> {
    let Radicals { k1, l1, k2, l2 } = detect_radical_pair(problem, vars)?;
    let mut guards = Vec::new();
    for (k, l) in [(k1, &l1), (k2, &l2)] {
        if k.is_multiple_of(2) {
            guards.push(Constraint::non_negative(l.clone()));
        }
    }
    let reduce = |[u, v]: &[SymbolId; 2]| {
        rows.iter()
            .map(|r| canon(&rewrite_radicals(r, k1, &l1, k2, &l2, u, v)?).ok())
            .collect()
    };
    substitute(vars, &guards, reduce, |u, v| {
        let mut points = invert_radical_pair(u, v, k1, &l1, k2, &l2, vars)?;
        points.retain(|(x, y)| {
            let t = Tuple::from([
                (vars[0].clone(), x.to_expr()),
                (vars[1].clone(), y.to_expr()),
            ]);
            rows.iter().all(|r| tuple_satisfies(r, &t))
        });
        Some(points)
    })
}

fn invert_radical_pair(
    uv: &QuadSurd,
    vv: &QuadSurd,
    k1: u32,
    l1: &Expr,
    k2: u32,
    l2: &Expr,
    vars: &[SymbolId; 2],
) -> Option<Vec<(QuadSurd, QuadSurd)>> {
    if (k1.is_multiple_of(2) && uv.sign_real().ok()?.is_lt())
        || (k2.is_multiple_of(2) && vv.sign_real().ok()?.is_lt())
    {
        return Some(Vec::new());
    }
    let r1 = uv.checked_pow(k1).ok()?;
    let r2 = vv.checked_pow(k2).ok()?;
    let (a1, b1, c1) = affine_coeffs(l1, vars)?;
    let (a2, b2, c2) = affine_coeffs(l2, vars)?;
    let d1 = r1.checked_sub(&QuadSurd::from_rat(&c1)).ok()?;
    let d2 = r2.checked_sub(&QuadSurd::from_rat(&c2)).ok()?;
    let det = QuadSurd::from_rat(
        &a1.checked_mul(&b2)
            .ok()?
            .checked_sub(&a2.checked_mul(&b1).ok()?)
            .ok()?,
    );
    let xv = d1
        .checked_mul(&QuadSurd::from_rat(&b2))
        .ok()?
        .checked_sub(&d2.checked_mul(&QuadSurd::from_rat(&b1)).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    let yv = QuadSurd::from_rat(&a1)
        .checked_mul(&d2)
        .ok()?
        .checked_sub(&QuadSurd::from_rat(&a2).checked_mul(&d1).ok()?)
        .ok()?
        .checked_div(&det)
        .ok()?;
    Some(vec![(xv, yv)])
}
