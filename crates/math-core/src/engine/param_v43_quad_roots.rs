//! A change of degree or multiplicity splits the parameter line. The
//! ordering of the two roots also depends on the leading coefficient.
use super::super::poly_extract::rat_expr;
use super::alg::certified_poly_roots;
use super::cases::rational_cells;
use super::cases_build::{RawBranch, RootGroup, answer_from_sign_chart};
use crate::ast::{Expr, FuncKind, RelOp, SymbolId};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::{MultiPoly, UniPoly, parameter};
use core::cmp::Ordering;

#[cfg(test)]
#[path = "param_v43_quad_roots_tests.rs"]
mod tests;

struct Quadratic {
    t: SymbolId,
    a: UniPoly,
    b: UniPoly,
    c: UniPoly,
    d: UniPoly,
    cuts: Vec<Rat>,
}

impl Quadratic {
    /// Other leading coefficients keep the existing compact symbolic split.
    fn extract(a: &MultiPoly, b: &MultiPoly, c: &MultiPoly) -> Option<Self> {
        let mut names = a.to_expr().free_symbols();
        if names.len() != 1 {
            return None;
        }
        let t = names.pop_first()?;
        let coeff = |p: &MultiPoly| UniPoly::from_expr(&p.to_expr(), &t).ok().flatten();
        let a = coeff(a)?;
        if a.degree() != Some(2) {
            return None;
        }
        let mut boundaries = certified_poly_roots(&a)?;
        if boundaries.len() != 2 {
            return None;
        }
        let (b, c) = (coeff(b)?, coeff(c)?);
        let d = parameter::discriminant(&c, &b, &a)?;
        // A nonzero square discriminant gives two rational factors.
        // Leave those to the factor sign chart, without manufacturing
        // a radical whose order would require a new absolute value.
        if !d.is_zero() && parameter::perfect_square_unipoly(&d).is_some() {
            return None;
        }
        boundaries.extend(certified_poly_roots(&d)?);
        let mut cuts = Vec::new();
        for r in boundaries {
            if !r.b().is_zero() {
                return None;
            }
            cuts.push(r.a().clone());
        }
        cuts.sort();
        cuts.dedup();
        Some(Self {
            t,
            a,
            b,
            c,
            d,
            cuts,
        })
    }

    fn roots(&self, sample: &Rat, point: bool) -> Option<(Ordering, Vec<RootGroup>)> {
        let a = self.a.eval_rat(sample).ok()?;
        let b = self.b.eval_rat(sample).ok()?;
        let c = self.c.eval_rat(sample).ok()?;
        let lead = [&a, &b, &c].into_iter().find(|v| !v.is_zero());
        let right = lead.map_or(Ordering::Equal, |v| v.cmp(&Rat::zero()));
        let mut roots = Vec::new();
        let root = |expr, num_mult| RootGroup {
            expr,
            num_mult,
            den_mult: 0,
        };
        if a.is_zero() {
            if !b.is_zero() {
                let r = c.neg_val().checked_div(&b).ok()?;
                roots.push(root(rat_expr(&r), 1));
            }
        } else {
            let d = self.d.eval_rat(sample).ok()?;
            if !d.is_negative() {
                let at = |poly: &UniPoly, value: &Rat| {
                    if point {
                        rat_expr(value)
                    } else {
                        poly.to_expr(&self.t)
                    }
                };
                let den = Expr::mul(vec![Expr::int(2), at(&self.a, &a)]);
                let minus_b = Expr::mul(vec![Expr::int(-1), at(&self.b, &b)]);
                let divide =
                    |num| canon(&Expr::mul(vec![num, Expr::pow(den.clone(), Expr::int(-1))])).ok();
                if d.is_zero() {
                    // A is proved nonzero on this cell, so a vanishing
                    // linear coefficient puts the double root at zero.
                    let value = if self.b.is_zero() || (point && b.is_zero()) {
                        Expr::int(0)
                    } else {
                        divide(minus_b)?
                    };
                    roots.push(root(value, 2));
                } else {
                    let radical = Expr::func(FuncKind::Sqrt, vec![at(&self.d, &d)]);
                    let signs = if a.is_negative() { [1, -1] } else { [-1, 1] };
                    for sign in signs {
                        let term = Expr::mul(vec![Expr::int(sign), radical.clone()]);
                        let num = Expr::add(vec![minus_b.clone(), term]);
                        roots.push(root(divide(num)?, 1));
                    }
                }
            }
        }
        Some((right, roots))
    }
}

pub(in crate::engine) fn supports_quadratic_cells(
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
) -> bool {
    Quadratic::extract(a, b, c).is_some()
}

pub(in crate::engine) fn quadratic_cells(
    op: RelOp,
    x: &SymbolId,
    a: &MultiPoly,
    b: &MultiPoly,
    c: &MultiPoly,
) -> Option<Vec<RawBranch>> {
    let q = Quadratic::extract(a, b, c)?;
    rational_cells(&q.t, &q.cuts, |sample, point| {
        let (sign, groups) = q.roots(sample, point)?;
        answer_from_sign_chart(op, x, sign, &groups)
    })
}
