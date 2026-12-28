//! Independent tests of rank and consistency on parameter branches.
#![forbid(unsafe_code)]

use super::{matrix_verify_rank::combinations, sym_surd::nonzero, system_verify::determinant};
use crate::ast::Domain;
use crate::poly::{UniPoly, multivar::MultiPoly};

type PolyRow = (Vec<MultiPoly>, MultiPoly);

/// For one parameter, the common zeros of the minors are the zeros of
/// their gcd. This implication fails for polynomials in several variables.
pub(super) fn some_nonzero(domain: &Domain, minors: impl IntoIterator<Item = MultiPoly>) -> bool {
    let mut gcd = UniPoly::zero();
    let mut param = None;
    for p in minors {
        if p.is_zero() {
            continue;
        }
        let expr = p.to_expr();
        let vars = expr.free_symbols();
        if vars.len() == 1
            && let Some(x) = vars.into_iter().next()
            && param.as_ref().is_none_or(|t| t == &x)
            && let Ok(Some(poly)) = UniPoly::from_expr(&expr, &x)
            && let Ok(next) = gcd.checked_gcd(&poly)
        {
            param = Some(x);
            gcd = next;
            if gcd.degree() == Some(0) {
                return true;
            }
        } else if nonzero(domain, &p) {
            return true;
        }
    }
    param.is_some_and(|x| {
        // A common zero of the minors must satisfy the parameter
        // equations too. Never take a multivariate gcd for this test.
        for z in super::sym_surd::zero_constraints(domain) {
            if let Ok(Some(poly)) = UniPoly::from_expr(&z.to_expr(), &x)
                && let Ok(next) = gcd.checked_gcd(&poly)
            {
                gcd = next;
            }
        }
        MultiPoly::from_expr(&gcd.to_expr(&x))
            .ok()
            .flatten()
            .is_some_and(|p| nonzero(domain, &p))
    })
}

fn selected(rows: &[PolyRow], selected: &[usize], columns: &[usize]) -> Option<MultiPoly> {
    let square = selected
        .iter()
        .map(|&i| {
            let (row, b) = &rows[i];
            columns
                .iter()
                .map(|&j| row.get(j).unwrap_or(b).clone())
                .collect()
        })
        .collect::<Vec<_>>();
    determinant(&square)
}

/// The residual check already establishes existence for each free
/// assignment. Independence of the assigned columns gives uniqueness.
pub(super) fn independent(domain: &Domain, rows: &[PolyRow], columns: &[usize]) -> bool {
    let m = rows.len();
    let r = columns.len();
    if r == 0 {
        return true;
    }
    if r > m
        || m > 4
        || rows
            .iter()
            .any(|(row, _)| columns.iter().any(|&i| i >= row.len()))
    {
        return false;
    }
    some_nonzero(
        domain,
        combinations(m, r)
            .iter()
            .filter_map(|s| selected(rows, s, columns)),
    )
}

/// If all coefficient minors of size k vanish but some augmented minor
/// of that size survives at each point, no assignment satisfies the rows.
pub(super) fn inconsistent(domain: &Domain, rows: &[PolyRow]) -> bool {
    let m = rows.len();
    let n = rows.first().map_or(0, |(r, _)| r.len());
    if m == 0 || n == 0 || m > 4 || n > 4 || rows.iter().any(|(r, _)| r.len() != n) {
        return false;
    }
    let zeros = super::sym_surd::zero_constraints(domain);
    let zero = |p: &MultiPoly| super::zero_simplify::poly_zero_mod(p, &zeros);
    if rows
        .iter()
        .any(|(r, u)| r.iter().all(zero) && nonzero(domain, u))
    {
        return true;
    }
    for k in 1..=m.min(n + 1) {
        let picks = combinations(m, k);
        let coefficients = combinations(n, k);
        if !picks.iter().all(|s| {
            coefficients
                .iter()
                .all(|c| selected(rows, s, c).as_ref().is_some_and(zero))
        }) {
            continue;
        }
        let mut augmented = combinations(n, k - 1);
        for c in &mut augmented {
            c.push(n);
        }
        return some_nonzero(
            domain,
            picks
                .iter()
                .flat_map(|s| augmented.iter().filter_map(move |c| selected(rows, s, c))),
        );
    }
    false
}

fn minor(p: &MultiPoly, q: &MultiPoly, r: &MultiPoly, s: &MultiPoly) -> Option<MultiPoly> {
    p.checked_mul(s)
        .ok()?
        .checked_sub(&q.checked_mul(r).ok()?)
        .ok()
}

/// Once the other equation holds, the remaining one follows if their
/// augmented rows are proportional and the first has a nonzero pivot.
/// This avoids requiring a single zero constraint to divide a sum of
/// two independently vanishing minors.
pub(super) fn implied_row(
    domain: &Domain,
    rows: &[PolyRow],
    index: usize,
    zeros: &[MultiPoly],
) -> bool {
    if rows.len() != 2 || index >= 2 {
        return false;
    }
    let (a, u) = &rows[1 - index];
    let (b, v) = &rows[index];
    a.len() == b.len()
        && a.iter().zip(b).any(|(p, r)| {
            nonzero(domain, p)
                && a.iter().zip(b).chain([(u, v)]).all(|(q, s)| {
                    minor(p, q, r, s)
                        .is_some_and(|m| super::zero_simplify::poly_zero_mod(&m, zeros))
                })
        })
}
