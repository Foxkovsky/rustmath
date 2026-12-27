//! Independent symbolic rank & inconsistency checks for parametric systems up to 4x4.
#![forbid(unsafe_code)]

use super::sym_surd::nonzero;
use crate::ast::Domain;
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;

type PolyRow = (Vec<MultiPoly>, MultiPoly);

/// Independently proves `rank(A) == pivot_cols.len()` under `domain` for `m x n` (`m, n <= 4`):
/// - Lower bound: some `k x k` minor on `pivot_cols` is provably nonzero in `domain`.
/// - Upper bound: every `(k+1) x (k+1)` minor of `A` is identically zero.
pub(super) fn symbolic_rank_general(
    domain: &Domain,
    rows: &[PolyRow],
    pivot_cols: &[usize],
    determinant: fn(&[Vec<MultiPoly>]) -> Option<MultiPoly>,
) -> bool {
    let m = rows.len();
    let n = rows.first().map_or(0, |(c, _)| c.len());
    let k = pivot_cols.len();
    if m == 0 || n == 0 || m > 4 || n > 4 || k == 0 || k > m || k > n {
        return false;
    }
    let has_pivot_minor = combinations(m, k).into_iter().any(|row_sel| {
        let sub = submatrix(rows, &row_sel, pivot_cols);
        determinant(&sub).is_some_and(|det| nonzero(domain, &det))
    });
    if !has_pivot_minor {
        return false;
    }
    let next = k + 1;
    if next > m || next > n {
        return true;
    }
    let col_sets = combinations(n, next);
    combinations(m, next).into_iter().all(|row_sel| {
        col_sets.iter().all(|col_sel| {
            let sub = submatrix(rows, &row_sel, col_sel);
            determinant(&sub).is_some_and(|det| det.is_zero())
        })
    })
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

/// The augmented matrix has strictly larger rank if a zero row has a
/// nonzero right side, or if its two rows are independent while those of
/// the coefficient matrix are dependent. Treat failed arithmetic as unknown.
pub(super) fn inconsistent_pair(domain: &Domain, rows: &[PolyRow]) -> bool {
    let zeros = super::sym_surd::zero_constraints(domain);
    let zero = |p: &MultiPoly| super::zero_simplify::poly_zero_mod(p, &zeros);
    if rows
        .iter()
        .any(|(row, value)| row.iter().all(zero) && nonzero(domain, value))
    {
        return true;
    }
    let [(a, u), (b, v)] = rows else {
        return false;
    };
    if a.len() != b.len() || !(1..=2).contains(&a.len()) {
        return false;
    }
    if a.len() == 2 && !minor(&a[0], &a[1], &b[0], &b[1]).as_ref().is_some_and(zero) {
        return false;
    }
    a.iter()
        .zip(b)
        .any(|(p, q)| minor(p, u, q, v).is_some_and(|m| nonzero(domain, &m)))
}

/// Proves a symbolic system with constant rational coefficient matrix `A` is inconsistent
/// under `domain` via exact rational row reduction mirrored onto the `MultiPoly` RHS column.
pub(super) fn symbolic_inconsistent_const_matrix(domain: &Domain, rows: &[PolyRow]) -> bool {
    let m = rows.len();
    let n = rows.first().map_or(0, |(c, _)| c.len());
    if m == 0 || n == 0 || m > 4 || n > 4 {
        return false;
    }
    let Some(mut a) = rows
        .iter()
        .map(|(coeffs, _)| {
            coeffs
                .iter()
                .map(|p| {
                    if p.is_zero() {
                        Some(Rat::zero())
                    } else {
                        p.as_constant().cloned()
                    }
                })
                .collect::<Option<Vec<_>>>()
        })
        .collect::<Option<Vec<_>>>()
    else {
        return false;
    };
    let mut b: Vec<MultiPoly> = rows.iter().map(|(_, rhs)| rhs.clone()).collect();
    let mut rank = 0;
    for col in 0..n {
        let Some(piv) = (rank..m).find(|&r| !a[r][col].is_zero()) else {
            continue;
        };
        a.swap(rank, piv);
        b.swap(rank, piv);
        if !eliminate_const_col(&mut a, &mut b, rank, col) {
            return false;
        }
        rank += 1;
    }
    (0..m).any(|r| a[r].iter().all(Rat::is_zero) && nonzero(domain, &b[r]))
}

fn eliminate_const_col(a: &mut [Vec<Rat>], b: &mut [MultiPoly], rank: usize, col: usize) -> bool {
    let Ok(inv) = a[rank][col].checked_recip() else {
        return false;
    };
    for cell in a[rank].iter_mut().skip(col) {
        let Ok(v) = cell.checked_mul(&inv) else {
            return false;
        };
        *cell = v;
    }
    let Ok(scaled_b) = b[rank].checked_mul(&MultiPoly::constant(inv)) else {
        return false;
    };
    b[rank] = scaled_b;
    let n = a[rank].len();
    for r in 0..a.len() {
        if r == rank || a[r][col].is_zero() {
            continue;
        }
        let factor = a[r][col].clone();
        for c in col..n {
            let Ok(term) = factor.checked_mul(&a[rank][c]) else {
                return false;
            };
            let Ok(diff) = a[r][c].checked_sub(&term) else {
                return false;
            };
            a[r][c] = diff;
        }
        let Ok(term_b) = b[rank].checked_mul(&MultiPoly::constant(factor)) else {
            return false;
        };
        let Ok(diff_b) = b[r].checked_sub(&term_b) else {
            return false;
        };
        b[r] = diff_b;
    }
    true
}

fn submatrix(rows: &[PolyRow], row_sel: &[usize], col_sel: &[usize]) -> Vec<Vec<MultiPoly>> {
    row_sel
        .iter()
        .map(|&r| col_sel.iter().map(|&c| rows[r].0[c].clone()).collect())
        .collect()
}

fn combinations(n: usize, k: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(k);
    build_combinations(0, n, k, &mut cur, &mut out);
    out
}

fn build_combinations(
    start: usize,
    n: usize,
    k: usize,
    cur: &mut Vec<usize>,
    out: &mut Vec<Vec<usize>>,
) {
    if cur.len() == k {
        out.push(cur.clone());
        return;
    }
    let need = k - cur.len();
    for i in start..=n.saturating_sub(need) {
        cur.push(i);
        build_combinations(i + 1, n, k, cur, out);
        cur.pop();
    }
}
