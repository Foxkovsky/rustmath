//! Conversion at the rational boundary of the legacy solver.
//! Search algorithms stay in math-algebra. Verifiers must not use this module.

use super::{UniPoly as U, planar::Dense};
use crate::ast::Unsupported;
use crate::canon::{QuadSurd, eval::to_unsupported};
use crate::num::{Int, Rat};
use math_algebra::{Budget, Poly, Q};

pub(crate) type Rows = Vec<Vec<Rat>>;

pub(crate) struct Rref {
    pub(crate) matrix: Rows,
    pub(crate) pivots: Vec<usize>,
    pub(crate) inconsistent: bool,
}

pub(super) fn lift_number(r: &Rat, b: &mut Budget) -> math_algebra::Result<Q> {
    let n = r.numer();
    let d = r.denom();
    if let (Some(a), Some(c)) = (n.to_i64(), d.to_i64()) {
        return Q::ratio(a, c);
    }
    let a = Q::decimal(&n.to_string(), b)?;
    let c = Q::decimal(&d.to_string(), b)?;
    a.div(&c, b)
}

pub(super) fn lower_number(q: &Q) -> Result<Rat, Unsupported> {
    if let Some(i) = q.integer() {
        return Ok(Rat::from_i64(i));
    }
    let n = Int::parse_decimal(&q.numerator()).map_err(to_unsupported)?;
    let d = Int::parse_decimal(&q.denominator()).map_err(to_unsupported)?;
    Rat::new(n, d).map_err(to_unsupported)
}

fn matrix_error(error: math_algebra::Error) -> Unsupported {
    match error {
        math_algebra::Error::Resource(_) => Unsupported::OutOfScope("matrix_budget_exceeded"),
        _ => Unsupported::OutOfScope("invalid_system_matrix"),
    }
}

fn lift(rows: &[Vec<Rat>], b: &mut Budget) -> Result<Vec<Vec<Q>>, Unsupported> {
    rows.iter()
        .map(|row| {
            row.iter()
                .map(|q| lift_number(q, b).map_err(matrix_error))
                .collect()
        })
        .collect()
}

pub(crate) fn det(matrix: &[Vec<Rat>]) -> Result<Rat, Unsupported> {
    let b = &mut Budget::default();
    let rows = lift(matrix, b)?;
    lower_number(&math_algebra::determinant(&rows, b).map_err(matrix_error)?)
}

/// A pivot in the right-hand side proves inconsistency. Only coefficient
/// pivots are variables, including when the augmented matrix has full rank.
pub(crate) fn rref(matrix: Rows, columns: usize) -> Result<Rref, Unsupported> {
    if matrix
        .iter()
        .any(|r| r.len().checked_sub(1) != Some(columns))
    {
        return Err(Unsupported::OutOfScope("invalid_system_matrix"));
    }
    let b = &mut Budget::default();
    let rows = lift(&matrix, b)?;
    let reduced = math_algebra::rref(&rows, b).map_err(matrix_error)?;
    let mut pivots = reduced.pivots;
    let inconsistent = pivots.last() == Some(&columns);
    if inconsistent {
        pivots.pop();
    }
    let matrix = reduced
        .matrix
        .iter()
        .map(|r| r.iter().map(lower_number).collect::<Result<Vec<_>, _>>())
        .collect::<Result<_, _>>()?;
    Ok(Rref {
        matrix,
        pivots,
        inconsistent,
    })
}

/// One budget for all possible source equations and both orientations.
#[derive(Default)]
pub(crate) struct GraphSearch(Budget);

// Conversion at the old expression boundary preserves arbitrary precision.
// The common polynomial implementation owns search and multiplicities.
pub(super) fn lift_poly(p: &U, b: &mut Budget) -> Result<Poly, Unsupported> {
    let values = p
        .coeffs()
        .iter()
        .map(|q| lift_number(q, b).map_err(algebra_error))
        .collect::<Result<_, _>>()?;
    Ok(Poly::from_coefficients(values))
}

pub(super) fn lower_poly(p: &Poly) -> Result<U, Unsupported> {
    U::from_coeffs(
        p.coefficients()
            .iter()
            .map(lower_number)
            .collect::<Result<_, _>>()?,
    )
}

pub(super) fn algebra_error(e: math_algebra::Error) -> Unsupported {
    match e {
        math_algebra::Error::Resource(_) => Unsupported::OutOfScope("factor_budget_exceeded"),
        _ => Unsupported::OutOfScope("factor_internal_error"),
    }
}

impl GraphSearch {
    /// Each pair identifies the free coordinate and the polynomial
    /// defining the other one. Vertical components need rational roots.
    pub(crate) fn curves(&mut self, p: &Dense) -> Option<Vec<(usize, U)>> {
        let b = &mut self.0;
        let f = p
            .coeffs
            .iter()
            .map(|p| lift_poly(p, b))
            .collect::<Result<Vec<_>, _>>()
            .ok()?;
        let split = math_algebra::split_graphs(&f, b).ok()??;
        let mut result = Vec::new();
        for (axis, fs) in [(0, split.factors), (1, split.reverse)] {
            for factor in fs {
                if !factor.denominator.is_one() {
                    return None;
                }
                result.push((axis, lower_poly(&factor.numerator).ok()?));
            }
        }
        let vertical = split.coefficient.split_rational(b).ok()?;
        if super::sturm::real_root_count(&lower_poly(&vertical.cofactor).ok()?).ok()? != 0 {
            return None;
        }
        for (q, _) in vertical.roots {
            result.push((1, U::constant(lower_number(&q).ok()?)));
        }
        (!result.is_empty()).then_some(result)
    }
}

/// A single elimination for the generic solution, the pivot minor
/// and the remaining conditions on the right-hand side.
pub(crate) struct Parametric {
    pub(crate) rows: Vec<Vec<U>>,
    pub(crate) pivots: Vec<usize>,
    pub(crate) scale: U,
    pub(crate) inconsistent: bool,
}

fn polynomial_entries(a: &[Vec<U>], b: &mut Budget) -> Result<Vec<Vec<Poly>>, Unsupported> {
    a.iter()
        .map(|r| r.iter().map(|p| lift_poly(p, b)).collect())
        .collect()
}

pub(crate) struct Family<T> {
    pub(crate) regular: T,
    pub(crate) exceptions: Vec<(U, T)>,
}

/// Keep individual rational points for substitution traces. A remaining
/// polynomial may describe several real roots, separated whenever the
/// pivot columns or consistency change.
fn specialize<T>(
    m: &[Vec<Poly>],
    n: usize,
    critical: &Poly,
    b: &mut Budget,
    value: impl Fn(math_algebra::PolynomialFiber) -> Result<T, Unsupported>,
) -> Result<Vec<(U, T)>, Unsupported> {
    if critical.is_constant() {
        return Ok(Vec::new());
    }
    let roots = critical
        .square_free(b)
        .and_then(|p| p.split_rational(b))
        .map_err(matrix_error)?;
    let rational = roots
        .roots
        .into_iter()
        .map(|(r, _)| Poly::from_coefficients(vec![r.neg(), Q::one()]));
    let mut out = Vec::new();
    for p in rational.chain([roots.cofactor]) {
        for f in math_algebra::polynomial_fibers(m, n, &p, b).map_err(matrix_error)? {
            let locus = lower_poly(&f.modulus)?;
            if locus.degree() == Some(1) || super::sturm::real_root_count(&locus)? > 0 {
                out.push((locus, value(f)?));
            }
        }
    }
    Ok(out)
}

fn lower_rows(rows: &[Vec<Poly>]) -> Result<Vec<Vec<U>>, Unsupported> {
    rows.iter()
        .map(|r| r.iter().map(lower_poly).collect())
        .collect()
}

pub(crate) fn reduce_system(a: &[Vec<U>], rhs: &[U]) -> Result<Family<Parametric>, Unsupported> {
    let n = a.first().map_or(0, Vec::len);
    if n == 0 || a.len() != rhs.len() {
        return Err(Unsupported::OutOfScope("invalid_system_matrix"));
    }
    let b = &mut Budget::default();
    let mut m = polynomial_entries(a, b)?;
    for (r, p) in m.iter_mut().zip(rhs) {
        r.push(lift_poly(p, b)?);
    }
    let mut t = math_algebra::polynomial_reduce(&m, n, b).map_err(matrix_error)?;
    let mut residual = Poly::zero();
    for row in t.rows.drain(t.pivots.len()..) {
        residual = residual.gcd(&row[n], b).map_err(matrix_error)?;
        if residual.is_one() {
            break;
        }
    }
    // A residual can vanish at an isolated consistent parameter even
    // when the coefficient rank stays constant.
    let inconsistent = !residual.is_zero();
    let critical = if inconsistent {
        t.scale.mul(&residual, b).map_err(matrix_error)?
    } else {
        t.scale.clone()
    };
    let regular = Parametric {
        rows: lower_rows(&t.rows)?,
        pivots: t.pivots,
        scale: lower_poly(&t.scale)?,
        inconsistent,
    };
    let exceptions = specialize(&m, n, &critical, b, |f| {
        Ok(Parametric {
            rows: lower_rows(&f.rows)?,
            pivots: f.pivots,
            scale: U::one(),
            inconsistent: !f.consistent[0],
        })
    })?;
    Ok(Family {
        regular,
        exceptions,
    })
}

/// Only zeros shared by all maximal minors can drop the rank.
pub(crate) fn rank_profile(a: &[Vec<U>]) -> Result<Family<usize>, Unsupported> {
    let b = &mut Budget::default();
    let m = polynomial_entries(a, b)?;
    let profile = math_algebra::polynomial_rank(&m, b).map_err(matrix_error)?;
    let n = m.first().map_or(0, Vec::len);
    let exceptions = specialize(&m, n, &profile.divisor, b, |f| Ok(f.pivots.len()))?;
    Ok(Family {
        regular: profile.generic,
        exceptions,
    })
}

/// Eliminate the first indeterminate and retain the equation of every
/// specialized fiber, including zero on a vertical component.
pub(crate) struct PlaneProjection {
    pub polynomial: U,
    fibers: Vec<(U, Dense)>,
}

impl PlaneProjection {
    pub(crate) fn at(&self, t: &QuadSurd) -> Option<Vec<QuadSurd>> {
        for (f, g) in &self.fibers {
            if f.eval_surd(t).ok()?.is_zero() {
                return g.eval_param(t);
            }
        }
        None
    }
}

impl GraphSearch {
    /// Keep a potentially degree-doubled norm in the unbounded producer
    /// until all its repeated factors have been removed.
    pub(super) fn radical_norm(&mut self, u: &U, v: &U, d: &Rat) -> Option<U> {
        let b = &mut self.0;
        let (u, v, k) = (
            lift_poly(u, b).ok()?,
            lift_poly(v, b).ok()?,
            lift_number(d, b).ok()?,
        );
        let square = v.mul(&v, b).ok()?.scale(&k, b).ok()?;
        let norm = u.mul(&u, b).ok()?.sub(&square, b).ok()?;
        lower_poly(&norm.square_free(b).ok()?).ok()
    }

    pub(crate) fn project(&mut self, rows: &[Dense]) -> Option<PlaneProjection> {
        let b = &mut self.0;
        let f = rows
            .iter()
            .map(|r| {
                r.coeffs
                    .iter()
                    .map(|c| lift_poly(c, b))
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect::<Result<Vec<_>, _>>()
            .ok()?;
        let result = math_algebra::project_y(&f, b).ok()??;
        let polynomial = lower_poly(&result.eliminant).ok()?;
        let mut fibers = Vec::new();
        for part in result.fibers {
            let values = part
                .equation
                .iter()
                .map(lower_poly)
                .collect::<Result<Vec<_>, _>>()
                .ok()?;
            fibers.push((lower_poly(&part.modulus).ok()?, Dense::from_coeffs(values)));
        }
        Some(PlaneProjection { polynomial, fibers })
    }
}
