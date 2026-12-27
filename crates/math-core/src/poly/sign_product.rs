//! Factor signs for products compared with zero. These factors describe
//! the domain, sign and zero multiplicities, never the numerical value.
use super::{MultiPoly, bivariate::BiPoly};
use crate::ast::{Expr, SymbolId};

// Mixed numerals have their own conversion obligation before arithmetic.
fn mixed(e: &Expr) -> bool {
    matches!(e, Expr::Func(crate::ast::FuncKind::Mixed, ..)) || e.any_child(mixed)
}

/// Split a comparison against zero into a closed non-rational factor and
/// a rational expression, preserving the orientation of left minus right.
/// This is purely syntactic. The constant still needs a defined real sign,
/// and cancellation must preserve exclusions from the unsimplified product.
pub(crate) fn scaled_rational(problem: &Expr, var: &SymbolId) -> Option<(Expr, Expr)> {
    use super::rational::is_pure_algebraic_expr as rational;
    let Expr::Rel(op, left, right) = problem else {
        return None;
    };
    if *op == crate::ast::RelOp::Eq {
        return None;
    }
    let (expr, negated) = if **right == Expr::int(0) {
        (left, false)
    } else if **left == Expr::int(0) {
        (right, true)
    } else {
        return None;
    };
    let Expr::Mul(_) = expr.as_ref() else {
        return None;
    };
    let mut constants = Vec::new();
    let mut terms = Vec::new();
    for e in expr.product_factors() {
        if rational(e) {
            if e.free_symbols().iter().any(|name| name != var) {
                return None;
            }
            terms.push(e.clone());
        } else if e.free_symbols().is_empty() && !mixed(e) {
            constants.push(e.clone());
        } else {
            return None;
        }
    }
    if negated {
        terms.push(Expr::int(-1));
    }
    let product = |items: Vec<Expr>| match items.as_slice() {
        [] => None,
        [e] => Some(e.clone()),
        _ => Some(Expr::mul(items)),
    };
    let part = product(terms)?;
    part.free_symbols()
        .contains(var)
        .then_some((product(constants)?, part))
}

/// A negative multiplicity means the factor must be nonzero. Once an
/// inverse has excluded zero, a second inversion cannot bring it back.
/// Reciprocation preserves sign, so only parity matters for such factors.
/// A zeroth power has positive sign but still excludes a zero base.
fn compose(mult: i32, exponent: i64) -> Option<i32> {
    let k = i32::try_from(exponent).ok()?;
    if k.unsigned_abs() > 8 {
        return None;
    }
    if mult < 0 || k <= 0 {
        return Some(if mult % 2 == 0 || k % 2 == 0 { -2 } else { -1 });
    }
    let n = mult.checked_mul(k)?;
    // The public Root type records multiplicity as u8.
    (n <= i32::from(u8::MAX)).then_some(n)
}

pub(crate) fn visit(
    expr: &Expr,
    integer: fn(&Expr) -> Option<i64>,
    mut factor: impl FnMut(&MultiPoly, i32) -> Option<()>,
) -> Option<()> {
    visit_atoms(expr, integer, |e, m| {
        factor(&MultiPoly::from_expr(e).ok()??, m)
    })
}

/// Visit each factor before interpreting the atom. The verifier can thus
/// apply the same pole and parity rules to products of logarithmic constants.
pub(crate) fn visit_atoms(
    expr: &Expr,
    integer: fn(&Expr) -> Option<i64>,
    mut factor: impl FnMut(&Expr, i32) -> Option<()>,
) -> Option<()> {
    fn walk(
        expr: &Expr,
        mult: i32,
        integer: fn(&Expr) -> Option<i64>,
        factor: &mut impl FnMut(&Expr, i32) -> Option<()>,
    ) -> Option<()> {
        match expr {
            Expr::Mul(items) => {
                for item in items {
                    walk(item, mult, integer, factor)?;
                }
                Some(())
            }
            Expr::Pow(base, exp) => walk(base, compose(mult, integer(exp)?)?, integer, factor),
            other => factor(other, mult),
        }
    }
    walk(expr, 1, integer, &mut factor)
}

#[derive(Default)]
pub(crate) struct QuadraticFactors {
    pub(crate) numerator: Vec<(BiPoly<4>, u32)>,
    pub(crate) denominator: Vec<(BiPoly<4>, u32)>,
}

pub(crate) fn quadratic_factors(
    expr: &Expr,
    x: &SymbolId,
    param: &SymbolId,
    integer: fn(&Expr) -> Option<i64>,
) -> Option<QuadraticFactors> {
    let mut result = QuadraticFactors::default();
    visit(expr, integer, |p, mult| {
        if p.degree_in(x) > 2 {
            return None;
        }
        let dest = if mult > 0 {
            &mut result.numerator
        } else {
            &mut result.denominator
        };
        dest.push((BiPoly::from_multi(p, x, param)?, mult.unsigned_abs()));
        Some(())
    })?;
    if result.denominator.is_empty() && matches!(result.numerator.as_slice(), [] | [(_, 1)]) {
        return None; // Use the ordinary polynomial representation.
    }
    Some(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn composed_power_preserves_exclusions_parity_and_root_order() {
        // Independent direct sign evaluation on {-1, 0, 1}.
        fn eval(s: i32, k: i32) -> Option<i32> {
            if s == 0 && k <= 0 {
                return None;
            }
            Some(if k == 0 || s == -1 && k % 2 == 0 {
                1
            } else {
                s
            })
        }
        for outer in -8..=8 {
            for inner in -8..=8 {
                let Some(m) = compose(1, outer.into()).and_then(|n| compose(n, inner.into()))
                else {
                    unreachable!()
                };
                for x in -1..=1 {
                    assert_eq!(eval(x, m), eval(x, inner).and_then(|v| eval(v, outer)));
                }
                if inner > 0 && outer > 0 {
                    assert_eq!(m, inner * outer);
                }
            }
        }
    }
}
