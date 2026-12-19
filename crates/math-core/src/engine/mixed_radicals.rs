//! Rationalize fractions in a single pure radical field by solving D q = N.

use super::kernels::KernelOutcome;
use super::poly_extract::rat_expr;
use crate::ast::{Answer, Expr, FuncKind, Obligation};
use crate::num::Rat;
use crate::num::radical::{self, Element, ORDER};
use crate::num::radical_sum::{Sum, UNIT, fraction};

pub(super) fn simplify(input: &Expr) -> Option<KernelOutcome> {
    if input.node_count() > 96 {
        return None;
    }
    if matches!(input, Expr::Mul(_))
        && has_fractional_power(input)
        && let Some(out) = fractional_product(input)
    {
        return Some(out);
    }
    let prime = radical::generator(input)?;
    let (a, b) = radical::fraction(input, prime, 0)?;
    if b.0[1..].iter().all(Rat::is_zero) {
        return None;
    }
    let result = divide(&a, &b, prime)?;
    let after = crate::canon::canon(&render(&result, prime, false)?).ok()?;
    let scalar = result.0[1..].iter().all(Rat::is_zero);
    let mid = if scalar {
        // Expand each side of the fraction before cancelling its common radical factor.
        Expr::mul(vec![
            render(&a, prime, false)?,
            Expr::pow(render(&b, prime, false)?, Expr::int(-1)),
        ])
    } else {
        render(&result, prime, true)?
    };
    let mut out = super::kernels::outcome(
        after.clone(),
        Obligation::ExprIdentity,
        Some(Answer::Expr(after.clone())),
        vec![],
    );
    out.step.rule = Some(if scalar {
        "rational_cancel_gcd"
    } else {
        "arith_combine_like_radicals"
    });
    // Each adjacent pair must fit the exact cross-product certificate.
    if input.node_count().max(after.node_count()) + mid.node_count() <= 256
        && !crate::verify::is_no_op(input, &mid)
        && !crate::verify::is_no_op(&mid, &after)
    {
        out.extra_steps.push((None, out.step.clone()));
        out.step.after = mid;
    }
    out.step.rule = Some(if scalar {
        "arith_combine_like_radicals"
    } else {
        "arith_simplify_radicals"
    });
    Some(out)
}

fn has_fractional_power(expr: &Expr) -> bool {
    match expr {
        Expr::Pow(base, exp) => {
            matches!(&**exp, Expr::Rat(_))
                || matches!(&**exp, Expr::Mul(_))
                || has_fractional_power(base)
        }
        Expr::Add(items) | Expr::Mul(items) => items.iter().any(has_fractional_power),
        _ => false,
    }
}

fn expand_product(input: &Expr, num: &Sum, den: &Sum) -> Option<Expr> {
    Some(if *den == Sum::scalar(Rat::one()) {
        let Expr::Mul(factors) = input else {
            return None;
        };
        let mut expanded = factors.clone();
        let factor = expanded
            .iter_mut()
            .find(|f| matches!(f, Expr::Pow(base, _) if matches!(&**base, Expr::Add(_))))?;
        let (root, divisor) = fraction(factor, |_| true)?;
        if divisor != Sum::scalar(Rat::one()) {
            return None;
        }
        *factor = radical_sum(&root)?;
        Expr::mul(expanded)
    } else {
        Expr::mul(vec![
            radical_sum(num)?,
            Expr::pow(radical_sum(den)?, Expr::int(-1)),
        ])
    })
}

fn fractional_product(input: &Expr) -> Option<KernelOutcome> {
    // Search only proposes a quotient; the checker must separately bound every divisor.
    let (mut num, mut den) = fraction(input, |_| true)?;
    let mid = expand_product(input, &num, &den)?;
    if den.0.len() == 2 && den.0.contains_key(&UNIT) {
        let mut conjugate = den.clone();
        for (key, c) in &mut conjugate.0 {
            if *key != UNIT {
                *c = c.neg_val();
            }
        }
        let product = den.mul(&conjugate)?;
        if product.0.len() == 1 && product.0.contains_key(&UNIT) {
            den = product;
            num = num.mul(&conjugate)?;
        }
    }
    let (key, coeff) = den.0.first_key_value()?;
    let after = if den.0.len() == 1 && *key == UNIT {
        radical_sum(&num.mul(&Sum::scalar(coeff.checked_recip().ok()?))?)?
    } else {
        let ratio = num.0.get(key)?.checked_div(coeff).ok()?;
        if den.mul(&Sum::scalar(ratio.clone()))? != num {
            return None;
        }
        rat_expr(&ratio)
    };
    let after = crate::canon::canon(&after).ok()?;
    if after.node_count() >= input.node_count() {
        return None;
    }
    let mut out = super::kernels::outcome(
        after.clone(),
        Obligation::ExprIdentity,
        Some(Answer::Expr(after)),
        vec![],
    );
    out.step.rule = Some("arith_combine_like_radicals");
    if !crate::verify::is_no_op(input, &mid) && !crate::verify::is_no_op(&mid, &out.step.after) {
        out.extra_steps.push((None, out.step.clone()));
        out.step.after = mid;
        out.step.rule = Some("arith_simplify_radicals");
    }
    Some(out)
}

fn radical_sum(value: &Sum) -> Option<Expr> {
    let mut terms = Vec::new();
    for (key, c) in &value.0 {
        let degree = if key.iter().all(|k| k % 6 == 0) { 2 } else { 3 };
        let mut n = 1i64;
        for (power, prime) in key.iter().zip(crate::num::radical_sum::PRIMES) {
            let unit = 12 / degree;
            if power % unit != 0 {
                return None;
            }
            n = n.checked_mul(prime.checked_pow(u32::from(power / unit))?)?;
        }
        let mut term = rat_expr(c);
        if n != 1 {
            let root = if degree == 2 {
                Expr::func(FuncKind::Sqrt, vec![Expr::int(n)])
            } else {
                Expr::func(FuncKind::Root, vec![Expr::int(3), Expr::int(n)])
            };
            term = Expr::mul(vec![term, root]);
        }
        terms.push(term);
    }
    crate::canon::canon(&Expr::add(terms)).ok()
}

fn divide(a: &Element, b: &Element, p: i64) -> Option<Element> {
    let mut rows: Vec<_> = a.0.iter().map(|r| vec![r.clone()]).collect();
    for j in 0..ORDER {
        let col = b.mul(&Element::power(j), p)?;
        for (row, r) in rows.iter_mut().zip(col.0) {
            row.push(r);
        }
    }
    for i in 0..ORDER {
        let k = (i..ORDER).find(|&j| !rows[j][i + 1].is_zero())?;
        rows.swap(i, k);
        let pivot = rows[i][i + 1].clone();
        for x in &mut rows[i] {
            *x = x.checked_div(&pivot).ok()?;
        }
        let source = rows[i].clone();
        for (j, row) in rows.iter_mut().enumerate() {
            if i == j {
                continue;
            }
            let factor = row[i + 1].clone();
            for (v, w) in row.iter_mut().zip(&source) {
                *v = v.checked_sub(&w.checked_mul(&factor).ok()?).ok()?;
            }
        }
    }
    Some(Element(std::array::from_fn(|i| rows[i][0].clone())))
}

fn render(value: &Element, p: i64, common: bool) -> Option<Expr> {
    let mut terms = vec![];
    for (i, r) in value.0.iter().enumerate().filter(|(_, c)| !c.is_zero()) {
        if i == 0 {
            terms.push(rat_expr(r));
            continue;
        }
        let d = (1..=ORDER)
            .rev()
            .find(|k| i.is_multiple_of(*k) && ORDER.is_multiple_of(*k))?;
        let degree = Expr::int((ORDER / d) as i64);
        let root = if common {
            Expr::pow(
                Expr::func(FuncKind::Root, vec![Expr::int(12), Expr::int(p)]),
                Expr::int(i as i64),
            )
        } else {
            let v = Expr::int(p.checked_pow(u32::try_from(i / d).ok()?)?);
            if degree == Expr::int(2) {
                Expr::func(FuncKind::Sqrt, vec![v])
            } else {
                Expr::func(FuncKind::Root, vec![degree, v])
            }
        };
        terms.push(if r.is_one() {
            root
        } else {
            Expr::mul(vec![rat_expr(r), root])
        });
    }
    Some(match terms.as_slice() {
        [] => Expr::int(0),
        [x] => x.clone(),
        _ => Expr::add(terms),
    })
}
