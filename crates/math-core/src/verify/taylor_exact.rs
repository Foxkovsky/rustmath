//! Exact Taylor certificates via differential identities in the truncated polynomial ring.
use super::m4_support::{int_value, rat_value};
use crate::ast::{CalcKind, Expr, FuncKind, Step, StepDetail, SymbolId};
use crate::num::Rat;
use crate::poly::{multivar::MultiPoly, unipoly::UniPoly};

pub(super) fn certificate(
    f: &Expr,
    v: &SymbolId,
    x0: &Expr,
    n: usize,
    step: &Step,
) -> Option<bool> {
    let center = rat_value(x0)?;
    let coefficients = if let Expr::Pow(base, exponent) = f
        && let Expr::Symbol(a) = exponent.as_ref()
        && a != v
        && base.free_symbols().contains(v)
    {
        let b = UniPoly::from_expr(base, v).ok()??;
        if b.degree() != Some(1)
            || !b
                .coeff(1)
                .checked_mul(&center)
                .ok()?
                .checked_add(&b.coeff(0))
                .ok()?
                .is_one()
        {
            return Some(false);
        }
        binomial(a, &b.coeff(1), n)?
    } else {
        if !center.is_zero() {
            return None;
        }
        let jet = expand(f, v, n)?;
        (0..=n).map(|k| MultiPoly::constant(jet.coeff(k))).collect()
    };
    Some(check_claim(step, f, v, center, &coefficients).unwrap_or(false))
}

fn check_claim(
    step: &Step,
    f: &Expr,
    v: &SymbolId,
    center: Rat,
    expected: &[MultiPoly],
) -> Option<bool> {
    let p = polynomial(&step.after)?;
    if p.degree_in(v) as usize >= expected.len() {
        return Some(false);
    }
    let shift = MultiPoly::var(v.clone())
        .checked_add(&MultiPoly::constant(center))
        .ok()?;
    let terms = p.substitute_var(v, &shift).ok()?.coeffs_in(v);
    if !expected
        .iter()
        .enumerate()
        .all(|(k, c)| terms.get(&(k as u32)).map_or(c.is_zero(), |a| a == c))
    {
        return Some(false);
    }
    if let Some(StepDetail::Calculations(rows)) = &step.detail {
        for (index, row) in rows
            .iter()
            .filter(|row| row.kind == CalcKind::Deriv)
            .enumerate()
        {
            let order = u8::try_from(index + 1).ok()?;
            if row.formula != Some(Expr::deriv(f.clone(), Some(v.clone()), order))
                || row.var.as_ref() != Some(v)
            {
                return Some(false);
            }
        }
        let mut count = 0usize;
        for row in rows.iter().filter(|row| row.kind == CalcKind::ExprChain) {
            if row.lhs != Some(Expr::sym(&format!("c_{count}")))
                || polynomial(row.chain.last()?)? != *expected.get(count)?
            {
                return Some(false);
            }
            count += 1;
        }
        if count != expected.len() {
            return Some(false);
        }
    }
    Some(true)
}

// In (1+b t)P' = a b P the constant term P(0)=1 fixes every coefficient.
fn binomial(a: &SymbolId, b: &Rat, n: usize) -> Option<Vec<MultiPoly>> {
    let mut out = vec![MultiPoly::one()];
    for k in 0..n {
        let prev = out.last()?;
        let product = prev.checked_mul(&MultiPoly::var(a.clone())).ok()?;
        let k = Rat::from_i64(i64::try_from(k).ok()?);
        let residual = product.checked_sub(&prev.checked_scale(&k).ok()?).ok()?;
        out.push(
            residual
                .checked_scale(&b.checked_div(&k.checked_add(&Rat::one()).ok()?).ok()?)
                .ok()?,
        );
    }
    Some(out)
}

fn expand(f: &Expr, v: &SymbolId, n: usize) -> Option<UniPoly> {
    let truncate =
        |p: UniPoly| UniPoly::from_coeffs(p.coeffs().iter().take(n + 1).cloned().collect()).ok();
    match f {
        Expr::Add(xs) => xs.iter().try_fold(UniPoly::zero(), |sum, x| {
            sum.checked_add(&expand(x, v, n)?).ok()
        }),
        Expr::Mul(xs) => xs.iter().try_fold(UniPoly::one(), |product, x| {
            truncate(product.checked_mul(&expand(x, v, n)?).ok()?)
        }),
        Expr::Pow(base, exp) if int_value(exp) == Some(-1) => {
            quotient(&UniPoly::one(), &expand(base, v, n)?, n)
        }
        Expr::Func(kind, args)
            if args.len() == 1 && matches!(kind, FuncKind::Sqrt | FuncKind::Ln) =>
        {
            let inner = expand(&args[0], v, n)?;
            if *kind == FuncKind::Sqrt {
                return sqrt(&inner, n);
            }
            if !inner.coeff(0).is_one() {
                return None;
            }
            // (log u)' = u'/u with log u(0)=0.
            let d = quotient(&inner.derivative().ok()?, &inner, n.saturating_sub(1))?;
            let mut out = vec![Rat::zero()];
            for k in 1..=n {
                out.push(
                    d.coeff(k - 1)
                        .checked_div(&Rat::from_i64(i64::try_from(k).ok()?))
                        .ok()?,
                );
            }
            UniPoly::from_coeffs(out).ok()
        }
        _ => truncate(UniPoly::from_expr(f, v).ok()??),
    }
}

// Solve denominator * Q = numerator in ascending degree.
fn quotient(num: &UniPoly, den: &UniPoly, n: usize) -> Option<UniPoly> {
    let mut out: Vec<Rat> = Vec::new();
    for k in 0..=n {
        let mut r = num.coeff(k);
        for (i, c) in out.iter().enumerate() {
            r = r
                .checked_sub(&c.checked_mul(&den.coeff(k - i)).ok()?)
                .ok()?;
        }
        out.push(r.checked_div(&den.coeff(0)).ok()?);
    }
    UniPoly::from_coeffs(out).ok()
}

fn sqrt(inner: &UniPoly, n: usize) -> Option<UniPoly> {
    let first = inner.coeff(0).checked_exact_sqrt().ok()??;
    if !first.is_positive() {
        return None;
    }
    let twice = first.checked_add(&first).ok()?;
    let mut out = vec![first];
    for k in 1..=n {
        let mut r = inner.coeff(k);
        for j in 1..k {
            r = r.checked_sub(&out[j].checked_mul(&out[k - j]).ok()?).ok()?;
        }
        out.push(r.checked_div(&twice).ok()?);
    }
    UniPoly::from_coeffs(out).ok()
}

// Bound the syntactic total degree before asking the sparse polynomial parser to expand products.
fn polynomial(expr: &Expr) -> Option<MultiPoly> {
    if degree_budget(expr)? > 16 {
        return None;
    }
    MultiPoly::from_expr(expr).ok()?
}

fn degree_budget(expr: &Expr) -> Option<usize> {
    match expr {
        Expr::Symbol(_) => Some(1),
        Expr::Int(_) | Expr::Rat(_) => Some(0),
        Expr::Add(xs) => xs
            .iter()
            .try_fold(0usize, |d, x| Some(d.max(degree_budget(x)?))),
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(0usize, |d, x| d.checked_add(degree_budget(x)?)),
        Expr::Pow(base, exp) => {
            let exponent = int_value(exp)?;
            if !(1..=16).contains(&exponent) {
                return None;
            }
            degree_budget(base)?.checked_mul(usize::try_from(exponent).ok()?)
        }
        _ => None,
    }
}
