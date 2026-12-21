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
        Expr::Mul(xs) => expand_mul(xs, v, n),
        Expr::Pow(base, exp) => expand_pow(base, exp, v, n),
        Expr::Func(kind, args) if args.len() == 1 => expand_func(*kind, &args[0], v, n),
        Expr::Integral {
            body,
            var: Some(t),
            bounds: Some((lo, hi)),
        } => expand_integral(body, t, lo, hi, v, n),
        _ => truncate(UniPoly::from_expr(f, v).ok()??),
    }
}

fn expand_mul(xs: &[Expr], v: &SymbolId, n: usize) -> Option<UniPoly> {
    if let Some(p) = expand_half_sqrt_integral(xs, v, n) {
        return Some(p);
    }
    let mut pole_order: usize = 0;
    let mut rest = Vec::with_capacity(xs.len());
    for item in xs {
        if let Expr::Pow(b, e) = item
            && b.as_ref() == &Expr::Symbol(v.clone())
            && let Some(k) = int_value(e).filter(|&k| (-4..0).contains(&k))
        {
            pole_order = pole_order.checked_add(usize::try_from(-k).ok()?)?;
        } else {
            rest.push(item.clone());
        }
    }
    if pole_order > 0 && pole_order <= 4 && !rest.is_empty() {
        let num_expr = if rest.len() == 1 {
            rest.remove(0)
        } else {
            Expr::mul(rest)
        };
        let num = expand(&num_expr, v, n + pole_order)?;
        if (0..pole_order).all(|i| num.coeff(i).is_zero()) {
            let coeffs = (0..=n).map(|k| num.coeff(k + pole_order)).collect();
            return UniPoly::from_coeffs(coeffs).ok();
        }
        return None;
    }
    xs.iter().try_fold(UniPoly::one(), |product, x| {
        let p = product.checked_mul(&expand(x, v, n)?).ok()?;
        UniPoly::from_coeffs(p.coeffs().iter().take(n + 1).cloned().collect()).ok()
    })
}

fn flatten_mul_slice<'a>(items: &'a [Expr], out: &mut Vec<&'a Expr>) {
    for item in items {
        match item {
            Expr::Mul(xs) => flatten_mul_slice(xs, out),
            other => out.push(other),
        }
    }
}

fn inv_sqrt_scale(expr: &Expr, v: &SymbolId) -> Option<Rat> {
    let neg_half = Rat::new(crate::num::Int::from_i64(-1), crate::num::Int::from_i64(2)).ok();
    match expr {
        Expr::Pow(b, e) if b.as_ref() == &Expr::Symbol(v.clone()) && rat_value(e) == neg_half => {
            Some(Rat::one())
        }
        Expr::Pow(b, e) if int_value(e) == Some(-1) => match b.as_ref() {
            Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && a[0] == Expr::Symbol(v.clone()) => {
                Some(Rat::one())
            }
            Expr::Mul(xs) => {
                let mut flat = Vec::new();
                flatten_mul_slice(xs, &mut flat);
                let (mut c, mut saw) = (Rat::one(), false);
                for x in flat {
                    if let Some(r) = rat_value(x) {
                        c = c.checked_mul(&r).ok()?;
                    } else if matches!(x, Expr::Func(FuncKind::Sqrt, a) if a.len() == 1 && a[0] == Expr::Symbol(v.clone()))
                        && !saw
                    {
                        saw = true;
                    } else {
                        return None;
                    }
                }
                saw.then(|| c.checked_recip().ok()).flatten()
            }
            _ => None,
        },
        _ => None,
    }
}

fn expand_half_sqrt_integral(xs: &[Expr], v: &SymbolId, n: usize) -> Option<UniPoly> {
    let mut flat = Vec::new();
    flatten_mul_slice(xs, &mut flat);
    let mut scale = Rat::one();
    let mut saw_inv = false;
    let mut integral: Option<(&Expr, &SymbolId)> = None;
    for x in flat {
        if let Some(r) = rat_value(x) {
            scale = scale.checked_mul(&r).ok()?;
        } else if let Some(s) = (!saw_inv).then(|| inv_sqrt_scale(x, v)).flatten() {
            scale = scale.checked_mul(&s).ok()?;
            saw_inv = true;
        } else if let Expr::Integral {
            body,
            var: Some(t),
            bounds: Some((lo, hi)),
        } = x
            && lo.as_ref() == &Expr::int(0)
            && hi.as_ref() == &Expr::Symbol(v.clone())
            && integral.is_none()
        {
            integral = Some((body.as_ref(), t));
        } else {
            return None;
        }
    }
    let (body, t) = saw_inv.then_some(integral).flatten()?;
    let Expr::Mul(items) = body else {
        return None;
    };
    let mut b_flat = Vec::new();
    flatten_mul_slice(items, &mut b_flat);
    let (mut b_rest, mut saw_t) = (Vec::new(), false);
    for bi in b_flat {
        if let Some(s) = (!saw_t).then(|| inv_sqrt_scale(bi, t)).flatten() {
            scale = scale.checked_mul(&s).ok()?;
            saw_t = true;
        } else {
            b_rest.push(bi.clone());
        }
    }
    if !saw_t || b_rest.is_empty() {
        return None;
    }
    let f_expr = if b_rest.len() == 1 {
        b_rest.remove(0)
    } else {
        Expr::mul(b_rest)
    };
    let jet = expand(&f_expr, t, n)?;
    let two_c = scale.checked_mul(&Rat::from_i64(2)).ok()?;
    let out: Vec<Rat> = (0..=n)
        .map(|k| {
            let denom = Rat::from_i64(2 * i64::try_from(k).ok()? + 1);
            jet.coeff(k)
                .checked_mul(&two_c)
                .and_then(|val| val.checked_div(&denom))
                .ok()
        })
        .collect::<Option<_>>()?;
    UniPoly::from_coeffs(out).ok()
}

fn expand_pow(base: &Expr, exp: &Expr, v: &SymbolId, n: usize) -> Option<UniPoly> {
    if matches!(base, Expr::Const(crate::ast::MathConst::E)) {
        let inner = expand(exp, v, n)?;
        return compose_jet(&exp_jet(n)?, &inner, n);
    }
    if int_value(exp) == Some(-1) {
        return quotient(&UniPoly::one(), &expand(base, v, n)?, n);
    }
    let r = rat_value(exp)?;
    let half = Rat::new(crate::num::Int::one(), crate::num::Int::from_i64(2)).ok()?;
    if r == half {
        return sqrt(&expand(base, v, n)?, n);
    }
    if r == half.neg_val() {
        return quotient(&UniPoly::one(), &sqrt(&expand(base, v, n)?, n)?, n);
    }
    if r.is_integer() && !r.is_negative() {
        let k = usize::try_from(r.numer().to_i64()?).ok()?;
        let b = expand(base, v, n)?;
        let mut acc = UniPoly::one();
        for _ in 0..k {
            let p = acc.checked_mul(&b).ok()?;
            acc = UniPoly::from_coeffs(p.coeffs().iter().take(n + 1).cloned().collect()).ok()?;
        }
        return Some(acc);
    }
    None
}

fn expand_func(kind: FuncKind, arg: &Expr, v: &SymbolId, n: usize) -> Option<UniPoly> {
    let inner = expand(arg, v, n)?;
    match kind {
        FuncKind::Sqrt => sqrt(&inner, n),
        FuncKind::Ln => {
            if !inner.coeff(0).is_one() {
                return None;
            }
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
        FuncKind::Sin => compose_jet(&sin_cos_jet(n, true)?, &inner, n),
        FuncKind::Cos => compose_jet(&sin_cos_jet(n, false)?, &inner, n),
        _ => None,
    }
}

fn expand_integral(
    body: &Expr,
    t: &SymbolId,
    lo: &Expr,
    hi: &Expr,
    v: &SymbolId,
    n: usize,
) -> Option<UniPoly> {
    if lo != &Expr::int(0) || hi != &Expr::Symbol(v.clone()) {
        return None;
    }
    if body.free_symbols().iter().any(|s| s != t) {
        return None;
    }
    if n == 0 {
        return Some(UniPoly::zero());
    }
    let inner = expand(body, t, n - 1)?;
    let mut out = vec![Rat::zero()];
    for k in 1..=n {
        out.push(
            inner
                .coeff(k - 1)
                .checked_div(&Rat::from_i64(i64::try_from(k).ok()?))
                .ok()?,
        );
    }
    UniPoly::from_coeffs(out).ok()
}

fn exp_jet(n: usize) -> Option<Vec<Rat>> {
    let mut fact = Rat::one();
    let mut out = Vec::with_capacity(n + 1);
    for k in 0..=n {
        if k > 0 {
            fact = fact
                .checked_mul(&Rat::from_i64(i64::try_from(k).ok()?))
                .ok()?;
        }
        out.push(fact.checked_recip().ok()?);
    }
    Some(out)
}

fn sin_cos_jet(n: usize, is_sin: bool) -> Option<Vec<Rat>> {
    let mut fact = Rat::one();
    let mut out = Vec::with_capacity(n + 1);
    for k in 0..=n {
        if k > 0 {
            fact = fact
                .checked_mul(&Rat::from_i64(i64::try_from(k).ok()?))
                .ok()?;
        }
        let active = if is_sin { k % 2 == 1 } else { k % 2 == 0 };
        if active {
            let mut c = fact.checked_recip().ok()?;
            if (is_sin && k % 4 == 3) || (!is_sin && k % 4 == 2) {
                c = c.neg_val();
            }
            out.push(c);
        } else {
            out.push(Rat::zero());
        }
    }
    Some(out)
}

fn compose_jet(outer: &[Rat], inner: &UniPoly, n: usize) -> Option<UniPoly> {
    if !inner.coeff(0).is_zero() {
        return None;
    }
    let trunc =
        |p: UniPoly| UniPoly::from_coeffs(p.coeffs().iter().take(n + 1).cloned().collect()).ok();
    let mut pow = UniPoly::one();
    let mut acc = UniPoly::zero();
    for c in outer.iter().take(n + 1) {
        if !c.is_zero() {
            acc = acc.checked_add(&pow.checked_scale(c).ok()?).ok()?;
        }
        pow = trunc(pow.checked_mul(inner).ok()?)?;
    }
    Some(acc)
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
            if matches!(base.as_ref(), Expr::Int(_) | Expr::Rat(_)) && int_value(exp) == Some(-1) {
                return Some(0);
            }
            let exponent = int_value(exp)?;
            if !(1..=16).contains(&exponent) {
                return None;
            }
            degree_budget(base)?.checked_mul(usize::try_from(exponent).ok()?)
        }
        _ => None,
    }
}
