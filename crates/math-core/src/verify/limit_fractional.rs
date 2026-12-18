//! Verify positive scaling of a real root and signed divergence independently.
use super::calc_support::LimitParts;
use super::odd_substitution::defined_polynomial;
use crate::ast::{BaseSet, DivergenceKind, Domain, Expr, FuncKind, SymbolId};

struct Quotient<'a> {
    p: Expr,
    q: &'a Expr,
    kind: FuncKind,
    n: i64,
    m: i64,
    d: i64,
    negative: bool,
}

// A canonical product can have the reciprocal anywhere among its factors.
fn split_radical(e: &Expr) -> Option<(Expr, &Expr)> {
    let Expr::Mul(items) = e else { return None };
    let mut numerator = Vec::new();
    let mut denominator = None;
    for item in items {
        if let Expr::Pow(base, inverse) = item
            && **inverse == Expr::int(-1)
        {
            if denominator.replace(base.as_ref()).is_some() {
                return None;
            }
        } else {
            numerator.push(item.clone());
        }
    }
    let p = match numerator.len() {
        0 => return None,
        1 => numerator.pop()?,
        _ => Expr::mul(numerator),
    };
    Some((p, denominator?))
}

fn quotient<'a>(e: &'a Expr, v: &SymbolId, at: &Expr, domain: &Domain) -> Option<Quotient<'a>> {
    if domain.base_set != BaseSet::Real || !(at.is_neg_infinity() || at.is_pos_infinity()) {
        return None;
    }
    if e.node_count() > crate::ast::MAX_EXPR_NODES || e.depth() > crate::ast::MAX_EXPR_DEPTH {
        return None;
    }
    let (p, root) = split_radical(e)?;
    let Expr::Func(kind, args) = root else {
        return None;
    };
    let (n, q) = match (*kind, args.as_slice()) {
        (FuncKind::Sqrt, [q]) => (2, q),
        (FuncKind::Root, [Expr::Int(index), q]) => (index.to_i64()?, q),
        _ => return None,
    };
    if !(2..=12).contains(&n) {
        return None;
    }
    let leading = |expr: &Expr| {
        let poly = defined_polynomial(expr, v, true)?;
        let degree = i64::try_from(poly.degree()?).ok()?;
        let reversed = at.is_neg_infinity() && degree % 2 == 1;
        Some((degree, poly.leading_coeff()?.is_negative() ^ reversed))
    };
    let (m, neg_p) = leading(&p)?;
    let (d, neg_q) = leading(q)?;
    if (neg_q && n % 2 == 0) || m == 0 || d == 0 {
        return None;
    }
    Some(Quotient {
        p,
        q,
        kind: *kind,
        n,
        m,
        d,
        negative: neg_p ^ neg_q,
    })
}

pub(super) fn diverges(
    parts: &LimitParts,
    kind: DivergenceKind,
    after: &Expr,
    domain: &Domain,
) -> bool {
    let Some(f) = quotient(&parts.body, &parts.var, &parts.point, domain) else {
        return false;
    };
    f.m * f.n > f.d
        && if f.negative {
            kind == DivergenceKind::NegInfinity && after.is_neg_infinity()
        } else {
            kind == DivergenceKind::PosInfinity && after.is_pos_infinity()
        }
}

// For t = ±x > 0, scaling q by t^(-d) contributes t^(-d/n) under
// the root. The remaining outside power must balance both scalings.
pub(super) fn rewrite(
    before: &Expr,
    after: &Expr,
    var: &SymbolId,
    point: &Expr,
    domain: &Domain,
) -> bool {
    let Some(f) = quotient(before, var, point, domain) else {
        return false;
    };
    let x = Expr::Symbol(var.clone());
    let t = if point.is_neg_infinity() {
        Expr::mul(vec![Expr::int(-1), x])
    } else {
        x
    };
    let scaled = if f.m * f.n == f.d {
        after
    } else {
        let Expr::Mul(items) = after else {
            return false;
        };
        let [power, rest] = items.as_slice() else {
            return false;
        };
        if *power != Expr::pow(t.clone(), Expr::rat(f.m * f.n - f.d, f.n)) {
            return false;
        }
        rest
    };
    let Expr::Mul(items) = scaled else {
        return false;
    };
    let [numer, Expr::Pow(root, inv)] = items.as_slice() else {
        return false;
    };
    let Expr::Func(kind, args) = root.as_ref() else {
        return false;
    };
    let rad = match (*kind, args.as_slice()) {
        (FuncKind::Sqrt, [r]) => r,
        (FuncKind::Root, [k, r]) if *k == Expr::int(f.n) => r,
        _ => return false,
    };
    let matches = |expr: &Expr, original: &Expr, degree: i64| {
        matches!(expr,Expr::Mul(items) if matches!(items.as_slice(),[term,scale]
            if term==original && *scale==Expr::pow(t.clone(),Expr::int(-degree))))
    };
    *kind == f.kind && **inv == Expr::int(-1) && matches(numer, &f.p, f.m) && matches(rad, f.q, f.d)
}
