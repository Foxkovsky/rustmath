//! Compare product-rule terms without multiplying all their denominators together.
use crate::ast::Expr;

pub(super) fn equivalent(a: &Expr, b: &Expr) -> bool {
    let (Some(left), Some(mut right)) = (terms(a), terms(b)) else {
        return false;
    };
    if left.len() != right.len() {
        return false;
    }
    for term in left {
        let Some(i) = right
            .iter()
            .position(|v| &term == v || super::trig_equiv::equivalent(&term, v))
        else {
            return false;
        };
        right.swap_remove(i);
    }
    true
}

pub(super) fn fold_integers(factors: &mut Vec<Expr>) {
    let Some(c) = factors
        .iter()
        .filter_map(|f| match f {
            Expr::Int(n) => Some(n.to_i64()),
            _ => None,
        })
        .try_fold(1i64, |a, b| a.checked_mul(b?))
    else {
        return;
    };
    factors.retain(|f| !matches!(f, Expr::Int(_)));
    if c != 1 || factors.is_empty() {
        factors.push(Expr::int(c));
    }
    factors.sort();
}

fn terms(expr: &Expr) -> Option<Vec<Expr>> {
    let Expr::Add(items) = expr else { return None };
    let mut terms = Vec::new();
    for item in items {
        if let Expr::Mul(factors) = item
            && let Some((i, Expr::Add(sum))) = factors
                .iter()
                .enumerate()
                .find(|(_, f)| matches!(f, Expr::Add(_)))
        {
            if terms.len() + sum.len() > 6 || sum.is_empty() {
                return None;
            }
            for value in sum {
                let mut product = factors.clone();
                product[i] = value.clone();
                terms.push(Expr::mul(product));
            }
        } else {
            terms.push(item.clone());
        }
        if terms.len() > 6 {
            return None;
        }
    }
    Some(terms)
}

/// Distributes `(c_1 * ... * c_k)^exp -> c_1^exp * ... * c_k^exp` when every `c_i` is a
/// strictly positive constant (`e`, `pi`, or positive rational) and `exp` is symbolic.
pub(super) fn split_pos_const_product_pow(base: &Expr, exp: &Expr) -> Option<Vec<Expr>> {
    if exp.free_symbols().is_empty() {
        return None;
    }
    let Expr::Mul(factors) = base else {
        return None;
    };
    if factors.len() < 2 {
        return None;
    }
    let all_pos = factors.iter().all(|f| {
        matches!(
            f,
            Expr::Const(crate::ast::MathConst::E | crate::ast::MathConst::Pi)
        ) || super::exact_eval::constant_rational(f).is_some_and(|r| r.is_positive())
    });
    all_pos.then(|| {
        factors
            .iter()
            .map(|f| Expr::pow(f.clone(), exp.clone()))
            .collect()
    })
}

/// Rewrites `root(d, e^u)` (`d >= 2` integer) into `[1/d, u]` factors for `e^(u/d)`.
pub(super) fn root_of_exp_factors(deg: &Expr, radicand: &Expr) -> Option<Vec<Expr>> {
    let d = super::exact_eval::constant_rational(deg)
        .filter(|r| r.is_integer())
        .and_then(|r| r.numer().to_i64())
        .filter(|&d| d >= 2)?;
    let Expr::Pow(base, exp) = radicand else {
        return None;
    };
    matches!(base.as_ref(), Expr::Const(crate::ast::MathConst::E))
        .then(|| vec![Expr::rat(1, d), exp.as_ref().clone()])
}

/// Simplifies `sqrt(r)` for any non-negative exact rational `r` via `QuadSurd`.
pub(super) fn eval_const_sqrt(arg: &Expr) -> Option<Expr> {
    let r = super::exact_eval::constant_rational(arg)?;
    if r.is_negative() {
        return None;
    }
    crate::canon::surd::QuadSurd::from_sqrt_rat(&r)
        .ok()
        .map(|s| s.to_expr())
}

/// Simplifies `e^(ln(u)) -> u` when `u` is a provably positive real constant.
pub(super) fn eval_exp_ln(base: &Expr, exp: &Expr) -> Option<Expr> {
    if !matches!(base, Expr::Const(crate::ast::MathConst::E)) {
        return None;
    }
    let Expr::Func(crate::ast::FuncKind::Ln, args) = exp else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    (arg.free_symbols().is_empty()
        && super::m4_support::sign_of(arg) == Some(core::cmp::Ordering::Greater))
    .then(|| arg.clone())
}

/// Evaluates `atan` at exact standard arguments `0, ±1, ±sqrt(3), ±1/sqrt(3)`.
pub(super) fn eval_exact_atan(arg: &Expr) -> Option<Expr> {
    use crate::ast::{FuncKind, MathConst};
    if !arg.free_symbols().is_empty() {
        return None;
    }
    let pi = Expr::constant(MathConst::Pi);
    let sqrt3 = Expr::func(FuncKind::Sqrt, vec![Expr::int(3)]);
    let inv_sqrt3 = Expr::pow(sqrt3.clone(), Expr::int(-1));
    let table: [(Expr, Expr); 7] = [
        (Expr::int(0), Expr::int(0)),
        (Expr::int(1), Expr::mul(vec![Expr::rat(1, 4), pi.clone()])),
        (Expr::int(-1), Expr::mul(vec![Expr::rat(-1, 4), pi.clone()])),
        (sqrt3.clone(), Expr::mul(vec![Expr::rat(1, 3), pi.clone()])),
        (
            Expr::mul(vec![Expr::int(-1), sqrt3]),
            Expr::mul(vec![Expr::rat(-1, 3), pi.clone()]),
        ),
        (
            inv_sqrt3.clone(),
            Expr::mul(vec![Expr::rat(1, 6), pi.clone()]),
        ),
        (
            Expr::mul(vec![Expr::int(-1), inv_sqrt3]),
            Expr::mul(vec![Expr::rat(-1, 6), pi]),
        ),
    ];
    for (cand, out) in table {
        if super::trig_equiv::equivalent(arg, &cand) {
            return Some(out);
        }
    }
    None
}

/// Rewrites `ln(1) -> 0`, `ln(e) -> 1`, and `ln(n) -> k * ln(p)` for small prime powers.
pub(super) fn ln_small_int_power(arg: &Expr) -> Option<Expr> {
    if matches!(arg, Expr::Const(crate::ast::MathConst::E)) {
        return Some(Expr::int(1));
    }
    let r = super::exact_eval::constant_rational(arg)?;
    if !r.is_integer() || !r.is_positive() {
        return None;
    }
    let n = r.numer().to_i64()?;
    if n == 1 {
        return Some(Expr::int(0));
    }
    if !(4..=1024).contains(&n) {
        return None;
    }
    for p in [2i64, 3, 5, 7, 11, 13] {
        let (mut cur, mut k) = (n, 0i64);
        while cur % p == 0 {
            cur /= p;
            k += 1;
        }
        if cur == 1 && k >= 2 {
            return Some(Expr::mul(vec![Expr::int(k), Expr::ln(Expr::int(p))]));
        }
    }
    None
}
