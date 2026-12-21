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
    let mut coeff = crate::num::Rat::one();
    let mut non_rat = Vec::with_capacity(factors.len());
    for f in factors.drain(..) {
        if let Some(r) = super::exact_eval::constant_rational(&f)
            && let Ok(next) = coeff.checked_mul(&r)
        {
            coeff = next;
        } else {
            non_rat.push(f);
        }
    }
    cancel_pos_const_pairs(&mut non_rat, &mut coeff);
    if !coeff.is_one() || non_rat.is_empty() {
        non_rat.push(if coeff.is_integer() {
            Expr::Int(coeff.numer())
        } else {
            Expr::Rat(coeff)
        });
    }
    non_rat.sort();
    *factors = non_rat;
}

fn is_pos_const(e: &Expr) -> bool {
    matches!(
        e,
        Expr::Const(crate::ast::MathConst::Pi | crate::ast::MathConst::E)
    ) || (e.free_symbols().is_empty()
        && super::m4_support::sign_of(e) == Some(core::cmp::Ordering::Greater))
}

fn cancel_pos_const_pairs(factors: &mut Vec<Expr>, coeff: &mut crate::num::Rat) {
    // Cancel `u * u^(-1)` for provably positive constants (including `sqrt(pos_const)`).
    let mut i = 0;
    while i < factors.len() {
        let inv_target = match &factors[i] {
            Expr::Pow(b, e)
                if super::exact_eval::constant_rational(e)
                    == Some(crate::num::Rat::from_i64(-1))
                    && (is_pos_const(b)
                        || matches!(b.as_ref(), Expr::Func(crate::ast::FuncKind::Sqrt, a) if a.len() == 1 && is_pos_const(&a[0]))) =>
            {
                Some(b.as_ref().clone())
            }
            _ => None,
        };
        if let Some(target) = inv_target
            && let Some(j) = factors.iter().position(|x| x == &target)
            && j != i
        {
            let (hi, lo) = if i > j { (i, j) } else { (j, i) };
            factors.remove(hi);
            factors.remove(lo);
            i = 0;
            continue;
        }
        // Pair `u * sign(u) -> |u|` (unconditional real identity).
        if let Expr::Func(crate::ast::FuncKind::Sign, a) = &factors[i]
            && let [arg] = a.as_slice()
            && let Some(j) = factors.iter().position(|x| x == arg)
            && j != i
        {
            let abs_arg = Expr::func(crate::ast::FuncKind::Abs, vec![arg.clone()]);
            let (hi, lo) = if i > j { (i, j) } else { (j, i) };
            factors.remove(hi);
            factors.remove(lo);
            factors.push(abs_arg);
            i = 0;
            continue;
        }
        // Pair `sqrt(c) * sqrt(c) -> c` for positive constants.
        if let Expr::Func(crate::ast::FuncKind::Sqrt, a) = &factors[i]
            && let [rad] = a.as_slice()
            && is_pos_const(rad)
            && let Some(j) = factors.iter().skip(i + 1).position(|x| x == &factors[i])
        {
            let rad_clone = rad.clone();
            factors.remove(i + 1 + j);
            factors.remove(i);
            if let Some(r) = super::exact_eval::constant_rational(&rad_clone)
                && let Ok(next) = coeff.checked_mul(&r)
            {
                *coeff = next;
            } else {
                factors.push(rad_clone);
            }
            i = 0;
            continue;
        }
        i += 1;
    }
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

/// Simplifies `e^(ln(u)) -> u` and `sqrt(u)^(2k) -> u^k` for provably positive real constants.
pub(super) fn eval_exp_ln(base: &Expr, exp: &Expr) -> Option<Expr> {
    if let Expr::Func(crate::ast::FuncKind::Sqrt, args) = base
        && let [arg] = args.as_slice()
        && let Some(r) = super::exact_eval::constant_rational(exp).filter(|r| r.is_integer())
        && let Some(n) = r.numer().to_i64().filter(|&n| n != 0 && n % 2 == 0)
        && (matches!(
            arg,
            Expr::Const(crate::ast::MathConst::Pi | crate::ast::MathConst::E)
        ) || (arg.free_symbols().is_empty()
            && super::m4_support::sign_of(arg) == Some(core::cmp::Ordering::Greater)))
    {
        let k = n / 2;
        return Some(if k == 1 {
            arg.clone()
        } else {
            Expr::pow(arg.clone(), Expr::int(k))
        });
    }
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

/// Rewrites `ln(1) -> 0`, `ln(e) -> 1`, `ln(u^(2m+1)) -> (2m+1)*ln(u)`, and `ln(n) -> k * ln(p)`.
pub(super) fn ln_small_int_power(arg: &Expr) -> Option<Expr> {
    if matches!(arg, Expr::Const(crate::ast::MathConst::E)) {
        return Some(Expr::int(1));
    }
    if let Expr::Pow(base, exp) = arg
        && let Some(r) = super::exact_eval::constant_rational(exp).filter(|r| r.is_integer())
        && let Some(k) = r.numer().to_i64().filter(|&k| k.abs() >= 3 && k % 2 != 0)
    {
        return Some(Expr::mul(vec![
            Expr::int(k),
            Expr::ln(base.as_ref().clone()),
        ]));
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

#[path = "calc_deriv_puiseux.rs"]
mod puiseux;

pub(crate) use puiseux::rational_puiseux_equiv;
