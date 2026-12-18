//! Symbolic endpoint limits for improper integrals.

use crate::ast::{
    Answer, DivergenceKind, Expr, FuncKind, LimitDir, Obligation, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::canon_expand;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::kernels::{KernelOutcome, outcome};
use super::limits;
use super::limits_helpers;

fn finite(expr: &Expr) -> bool {
    !expr.is_pos_infinity() && !expr.is_neg_infinity()
}

#[derive(Clone, Debug)]
pub(super) enum Endpoint {
    Finite(Expr),
    PosInfinity,
    NegInfinity,
    DoesNotExist,
}

pub(super) fn endpoint_dir(point: &Expr, lower: bool) -> LimitDir {
    if finite(point) {
        if lower {
            LimitDir::Right
        } else {
            LimitDir::Left
        }
    } else {
        LimitDir::Both
    }
}

pub(super) fn combine(
    current: &Expr,
    high: Endpoint,
    low: Endpoint,
    primitive: Expr,
) -> Result<KernelOutcome, Unsupported> {
    match (high, low) {
        (Endpoint::Finite(high), Endpoint::Finite(low)) => {
            let value = canon_expand(&Expr::add(vec![high, Expr::mul(vec![Expr::int(-1), low])]))?;
            Ok(outcome(
                value.clone(),
                Obligation::DefiniteIntegralCheck,
                Some(Answer::Expr(value)),
                vec![primitive],
            ))
        }
        (high, low) => {
            let kind = divergence_kind(&high, &low);
            let after = match kind {
                DivergenceKind::PosInfinity => Expr::infinity(),
                DivergenceKind::NegInfinity => Expr::neg_infinity(),
                DivergenceKind::DoesNotExist => current.clone(),
            };
            Ok(outcome(
                after,
                Obligation::DefiniteIntegralCheck,
                Some(Answer::Diverges { kind }),
                vec![primitive],
            ))
        }
    }
}

fn divergence_kind(high: &Endpoint, low: &Endpoint) -> DivergenceKind {
    use DivergenceKind::{DoesNotExist, NegInfinity, PosInfinity};
    use Endpoint::{Finite, NegInfinity as Neg, PosInfinity as Pos};
    match (high, low) {
        (Pos, Finite(_) | Neg) | (Finite(_), Neg) => PosInfinity,
        (Neg, Finite(_) | Pos) | (Finite(_), Pos) => NegInfinity,
        _ => DoesNotExist,
    }
}

pub(super) fn endpoint_limit(
    primitive: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> Result<Option<Endpoint>, Unsupported> {
    if point.is_pos_infinity() && is_damped_exp_trig_zero(primitive, var) {
        return Ok(Some(Endpoint::Finite(Expr::int(0))));
    }
    if finite(point)
        && let Expr::Func(FuncKind::Root, args) = primitive
        && let [Expr::Int(degree), arg] = args.as_slice()
        && degree.to_i64().is_some_and(|n| n >= 3 && n % 2 == 1)
        && UniPoly::from_expr(arg, var)?.is_some()
    {
        return Ok(Some(Endpoint::Finite(canon(&limits_helpers::substitute(
            primitive, var, point,
        ))?)));
    }
    let mut saw_dne = false;
    let node = Expr::limit(primitive.clone(), Some(var.clone()), point.clone(), dir);
    for name in [
        "limit_direct",
        "limit_algebraic",
        "limit_lhopital",
        "limit_taylor",
    ] {
        if let Some(result) = limits::solve(name, &node, Some(var))?
            && let Some(answer) = result.answer
            && let Some(endpoint) = from_answer(answer)
        {
            if matches!(endpoint, Endpoint::DoesNotExist) {
                saw_dne = true;
            } else {
                return Ok(Some(endpoint));
            }
        }
    }
    if !primitive.free_symbols().contains(var) {
        return Ok(Some(Endpoint::Finite(canon(primitive)?)));
    }
    if let Some(value) = log_endpoint(primitive, var, point, dir)? {
        return Ok(Some(value));
    }
    if let Some(value) = zero_log_product(primitive, var, point) {
        return Ok(Some(value));
    }
    if let Some(value) = structural_limit(primitive, var, point, dir)? {
        return Ok(Some(value));
    }
    Ok(saw_dne.then_some(Endpoint::DoesNotExist))
}

fn structural_limit(
    primitive: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> Result<Option<Endpoint>, Unsupported> {
    if let Expr::Func(FuncKind::Sqrt, args) = primitive
        && let Some(argument) = args.first()
        && let Some(value) = endpoint_limit(argument, var, point, dir)?
    {
        return Ok(Some(match value {
            Endpoint::Finite(inner) => {
                Endpoint::Finite(canon(&Expr::func(FuncKind::Sqrt, vec![inner]))?)
            }
            Endpoint::PosInfinity => Endpoint::PosInfinity,
            other => other,
        }));
    }
    if let Expr::Func(FuncKind::Abs, args) = primitive
        && let Some(argument) = args.first()
        && let Some(value) = endpoint_limit(argument, var, point, dir)?
    {
        return Ok(Some(match value {
            Endpoint::Finite(inner) => {
                Endpoint::Finite(canon(&Expr::func(FuncKind::Abs, vec![inner]))?)
            }
            Endpoint::PosInfinity | Endpoint::NegInfinity => Endpoint::PosInfinity,
            Endpoint::DoesNotExist => Endpoint::DoesNotExist,
        }));
    }
    if let Expr::Pow(base, exp) = primitive
        && let Some(r) = as_rat(exp)
        && let Some(inner) = endpoint_limit(base, var, point, dir)?
    {
        return Ok(pow_endpoint(base, &r, inner, var, point, dir));
    }
    if let Expr::Mul(items) = primitive {
        return finite_product(items, var, point, dir);
    }
    if let Expr::Add(items) = primitive {
        let mut total = Vec::new();
        let (mut has_pos, mut has_neg) = (false, false);
        for item in items {
            let Some(value) = endpoint_limit(item, var, point, dir)? else {
                return Ok(None);
            };
            match value {
                Endpoint::Finite(value) => total.push(value),
                Endpoint::PosInfinity => has_pos = true,
                Endpoint::NegInfinity => has_neg = true,
                Endpoint::DoesNotExist => return Ok(Some(Endpoint::DoesNotExist)),
            }
        }
        return Ok(match (has_pos, has_neg) {
            (true, true) => None,
            (true, false) => Some(Endpoint::PosInfinity),
            (false, true) => Some(Endpoint::NegInfinity),
            (false, false) => Some(Endpoint::Finite(canon(&Expr::add(total))?)),
        });
    }
    Ok(None)
}

fn finite_product(
    items: &[Expr],
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> Result<Option<Endpoint>, Unsupported> {
    let mut product = Vec::new();
    let mut inf_sign: Option<i8> = None;
    for item in items {
        let Some(value) = endpoint_limit(item, var, point, dir)? else {
            return Ok(None);
        };
        match value {
            Endpoint::Finite(value) => product.push(value),
            Endpoint::PosInfinity => inf_sign = Some(inf_sign.unwrap_or(1)),
            Endpoint::NegInfinity => inf_sign = Some(-inf_sign.unwrap_or(1)),
            Endpoint::DoesNotExist => return Ok(Some(Endpoint::DoesNotExist)),
        }
    }
    if let Some(mut sign) = inf_sign {
        for factor in &product {
            if is_zero(factor) {
                return Ok(None);
            }
            let Some(approx) = super::area::approximate(factor) else {
                return Ok(None);
            };
            if approx == 0.0 {
                return Ok(None);
            }
            if approx < 0.0 {
                sign = -sign;
            }
        }
        return Ok(Some(if sign >= 0 {
            Endpoint::PosInfinity
        } else {
            Endpoint::NegInfinity
        }));
    }
    Ok(Some(Endpoint::Finite(canon(&Expr::mul(product))?)))
}

fn from_answer(answer: Answer) -> Option<Endpoint> {
    match answer {
        Answer::Expr(value) if value.is_pos_infinity() => Some(Endpoint::PosInfinity),
        Answer::Expr(value) if value.is_neg_infinity() => Some(Endpoint::NegInfinity),
        Answer::Expr(value) => Some(Endpoint::Finite(value)),
        Answer::Diverges { kind } => Some(match kind {
            DivergenceKind::PosInfinity => Endpoint::PosInfinity,
            DivergenceKind::NegInfinity => Endpoint::NegInfinity,
            DivergenceKind::DoesNotExist => Endpoint::DoesNotExist,
        }),
        _ => None,
    }
}

fn log_endpoint(
    primitive: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> Result<Option<Endpoint>, Unsupported> {
    let Expr::Func(FuncKind::Ln, args) = primitive else {
        return Ok(None);
    };
    let (argument, has_abs) = match args.as_slice() {
        [Expr::Func(FuncKind::Abs, inner)] => (inner.first(), true),
        [argument] => (Some(argument), false),
        _ => (None, false),
    };
    let Some(argument) = argument else {
        return Ok(None);
    };
    if !finite(point) {
        let Ok(Some(poly)) = UniPoly::from_expr(argument, var) else {
            return Ok(None);
        };
        let Some(degree) = poly.degree() else {
            return Ok(None);
        };
        if degree == 0 {
            let coeff = poly.coeff(0);
            let positive = if has_abs {
                !coeff.is_zero()
            } else {
                coeff.is_positive()
            };
            let magnitude = if has_abs && coeff.is_negative() {
                coeff.neg_val()
            } else {
                coeff
            };
            return Ok(Some(if positive {
                Endpoint::Finite(canon(&Expr::ln(rat_to_expr(&magnitude)))?)
            } else {
                Endpoint::DoesNotExist
            }));
        }
        if has_abs {
            return Ok(Some(Endpoint::PosInfinity));
        }
        let neg_odd = point.is_neg_infinity() && degree % 2 == 1;
        let positive = poly.coeff(degree).is_positive() ^ neg_odd;
        return Ok(positive.then_some(Endpoint::PosInfinity));
    }
    match endpoint_limit(argument, var, point, dir)? {
        Some(Endpoint::Finite(value)) if is_zero(&value) => Ok(Some(Endpoint::NegInfinity)),
        Some(Endpoint::Finite(value)) => Ok(Some(Endpoint::Finite(canon(&Expr::ln(value))?))),
        Some(Endpoint::PosInfinity) => Ok(Some(Endpoint::PosInfinity)),
        _ => Ok(None),
    }
}

fn zero_log_product(primitive: &Expr, var: &SymbolId, point: &Expr) -> Option<Endpoint> {
    if !zero_at(&Expr::Symbol(var.clone()), var, point) {
        return None;
    }
    let Expr::Mul(items) = primitive else {
        return None;
    };
    let mut power = Rat::zero();
    let mut logs = 0usize;
    for item in items {
        match item {
            Expr::Func(FuncKind::Ln, args)
                if args.first().is_some_and(|arg| zero_at(arg, var, point)) =>
            {
                logs += 1;
            }
            Expr::Symbol(name) if name == var => power = power.checked_add(&Rat::one()).ok()?,
            Expr::Pow(base, exponent) if base.as_ref() == &Expr::Symbol(var.clone()) => {
                power = power.checked_add(&as_rat(exponent)?).ok()?;
            }
            _ => return None,
        }
    }
    (logs > 0 && power.is_positive()).then_some(Endpoint::Finite(Expr::int(0)))
}

pub(super) fn zero_at(expr: &Expr, var: &SymbolId, point: &Expr) -> bool {
    let substituted = limits_helpers::substitute(expr, var, point);
    canon(&substituted).is_ok_and(|value| is_zero(&value))
}

fn is_zero(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(value) if value.to_i64() == Some(0))
        || matches!(expr, Expr::Rat(value) if value.is_zero())
}

fn is_damped_exp_trig_zero(expr: &Expr, var: &SymbolId) -> bool {
    let Expr::Mul(items) = expr else {
        return false;
    };
    let mut has_decay = false;
    for item in items {
        if let Expr::Pow(base, exp) = item
            && matches!(base.as_ref(), Expr::Const(crate::ast::MathConst::E))
            && is_total_real_poly(exp, var, 0)
            && let Ok((d, _)) = super::deriv_rules::differentiate(exp, var)
            && d.free_symbols().is_empty()
            && canon(&d)
                .ok()
                .and_then(|c| as_rat(&c))
                .is_some_and(|r| r.is_negative())
        {
            has_decay = true;
        } else if !is_bounded_trig(item, var, 0) {
            return false;
        }
    }
    has_decay
}

fn is_bounded_trig(expr: &Expr, var: &SymbolId, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    match expr {
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Const(crate::ast::MathConst::Pi | crate::ast::MathConst::E) => true,
        Expr::Func(FuncKind::Sin | FuncKind::Cos, args) if args.len() == 1 => {
            is_total_real_poly(&args[0], var, 0)
        }
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().all(|i| is_bounded_trig(i, var, depth + 1))
        }
        Expr::Pow(b, e) => {
            as_rat(e).is_some_and(|r| r.is_integer() && r.is_positive())
                && is_bounded_trig(b, var, depth + 1)
        }
        _ => false,
    }
}

fn is_total_real_poly(expr: &Expr, var: &SymbolId, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    match expr {
        Expr::Int(_)
        | Expr::Rat(_)
        | Expr::Const(crate::ast::MathConst::Pi | crate::ast::MathConst::E) => true,
        Expr::Symbol(s) => s == var,
        Expr::Add(items) | Expr::Mul(items) => {
            items.iter().all(|i| is_total_real_poly(i, var, depth + 1))
        }
        Expr::Pow(b, e) => {
            as_rat(e).is_some_and(|r| r.is_integer() && r.is_positive())
                && is_total_real_poly(b, var, depth + 1)
        }
        _ => false,
    }
}

fn pow_endpoint(
    base: &Expr,
    exp: &Rat,
    inner: Endpoint,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> Option<Endpoint> {
    if exp.is_zero() {
        return None;
    }
    let even_num = exp
        .numer()
        .checked_rem_euclid(&crate::num::Int::from_i64(2))
        .is_ok_and(|rem| rem.is_zero());
    let even_den = exp
        .denom()
        .checked_rem_euclid(&crate::num::Int::from_i64(2))
        .is_ok_and(|rem| rem.is_zero());
    match inner {
        Endpoint::Finite(val) if is_zero(&val) => {
            pow_zero_endpoint(base, exp, even_num, even_den, var, point, dir)
        }
        Endpoint::Finite(val) => {
            if val == Expr::int(-1) && !even_den {
                return Some(Endpoint::Finite(Expr::int(if even_num { 1 } else { -1 })));
            }
            canon(&Expr::pow(val, rat_to_expr(exp)))
                .ok()
                .map(Endpoint::Finite)
        }
        Endpoint::PosInfinity => Some(if exp.is_negative() {
            Endpoint::Finite(Expr::int(0))
        } else {
            Endpoint::PosInfinity
        }),
        Endpoint::NegInfinity if !even_den => Some(if exp.is_negative() {
            Endpoint::Finite(Expr::int(0))
        } else if even_num {
            Endpoint::PosInfinity
        } else {
            Endpoint::NegInfinity
        }),
        _ => None,
    }
}

fn pow_zero_endpoint(
    base: &Expr,
    exp: &Rat,
    even_num: bool,
    even_den: bool,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> Option<Endpoint> {
    let side_opt = match dir {
        LimitDir::Right => Some(true),
        LimitDir::Left => Some(false),
        LimitDir::Both => None,
    };
    if exp.is_positive() {
        if even_den
            && super::functions_domain::local_side_sign_engine(base, var, point, side_opt?)
                != Some(core::cmp::Ordering::Greater)
        {
            return None;
        }
        return Some(Endpoint::Finite(Expr::int(0)));
    }
    if even_num && !even_den {
        return Some(Endpoint::PosInfinity);
    }
    match super::functions_domain::local_side_sign_engine(base, var, point, side_opt?)? {
        core::cmp::Ordering::Greater => Some(Endpoint::PosInfinity),
        core::cmp::Ordering::Less if !even_den => Some(Endpoint::NegInfinity),
        _ => None,
    }
}
