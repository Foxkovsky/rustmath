//! Extended improper-integral endpoint helpers: `atan` limits and cancelling
//! polynomial-logarithm sums at `±∞`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, LimitDir, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::canon::eval::{as_rat, rat_to_expr};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::definite_endpoint::{Endpoint, endpoint_limit};

/// Evaluates `lim atan(arg)` using `atan(±∞) = ±π/2` and continuity on `R`.
pub(super) fn atan_endpoint(
    arg: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> Result<Option<Endpoint>, Unsupported> {
    let Some(inner) = endpoint_limit(arg, var, point, dir)? else {
        return Ok(None);
    };
    let half_pi = Expr::mul(vec![Expr::rat(1, 2), Expr::constant(MathConst::Pi)]);
    Ok(Some(match inner {
        Endpoint::PosInfinity => Endpoint::Finite(canon(&half_pi)?),
        Endpoint::NegInfinity => Endpoint::Finite(canon(&Expr::mul(vec![Expr::int(-1), half_pi]))?),
        Endpoint::Finite(v) => Endpoint::Finite(canon(&Expr::func(FuncKind::Atan, vec![v]))?),
        Endpoint::DoesNotExist => Endpoint::DoesNotExist,
    }))
}

/// Evaluates a sum at `±∞` whose `c_i * ln(|P_i(x)|)` terms have total weighted
/// degree `sum c_i * deg(P_i) == 0`, collapsing them to `sum c_i * ln(|lead_i|)`.
pub(super) fn cancelling_log_sum_at_inf(
    items: &[Expr],
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
) -> Result<Option<Endpoint>, Unsupported> {
    if !point.is_pos_infinity() && !point.is_neg_infinity() {
        return Ok(None);
    }
    let mut log_count = 0usize;
    let mut degree_sum = Rat::zero();
    let mut log_limits = Vec::new();
    let mut rest = Vec::new();
    for item in items {
        if let Some((coeff, deg, lead)) = parse_log_poly_term(item, var, point)? {
            log_count += 1;
            let Ok(term_deg) = coeff.checked_mul(&Rat::from_i64(i64::try_from(deg).unwrap_or(0)))
            else {
                return Ok(None);
            };
            let Ok(next_sum) = degree_sum.checked_add(&term_deg) else {
                return Ok(None);
            };
            degree_sum = next_sum;
            let mag = if lead.is_negative() {
                lead.neg_val()
            } else {
                lead
            };
            if !mag.is_one() {
                log_limits.push(Expr::mul(vec![
                    rat_to_expr(&coeff),
                    Expr::ln(rat_to_expr(&mag)),
                ]));
            }
        } else {
            rest.push(item.clone());
        }
    }
    if log_count < 2 || !degree_sum.is_zero() {
        return Ok(None);
    }
    let mut finite_terms = log_limits;
    let (mut pos, mut neg) = (false, false);
    for item in &rest {
        let Some(val) = endpoint_limit(item, var, point, dir)? else {
            return Ok(None);
        };
        match val {
            Endpoint::Finite(v) => finite_terms.push(v),
            Endpoint::PosInfinity => pos = true,
            Endpoint::NegInfinity => neg = true,
            Endpoint::DoesNotExist => return Ok(Some(Endpoint::DoesNotExist)),
        }
    }
    Ok(match (pos, neg) {
        (true, true) => None,
        (true, false) => Some(Endpoint::PosInfinity),
        (false, true) => Some(Endpoint::NegInfinity),
        (false, false) => Some(Endpoint::Finite(if finite_terms.is_empty() {
            Expr::int(0)
        } else {
            canon(&Expr::add(finite_terms))?
        })),
    })
}

fn parse_log_poly_term(
    item: &Expr,
    var: &SymbolId,
    point: &Expr,
) -> Result<Option<(Rat, usize, Rat)>, Unsupported> {
    let mut coeff = Rat::one();
    let mut log_arg: Option<(Expr, bool)> = None;
    let factors = match item {
        Expr::Mul(xs) => xs.as_slice(),
        other => core::slice::from_ref(other),
    };
    for f in factors {
        if let Some(r) = as_rat(f) {
            let Ok(next) = coeff.checked_mul(&r) else {
                return Ok(None);
            };
            coeff = next;
        } else if log_arg.is_none()
            && let Expr::Func(FuncKind::Ln, args) = f
        {
            match args.as_slice() {
                [Expr::Func(FuncKind::Abs, inner)] if inner.len() == 1 => {
                    log_arg = Some((inner[0].clone(), true));
                }
                [inner] => log_arg = Some((inner.clone(), false)),
                _ => return Ok(None),
            }
        } else {
            return Ok(None);
        }
    }
    let Some((arg, has_abs)) = log_arg else {
        return Ok(None);
    };
    let Some(poly) = UniPoly::from_expr(&arg, var)? else {
        return Ok(None);
    };
    let Some(deg) = poly.degree().filter(|&d| d >= 1) else {
        return Ok(None);
    };
    let lead = poly.coeff(deg);
    if lead.is_zero() {
        return Ok(None);
    }
    if !has_abs {
        let neg_odd = point.is_neg_infinity() && deg % 2 == 1;
        if !(lead.is_positive() ^ neg_odd) {
            return Ok(None);
        }
    }
    Ok(Some((coeff, deg, lead)))
}
