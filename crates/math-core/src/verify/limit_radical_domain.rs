use super::{diff, domain_check, limit_param_dom};
use crate::ast::{Domain, Expr, LimitDir, SymbolId};
/// True when an even radical or fractional power is negative on the approached side.
pub(super) fn outside(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    dom: &Domain,
) -> bool {
    use crate::ast::FuncKind;
    if point.is_pos_infinity() || point.is_neg_infinity() {
        return false;
    }
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            radicand_side_negative(&args[0], var, point, dir, dom)
                || outside(&args[0], var, point, dir, dom)
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let even = super::exact_eval::constant_rational(&args[0]).is_some_and(|v| {
                v.is_integer()
                    && v.numer()
                        .checked_rem_euclid(&crate::num::Int::from_i64(2))
                        .is_ok_and(|rem| rem.is_zero())
            });
            (even && radicand_side_negative(&args[1], var, point, dir, dom))
                || outside(&args[1], var, point, dir, dom)
        }
        Expr::Pow(base, exp) => {
            let even_root = super::exact_eval::constant_rational(exp).is_some_and(|v| {
                v.denom()
                    .checked_rem_euclid(&crate::num::Int::from_i64(2))
                    .is_ok_and(|rem| rem.is_zero())
            });
            (even_root && radicand_side_negative(base, var, point, dir, dom))
                || outside(base, var, point, dir, dom)
                || outside(exp, var, point, dir, dom)
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => {
            items.iter().any(|item| outside(item, var, point, dir, dom))
        }
        _ => false,
    }
}

fn radicand_side_negative(
    radicand: &Expr,
    var: &SymbolId,
    point: &Expr,
    dir: LimitDir,
    dom: &Domain,
) -> bool {
    use core::cmp::Ordering::{Equal, Greater, Less};
    if super::calc_improper_asym::contains_sign(radicand, 0) {
        return true;
    }
    let at_pt = domain_check::substitute_expr(radicand, var, point);
    match super::m4_support::sign_of(&at_pt) {
        Some(Greater) => return false,
        Some(Less) => return true,
        Some(Equal) => {}
        None => {
            return !limit_param_dom::is_real_domain(dom)
                || !limit_param_dom::eval_defined_at_point(radicand, var, point, dom)
                    .is_some_and(|v| limit_param_dom::proven_positive(&v, dom, 0));
        }
    }
    if super::calc_improper_asym::contains_abs_or_sign(radicand, 0) {
        return true;
    }
    let mut cur = radicand.clone();
    for order in 1..=6usize {
        let Ok(next) = diff::differentiate(&cur, var) else {
            return true;
        };
        cur = next;
        match super::m4_support::sign_of(&domain_check::substitute_expr(&cur, var, point)) {
            Some(Equal) => continue,
            Some(s) => {
                let neg_right = s == Less;
                let neg_left = if order % 2 == 1 {
                    s == Greater
                } else {
                    s == Less
                };
                return match dir {
                    LimitDir::Right => neg_right,
                    LimitDir::Left => neg_left,
                    LimitDir::Both => neg_left || neg_right,
                };
            }
            None => return true,
        }
    }
    true
}
