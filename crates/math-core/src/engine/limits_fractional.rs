//! Divide polynomial and radical by their respective leading powers of |x|.
use crate::ast::{Expr, FuncKind, IndeterminateForm};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::kernels::KernelOutcome;
use super::limits_asym_dom::asym_dom;
use super::limits_helpers::{LimitData, LimitValue};
use super::limits_nested_rad::{finish_outcome, form_detail, limit_expr, transform_step};
use super::m3_limit_forms::{ratio, split_quotient_factors};

pub(super) fn solve(current: &Expr, data: &LimitData, positive: bool) -> Option<KernelOutcome> {
    let (p, root) = split_quotient_factors(&data.body);
    let Expr::Func(kind, args) = root else {
        return None;
    };
    let (k, q) = match (kind, args.as_slice()) {
        (FuncKind::Sqrt, [rad]) => (2, rad),
        (FuncKind::Root, [Expr::Int(n), rad]) => (n.to_i64()?, rad),
        _ => return None,
    };
    let degree = |e| {
        UniPoly::from_expr(e, &data.var)
            .ok()??
            .degree()
            .and_then(|d| i64::try_from(d).ok())
    };
    let (m, d) = (degree(&p)?, degree(q)?);
    if !(2..=12).contains(&k) || m == 0 || d == 0 {
        return None;
    }
    let leading = asym_dom(&data.body, &data.var, positive, 0)?;
    let value = match leading.poly.cmp(&Rat::zero()) {
        std::cmp::Ordering::Less => LimitValue::Finite(Expr::int(0)),
        std::cmp::Ordering::Equal => LimitValue::Finite(canon(&leading.coeff).ok()?),
        std::cmp::Ordering::Greater if leading.sign < 0 => LimitValue::NegInfinity,
        std::cmp::Ordering::Greater => LimitValue::PosInfinity,
    };
    let x = Expr::Symbol(data.var.clone());
    let t = if positive {
        x
    } else {
        Expr::mul(vec![Expr::int(-1), x])
    };
    let scale = |p, n: i64| Expr::mul(vec![p, Expr::pow(t.clone(), Expr::int(-n))]);
    let rad = scale(q.clone(), d);
    let den = if kind == FuncKind::Sqrt {
        Expr::func(kind, vec![rad])
    } else {
        Expr::root(Expr::int(k), rad)
    };
    let scaled = ratio(scale(p, m), den);
    let body = if m * k == d {
        scaled
    } else {
        Expr::mul(vec![Expr::pow(t, Expr::rat(m * k - d, k)), scaled])
    };
    let detail = form_detail(IndeterminateForm::InfinityOverInfinity, current, &data.var);
    let step = transform_step(limit_expr(body, data), "limit_divide_power", Some(detail));
    Some(finish_outcome(vec![step], value, current, data))
}
