//! Independent real half-angle and complementary log certificates.
use super::{eval, trig_equiv_angles};
use crate::ast::{Expr, FuncKind, MathConst};
fn tangent_angle(e: &Expr) -> Option<crate::num::Rat> {
    let Expr::Func(FuncKind::Tan, args) = e else {
        return None;
    };
    let [arg] = args.as_slice() else {
        return None;
    };
    trig_equiv_angles::pi_multiple(arg)
}

// Check the double angle and the sign of the principal square root separately.
pub(super) fn angle_identity(a: &Expr, b: &Expr) -> Option<bool> {
    use crate::num::Rat;
    if let Expr::Add(items) = a
        && let [l, r] = items.as_slice()
        && (*b == Expr::int(0) || angle_identity(b, &Expr::int(0)) == Some(true))
    {
        let log_angle = |t: &Expr| match t {
            Expr::Func(FuncKind::Log10, args) if args.len() == 1 => tangent_angle(&args[0]),
            Expr::Func(FuncKind::Log, args) if args.len() == 2 && args[1] == Expr::int(10) => {
                tangent_angle(&args[0])
            }
            _ => None,
        };
        let (u, v) = (log_angle(l)?, log_angle(r)?);
        return Some(
            u.is_positive()
                && v.is_positive()
                && u.checked_add(&v)
                    .ok()?
                    .checked_mul(&Rat::from_i64(2))
                    .ok()?
                    .is_one(),
        );
    }
    let Expr::Func(FuncKind::Sqrt, args) = a else {
        return None;
    };
    let [ratio] = args.as_slice() else {
        return None;
    };
    let r = tangent_angle(b)?.checked_mul(&Rat::from_i64(2)).ok()?;
    if !r.is_positive() || r >= Rat::one() {
        return None;
    }
    for angle in [r.clone(), Rat::from_i64(2).checked_sub(&r).ok()?] {
        let cos = Expr::func(
            FuncKind::Cos,
            vec![Expr::mul(vec![
                Expr::Rat(angle),
                Expr::constant(MathConst::Pi),
            ])],
        );
        let plus = Expr::add(vec![Expr::int(1), cos.clone()]);
        let minus = Expr::add(vec![Expr::int(1), Expr::mul(vec![Expr::int(-1), cos])]);
        if eval::eval_diff_is_zero(&Expr::mul(vec![ratio.clone(), plus.clone()]), &minus)
            || *ratio == Expr::mul(vec![Expr::pow(plus, Expr::int(-1)), minus])
        {
            return Some(true);
        }
    }
    None
}
