//! Cancel exp(c ln u) only after proving c = 1 and u > 0 on the stated domain.
use super::super::{domain_check, exact_eval::constant_rational};
use crate::ast::{Constraint, Domain, Expr, FuncKind, MathConst, VerifyFailure};
use crate::num::Rat;

fn argument<'a>(e: &'a Expr, coefficient: &mut Rat) -> Option<&'a Expr> {
    match e {
        Expr::Func(FuncKind::Ln, args) if args.len() == 1 => args.first(),
        Expr::Mul(items) => {
            let mut found = None;
            for item in items {
                if let Some(q) = constant_rational(item) {
                    *coefficient = coefficient.checked_mul(&q).ok()?;
                } else if found.is_none() {
                    found = Some(argument(item, coefficient)?);
                } else {
                    return None;
                }
            }
            found
        }
        _ => None,
    }
}
pub(super) fn cancel(e: &Expr, domain: &Domain) -> Result<Expr, VerifyFailure> {
    match e {
        Expr::Pow(b, k) if **b == Expr::Const(MathConst::E) => {
            let mut c = Rat::one();
            if let Some(u) = argument(k, &mut c)
                && c.is_one()
            {
                if !domain_check::covers(domain, &Constraint::Positive(u.clone())) {
                    return Err(VerifyFailure::OdeMismatch);
                }
                return Ok(u.clone());
            }
            Ok(e.clone())
        }
        Expr::Add(v) => Ok(Expr::add(
            v.iter()
                .map(|a| cancel(a, domain))
                .collect::<Result<_, _>>()?,
        )),
        Expr::Mul(v) => Ok(Expr::mul(
            v.iter()
                .map(|a| cancel(a, domain))
                .collect::<Result<_, _>>()?,
        )),
        _ => Ok(e.clone()),
    }
}
