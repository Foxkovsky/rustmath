//! Exact root and ratio tests on positive products of factorial and exponential factors.
use super::kernels::KernelOutcome;
use super::limits_helpers::rat_expr;
use super::m4_series_conic_steps::shifted_ratio;
use super::series_analytic::{answer, trace};
use super::series_conv::{int_value, rat_value};
use crate::ast::{Expr, FuncKind, MathConst, SeriesTestKind, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

pub(super) fn solve(node: &Expr, body: &Expr, var: &SymbolId, lower: i64) -> Option<KernelOutcome> {
    if lower < 1 {
        return None;
    }
    if let Expr::Pow(base, exp) = body
        && **base == Expr::constant(MathConst::E)
        && let Some(p) = UniPoly::from_expr(exp, var).ok()?
        && p.degree()? > 1
    {
        let decays = p.leading_coeff()?.is_negative();
        let root = Expr::pow(
            body.clone(),
            Expr::pow(Expr::Symbol(var.clone()), Expr::int(-1)),
        );
        let limit = if decays {
            Expr::int(0)
        } else {
            Expr::infinity()
        };
        return trace(
            node,
            answer(SeriesTestKind::RootTest, decays, None),
            "limit_infinity",
            vec![("r_n", root)],
            "series_convergence_test",
            vec![("L", limit)],
        );
    }
    let mut ratio = Growth {
        degree: 0,
        exponent: 0,
        scale: Rat::one(),
    };
    ratio.include(body, var, lower, 1)?;
    let (limit, decays) = ratio.limit()?;
    let quotient = shifted_ratio(body, var);
    trace(
        node,
        answer(SeriesTestKind::RatioTest, decays, None),
        "limit_infinity",
        vec![("q_n", quotient)],
        "series_convergence_test",
        vec![("L", limit)],
    )
}

// a(n+1)/a(n) ~ scale * exp(exponent) * n^degree.
struct Growth {
    degree: i64,
    exponent: i64,
    scale: Rat,
}

impl Growth {
    fn limit(&self) -> Option<(Expr, bool)> {
        if self.degree < 0 {
            return Some((Expr::int(0), true));
        }
        if self.degree > 0 {
            return Some((Expr::infinity(), false));
        }
        if self.exponent == 0 {
            return (!self.scale.is_one())
                .then(|| (rat_expr(&self.scale), self.scale < Rat::one()));
        }
        if !self.scale.is_one() {
            return None;
        }
        let e = Expr::constant(MathConst::E);
        Some((
            if self.exponent == 1 {
                e
            } else {
                Expr::pow(e, Expr::int(self.exponent))
            },
            self.exponent < 0,
        ))
    }

    fn include(&mut self, atom: &Expr, v: &SymbolId, start: i64, power: i64) -> Option<()> {
        if !(1..=32).contains(&power.unsigned_abs()) {
            return None;
        }
        let (base, exponent) = match atom {
            Expr::Mul(items) => {
                return items
                    .iter()
                    .try_for_each(|f| self.include(f, v, start, power));
            }
            Expr::Pow(b, e) if int_value(e).is_some() => {
                return self.include(b, v, start, power.checked_mul(int_value(e)?)?);
            }
            Expr::Pow(b, e) if **b == Expr::Symbol(v.clone()) && b == e => {
                self.exponent = self.exponent.checked_add(power)?;
                self.degree = self.degree.checked_add(power)?;
                return Some(());
            }
            Expr::Pow(b, e) => {
                let p = UniPoly::from_expr(e, v).ok()??;
                if p.degree() != Some(1) || !p.coeff(1).is_integer() {
                    return None;
                }
                let scale = p.coeff(1).numer().to_i64()?.checked_mul(power)?;
                if **b == Expr::constant(MathConst::E) {
                    self.exponent = self.exponent.checked_add(scale)?;
                    return Some(());
                }
                (rat_value(b)?, scale)
            }
            Expr::Func(FuncKind::Factorial, args) if args.len() == 1 => {
                let p = UniPoly::from_expr(&args[0], v).ok()??;
                if p.degree() != Some(1) || !p.coeff(1).is_integer() || !p.coeff(0).is_integer() {
                    return None;
                }
                let a = p.coeff(1).numer().to_i64()?;
                if !(1..=16).contains(&a)
                    || a.checked_mul(start)?
                        .checked_add(p.coeff(0).numer().to_i64()?)?
                        < 0
                {
                    return None;
                }
                let growth = a.checked_mul(power)?;
                self.degree = self.degree.checked_add(growth)?;
                (Rat::from_i64(a), growth)
            }
            _ => {
                let p = UniPoly::from_expr(atom, v).ok()??;
                return (!p.is_zero() && p.coeffs().iter().all(|c| !c.is_negative())).then_some(());
            }
        };
        if !base.is_positive() || exponent.unsigned_abs() > 64 {
            return None;
        }
        self.scale = self
            .scale
            .checked_mul(&base.checked_pow(i32::try_from(exponent).ok()?).ok()?)
            .ok()?;
        Some(())
    }
}

// Shifted arguments require the ratio certificate that checks the first index.
// Keep the independent limit subproof for ordinary n! quotients.
pub(super) fn shifted_factorial(expr: &Expr, var: &SymbolId) -> bool {
    matches!(expr,Expr::Func(FuncKind::Factorial,args)
        if !matches!(args.as_slice(), [Expr::Symbol(index)] if index==var))
        || expr.any_child(|child| shifted_factorial(child, var))
}
