//! Comparison with monomials in n and log n on a positive integer tail.
use super::kernels::KernelOutcome;
use super::limits_helpers::rat_expr;
use super::series_analytic::{answer, trace};
use super::series_conv::int_value;
use crate::ast::{Expr, FuncKind, MathConst, SeriesTestKind, SymbolId};
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

// The leading term is pi^k * n^degree * ln(n)^logs.
#[derive(Default)]
struct Leading {
    degree: Rat,
    logs: i64,
    pi: i64,
    special: bool,
    asymptotic: bool,
}

pub(super) fn solve(node: &Expr, body: &Expr, var: &SymbolId, lower: i64) -> Option<KernelOutcome> {
    if lower < 1 {
        return None;
    }
    let mut leading = Leading::default();
    leading.include(body, var, lower, 1)?;
    if !leading.special {
        return None;
    }
    let p = leading.degree.neg_val();
    let n = Expr::Symbol(var.clone());
    if leading.logs != 0 {
        if !p.is_positive() || leading.asymptotic {
            return None;
        }
        let q = leading.logs.checked_neg()?;
        let converges = p > Rat::one() || (p.is_one() && q > 1);
        // t = ln n turns the integral into exp((1-p)t) / t^q.
        let rate = Rat::one().checked_sub(&p).ok()?;
        let t = Expr::sym("t");
        let exp = Expr::pow(
            Expr::constant(MathConst::E),
            Expr::mul(vec![rat_expr(&rate), t.clone()]),
        );
        let integrand = Expr::mul(vec![exp, Expr::pow(t, Expr::int(leading.logs))]);
        return trace(
            node,
            answer(SeriesTestKind::IntegralTest, converges, None),
            "int_substitution",
            vec![("t", Expr::ln(n)), ("g", integrand)],
            "series_convergence_test",
            vec![("p", rat_expr(&p)), ("q", Expr::int(q))],
        );
    }
    let limit = match leading.pi {
        0 => Expr::int(1),
        1 => Expr::constant(MathConst::Pi),
        k => Expr::pow(Expr::constant(MathConst::Pi), Expr::int(k)),
    };
    let reference = Expr::pow(n, rat_expr(&leading.degree));
    trace(
        node,
        answer(SeriesTestKind::LimitComparison, p > Rat::one(), None),
        "limit_infinity",
        vec![("b_n", reference), ("L", limit)],
        "series_convergence_test",
        vec![("p", rat_expr(&p))],
    )
}

impl Leading {
    fn degree_add(&mut self, degree: i64, root: i64, power: i64) -> Option<()> {
        let change = Rat::from_i64(degree.checked_mul(power)?)
            .checked_div(&Rat::from_i64(root))
            .ok()?;
        self.degree = self.degree.checked_add(&change).ok()?;
        Some(())
    }
    fn include(&mut self, f: &Expr, v: &SymbolId, lower: i64, power: i64) -> Option<()> {
        if !(1..=64).contains(&power.unsigned_abs()) {
            return None;
        }
        let n = Expr::Symbol(v.clone());
        match f {
            Expr::Mul(xs) => xs.iter().try_for_each(|x| self.include(x, v, lower, power)),
            Expr::Pow(b, e) => self.include(b, v, lower, power.checked_mul(int_value(e)?)?),
            Expr::Func(kind, args) => {
                self.special = true;
                match (*kind, args.as_slice()) {
                    (FuncKind::Sqrt, [rad]) => self.radical(rad, v, 2, power),
                    (FuncKind::Root, [index, rad]) => {
                        self.radical(rad, v, int_value(index)?, power)
                    }
                    (FuncKind::Ln, [x]) if *x == n && lower >= 2 => {
                        self.logs = self.logs.checked_add(power)?;
                        Some(())
                    }
                    (FuncKind::Sin | FuncKind::Atan | FuncKind::Tan, [x]) if power > 0 => {
                        self.asymptotic = true;
                        let mut angle = Leading::default();
                        angle.argument(x, v)?;
                        if !angle.degree.is_negative()
                            || angle.pi > 1
                            || (*kind == FuncKind::Tan && angle.pi == 1 && lower < 3)
                        {
                            return None;
                        }
                        self.pi = self.pi.checked_add(angle.pi.checked_mul(power)?)?;
                        self.degree = self
                            .degree
                            .checked_add(&angle.degree.checked_mul(&Rat::from_i64(power)).ok()?)
                            .ok()?;
                        Some(())
                    }
                    _ => None,
                }
            }
            _ if *f == n => self.degree_add(1, 1, power),
            _ if int_value(f) == Some(1) => Some(()),
            _ => None,
        }
    }

    fn radical(&mut self, rad: &Expr, v: &SymbolId, index: i64, power: i64) -> Option<()> {
        if !(2..=16).contains(&index) {
            return None;
        }
        let p = UniPoly::from_expr(rad, v).ok()??;
        if !p.leading_coeff()?.is_one() || p.coeffs().iter().any(Rat::is_negative) {
            return None;
        }
        self.asymptotic |= p.coeffs().iter().filter(|c| !c.is_zero()).count() > 1;
        self.degree_add(i64::try_from(p.degree()?).ok()?, index, power)
    }

    fn argument(&mut self, x: &Expr, v: &SymbolId) -> Option<()> {
        match x {
            Expr::Const(MathConst::Pi) => {
                self.pi = self.pi.checked_add(1)?;
                Some(())
            }
            Expr::Mul(items) => items.iter().try_for_each(|item| self.argument(item, v)),
            Expr::Pow(base, exp) => {
                let k = int_value(exp)?;
                if !(-32..=-1).contains(&k) {
                    return None;
                }
                let p = UniPoly::from_expr(base, v).ok()??;
                let d = p.degree()?;
                if !p.coeff(d).is_one() || p.coeffs()[..d].iter().any(|c| !c.is_zero()) {
                    return None;
                }
                self.degree_add(i64::try_from(d).ok()?, 1, k)
            }
            _ if int_value(x) == Some(1) => Some(()),
            _ => None,
        }
    }
}
