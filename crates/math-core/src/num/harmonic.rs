//! Exact Euler expansion for integer frequencies and multiples of π/12.
//! Keep the denominator factors to exclude all cotangent and tangent poles.

use super::cyclotomic::Poly;
use crate::ast::{Expr, FuncKind, MathConst, RelOp, SymbolId};

#[derive(Clone)]
struct Fraction(Poly, Poly);
impl Fraction {
    fn number(n: i128, d: i128) -> Option<Self> {
        Some(Self(Poly::scalar(n)?, Poly::scalar(d)?))
    }
    fn mul(&self, b: &Self) -> Option<Self> {
        Some(Self(self.0.mul(&b.0)?, self.1.mul(&b.1)?))
    }
    fn add(&self, b: &Self) -> Option<Self> {
        Some(Self(
            self.0.mul(&b.1)?.add(&self.1.mul(&b.0)?)?,
            self.1.mul(&b.1)?,
        ))
    }
}

// A pole occurs when frequency*x = phase*π/12 modulo 2π.
pub(crate) type Phase = (i64, i64);

fn angle(e: &Expr, var: &SymbolId) -> Option<Phase> {
    let terms = match e {
        Expr::Add(v) => v.as_slice(),
        _ => std::slice::from_ref(e),
    };
    let (mut slope, mut shift) = (0, 0);
    for term in terms {
        let (atom, n, d) = match term {
            Expr::Mul(v) => match v.as_slice() {
                [Expr::Pow(d, k), x] | [x, Expr::Pow(d, k)] if **k == Expr::int(-1) => {
                    let Expr::Int(i) = d.as_ref() else {
                        return None;
                    };
                    (x, 1, i.to_i64().filter(|v| *v != 0)?)
                }
                [Expr::Int(i), x] | [x, Expr::Int(i)] => (x, i.to_i64()?, 1),
                [Expr::Rat(r), x] | [x, Expr::Rat(r)] => {
                    (x, r.numer().to_i64()?, r.denom().to_i64()?)
                }
                _ => return None,
            },
            _ => (term, 1, 1),
        };
        if !(-96..=96).contains(&n) {
            return None;
        }
        match atom {
            Expr::Symbol(x) if x == var && d == 1 => slope += n,
            Expr::Const(MathConst::Pi) if 12 * n % d == 0 => shift += 12 * n / d,
            _ => return None,
        }
    }
    (slope != 0 && slope.abs() <= 16).then_some((slope, shift.rem_euclid(24)))
}

fn trig(
    kind: FuncKind,
    argument: &Expr,
    var: &SymbolId,
    poles: &mut Vec<Phase>,
) -> Option<Fraction> {
    let (n, s) = angle(argument, var)?;
    let cos = Poly::term(n, s, 1)?.add(&Poly::term(-n, -s, 1)?)?;
    let sin = Poly::term(n, s - 6, 1)?.add(&Poly::term(-n, 6 - s, 1)?)?;
    match kind {
        FuncKind::Sin => Some(Fraction(sin, Poly::scalar(2)?)),
        FuncKind::Cos => Some(Fraction(cos, Poly::scalar(2)?)),
        FuncKind::Tan => {
            poles.push((2 * n, 12 - 2 * s));
            Some(Fraction(sin, cos))
        }
        FuncKind::Cot => {
            poles.push((2 * n, -2 * s));
            Some(Fraction(cos, sin))
        }
        _ => None,
    }
}

fn expand(e: &Expr, var: &SymbolId, poles: &mut Vec<Phase>) -> Option<Fraction> {
    match e {
        Expr::Int(i) => Fraction::number(i.to_i64()?.into(), 1),
        Expr::Rat(r) => Fraction::number(r.numer().to_i64()?.into(), r.denom().to_i64()?.into()),
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            let k = if args[0] == Expr::int(2) {
                3
            } else if args[0] == Expr::int(3) {
                2
            } else {
                return None;
            };
            Some(Fraction(
                Poly::term(0, k, 1)?.add(&Poly::term(0, -k, 1)?)?,
                Poly::scalar(1)?,
            ))
        }
        Expr::Func(kind, args) if args.len() == 1 => trig(*kind, &args[0], var, poles),
        Expr::Mul(v) | Expr::Add(v) if !v.is_empty() => {
            let multiply = matches!(e, Expr::Mul(_));
            let mut out = Fraction::number(i128::from(multiply), 1)?;
            for item in v {
                let b = expand(item, var, poles)?;
                out = if multiply { out.mul(&b)? } else { out.add(&b)? };
            }
            Some(out)
        }
        Expr::Pow(base, exp) => {
            let Expr::Int(k) = exp.as_ref() else {
                return None;
            };
            let count = k.to_i64().filter(|n| (1..=4).contains(n))?;
            let a = expand(base, var, poles)?;
            let mut out = a.clone();
            for _ in 1..count {
                out = out.mul(&a)?
            }
            Some(out)
        }
        _ => None,
    }
}
pub(crate) fn numerator(problem: &Expr, var: &SymbolId) -> Option<(Poly, Vec<Phase>)> {
    if problem.node_count() > 128 || problem.depth() > 20 {
        return None;
    }
    let Expr::Rel(RelOp::Eq, a, b) = problem else {
        return None;
    };
    let mut poles = vec![];
    let left = expand(a, var, &mut poles)?;
    let right = expand(b, var, &mut poles)?;
    let diff = left.add(&right.mul(&Fraction::number(-1, 1)?)?)?;
    Some((diff.0.shifted()?, poles))
}
