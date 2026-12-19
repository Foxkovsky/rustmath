//! Bounded syntax of series terms, before cancellations or exponent rewrites.
use super::{UniPoly as P, total_polynomial};
use crate::ast::{Expr, FuncKind as F, MathConst, SymbolId};
type Rows = Vec<(&'static str, Expr)>;
pub(crate) enum Modulus {
    Geometric(Expr),
    Ratio(Expr),
    UnitPhase,
}
impl Modulus {
    pub(crate) fn parse(body: &Expr, var: &SymbolId) -> Option<Self> {
        let n = Expr::Symbol(var.clone());
        if let Expr::Pow(r, k) = body
            && **k == n
            && r.free_symbols().is_empty()
        {
            return Some(Self::Geometric(*r.clone()));
        }
        let (a, b) = fraction(body)?;
        if let Expr::Pow(r, k) = a
            && **k == n
            && r.free_symbols().is_empty()
            && let Expr::Mul(parts) = b
            && let [v, Expr::Pow(d, t)] = parts.as_slice()
            && *v == n
            && **t == n
            && literal(d)?.is_positive()
        {
            return Some(Self::Ratio(Expr::mul(vec![
                *r.clone(),
                Expr::pow(*d.clone(), Expr::int(-1)),
            ])));
        }
        let angle = Expr::func(F::Sqrt, vec![n.clone()]);
        let phase = Expr::add(vec![
            Expr::func(F::Cos, vec![angle.clone()]),
            Expr::mul(vec![
                Expr::Const(MathConst::I),
                Expr::func(F::Sin, vec![angle]),
            ]),
        ]);
        (*a == phase && *b == Expr::pow(n, Expr::int(2))).then_some(Self::UnitPhase)
    }
    pub(crate) fn rows(&self, v: &SymbolId, norm: Expr, sum: Option<&Expr>) -> (Rows, Rows) {
        let n = Expr::Symbol(v.clone());
        match self {
            Self::Geometric(r) => (
                vec![("r", r.clone()), ("|r|²", norm.clone())],
                sum.map_or_else(|| vec![("|r|²", norm)], |s| vec![("S", s.clone())]),
            ),
            Self::UnitPhase => (
                vec![("|a_n|", Expr::pow(n, Expr::int(-2)))],
                vec![("p", Expr::int(2))],
            ),
            Self::Ratio(_) => {
                let l = Expr::func(F::Sqrt, vec![norm]);
                let ratio = Expr::mul(vec![
                    l.clone(),
                    n.clone(),
                    Expr::pow(Expr::add(vec![n, Expr::int(1)]), Expr::int(-1)),
                ]);
                (vec![("r_n", ratio)], vec![("L", l)])
            }
        }
    }
}
use crate::num::Rat;

pub(crate) enum Tail {
    RootPower(Rat),
    Euler(Rat),
    ShiftedExp(Rat, Rat, Rat),
    Power(P, Rat),
    Weighted(F, P),
    SqrtDifference,
    LogDifference,
    Exponential,
    Pair(Rat, Rat),
}
fn num(a: &Rat) -> Expr {
    if a.is_integer() {
        Expr::Int(a.numer().clone())
    } else {
        Expr::Rat(a.clone())
    }
}
impl Tail {
    pub(crate) fn rows(&self, v: &SymbolId, m: i64, sum: Option<&Expr>) -> Option<(Rows, Rows)> {
        let n = Expr::Symbol(v.clone());
        let e = Expr::Const(MathConst::E);
        let inv = |a| Expr::pow(a, Expr::int(-1));
        let geo = |a: &Rat| Expr::pow(num(a), Expr::mul(vec![Expr::int(-1), n.clone()]));
        let last = |a| vec![("L", a)];
        Some(match self {
            Self::Exponential => (vec![("r", inv(e))], vec![("S", sum?.clone())]),
            Self::Pair(a, b) => (
                vec![("r₁", inv(num(a))), ("r₂", inv(num(b)))],
                vec![("S", sum?.clone())],
            ),
            Self::Euler(k) => {
                let root = Expr::pow(Expr::add(vec![Expr::int(1), inv(n.clone())]), n.clone());
                let scale = |a| {
                    if k.is_one() {
                        a
                    } else {
                        Expr::mul(vec![a, inv(num(k))])
                    }
                };
                (vec![("r_n", scale(root))], last(scale(e)))
            }
            Self::RootPower(k) => (
                vec![("a_n", Expr::pow(num(k), inv(n.clone())))],
                last(Expr::int(1)),
            ),
            Self::ShiftedExp(a, k, _) => {
                (vec![("b_n", geo(k)), ("n₀", Expr::int(m))], last(num(a)))
            }
            _ => return self.comparison(n),
        })
    }
    fn comparison(&self, n: Expr) -> Option<(Rows, Rows)> {
        let sub = |a, b| Expr::add(vec![a, Expr::mul(vec![Expr::int(-1), b])]);
        let inv = |a| Expr::pow(a, Expr::int(-1));
        Some(match self {
            Self::Power(p, t) => {
                let q = t
                    .checked_mul(&Rat::from_i64(i64::try_from(p.degree()?).ok()?))
                    .ok()?;
                (
                    vec![("b_n", Expr::pow(n.clone(), num(&q.neg_val())))],
                    vec![("L", Expr::int(1)), ("p", num(&q))],
                )
            }
            Self::Weighted(f, p) => {
                let d = i64::try_from(p.degree()?).ok()?;
                let log = *f == F::Ln;
                let q = if log && d > 1 {
                    Rat::from_i64(3).checked_div(&Rat::from_i64(2)).ok()?
                } else {
                    Rat::from_i64(d)
                };
                let l = if !log {
                    Expr::mul(vec![Expr::Const(MathConst::Pi), inv(Expr::int(2))])
                } else if d == 1 {
                    Expr::infinity()
                } else {
                    Expr::int(0)
                };
                (
                    vec![("b_n", Expr::pow(n.clone(), num(&q.neg_val())))],
                    vec![("L", l), ("p", num(&q))],
                )
            }
            Self::SqrtDifference | Self::LogDifference => {
                let big = Expr::sym("N");
                let sqrt = |x| Expr::func(F::Sqrt, vec![x]);
                let log = |x| Expr::func(F::Ln, vec![Expr::add(vec![x, Expr::int(1)])]);
                let a = |x| {
                    if matches!(self, Self::SqrtDifference) {
                        sqrt(x)
                    } else {
                        Expr::mul(vec![Expr::int(-1), log(x)])
                    }
                };
                (
                    vec![("a_n", sub(a(n.clone()), a(sub(n.clone(), Expr::int(1)))))],
                    vec![("S_N", a(big))],
                )
            }
            _ => return None,
        })
    }
}
pub(crate) fn fraction(e: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::Mul(parts) = e else { return None };
    let [a, Expr::Pow(b, k)] = parts.as_slice() else {
        return None;
    };
    (**k == Expr::int(-1)).then_some((a, b))
}
fn add(e: &Expr) -> Option<(&Expr, &Expr)> {
    let Expr::Add(parts) = e else { return None };
    let [a, b] = parts.as_slice() else {
        return None;
    };
    Some((a, b))
}
pub(crate) fn literal(e: &Expr) -> Option<Rat> {
    match e {
        Expr::Int(i) => Some(Rat::from_int(i.clone())),
        Expr::Rat(r) => Some(r.clone()),
        Expr::Mul(v) if matches!(v.as_slice(),[a,Expr::Int(_)] if *a==Expr::int(-1)) => {
            Some(literal(&v[1])?.neg_val())
        }
        _ => None,
    }
}
fn geometric(e: &Expr, n: &Expr) -> Option<Rat> {
    let (a, b) = fraction(e)?;
    let Expr::Pow(k, p) = b else { return None };
    (*a == Expr::int(1) && p.as_ref() == n).then_some(literal(k)?)
}
fn euler(e: &Expr, n: &Expr) -> bool {
    let Expr::Pow(b, k) = e else { return false };
    **k == Expr::pow(n.clone(), Expr::int(2))
        && matches!(add(b),Some((one,a)) if *one==Expr::int(1) && fraction(a)==Some((one,n)))
}
fn polynomial(e: &Expr, v: &SymbolId) -> Option<P> {
    if !total_polynomial(e) {
        return None;
    }
    P::from_expr(e, v).ok()?
}
pub(crate) fn parse(e: &Expr, v: &SymbolId) -> Option<Tail> {
    if e.node_count() > 72 {
        return None;
    }
    let n = Expr::Symbol(v.clone());
    if euler(e, &n) {
        return Some(Tail::Euler(Rat::one()));
    }
    match e {
        Expr::Pow(b, k)
            if **b == Expr::Const(MathConst::E)
                && **k == Expr::mul(vec![Expr::int(-1), n.clone()]) =>
        {
            Some(Tail::Exponential)
        }
        Expr::Pow(b, k) if fraction(k) == Some((&Expr::int(1), &n)) => {
            Some(Tail::RootPower(literal(b)?))
        }
        Expr::Add(_) => {
            let (a, b) = add(e)?;
            Some(Tail::Pair(geometric(a, &n)?, geometric(b, &n)?))
        }
        Expr::Func(F::Ln, args) if args.len() == 1 => {
            let (a, b) = fraction(&args[0])?;
            (*a == n && *b == Expr::add(vec![n, Expr::int(1)])).then_some(Tail::LogDifference)
        }
        Expr::Mul(parts) => {
            if let [a, b] = parts.as_slice()
                && euler(b, &n)
            {
                return Some(Tail::Euler(geometric(a, &n)?));
            }
            let (a, b) = fraction(e)?;
            quotient(a, b, v, &n)
        }
        _ => None,
    }
}
fn quotient(a: &Expr, b: &Expr, v: &SymbolId, n: &Expr) -> Option<Tail> {
    if let Expr::Func(kind @ (F::Ln | F::Atan), args) = a
        && args.as_slice() == std::slice::from_ref(n)
    {
        return Some(Tail::Weighted(*kind, polynomial(b, v)?));
    }
    let k = literal(a)?;
    if let Expr::Pow(p, t) = b
        && k.is_one()
        && matches!(t.as_ref(), Expr::Rat(_))
    {
        return Some(Tail::Power(polynomial(p, v)?, literal(t)?));
    }
    let (u, w) = add(b)?;
    if let Expr::Pow(base, t) = u
        && t.as_ref() == n
    {
        return Some(Tail::ShiftedExp(k, literal(base)?, literal(w)?));
    }
    if let (Expr::Func(F::Sqrt, l), Expr::Func(F::Sqrt, r)) = (u, w)
        && l.as_slice() == std::slice::from_ref(n)
        && r.len() == 1
        && k.is_one()
        && polynomial(&r[0], v)? == P::from_coeffs(vec![Rat::from_i64(-1), Rat::one()]).ok()?
    {
        return Some(Tail::SqrtDifference);
    }
    None
}
