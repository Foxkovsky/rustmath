//! High-precision adaptive Gauss-Legendre numerical fallback for closed
//! definite non-elementary integrals.
//!
//! Results are emitted with `Obligation::DefiniteIntegralCheck` and
//! independently re-evaluated and certified as `Confidence::Numeric` by
//! `verify::calc_verify`.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Expr, FuncKind, MathConst, Obligation, StepDetail,
    StepKind, SymbolId,
};
use crate::num::{Int, Rat};

use super::kernels::{KernelOutcome, KernelStep};

const GL_NODES: [f64; 4] = [
    0.183_434_642_495_649_8,
    0.525_532_409_916_329,
    0.796_666_477_413_626_7,
    0.960_289_856_497_536_3,
];
const GL_WEIGHTS: [f64; 4] = [
    0.362_683_783_378_362,
    0.313_706_645_877_887_3,
    0.222_381_034_453_374_5,
    0.101_228_536_290_376_3,
];

/// Evaluates a closed finite proper definite integral numerically when no
/// symbolic antiderivative exists.
pub(crate) fn numeric_definite(
    body: &Expr,
    var: &SymbolId,
    lower: &Expr,
    upper: &Expr,
) -> Option<KernelOutcome> {
    if !lower.free_symbols().is_empty()
        || !upper.free_symbols().is_empty()
        || body.free_symbols().iter().any(|s| s != var)
    {
        return None;
    }
    let a = eval_closed(lower)?;
    let b = eval_closed(upper)?;
    if !a.is_finite() || !b.is_finite() {
        return None;
    }
    if (a - b).abs() == 0.0 {
        return None;
    }
    let raw = if a < b {
        adaptive_gl(body, var, a, b, 0)?
    } else {
        -adaptive_gl(body, var, b, a, 0)?
    };
    if !raw.is_finite() || raw.abs() > 1e8 {
        return None;
    }
    let approx = round_to_decimal_rat(raw, 100_000_000)?;
    let detail = StepDetail::Calculations(vec![CalcLine {
        kind: CalcKind::ExprChain,
        lhs: Some(Expr::sym("I")),
        var: None,
        formula: None,
        chain: vec![approx.clone()],
        confidence: Confidence::Numeric,
    }]);
    let step = KernelStep {
        after: approx.clone(),
        rule: Some("integrate_definite"),
        obligation: Obligation::DefiniteIntegralCheck,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        detail: Some(detail),
        substeps: Vec::new(),
    };
    Some(KernelOutcome {
        step,
        answer: Some(Answer::Expr(approx)),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    })
}

fn round_to_decimal_rat(val: f64, scale: i64) -> Option<Expr> {
    let scaled = (val * scale as f64).round();
    if !scaled.is_finite() || scaled.abs() > i64::MAX as f64 / 2.0 {
        return None;
    }
    let r = Rat::new(Int::from_i64(scaled as i64), Int::from_i64(scale)).ok()?;
    Some(if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r)
    })
}

fn adaptive_gl(body: &Expr, var: &SymbolId, a: f64, b: f64, depth: usize) -> Option<f64> {
    let coarse = gl8(body, var, a, b)?;
    let mid = 0.5 * (a + b);
    if !(a < mid && mid < b) {
        return Some(coarse);
    }
    let fine = gl8(body, var, a, mid)? + gl8(body, var, mid, b)?;
    let tol = 1e-9 * (1.0 + fine.abs());
    if (fine - coarse).abs() <= tol {
        return Some(fine);
    }
    if depth >= 9 {
        return ((fine - coarse).abs() <= 1e-6 * (1.0 + fine.abs())).then_some(fine);
    }
    Some(adaptive_gl(body, var, a, mid, depth + 1)? + adaptive_gl(body, var, mid, b, depth + 1)?)
}

fn gl8(body: &Expr, var: &SymbolId, a: f64, b: f64) -> Option<f64> {
    let mid = 0.5 * (a + b);
    let half = 0.5 * (b - a);
    let mut sum = 0.0;
    for (&node, &weight) in GL_NODES.iter().zip(GL_WEIGHTS.iter()) {
        let l = eval_at(body, var, mid - half * node, 0)?;
        let r = eval_at(body, var, mid + half * node, 0)?;
        sum += weight * (l + r);
    }
    let out = half * sum;
    out.is_finite().then_some(out)
}

fn eval_closed(expr: &Expr) -> Option<f64> {
    let dummy = SymbolId::new("__closed");
    eval_at(expr, &dummy, 0.0, 0)
}

fn eval_at(expr: &Expr, var: &SymbolId, x: f64, depth: usize) -> Option<f64> {
    if depth > 64 {
        return None;
    }
    let val = match expr {
        Expr::Int(n) => n
            .to_i64()
            .map(|v| v as f64)
            .or_else(|| n.to_string().parse().ok())?,
        Expr::Rat(r) => {
            let num: f64 = r.numer().to_string().parse().ok()?;
            let den: f64 = r.denom().to_string().parse().ok()?;
            num / den
        }
        Expr::Const(MathConst::Pi) => std::f64::consts::PI,
        Expr::Const(MathConst::E) => std::f64::consts::E,
        Expr::Symbol(s) if s == var => x,
        Expr::Add(xs) => xs
            .iter()
            .try_fold(0.0, |acc, e| Some(acc + eval_at(e, var, x, depth + 1)?))?,
        Expr::Mul(xs) => xs
            .iter()
            .try_fold(1.0, |acc, e| Some(acc * eval_at(e, var, x, depth + 1)?))?,
        Expr::Pow(b, e) => eval_pow(b, e, var, x, depth + 1)?,
        Expr::Func(k, args) => eval_func(*k, args, var, x, depth + 1)?,
        _ => return None,
    };
    (val.is_finite() && val.abs() < 1e9).then_some(val)
}

fn eval_pow(b: &Expr, e: &Expr, var: &SymbolId, x: f64, depth: usize) -> Option<f64> {
    let bv = eval_at(b, var, x, depth)?;
    let ev = eval_at(e, var, x, depth)?;
    if bv < 0.0 {
        if let Some(r) = crate::canon::eval::as_rat(e) {
            let den = r.denom().to_i64()?;
            if den % 2 == 1 {
                let num = r.numer().to_i64()?;
                let root = (-bv).powf(1.0 / den as f64);
                let signed = if num % 2 == 0 {
                    root.powi(num as i32)
                } else {
                    -(root.powi(num as i32))
                };
                return signed.is_finite().then_some(signed);
            }
        }
        return None;
    }
    let out = bv.powf(ev);
    out.is_finite().then_some(out)
}

fn eval_func(kind: FuncKind, args: &[Expr], var: &SymbolId, x: f64, depth: usize) -> Option<f64> {
    let vals: Vec<f64> = args
        .iter()
        .map(|a| eval_at(a, var, x, depth))
        .collect::<Option<Vec<_>>>()?;
    let u = *vals.first()?;
    match kind {
        FuncKind::Sqrt => (u >= 0.0).then(|| u.sqrt()),
        FuncKind::Root => {
            let deg = vals.first()?.round();
            let rad = *vals.get(1)?;
            if deg <= 0.0 || (deg - *vals.first()?).abs() > 1e-12 {
                return None;
            }
            if rad < 0.0 {
                return ((deg as i64) % 2 == 1).then(|| -(-rad).powf(1.0 / deg));
            }
            Some(rad.powf(1.0 / deg))
        }
        FuncKind::Abs => Some(u.abs()),
        FuncKind::Ln => (u > 0.0).then(|| u.ln()),
        FuncKind::Log10 => (u > 0.0).then(|| u.log10()),
        FuncKind::Sin => Some(u.sin()),
        FuncKind::Cos => Some(u.cos()),
        FuncKind::Tan => (u.cos().abs() > 1e-12).then(|| u.tan()),
        FuncKind::Asin => (-1.0..=1.0).contains(&u).then(|| u.asin()),
        FuncKind::Acos => (-1.0..=1.0).contains(&u).then(|| u.acos()),
        FuncKind::Atan => Some(u.atan()),
        FuncKind::Sinh => Some(u.sinh()),
        FuncKind::Cosh => Some(u.cosh()),
        FuncKind::Tanh => Some(u.tanh()),
        _ => None,
    }
}
