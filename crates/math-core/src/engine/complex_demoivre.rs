//! De Moivre `n`-th root sets for closed complex constants (`root(n, z)` / `sqrt(z)`).
//!
//! Emits the complete `n`-element `Answer::RootSet` over `BaseSet::Complex`:
//! roots with representable special angles and moduli are simplified
//! to exact rectangular `a + bi` form; other angles keep exact polar-trig form
//! `r^(1/n) * (cos(theta_k) + i * sin(theta_k))`.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, CalcKind, CalcLine, Completeness, Confidence, Expr, FuncKind, MathConst, Obligation,
    Root, StepDetail, StepKind, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::complex::{self, CVal};
use super::kernels::{KernelOutcome, KernelStep};

const MAX_ROOT_DEGREE: i64 = 12;

/// True when `input` is a bare complex `n`-th root `{root(n, z)}` or `{sqrt(z)}`
/// with constant radicand requiring De Moivre under `--complex`.
pub(crate) fn is_complex_nth_root(expr: &Expr) -> bool {
    // Route closed roots before checking the budget. Falling through to the
    // real solver would silently discard the other complex roots.
    matches!(expr, Expr::Func(FuncKind::Sqrt | FuncKind::Root, _)) && expr.free_symbols().is_empty()
}

/// Computes all `n` De Moivre `n`-th roots of a closed nonzero complex value `val`.
pub(crate) fn demoivre_roots_of_val(val: &CVal, n: i64) -> Result<Vec<Expr>, Unsupported> {
    if !(2..=MAX_ROOT_DEGREE).contains(&n) {
        return Err(Unsupported::OutOfScope("complex_unrepresentable"));
    }
    if val.re.is_zero() && val.im.is_zero() {
        return Ok(vec![Expr::int(0)]);
    }
    let (r_sq, phi_rat) = polar_sq_and_angle(val)?;
    let r_mod = exact_modulus_root(&r_sq, n)?;
    let roots = compute_demoivre_roots(&r_mod, &phi_rat, n)?;
    Ok(roots.into_iter().map(|r| r.expr).collect())
}
pub(crate) fn demoivre_kernel(problem: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if !is_complex_nth_root(problem) {
        return Ok(None);
    }
    let (n, z) = extract_nth_root(problem)
        .filter(|(degree, _)| (2..=MAX_ROOT_DEGREE).contains(degree))
        .ok_or(Unsupported::OutOfScope("complex_unrepresentable"))?;
    let val = complex::eval(z, 0)?;
    if val.re.is_zero() && val.im.is_zero() {
        return Ok(Some(zero_root_outcome(problem)));
    }
    let (r_sq, phi_rat) = polar_sq_and_angle(&val)?;
    let r_mod = exact_modulus_root(&r_sq, n)?;
    let r_expr = exact_modulus_root(&r_sq, 1)?;
    let phi_expr = pi_multiple_expr(&phi_rat)?;
    let roots = compute_demoivre_roots(&r_mod, &phi_rat, n)?;
    Ok(Some(build_demoivre_outcome(
        problem, r_expr, phi_expr, roots,
    )))
}

fn zero_root_outcome(problem: &Expr) -> KernelOutcome {
    let step = make_step(
        problem.clone(),
        Obligation::ComplexIdentity { check_polar: false },
        "complex_arith_eval",
        None,
    );
    KernelOutcome {
        step,
        answer: Some(Answer::RootSet {
            roots: vec![Root {
                expr: Expr::int(0),
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        }),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }
}

fn compute_demoivre_roots(r_mod: &Expr, phi_rat: &Rat, n: i64) -> Result<Vec<Root>, Unsupported> {
    let mut roots = Vec::with_capacity(n as usize);
    for k in 0..n {
        let theta_rat = phi_rat
            .checked_add(&Rat::from_i64(2 * k))
            .map_err(|_| Unsupported::OutOfScope("complex_angle_overflow"))?
            .checked_div(&Rat::from_i64(n))
            .map_err(|_| Unsupported::OutOfScope("complex_angle_overflow"))?;
        let reduced = reduce_angle_rat(&theta_rat)?;
        let root_expr = build_root_expr(r_mod, &reduced)?;
        roots.push(Root {
            expr: root_expr,
            multiplicity: 1,
        });
    }
    Ok(roots)
}

fn build_demoivre_outcome(
    problem: &Expr,
    r_expr: Expr,
    phi_expr: Expr,
    roots: Vec<Root>,
) -> KernelOutcome {
    let setup_lines = vec![
        CalcLine {
            kind: CalcKind::ExprChain,
            lhs: Some(Expr::Symbol(SymbolId::new("r"))),
            var: None,
            formula: None,
            chain: vec![r_expr],
            confidence: Confidence::Proved,
        },
        CalcLine {
            kind: CalcKind::ExprChain,
            lhs: Some(Expr::Symbol(SymbolId::new("φ"))),
            var: None,
            formula: None,
            chain: vec![phi_expr],
            confidence: Confidence::Proved,
        },
    ];
    let step0 = make_step(
        problem.clone(),
        Obligation::ComplexIdentity { check_polar: true },
        "complex_polar_form",
        Some(StepDetail::Calculations(setup_lines)),
    );
    let step1 = make_step(
        problem.clone(),
        Obligation::ComplexIdentity { check_polar: false },
        "complex_arith_eval",
        None,
    );
    KernelOutcome {
        step: step0,
        answer: Some(Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        }),
        guards: Vec::new(),
        extra_steps: vec![(None, step1)],
    }
}

fn make_step(
    after: Expr,
    obligation: Obligation,
    rule: &'static str,
    detail: Option<StepDetail>,
) -> KernelStep {
    KernelStep {
        after,
        obligation,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some(rule),
        detail,
        substeps: Vec::new(),
    }
}

pub(crate) fn extract_nth_root(expr: &Expr) -> Option<(i64, &Expr)> {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => Some((2, &args[0])),
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let degree = QuadSurd::try_from_expr(&args[0]).ok()??;
            if !degree.b().is_zero() || !degree.a().is_integer() {
                return None;
            }
            Some((degree.a().numer().to_i64()?, &args[1]))
        }
        _ => None,
    }
}

/// Returns `(r^2, phi/pi)` for `val = re + im*i` with exact rational `r^2` and
/// principal angle `phi ∈ (-pi, pi]` on the `pi/12` grid.
fn polar_sq_and_angle(val: &CVal) -> Result<(Rat, Rat), Unsupported> {
    let re2 = val.re.checked_mul(&val.re)?;
    let im2 = val.im.checked_mul(&val.im)?;
    let norm = re2.checked_add(&im2)?;
    if !norm.b().is_zero() || !norm.a().is_positive() {
        return Err(Unsupported::OutOfScope("complex_unrepresentable"));
    }
    let r_sq = norm.a().clone();
    let r = QuadSurd::from_sqrt_rat(&r_sq)?;
    let cos_v = val.re.checked_div(&r)?;
    let sin_v = val.im.checked_div(&r)?;
    let angle = special_angle_multiple(&cos_v, &sin_v)
        .ok_or(Unsupported::OutOfScope("complex_non_special_argument"))?;
    Ok((r_sq, angle))
}

fn special_angle_multiple(cos_v: &QuadSurd, sin_v: &QuadSurd) -> Option<Rat> {
    let zero = QuadSurd::from_rat(&Rat::zero());
    let one = QuadSurd::from_rat(&Rat::one());
    let neg_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    let half = QuadSurd::from_rat(&Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?);
    let neg_half = QuadSurd::from_rat(&Rat::new(Int::from_i64(-1), Int::from_i64(2)).ok()?);
    let s2_2 = QuadSurd::new(
        Rat::zero(),
        Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?,
        Int::from_i64(2),
    )
    .ok()?;
    let ns2_2 = QuadSurd::new(
        Rat::zero(),
        Rat::new(Int::from_i64(-1), Int::from_i64(2)).ok()?,
        Int::from_i64(2),
    )
    .ok()?;
    let s3_2 = QuadSurd::new(
        Rat::zero(),
        Rat::new(Int::from_i64(1), Int::from_i64(2)).ok()?,
        Int::from_i64(3),
    )
    .ok()?;
    let ns3_2 = QuadSurd::new(
        Rat::zero(),
        Rat::new(Int::from_i64(-1), Int::from_i64(2)).ok()?,
        Int::from_i64(3),
    )
    .ok()?;
    let table: [(QuadSurd, QuadSurd, i64, i64); 16] = [
        (one.clone(), zero.clone(), 0, 1),
        (s3_2.clone(), half.clone(), 1, 6),
        (s2_2.clone(), s2_2.clone(), 1, 4),
        (half.clone(), s3_2.clone(), 1, 3),
        (zero.clone(), one.clone(), 1, 2),
        (neg_half.clone(), s3_2.clone(), 2, 3),
        (ns2_2.clone(), s2_2.clone(), 3, 4),
        (ns3_2.clone(), half.clone(), 5, 6),
        (neg_one.clone(), zero.clone(), 1, 1),
        (ns3_2.clone(), neg_half.clone(), -5, 6),
        (ns2_2.clone(), ns2_2.clone(), -3, 4),
        (neg_half.clone(), ns3_2.clone(), -2, 3),
        (zero, neg_one, -1, 2),
        (half, ns3_2, -1, 3),
        (s2_2, ns2_2, -1, 4),
        (s3_2, neg_half, -1, 6),
    ];
    for (c, s, n, d) in table {
        if *cos_v == c && *sin_v == s {
            return Rat::new(Int::from_i64(n), Int::from_i64(d)).ok();
        }
    }
    None
}

/// Computes `r^(1/n) = (r^2)^(1/(2n))` as an exact canonical radical/rational expression.
fn exact_modulus_root(r_sq: &Rat, n: i64) -> Result<Expr, Unsupported> {
    let rad_expr = if r_sq.is_integer() {
        Expr::Int(r_sq.numer())
    } else {
        Expr::Rat(r_sq.clone())
    };
    let deg = 2 * n;
    // Simplify `r_sq^(1/2)` first when `r_sq` is a perfect rational square (`4 -> 2`).
    if let Ok(r_surd) = QuadSurd::from_sqrt_rat(r_sq)
        && r_surd.b().is_zero()
    {
        let r_val = r_surd.a();
        if n == 1 {
            return Ok(r_surd.to_expr());
        }
        if n % 2 == 0
            && let Ok(inner_surd) = QuadSurd::from_sqrt_rat(r_val)
            && inner_surd.b().is_zero()
        {
            let half_n = n / 2;
            let base = inner_surd.to_expr();
            if half_n == 1 {
                return Ok(base);
            }
            if half_n == 2 {
                return canon(&Expr::func(FuncKind::Sqrt, vec![base]));
            }
            return modulus_radical(half_n, base);
        }
        let r_base = r_surd.to_expr();
        if n == 2 {
            return canon(&Expr::func(FuncKind::Sqrt, vec![r_base]));
        }
        return modulus_radical(n, r_base);
    }
    modulus_radical(deg, rad_expr)
}

fn modulus_radical(degree: i64, base: Expr) -> Result<Expr, Unsupported> {
    let radical = Expr::func(FuncKind::Root, vec![Expr::int(degree), base]);
    let reduced = canon(&radical)?;
    // Keep one exact radical when partial factorization exceeds the rectangular field.
    Ok(if complex::eval(&reduced, 0).is_ok() {
        reduced
    } else {
        radical
    })
}

/// Reduces `theta/pi` into `[0, 2)` as an exact rational.
fn reduce_angle_rat(theta_over_pi: &Rat) -> Result<Rat, Unsupported> {
    let period = theta_over_pi
        .denom()
        .checked_mul(&Int::from_i64(2))
        .map_err(|_| Unsupported::OutOfScope("complex_angle_overflow"))?;
    let rem = theta_over_pi
        .numer()
        .checked_rem_euclid(&period)
        .map_err(|_| Unsupported::OutOfScope("complex_angle_overflow"))?;
    Rat::new(rem, theta_over_pi.denom())
        .map_err(|_| Unsupported::OutOfScope("complex_angle_overflow"))
}

fn build_root_expr(modulus: &Expr, angle_over_pi: &Rat) -> Result<Expr, Unsupported> {
    let higher_root_mod = matches!(modulus, Expr::Func(FuncKind::Root, _));

    if !higher_root_mod
        && matches!(angle_over_pi.denom().to_i64(), Some(1 | 2 | 3 | 4 | 6))
        && let (Some(c_val), Some(s_val)) = (
            super::m3_trig_angles::special_sin_cos_val(FuncKind::Cos, angle_over_pi),
            super::m3_trig_angles::special_sin_cos_val(FuncKind::Sin, angle_over_pi),
        )
    {
        let re = canon(&Expr::mul(vec![modulus.clone(), c_val]))?;
        let im = canon(&Expr::mul(vec![modulus.clone(), s_val]))?;
        let imag_part = canon(&Expr::mul(vec![im, Expr::constant(MathConst::I)]))?;
        return canon(&Expr::add(vec![re, imag_part]));
    }
    let angle = pi_multiple_expr(angle_over_pi)?;
    let cis = Expr::add(vec![
        Expr::func(FuncKind::Cos, vec![angle.clone()]),
        Expr::mul(vec![
            Expr::constant(MathConst::I),
            Expr::func(FuncKind::Sin, vec![angle]),
        ]),
    ]);
    if *modulus == Expr::int(1) {
        Ok(cis)
    } else {
        Ok(Expr::mul(vec![modulus.clone(), cis]))
    }
}

fn pi_multiple_expr(r: &Rat) -> Result<Expr, Unsupported> {
    if r.is_zero() {
        return Ok(Expr::int(0));
    }
    let pi = Expr::constant(MathConst::Pi);
    if r.is_one() {
        return Ok(pi);
    }
    let coeff = if r.is_integer() {
        Expr::Int(r.numer())
    } else {
        Expr::Rat(r.clone())
    };
    canon(&Expr::mul(vec![coeff, pi]))
}
