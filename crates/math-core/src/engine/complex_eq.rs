#![forbid(unsafe_code)]
//! Complex-coefficient polynomial, shifted binomial, biquadratic/trinomial, and
//! modulus equation solvers under `BaseSet::Complex`.

use std::collections::BTreeMap;

use crate::ast::{
    Answer, BaseSet, CalcKind, CalcLine, Completeness, Confidence, Expr, Obligation, Root,
    StepDetail, StepKind, SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::complex::{self, CVal, norm_surd, rect_expr};
use super::complex_demoivre::demoivre_roots_of_val;
use super::complex_eq_util::{
    MAX_DEG, c_one, c_rat, c_zero, complex_sqrt_exact, contains_abs, contains_real_only_non_abs,
    cpoly_degree, extract_equation_cpoly, extract_shifted_binomial, is_c_zero, parse_modulus_eq,
};
use super::kernels::{KernelOutcome, KernelStep};

/// True when `input` is a single-variable complex polynomial or modulus equation
/// solvable by `solve_complex_eq` under `--complex`.
pub(crate) fn is_supported_complex_eq(input: &Expr, var: &SymbolId) -> bool {
    let syms = input.free_symbols();
    if syms.len() != 1 || !syms.contains(var) {
        return false;
    }
    if parse_modulus_eq(input, var).is_some() {
        return true;
    }
    if contains_abs(input, 0) || contains_real_only_non_abs(input, 0) {
        return false;
    }
    let Some(poly) = extract_equation_cpoly(input, var) else {
        return false;
    };
    let Some(deg) = cpoly_degree(&poly) else {
        return false;
    };
    (1..=MAX_DEG).contains(&deg)
}

/// Solves complex-coefficient quadratics, shifted binomials `(z - c)^n = w`,
/// trinomials `a*z^(2k) + b*z^k + c = 0`, and modulus equations `a*|z| + b*z = c`.
pub(crate) fn solve_complex_eq(
    problem: &Expr,
    current: &Expr,
    var: &SymbolId,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if let Some((a, b, c)) = parse_modulus_eq(problem, var) {
        return solve_modulus_eq(current, &a, &b, &c);
    }
    if let Some((shift, n, rhs)) = extract_shifted_binomial(problem, var) {
        return solve_shifted_binomial(current, &shift, n, &rhs);
    }
    let Some(poly) = extract_equation_cpoly(problem, var) else {
        return Ok(None);
    };
    let Some(deg) = cpoly_degree(&poly) else {
        return Ok(None);
    };
    if deg == 1 {
        return solve_linear(current, &poly);
    }
    if deg == 2 {
        return solve_quadratic(current, &poly);
    }
    if deg <= MAX_DEG && deg.is_multiple_of(2) {
        let k = deg / 2;
        if poly.keys().all(|&d| d == 0 || d == k || d == deg) {
            return solve_trinomial(current, &poly, k);
        }
    }
    if deg <= MAX_DEG && poly.keys().all(|&d| d == 0 || d == deg) {
        let lead = poly.get(&deg).cloned().unwrap_or_else(c_one);
        let c0 = poly.get(&0).cloned().unwrap_or_else(c_zero);
        let rhs = c_zero().sub(&c0)?.mul(&lead.inverse()?)?;
        return solve_shifted_binomial(current, &c_zero(), deg as i64, &rhs);
    }
    Ok(None)
}

fn solve_linear(
    current: &Expr,
    poly: &BTreeMap<usize, CVal>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let a = poly.get(&1).cloned().unwrap_or_else(c_zero);
    let b = poly.get(&0).cloned().unwrap_or_else(c_zero);
    let root = c_zero().sub(&b)?.mul(&a.inverse()?)?;
    let expr = rect_expr(&root)?;
    let answer = Answer::RootSet {
        roots: vec![Root {
            expr: expr.clone(),
            multiplicity: 1,
        }],
        completeness: Completeness::Complete,
    };
    Ok(Some(two_step_roots(
        current,
        "complex_group_parts",
        vec![calc_line("z", expr)],
        1,
        answer,
    )))
}

fn solve_quadratic(
    current: &Expr,
    poly: &BTreeMap<usize, CVal>,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let a = poly.get(&2).cloned().unwrap_or_else(c_zero);
    let b = poly.get(&1).cloned().unwrap_or_else(c_zero);
    let c = poly.get(&0).cloned().unwrap_or_else(c_zero);
    let disc = b.mul(&b)?.sub(&c_rat(4).mul(&a)?.mul(&c)?)?;
    let Some(sqrt_d) = complex_sqrt_exact(&disc) else {
        return Ok(None);
    };
    let inv_2a = c_rat(2).mul(&a)?.inverse()?;
    let neg_b = c_zero().sub(&b)?;
    let z1 = neg_b.add(&sqrt_d)?.mul(&inv_2a)?;
    let z2 = neg_b.sub(&sqrt_d)?.mul(&inv_2a)?;
    let roots = if z1.re == z2.re && z1.im == z2.im {
        vec![Root {
            expr: rect_expr(&z1)?,
            multiplicity: 2,
        }]
    } else {
        vec![
            Root {
                expr: rect_expr(&z1)?,
                multiplicity: 1,
            },
            Root {
                expr: rect_expr(&z2)?,
                multiplicity: 1,
            },
        ]
    };
    let lines = vec![
        calc_line("D", rect_expr(&disc)?),
        calc_line("δ", rect_expr(&sqrt_d)?),
    ];
    Ok(Some(two_step_roots(
        current,
        "complex_quad_formula",
        lines,
        2,
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        },
    )))
}

fn solve_shifted_binomial(
    current: &Expr,
    shift: &CVal,
    n: i64,
    rhs: &CVal,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let degree = u8::try_from(n).map_err(|_| Unsupported::OutOfScope("complex_unrepresentable"))?;
    let shift_expr = rect_expr(shift)?;
    let roots = if is_c_zero(rhs) {
        vec![Root {
            expr: shift_expr,
            multiplicity: degree,
        }]
    } else {
        let raw_roots = demoivre_roots_of_val(rhs, n)?;
        let is_zero_shift = is_c_zero(shift);
        let mut out = Vec::with_capacity(raw_roots.len());
        for r in raw_roots {
            let shifted = if is_zero_shift {
                r
            } else if let Ok(v) = complex::eval(&r, 0) {
                rect_expr(&v.add(shift)?)?
            } else {
                return Ok(None);
            };
            out.push(Root {
                expr: shifted,
                multiplicity: 1,
            });
        }
        out
    };
    Ok(Some(two_step_roots(
        current,
        "complex_polar_form",
        vec![calc_line("w", rect_expr(rhs)?)],
        degree,
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        },
    )))
}

fn solve_trinomial(
    current: &Expr,
    poly: &BTreeMap<usize, CVal>,
    k: usize,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let a = poly.get(&(2 * k)).cloned().unwrap_or_else(c_zero);
    let b = poly.get(&k).cloned().unwrap_or_else(c_zero);
    let c = poly.get(&0).cloned().unwrap_or_else(c_zero);
    let disc = b.mul(&b)?.sub(&c_rat(4).mul(&a)?.mul(&c)?)?;
    let Some(sqrt_d) = complex_sqrt_exact(&disc) else {
        return Ok(None);
    };
    let inv_2a = c_rat(2).mul(&a)?.inverse()?;
    let neg_b = c_zero().sub(&b)?;
    let w1 = neg_b.add(&sqrt_d)?.mul(&inv_2a)?;
    let w2 = neg_b.sub(&sqrt_d)?.mul(&inv_2a)?;
    let k_u8 = u8::try_from(k).map_err(|_| Unsupported::OutOfScope("complex_unrepresentable"))?;
    let same_w = w1.re == w2.re && w1.im == w2.im;
    let mut roots = Vec::new();
    if !push_kth_roots(&mut roots, &w1, k_u8, if same_w { 2 } else { 1 })? {
        return Ok(None);
    }
    if !same_w && !push_kth_roots(&mut roots, &w2, k_u8, 1)? {
        return Ok(None);
    }
    let lines = vec![
        calc_line("w_1", rect_expr(&w1)?),
        calc_line("w_2", rect_expr(&w2)?),
    ];
    let deg =
        u8::try_from(2 * k).map_err(|_| Unsupported::OutOfScope("complex_unrepresentable"))?;
    Ok(Some(two_step_roots(
        current,
        "complex_poly_factor",
        lines,
        deg,
        Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        },
    )))
}

fn push_kth_roots(
    out: &mut Vec<Root>,
    w: &CVal,
    k: u8,
    branch_mult: u8,
) -> Result<bool, Unsupported> {
    if is_c_zero(w) {
        out.push(Root {
            expr: Expr::int(0),
            multiplicity: k.saturating_mul(branch_mult),
        });
        return Ok(true);
    }
    for r in demoivre_roots_of_val(w, i64::from(k))? {
        if branch_mult > 1 && complex::eval(&r, 0).is_err() {
            return Ok(false);
        }
        out.push(Root {
            expr: r,
            multiplicity: branch_mult,
        });
    }
    Ok(true)
}

fn solve_modulus_eq(
    current: &Expr,
    a: &Rat,
    b: &Rat,
    c: &CVal,
) -> Result<Option<KernelOutcome>, Unsupported> {
    if c.re.is_zero() {
        return Ok(None);
    }
    let (b_s, a_s) = (QuadSurd::from_rat(b), QuadSurd::from_rat(a));
    let y = c.im.checked_div(&b_s)?;
    let ay = a_s.checked_mul(&y)?;
    let num =
        c.re.checked_mul(&c.re)?
            .checked_sub(&ay.checked_mul(&ay)?)?;
    let den = QuadSurd::from_rat(&Rat::from_i64(2))
        .checked_mul(&b_s)?
        .checked_mul(&c.re)?;
    let x = num.checked_div(&den)?;
    let z = CVal::new(x.clone(), y.clone());
    let norm = norm_surd(&z)?;
    if !norm.b().is_zero() {
        return Ok(None);
    }
    let abs_z = QuadSurd::from_sqrt_rat(norm.a())?;
    let lhs_re = a_s
        .checked_mul(&abs_z)?
        .checked_add(&b_s.checked_mul(&x)?)?;
    let lines = vec![calc_line("x", x.to_expr()), calc_line("y", y.to_expr())];
    if lhs_re != c.re {
        return Ok(Some(modulus_no_solution(current, lines)));
    }
    let answer = Answer::RootSet {
        roots: vec![Root {
            expr: rect_expr(&z)?,
            multiplicity: 1,
        }],
        completeness: Completeness::Complete,
    };
    Ok(Some(two_step_roots(
        current,
        "complex_group_parts",
        lines,
        1,
        answer,
    )))
}

fn modulus_no_solution(current: &Expr, lines: Vec<CalcLine>) -> KernelOutcome {
    let step0 = KernelStep {
        after: current.clone(),
        obligation: Obligation::EqAddSub,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some("complex_group_parts"),
        detail: Some(StepDetail::Calculations(lines)),
        substeps: Vec::new(),
    };
    let step1 = KernelStep {
        after: current.clone(),
        obligation: Obligation::NoSolutionProof,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some("complex_poly_roots"),
        detail: None,
        substeps: Vec::new(),
    };
    KernelOutcome {
        step: step0,
        answer: Some(Answer::NoSolution {
            base_set: BaseSet::Complex,
        }),
        guards: Vec::new(),
        extra_steps: vec![(None, step1)],
    }
}

fn two_step_roots(
    current: &Expr,
    setup_rule: &'static str,
    lines: Vec<CalcLine>,
    degree: u8,
    answer: Answer,
) -> KernelOutcome {
    let step0 = KernelStep {
        after: current.clone(),
        obligation: Obligation::EqAddSub,
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some(setup_rule),
        detail: Some(StepDetail::Calculations(lines)),
        substeps: Vec::new(),
    };
    let step1 = KernelStep {
        after: current.clone(),
        obligation: Obligation::RootIsolation { degree },
        args: Vec::new(),
        kind: StepKind::Conclusion,
        rule: Some("complex_poly_roots"),
        detail: None,
        substeps: Vec::new(),
    };
    KernelOutcome {
        step: step0,
        answer: Some(answer),
        guards: Vec::new(),
        extra_steps: vec![(None, step1)],
    }
}

fn calc_line(label: &str, value: Expr) -> CalcLine {
    CalcLine {
        kind: CalcKind::ExprChain,
        lhs: Some(Expr::Symbol(SymbolId::new(label))),
        var: None,
        formula: None,
        chain: vec![value],
        confidence: Confidence::Proved,
    }
}
