//! Vieta and completing-the-square quadratic step details.

use crate::ast::{
    Answer, AssignRole, CalcKind, CalcLine, Confidence, Expr, FuncKind, MathConst, Obligation,
    RelOp, Root, RuleId, Step, StepDetail, StepKind, SymbolId, Unsupported,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::eval_chain;
use super::kernels::KernelOutcome;
use super::m1_quad::{self, div, monic, one, step};
use super::m1_quad_steps::{calc_line, meta_symbols, root_meta_symbols, root_set};
use super::plan;
use super::poly_extract::{self, rat_expr};

pub(super) fn vieta(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    a: &Rat,
    b: &Rat,
    c: &Rat,
) -> Result<Option<KernelOutcome>, Unsupported> {
    // Vieta's rational-root plan only applies when exact rational roots exist.
    if m1_quad::rational_roots(a, b, c)?.is_none() {
        return Ok(None);
    }
    let (nb, nc) = (div(b, a)?, div(c, a)?);
    let syms = meta_symbols(current, problem, a_symbols(), 3);
    let (Some(a_sym), Some(b_sym), Some(c_sym)) = (syms.first(), syms.get(1), syms.get(2)) else {
        return Ok(None);
    };
    let x_syms = root_meta_symbols(current, problem, var);
    let (Some(x1), Some(x2)) = (x_syms.first(), x_syms.get(1)) else {
        return Ok(None);
    };
    let bindings = std::collections::BTreeMap::from([
        (a_sym.clone(), Expr::int(1)),
        (b_sym.clone(), rat_expr(&nb)),
        (c_sym.clone(), rat_expr(&nc)),
    ]);
    let sum_formula = neg_over(a_sym, b_sym);
    let sum_value = rat_expr(&nb.neg_val());
    let product_formula = Expr::mul(vec![
        Expr::Symbol(c_sym.clone()),
        Expr::pow(Expr::Symbol(a_sym.clone()), Expr::int(-1)),
    ]);
    let product_value = rat_expr(&nc);
    let detail = StepDetail::Calculations(vec![
        assign(
            AssignRole::VietaSum,
            Expr::add(vec![Expr::Symbol(x1.clone()), Expr::Symbol(x2.clone())]),
            eval_chain::subst_eval_chain(&sum_formula, &bindings, &sum_value),
        ),
        assign(
            AssignRole::VietaProduct,
            Expr::mul(vec![Expr::Symbol(x1.clone()), Expr::Symbol(x2.clone())]),
            eval_chain::subst_eval_chain(&product_formula, &bindings, &product_value),
        ),
    ]);
    let roots = quad_surd_roots(a, b, c)?;
    Ok(Some(one(
        step(
            "quad_vieta_monic",
            current.clone(),
            StepKind::Conclusion,
            Obligation::RootIsolation { degree: 2 },
            Vec::new(),
            Some(detail),
        ),
        Some(surd_root_set(&roots)),
    )))
}

fn assign(role: AssignRole, lhs: Expr, chain: Vec<Expr>) -> CalcLine {
    CalcLine {
        kind: CalcKind::Assign { role },
        lhs: Some(lhs),
        var: None,
        formula: None,
        chain,
        confidence: Confidence::Proved,
    }
}

fn neg_over(a_sym: &SymbolId, b_sym: &SymbolId) -> Expr {
    Expr::mul(vec![
        Expr::int(-1),
        Expr::Symbol(b_sym.clone()),
        Expr::pow(Expr::Symbol(a_sym.clone()), Expr::int(-1)),
    ])
}

fn a_symbols() -> &'static [&'static str] {
    &["a", "b", "c", "A", "B", "C", "c_2", "c_1", "c_0"]
}

fn half_and_rhs(a: &Rat, b: &Rat, c: &Rat) -> Result<(Rat, Rat, Rat), Unsupported> {
    let (_, nb, nc) = monic(a, b, c)?;
    let half = div(&nb, &Rat::from_i64(2))?;
    let half_sq = half.checked_mul(&half).map_err(poly_extract::num_error)?;
    let rhs = half_sq.checked_sub(&nc).map_err(poly_extract::num_error)?;
    Ok((half, half_sq, rhs))
}

pub(super) fn complete(
    current: &Expr,
    var: &SymbolId,
    a: &Rat,
    b: &Rat,
    c: &Rat,
) -> Result<Option<KernelOutcome>, Unsupported> {
    // Completing the square operates on a monic quadratic produced by normalization.
    let Some((a_curr, _, _)) = plan::quadratic_coefficients(current, var)? else {
        return Ok(None);
    };
    if !a_curr.is_one() {
        return Ok(None);
    }
    let (_, nb, nc) = monic(a, b, c)?;
    let (half, half_sq, rhs) = half_and_rhs(a, b, c)?;
    let base = if half.is_zero() {
        Expr::Symbol(var.clone())
    } else {
        Expr::add(vec![Expr::Symbol(var.clone()), rat_expr(&half)])
    };
    let after = Expr::rel(RelOp::Eq, Expr::pow(base, Expr::int(2)), rat_expr(&rhs));
    if crate::display_ast::expr_to_display(&after) == crate::display_ast::expr_to_display(current) {
        return Ok(None);
    }
    let line = calc_line(
        None,
        eval_chain::arith_eval_chain(
            &Expr::pow(rat_expr(&half), Expr::int(2)),
            &rat_expr(&half_sq),
        ),
    );
    let mut kernel = step(
        "quad_complete_square_step",
        after.clone(),
        StepKind::Transform,
        Obligation::EqAddSub,
        vec![rat_expr(&rhs)],
        Some(StepDetail::Calculations(vec![line])),
    );
    kernel.substeps =
        complete_substeps(current, var, &half, &half_sq, &nb, &nc, &after).unwrap_or_default();
    Ok(Some(one(kernel, None)))
}

fn complete_substeps(
    current: &Expr,
    var: &SymbolId,
    half: &Rat,
    half_sq: &Rat,
    nb: &Rat,
    nc: &Rat,
    after: &Expr,
) -> Option<Vec<Step>> {
    if half.is_zero() || nc.is_zero() {
        return None;
    }
    let square = Expr::pow(Expr::Symbol(var.clone()), Expr::int(2));
    let linear = Expr::mul(vec![rat_expr(nb), Expr::Symbol(var.clone())]);
    let moved = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![square.clone(), linear.clone()]),
        rat_expr(&nc.neg_val()),
    );
    let added = Expr::rel(
        RelOp::Eq,
        Expr::add(vec![square, linear, rat_expr(half_sq)]),
        Expr::add(vec![rat_expr(&nc.neg_val()), rat_expr(half_sq)]),
    );
    if same_display(current, &moved) || same_display(&moved, &added) || same_display(&added, after)
    {
        return None;
    }
    let detail = StepDetail::Calculations(vec![calc_line(
        None,
        eval_chain::arith_eval_chain(&Expr::pow(rat_expr(half), Expr::int(2)), &rat_expr(half_sq)),
    )]);
    Some(vec![
        complete_step(
            "move_const_right",
            current.clone(),
            moved.clone(),
            vec![rat_expr(nc)],
            None,
        ),
        complete_step(
            "quad_complete_add_half_sq",
            moved,
            added.clone(),
            Vec::new(),
            Some(detail),
        ),
        complete_step(
            "quad_complete_factor_square",
            added,
            after.clone(),
            Vec::new(),
            None,
        ),
    ])
}

fn complete_step(
    rule: &'static str,
    before: Expr,
    after: Expr,
    args: Vec<Expr>,
    detail: Option<StepDetail>,
) -> Step {
    let step = Step::transform(
        RuleId::new(rule),
        before,
        after,
        Obligation::EqAddSub,
        Confidence::Proved,
        args,
    );
    match detail {
        Some(detail) => step.with_detail(detail),
        None => step,
    }
}

fn same_display(left: &Expr, right: &Expr) -> bool {
    crate::display_ast::expr_to_display(left) == crate::display_ast::expr_to_display(right)
}

pub(super) fn complete_solve(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    a: &Rat,
    b: &Rat,
    c: &Rat,
    allow_complex: bool,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let (half, _, rhs) = half_and_rhs(a, b, c)?;
    if rhs.is_negative() {
        if allow_complex {
            return complete_solve_complex(current, problem, var, &half, &rhs);
        }
        return Ok(Some(one(
            step(
                "quad_complete_square_no_real",
                current.clone(),
                StepKind::Conclusion,
                Obligation::NoSolutionProof,
                Vec::new(),
                None,
            ),
            Some(Answer::NoSolution {
                base_set: crate::ast::BaseSet::Real,
            }),
        )));
    }
    let (_, nb, nc) = monic(a, b, c)?;
    let roots = quad_surd_roots(&Rat::one(), &nb, &nc)?;
    let (answer, lines) = complete_lines(current, problem, var, &half, &rhs, &roots);
    Ok(Some(one(
        step(
            "quad_complete_square_solve",
            current.clone(),
            StepKind::Conclusion,
            Obligation::RootIsolation { degree: 2 },
            roots.iter().map(|(root, _)| root.to_expr()).collect(),
            Some(StepDetail::Calculations(lines)),
        ),
        Some(answer),
    )))
}

fn complete_solve_complex(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    half: &Rat,
    rhs: &Rat,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let x_syms = root_meta_symbols(current, problem, var);
    let abs_rhs = rhs.neg_val();
    let imag_surd = QuadSurd::from_sqrt_rat(&abs_rhs)?;
    let zero_surd = QuadSurd::from_rat(&Rat::zero());
    let re_surd = QuadSurd::from_rat(&half.neg_val());
    let sqrt_rhs = Expr::func(FuncKind::Sqrt, vec![rat_expr(rhs)]);
    let imag_expr = super::complex::complex_expr(&zero_surd, &imag_surd);
    let mut sqrt_chain = vec![sqrt_rhs.clone()];
    if !abs_rhs.is_one() {
        sqrt_chain.push(Expr::mul(vec![
            Expr::func(FuncKind::Sqrt, vec![rat_expr(&abs_rhs)]),
            Expr::constant(MathConst::I),
        ]));
    }
    sqrt_chain.push(imag_expr);
    let plus_root = super::complex::complex_expr(&re_surd, &imag_surd);
    let minus_root = super::complex::complex_expr(&re_surd, &super::complex::neg_surd(&imag_surd)?);
    let neg_half = rat_expr(&half.neg_val());
    let plus_form = Expr::add(vec![neg_half.clone(), sqrt_rhs.clone()]);
    let minus_form = Expr::add(vec![
        neg_half,
        Expr::mul(vec![Expr::int(-1), sqrt_rhs.clone()]),
    ]);
    let lines = vec![
        calc_line(None, sqrt_chain),
        calc_line(
            x_syms.first().cloned().map(Expr::Symbol),
            vec![plus_form, plus_root.clone()],
        ),
        calc_line(
            x_syms.get(1).cloned().map(Expr::Symbol),
            vec![minus_form, minus_root.clone()],
        ),
    ];
    let answer = root_set(vec![
        Root {
            expr: plus_root.clone(),
            multiplicity: 1,
        },
        Root {
            expr: minus_root.clone(),
            multiplicity: 1,
        },
    ]);
    Ok(Some(one(
        step(
            "quad_complete_square_complex",
            current.clone(),
            StepKind::Conclusion,
            Obligation::RootIsolation { degree: 2 },
            vec![plus_root, minus_root],
            Some(StepDetail::Calculations(lines)),
        ),
        Some(answer),
    )))
}

fn complete_lines(
    current: &Expr,
    problem: &Expr,
    var: &SymbolId,
    half: &Rat,
    rhs: &Rat,
    roots: &[(QuadSurd, u8)],
) -> (Answer, Vec<CalcLine>) {
    let x_syms = root_meta_symbols(current, problem, var);
    let sqrt = Expr::func(FuncKind::Sqrt, vec![rat_expr(rhs)]);
    let mut lines = Vec::new();
    let mut answer_roots = Vec::new();
    for (index, (root, multiplicity)) in roots.iter().enumerate() {
        let radical = if index == 0 {
            sqrt.clone()
        } else {
            Expr::mul(vec![Expr::int(-1), sqrt.clone()])
        };
        let formula = Expr::add(vec![rat_expr(&half.neg_val()), radical]);
        lines.push(calc_line(
            x_syms.get(index).cloned().map(Expr::Symbol),
            eval_chain::arith_eval_chain(&formula, &root.to_expr()),
        ));
        answer_roots.push(Root {
            expr: root.to_expr(),
            multiplicity: *multiplicity,
        });
    }
    (root_set(answer_roots), lines)
}

fn quad_surd_roots(a: &Rat, b: &Rat, c: &Rat) -> Result<Vec<(QuadSurd, u8)>, Unsupported> {
    let discriminant = plan::discriminant(a, b, c)?;
    plan::quadratic_roots(a, b, &discriminant)
}

fn surd_root_set(roots: &[(QuadSurd, u8)]) -> Answer {
    root_set(
        roots
            .iter()
            .map(|(root, value)| Root {
                expr: root.to_expr(),
                multiplicity: *value,
            })
            .collect(),
    )
}

pub(super) fn factored(var: &SymbolId, a: &Rat, roots: &[(Rat, u8)]) -> Expr {
    let Some((scalar, factors)) = integer_factors(var, a, roots) else {
        return plan::factored_product(var, a, roots);
    };
    product_with_scalar(scalar, factors)
}

/// Absorbs each rational root denominator into an integer linear factor.
fn integer_factors(
    var: &SymbolId,
    a: &Rat,
    roots: &[(Rat, u8)],
) -> Option<(Option<Rat>, Vec<Expr>)> {
    let mut denominator = Rat::one();
    let mut factors = Vec::new();
    for (root, multiplicity) in roots {
        let root_denom = root.denom();
        let denom = Rat::from_int(root_denom.clone());
        for _ in 0..*multiplicity {
            denominator = denominator.checked_mul(&denom).ok()?;
        }
        let factor = m1_quad::integer_linear(var, root);
        match *multiplicity {
            1 => factors.push((root_denom, factor)),
            2 => factors.push((root_denom, Expr::pow(factor, Expr::int(2)))),
            _ => {
                for _ in 0..*multiplicity {
                    factors.push((root_denom.clone(), factor.clone()));
                }
            }
        }
    }
    // Higher-denominator factors lead, so integer coefficients read first.
    factors.sort_by(|(left, _), (right, _)| right.cmp(left));
    let factors = factors.into_iter().map(|(_, factor)| factor).collect();
    let scale = a.checked_div(&denominator).ok()?;
    if !scale.is_integer() {
        return None;
    }
    let scalar = (!scale.is_one()).then_some(scale);
    Some((scalar, factors))
}

fn product_with_scalar(scalar: Option<Rat>, factors: Vec<Expr>) -> Expr {
    let mut items = factors;
    if let Some(scalar) = scalar {
        items.insert(0, rat_expr(&scalar));
    }
    product_expr(items)
}

fn product_expr(mut factors: Vec<Expr>) -> Expr {
    factors.retain(|factor| !is_one_factor(factor));
    match factors.len() {
        0 => Expr::int(1),
        1 => factors.remove(0),
        _ => Expr::mul(factors),
    }
}

fn is_one_factor(expr: &Expr) -> bool {
    match expr {
        Expr::Int(value) => value.is_one(),
        Expr::Rat(value) => value.is_one(),
        _ => false,
    }
}
