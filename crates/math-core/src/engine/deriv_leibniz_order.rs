//! Higher-order closed-form differentiation via the General Leibniz Rule and partial fractions.
//!
//! Handles orders `MAX_DERIV_ORDER < order <= MAX_LEIBNIZ_ORDER` for:
//! - `P(x) * g(a*x + b)` where `deg(P) <= 4` and `g in {exp, sin, cos, sinh, cosh}`,
//! - proper rational functions `N(x) / D(x)` whose denominator splits into distinct linear factors.

#![forbid(unsafe_code)]

use crate::ast::{
    Answer, CalcKind, CalcLine, Confidence, Constraint, Expr, FuncKind, MAX_DERIV_ORDER, MathConst,
    Obligation, Step, StepDetail, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::canon::eval::rat_to_expr;
use crate::num::{Int, Rat};
use crate::poly::factor::factor_unipoly;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::kernels::{KernelOutcome, KernelStep};

/// Maximum closed-form derivative order supported via Leibniz / partial fractions.
pub(crate) const MAX_LEIBNIZ_ORDER: u8 = 100;
const MAX_POLY_DEG: usize = 4;
const MAX_LINEAR_POLES: usize = 3;

#[derive(Clone, Copy)]
enum BasisKind {
    Exp,
    Sin,
    Cos,
    Sinh,
    Cosh,
}

enum HigherForm {
    PolyBasis {
        poly: UniPoly,
        basis: BasisKind,
        a: Rat,
        b: Rat,
    },
    LinearRecip {
        /// `(residue c_i, a_i, b_i)` representing `sum c_i / (a_i*x + b_i)`.
        terms: Vec<(Rat, Rat, Rat)>,
    },
}

/// True when `body` admits a bounded closed-form `order`-th derivative for `order > MAX_DERIV_ORDER`.
pub(crate) fn supports(body: &Expr, var: &SymbolId, order: u8) -> bool {
    order > MAX_DERIV_ORDER && order <= MAX_LEIBNIZ_ORDER && classify_form(body, var).is_some()
}

/// Builds a verified step-by-step higher-order derivative for `order > MAX_DERIV_ORDER`.
pub(crate) fn build(body: &Expr, var: &SymbolId, order: u8) -> Result<KernelOutcome, Unsupported> {
    if order <= MAX_DERIV_ORDER || order > MAX_LEIBNIZ_ORDER {
        return Err(Unsupported::OutOfScope("deriv_order_budget"));
    }
    let Some(form) = classify_form(body, var) else {
        return Err(Unsupported::OutOfScope("deriv_order_budget"));
    };
    match form {
        HigherForm::PolyBasis { poly, basis, a, b } => {
            build_leibniz(&poly, basis, &a, &b, var, order)
        }
        HigherForm::LinearRecip { terms } => build_partial_recip(body, &terms, var, order),
    }
}

fn classify_form(body: &Expr, var: &SymbolId) -> Option<HigherForm> {
    if let Some(pb) = match_poly_basis(body, var) {
        return Some(pb);
    }
    match_linear_recip(body, var)
}

fn match_poly_basis(body: &Expr, var: &SymbolId) -> Option<HigherForm> {
    let mut factors = Vec::new();
    flatten_mul(body, &mut factors);
    let mut basis_hit: Option<(BasisKind, Rat, Rat)> = None;
    let mut poly_factors = Vec::new();
    for f in factors {
        if basis_hit.is_none()
            && let Some(hit) = match_basis_factor(f, var)
        {
            basis_hit = Some(hit);
        } else {
            poly_factors.push(f.clone());
        }
    }
    let (basis, a, b) = basis_hit?;
    let poly_expr = match poly_factors.len() {
        0 => Expr::int(1),
        1 => poly_factors.remove(0),
        _ => Expr::mul(poly_factors),
    };
    let poly = UniPoly::from_expr(&poly_expr, var).ok()??;
    if poly.degree().unwrap_or(0) > MAX_POLY_DEG {
        return None;
    }
    Some(HigherForm::PolyBasis { poly, basis, a, b })
}

fn flatten_mul<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Mul(items) = expr {
        for item in items {
            flatten_mul(item, out);
        }
    } else {
        out.push(expr);
    }
}

fn match_basis_factor(expr: &Expr, var: &SymbolId) -> Option<(BasisKind, Rat, Rat)> {
    let (kind, arg) = match expr {
        Expr::Pow(base, exp) if matches!(base.as_ref(), Expr::Const(MathConst::E)) => {
            (BasisKind::Exp, exp.as_ref())
        }
        Expr::Func(FuncKind::Sin, args) if args.len() == 1 => (BasisKind::Sin, &args[0]),
        Expr::Func(FuncKind::Cos, args) if args.len() == 1 => (BasisKind::Cos, &args[0]),
        Expr::Func(FuncKind::Sinh, args) if args.len() == 1 => (BasisKind::Sinh, &args[0]),
        Expr::Func(FuncKind::Cosh, args) if args.len() == 1 => (BasisKind::Cosh, &args[0]),
        _ => return None,
    };
    let lin = UniPoly::from_expr(arg, var).ok()??;
    if lin.degree() != Some(1) {
        return None;
    }
    let a = lin.coeff(1);
    let b = lin.coeff(0);
    if a.is_zero() || a.numer().abs() > Int::from_i64(10) || a.denom() > Int::from_i64(10) {
        return None;
    }
    Some((kind, a, b))
}

fn match_linear_recip(body: &Expr, var: &SymbolId) -> Option<HigherForm> {
    let form = extract_rational(body, var).ok()??;
    let deg_d = form.denom.degree()?;
    if deg_d == 0 || deg_d > MAX_LINEAR_POLES {
        return None;
    }
    if form.numer.degree().is_some_and(|dn| dn >= deg_d) {
        return None;
    }
    let factored = factor_unipoly(&form.denom).ok()?;
    let mut terms = Vec::with_capacity(factored.factors.len());
    let d_prime = form.denom.derivative().ok()?;
    for f in &factored.factors {
        if f.multiplicity != 1 || f.poly.degree() != Some(1) {
            return None;
        }
        let a = f.poly.coeff(1);
        let b = f.poly.coeff(0);
        if a.is_zero() || a.numer().abs() > Int::from_i64(10) || a.denom() > Int::from_i64(10) {
            return None;
        }
        let root = b.neg_val().checked_div(&a).ok()?;
        let n_val = form.numer.eval_rat(&root).ok()?;
        let dp_val = d_prime.eval_rat(&root).ok()?;
        if dp_val.is_zero() {
            return None;
        }
        // Residue for c / (a*x + b) = (c/a) / (x - root), so c = a * N(root) / D'(root).
        let residue = a.checked_mul(&n_val).ok()?.checked_div(&dp_val).ok()?;
        if !residue.is_zero() {
            terms.push((residue, a, b));
        }
    }
    (!terms.is_empty()).then_some(HigherForm::LinearRecip { terms })
}

fn build_leibniz(
    poly: &UniPoly,
    basis: BasisKind,
    a: &Rat,
    b: &Rat,
    var: &SymbolId,
    order: u8,
) -> Result<KernelOutcome, Unsupported> {
    let deg = poly.degree().unwrap_or(0);
    let max_k = deg.min(usize::from(order));
    let arg = linear_expr(a, b, var);
    let mut deriv_p = poly.clone();
    let mut raw_terms = Vec::new();
    let mut lines = Vec::new();
    let mut grouped: std::collections::BTreeMap<Expr, UniPoly> = std::collections::BTreeMap::new();
    for k in 0..=max_k {
        if !deriv_p.is_zero() {
            let binom = binomial_int(u64::from(order), k as u64);
            let p_expr = deriv_p.to_expr(var);
            let g_order = u32::from(order) - (k as u32);
            let (factor, core) = basis_nth_parts(basis, a, &arg, g_order)?;
            let g_expr = scaled_expr(&factor, core.clone());
            lines.push(CalcLine {
                kind: CalcKind::Deriv,
                lhs: None,
                var: Some(var.clone()),
                formula: Some(Expr::deriv(poly.to_expr(var), Some(var.clone()), k as u8)),
                chain: vec![p_expr.clone()],
                confidence: Confidence::Proved,
            });
            raw_terms.push(Expr::mul(vec![Expr::Int(binom.clone()), p_expr, g_expr]));
            let scale = factor
                .checked_mul(&Rat::from_int(binom))
                .map_err(|_| Unsupported::OutOfScope("deriv_order_budget"))?;
            let scaled_p = deriv_p.checked_scale(&scale)?;
            let entry = grouped.entry(core).or_insert_with(UniPoly::zero);
            *entry = entry.checked_add(&scaled_p)?;
        }
        deriv_p = deriv_p.derivative()?;
    }
    let raw = sum_vec(raw_terms);
    let simplified = canon(&collect_grouped_polys(grouped, var))?;
    let detail = (!lines.is_empty()).then_some(StepDetail::Calculations(lines));
    Ok(finalize_steps(
        raw,
        simplified,
        "deriv_product",
        detail,
        Vec::new(),
    ))
}

fn collect_grouped_polys(
    grouped: std::collections::BTreeMap<Expr, UniPoly>,
    var: &SymbolId,
) -> Expr {
    let collected: Vec<Expr> = grouped
        .into_iter()
        .filter(|(_, p)| !p.is_zero())
        .map(|(core, p)| {
            if p.degree() == Some(0) && p.coeff(0).is_one() {
                core
            } else {
                Expr::mul(vec![p.to_expr(var), core])
            }
        })
        .collect();
    sum_vec(collected)
}

fn build_partial_recip(
    body: &Expr,
    terms: &[(Rat, Rat, Rat)],
    var: &SymbolId,
    order: u8,
) -> Result<KernelOutcome, Unsupported> {
    let fact_n = factorial_int(u64::from(order));
    let sign_n = if order.is_multiple_of(2) {
        Int::one()
    } else {
        Int::from_i64(-1)
    };
    let mut split_parts = Vec::with_capacity(terms.len());
    let mut deriv_parts = Vec::with_capacity(terms.len());
    let mut guards = Vec::with_capacity(terms.len());
    for (c, a, b) in terms {
        let lin = linear_expr(a, b, var);
        guards.push(Constraint::non_zero(lin.clone()));
        split_parts.push(Expr::mul(vec![
            rat_to_expr(c),
            Expr::pow(lin.clone(), Expr::int(-1)),
        ]));
        let a_pow = a
            .checked_pow(i32::from(order))
            .map_err(|_| Unsupported::OutOfScope("deriv_order_budget"))?;
        let coeff = c
            .checked_mul(&Rat::from_int(sign_n.clone()))
            .and_then(|v| v.checked_mul(&Rat::from_int(fact_n.clone())))
            .and_then(|v| v.checked_mul(&a_pow))
            .map_err(|_| Unsupported::OutOfScope("deriv_order_budget"))?;
        deriv_parts.push(Expr::mul(vec![
            rat_to_expr(&coeff),
            Expr::pow(lin, Expr::int(-(i64::from(order) + 1))),
        ]));
    }
    let split_expr = sum_vec(split_parts);
    let raw = sum_vec(deriv_parts);
    let simplified = canon(&raw)?;
    let detail = Some(StepDetail::Calculations(vec![CalcLine {
        kind: CalcKind::ExprChain,
        lhs: Some(body.clone()),
        var: Some(var.clone()),
        formula: None,
        chain: vec![split_expr],
        confidence: Confidence::Proved,
    }]));
    Ok(finalize_steps(
        raw,
        simplified,
        "deriv_higher_order",
        detail,
        guards,
    ))
}

fn finalize_steps(
    raw: Expr,
    simplified: Expr,
    rule: &'static str,
    detail: Option<StepDetail>,
    guards: Vec<Constraint>,
) -> KernelOutcome {
    let distinct = raw != simplified
        && !crate::verify::is_no_op(&raw, &simplified)
        && crate::display_ast::expr_to_display(&raw)
            != crate::display_ast::expr_to_display(&simplified);
    let first = KernelStep {
        after: if distinct { raw } else { simplified.clone() },
        obligation: Obligation::DerivativeCheck,
        args: Vec::new(),
        kind: Step::default_kind_for(&Obligation::DerivativeCheck),
        rule: Some(rule),
        detail,
        substeps: Vec::new(),
    };
    let extra_steps = if distinct {
        vec![(
            None,
            KernelStep {
                after: simplified.clone(),
                obligation: Obligation::DerivativeCheck,
                args: Vec::new(),
                kind: Step::default_kind_for(&Obligation::DerivativeCheck),
                rule: Some("deriv_simplify"),
                detail: None,
                substeps: Vec::new(),
            },
        )]
    } else {
        Vec::new()
    };
    KernelOutcome {
        step: first,
        answer: Some(Answer::Expr(simplified)),
        guards,
        extra_steps,
    }
}

fn basis_nth_parts(
    basis: BasisKind,
    a: &Rat,
    arg: &Expr,
    n: u32,
) -> Result<(Rat, Expr), Unsupported> {
    let a_pow = a
        .checked_pow(i32::try_from(n).map_err(|_| Unsupported::OutOfScope("deriv_order_budget"))?)
        .map_err(|_| Unsupported::OutOfScope("deriv_order_budget"))?;
    let (sign, core) = match basis {
        BasisKind::Exp => (1i64, Expr::pow(Expr::constant(MathConst::E), arg.clone())),
        BasisKind::Sin => match n % 4 {
            0 => (1, Expr::func(FuncKind::Sin, vec![arg.clone()])),
            1 => (1, Expr::func(FuncKind::Cos, vec![arg.clone()])),
            2 => (-1, Expr::func(FuncKind::Sin, vec![arg.clone()])),
            _ => (-1, Expr::func(FuncKind::Cos, vec![arg.clone()])),
        },
        BasisKind::Cos => match n % 4 {
            0 => (1, Expr::func(FuncKind::Cos, vec![arg.clone()])),
            1 => (-1, Expr::func(FuncKind::Sin, vec![arg.clone()])),
            2 => (-1, Expr::func(FuncKind::Cos, vec![arg.clone()])),
            _ => (1, Expr::func(FuncKind::Sin, vec![arg.clone()])),
        },
        BasisKind::Sinh => (
            1,
            Expr::func(
                if n.is_multiple_of(2) {
                    FuncKind::Sinh
                } else {
                    FuncKind::Cosh
                },
                vec![arg.clone()],
            ),
        ),
        BasisKind::Cosh => (
            1,
            Expr::func(
                if n.is_multiple_of(2) {
                    FuncKind::Cosh
                } else {
                    FuncKind::Sinh
                },
                vec![arg.clone()],
            ),
        ),
    };
    let factor = if sign < 0 { a_pow.neg_val() } else { a_pow };
    Ok((factor, core))
}

fn scaled_expr(factor: &Rat, core: Expr) -> Expr {
    if factor.is_one() {
        core
    } else {
        Expr::mul(vec![rat_to_expr(factor), core])
    }
}

fn linear_expr(a: &Rat, b: &Rat, var: &SymbolId) -> Expr {
    let x_term = if a.is_one() {
        Expr::Symbol(var.clone())
    } else {
        Expr::mul(vec![rat_to_expr(a), Expr::Symbol(var.clone())])
    };
    if b.is_zero() {
        x_term
    } else {
        Expr::add(vec![x_term, rat_to_expr(b)])
    }
}

fn sum_vec(mut items: Vec<Expr>) -> Expr {
    match items.len() {
        0 => Expr::int(0),
        1 => items.remove(0),
        _ => Expr::add(items),
    }
}

fn binomial_int(n: u64, k: u64) -> Int {
    let k = k.min(n - k);
    let mut acc = Int::one();
    for i in 0..k {
        let num = Int::from_i64((n - i) as i64);
        let den = Int::from_i64((i + 1) as i64);
        if let Ok(prod) = acc.checked_mul(&num)
            && let Ok(Some(q)) = prod.checked_div_exact(&den)
        {
            acc = q;
        }
    }
    acc
}

fn factorial_int(n: u64) -> Int {
    let mut acc = Int::one();
    for i in 2..=n {
        if let Ok(prod) = acc.checked_mul(&Int::from_i64(i as i64)) {
            acc = prod;
        }
    }
    acc
}
