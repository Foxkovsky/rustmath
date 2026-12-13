//! Factored higher-degree complex polynomial steps with per-factor sub-proofs.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::ast::{
    Answer, BaseSet, BranchConnector, CaseItem, CaseSplitKind, Completeness, Confidence,
    Constraint, Domain, Expr, MethodId, Obligation, RelOp, Root, RuleId, Step, StepDetail,
    StepKind, SubProof, SubProofRole, SymbolId, Unsupported,
};
use crate::poly::factor::{Factorization, factor_unipoly};
use crate::poly::unipoly::UniPoly;

use super::complex_quad_steps::{
    assemble_with_guards, build_quadratic, conclusion, distinct, transform,
};
use super::complex_roots::quad_roots;
use super::kernels::KernelOutcome;
use super::poly_extract::{num_error, rat_expr};

/// Factors degree `>= 3` polynomials over `Q` and emits per-factor complex sub-proofs.
pub(super) fn build_higher_degree(
    poly: &UniPoly,
    var: &SymbolId,
    current: &Expr,
    guards: Vec<Constraint>,
    obligation: Obligation,
    answer: Answer,
) -> Result<Option<KernelOutcome>, Unsupported> {
    let factorization = factor_unipoly(poly)?;
    if factorization.factors.len() < 2
        && factorization
            .factors
            .first()
            .is_none_or(|f| f.multiplicity <= 1)
    {
        return Ok(None);
    }
    let mut steps = Vec::new();
    let mut state = current.clone();
    let std_eq = Expr::rel(RelOp::Eq, poly.to_expr(var), Expr::int(0));
    if distinct(&state, &std_eq) {
        steps.push(transform(
            "quad_standard_form",
            std_eq.clone(),
            Obligation::EqAddSub,
            Vec::new(),
        ));
        state = std_eq;
    }
    let factored_eq = Expr::rel(
        RelOp::Eq,
        factored_poly_expr(&factorization, var),
        Expr::int(0),
    );
    if distinct(&state, &factored_eq) {
        steps.push(transform(
            "complex_poly_factor",
            factored_eq.clone(),
            Obligation::EqAddSub,
            Vec::new(),
        ));
        state = factored_eq;
    }
    let detail = build_factor_cases(&factorization, var)?;
    steps.push(conclusion(
        "complex_poly_roots",
        state,
        obligation,
        Vec::new(),
        detail,
    ));
    Ok(assemble_with_guards(steps, answer, guards))
}

fn build_factor_cases(
    factorization: &Factorization,
    var: &SymbolId,
) -> Result<Option<StepDetail>, Unsupported> {
    let mut items = Vec::new();
    let mut multiplicities = Vec::new();
    for factor in &factorization.factors {
        let Some(deg) = factor.poly.degree() else {
            continue;
        };
        if deg == 0 || deg > 2 {
            return Ok(None);
        }
        let Ok(mult) = u8::try_from(factor.multiplicity) else {
            return Ok(None);
        };
        let factor_eq = Expr::rel(RelOp::Eq, factor.poly.to_expr(var), Expr::int(0));
        let subproof = factor_subproof(&factor.poly, var, factor_eq)?;
        items.push(CaseItem::Branch {
            guard: None,
            subproof: Box::new(subproof),
        });
        multiplicities.push(mult);
    }
    if items.is_empty() {
        return Ok(None);
    }
    Ok(Some(StepDetail::CaseSplit {
        kind: CaseSplitKind::ZeroProduct { multiplicities },
        connector: BranchConnector::Or,
        items,
    }))
}

fn complex_domain() -> Domain {
    Domain {
        constraints: BTreeSet::new(),
        base_set: BaseSet::Complex,
    }
}

fn factor_subproof(
    poly: &UniPoly,
    var: &SymbolId,
    factor_eq: Expr,
) -> Result<SubProof, Unsupported> {
    if poly.degree() == Some(1) {
        return linear_factor_subproof(poly, var, factor_eq);
    }
    let raw_roots = quad_roots(poly)?;
    let answer = Answer::RootSet {
        roots: raw_roots
            .into_iter()
            .map(|(expr, multiplicity)| Root { expr, multiplicity })
            .collect(),
        completeness: Completeness::Complete,
    };
    let outcome = build_quadratic(
        poly,
        var,
        &factor_eq,
        &factor_eq,
        Vec::new(),
        Obligation::RootIsolation { degree: 2 },
        answer.clone(),
    )?;
    let steps = outcome.map_or_else(Vec::new, |out| materialize_steps(&factor_eq, out));
    Ok(SubProof {
        role: SubProofRole::FactorBranch,
        problem: factor_eq,
        method: MethodId::ComplexPolyRoots,
        target_vars: vec![var.clone()],
        domain: complex_domain(),
        steps,
        answer,
        confidence: Confidence::Proved,
    })
}

fn linear_factor_subproof(
    poly: &UniPoly,
    var: &SymbolId,
    factor_eq: Expr,
) -> Result<SubProof, Unsupported> {
    let root = poly
        .coeff(0)
        .neg_val()
        .checked_div(&poly.coeff(1))
        .map_err(num_error)?;
    let root_expr = rat_expr(&root);
    let after = Expr::rel(RelOp::Eq, Expr::Symbol(var.clone()), root_expr.clone());
    let step = Step::conclusion(
        RuleId::new("linear_isolate"),
        factor_eq.clone(),
        after,
        Obligation::RootIsolation { degree: 1 },
        Confidence::Proved,
        vec![root_expr.clone()],
    );
    Ok(SubProof {
        role: SubProofRole::FactorBranch,
        problem: factor_eq,
        method: MethodId::LinearStandard,
        target_vars: vec![var.clone()],
        domain: complex_domain(),
        steps: vec![step],
        answer: Answer::RootSet {
            roots: vec![Root {
                expr: root_expr,
                multiplicity: 1,
            }],
            completeness: Completeness::Complete,
        },
        confidence: Confidence::Proved,
    })
}

fn materialize_steps(start: &Expr, outcome: KernelOutcome) -> Vec<Step> {
    let mut out = Vec::new();
    let mut cur = start.clone();
    let mut all = vec![outcome.step];
    for (_, extra) in outcome.extra_steps {
        all.push(extra);
    }
    for ks in all {
        let rule = RuleId::new(ks.rule.unwrap_or("complex_poly_roots"));
        let mut step = match ks.kind {
            StepKind::Transform => Step::transform(
                rule,
                cur.clone(),
                ks.after.clone(),
                ks.obligation,
                Confidence::Proved,
                ks.args,
            ),
            StepKind::Conclusion => Step::conclusion(
                rule,
                cur.clone(),
                ks.after.clone(),
                ks.obligation,
                Confidence::Proved,
                ks.args,
            ),
        };
        if let Some(detail) = ks.detail {
            step = step.with_detail(detail);
        }
        cur = ks.after;
        out.push(step);
    }
    out
}

fn factored_poly_expr(factorization: &Factorization, var: &SymbolId) -> Expr {
    let mut parts = Vec::new();
    if !factorization.content.is_one() {
        parts.push(rat_expr(&factorization.content));
    }
    for factor in &factorization.factors {
        let base = factor.poly.to_expr(var);
        if factor.multiplicity == 1 {
            parts.push(base);
        } else {
            let exp = i64::from(factor.multiplicity);
            parts.push(Expr::pow(base, Expr::int(exp)));
        }
    }
    match parts.len() {
        0 => Expr::int(1),
        1 => parts.remove(0),
        _ => Expr::mul(parts),
    }
}
