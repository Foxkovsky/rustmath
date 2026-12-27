//! Intrinsic domain collection and conditional-branch construction for `v43_param_ext`.
#![forbid(unsafe_code)]

use crate::ast::{Answer, ConditionalBranch, Confidence, Domain, Expr, Obligation, RuleId, Step};

use super::super::parametric_helpers::{parameter_bindings, substitute_into};
use super::v43_param_ext_build::RawBranch;

pub(super) fn build_branch(
    problem: &Expr,
    intrinsic: &Domain,
    raw: RawBranch,
) -> Option<ConditionalBranch> {
    let sub_prob = substitute_into(problem, &parameter_bindings(&raw.condition));
    let mut dom = intrinsic.clone();
    for c in intrinsic_domain(&sub_prob).constraints {
        dom.insert(c);
    }
    for g in raw.condition.guards() {
        dom.insert(g.constraint());
    }
    let ans = match raw.answer {
        Answer::Identity(_) => Answer::Identity(dom.clone()),
        other => other,
    };
    let step = match &ans {
        Answer::Expr(val) => Step::transform(
            RuleId::new(raw.rule),
            sub_prob,
            val.clone(),
            Obligation::ExprIdentity,
            Confidence::Proved,
            Vec::new(),
        ),
        _ => Step::conclusion(
            RuleId::new(raw.rule),
            sub_prob.clone(),
            sub_prob,
            obligation_for_answer(&ans),
            Confidence::Proved,
            Vec::new(),
        ),
    };
    Some(ConditionalBranch::new(
        raw.condition,
        vec![step],
        ans,
        dom,
        Confidence::Proved,
    ))
}

pub(super) fn obligation_for_answer(ans: &Answer) -> Obligation {
    match ans {
        Answer::NoSolution { .. } => Obligation::NoSolutionProof,
        Answer::Identity(_) => Obligation::IdentityProof,
        Answer::RootSet { roots, .. } => Obligation::RootIsolation {
            degree: u8::try_from(roots.len().clamp(1, 4)).unwrap_or(2),
        },
        Answer::IntervalSet { .. } => Obligation::IntervalSignProof,
        Answer::PeriodicSet { .. } => Obligation::TrigEquationProof,
        Answer::PeriodicIntervalSet { .. } => Obligation::TrigInequalityProof,
        Answer::SystemSolution { .. } => Obligation::SystemSubstitution,
        Answer::SolutionTuples { .. } => Obligation::NonlinearSystemProof,
        _ => Obligation::ExprIdentity,
    }
}

pub(super) use super::super::real_domain::intrinsic_domain;
