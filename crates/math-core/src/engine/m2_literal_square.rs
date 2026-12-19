//! Isolate a square scaled by a known positive constant before splitting by sign.

use super::kernels::{KernelOutcome, KernelStep};
use super::parametric::root_set;
use super::parametric_helpers::{Branch, finish};
use crate::ast::{
    Answer, BaseSet, Condition, Constraint, DomainGuardItem, Expr, FuncKind, Guard, MathConst,
    Obligation, RelOp, RuleId, StepDetail, StepKind, SymbolId, Unsupported,
};

pub(super) struct ScaledSquare<'a> {
    coefficient: &'a Expr,
    parameter: &'a Expr,
    square: &'a Expr,
    parameter_first: bool,
}

pub(super) fn parts<'a>(expr: &'a Expr, var: &SymbolId) -> Option<ScaledSquare<'a>> {
    let Expr::Rel(RelOp::Eq, left, right) = expr else {
        return None;
    };
    let (items, parameter, parameter_first) = match (left.as_ref(), right.as_ref()) {
        (Expr::Mul(items), p @ Expr::Symbol(s)) if s != var => (items, p, false),
        (p @ Expr::Symbol(s), Expr::Mul(items)) if s != var => (items, p, true),
        _ => return None,
    };
    let ([coefficient @ Expr::Const(_), square] | [square, coefficient @ Expr::Const(_)]) =
        items.as_slice()
    else {
        return None;
    };
    if !matches!(coefficient, Expr::Const(MathConst::Pi | MathConst::E)) {
        return None;
    }
    matches!(square, Expr::Pow(base, exp)
        if matches!(base.as_ref(), Expr::Symbol(s) if s == var) && **exp == Expr::int(2))
    .then_some(ScaledSquare {
        coefficient,
        parameter,
        square,
        parameter_first,
    })
}

impl ScaledSquare<'_> {
    fn cases(&self, root: Expr) -> Vec<Branch> {
        let case = |op, answer| Branch {
            condition: Condition::from_guards([Guard::new(op, self.parameter.clone())]),
            answer,
            obligation: if op == RelOp::Lt {
                Obligation::NoSolutionProof
            } else {
                Obligation::RootIsolation { degree: 2 }
            },
        };
        vec![
            case(
                RelOp::Lt,
                Answer::NoSolution {
                    base_set: BaseSet::Real,
                },
            ),
            case(RelOp::Eq, root_set(vec![(Expr::int(0), 2)])),
            case(
                RelOp::Gt,
                root_set(vec![
                    (Expr::mul(vec![Expr::int(-1), root.clone()]), 1),
                    (root, 1),
                ]),
            ),
        ]
    }

    pub(super) fn solve(
        self,
        problem: &Expr,
        var: &SymbolId,
    ) -> Result<KernelOutcome, Unsupported> {
        let quotient = Expr::mul(vec![
            self.parameter.clone(),
            Expr::pow(self.coefficient.clone(), Expr::int(-1)),
        ]);
        let root = Expr::func(FuncKind::Sqrt, vec![quotient.clone()]);
        let isolated = if self.parameter_first {
            Expr::rel(RelOp::Eq, quotient, self.square.clone())
        } else {
            Expr::rel(RelOp::Eq, self.square.clone(), quotient)
        };
        let mut result = finish(var, self.cases(root), problem, &[])?;
        if let Answer::Conditional { branches } = &mut result.answer {
            for branch in branches {
                let rule = match branch.answer.as_ref() {
                    Answer::NoSolution { .. } => "quad_complete_square_no_real",
                    Answer::RootSet { roots, .. } if roots.len() == 1 => "quad_zero_product_double",
                    _ => "quad_complete_square_solve",
                };
                for step in &mut branch.steps {
                    step.rule = RuleId::new(rule);
                }
            }
        }
        let divide = KernelStep {
            after: isolated.clone(),
            obligation: Obligation::EqScale {
                factor: self.coefficient.clone(),
            },
            args: Vec::new(),
            kind: StepKind::Transform,
            rule: Some("kernel_divide_leading_coeff"),
            detail: Some(StepDetail::DomainGuards(vec![DomainGuardItem {
                constraint: Constraint::positive(self.coefficient.clone()),
                simplified: Vec::new(),
            }])),
            substeps: Vec::new(),
        };
        let conclude = KernelStep {
            after: isolated,
            obligation: result.obligation,
            args: Vec::new(),
            kind: result.kind,
            rule: Some("quad_complete_square_solve"),
            detail: result.detail,
            substeps: Vec::new(),
        };
        Ok(KernelOutcome {
            step: divide,
            answer: Some(result.answer),
            guards: Vec::new(),
            extra_steps: vec![(None, conclude)],
        })
    }
}
