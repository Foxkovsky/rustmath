//! Exact witnesses for parametric branches. Keep integer comparisons independent
//! of the guard rewrites in the solver and checker.
use math_core::ast::{Answer, ConditionalBranch, Expr, Guard, RelOp, Solution, SymbolId};
use math_core::num::Rat;
use math_core::poly::multivar::MultiPoly;
use math_core::{parse_protocol, to_expr};
use std::collections::BTreeMap;

pub(super) fn expr(input: &str) -> Expr {
    to_expr(&parse_protocol(input).unwrap()).unwrap()
}

pub(super) fn branches(solution: &Solution) -> &[ConditionalBranch] {
    match &solution.answer {
        Answer::Conditional { branches } => branches,
        other => panic!("expected conditional, got {other:?}"),
    }
}

pub(super) fn values(pairs: &[(&str, i64)]) -> BTreeMap<SymbolId, Rat> {
    pairs
        .iter()
        .map(|(name, value)| (SymbolId::new(*name), Rat::from_i64(*value)))
        .collect()
}

pub(super) fn rat_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

pub(super) fn substitute(expr: &Expr, bindings: &BTreeMap<SymbolId, Rat>) -> Expr {
    match expr {
        Expr::Symbol(name) => bindings.get(name).map_or_else(|| expr.clone(), rat_expr),
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|item| substitute(item, bindings))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|item| substitute(item, bindings))
                .collect(),
        ),
        Expr::Pow(base, exponent) => {
            Expr::pow(substitute(base, bindings), substitute(exponent, bindings))
        }
        Expr::Func(kind, args) => Expr::func(
            *kind,
            args.iter().map(|arg| substitute(arg, bindings)).collect(),
        ),
        Expr::System(items) => Expr::system(
            items
                .iter()
                .map(|item| substitute(item, bindings))
                .collect(),
        ),
        Expr::Rel(op, left, right) => {
            Expr::rel(*op, substitute(left, bindings), substitute(right, bindings))
        }
        _ => expr.clone(),
    }
}

fn guard_holds(guard: &Guard, bindings: &BTreeMap<SymbolId, Rat>) -> bool {
    let Some(poly) = MultiPoly::from_expr(guard.lhs()).unwrap() else {
        return false;
    };
    let value = poly.eval(bindings).unwrap();
    let zero = Rat::zero();
    match guard.op() {
        RelOp::Eq => value == zero,
        RelOp::Neq => value != zero,
        RelOp::Gt => value > zero,
        RelOp::Ge => value >= zero,
        RelOp::Lt => value < zero,
        RelOp::Le => value <= zero,
        _ => false,
    }
}

pub(super) fn branch_matches(
    branch: &ConditionalBranch,
    bindings: &BTreeMap<SymbolId, Rat>,
) -> bool {
    branch
        .condition
        .guards()
        .iter()
        .all(|guard| guard_holds(guard, bindings))
}

pub(super) fn index_matching(
    branches: &[ConditionalBranch],
    bindings: &BTreeMap<SymbolId, Rat>,
) -> usize {
    let mut selected = branches
        .iter()
        .enumerate()
        .filter(|(_, branch)| branch_matches(branch, bindings));
    let (i, _) = selected.next().expect("witness selected no branch");
    assert!(
        selected.next().is_none(),
        "witness selected multiple branches"
    );
    i
}

pub(super) fn matching<'a>(
    branches: &'a [ConditionalBranch],
    bindings: &BTreeMap<SymbolId, Rat>,
) -> &'a ConditionalBranch {
    &branches[index_matching(branches, bindings)]
}
