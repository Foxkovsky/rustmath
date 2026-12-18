//! Finite real sign partitions and positive exponential changes of variables.
use std::collections::{BTreeMap, BTreeSet};

use super::project;
use crate::ast::{
    Answer, BaseSet, BranchConnector, CaseItem, CaseSplitKind, Completeness, Constraint, Expr,
    FuncKind, Obligation, RelOp, StepDetail, StepKind, SymbolId,
};
use crate::canon::surd::QuadSurd;
use crate::engine::{
    kernels::{KernelOutcome, outcome},
    m2_sys_nonlinear_forms::substitute,
    m2_sys_nonlinear_steps::{BACK_SUB, SOLVE_REDUCED, tuple_lines},
    transcendental_eq::{const_rational, const_surd},
};
use crate::num::Rat;

type Tuple = BTreeMap<SymbolId, Expr>;

pub(super) fn solve(problem: &Expr, vars: &[SymbolId]) -> Option<KernelOutcome> {
    let vars: &[SymbolId; 2] = vars.try_into().ok()?;
    let Expr::System(rows) = problem else {
        return None;
    };
    if rows.len() != 2 || problem.depth() > 24 || problem.node_count() > 128 {
        return None;
    }
    let mut changes = Changes::default();
    changes.scan(problem)?;
    let mut guards = Vec::new();
    let mut tuples = BTreeSet::new();
    let mut result = if changes.abs.is_empty() {
        algebraic(rows, vars, &changes, &mut guards, &mut tuples)?
    } else {
        piecewise(problem, rows, vars, &changes, &mut guards, &mut tuples)?
    };
    result.guards = guards;
    let tuples = tuples.into_iter().collect::<Vec<_>>();
    if tuples.is_empty() {
        result.answer = Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        });
    } else {
        if tuples.len() > 6 {
            return None;
        }
        let mut step = outcome(
            result.step.after.clone(),
            Obligation::NonlinearSystemProof,
            None,
            vec![],
        )
        .step;
        step.kind = StepKind::Conclusion;
        step.detail = Some(StepDetail::Calculations(tuple_lines(&tuples)));
        result.extra_steps.push((Some(BACK_SUB), step));
        result.answer = Some(Answer::SolutionTuples {
            vars: vars.to_vec(),
            tuples,
            completeness: Completeness::Complete,
        });
    }
    Some(result)
}

#[derive(Default)]
struct Changes {
    abs: Vec<Expr>,
    bases: BTreeSet<Rat>,
    powered: BTreeSet<SymbolId>,
}

impl Changes {
    fn scan(&mut self, expr: &Expr) -> Option<()> {
        match expr {
            Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
                if !self.abs.contains(&args[0]) {
                    self.abs.push(args[0].clone());
                }
                return (self.abs.len() <= 2).then_some(());
            }
            Expr::Pow(base, exponent) if !exponent.free_symbols().is_empty() => {
                let b = const_rational(base)?;
                if b <= Rat::one() || b.bit_len() > 32 {
                    return None;
                }
                self.bases.insert(b);
                self.powered.extend(exponent.free_symbols());
                return Some(());
            }
            Expr::Pow(_, exp) => {
                let n = crate::canon::eval::as_int(exp)?.to_i64()?;
                if n == 0 || n.unsigned_abs() > 4 {
                    return None;
                }
            }
            _ => {}
        }
        (!expr.any_child(|child| self.scan(child).is_none())).then_some(())
    }

    fn columns(&self, vars: &[SymbolId; 2]) -> [SymbolId; 2] {
        vars.clone().map(|v| {
            if self.powered.contains(&v) {
                SymbolId::new(format!("u_{v}"))
            } else {
                v
            }
        })
    }

    fn replace(&self, expr: &Expr, mask: usize) -> Option<Expr> {
        let map = |items: &[Expr]| {
            items
                .iter()
                .map(|e| self.replace(e, mask))
                .collect::<Option<Vec<_>>>()
        };
        match expr {
            Expr::Rel(RelOp::Eq, l, r) => Some(Expr::rel(
                RelOp::Eq,
                self.replace(l, mask)?,
                self.replace(r, mask)?,
            )),
            Expr::Add(items) => Some(Expr::add(map(items)?)),
            Expr::Mul(items) => Some(Expr::mul(map(items)?)),
            Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
                let i = self.abs.iter().position(|a| a == &args[0])?;
                if mask & (1 << i) == 0 {
                    Some(args[0].clone())
                } else {
                    Some(Expr::mul(vec![Expr::int(-1), args[0].clone()]))
                }
            }
            Expr::Pow(b, e) if !e.free_symbols().is_empty() => self.power(b, e),
            Expr::Pow(b, e) => Some(Expr::pow(self.replace(b, mask)?, *e.clone())),
            Expr::Symbol(v) if self.powered.contains(v) => None,
            Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => Some(expr.clone()),
            _ => None,
        }
    }

    fn power(&self, base: &Expr, exp: &Expr) -> Option<Expr> {
        let target = const_rational(base)?;
        let b = self.bases.first()?;
        let n = (1..=4).find(|i| b.checked_pow(*i).ok() == Some(target.clone()))?;
        let factors = match exp {
            Expr::Add(v) => v.as_slice(),
            _ => std::slice::from_ref(exp),
        };
        let values = factors
            .iter()
            .map(|e| {
                let Expr::Symbol(v) = e else { return None };
                Some(Expr::pow(
                    Expr::Symbol(SymbolId::new(format!("u_{v}"))),
                    Expr::int(i64::from(n)),
                ))
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Expr::mul(values))
    }
}

fn algebraic(
    rows: &[Expr],
    vars: &[SymbolId; 2],
    c: &Changes,
    guards: &mut Vec<Constraint>,
    tuples: &mut BTreeSet<Tuple>,
) -> Option<KernelOutcome> {
    let cols = c.columns(vars);
    if cols[0] == cols[1] || !c.bases.is_empty() && cols[0] == vars[0] {
        return None;
    }
    let mapped = rows
        .iter()
        .map(|r| c.replace(r, 0))
        .collect::<Option<Vec<_>>>()?;
    let projection = project::eliminate(&mapped, &cols, !c.bases.is_empty(), guards)?;
    let mut system = vec![];
    for (v, column) in vars.iter().zip(&cols) {
        if column != v {
            let base = crate::engine::poly_extract::rat_expr(c.bases.first()?);
            system.push(Expr::rel(
                RelOp::Eq,
                Expr::Symbol(column.clone()),
                Expr::pow(base, Expr::Symbol(v.clone())),
            ));
        }
    }
    for [x, y] in &projection.points {
        if !c.bases.is_empty() && !x.sign_real().ok()?.is_gt() {
            continue;
        }
        let mut tuple = Tuple::new();
        for (v, value) in vars.iter().zip([x, y]) {
            let expr = if c.powered.contains(v) {
                logarithm(value, c.bases.first()?)?
            } else {
                value.to_expr()
            };
            tuple.insert(v.clone(), expr);
        }
        tuples.insert(tuple);
    }
    system.extend([projection.pivot, projection.equation]);
    let after = Expr::system(system);
    let mut result = outcome(
        after.clone(),
        Obligation::NonlinearSystemProof,
        None,
        vec![],
    );
    result.step.kind = StepKind::Transform;
    result.step.rule = Some("kernel_eliminate_variable");
    let mut step = outcome(
        after,
        Obligation::NonlinearSystemProof,
        None,
        vec![Expr::Symbol(cols[0].clone())],
    )
    .step;
    step.kind = StepKind::Conclusion;
    step.detail = Some(StepDetail::SubProof(Box::new(projection.proof)));
    result.extra_steps.push((Some(SOLVE_REDUCED), step));
    Some(result)
}

fn logarithm(value: &QuadSurd, base: &Rat) -> Option<Expr> {
    if !value.sign_real().ok()?.is_gt() {
        return None;
    }
    // Testing the square admits half-integer logarithms without numerical rounding.
    let square = value.checked_pow(2).ok()?;
    let power = (-32..=32)
        .find(|n| base.checked_pow(*n).ok().as_ref() == Some(square.a()) && square.b().is_zero())?;
    Some(Expr::rat(i64::from(power), 2))
}

fn piecewise(
    problem: &Expr,
    rows: &[Expr],
    vars: &[SymbolId; 2],
    c: &Changes,
    guards: &mut Vec<Constraint>,
    tuples: &mut BTreeSet<Tuple>,
) -> Option<KernelOutcome> {
    if !c.bases.is_empty() {
        return None;
    }
    let mut items = vec![];
    for mask in 0..(1 << c.abs.len()) {
        let mapped = rows
            .iter()
            .map(|e| c.replace(e, mask))
            .collect::<Option<Vec<_>>>()?;
        let projection = project::eliminate(&mapped, vars, false, guards)?;
        if !guards.is_empty() {
            return None;
        }
        let guard = sign_guard(c, mask);
        for point in projection.points {
            let mut keep = true;
            for (i, arg) in c.abs.iter().enumerate() {
                let x = substitute(arg, &vars[0], &point[0].to_expr());
                let val = const_surd(&substitute(&x, &vars[1], &point[1].to_expr()))?;
                keep &= val.sign_real().ok()?.is_lt() == (mask & (1 << i) != 0);
            }
            if keep {
                tuples.insert(
                    vars.iter()
                        .cloned()
                        .zip(point.map(|v| v.to_expr()))
                        .collect(),
                );
            }
        }
        items.push(CaseItem::Branch {
            guard: Some(guard),
            subproof: Box::new(projection.proof),
        });
    }
    let mut result = outcome(
        problem.clone(),
        Obligation::NonlinearSystemProof,
        None,
        vec![],
    );
    result.step.kind = StepKind::Conclusion;
    result.step.rule = Some("abs_eq_split_cases");
    result.step.detail = Some(StepDetail::CaseSplit {
        kind: CaseSplitKind::AbsSplit,
        connector: BranchConnector::Or,
        items,
    });
    Some(result)
}

fn sign_guard(c: &Changes, mask: usize) -> Expr {
    let conditions = c
        .abs
        .iter()
        .enumerate()
        .map(|(i, arg)| {
            let op = if mask & (1 << i) == 0 {
                RelOp::Ge
            } else {
                RelOp::Lt
            };
            Expr::rel(op, arg.clone(), Expr::int(0))
        })
        .collect::<Vec<_>>();
    if conditions.len() == 1 {
        conditions[0].clone()
    } else {
        Expr::system(conditions)
    }
}
