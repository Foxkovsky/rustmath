//! Check the displayed projection, the complete sign partition and the number of real fibers.
use super::{VerificationContext, check_tuples, equations, projection, residual};
use crate::ast::{
    Answer, BaseSet, BranchConnector, CaseItem, CaseSplitKind, Completeness, Constraint, Expr,
    FuncKind, RelOp, Step, StepDetail, SymbolId,
};
use crate::num::Rat;
use crate::poly::multivar::MultiPoly;
use crate::verify::{eval, exact_eval};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn check(ctx: &VerificationContext<'_>, step: &Step) -> Option<()> {
    let vars: &[SymbolId; 2] = ctx.target_vars.try_into().ok()?;
    let problem = ctx.original_problem;
    if !crate::verify::domain_check::intrinsic_only(ctx.active_domain, problem)
        || problem.depth() > 24
        || problem.node_count() > 128
        || step.after.node_count() > 256
        || problem.free_symbols().iter().ne(vars)
    {
        return None;
    }
    if step.rule.as_str() != "system_nonlinear_solve_reduced" && !step.args.is_empty() {
        return None;
    }
    let rows = equations(problem).ok()?;
    let mut shape = Shape::default();
    shape.scan(problem, ctx)?;
    let count = if shape.abs.is_empty() {
        algebraic(step, rows, vars, &shape)?
    } else {
        (step.after == *problem && shape.powered.is_empty()).then_some(())?;
        sign_partition(step, rows, vars, &shape)?
    };
    match ctx.answer {
        None => Some(()),
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) if count == 0 => Some(()),
        Some(Answer::SolutionTuples {
            vars: targets,
            tuples,
            completeness: Completeness::Complete,
        }) if targets == vars && tuples.len() == count && count <= 6 => {
            check_tuples(ctx, vars, tuples, Completeness::Complete).ok()?;
            for tuple in tuples {
                let values = tuple
                    .iter()
                    .map(|(k, v)| Some((k.clone(), exact_eval::constant_expr_value(v)?)))
                    .collect::<Option<BTreeMap<_, _>>>()?;
                for row in rows {
                    if !exact_eval::eval_with(row, &values)?.is_zero() {
                        return None;
                    }
                }
            }
            super::check_tuple_lines(step, tuples, None)?;
            Some(())
        }
        _ => None,
    }
}

#[derive(Default)]
struct Shape {
    abs: Vec<Expr>,
    powered: BTreeSet<SymbolId>,
    bases: BTreeSet<Rat>,
    excluded: BTreeSet<SymbolId>,
    excluded_polys: Vec<MultiPoly>,
}

impl Shape {
    fn scan(&mut self, expr: &Expr, ctx: &VerificationContext<'_>) -> Option<()> {
        match expr {
            Expr::Func(FuncKind::Abs, args) if args.len() == 1 => {
                if !self.abs.contains(&args[0]) {
                    self.abs.push(args[0].clone());
                }
                if self.abs.len() > 2 {
                    return None;
                }
            }
            Expr::Pow(base, exp) if !exp.free_symbols().is_empty() => {
                let b = exact_eval::as_rat(base)?;
                if b <= Rat::one() || b.bit_len() > 32 {
                    return None;
                }
                self.bases.insert(b);
                self.powered.extend(exp.free_symbols());
                return Some(());
            }
            Expr::Pow(base, exp) => {
                let n = exact_eval::as_int(exp)?.to_i64()?;
                if n == 0 || n.unsigned_abs() > 4 {
                    return None;
                }
                if n < 0 && !base.free_symbols().is_empty() {
                    let guarded =
                        ctx.active_domain.constraints.iter().any(
                            |c| matches!(c,Constraint::NonZero(g) if eval::equivalent(base,g)),
                        );
                    if !guarded {
                        return None;
                    }
                    if let Expr::Symbol(v) = base.as_ref() {
                        self.excluded.insert(v.clone());
                        let poly = MultiPoly::var(v.clone());
                        if !self.excluded_polys.contains(&poly) {
                            self.excluded_polys.push(poly);
                        }
                    } else if let Ok(Some(poly)) = MultiPoly::from_expr(base)
                        && !self.excluded_polys.contains(&poly)
                    {
                        self.excluded_polys.push(poly);
                    }
                }
            }
            Expr::Int(_)
            | Expr::Rat(_)
            | Expr::Symbol(_)
            | Expr::Add(_)
            | Expr::Mul(_)
            | Expr::System(_)
            | Expr::Rel(RelOp::Eq, ..) => {}
            _ => return None,
        }
        (!expr.any_child(|child| self.scan(child, ctx).is_none())).then_some(())
    }

    fn rewrite(&self, e: &Expr, mask: usize) -> Option<Expr> {
        let all = |args: &[Expr]| {
            args.iter()
                .map(|e| self.rewrite(e, mask))
                .collect::<Option<Vec<_>>>()
        };
        match e {
            Expr::Rel(RelOp::Eq, a, b) => Some(Expr::rel(
                RelOp::Eq,
                self.rewrite(a, mask)?,
                self.rewrite(b, mask)?,
            )),
            Expr::Add(v) => Some(Expr::add(all(v)?)),
            Expr::Mul(v) => Some(Expr::mul(all(v)?)),
            Expr::Pow(b, p) if !p.free_symbols().is_empty() => self.monomial(b, p),
            Expr::Pow(b, p) => Some(Expr::pow(self.rewrite(b, mask)?, *p.clone())),
            Expr::Func(FuncKind::Abs, v) => {
                let i = self.abs.iter().position(|a| Some(a) == v.first())?;
                let sign = if mask & (1 << i) == 0 { 1 } else { -1 };
                Some(Expr::mul(vec![Expr::int(sign), v.first()?.clone()]))
            }
            Expr::Symbol(v) if self.powered.contains(v) => None,
            Expr::Symbol(_) | Expr::Int(_) | Expr::Rat(_) => Some(e.clone()),
            _ => None,
        }
    }

    fn monomial(&self, b: &Expr, p: &Expr) -> Option<Expr> {
        let target = exact_eval::as_rat(b)?;
        let base = self.bases.first()?;
        let mut power = 1;
        while power <= 4 && base.checked_pow(power).ok()? != target {
            power += 1;
        }
        if power > 4 {
            return None;
        }
        let linear = MultiPoly::from_expr(p).ok()??;
        let mut terms = vec![];
        for (m, c) in linear.terms() {
            let (v, d) = m.first_key_value()?;
            if m.len() != 1 || *d != 1 || !c.is_integer() || !c.is_positive() {
                return None;
            }
            let n = c.numer().to_i64()?.checked_mul(i64::from(power))?;
            if n > 4 {
                return None;
            }
            terms.push(Expr::pow(aux(v), Expr::int(n)));
        }
        Some(Expr::mul(terms))
    }
}

fn aux(v: &SymbolId) -> Expr {
    Expr::Symbol(SymbolId::new(format!("u_{v}")))
}

fn algebraic(step: &Step, rows: &[Expr], vars: &[SymbolId; 2], shape: &Shape) -> Option<usize> {
    let Expr::System(trace) = &step.after else {
        return None;
    };
    let [defs @ .., pivot, equation] = trace.as_slice() else {
        return None;
    };
    let columns = projected_variables(defs, vars, shape)?;
    let positive = shape.powered.contains(&vars[0]);
    let mapped = rows
        .iter()
        .map(|r| shape.rewrite(r, 0))
        .collect::<Option<Vec<_>>>()?;
    let bound = projection::derive(
        &mapped,
        &columns,
        positive || shape.excluded.contains(&vars[0]),
        &shape.excluded_polys,
    )?;
    if !matches!(pivot, Expr::Rel(RelOp::Eq, ..))
        || MultiPoly::from_expr(&residual(pivot))
            .ok()??
            .primitive_canonical()
            .ok()?
            .1
            != bound.pivot.primitive_canonical().ok()?.1
    {
        return None;
    }
    let expected = Expr::rel(RelOp::Eq, bound.equation.to_expr(&columns[0]), Expr::int(0));
    if *equation != expected {
        return None;
    }
    match (step.rule.as_str(), &step.detail) {
        ("kernel_eliminate_variable", None) => {}
        ("system_nonlinear_solve_reduced", Some(StepDetail::SubProof(proof))) => {
            if step.args != [Expr::Symbol(columns[0].clone())] {
                return None;
            }
            bound.check_proof(proof, &columns[0])?
        }
        ("system_nonlinear_back_sub", Some(StepDetail::Calculations(_))) => {}
        _ => return None,
    }
    bound.count(positive)
}

fn sign_partition(
    step: &Step,
    rows: &[Expr],
    vars: &[SymbolId; 2],
    shape: &Shape,
) -> Option<usize> {
    let cases = 1 << shape.abs.len();
    let split = match (step.rule.as_str(), &step.detail) {
        (
            "abs_eq_split_cases",
            Some(StepDetail::CaseSplit {
                kind: CaseSplitKind::AbsSplit,
                connector: BranchConnector::Or,
                items,
            }),
        ) if items.len() == cases => Some(items),
        ("system_nonlinear_back_sub", Some(StepDetail::Calculations(_))) => None,
        _ => return None,
    };
    let mut total = 0;
    for mask in 0..cases {
        let mapped = rows
            .iter()
            .map(|r| shape.rewrite(r, mask))
            .collect::<Option<Vec<_>>>()?;
        let bound = projection::derive(&mapped, vars, false, &shape.excluded_polys)?;
        if let Some(items) = split {
            check_branch(items.get(mask)?, shape, mask, &vars[0], &bound)?;
        }
        for point in bound.sign_candidates()? {
            let values = vars.iter().cloned().zip(point).collect();
            let mut signs = 0;
            for (i, expr) in shape.abs.iter().enumerate() {
                if exact_eval::eval_with(expr, &values)?
                    .sign_real()
                    .ok()?
                    .is_lt()
                {
                    signs |= 1 << i;
                }
            }
            total += usize::from(mask == signs);
        }
    }
    Some(total)
}

fn projected_variables(
    defs: &[Expr],
    vars: &[SymbolId; 2],
    shape: &Shape,
) -> Option<[SymbolId; 2]> {
    if defs.len() != shape.powered.len() {
        return None;
    }
    let mut columns = vars.clone();
    for (v, definition) in shape.powered.iter().zip(defs) {
        let Expr::Rel(RelOp::Eq, u, rhs) = definition else {
            return None;
        };
        let Expr::Pow(b, p) = rhs.as_ref() else {
            return None;
        };
        if exact_eval::as_rat(b)?.ne(shape.bases.first()?)
            || **p != Expr::Symbol(v.clone())
            || **u != aux(v)
        {
            return None;
        }
        let Expr::Symbol(id) = u.as_ref() else {
            return None;
        };
        if vars.contains(id) {
            return None;
        }
        columns[vars.iter().position(|x| x == v)?] = id.clone();
    }
    Some(columns)
}

fn check_branch(
    item: &CaseItem,
    shape: &Shape,
    mask: usize,
    x: &SymbolId,
    bound: &projection::Bound,
) -> Option<()> {
    let CaseItem::Branch {
        guard: Some(guard),
        subproof,
    } = item
    else {
        return None;
    };
    let conditions = shape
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
    let expected = if conditions.len() == 1 {
        conditions[0].clone()
    } else {
        Expr::system(conditions)
    };
    if *guard != expected {
        return None;
    }
    bound.check_proof(subproof, x)
}
