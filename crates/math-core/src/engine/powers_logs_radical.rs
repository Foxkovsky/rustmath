//! Expansion of constant products that contain radical sums.

use crate::ast::{Answer, Expr, FuncKind, Obligation, StepKind, Unsupported};

use super::kernels::{KernelOutcome, KernelStep, expression_step};

/// Expands a closed product of sums holding an exact radical, such as
/// `(sqrt(2)+1)(sqrt(2)-1)`, extracts square factors from constant surd sums
/// like `sqrt(50) + sqrt(18) - 2*sqrt(8)`, or steps through closed constant
/// power/root/abs evaluations.
pub(crate) fn surd_product_step(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if is_surd_product(current) {
        let expanded = crate::canon::canon_expand(current)?;
        if expanded != *current {
            return expression_step(current, expanded);
        }
    }
    if let Expr::Func(FuncKind::Sqrt, args) = current
        && args.len() == 1
        && is_surd_product(&args[0])
    {
        let expanded = crate::canon::canon_expand(&args[0])?;
        if expanded != args[0] {
            let after = crate::canon::canon(&Expr::func(FuncKind::Sqrt, vec![expanded]))?;
            return expression_step(current, after);
        }
    }
    if let Some(outcome) = prime_power_eval_step(current)? {
        return Ok(Some(outcome));
    }
    if let Some(outcome) = surd_extract_step(current)? {
        return Ok(Some(outcome));
    }
    const_eval_chain_step(current)
}

fn prime_power_eval_step(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if !current.free_symbols().is_empty() || !has_nested_square(current) {
        return Ok(None);
    }
    let Some(val) = crate::verify::prime_power_rat(current) else {
        return Ok(None);
    };
    let after = super::poly_extract::rat_expr(&val);
    if after == *current {
        return Ok(None);
    }
    Ok(Some(KernelOutcome {
        step: expr_kernel_step("arith_simplify_radicals", after.clone()),
        answer: Some(Answer::Expr(after)),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }))
}

/// Extracts perfect square factors from constant square roots before combining like surds.
fn surd_extract_step(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if !current.free_symbols().is_empty() || !contains_radical(current) {
        return Ok(None);
    }
    let extracted = extract_squares(current);
    if extracted == *current {
        return Ok(None);
    }
    let after = crate::canon::canon(&extracted)?;
    if crate::display_ast::expr_to_display(&extracted)
        != crate::display_ast::expr_to_display(&after)
        && !crate::verify::is_no_op(current, &extracted)
        && !crate::verify::is_no_op(&extracted, &after)
    {
        return Ok(Some(KernelOutcome {
            step: expr_kernel_step("arith_simplify_radicals", extracted),
            answer: Some(Answer::Expr(after.clone())),
            guards: Vec::new(),
            extra_steps: vec![(
                None,
                expr_kernel_step(
                    if has_nested_square(current) {
                        "kernel_eval_exact_arith"
                    } else {
                        "arith_combine_like_radicals"
                    },
                    after,
                ),
            )],
        }));
    }
    Ok(Some(KernelOutcome {
        step: expr_kernel_step("arith_simplify_radicals", after.clone()),
        answer: Some(Answer::Expr(after)),
        guards: Vec::new(),
        extra_steps: Vec::new(),
    }))
}

fn const_eval_chain_step(current: &Expr) -> Result<Option<KernelOutcome>, Unsupported> {
    if !current.free_symbols().is_empty() {
        return Ok(None);
    }
    let mut chain = Vec::new();
    let mut cursor = current.clone();
    while let Some((next, rule)) = super::steps_m1_arith::one_eval_step_rule(&cursor) {
        if chain.len() >= 12 || crate::verify::is_no_op(&cursor, &next) {
            break;
        }
        let mut step = expr_kernel_step(rule, next.clone());
        step.detail = super::steps_m1_arith::reduction_detail(&cursor, &next, rule);
        if matches!(rule, "add" | "sub") && step.detail.is_some() {
            step.rule = Some("kernel_combine_fractions");
        }
        chain.push(step);
        cursor = next;
    }
    let final_val = crate::canon::canon(&cursor)?;
    if final_val != cursor && !crate::verify::is_no_op(&cursor, &final_val) {
        chain.push(expr_kernel_step("kernel_eval_exact_arith", final_val));
    }
    if chain.len() < 2 {
        return Ok(None);
    }
    let answer = chain.last().map(|step| Answer::Expr(step.after.clone()));
    let first = chain.remove(0);
    let extra_steps = chain.into_iter().map(|step| (None, step)).collect();
    Ok(Some(KernelOutcome {
        step: first,
        answer,
        guards: Vec::new(),
        extra_steps,
    }))
}

fn expr_kernel_step(rule: &'static str, after: Expr) -> KernelStep {
    KernelStep {
        after,
        obligation: Obligation::ExprIdentity,
        args: Vec::new(),
        kind: StepKind::Transform,
        rule: Some(rule),
        detail: None,
        substeps: Vec::new(),
    }
}

fn has_nested_square(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Root, args) if args.iter().any(contains_radical))
        || expr.any_child(has_nested_square)
}

fn extract_squares(expr: &Expr) -> Expr {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => {
            if let Expr::Int(n) = &args[0]
                && let Some(val) = n.to_i64()
                && val > 1
            {
                let (out, rem) = split_square_factor(val);
                if out > 1 {
                    return if rem == 1 {
                        Expr::int(out)
                    } else {
                        Expr::mul(vec![
                            Expr::int(out),
                            Expr::func(FuncKind::Sqrt, vec![Expr::int(rem)]),
                        ])
                    };
                }
            }
            expr.clone()
        }
        Expr::Add(items) => Expr::add(items.iter().map(extract_squares).collect()),
        Expr::Mul(items) => Expr::mul(items.iter().map(extract_squares).collect()),
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => Expr::func(
            FuncKind::Root,
            vec![args[0].clone(), extract_squares(&args[1])],
        ),
        _ => expr.clone(),
    }
}

fn split_square_factor(n: i64) -> (i64, i64) {
    let mut rem = n;
    let mut out = 1i64;
    let mut d = 2i64;
    while d <= 10_000 && d * d <= rem {
        while rem % (d * d) == 0 {
            rem /= d * d;
            out *= d;
        }
        d += 1;
    }
    (out, rem)
}

fn is_surd_product(expr: &Expr) -> bool {
    expr.free_symbols().is_empty()
        && contains_radical(expr)
        && matches!(expr, Expr::Mul(items) if items.iter().any(|item| matches!(item, Expr::Add(_))))
}

fn contains_radical(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Sqrt | FuncKind::Root, _))
        || expr.any_child(contains_radical)
}
