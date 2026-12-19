//! Additive textbook rewrites for M1 arithmetic.
#![forbid(unsafe_code)]

use crate::ast::{Answer, CalcLine, Expr, StepDetail, StepKind, Unsupported};
use crate::num::Rat;

pub(crate) use super::m1_mixed::{expand_mixed_step, has_mixed_zero_denominator};
use super::poly_extract::rat_expr;
use super::runner::flatten_assoc;
pub(crate) use super::steps_m1_arith::{ChainStep, arithmetic_final};
use super::steps_m1_arith::{answer_last, chain, eval_chain, gcd, integer_value, lcm, numeric};

struct Fraction {
    numer: Expr,
    denom: Expr,
}

fn split_fraction(expr: &Expr) -> Option<Fraction> {
    match expr {
        Expr::Int(_) | Expr::Symbol(_) => Some(Fraction {
            numer: expr.clone(),
            denom: Expr::int(1),
        }),
        Expr::Rat(value) => Some(Fraction {
            numer: Expr::int(value.numer().to_i64()?),
            denom: Expr::int(value.denom().to_i64()?),
        }),
        Expr::Pow(base, exponent) if exponent.as_ref() == &Expr::int(-1) => {
            if let Expr::Rat(value) = base.as_ref() {
                Some(Fraction {
                    numer: Expr::int(value.denom().to_i64()?),
                    denom: Expr::int(value.numer().to_i64()?),
                })
            } else {
                Some(Fraction {
                    numer: Expr::int(1),
                    denom: base.as_ref().clone(),
                })
            }
        }
        Expr::Mul(factors) => {
            let mut numer = Vec::new();
            let mut denom = Vec::new();
            for factor in factors {
                let part = split_fraction(factor)?;
                numer.push(part.numer);
                if part.denom != Expr::int(1) {
                    denom.push(part.denom);
                }
            }
            Some(Fraction {
                numer: product(numer),
                denom: product(denom),
            })
        }
        _ => Some(Fraction {
            numer: expr.clone(),
            denom: Expr::int(1),
        }),
    }
}

fn product(mut factors: Vec<Expr>) -> Expr {
    match factors.len() {
        0 => Expr::int(1),
        1 => factors.remove(0),
        _ => Expr::mul(factors),
    }
}

fn fraction(numer: Expr, denom: Expr) -> Expr {
    if denom == Expr::int(1) {
        numer
    } else {
        Expr::mul(vec![numer, Expr::pow(denom, Expr::int(-1))])
    }
}

fn single_fraction(expr: &Expr) -> Option<(Rat, i64)> {
    let Expr::Mul(factors) = expr else {
        return None;
    };
    let mut numer = Rat::one();
    let mut denom = None;
    for factor in factors {
        match factor {
            Expr::Pow(base, exponent) if exponent.as_ref() == &Expr::int(-1) => {
                let value = integer_value(base)?;
                if denom.is_some() {
                    return None;
                }
                denom = Some(value);
            }
            other => numer = numer.checked_mul(&numeric(other)?).ok()?,
        }
    }
    let denom = denom?;
    (denom != 0).then_some((numer, denom))
}

fn reduce_factor(numer: &Rat, denom: i64) -> Expr {
    let numerator = numer.numer().to_i64().unwrap_or(0);
    let value = gcd(numerator, denom);
    if value > 1 {
        Expr::int(value)
    } else {
        rat_expr(numer)
    }
}

fn reduce_single_fraction(expr: &Expr) -> Option<ChainStep> {
    let (numer, denom) = single_fraction(expr)?;
    let value = numer.checked_div(&Rat::from_i64(denom)).ok()?;
    let after = rat_expr(&value);
    if after == *expr {
        return None;
    }
    let detail = super::eval_chain::equality(vec![expr.clone(), after.clone()]);
    let mut step = chain("reduce_fraction", after, vec![reduce_factor(&numer, denom)]);
    step.detail = Some(detail);
    step.kind = StepKind::Conclusion;
    step.answer = Some(Answer::Expr(step.after.clone()));
    Some(step)
}

pub(crate) fn arithmetic_chain(problem: &Expr) -> Result<Vec<ChainStep>, Unsupported> {
    if has_mixed_zero_denominator(problem) {
        return Err(Unsupported::OutOfScope("division_by_zero"));
    }
    if let Some(step) = expand_mixed_step(problem) {
        let converted = step.after.clone();
        let mut steps = vec![step];
        steps.extend(arithmetic_chain(&converted)?);
        return Ok(steps);
    }
    if matches!(problem, Expr::Rel(_, _, _) | Expr::System(_)) {
        return Ok(Vec::new());
    }
    if let Some(step) = super::m1_number_theory::percent_step(problem) {
        let rewritten = step.after.clone();
        let mut steps = vec![step];
        steps.extend(arithmetic_chain(&rewritten)?);
        return Ok(steps);
    }
    if let Some(steps) = super::m1_number_theory::number_theory_chain(problem) {
        return Ok(steps);
    }
    if let Some(steps) = super::m2_radicals::radical_chain(problem) {
        return Ok(steps);
    }
    let flat = flatten_assoc(problem);
    if let Some(steps) = expand_summands(&flat) {
        return Ok(steps);
    }
    let steps = match &flat {
        Expr::Add(terms) if terms.len() >= 2 => add_chain(terms)?,
        Expr::Mul(factors) if factors.len() >= 2 => {
            if let Some(step) = reduce_single_fraction(&flat) {
                return Ok(vec![step]);
            }
            mul_chain(factors)?
        }
        _ => Vec::new(),
    };
    if steps.is_empty() && problem.free_symbols().is_empty() {
        return eval_chain(&flat);
    }
    Ok(steps)
}

fn expand_summands(sum: &Expr) -> Option<Vec<ChainStep>> {
    use crate::canon::canon_expand;
    use crate::poly::multivar::MultiPoly;

    let Expr::Add(terms) = sum else { return None };
    let [left, right] = terms.as_slice() else {
        return None;
    };
    if left.free_symbols().is_empty() || right.free_symbols().is_empty() {
        return None;
    }
    MultiPoly::from_expr(sum).ok()??;
    let a = canon_expand(left).ok()?;
    let b = canon_expand(right).ok()?;
    if !matches!(a, Expr::Add(_)) && !matches!(b, Expr::Add(_)) {
        return None;
    }
    let expanded = Expr::add(vec![a, b]);
    let result = canon_expand(sum).ok()?;
    if crate::verify::is_no_op(sum, &expanded) || crate::verify::is_no_op(&expanded, &result) {
        return None;
    }
    let mut collect = chain("kernel_combine_like_terms", result.clone(), vec![]);
    collect.answer = Some(Answer::Expr(result));
    Some(vec![chain("poly_expand", expanded, vec![]), collect])
}

fn exact_rat_value(expr: &Expr) -> Option<Rat> {
    match expr {
        Expr::Int(value) => Some(Rat::from_int(value.clone())),
        Expr::Rat(value) => Some(value.clone()),
        Expr::Pow(base, exp) if matches!(exp.as_ref(), Expr::Int(v) if v.to_i64() == Some(-1)) => {
            let value = exact_rat_value(base)?;
            (!value.is_zero())
                .then(|| Rat::one().checked_div(&value).ok())
                .flatten()
        }
        Expr::Mul(items) => items.iter().try_fold(Rat::one(), |total, item| {
            total.checked_mul(&exact_rat_value(item)?).ok()
        }),
        _ => None,
    }
}

pub(super) fn product_calculation(term: &Expr, value: &Expr) -> Option<CalcLine> {
    let Expr::Mul(factors) = term else {
        return None;
    };
    let part = split_fraction(term)?;
    let mut forms = vec![term.clone()];
    if factors
        .iter()
        .any(|f| matches!(f, Expr::Pow(base, _) if matches!(base.as_ref(), Expr::Rat(_))))
    {
        let inverted = factors
            .iter()
            .map(|factor| Some(rat_expr(&exact_rat_value(factor)?)))
            .collect::<Option<Vec<_>>>()?;
        forms.push(Expr::mul(inverted));
    }
    let evaluated = fraction(
        rat_expr(&numeric(&part.numer)?),
        rat_expr(&numeric(&part.denom)?),
    );
    forms.extend([evaluated, value.clone()]);
    forms.dedup_by(|a, b| {
        crate::display_ast::expr_to_display(a) == crate::display_ast::expr_to_display(b)
    });
    (forms.len() >= 2).then(|| super::eval_chain::equality_line(forms))
}

fn simplify_mul_terms(terms: &[Expr]) -> Option<ChainStep> {
    let mut changed = false;
    let mut lines = Vec::new();
    let mut next = Vec::with_capacity(terms.len());
    for term in terms {
        if matches!(term, Expr::Mul(_))
            && let Some(val) = exact_rat_value(term)
            && val.is_integer()
        {
            let value = rat_expr(&val);
            if let Some(line) = product_calculation(term, &value) {
                lines.push(line);
            }
            next.push(value);
            changed = true;
        } else {
            next.push(term.clone());
        }
    }
    changed.then(|| {
        let mut step = chain("kernel_eval_exact_arith", Expr::add(next), Vec::new());
        if !lines.is_empty() {
            step.detail = Some(StepDetail::Calculations(lines));
        }
        step
    })
}

fn add_chain(terms: &[Expr]) -> Result<Vec<ChainStep>, Unsupported> {
    if let Some(step) = simplify_mul_terms(terms) {
        let rest = arithmetic_chain(&step.after)?;
        let mut steps = vec![step];
        steps.extend(rest);
        return Ok(steps);
    }
    let Some(parts) = terms.iter().map(split_fraction).collect::<Option<Vec<_>>>() else {
        return Ok(Vec::new());
    };
    let Some(denoms) = parts
        .iter()
        .map(|part| integer_value(&part.denom))
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(Vec::new());
    };
    let common = denoms.iter().fold(1, |acc, value| lcm(acc, *value));
    if common == 1 {
        return Ok(Vec::new());
    }
    let Some(scaled) = scaled_numerators(&parts, &denoms, common) else {
        return Ok(Vec::new());
    };
    let mut steps = Vec::new();
    if denoms.iter().any(|denom| *denom != common) {
        let terms = scaled
            .iter()
            .map(|numer| fraction(rat_expr(numer), Expr::int(common)))
            .collect::<Vec<_>>();
        steps.push(chain(
            "arith_common_denominator",
            Expr::add(terms),
            vec![Expr::int(common)],
        ));
    }
    finish_add(&mut steps, &scaled, common)?;
    Ok(steps)
}

fn scaled_numerators(parts: &[Fraction], denoms: &[i64], common: i64) -> Option<Vec<Rat>> {
    parts
        .iter()
        .zip(denoms)
        .map(|(part, denom)| {
            let numer = numeric(&part.numer)?;
            numer.checked_mul(&Rat::from_i64(common / denom)).ok()
        })
        .collect()
}

fn finish_add(steps: &mut Vec<ChainStep>, scaled: &[Rat], common: i64) -> Result<(), Unsupported> {
    let mut sum = Rat::zero();
    for value in scaled {
        let Ok(next) = sum.checked_add(value) else {
            return Ok(());
        };
        sum = next;
    }
    let combined = fraction(
        Expr::add(scaled.iter().map(rat_expr).collect()),
        Expr::int(common),
    );
    let rule = match scaled {
        [_, rhs] if rhs.is_negative() => "arith_subtract_fractions",
        _ => "kernel_combine_fractions",
    };
    steps.push(chain(rule, combined, Vec::new()));
    let evaluated = fraction(rat_expr(&sum), Expr::int(common));
    if steps.last().map(|step| &step.after) != Some(&evaluated) {
        steps.push(chain(
            "kernel_eval_exact_arith",
            evaluated.clone(),
            Vec::new(),
        ));
    }
    let Ok(value) = sum.checked_div(&Rat::from_i64(common)) else {
        return Ok(());
    };
    let reduced = rat_expr(&value);
    if steps.last().map(|step| &step.after) != Some(&reduced) {
        steps.push(chain("kernel_reduce_fractions", reduced, Vec::new()));
    }
    answer_last(steps);
    Ok(())
}

fn mul_chain(factors: &[Expr]) -> Result<Vec<ChainStep>, Unsupported> {
    let Some(parts) = factors
        .iter()
        .map(split_fraction)
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(Vec::new());
    };
    if parts.iter().all(|part| part.denom == Expr::int(1)) {
        return Ok(Vec::new());
    }
    let (Some(numer), Some(denom)) = (
        parts
            .iter()
            .map(|part| numeric(&part.numer))
            .collect::<Option<Vec<_>>>()
            .and_then(|values| {
                values
                    .into_iter()
                    .try_fold(Rat::one(), |total, value| total.checked_mul(&value).ok())
            }),
        parts
            .iter()
            .map(|part| integer_value(&part.denom))
            .collect::<Option<Vec<_>>>()
            .and_then(|values| values.into_iter().try_fold(1i64, i64::checked_mul)),
    ) else {
        return Ok(Vec::new());
    };
    let combined = fraction(
        product(parts.iter().map(|part| part.numer.clone()).collect()),
        product(parts.iter().map(|part| part.denom.clone()).collect()),
    );
    let evaluated = fraction(rat_expr(&numer), rat_expr(&Rat::from_i64(denom)));
    let original = Expr::mul(factors.to_vec());
    let mut steps = Vec::new();
    if crate::display_ast::expr_to_display(&original)
        != crate::display_ast::expr_to_display(&combined)
    {
        steps.push(chain("kernel_reduce_fractions", combined, Vec::new()));
    }
    if steps.last().map(|step| &step.after) != Some(&evaluated) && evaluated != original {
        steps.push(chain(
            "kernel_eval_exact_arith",
            evaluated.clone(),
            Vec::new(),
        ));
    }
    let Ok(value) = numer.checked_div(&Rat::from_i64(denom)) else {
        return Ok(steps);
    };
    let reduced = rat_expr(&value);
    if steps.last().map(|step| &step.after) != Some(&reduced) {
        steps.push(chain("kernel_reduce_fractions", reduced, Vec::new()));
    }
    answer_last(&mut steps);
    Ok(steps)
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    fn fraction_expr(numer: i64, denom: i64) -> Expr {
        Expr::mul(vec![
            Expr::int(numer),
            Expr::pow(Expr::int(denom), Expr::int(-1)),
        ])
    }
    #[test]
    fn single_fraction_detects_nested_mul_and_signs() {
        let flat = Expr::mul(vec![
            Expr::int(-1),
            Expr::int(6),
            Expr::pow(Expr::int(8), Expr::int(-1)),
        ]);
        assert_eq!(single_fraction(&flat), Some((Rat::from_i64(-6), 8)));
        for (numer, denom, expected) in [
            (6, 8, Expr::rat(3, 4)),
            (-6, 8, Expr::rat(-3, 4)),
            (6, -8, Expr::rat(-3, 4)),
            (-6, -8, Expr::rat(3, 4)),
        ] {
            let step = reduce_single_fraction(&fraction_expr(numer, denom)).unwrap();
            assert_eq!((step.rule, step.after), ("reduce_fraction", expected));
        }
    }
    #[test]
    fn add_chain_uses_the_least_common_multiple() {
        let steps = add_chain(&[Expr::rat(2, 3), Expr::rat(5, 6)]).unwrap();
        assert_eq!(
            steps.first().unwrap().after,
            Expr::add(vec![
                fraction(Expr::int(4), Expr::int(6)),
                fraction(Expr::int(5), Expr::int(6)),
            ])
        );
        assert_eq!(steps.last().unwrap().after, Expr::rat(3, 2));
    }
}
