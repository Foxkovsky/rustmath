//! Focus localized titles and summaries on the verified work in each step.

use math_core::display_ast::{AtomKind, DisplayNode, expr_to_display};
use math_core::{
    Expr, FuncKind, MathConst, Obligation, OdeStepKind, RelOp, Step, StepDetail, StepKind,
};

use crate::render_labels::Label;
use crate::{Locale, StepCard, StepDetailCard, TextSpan};

/// Keep the rule and its theory card while describing the particular phase of the proof.
pub(crate) fn refine(cards: &mut [StepCard], steps: &[Step], locale: Locale) {
    for (card, step) in cards.iter_mut().zip(steps) {
        if let Some(caption) = phase_caption(card, step) {
            card.text = caption.get(locale).to_owned();
            card.title_spans = vec![TextSpan::text(&card.text)];
        }
        if let Obligation::OdeStep {
            kind: OdeStepKind::Superposition { y_h, y_p },
            ..
        } = &step.obligation
        {
            let homogeneous = Label::HOMOGENEOUS.get(locale);
            let particular = Label::TITLE_PARTICULAR.get(locale);
            let sum = Label::ADD_SOLUTIONS.get(locale);
            card.text = format!("{homogeneous}{y_h}{particular}{y_p}{sum}");
            card.title_spans = vec![
                TextSpan::text(homogeneous),
                TextSpan::math(expr_to_display(y_h)),
                TextSpan::text(particular),
                TextSpan::math(expr_to_display(y_p)),
                TextSpan::text(sum),
            ];
        }
        if card.kind == StepKind::Conclusion {
            focus_conclusion(card, step, locale);
        }
    }
    for (index, step) in steps.iter().enumerate().skip(1) {
        let (previous, current) = cards.split_at_mut(index);
        let last = &previous[index - 1];
        let card = &mut current[0];
        if card.kind == StepKind::Conclusion && card.rule_id == "sum_finite_eval" {
            focus_sum(card, &steps[index - 1], step, locale);
        }
        if card.rule_id != last.rule_id || card.title_spans != last.title_spans {
            continue;
        }
        if let Some(focus) = repeated_operand(step) {
            card.text.push_str(&format!(" · {focus}"));
            card.title_spans.push(TextSpan::text(" · "));
            card.title_spans
                .push(TextSpan::math(expr_to_display(focus)));
        }
    }
}

// Keep the summation bounds visible when the verified closed form needs no evaluation.
fn focus_sum(card: &mut StepCard, previous: &Step, step: &Step, locale: Locale) {
    if previous.rule == step.rule
        && matches!(previous.before, Expr::Sum { .. })
        && previous.after == step.before
        && step.before == step.after
    {
        card.text = Label::CLOSED_FORM.get(locale).to_owned();
        card.title_spans = vec![TextSpan::text(&card.text)];
        let identity = Expr::rel(RelOp::Eq, previous.before.clone(), step.after.clone());
        card.summary_spans = vec![TextSpan::math(expr_to_display(&identity))];
    }
}

fn calculus_caption(step: &Step) -> Option<Label> {
    if step.obligation == Obligation::DerivativeCheck {
        let at = |e: &Expr| matches!(e,Expr::FuncCall{name,..} if name.as_str()=="eval_at");
        if at(&step.after) {
            return Some(Label::DIFFERENTIATE);
        }
        if at(&step.before) {
            return Some(Label::EVALUATE_DERIVATIVE);
        }
        if step.before.free_symbols().is_empty() && !matches!(step.before, Expr::Deriv { .. }) {
            return Some(Label::EXACT_VALUE);
        }
    }
    match (step.rule.as_str(), &step.detail) {
        ("ode_char_equation", Some(StepDetail::Calculations(rows)))
            if rows.iter().any(|r| r.lhs == Some(Expr::sym("Re P"))) =>
        {
            Some(Label::RESONANCE)
        }
        ("ode_second_const_coeff", Some(StepDetail::Calculations(rows)))
            if rows.iter().any(|r| r.lhs == Some(Expr::sym("W"))) =>
        {
            Some(Label::WRONSKIAN)
        }
        _ => None,
    }
}
fn phase_caption(card: &StepCard, step: &Step) -> Option<Label> {
    if let Some(text) = calculus_caption(step) {
        return Some(text);
    }
    let unchanged = card.kind == StepKind::Conclusion && card.before_display == card.after_display;
    match (step.rule.as_str(), &step.detail) {
        ("poly_higher_factor_roots", _) if step.obligation == Obligation::EqAddSub => {
            Some(Label::FACTOR)
        }
        (
            "radical_eq_isolate_square" | "rational_eq_clear_denom",
            Some(StepDetail::SubProof(_)),
        ) => Some(Label::CANDIDATES),
        (
            "radical_eq_isolate_square" | "rational_eq_clear_denom",
            Some(StepDetail::RootChecks(_)),
        ) => Some(Label::CHECK_ROOTS),
        ("matrix_eigen_eval", _) if repeated_eigenvalue(step) => Some(Label::EIGENBASIS),
        ("sum_finite_eval", _) if !matches!(step.before, Expr::Sum { .. }) => Some(Label::EVALUATE),
        ("arith_simplify_radicals", _)
            if contains_root(&step.before) && common_basis(&step.after) =>
        {
            Some(Label::COMMON_RADICAL)
        }
        ("reduce_fraction", _) if unchanged && matches!(step.after, Expr::Rat(_)) => {
            Some(Label::REDUCED)
        }
        ("trig_evaluate_special", _) if unchanged && !step.after.free_symbols().is_empty() => {
            Some(Label::VARIABLES)
        }
        ("matrix_arith_eval", _) if unchanged && matches!(step.before, Expr::Matrix(_)) => {
            Some(Label::DIMENSIONS)
        }
        _ => None,
    }
}

fn repeated_eigenvalue(step: &Step) -> bool {
    if !matches!(
        step.obligation,
        Obligation::OdeStep {
            kind: OdeStepKind::SystemModes,
            ..
        }
    ) {
        return false;
    }
    let Expr::System(rows) = &step.after else {
        return false;
    };
    matches!(rows.as_slice(), [Expr::Rel(_, _, a), _, Expr::Rel(_, _, b), _] if a == b)
}

pub(super) fn is_pythagorean_pair(expr: &Expr) -> bool {
    fn square(expr: &Expr) -> Option<(&FuncKind, &[Expr])> {
        let Expr::Pow(base, exponent) = expr else {
            return None;
        };
        let Expr::Func(kind, args) = base.as_ref() else {
            return None;
        };
        (exponent.as_ref() == &Expr::int(2)).then_some((kind, args))
    }
    let Expr::Add(terms) = expr else { return false };
    let [a, b] = terms.as_slice() else {
        return false;
    };
    matches!((square(a), square(b)),
        (Some((FuncKind::Sin, x)), Some((FuncKind::Cos, y))) |
        (Some((FuncKind::Cos, x)), Some((FuncKind::Sin, y))) if x == y)
}

fn contains_root(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Root, _)) || expr.any_child(contains_root)
}

fn common_basis(expr: &Expr) -> bool {
    matches!(expr, Expr::Func(FuncKind::Root, args) if args.first() == Some(&Expr::int(12)))
        || expr.any_child(common_basis)
}

fn repeated_operand(step: &Step) -> Option<&Expr> {
    let focus = match &step.detail {
        Some(StepDetail::SubProof(proof)) => &proof.problem,
        _ => changed_part(&step.before, &step.after),
    };
    // Structured systems, matrices and long expressions have their own full-width rows.
    if matches!(
        focus,
        Expr::System(_) | Expr::Matrix(_) | Expr::Limit { .. }
    ) || step.rule.as_str() == "deriv_higher_order"
        || focus.node_count() > 32
    {
        return None;
    }
    Some(focus)
}

// Identify a single rewritten operand without comparing unrelated children of a changed operator.
fn changed_part<'a>(before: &'a Expr, after: &Expr) -> &'a Expr {
    let (a, b) = match (before, after) {
        (Expr::Add(a), Expr::Add(b)) | (Expr::Mul(a), Expr::Mul(b)) => (a, b),
        _ => return before,
    };
    let mut changes = a.iter().zip(b).filter(|(left, right)| left != right);
    if a.len() == b.len()
        && let Some((left, right)) = changes.next()
        && changes.next().is_none()
    {
        return changed_part(left, right);
    }
    before
}

fn focus_conclusion(card: &mut StepCard, step: &Step, locale: Locale) {
    if let Some(StepDetailCard::Calculations { lines }) = &mut card.detail {
        // Display ordering can collapse a verified reordering to just one visible expression.
        lines.retain_mut(|line| {
            if line.chain.len() > 1 || line.lhs.is_some() || line.formula.is_some() {
                return true;
            }
            if card.rule_id == "arith_prime_factor" {
                line.lhs.clone_from(&card.before_display);
                return true;
            }
            line.chain.first() != card.after_display.as_ref()
                || card.before_display != card.after_display
        });
        if lines.is_empty() {
            card.detail = None;
        }
    }
    // Keep the rectangular terms in the collapsed summary alongside expanded projections.
    if (card.detail.is_some() && card.rule_id != "complex_arith_eval")
        || !card.substeps.is_empty()
        || card.before_display != card.after_display
    {
        return;
    }
    let [TextSpan::Math { display }] = card.summary_spans.as_slice() else {
        return;
    };
    if Some(display) != card.after_display.as_ref() {
        return;
    }
    if let Some(summary) = unchanged_summary(step, locale) {
        card.summary_spans = summary;
    }
}

fn unchanged_summary(step: &Step, locale: Locale) -> Option<Vec<TextSpan>> {
    let label = |caption: Label| TextSpan::text(caption.get(locale));
    let number = |n: String| TextSpan::math(DisplayNode::atom(AtomKind::Number, n));
    let math = |e: &Expr| TextSpan::math(expr_to_display(e));
    match (&step.after, step.rule.as_str()) {
        (Expr::Matrix(rows), "matrix_arith_eval") => Some(vec![
            label(Label::ROWS),
            number(rows.len().to_string()),
            label(Label::COLUMNS),
            number(rows.first()?.len().to_string()),
        ]),
        (Expr::Rat(r), "reduce_fraction") => Some(vec![
            label(Label::NUMERATOR),
            math(&Expr::Int(r.numer())),
            label(Label::DENOMINATOR),
            math(&Expr::Int(r.denom())),
        ]),
        (expr, "trig_evaluate_special" | "kernel_eval_exact_arith") => {
            let vars = expr.free_symbols();
            if vars.is_empty() {
                return None;
            }
            let mut summary = vec![label(Label::FREE_VARIABLES)];
            for (index, var) in vars.into_iter().enumerate() {
                if index > 0 {
                    summary.push(TextSpan::text(", "));
                }
                summary.push(math(&Expr::Symbol(var)));
            }
            Some(summary)
        }
        (expr, "complex_arith_eval") => {
            let (real, imaginary) = rectangular_terms(expr)?;
            Some(vec![
                label(Label::REAL_TERM),
                math(real.unwrap_or(&Expr::int(0))),
                label(Label::IMAGINARY_TERM),
                math(imaginary),
            ])
        }
        _ => None,
    }
}

fn rectangular_terms(expr: &Expr) -> Option<(Option<&Expr>, &Expr)> {
    fn has_i(term: &Expr) -> bool {
        matches!(term, Expr::Const(MathConst::I)) || term.any_child(has_i)
    }
    let imaginary = |term: &Expr| {
        let i = Expr::constant(MathConst::I);
        *term == i
            || matches!(term, Expr::Mul(parts)
            if parts.iter().filter(|part| has_i(part)).count() == 1 && parts.contains(&i))
    };
    match expr {
        Expr::Add(terms) => match terms.as_slice() {
            [a, b] if imaginary(a) && !has_i(b) => Some((Some(b), a)),
            [a, b] if imaginary(b) && !has_i(a) => Some((Some(a), b)),
            _ => None,
        },
        e if imaginary(e) => Some((None, e)),
        _ => None,
    }
}
