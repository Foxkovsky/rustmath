//! Focus localized titles and summaries on the verified work in each step.

use math_core::display_ast::{AtomKind, DisplayNode, expr_to_display};
use math_core::{
    Expr, FuncKind, MathConst, Obligation, OdeStepKind, RelOp, Step, StepDetail, StepKind,
};

use crate::render_spans::localized;
use crate::{Locale, StepCard, StepDetailCard, TextSpan};

/// Keep the rule and its theory card while describing the particular phase of the proof.
pub(crate) fn refine(cards: &mut [StepCard], steps: &[Step], locale: Locale) {
    for (card, step) in cards.iter_mut().zip(steps) {
        if let Some((en, ru)) = phase_caption(card, step) {
            card.text = localized(locale, en, ru);
            card.title_spans = vec![TextSpan::text(&card.text)];
        }
        if let Obligation::OdeStep {
            kind: OdeStepKind::Superposition { y_h, y_p },
            ..
        } = &step.obligation
        {
            let homogeneous = localized(locale, "Homogeneous solution: ", "Однородное решение: ");
            let particular = localized(locale, ". Particular solution: ", ". Частное решение: ");
            let sum = localized(locale, ". Add the two solutions", ". Сложим оба решения");
            card.text = format!("{homogeneous}{y_h}{particular}{y_p}{sum}");
            card.title_spans = vec![
                TextSpan::text(&homogeneous),
                TextSpan::math(expr_to_display(y_h)),
                TextSpan::text(&particular),
                TextSpan::math(expr_to_display(y_p)),
                TextSpan::text(&sum),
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
        card.text = localized(
            locale,
            "State the closed form of the sum",
            "Запишем формулу суммы",
        );
        card.title_spans = vec![TextSpan::text(&card.text)];
        let identity = Expr::rel(RelOp::Eq, previous.before.clone(), step.after.clone());
        card.summary_spans = vec![TextSpan::math(expr_to_display(&identity))];
    }
}

fn calculus_caption(step: &Step) -> Option<(&'static str, &'static str)> {
    if step.obligation == Obligation::DerivativeCheck {
        let at = |e: &Expr| matches!(e,Expr::FuncCall{name,..} if name.as_str()=="eval_at");
        if at(&step.after) {
            return Some((
                "Differentiate before evaluating at the point",
                "Сначала найдём производную",
            ));
        }
        if at(&step.before) {
            return Some((
                "Substitute the given point into the derivative",
                "Подставим заданную точку в производную",
            ));
        }
        if step.before.free_symbols().is_empty() && !matches!(step.before, Expr::Deriv { .. }) {
            return Some(("Evaluate the result exactly", "Вычислим точное значение"));
        }
    }
    match (step.rule.as_str(), &step.detail) {
        ("ode_char_equation", Some(StepDetail::Calculations(rows)))
            if rows.iter().any(|r| r.lhs == Some(Expr::sym("Re P"))) =>
        {
            Some((
                "The forcing exponent is a simple characteristic root. Multiply the resonant trial by x",
                "Показатель экспоненты правой части — простой характеристический корень. Умножим резонансную часть пробного решения на x",
            ))
        }
        ("ode_second_const_coeff", Some(StepDetail::Calculations(rows)))
            if rows.iter().any(|r| r.lhs == Some(Expr::sym("W"))) =>
        {
            Some((
                "Compute the Wronskian and integrate the derivatives of the two parameters",
                "Вычислим вронскиан и проинтегрируем производные обоих параметров",
            ))
        }
        _ => None,
    }
}
fn phase_caption(card: &StepCard, step: &Step) -> Option<(&'static str, &'static str)> {
    if let Some(text) = calculus_caption(step) {
        return Some(text);
    }
    let unchanged = card.kind == StepKind::Conclusion && card.before_display == card.after_display;
    match (step.rule.as_str(), &step.detail) {
        ("poly_higher_factor_roots", _) if step.obligation == Obligation::EqAddSub => Some((
            "Factor the left side of the equation",
            "Разложим левую часть уравнения на множители",
        )),
        (
            "radical_eq_isolate_square" | "rational_eq_clear_denom",
            Some(StepDetail::SubProof(_)),
        ) => Some((
            "Solve the reduced equation to find candidate roots",
            "Решим полученное уравнение и найдём возможные корни",
        )),
        (
            "radical_eq_isolate_square" | "rational_eq_clear_denom",
            Some(StepDetail::RootChecks(_)),
        ) => Some((
            "Check the candidates in the original equation",
            "Проверим найденные корни в исходном уравнении",
        )),
        ("matrix_eigen_eval", _) if repeated_eigenvalue(step) => Some((
            "Find a basis of eigenvectors or complete a Jordan chain",
            "Найдём базис собственных векторов или построим жорданову цепочку",
        )),
        ("sum_finite_eval", _) if !matches!(step.before, Expr::Sum { .. }) => Some((
            "Evaluate the resulting expression",
            "Вычислим значение полученного выражения",
        )),
        ("arith_simplify_radicals", _)
            if contains_root(&step.before) && common_basis(&step.after) =>
        {
            Some((
                "Express the quotient in powers of a common radical",
                "Выразим частное через степени корня с общим показателем",
            ))
        }
        ("reduce_fraction", _) if unchanged && matches!(step.after, Expr::Rat(_)) => Some((
            "The fraction is already in lowest terms",
            "Дробь уже несократима",
        )),
        ("trig_evaluate_special", _) if unchanged && !step.after.free_symbols().is_empty() => {
            Some((
                "Keep the symbolic expression and identify its variables",
                "Сохраним точное выражение и укажем его переменные",
            ))
        }
        ("matrix_arith_eval", _) if unchanged && matches!(step.before, Expr::Matrix(_)) => Some((
            "Count the rows and columns of the given matrix",
            "Определим размер заданной матрицы",
        )),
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
    let label = |en, ru| TextSpan::text(localized(locale, en, ru));
    let number = |n: String| TextSpan::math(DisplayNode::atom(AtomKind::Number, n));
    let math = |e: &Expr| TextSpan::math(expr_to_display(e));
    match (&step.after, step.rule.as_str()) {
        (Expr::Matrix(rows), "matrix_arith_eval") => Some(vec![
            label("Rows ", "Строки "),
            number(rows.len().to_string()),
            label(", columns ", ", столбцы "),
            number(rows.first()?.len().to_string()),
        ]),
        (Expr::Rat(r), "reduce_fraction") => Some(vec![
            label("Numerator ", "Числитель "),
            math(&Expr::Int(r.numer())),
            label(", denominator ", ", знаменатель "),
            math(&Expr::Int(r.denom())),
        ]),
        (expr, "trig_evaluate_special" | "kernel_eval_exact_arith") => {
            let vars = expr.free_symbols();
            if vars.is_empty() {
                return None;
            }
            let mut summary = vec![label("Free variables ", "Свободные переменные ")];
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
                label("Real term ", "Действительное слагаемое "),
                math(real.unwrap_or(&Expr::int(0))),
                label(", imaginary term ", ", мнимое слагаемое "),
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
