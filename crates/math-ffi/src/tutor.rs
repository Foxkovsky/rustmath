//! Translate a checked lesson into the internal application contract.
//! Only a structural mismatch permits the client to try an unmigrated route.
use crate::{
    api::locale_of,
    api_errors::{error_response, fixed_message},
    dto::{
        ErrorCodeDto, SolveRequest, SolveResponse, StepCardDto, TheoryCardDto, VerifySummaryDto,
    },
    dto_display::{AtomKind, TextSpanDto as Span},
    tutor_display::Formula,
    tutor_plot,
};
use math_steps::affine::{self, Caption, Labels};
use math_tutor::{Answer, Lesson, Move, Presentation, linear};
use rustmath::{Budget, Error, Limits, Result, Status};

const CERTIFIED: &str = "certified";

pub(super) fn solve(req: &SolveRequest, latex: &str) -> SolveResponse {
    use ErrorCodeDto as Code;
    let fail = |code, detail: &str| {
        error_response(
            req,
            code,
            fixed_message(code, req.locale),
            detail.to_owned(),
            vec![],
        )
    };
    if req.editor_ast.is_some() || !req.protocol_input.is_empty() {
        return fail(Code::ParseError, "conflicting_inputs");
    }
    if req.target_var.is_some()
        || req.system_vars.is_some()
        || req.method.is_some()
        || req.area_mode
        || req.deriv_order.is_some()
        || req.allow_complex
        || req.analysis_mode.is_some()
        || req.mixed_answers
    {
        return fail(Code::OutOfScope, "unsupported_lesson_options");
    }
    let mode = if req.preview_only {
        Presentation::Preview
    } else {
        Presentation::Full
    };
    let mut budget = Budget::new(Limits::MOBILE);
    let result = linear(latex, mode, &mut budget).and_then(|lesson| {
        lesson
            .map(|l| render(&l, affine::labels(locale_of(req.locale)), &mut budget))
            .transpose()
    });
    match result {
        Ok(Some(response)) => response,
        Ok(None) => fail(Code::OutOfScope, "tutor_not_applicable"),
        Err(e) => {
            let code = match e {
                Error::Parse(_) | Error::Invalid(_) => Code::ParseError,
                Error::Resource(_) | Error::Evidence(rustmath::CertError::BudgetExceeded(_)) => {
                    Code::StepLimitExceeded
                }
                Error::Unsupported(_) => Code::OutOfScope,
                Error::Evidence(_) | Error::Invariant(_) => Code::VerificationFailed,
                _ => Code::InternalRenderError,
            };
            fail(code, e.code())
        }
    }
}

fn render(lesson: &Lesson, labels: &Labels, b: &mut Budget) -> Result<SolveResponse> {
    if lesson.endpoint().conclusion().status != Status::Certified {
        return Err(Error::Invariant("unchecked lesson"));
    }
    let source = Formula::read(lesson.source(), b)?;
    let domain = Formula::atom(&format!("{} ∈ ℝ", lesson.variable()), AtomKind::Const);
    let answer = match lesson.answer() {
        Answer::Unique { equation, .. } => Formula::read(equation, b)?,
        Answer::AllReals => domain.clone(),
        Answer::Empty => Formula::atom("∅", AtomKind::Const),
    };
    let steps = steps(lesson, labels, &source, &answer, b)?;
    let count = index(&steps)?;
    let plot = if let Some(graph) = lesson.graph() {
        tutor_plot::plot(
            graph,
            lesson.variable(),
            labels.graph(lesson.answer()),
            &answer.text,
            b,
        )?
    } else {
        None
    };
    Ok(SolveResponse {
        ok: true,
        input_kind: Some("latex".into()),
        problem: source.text,
        problem_display: Some(source.node),
        method_id: "affine_balance".into(),
        method_label: labels.method.into(),
        answer: answer.text,
        answer_spans: vec![Span::math(answer.node)],
        domain: domain.text,
        domain_spans: vec![Span::math(domain.node)],
        steps,
        plot,
        verified: true,
        completeness: Some(crate::dto::CompletenessDto::Complete),
        verified_step_count: count,
        confidence: CERTIFIED.into(),
        confidence_label: labels.certified.into(),
        verify: VerifySummaryDto {
            passed: true,
            step_count: count,
            overall_confidence: CERTIFIED.into(),
            confidence_label: labels.certified.into(),
        },
        is_preview: lesson.presentation() == Presentation::Preview,
        ..Default::default()
    })
}

fn index(steps: &[StepCardDto]) -> Result<u32> {
    u32::try_from(steps.len()).map_err(|_| Error::Invariant("too many lesson steps"))
}

fn steps(
    lesson: &Lesson,
    labels: &Labels,
    source: &Formula,
    answer: &Formula,
    b: &mut Budget,
) -> Result<Vec<StepCardDto>> {
    let mut cards = Vec::new();
    if lesson.presentation() == Presentation::Preview {
        return Ok(cards);
    }
    let mut before = source.clone();
    let mut expected = lesson.source();
    for step in lesson.steps() {
        if step.before() != expected || !step.proof().accepted() {
            return Err(Error::Invariant("broken lesson path"));
        }
        let (rule, operand) = match step.action() {
            Move::Add { term } => ("balance_add", Some(Formula::read(term, b)?)),
            Move::Divide { divisor } => ("balance_divide", Some(Formula::read(divisor, b)?)),
            Move::Exchange => ("balance_exchange", None),
            Move::Simplify => ("collect_terms", None),
        };
        let after = Formula::read(step.after(), b)?;
        let caption = labels.operation(step.action());
        let title = title(caption.title, operand)?;
        cards.push(card(
            index(&cards)?,
            rule,
            caption,
            title,
            &before,
            &after,
            labels,
        ));
        before = after;
        expected = step.after();
    }
    let caption = labels.conclusion(lesson.answer());
    let mut last = card(
        index(&cards)?,
        "affine_conclusion",
        caption,
        title(caption.title, None)?,
        &before,
        &before,
        labels,
    );
    last.kind = "conclusion".into();
    last.summary_spans = vec![Span::math(answer.node.clone())];
    cards.push(last);
    Ok(cards)
}

fn title(template: &str, operand: Option<Formula>) -> Result<(String, Vec<Span>)> {
    match (template.split_once("{value}"), operand) {
        (None, None) => Ok((template.into(), vec![Span::text(template)])),
        (Some((prefix, suffix)), Some(f)) => {
            let mut spans = Vec::new();
            if !prefix.is_empty() {
                spans.push(Span::text(prefix));
            }
            spans.push(Span::math(f.node));
            if !suffix.is_empty() {
                spans.push(Span::text(suffix));
            }
            Ok((format!("{prefix}{}{suffix}", f.text), spans))
        }
        _ => Err(Error::Invariant("invalid lesson translation")),
    }
}

fn card(
    index: u32,
    rule: &str,
    caption: Caption,
    (text, title_spans): (String, Vec<Span>),
    before: &Formula,
    after: &Formula,
    labels: &Labels,
) -> StepCardDto {
    let why = TheoryCardDto {
        rule_id: rule.into(),
        explanation: caption.why.into(),
        explanation_spans: vec![Span::text(caption.why)],
        example_before: before.text.clone(),
        example_after: after.text.clone(),
        example_before_display: Some(before.node.clone()),
        example_after_display: Some(after.node.clone()),
        ..Default::default()
    };
    StepCardDto {
        index,
        rule_id: rule.into(),
        explain_key: rule.into(),
        text,
        title_spans,
        before: before.text.clone(),
        after: after.text.clone(),
        before_display: Some(before.node.clone()),
        after_display: Some(after.node.clone()),
        why: Some(why),
        kind: "transform".into(),
        verified: true,
        confidence: CERTIFIED.into(),
        confidence_label: labels.certified.into(),
        ..Default::default()
    }
}
