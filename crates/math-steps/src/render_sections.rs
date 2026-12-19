//! Structured TeX property sections for M4 answers.

#![forbid(unsafe_code)]

use math_core::display_ast::{AtomKind, DisplayNode, expr_to_display, interval_set_to_display};
use math_core::{
    Answer, ComplexForm, ConicProperties, EigenResult, Expr, FunctionAnalysis, RelOp,
    SeriesConvergence, SymbolId,
};

use crate::card::{Locale, PropertyRow, PropertySection, TextSpan};
use crate::render_detail::render_domain_spans;
use crate::render_labels::Label;
use crate::render_m4_spans::{
    asymptote_spans, center_span, column_vector_display, extremum_spans, math_list_spans,
    points_list_spans,
};
use crate::render_m4_text::{conic_kind_text, parity_text, series_test_text, verdict_text};

/// Renders structured property sections for answers that carry properties.
pub(crate) fn render_structured_sections(answer: &Answer, locale: Locale) -> Vec<PropertySection> {
    match answer {
        Answer::Conic(props) => conic_sections(props, locale),
        Answer::FunctionAnalysis(analysis) => function_sections(analysis, locale),
        Answer::Eigen(result) => eigen_sections(result, locale),
        Answer::Complex(form) => complex_sections(form, locale),
        Answer::Series(value) => series_sections(value, locale),
        _ => Vec::new(),
    }
}

fn section(id: &str, caption: Label, locale: Locale, rows: Vec<PropertyRow>) -> PropertySection {
    PropertySection {
        id: id.to_owned(),
        title: caption.get(locale).to_owned(),
        rows,
    }
}

fn row_spans(caption: Label, value_spans: Vec<TextSpan>, locale: Locale) -> PropertyRow {
    PropertyRow {
        label: caption.get(locale).to_owned(),
        value_spans,
    }
}

fn row_text(caption: Label, text: String, locale: Locale) -> PropertyRow {
    row_spans(caption, vec![TextSpan::text(text)], locale)
}

fn row_expr(caption: Label, expr: &Expr, locale: Locale) -> PropertyRow {
    row_spans(caption, vec![TextSpan::math(expr_to_display(expr))], locale)
}

fn conic_sections(props: &ConicProperties, locale: Locale) -> Vec<PropertySection> {
    let eq = crate::render_m4_spans::conic_display_eq(props);
    let mut rows = vec![
        row_text(Label::KIND, conic_kind_text(props.kind, locale), locale),
        row_expr(Label::CANONICAL, &eq, locale),
    ];
    if let Some((x, y)) = &props.center {
        rows.push(row_spans(
            Label::TITLE_CENTER,
            vec![center_span(x, y)],
            locale,
        ));
    }
    if !props.foci.is_empty() {
        rows.push(row_spans(
            Label::TITLE_FOCI,
            points_list_spans(&props.foci),
            locale,
        ));
    }
    if !props.vertices.is_empty() {
        rows.push(row_spans(
            Label::TITLE_VERTICES,
            points_list_spans(&props.vertices),
            locale,
        ));
    }
    if let Some(ecc) = &props.eccentricity {
        rows.push(row_expr(Label::TITLE_ECCENTRICITY, ecc, locale));
    }
    if !props.asymptotes.is_empty() {
        rows.push(row_spans(
            Label::TITLE_ASYMPTOTES,
            math_list_spans(&props.asymptotes),
            locale,
        ));
    }
    if !props.directrices.is_empty() {
        rows.push(row_spans(
            Label::TITLE_DIRECTRICES,
            math_list_spans(&props.directrices),
            locale,
        ));
    }
    vec![section("conic", Label::CONIC, locale, rows)]
}

fn function_sections(analysis: &FunctionAnalysis, locale: Locale) -> Vec<PropertySection> {
    let zeros_spans = if analysis.x_intercepts.is_empty() {
        vec![TextSpan::math(DisplayNode::atom(AtomKind::Const, "∅"))]
    } else {
        math_list_spans(&analysis.x_intercepts)
    };
    let zeros = if analysis.x_intercepts.len() == 1 {
        Label::TITLE_ZERO
    } else {
        Label::TITLE_ZEROS
    };
    let mut rows = vec![
        row_text(Label::PARITY, parity_text(analysis.parity, locale), locale),
        row_spans(
            Label::DOMAIN,
            render_domain_spans(&analysis.domain, locale),
            locale,
        ),
        row_spans(zeros, zeros_spans, locale),
    ];
    push_function_extras(analysis, locale, &mut rows);
    vec![section("function", Label::ANALYSIS, locale, rows)]
}

fn push_function_extras(analysis: &FunctionAnalysis, locale: Locale, rows: &mut Vec<PropertyRow>) {
    if let Some(y_intercept) = &analysis.y_intercept {
        rows.push(row_expr(Label::INTERCEPT, y_intercept, locale));
    }
    for asym in &analysis.asymptotes {
        rows.push(row_spans(
            Label::TITLE_ASYMPTOTE,
            asymptote_spans(asym, locale),
            locale,
        ));
    }
    if !analysis.critical_points.is_empty() {
        rows.push(row_spans(
            Label::TITLE_CRITICAL,
            math_list_spans(&analysis.critical_points),
            locale,
        ));
    }
    for extremum in &analysis.extrema {
        rows.push(row_spans(
            Label::TITLE_EXTREMUM,
            extremum_spans(extremum, locale),
            locale,
        ));
    }
    if !analysis.inflection_points.is_empty() {
        rows.push(row_spans(
            Label::TITLE_INFLECTION,
            math_list_spans(&analysis.inflection_points),
            locale,
        ));
    }
}

fn eigen_sections(result: &EigenResult, locale: Locale) -> Vec<PropertySection> {
    let mut rows = vec![row_expr(Label::CHARACTERISTIC, &result.char_poly, locale)];
    for pair in &result.pairs {
        let eq = Expr::rel(
            RelOp::Eq,
            Expr::Symbol(SymbolId::new("λ")),
            pair.eigenvalue.clone(),
        );
        let mut value_spans = vec![TextSpan::math(expr_to_display(&eq))];
        if !pair.eigenvectors.is_empty() {
            value_spans.push(TextSpan::text("; "));
            value_spans.push(TextSpan::math(DisplayNode::atom(AtomKind::Symbol, "v")));
            value_spans.push(TextSpan::text(" = "));
            for (idx, vec_coords) in pair.eigenvectors.iter().enumerate() {
                if idx > 0 {
                    value_spans.push(TextSpan::text(", "));
                }
                value_spans.push(TextSpan::math(column_vector_display(vec_coords)));
            }
        }
        rows.push(row_spans(Label::EIGENPAIR, value_spans, locale));
    }
    vec![section("eigen", Label::EIGENPAIRS, locale, rows)]
}

fn complex_sections(form: &ComplexForm, locale: Locale) -> Vec<PropertySection> {
    let rows = vec![
        row_expr(Label::RECTANGULAR, &form.rectangular, locale),
        row_expr(Label::TITLE_MODULUS, &form.modulus, locale),
        row_expr(Label::TITLE_ARGUMENT, &form.argument, locale),
        row_expr(Label::TITLE_POLAR, &form.polar, locale),
        row_expr(Label::TITLE_EXPONENTIAL, &form.exponential, locale),
    ];
    vec![section("complex", Label::COMPLEX, locale, rows)]
}

fn series_sections(value: &SeriesConvergence, locale: Locale) -> Vec<PropertySection> {
    let mut rows = vec![
        row_text(Label::VERDICT, verdict_text(value, locale), locale),
        row_text(Label::TEST, series_test_text(value.test, locale), locale),
    ];
    if let Some(radius) = &value.radius {
        rows.push(row_expr(Label::TITLE_RADIUS, radius, locale));
    }
    if let Some(interval) = &value.interval {
        let display = interval_set_to_display(std::slice::from_ref(interval));
        rows.push(row_spans(
            Label::INTERVAL,
            vec![TextSpan::math(display)],
            locale,
        ));
    }
    if let Some(sum) = &value.sum {
        rows.push(row_expr(Label::TITLE_SUM, sum, locale));
    }
    vec![section("series", Label::SERIES, locale, rows)]
}
