//! Localized M4 final-answer rendering.
//!
//! Additive to `render.rs`: every function here returns `None` for non-M4
//! answers so M1-M3 rendering stays byte-identical. Numeric series
//! limits are never worded as proved.

use crate::render_labels::Label;
use crate::render_m4_text::{
    asymptote_text, completeness_text, conic_kind_text, extremum_text, ode_form_text, parity_text,
    series_test_text, verdict_text,
};
use crate::{Locale, catalog::Catalog};
use math_core::{
    Answer, ComplexForm, Confidence, ConicProperties, EigenResult, Expr, FunctionAnalysis,
    OdeSolution, SeriesConvergence,
};

/// Renders M4 answers; `None` for non-M4 answers.
pub(crate) fn render_answer_m4(
    answer: &Answer,
    catalog: &Catalog,
    locale: Locale,
    confidence: Confidence,
) -> Option<String> {
    match answer {
        Answer::Complex(form) => Some(render_complex(form, catalog, locale)),
        Answer::Series(value) => Some(render_series(value, catalog, locale, confidence)),
        Answer::Eigen(result) => Some(render_eigen(result, catalog, locale)),
        Answer::Conic(props) => Some(render_conic(props, catalog, locale)),
        Answer::FunctionAnalysis(analysis) => Some(render_function(analysis, catalog, locale)),
        Answer::Ode(solution) => Some(render_ode(solution, catalog, locale)),
        _ => None,
    }
}

fn label(catalog: &Catalog, key: &str, locale: Locale) -> String {
    catalog
        .render(key, &[], locale)
        .unwrap_or_else(|_| key.to_owned())
}

fn exprs(items: &[Expr]) -> String {
    items
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ")
}

fn points(items: &[(Expr, Expr)]) -> String {
    items
        .iter()
        .map(|(x, y)| format!("({x}, {y})"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn render_complex(form: &ComplexForm, catalog: &Catalog, locale: Locale) -> String {
    let head = label(catalog, "answer_complex", locale);
    let modulus = Label::MODULUS.get(locale);
    let argument = Label::ARGUMENT.get(locale);
    let polar = Label::POLAR.get(locale);
    let exponential = Label::EXPONENTIAL.get(locale);
    format!(
        "{head}: {} ({modulus} {}, {argument} {}; {polar} {}; {exponential} {})",
        form.rectangular, form.modulus, form.argument, form.polar, form.exponential,
    )
}

fn render_series(
    value: &SeriesConvergence,
    catalog: &Catalog,
    locale: Locale,
    confidence: Confidence,
) -> String {
    let head = label(catalog, "answer_series", locale);
    let mut parts = vec![
        verdict_text(value, locale),
        series_test_text(value.test, locale),
    ];
    if let Some(radius) = &value.radius {
        parts.push(format!("{} {radius}", Label::RADIUS.get(locale)));
    }
    if let Some(interval) = &value.interval {
        parts.push(format!("{interval}"));
    }
    if let Some(sum) = &value.sum {
        parts.push(format!("{} {sum}", Label::SUM.get(locale)));
    }
    if confidence == Confidence::Numeric {
        parts.push(Label::NUMERIC.get(locale).into());
    }
    format!("{head}: {}", parts.join("; "))
}

fn render_eigen(result: &EigenResult, catalog: &Catalog, locale: Locale) -> String {
    let head = label(catalog, "answer_eigen", locale);
    let pairs = result.pairs.iter().map(|pair| {
        let vectors = pair
            .eigenvectors
            .iter()
            .map(|v| format!("[{}]", exprs(v)))
            .collect::<Vec<_>>();
        let vectors = vectors.join(", ");
        format!(
            "{} {} ({} {}; {} {vectors})",
            Label::EIGENVALUE.get(locale),
            pair.eigenvalue,
            Label::MULTIPLICITY.get(locale),
            pair.multiplicity,
            Label::VECTORS.get(locale)
        )
    });
    let pairs = pairs.collect::<Vec<_>>().join("; ");
    let char_poly = &result.char_poly;
    format!(
        "{head}: {} {char_poly}; {pairs}",
        Label::CHAR_POLY.get(locale)
    )
}

fn render_conic(props: &ConicProperties, catalog: &Catalog, locale: Locale) -> String {
    let head = label(catalog, "answer_conic", locale);
    let mut parts = vec![
        conic_kind_text(props.kind, locale),
        props.canonical_eq.to_string(),
    ];
    if let Some((x, y)) = &props.center {
        parts.push(format!("{} ({x}, {y})", Label::CENTER.get(locale)));
    }
    if let Some((cos, sin)) = &props.rotation {
        parts.push(format!(
            "{} (cos {cos}, sin {sin})",
            Label::ROTATION.get(locale)
        ));
    }
    if !props.foci.is_empty() {
        let foci = points(&props.foci);
        parts.push(format!("{} {foci}", Label::FOCI.get(locale)));
    }
    if !props.vertices.is_empty() {
        let vertices = points(&props.vertices);
        parts.push(format!("{} {vertices}", Label::VERTICES.get(locale)));
    }
    if let Some(eccentricity) = &props.eccentricity {
        parts.push(format!(
            "{} {eccentricity}",
            Label::ECCENTRICITY.get(locale)
        ));
    }
    if !props.asymptotes.is_empty() {
        let items = exprs(&props.asymptotes);
        parts.push(format!("{} {items}", Label::ASYMPTOTES.get(locale)));
    }
    if !props.directrices.is_empty() {
        let items = exprs(&props.directrices);
        parts.push(format!("{} {items}", Label::DIRECTRICES.get(locale)));
    }
    format!("{head}: {}", parts.join("; "))
}

fn render_function(analysis: &FunctionAnalysis, catalog: &Catalog, locale: Locale) -> String {
    let head = label(catalog, "answer_function_analysis", locale);
    let var = &analysis.var;
    let mut parts = vec![
        format!("{} {var}", Label::FUNCTION.get(locale)),
        parity_text(analysis.parity, locale),
    ];
    let intercepts = exprs(&analysis.x_intercepts);
    parts.push(format!(
        "{} [{intercepts}]",
        Label::X_INTERCEPTS.get(locale)
    ));
    let origin = analysis
        .y_intercept
        .as_ref()
        .map_or_else(|| Label::NONE.get(locale).into(), ToString::to_string);
    parts.push(format!("{} {origin}", Label::Y_INTERCEPT.get(locale)));
    for item in &analysis.asymptotes {
        parts.push(asymptote_text(item, locale));
    }
    if !analysis.critical_points.is_empty() {
        let items = exprs(&analysis.critical_points);
        parts.push(format!("{} {items}", Label::CRITICAL.get(locale)));
    }
    for item in &analysis.extrema {
        parts.push(extremum_text(item, locale));
    }
    if !analysis.inflection_points.is_empty() {
        let items = exprs(&analysis.inflection_points);
        parts.push(format!("{} {items}", Label::INFLECTION.get(locale)));
    }
    let total: usize = analysis.graph_samples.iter().map(Vec::len).sum();
    parts.push(format!("{} {total}", Label::SAMPLES.get(locale)));
    format!("{head}: {}", parts.join("; "))
}

fn render_ode(solution: &OdeSolution, catalog: &Catalog, locale: Locale) -> String {
    let head = label(catalog, "answer_ode", locale);
    let mut parts = vec![
        ode_form_text(solution.form, locale),
        solution.relation.to_string(),
    ];
    parts.push(completeness_text(solution.completeness, locale));
    if !solution.constants.is_empty() {
        let names = solution
            .constants
            .iter()
            .map(|n| n.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        parts.push(format!("{} {names}", Label::CONSTANTS.get(locale)));
    }
    if !solution.singular_solutions.is_empty() {
        let items = exprs(&solution.singular_solutions);
        parts.push(format!("{} {items}", Label::SINGULAR.get(locale)));
    }
    if !solution.excluded_values.is_empty() {
        let items = exprs(&solution.excluded_values);
        parts.push(format!("{} {items}", Label::EXCLUDED.get(locale)));
    }
    format!("{head}: {}", parts.join("; "))
}
