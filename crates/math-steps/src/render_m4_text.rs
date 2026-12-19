//! Localized M4 label text for the answer renderers.

use crate::Locale;
use math_core::{Asymptote, Completeness, ConicKind, ConvergenceVerdict, OdeForm, SeriesTestKind};

use crate::render_labels::Label;

pub(super) fn verdict_text(value: &math_core::SeriesConvergence, locale: Locale) -> String {
    // At opposite ends absolute values agree, so a lone included endpoint is conditional.
    if value.radius.is_some()
        && let Some(interval) = &value.interval
    {
        match (
            interval.lower().is_inclusive(),
            interval.upper().is_inclusive(),
        ) {
            (true, false) => return Label::LEFT.get(locale).into(),
            (false, true) => return Label::RIGHT.get(locale).into(),
            _ => {}
        }
    }
    let label = match value.verdict {
        ConvergenceVerdict::ConvergesAbsolutely => Label::ABSOLUTE,
        ConvergenceVerdict::ConvergesConditionally => Label::CONDITIONAL,
        ConvergenceVerdict::Diverges => Label::DIVERGES,
        _ => Label::UNKNOWN_VERDICT,
    };
    label.get(locale).into()
}

pub(super) fn series_test_text(test: SeriesTestKind, locale: Locale) -> String {
    let label = match test {
        SeriesTestKind::DirectFinite => Label::FINITE,
        SeriesTestKind::Telescoping => Label::TELESCOPING,
        SeriesTestKind::Geometric => Label::GEOMETRIC,
        SeriesTestKind::PSeries => Label::P_SERIES,
        SeriesTestKind::NthTermDivergence => Label::NTH_TERM,
        SeriesTestKind::RatioTest => Label::RATIO,
        SeriesTestKind::RootTest => Label::ROOT,
        SeriesTestKind::AlternatingLeibniz => Label::LEIBNIZ,
        SeriesTestKind::LimitComparison => Label::COMPARISON,
        SeriesTestKind::IntegralTest => Label::INTEGRAL,
        _ => Label::UNKNOWN_TEST,
    };
    label.get(locale).into()
}

pub(super) fn conic_kind_text(kind: ConicKind, locale: Locale) -> String {
    let label = match kind {
        ConicKind::Circle => Label::CIRCLE,
        ConicKind::Ellipse => Label::ELLIPSE,
        ConicKind::Parabola => Label::PARABOLA,
        ConicKind::Hyperbola => Label::HYPERBOLA,
        ConicKind::DegeneratePoint => Label::POINT,
        ConicKind::DegenerateLines => Label::LINES,
        ConicKind::DegenerateEmpty => Label::EMPTY,
        _ => Label::UNKNOWN_CONIC,
    };
    label.get(locale).into()
}

pub(super) fn parity_text(parity: math_core::Parity, locale: Locale) -> String {
    let label = match parity {
        math_core::Parity::Even => Label::EVEN,
        math_core::Parity::Odd => Label::ODD,
        math_core::Parity::Neither => Label::NEITHER,
        _ => Label::UNKNOWN_PARITY,
    };
    label.get(locale).into()
}

pub(super) fn zeros_text(count: usize, locale: Locale) -> &'static str {
    if count == 1 {
        Label::ZERO
    } else {
        Label::ZEROS
    }
    .get(locale)
}

pub(super) fn asymptote_label(item: &Asymptote, locale: Locale) -> &'static str {
    let label = match item.kind {
        math_core::AsymptoteKind::Vertical => Label::VERTICAL,
        math_core::AsymptoteKind::Horizontal => Label::HORIZONTAL,
        math_core::AsymptoteKind::Oblique => Label::OBLIQUE,
        _ => Label::ASYMPTOTE,
    };
    label.get(locale)
}

pub(super) fn asymptote_text(item: &Asymptote, locale: Locale) -> String {
    format!("{} {}", asymptote_label(item, locale), item.expr)
}

pub(super) fn extremum_text(item: &math_core::Extremum, locale: Locale) -> String {
    let label = match item.kind {
        math_core::ExtremumKind::LocalMin => Label::MIN,
        math_core::ExtremumKind::LocalMax => Label::MAX,
        _ => return format!("{} x = {}", Label::EXTREMUM.get(locale), item.x),
    };
    format!("{} x = {} (y = {})", label.get(locale), item.x, item.y)
}

pub(super) fn ode_form_text(form: OdeForm, locale: Locale) -> String {
    let label = match form {
        OdeForm::Explicit => Label::EXPLICIT,
        OdeForm::Implicit => Label::IMPLICIT,
        OdeForm::Particular => Label::PARTICULAR,
        _ => Label::UNKNOWN_FORM,
    };
    label.get(locale).into()
}

pub(super) fn completeness_text(completeness: Completeness, locale: Locale) -> String {
    let label = match completeness {
        Completeness::Complete => Label::COMPLETE,
        Completeness::SoundOnly => Label::SOUND,
        _ => Label::UNKNOWN_COMPLETENESS,
    };
    label.get(locale).into()
}
