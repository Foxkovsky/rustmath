//! Contract tests for 2D implicit-curve contour plots (`DerivImplicit`).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_ffi::{LocaleDto, PlotKindDto, PlotStrokeDto, SolveRequest, ffi_solve};

fn solve_plot(input: &str, locale: LocaleDto) -> math_ffi::SolveResponse {
    let req = SolveRequest {
        protocol_input: input.to_owned(),
        locale,
        ..SolveRequest::default()
    };
    let resp = ffi_solve(&req);
    assert!(resp.ok, "solve failed for {input}: {:?}", resp.error);
    resp
}

#[test]
fn implicit_circle_renders_zero_level_curve_tangent_and_step_marker() {
    let resp = solve_plot("{derivation_diff({x},{x^2+y^2=25})}", LocaleDto::En);
    assert_eq!(resp.method_id, "deriv_implicit");
    let plot = resp
        .plot
        .as_ref()
        .expect("implicit circle should produce a 2D plot");
    assert_eq!(plot.kind, PlotKindDto::Function);
    assert!(plot.equal_aspect);
    assert_eq!(plot.x_label, "x");
    assert_eq!(plot.y_label, "y");

    let primary_count = plot
        .segments
        .iter()
        .filter(|s| s.style == PlotStrokeDto::Primary)
        .count();
    let tangent_count = plot
        .segments
        .iter()
        .filter(|s| s.style == PlotStrokeDto::Secondary)
        .count();
    assert!(
        primary_count >= 16,
        "expected dense circle zero-level segments, got {primary_count}"
    );
    assert_eq!(tangent_count, 1, "expected one tangent guide segment");

    let marker = plot
        .markers
        .first()
        .expect("expected step-linked slope marker");
    assert!(
        marker.label.contains("dy/dx"),
        "marker should report dy/dx, got {}",
        marker.label
    );
    let step_idx = marker.step_index.expect("marker must link to proved step") as usize;
    assert!(step_idx < resp.steps.len());
    assert!(!marker.open);
}

#[test]
fn implicit_folium_renders_curve_and_all_eight_locales() {
    let locales = [
        LocaleDto::En,
        LocaleDto::Ru,
        LocaleDto::Es,
        LocaleDto::Fr,
        LocaleDto::De,
        LocaleDto::Ar,
        LocaleDto::Zh,
        LocaleDto::Pt,
    ];
    let mut titles = std::collections::BTreeSet::new();
    for locale in locales {
        let resp = solve_plot("{derivation_diff({x},{x^3+y^3=6*x*y})}", locale);
        let plot = resp.plot.expect("folium implicit plot expected");
        assert!(!plot.title.trim().is_empty());
        assert!(
            plot.segments
                .iter()
                .any(|s| s.style == PlotStrokeDto::Primary)
        );
        titles.insert(plot.title);
    }
    assert!(
        titles.len() >= 7,
        "expected distinct localized titles across 8 locales, got {titles:?}"
    );
}

#[test]
fn implicit_empty_real_locus_fails_closed() {
    let resp = solve_plot("{derivation_diff({x},{x^2+y^2=-1})}", LocaleDto::En);
    assert_eq!(resp.method_id, "deriv_implicit");
    assert!(
        resp.plot.is_none(),
        "implicit relation with no real points must fail closed without a 2D plot"
    );
}

#[test]
fn implicit_transcendental_curve_renders_with_proved_slope() {
    let resp = solve_plot("{derivation_diff({x},{sin({x*y})=x+y})}", LocaleDto::Ru);
    assert_eq!(resp.method_id, "deriv_implicit");
    let plot = resp
        .plot
        .as_ref()
        .expect("transcendental implicit curve should emit a 2D plot");
    assert!(
        plot.segments
            .iter()
            .filter(|s| s.style == PlotStrokeDto::Primary)
            .count()
            >= 8
    );
    assert!(plot.markers.iter().any(|m| m.step_index.is_some()));
}
