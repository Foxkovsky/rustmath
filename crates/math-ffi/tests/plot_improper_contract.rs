//! Contract tests for 2D improper-integral plots (`MethodId::IntegralImproper`).
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_ffi::{LocaleDto, PlotKindDto, PlotStrokeDto, SolveRequest, SolveResponse, ffi_solve};

const ALL_LOCALES: [LocaleDto; 8] = [
    LocaleDto::En,
    LocaleDto::Ru,
    LocaleDto::Es,
    LocaleDto::Fr,
    LocaleDto::De,
    LocaleDto::Ar,
    LocaleDto::Zh,
    LocaleDto::Pt,
];

fn solve_protocol(protocol: &str, locale: LocaleDto) -> SolveResponse {
    let req = SolveRequest {
        protocol_input: protocol.to_owned(),
        locale,
        ..SolveRequest::default()
    };
    let resp = ffi_solve(&req);
    assert!(resp.ok, "solve failed for {protocol}: {:?}", resp.error);
    resp
}

#[test]
fn convergent_infinite_tail_plots_shaded_window_and_result_marker() {
    let resp = solve_protocol("{integral_def({1},{inf},{frac({1},{x^2})})}", LocaleDto::En);
    assert_eq!(resp.method_id, "integral_improper");
    let plot = resp
        .plot
        .as_ref()
        .expect("convergent improper integral should produce a 2D plot");
    assert_eq!(plot.kind, PlotKindDto::DefiniteArea);
    assert!(!plot.shaded.is_empty(), "expected shaded tail region");
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Guide),
        "expected horizontal asymptote tail guide"
    );
    assert!(
        plot.markers.iter().any(|m| m.label.contains("a=1")),
        "expected lower-bound marker a=1"
    );
    assert!(
        plot.markers.iter().any(|m| m.label.contains("∫ = 1")),
        "expected convergent value marker ∫ = 1, got {:?}",
        plot.markers
    );
}

#[test]
fn divergent_infinite_tail_localizes_status_across_all_eight_locales() {
    let mut labels = std::collections::BTreeSet::new();
    for locale in ALL_LOCALES {
        let resp = solve_protocol("{integral_def({1},{inf},{frac({1},{x})})}", locale);
        assert_eq!(resp.method_id, "integral_improper");
        let plot = resp
            .plot
            .expect("divergent improper integral should still produce a 2D plot");
        assert!(!plot.shaded.is_empty());
        let div_marker = plot
            .markers
            .iter()
            .find(|m| m.label.contains("+∞"))
            .expect("divergent integral must label +∞");
        labels.insert(div_marker.label.clone());
    }
    assert!(
        labels.len() >= 5,
        "expected localized divergence labels across 8 locales, got {labels:?}"
    );
}

#[test]
fn bilateral_cauchy_bell_plots_symmetric_shaded_region() {
    let resp = solve_protocol(
        "{integral_def({-inf},{inf},{frac({1},{1+x^2})})}",
        LocaleDto::Ru,
    );
    assert_eq!(resp.method_id, "integral_improper");
    let plot = resp
        .plot
        .as_ref()
        .expect("bilateral Cauchy integral should emit a 2D plot");
    assert!(!plot.shaded.is_empty());
    assert!(plot.x_min_micros < 0 && plot.x_max_micros > 0);
    assert!(plot.markers.iter().any(|m| m.label.contains("∫ =")));
}

#[test]
fn singular_finite_endpoint_marks_open_pole_and_vertical_asymptote() {
    let resp = solve_protocol(
        "{integral_def({0},{1},{frac({1},{root2({x})})})}",
        LocaleDto::En,
    );
    assert_eq!(resp.method_id, "integral_improper");
    let plot = resp
        .plot
        .as_ref()
        .expect("singular-endpoint improper integral should emit a 2D plot");
    assert!(!plot.shaded.is_empty());
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Asymptote),
        "expected vertical asymptote at singular endpoint x = 0"
    );
    assert!(
        plot.markers
            .iter()
            .any(|m| m.label.contains("a=0") && m.open),
        "singular endpoint marker a=0 must be open, got {:?}",
        plot.markers
    );
}

#[test]
fn large_finite_endpoint_does_not_create_a_pole_or_truncate_shading() {
    let resp = solve_protocol(
        "{integral_def({1},{inf},{frac({20},{x^2})})}",
        LocaleDto::En,
    );
    let plot = resp.plot.unwrap();
    assert!(
        plot.markers
            .iter()
            .any(|m| m.label.contains("a=1") && !m.open)
    );
    assert!(
        plot.segments
            .iter()
            .all(|s| s.style != PlotStrokeDto::Asymptote)
    );
    assert!(
        plot.shaded
            .iter()
            .flat_map(|s| &s.polygon)
            .any(|p| p.x_micros == 1_000_000 && p.y_micros == 20_000_000)
    );
}
