//! Contract tests for 2D antiderivative family plots (`F(x) + C` with `C` slider).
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
fn polynomial_antiderivative_plots_family_curves_and_constant_slider() {
    let resp = solve_protocol("{integral({3*x^2-2*x})}", LocaleDto::En);
    let plot = resp
        .plot
        .as_ref()
        .expect("single-variable indefinite integral should emit a 2D family plot");
    assert_eq!(plot.kind, PlotKindDto::Function);
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Primary),
        "expected primary F(x) + C curve"
    );
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Secondary),
        "expected secondary integrand f(x) curve"
    );
    assert!(
        plot.segments
            .iter()
            .filter(|s| s.style == PlotStrokeDto::Guide)
            .count()
            >= 4,
        "expected guide sibling curves for other C values"
    );
    let slider = plot
        .param_slider
        .as_ref()
        .expect("expected constant-of-integration slider");
    assert_eq!(slider.param_name, "C");
    assert_eq!(slider.snapshots.len(), 5);
    assert_eq!(slider.default_index, 2);
    assert!(plot.markers.iter().any(|m| m.step_index.is_some()));
}

#[test]
fn reciprocal_antiderivative_avoids_pole_anchor_and_localizes_all_eight_locales() {
    let mut titles = std::collections::BTreeSet::new();
    for locale in ALL_LOCALES {
        let resp = solve_protocol("{integral({frac({1},{x})})}", locale);
        let plot = resp
            .plot
            .expect("1/x indefinite integral should produce a 2D plot");
        assert!(!plot.title.trim().is_empty());
        assert!(
            plot.markers.iter().any(|m| m.x_micros != 0),
            "anchor for ln|x| must avoid singular x = 0"
        );
        titles.insert(plot.title);
    }
    assert!(
        titles.len() >= 7,
        "expected distinct localized titles across 8 locales, got {titles:?}"
    );
}

#[test]
fn parametric_indefinite_integral_fails_closed() {
    let resp = solve_protocol("{integral({a*x},{x})}", LocaleDto::En);
    assert!(
        resp.plot.is_none(),
        "parametric indefinite integral must fail closed without a 2D plot"
    );
}
