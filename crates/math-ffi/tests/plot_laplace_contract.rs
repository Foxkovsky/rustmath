//! Contract tests for 2D direct and inverse Laplace transform plots.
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
fn direct_laplace_plots_causal_time_and_frequency_curves_with_step_link() {
    let resp = solve_protocol("{laplace({cos({3*t})},{t},{s})}", LocaleDto::En);
    assert_eq!(resp.method_id, "laplace_transform");
    let plot = resp
        .plot
        .as_ref()
        .expect("direct Laplace transform should emit a 2D plot");
    assert_eq!(plot.kind, PlotKindDto::Function);
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Primary),
        "expected causal f(t) curve"
    );
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Secondary),
        "expected F(s) curve"
    );
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Guide),
        "expected t = 0 causal axis guide"
    );
    assert!(plot.markers.iter().any(|m| m.label.contains("f(0)")));
    assert!(plot.markers.iter().any(|m| m.step_index.is_some()));
}

#[test]
fn inverse_laplace_partial_fractions_localizes_across_all_eight_locales() {
    let mut titles = std::collections::BTreeSet::new();
    for locale in ALL_LOCALES {
        let resp = solve_protocol("{ilaplace({(s+3)/((s+1)*(s+2))},{s},{t})}", locale);
        assert_eq!(resp.method_id, "inverse_laplace");
        let plot = resp.plot.expect("inverse Laplace should produce a 2D plot");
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
fn shifted_sine_and_completed_square_laplace_emit_verified_plots() {
    let direct = solve_protocol(r"{laplace({\e^(2*t)*sin({t})},{t},{s})}", LocaleDto::Ru);
    assert_eq!(direct.method_id, "laplace_transform");
    let d_plot = direct
        .plot
        .as_ref()
        .expect("shifted sine Laplace should emit a 2D plot");
    assert!(
        d_plot
            .segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Primary)
    );
    assert!(
        d_plot
            .segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Secondary)
    );
    assert!(d_plot.markers.iter().any(|m| m.step_index.is_some()));

    let inv = solve_protocol("{ilaplace({(s+1)/(s^2+2*s+5)},{s},{t})}", LocaleDto::Ar);
    assert_eq!(inv.method_id, "inverse_laplace");
    let i_plot = inv
        .plot
        .as_ref()
        .expect("completed-square inverse Laplace should emit a 2D plot");
    assert!(
        i_plot
            .segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Primary)
    );
    assert!(i_plot.markers.iter().any(|m| m.step_index.is_some()));
}
