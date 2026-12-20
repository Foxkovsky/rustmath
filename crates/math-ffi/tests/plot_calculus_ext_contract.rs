//! Contract tests for Taylor/Maclaurin approximation plots (with interactive term slider)
//! and finite numeric sum plots (`a_k` stems + cumulative partial sums `S_k`).

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_ffi::{
    LocaleDto, PLOT_MICRO_SCALE, PlotKindDto, PlotMarkerKindDto, PlotStrokeDto, SolveRequest,
    SolveResponse, ffi_solve,
};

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

fn solve_ok(req: SolveRequest) -> SolveResponse {
    let resp = ffi_solve(&req);
    assert!(resp.ok && resp.verified, "solve failed: {resp:?}");
    resp
}

#[test]
fn taylor_exp_emits_comparison_curves_center_marker_and_order_slider() {
    let resp = solve_ok(SolveRequest {
        protocol_input: "{taylor({\\e^x},{x},{0},{4})}".to_owned(),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    let plot = resp
        .plot
        .as_ref()
        .expect("Taylor expansion of e^x must emit comparison plot");
    assert_eq!(plot.kind, PlotKindDto::Function);
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Secondary),
        "must draw original f(x) curve"
    );
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Primary),
        "must draw proved Taylor polynomial T_n(x)"
    );
    let center = plot
        .markers
        .iter()
        .find(|m| m.kind == PlotMarkerKindDto::Vertex)
        .expect("must pin expansion center (x0, f(x0))");
    assert_eq!(center.x_micros, 0);
    assert_eq!(center.y_micros, PLOT_MICRO_SCALE);
    assert!(
        center.step_index.is_some(),
        "expansion center marker must link to a proved step"
    );
    let slider = plot
        .param_slider
        .as_ref()
        .expect("multi-term Taylor polynomial must provide truncation slider");
    assert!(slider.snapshots.len() >= 3);
    assert_eq!(
        slider.default_index as usize,
        slider.snapshots.len() - 1,
        "default frame must show the full proved Taylor polynomial"
    );
    assert!(slider.snapshots.last().unwrap().critical);
}

#[test]
fn parametric_taylor_omits_plot_cleanly_without_guessing_parameter() {
    let resp = solve_ok(SolveRequest {
        protocol_input: "{taylor({(1+z)^a},{z},{0},{3})}".to_owned(),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    assert!(
        resp.plot.is_none(),
        "free-parameter Taylor expansion must not fabricate numeric samples"
    );
}

#[test]
fn finite_numeric_sum_emits_term_stems_partial_sum_curve_and_step_link() {
    let resp = solve_ok(SolveRequest {
        protocol_input: "{sigma_def({k},{1},{6},{k^2})}".to_owned(),
        locale: LocaleDto::Ru,
        ..SolveRequest::default()
    });
    let plot = resp
        .plot
        .as_ref()
        .expect("finite sum of squares must emit stems + partial-sum plot");
    assert_eq!(plot.kind, PlotKindDto::Function);
    let stems = plot
        .segments
        .iter()
        .filter(|s| s.style == PlotStrokeDto::Secondary && s.points.len() == 2)
        .count();
    assert_eq!(stems, 6, "must emit one stem per summand k = 1..=6");
    let partial_curve = plot
        .segments
        .iter()
        .find(|s| s.style == PlotStrokeDto::Primary)
        .expect("must draw cumulative partial-sum curve");
    assert_eq!(partial_curve.points.len(), 6);
    assert_eq!(
        partial_curve.points.last().unwrap().y_micros,
        91 * PLOT_MICRO_SCALE
    );
    let final_marker = plot
        .markers
        .iter()
        .find(|m| m.kind == PlotMarkerKindDto::Vertex)
        .expect("must pin final proved sum");
    assert_eq!(final_marker.x_micros, 6 * PLOT_MICRO_SCALE);
    assert_eq!(final_marker.y_micros, 91 * PLOT_MICRO_SCALE);
    assert!(final_marker.step_index.is_some());
}

#[test]
fn taylor_and_finite_sum_plots_localize_cleanly_across_all_eight_locales() {
    for locale in ALL_LOCALES {
        let taylor_resp = solve_ok(SolveRequest {
            protocol_input: "{maclaurin({sin({x})},{x},{5})}".to_owned(),
            locale,
            ..SolveRequest::default()
        });
        let taylor_plot = taylor_resp.plot.expect("maclaurin sin(x) plot");
        assert!(!taylor_plot.title.is_empty());

        let sum_resp = solve_ok(SolveRequest {
            protocol_input: "{sigma_def({i},{1},{5},{i})}".to_owned(),
            locale,
            ..SolveRequest::default()
        });
        let sum_plot = sum_resp.plot.expect("finite sum plot");
        assert!(!sum_plot.title.is_empty());
    }
}
