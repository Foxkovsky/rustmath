//! Contract tests for 2D equation plots of radical, exponential, and logarithmic equations
//! (`RadicalEqIsolateSquare`, `ExponentialEqStandard`, `LogarithmicEqStandard`).

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used)]

use math_ffi::{LocaleDto, PlotKindDto, SolveRequest, ffi_solve};

fn solve_eq(protocol: &str, locale: LocaleDto) -> math_ffi::SolveResponse {
    ffi_solve(&SolveRequest {
        protocol_input: protocol.to_owned(),
        locale,
        ..SolveRequest::default()
    })
}

#[test]
fn radical_equation_plots_only_proved_admissible_root_and_respects_domain() {
    // sqrt(2x + 3) = x => only x = 3 is admissible (x = -1 is extraneous); domain x >= -3/2.
    let resp = solve_eq("{=({root2({2*x+3})},{x})}", LocaleDto::Ru);
    assert!(resp.ok, "radical eq failed: {:?}", resp.error);
    assert!(resp.verify.passed);
    let plot = resp.plot.expect("radical eq emits verified 2D plot");
    assert_eq!(plot.kind, PlotKindDto::Function);
    assert_eq!(plot.markers.len(), 1, "extraneous root must not be plotted");
    assert_eq!(plot.markers[0].x_micros, 3_000_000);
    assert_eq!(plot.markers[0].y_micros, 0);
    assert!(plot.markers[0].step_index.is_some());
    assert!(
        plot.segments
            .iter()
            .flat_map(|s| &s.points)
            .all(|p| p.x_micros >= -1_500_000),
        "curve must never be sampled outside radical domain x >= -3/2"
    );
}

#[test]
fn exponential_and_logarithmic_equations_emit_verified_step_linked_plots() {
    let exp_resp = solve_eq("{=({2^(x+1)},{16})}", LocaleDto::En);
    assert!(exp_resp.ok, "exp eq failed: {:?}", exp_resp.error);
    assert!(exp_resp.verify.passed);
    let exp_plot = exp_resp.plot.expect("exponential eq emits 2D plot");
    assert_eq!(exp_plot.markers.len(), 1);
    assert_eq!(exp_plot.markers[0].x_micros, 3_000_000);
    assert!(exp_plot.markers[0].step_index.is_some());

    let log_resp = solve_eq("{=({log({x-1},{2})},{3})}", LocaleDto::Ar);
    assert!(log_resp.ok, "log eq failed: {:?}", log_resp.error);
    assert!(log_resp.verify.passed);
    let log_plot = log_resp.plot.expect("log eq emits 2D plot");
    assert_eq!(log_plot.markers.len(), 1);
    assert_eq!(log_plot.markers[0].x_micros, 9_000_000);
    assert!(log_plot.markers[0].step_index.is_some());
    assert!(
        log_plot
            .segments
            .iter()
            .flat_map(|s| &s.points)
            .all(|p| p.x_micros > 1_000_000),
        "curve must never be sampled outside log domain x > 1"
    );
}
