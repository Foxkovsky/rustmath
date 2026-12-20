//! Contract tests for step-linked unit-circle trigonometric plots.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_ffi::{LocaleDto, PlotStrokeDto, SolveRequest, SolveResponse, ffi_solve};

fn solve_trig(input: &str, locale: LocaleDto) -> SolveResponse {
    let resp = ffi_solve(&SolveRequest {
        protocol_input: input.to_owned(),
        locale,
        ..SolveRequest::default()
    });
    assert!(resp.ok, "solve failed for {input}: {:?}", resp.error);
    resp
}

#[test]
fn sine_and_tangent_equations_link_unit_circle_markers_to_proved_step() {
    let sin_resp = solve_trig("{sin({x})=frac({1},{2})}", LocaleDto::En);
    let plot = sin_resp.plot.expect("unit circle for sin(x)=1/2");
    assert!(plot.equal_aspect);
    assert_eq!(plot.circles.len(), 1);
    assert_eq!(plot.circles[0].radius_micros, 1_000_000);
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Directrix)
    );
    assert_eq!(plot.markers.len(), 2);
    let last_idx = sin_resp.steps.last().unwrap().index;
    assert!(
        plot.markers
            .iter()
            .all(|m| m.step_index == Some(last_idx) && !m.open)
    );
    assert!(
        plot.markers
            .iter()
            .all(|m| (m.y_micros - 500_000).abs() <= 5)
    );

    let tan_resp = solve_trig("{tan({x})=1}", LocaleDto::Ru);
    let tplot = tan_resp.plot.expect("unit circle for tan(x)=1");
    assert_eq!(tplot.title, "Единичная окружность");
    assert_eq!(tplot.markers.len(), 2);
    assert_eq!(tplot.markers[0].x_micros, -tplot.markers[1].x_micros);
    assert_eq!(tplot.markers[0].y_micros, -tplot.markers[1].y_micros);
}

#[test]
fn trig_inequalities_emit_unit_circle_arcs_and_open_closed_endpoints() {
    let strict = solve_trig("{sin({x})>frac({1},{2})}", LocaleDto::En);
    let plot = strict.plot.expect("unit circle for sin(x)>1/2");
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Primary && s.points.len() >= 32)
    );
    assert_eq!(plot.markers.len(), 2);
    assert!(plot.markers.iter().all(|m| m.open));
    for marker in &plot.markers {
        if let Some(idx) = marker.step_index {
            let step = &strict.steps[idx as usize];
            assert!(step.verified && step.confidence == "proved");
        }
    }

    let closed = solve_trig("{cos({x})>=frac({1},{2})}", LocaleDto::Ar);
    let cplot = closed.plot.expect("unit circle for cos(x)>=1/2");
    assert_eq!(cplot.title, "دائرة الوحدة");
    assert_eq!(cplot.markers.len(), 2);
    assert!(cplot.markers.iter().all(|m| !m.open));
}

#[test]
fn multi_turn_period_fails_closed_without_misleading_unit_circle() {
    let wide = solve_trig("{sin({frac({x},{2})})=frac({1},{2})}", LocaleDto::En);
    assert!(wide.plot.is_none());
}
