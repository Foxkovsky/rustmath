//! Contract tests for unit-circle 2D plots of constant trigonometric evaluations.

#![allow(clippy::expect_used)]

use math_ffi::{LocaleDto, SolveRequest, ffi_solve};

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

fn solve(protocol: &str, locale: LocaleDto) -> math_ffi::SolveResponse {
    let resp = ffi_solve(&SolveRequest {
        protocol_input: protocol.to_owned(),
        locale,
        ..SolveRequest::default()
    });
    assert!(resp.ok, "solve failed for {protocol}: {:?}", resp.error);
    resp
}

#[test]
fn constant_sin_and_cos_emit_unit_circle_plot_with_proved_marker_all_locales() {
    for locale in ALL_LOCALES {
        let resp = solve("{sin({frac({pi},{3})})}", locale);
        let plot = resp
            .plot
            .as_ref()
            .expect("sin(pi/3) must emit unit-circle plot");
        assert!(plot.equal_aspect);
        assert_eq!(plot.circles.len(), 1);
        assert_eq!(plot.circles[0].radius_micros, 1_000_000);
        assert_eq!(plot.segments.len(), 3);
        assert_eq!(plot.markers.len(), 1);
        let m = &plot.markers[0];
        assert!(m.step_index.is_some());
        assert!((m.x_micros - 500_000).abs() <= 2);
        assert!((m.y_micros - 866_025).abs() <= 2);
        assert!(!plot.title.is_empty());
    }
}

#[test]
fn symbolic_trig_identity_fails_closed_without_unit_circle_plot() {
    let resp = solve("{sin({x})^2+cos({x})^2}", LocaleDto::En);
    assert!(
        resp.plot.is_none(),
        "symbolic trig identity must not emit constant unit-circle plot"
    );
}
