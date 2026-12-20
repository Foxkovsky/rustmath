//! Contract tests for 2D parametric linear-system line-intersection plots.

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
        system_vars: Some(vec!["x".to_owned(), "y".to_owned()]),
        locale,
        ..SolveRequest::default()
    });
    assert!(resp.ok, "solve failed for {protocol}: {:?}", resp.error);
    resp
}

#[test]
fn parametric_2x2_system_emits_slider_with_parallel_and_coincident_regimes_all_locales() {
    for locale in ALL_LOCALES {
        let resp = solve("system({a*x+y=2},{x+a*y=2})", locale);
        let plot = resp
            .plot
            .as_ref()
            .expect("2x2 parametric linear system must emit 2D plot");
        let slider = plot
            .param_slider
            .as_ref()
            .expect("2x2 parametric system must emit parameter slider");
        assert_eq!(slider.param_name, "a");
        assert!(
            slider.snapshots.len() >= 4,
            "expected critical and intermediate snapshots"
        );
        assert!(
            slider
                .snapshots
                .iter()
                .any(|s| s.critical && s.param_value_label == "a = -1" && s.markers.is_empty()),
            "expected critical parallel snapshot at a = -1"
        );
        assert!(
            slider
                .snapshots
                .iter()
                .any(|s| s.critical && s.param_value_label == "a = 1" && s.markers.is_empty()),
            "expected critical coincident snapshot at a = 1"
        );
        let non_crit = slider
            .snapshots
            .iter()
            .find(|s| !s.critical)
            .expect("expected non-degenerate unique-intersection snapshot");
        assert_eq!(non_crit.markers.len(), 1);
        assert!(non_crit.markers[0].step_index.is_some());
        assert_eq!(non_crit.segments.len(), 2);
        assert!(!non_crit.regime_label.is_empty());
    }
}

#[test]
fn parametric_2x2_system_nondegenerate_marker_matches_exact_intersection() {
    let resp = solve("system({a*x+y=2},{x+a*y=2})", LocaleDto::En);
    let slider = resp
        .plot
        .as_ref()
        .and_then(|p| p.param_slider.as_ref())
        .expect("slider");
    let at_zero = slider
        .snapshots
        .iter()
        .find(|s| s.param_value_label == "a = 0")
        .expect("midpoint snapshot at a = 0");
    assert!(!at_zero.critical);
    assert_eq!(at_zero.markers.len(), 1);
    assert_eq!(at_zero.markers[0].x_micros, 2_000_000);
    assert_eq!(at_zero.markers[0].y_micros, 2_000_000);
    assert_eq!(at_zero.markers[0].label, "(2, 2)");
}

#[test]
fn parametric_3x3_system_fails_closed_without_2d_plot() {
    let resp = ffi_solve(&SolveRequest {
        protocol_input: "system({a*x+y+z=1},{x+y+z=2},{x-y+z=0})".to_owned(),
        system_vars: Some(vec!["x".to_owned(), "y".to_owned(), "z".to_owned()]),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    assert!(
        resp.plot.is_none(),
        "3x3 parametric system must not emit 2D plot"
    );
}
