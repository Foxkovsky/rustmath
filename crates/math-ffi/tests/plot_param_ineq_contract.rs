//! Contract tests for 2D parametric inequality plots with shaded solution strips.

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
        target_var: Some("x".to_owned()),
        locale,
        ..SolveRequest::default()
    });
    assert!(resp.ok, "solve failed for {protocol}: {:?}", resp.error);
    resp
}

#[test]
fn parametric_quadratic_inequality_emits_slider_with_shaded_strips_all_locales() {
    for locale in ALL_LOCALES {
        let resp = solve("{x^2>a}", locale);
        let plot = resp
            .plot
            .as_ref()
            .expect("x^2 > a must emit parametric inequality plot");
        let slider = plot
            .param_slider
            .as_ref()
            .expect("x^2 > a must emit parameter slider");
        assert_eq!(slider.param_name, "a");
        assert!(slider.snapshots.len() >= 3);

        // Critical threshold a = 0 has punctured line (-inf, 0) U (0, +inf) with open dot at 0
        let at_zero = slider
            .snapshots
            .iter()
            .find(|s| s.critical && s.param_value_label == "a = 0")
            .expect("critical snapshot at a = 0");
        assert_eq!(at_zero.markers.len(), 1);
        assert_eq!(at_zero.markers[0].x_micros, 0);
        assert!(at_zero.markers[0].open);
        assert!(at_zero.markers[0].step_index.is_some());
        assert_eq!(at_zero.shaded.as_ref().map(Vec::len), Some(2));

        // Negative parameter a = -1 gives all real numbers (1 full shaded strip, 0 markers)
        let at_neg = slider
            .snapshots
            .iter()
            .find(|s| s.param_value_label == "a = -1")
            .expect("negative-parameter snapshot at a = -1");
        assert!(at_neg.markers.is_empty());
        assert_eq!(at_neg.shaded.as_ref().map(Vec::len), Some(1));

        // Positive parameter a = 1 gives (-inf, -1) U (1, +inf) with two open endpoints
        let at_pos = slider
            .snapshots
            .iter()
            .find(|s| s.param_value_label == "a = 1")
            .expect("positive-parameter snapshot at a = 1");
        assert_eq!(at_pos.markers.len(), 2);
        assert!(
            at_pos
                .markers
                .iter()
                .all(|m| m.open && m.step_index.is_some())
        );
        assert_eq!(at_pos.shaded.as_ref().map(Vec::len), Some(2));
    }
}

#[test]
fn parametric_linear_inequality_flips_direction_across_zero() {
    let resp = solve("{a*x>1}", LocaleDto::En);
    let slider = resp
        .plot
        .as_ref()
        .and_then(|p| p.param_slider.as_ref())
        .expect("a*x > 1 slider");
    let at_zero = slider
        .snapshots
        .iter()
        .find(|s| s.critical && s.param_value_label == "a = 0")
        .expect("critical a = 0");
    assert_eq!(at_zero.shaded.as_ref().map(Vec::len), Some(0));
    let at_pos = slider
        .snapshots
        .iter()
        .find(|s| s.param_value_label == "a = 1")
        .expect("a = 1");
    assert_eq!(at_pos.markers.len(), 1);
    assert_eq!(at_pos.markers[0].x_micros, 1_000_000);
    assert!(at_pos.markers[0].open);
}
