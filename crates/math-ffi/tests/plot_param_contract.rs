//! Contract tests for verified parametric-equation exploration plots and sliders.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_ffi::{LocaleDto, SolveRequest, ffi_solve};

fn solve_param(input: &str, target: &str, locale: LocaleDto) -> math_ffi::SolveResponse {
    let resp = ffi_solve(&SolveRequest {
        protocol_input: input.to_owned(),
        target_var: Some(target.to_owned()),
        locale,
        ..SolveRequest::default()
    });
    assert!(resp.ok && resp.verified, "{input}: {:?}", resp.error);
    resp
}

#[test]
fn quadratic_parameter_slider_spans_two_roots_double_root_and_no_real_roots() {
    // x^2 - 4x + a = 0: D = 16 - 4a => critical a = 4 (double root x = 2)
    let resp = solve_param("{x^2-4*x+a=0}", "x", LocaleDto::En);
    let plot = resp.plot.expect("expected parametric exploration plot");
    let slider = plot.param_slider.expect("expected param_slider payload");
    assert_eq!(slider.param_name, "a");
    assert!(slider.snapshots.len() >= 5, "{:?}", slider.snapshots);

    let crit = slider
        .snapshots
        .iter()
        .find(|s| s.param_value_label == "a = 4")
        .expect("expected critical snapshot at a = 4");
    assert!(crit.critical);
    assert_eq!(crit.markers.len(), 1);
    assert_eq!(crit.markers[0].x_micros, 2_000_000);
    assert!(crit.markers[0].step_index.is_some());
    assert!(
        crit.regime_label.contains("double"),
        "{}",
        crit.regime_label
    );

    let two_roots = slider
        .snapshots
        .iter()
        .find(|s| s.markers.len() == 2)
        .expect("expected snapshot with 2 real roots for a < 4");
    assert!(!two_roots.critical);

    let no_roots = slider
        .snapshots
        .iter()
        .find(|s| s.markers.is_empty())
        .expect("expected snapshot with 0 real roots for a > 4");
    assert!(!no_roots.critical);
}

#[test]
fn linear_parameter_slider_covers_degenerate_identity_and_no_solution_in_all_locales() {
    let all_locales = [
        LocaleDto::En,
        LocaleDto::Ru,
        LocaleDto::Es,
        LocaleDto::Fr,
        LocaleDto::De,
        LocaleDto::Ar,
        LocaleDto::Zh,
        LocaleDto::Pt,
    ];
    for locale in all_locales {
        // (a^2 - 1)*x = a - 1: a = -1 degenerate no solution, a = 1 degenerate identity
        let resp = solve_param("{(a^2-1)*x=a-1}", "x", locale);
        let slider = resp
            .plot
            .expect("expected plot")
            .param_slider
            .expect("expected param_slider");
        let neg1 = slider
            .snapshots
            .iter()
            .find(|s| s.param_value_label == "a = -1")
            .expect("expected a = -1 critical snapshot");
        let pos1 = slider
            .snapshots
            .iter()
            .find(|s| s.param_value_label == "a = 1")
            .expect("expected a = 1 critical snapshot");
        assert!(neg1.critical && neg1.markers.is_empty() && !neg1.regime_label.is_empty());
        assert!(pos1.critical && pos1.markers.is_empty() && !pos1.regime_label.is_empty());
        assert_ne!(neg1.regime_label, pos1.regime_label);
        assert!(slider.snapshots.iter().any(|s| s.markers.len() == 1));
    }
}

#[test]
fn leading_parameter_quadratic_slider_captures_linear_degeneracy_and_tangency() {
    // a*x^2 - 2*x + 1 = 0: a = 0 degenerate linear (1 root x = 1/2), a = 1 double root (x = 1)
    let resp = solve_param("{a*x^2-2*x+1=0}", "x", LocaleDto::Ru);
    let slider = resp
        .plot
        .expect("expected plot")
        .param_slider
        .expect("expected param_slider");
    let a0 = slider
        .snapshots
        .iter()
        .find(|s| s.param_value_label == "a = 0")
        .expect("expected a = 0 degenerate linear snapshot");
    let a1 = slider
        .snapshots
        .iter()
        .find(|s| s.param_value_label == "a = 1")
        .expect("expected a = 1 tangent snapshot");
    assert!(a0.critical && a0.markers.len() == 1 && a0.markers[0].x_micros == 500_000);
    assert!(a1.critical && a1.markers.len() == 1 && a1.markers[0].x_micros == 1_000_000);
    assert!(slider.snapshots.iter().any(|s| s.markers.len() == 2));
    assert!(slider.snapshots.iter().any(|s| s.markers.is_empty()));
}
