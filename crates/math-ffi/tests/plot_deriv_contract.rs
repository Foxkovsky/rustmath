//! Contract tests for 2D function-and-derivative plots with interactive tangent slider.

#![forbid(unsafe_code)]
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
    assert!(resp.ok && resp.verified, "solve failed: {resp:?}");
    resp
}

#[test]
fn cubic_derivative_emits_f_fprime_and_movable_tangent_slider_across_all_locales() {
    // d/dx (x^3 - 3x) = 3x^2 - 3: horizontal tangents at x = -1 and x = 1, decreasing at x = 0
    let proto = "{derivation_diff({x},{x^3-3*x})}";
    for locale in ALL_LOCALES {
        let resp = solve_protocol(proto, locale);
        let plot = resp.plot.as_ref().expect("1st derivative must emit plot");
        assert_eq!(plot.kind, PlotKindDto::Function);
        assert_eq!(plot.x_label, "x");
        assert!(!plot.title.is_empty());
        assert!(
            plot.segments
                .iter()
                .any(|s| s.style == PlotStrokeDto::Primary)
        );
        assert!(
            plot.segments
                .iter()
                .any(|s| s.style == PlotStrokeDto::Secondary)
        );
        let slider = plot.param_slider.as_ref().expect("tangent slider missing");
        assert_eq!(slider.param_name, "x₀");
        assert_eq!(slider.snapshots.len(), 5);
        // Critical stationary points x0 = -1 and x0 = 1 have horizontal tangents
        for label in ["x₀ = -1", "x₀ = 1"] {
            let snap = slider
                .snapshots
                .iter()
                .find(|s| s.param_value_label == label)
                .expect("critical snapshot missing");
            assert!(snap.critical, "{label} must be marked critical");
            let tan = snap
                .segments
                .iter()
                .find(|s| s.style == PlotStrokeDto::Directrix)
                .expect("tangent segment missing");
            assert_eq!(tan.points[0].y_micros, tan.points[1].y_micros);
        }
        // At x0 = 0, f'(0) = -3 < 0 => decreasing tangent
        let zero_snap = slider
            .snapshots
            .iter()
            .find(|s| s.param_value_label == "x₀ = 0")
            .unwrap();
        assert!(!zero_snap.critical);
        let tan0 = zero_snap
            .segments
            .iter()
            .find(|s| s.style == PlotStrokeDto::Directrix)
            .unwrap();
        assert!(tan0.points[1].y_micros < tan0.points[0].y_micros);
        assert!(plot.markers.iter().any(|m| {
            m.step_index
                .is_some_and(|i| (i as usize) < resp.steps.len())
        }));
    }
}

#[test]
fn implicit_uses_contour_plot_without_tangent_slider_and_parametric_omits_plot() {
    let implicit = solve_protocol("{derivation_diff({x},{x^2+y^2=25})}", LocaleDto::En);
    let plot = implicit
        .plot
        .as_ref()
        .expect("implicit curve now emits a 2D contour plot");
    assert!(plot.param_slider.is_none());
    let parametric = solve_protocol("{derivation_diff({x},{a*x^2})}", LocaleDto::En);
    assert!(parametric.plot.is_none());
}

#[test]
fn second_derivative_plots_concavity_and_inflection_slider_across_all_locales() {
    let proto = "{derivation2_prime({x^3-3*x})}";
    for locale in ALL_LOCALES {
        let resp = solve_protocol(proto, locale);
        assert_eq!(resp.method_id, "deriv_higher_order");
        let plot = resp
            .plot
            .as_ref()
            .expect("2nd derivative must emit a 2D concavity plot");
        assert!(
            plot.segments
                .iter()
                .any(|s| s.style == PlotStrokeDto::Primary)
        );
        assert!(
            plot.segments
                .iter()
                .any(|s| s.style == PlotStrokeDto::Secondary)
        );
        let slider = plot
            .param_slider
            .as_ref()
            .expect("2nd derivative must emit concavity slider");
        let infl = slider
            .snapshots
            .iter()
            .find(|s| s.param_value_label == "x₀ = 0")
            .expect("x0 = 0 snapshot missing");
        assert!(infl.critical, "x0 = 0 must be marked critical (f'' = 0)");
        assert!(plot.markers.iter().any(|m| m.step_index.is_some()));
    }
}
