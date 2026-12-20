//! Contract tests for 2D phase-portrait plots of `2x2` linear ODE systems.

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
fn harmonic_oscillator_ode_system_emits_rotational_phase_field_across_all_locales() {
    // x' = y, y' = -x => clockwise rotational phase field around (0, 0)
    let proto = "system({=({derivation_diff({t},{x})},{y})},{=({derivation_diff({t},{y})},{-x})})";
    for locale in ALL_LOCALES {
        let resp = solve_protocol(proto, locale);
        let plot = resp
            .plot
            .as_ref()
            .expect("2x2 ODE system must emit phase plot");
        assert_eq!(plot.kind, PlotKindDto::Function);
        assert!(plot.equal_aspect);
        assert_eq!(plot.x_label, "x");
        assert_eq!(plot.y_label, "y");
        assert!(!plot.title.is_empty());
        let arrows: Vec<_> = plot
            .segments
            .iter()
            .filter(|s| s.style == PlotStrokeDto::Guide && s.points.len() == 5)
            .collect();
        assert!(arrows.len() >= 40, "expected >=40 phase arrows");
        // For (x', y') = (y, -x), every arrow is orthogonal to radius vector (x, y) and clockwise: x*dy - y*dx < 0
        for seg in &arrows {
            let tail = seg.points[0];
            let tip = seg.points[1];
            let dx = i128::from(tip.x_micros - tail.x_micros);
            let dy = i128::from(tip.y_micros - tail.y_micros);
            let cross = i128::from(tail.x_micros) * dy - i128::from(tail.y_micros) * dx;
            assert!(
                cross < 0,
                "harmonic oscillator arrows must circulate clockwise"
            );
        }
        let eq_marker = plot
            .markers
            .iter()
            .find(|m| m.x_micros == 0 && m.y_micros == 0)
            .expect("equilibrium (0, 0) marker missing");
        let idx = eq_marker.step_index.expect("proved step link") as usize;
        assert!(idx < resp.steps.len());
    }
}

#[test]
fn ode_system_ivp_plots_proved_phase_trajectory_and_initial_state() {
    // x' = x + y, y' = 4x + y, x(0) = 1, y(0) = 0
    let proto = "system({=({derivation_diff({t},{x})},{x+y})},{=({derivation_diff({t},{y})},{4*x+y})},{=({function({x},{0})},{1})},{=({function({y},{0})},{0})})";
    let resp = solve_protocol(proto, LocaleDto::En);
    let plot = resp
        .plot
        .as_ref()
        .expect("2x2 ODE IVP must emit phase plot");
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Primary && s.points.len() >= 10),
        "IVP phase trajectory curve missing"
    );
    let ic = plot
        .markers
        .iter()
        .find(|m| m.x_micros == 1_000_000 && m.y_micros == 0)
        .expect("initial state (1, 0) must be pinned");
    let idx = ic.step_index.expect("IC marker must link to proved step") as usize;
    assert!(idx < resp.steps.len());
}
