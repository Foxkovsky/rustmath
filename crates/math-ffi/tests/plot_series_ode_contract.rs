//! Contract tests for infinite series partial-sum and ODE trajectory plots.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_ffi::{
    LocaleDto, PlotKindDto, PlotMarkerKindDto, PlotStrokeDto, SolveRequest, SolveResponse,
    ffi_solve,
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
fn geometric_series_plot_shows_partial_sums_and_proved_limit_asymptote_across_locales() {
    let proto = "{sigma_def({n},{0},{inf},{3*(frac({-1},{3}))^n})}";
    for locale in ALL_LOCALES {
        let resp = solve_protocol(proto, locale);
        let plot = resp.plot.as_ref().expect("geometric series must emit plot");
        assert_eq!(plot.kind, PlotKindDto::Function);
        assert_eq!(plot.x_label, "N");
        assert_eq!(plot.y_label, "S_N");
        assert!(!plot.title.is_empty());
        assert!(
            plot.segments
                .iter()
                .any(|s| s.style == PlotStrokeDto::Primary && s.points.len() >= 10),
            "partial-sum polyline missing for {locale:?}"
        );
        assert!(
            plot.segments
                .iter()
                .any(|s| s.style == PlotStrokeDto::Asymptote),
            "limit asymptote y = 9/4 missing for {locale:?}"
        );
        let limit_marker = plot
            .markers
            .iter()
            .find(|m| m.kind == PlotMarkerKindDto::Vertex && m.label.starts_with("S = "))
            .expect("step-linked limit marker missing");
        assert_eq!(limit_marker.y_micros, 2_250_000);
        let idx = limit_marker
            .step_index
            .expect("limit marker must link to proved step") as usize;
        assert!(idx < resp.steps.len());
    }
}

#[test]
fn ode_ivp_plot_pins_exact_initial_condition_and_links_to_proved_step() {
    // y' + y = x, y(1) = 0  =>  particular solution curve pinned at (1, 0)
    let proto = "{system({=({derivation_diff({x},{y})+y},{x})},{=({function({y},{1})},{0})})}";
    let resp = solve_protocol(proto, LocaleDto::En);
    let plot = resp.plot.as_ref().expect("ODE IVP must emit plot");
    assert_eq!(plot.kind, PlotKindDto::Function);
    assert_eq!(plot.x_label, "x");
    assert_eq!(plot.y_label, "y");
    assert!(plot.param_slider.is_none());
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Primary && s.points.len() >= 20),
        "ODE trajectory curve missing"
    );
    let guide_ticks = plot
        .segments
        .iter()
        .filter(|s| s.style == PlotStrokeDto::Guide && s.points.len() == 2)
        .count();
    assert!(
        guide_ticks >= 40,
        "ODE IVP must overlay 2D slope-field guide ticks, got {guide_ticks}"
    );
    let ic = plot
        .markers
        .iter()
        .find(|m| m.x_micros == 1_000_000 && m.y_micros == 0)
        .expect("initial condition (1, 0) must be pinned");
    let idx = ic.step_index.expect("IC marker must link to proved step") as usize;
    assert!(idx < resp.steps.len());
}

fn assert_exp_slope_field_signs(segments: &[math_ffi::PlotSegmentDto]) {
    let guide_ticks: Vec<_> = segments
        .iter()
        .filter(|s| s.style == PlotStrokeDto::Guide && s.points.len() == 2)
        .collect();
    assert!(
        guide_ticks.len() >= 40,
        "ODE family plot must overlay slope-field ticks, got {}",
        guide_ticks.len()
    );
    let mut upper_pos = 0;
    let mut lower_neg = 0;
    for seg in &guide_ticks {
        let (p0, p1) = (seg.points[0], seg.points[1]);
        let mid_y = (p0.y_micros + p1.y_micros) / 2;
        let dx = p1.x_micros - p0.x_micros;
        let dy = p1.y_micros - p0.y_micros;
        if mid_y > 100_000 && dx != 0 {
            assert!((dx > 0 && dy > 0) || (dx < 0 && dy < 0));
            upper_pos += 1;
        } else if mid_y < -100_000 && dx != 0 {
            assert!((dx > 0 && dy < 0) || (dx < 0 && dy > 0));
            lower_neg += 1;
        }
    }
    assert!(upper_pos >= 10 && lower_neg >= 10);
}

#[test]
fn ode_first_order_general_solution_exposes_interactive_c1_family_slider() {
    // y' = y => y = C1 * e^x
    let proto = "{derivation_diff({x},{y})=y}";
    let resp = solve_protocol(proto, LocaleDto::Ru);
    let plot = resp
        .plot
        .as_ref()
        .expect("1st-order ODE must emit family plot");
    let slider = plot
        .param_slider
        .as_ref()
        .expect("C1 family slider must exist");
    assert_eq!(slider.param_name, "C1");
    assert!(slider.snapshots.len() >= 4);
    assert!(
        slider
            .snapshots
            .iter()
            .any(|s| s.critical && s.param_value_label == "C1 = 0")
    );
    assert!(
        slider
            .snapshots
            .iter()
            .any(|s| s.param_value_label == "C1 = 1")
    );
    assert_exp_slope_field_signs(&plot.segments);
    assert!(slider.snapshots.iter().all(|snap| {
        snap.segments
            .iter()
            .filter(|s| s.style == PlotStrokeDto::Guide)
            .count()
            >= 40
    }));
    assert!(plot.markers.iter().any(|m| {
        m.step_index
            .is_some_and(|i| (i as usize) < resp.steps.len())
    }));
}
