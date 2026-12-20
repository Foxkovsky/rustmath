//! Contract tests for 2D gradient vector-field plots (`grad(f, x, y)`).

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
fn radial_2d_gradient_emits_outward_arrows_and_step_link_in_all_locales() {
    let proto = "{grad({x^2+y^2},{x},{y})}";
    for locale in ALL_LOCALES {
        let resp = solve_protocol(proto, locale);
        let plot = resp.plot.as_ref().expect("2D grad must emit plot");
        assert_eq!(plot.kind, PlotKindDto::Function);
        assert!(plot.equal_aspect);
        assert_eq!(plot.x_label, "x");
        assert_eq!(plot.y_label, "y");
        assert!(!plot.title.is_empty());
        let arrows: Vec<_> = plot
            .segments
            .iter()
            .filter(|s| s.style == PlotStrokeDto::Primary)
            .collect();
        let contours: Vec<_> = plot
            .segments
            .iter()
            .filter(|s| s.style == PlotStrokeDto::Guide && s.points.len() == 2)
            .collect();
        assert!(arrows.len() >= 40, "expected >=40 gradient arrows");
        assert!(contours.len() >= 30, "expected >=30 level-curve segments");
        for seg in &arrows {
            assert_eq!(seg.points.len(), 5);
            let tail = seg.points[0];
            let tip = seg.points[1];
            let dx = i128::from(tip.x_micros - tail.x_micros);
            let dy = i128::from(tip.y_micros - tail.y_micros);
            let radial_dot = i128::from(tail.x_micros) * dx + i128::from(tail.y_micros) * dy;
            assert!(
                radial_dot > 0,
                "grad(x^2+y^2) arrow must point outward from origin"
            );
        }
        assert!(plot.markers.iter().any(|m| {
            m.step_index
                .is_some_and(|idx| (idx as usize) < resp.steps.len())
        }));
    }
}

#[test]
fn saddle_2d_gradient_distinguishes_outward_x_and_inward_y_directions() {
    // grad(x^2 - y^2) = (2x, -2y)
    let resp = solve_protocol("{grad({x^2-y^2},{x},{y})}", LocaleDto::En);
    let plot = resp.plot.as_ref().expect("saddle 2D grad must emit plot");
    let mut x_axis_outward = 0;
    let mut y_axis_inward = 0;
    for seg in plot
        .segments
        .iter()
        .filter(|s| s.style == PlotStrokeDto::Primary)
    {
        let tail = seg.points[0];
        let tip = seg.points[1];
        let dx = tip.x_micros - tail.x_micros;
        let dy = tip.y_micros - tail.y_micros;
        if tail.y_micros == 0 && tail.x_micros != 0 {
            assert!(i128::from(tail.x_micros) * i128::from(dx) > 0);
            assert_eq!(dy, 0);
            x_axis_outward += 1;
        }
        if tail.x_micros == 0 && tail.y_micros != 0 {
            assert!(i128::from(tail.y_micros) * i128::from(dy) < 0);
            assert_eq!(dx, 0);
            y_axis_inward += 1;
        }
    }
    assert!(x_axis_outward >= 6 && y_axis_inward >= 6);
}

#[test]
fn three_dimensional_gradient_omits_2d_plot_cleanly() {
    let resp = solve_protocol("{grad({3*x^2*y+5*y*z^3-7},{x},{y},{z})}", LocaleDto::En);
    assert!(
        resp.plot.is_none(),
        "3D gradient must fail closed without a fabricated 2D projection"
    );
}
