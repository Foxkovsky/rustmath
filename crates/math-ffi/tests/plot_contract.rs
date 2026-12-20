//! End-to-end FFI contract tests for 2D `PlotDataDto` generation across all 4 plot types.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_ffi::{
    LocaleDto, PlotKindDto, PlotMarkerKindDto, PlotStrokeDto, SolveRequest, SolveResponse,
    ffi_solve, ffi_solve_json,
};

fn solve_with(req: SolveRequest) -> SolveResponse {
    let resp = ffi_solve(&req);
    assert!(resp.ok, "solve failed: {:?}", resp.error);
    resp
}

#[test]
fn function_analysis_emits_discontinuity_split_graph_and_markers() {
    let resp = solve_with(SolveRequest {
        protocol_input: "{frac({1},{x-1})}".to_owned(),
        analysis_mode: Some("function".to_owned()),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    let plot = resp.plot.expect("expected function plot");
    assert_eq!(plot.kind, PlotKindDto::Function);
    let primary_segments = plot
        .segments
        .iter()
        .filter(|s| s.style == PlotStrokeDto::Primary)
        .count();
    assert!(
        primary_segments >= 2,
        "pole at x=1 must split function into >=2 segments, got {primary_segments}"
    );
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Asymptote),
        "expected asymptote lines for 1/(x-1)"
    );
}

#[test]
fn quadratic_function_analysis_emits_extremum_and_intercept_markers() {
    let resp = solve_with(SolveRequest {
        protocol_input: "{x^2-4}".to_owned(),
        analysis_mode: Some("function".to_owned()),
        locale: LocaleDto::Ru,
        ..SolveRequest::default()
    });
    let plot = resp.plot.expect("expected function plot");
    assert_eq!(plot.kind, PlotKindDto::Function);
    assert!(
        plot.markers
            .iter()
            .any(|m| m.kind == PlotMarkerKindDto::LocalMin),
        "expected local min marker"
    );
    assert!(
        plot.markers
            .iter()
            .any(|m| m.kind == PlotMarkerKindDto::Intercept),
        "expected intercept markers"
    );
    for marker in plot.markers {
        let link = serde_json::to_value(marker).unwrap()["step_index"]
            .as_u64()
            .unwrap();
        assert_eq!(resp.steps[link as usize].rule_id, "func_analyze_properties");
    }
}

#[test]
fn clipping_a_high_peak_does_not_draw_a_chord_between_its_flanks() {
    let response = solve_with(SolveRequest {
        protocol_input: "{200-100*x^2}".into(),
        analysis_mode: Some("function".into()),
        ..SolveRequest::default()
    });
    let plot = response.plot.unwrap();
    assert!(plot.segments.iter().all(|s| {
        !s.points
            .windows(2)
            .any(|p| p[0].x_micros < 0 && p[1].x_micros > 0)
    }));
    assert!(plot.segments.len() >= 2);
}

#[test]
fn conic_hyperbola_and_ellipse_emit_equal_aspect_plots() {
    let hyper = solve_with(SolveRequest {
        protocol_input: "{frac({x^2},{4})-frac({y^2},{9})=1}".to_owned(),
        analysis_mode: Some("conic".to_owned()),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    let plot = hyper.plot.expect("expected hyperbola plot");
    assert_eq!(plot.kind, PlotKindDto::Conic);
    assert!(plot.equal_aspect);
    assert!(
        plot.segments
            .iter()
            .filter(|s| s.style == PlotStrokeDto::Primary)
            .count()
            >= 2
    );
    assert!(
        plot.markers
            .iter()
            .any(|m| m.kind == PlotMarkerKindDto::Focus)
    );
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Asymptote)
    );

    let circle = solve_with(SolveRequest {
        protocol_input: "{x^2+y^2=9}".to_owned(),
        analysis_mode: Some("conic".to_owned()),
        locale: LocaleDto::Ru,
        ..SolveRequest::default()
    });
    let cplot = circle.plot.expect("expected circle plot");
    assert_eq!(cplot.kind, PlotKindDto::Conic);
    assert!(!cplot.circles.is_empty());
    for (plot, steps) in [(&plot, &hyper.steps), (&cplot, &circle.steps)] {
        assert!(!plot.markers.is_empty());
        for m in &plot.markers {
            let idx = m
                .step_index
                .expect("conic parameter must link to its proof");
            assert_eq!(steps[idx as usize].rule_id, "conic_classify_canonical");
        }
    }
}

#[test]
fn definite_integral_emits_signed_shaded_regions_and_zero_split() {
    let resp = solve_with(SolveRequest {
        protocol_input: "{integral_def({-1},{2},{x},{x})}".to_owned(),
        area_mode: true,
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    let plot = resp.plot.expect("expected definite area plot");
    assert_eq!(plot.kind, PlotKindDto::DefiniteArea);
    assert!(plot.shaded.iter().any(|r| r.positive));
    assert!(plot.shaded.iter().any(|r| !r.positive));
    assert!(
        plot.markers
            .iter()
            .any(|m| m.kind == PlotMarkerKindDto::SplitZero)
    );
}

#[test]
fn argand_plane_emits_vectors_and_modulus_ring_and_roundtrips_json() {
    let polar = solve_with(SolveRequest {
        protocol_input: "{1+imag({})}".to_owned(),
        analysis_mode: Some("polar".to_owned()),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    let plot = polar.plot.expect("expected Argand plot");
    assert_eq!(plot.kind, PlotKindDto::Argand);
    assert!(plot.equal_aspect);
    assert_eq!(plot.vectors.len(), 1);
    assert_eq!(plot.circles.len(), 1);

    let roots = solve_with(SolveRequest {
        protocol_input: "{x^2+4=0}".to_owned(),
        allow_complex: true,
        locale: LocaleDto::Ru,
        ..SolveRequest::default()
    });
    let rplot = roots.plot.expect("expected complex roots Argand plot");
    assert_eq!(rplot.kind, PlotKindDto::Argand);
    assert_eq!(rplot.vectors.len(), 2);
    assert_eq!(rplot.circles.len(), 1);

    let json = ffi_solve_json(
        r#"{"protocol_input":"{1+imag({})}","analysis_mode":"polar","locale":"en"}"#,
    );
    let parsed: SolveResponse = serde_json::from_str(&json).expect("round-trip json");
    assert!(parsed.plot.is_some());
}

#[test]
fn preview_only_omits_plot_payload() {
    let resp = solve_with(SolveRequest {
        protocol_input: "{x^2-4}".to_owned(),
        analysis_mode: Some("function".to_owned()),
        preview_only: true,
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    assert!(resp.plot.is_none());
}

fn algebra(input: &str) -> SolveResponse {
    solve_with(SolveRequest {
        protocol_input: input.into(),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    })
}

#[test]
fn roots_are_linked_to_the_proved_conclusion_not_inferred_from_the_curve() {
    for (input, xs) in [
        ("{4(x-2)=2x+6}", vec![7_000_000]),
        ("{x^2-7x+12=0}", vec![3_000_000, 4_000_000]),
        ("{x^2-2x+1=0}", vec![1_000_000]),
        ("{3*x=1}", vec![333_333]),
    ] {
        let response = algebra(input);
        let plot = response.plot.expect(input);
        assert_eq!(plot.kind, PlotKindDto::Function);
        assert_eq!(
            plot.markers.iter().map(|m| m.x_micros).collect::<Vec<_>>(),
            xs
        );
        let last = response.steps.last().unwrap();
        assert!(last.verified && last.confidence == "proved");
        for marker in plot.markers {
            assert_eq!(marker.y_micros, 0);
            assert!(plot.x_min_micros < marker.x_micros && marker.x_micros < plot.x_max_micros);
            assert!(
                plot.segments
                    .iter()
                    .flat_map(|s| &s.points)
                    .any(|p| { p.x_micros == marker.x_micros && p.y_micros == 0 })
            );
            if input == "{3*x=1}" {
                assert!(marker.label.contains("1/3"), "{}", marker.label);
            }
            let wire = serde_json::to_value(marker).unwrap();
            assert_eq!(wire["step_index"], last.index);
            assert_ne!(wire["open"], true);
        }
    }
}

#[test]
fn cancellation_keeps_a_hole_at_the_excluded_coordinate_even_off_grid() {
    for (input, x, y) in [
        ("{frac({x^2-1},{x-1})}", 1_000_000, 2_000_000),
        ("{frac({3*x^2+2*x-1},{3*x-1})}", 333_333, 1_333_333),
    ] {
        let response = algebra(input);
        let plot = response.plot.expect(input);
        let hole = plot.markers.iter().find(|m| m.x_micros == x).unwrap();
        assert_eq!(hole.y_micros, y);
        assert!(hole.label.contains('≠'));
        let wire = serde_json::to_value(hole).unwrap();
        assert_eq!(wire["open"], true);
        let link = wire["step_index"].as_u64().unwrap() as usize;
        assert_eq!(response.steps[link].rule_id, "kernel_collect_domain");
        assert_eq!(plot.segments.len(), 2);
        assert!(plot.segments[0].points.iter().all(|p| p.x_micros < x));
        assert!(plot.segments[1].points.iter().all(|p| p.x_micros > x));
    }
}

#[test]
fn interval_endpoints_and_unbounded_rays_come_from_the_answer() {
    let response = algebra("{frac({x-3},{x+1})>=0}");
    let plot = response.plot.expect("inequality");
    let wire = serde_json::to_value(&plot).unwrap();
    assert_eq!(wire["markers"][0]["x_micros"], -1_000_000);
    assert_eq!(wire["markers"][0]["open"], true);
    assert_eq!(wire["markers"][1]["x_micros"], 3_000_000);
    assert_ne!(wire["markers"][1]["open"], true);
    assert_eq!(wire["intervals"][0]["right_micros"], -1_000_000);
    assert!(wire["intervals"][0]["left_micros"].is_null());
    assert_eq!(wire["intervals"][1]["left_micros"], 3_000_000);
    assert!(wire["intervals"][1]["right_micros"].is_null());
    assert!(plot.segments.iter().all(|s| {
        !s.points
            .windows(2)
            .any(|pair| pair[0].x_micros < -1_000_000 && pair[1].x_micros > -1_000_000)
    }));
    let strict = serde_json::to_value(algebra("{x^2<4}").plot.unwrap()).unwrap();
    assert_eq!(strict["intervals"][0]["left_micros"], -2_000_000);
    assert_eq!(strict["intervals"][0]["right_micros"], 2_000_000);
    assert_eq!(strict["markers"][0]["open"], true);
    assert_eq!(strict["markers"][1]["open"], true);
}

#[test]
fn unrenderable_roots_never_turn_into_a_partial_graph() {
    assert!(algebra("{(x-1)*(x-150)=0}").plot.is_none());
    let preview = solve_with(SolveRequest {
        protocol_input: "{x^2-7x+12=0}".into(),
        preview_only: true,
        ..SolveRequest::default()
    });
    assert!(preview.plot.is_none());
}

#[test]
fn higher_degree_abs_and_rational_equations_emit_step_linked_plots() {
    for (input, expected_xs) in [
        (
            "{x^3-6*x^2+11*x-6=0}",
            vec![1_000_000, 2_000_000, 3_000_000],
        ),
        (
            "{x^4-5*x^2+4=0}",
            vec![-2_000_000, -1_000_000, 1_000_000, 2_000_000],
        ),
        ("{abs({x-2})=3}", vec![-1_000_000, 5_000_000]),
    ] {
        let resp = algebra(input);
        let plot = resp.plot.expect(input);
        let last_idx = resp.steps.last().unwrap().index;
        assert_eq!(
            plot.markers.iter().map(|m| m.x_micros).collect::<Vec<_>>(),
            expected_xs,
            "{input}"
        );
        assert!(
            plot.markers
                .iter()
                .all(|m| m.step_index == Some(last_idx) && !m.open)
        );
    }

    let rat = algebra("{frac({1},{x-1})=2}");
    let plot = rat.plot.expect("rational equation plot");
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Asymptote)
    );
    assert!(
        plot.segments
            .iter()
            .filter(|s| s.style == PlotStrokeDto::Primary)
            .all(|s| {
                !s.points
                    .windows(2)
                    .any(|p| p[0].x_micros < 1_000_000 && p[1].x_micros > 1_000_000)
            })
    );
    let excluded = plot
        .markers
        .iter()
        .find(|m| m.open)
        .expect("excluded marker");
    assert_eq!(excluded.x_micros, 1_000_000);
    assert!(excluded.label.contains('≠'));
    assert_eq!(
        rat.steps[excluded.step_index.unwrap() as usize].rule_id,
        "kernel_collect_domain"
    );
    let root = plot.markers.iter().find(|m| !m.open).expect("root marker");
    assert_eq!(root.x_micros, 1_500_000);
    assert_eq!(root.step_index, Some(rat.steps.last().unwrap().index));
}

#[test]
fn linear_and_nonlinear_2x2_systems_emit_intersection_plots() {
    let lin = algebra("{system({=({x+y},{5})},{=({2*x-y},{1})})}");
    let lplot = lin.plot.expect("2x2 linear system plot");
    assert!(!lplot.equal_aspect);
    assert!(
        lplot
            .segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Primary)
    );
    assert!(
        lplot
            .segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Secondary)
    );
    assert_eq!(lplot.markers.len(), 1);
    assert_eq!(
        (lplot.markers[0].x_micros, lplot.markers[0].y_micros),
        (2_000_000, 3_000_000)
    );
    assert_eq!(
        lplot.markers[0].step_index,
        Some(lin.steps.last().unwrap().index)
    );

    let circle = algebra("{system({=({x^2+y^2},{25})},{=({x-y},{1})})}");
    let cplot = circle.plot.expect("circle+line system plot");
    assert!(cplot.equal_aspect);
    assert_eq!(cplot.circles.len(), 1);
    assert_eq!(cplot.circles[0].radius_micros, 5_000_000);
    assert_eq!(cplot.markers.len(), 2);
    let coords: Vec<(i64, i64)> = cplot
        .markers
        .iter()
        .map(|m| (m.x_micros, m.y_micros))
        .collect();
    assert_eq!(
        coords,
        vec![(-3_000_000, -4_000_000), (4_000_000, 3_000_000)]
    );
    let c_last = circle.steps.last().unwrap().index;
    assert!(cplot.markers.iter().all(|m| m.step_index == Some(c_last)));

    let parab = algebra("{system({=({y},{x^2-1})},{=({y},{2*x+2})})}");
    let pplot = parab.plot.expect("parabola+line system plot");
    assert_eq!(pplot.markers.len(), 2);
    let pcoords: Vec<(i64, i64)> = pplot
        .markers
        .iter()
        .map(|m| (m.x_micros, m.y_micros))
        .collect();
    assert_eq!(pcoords, vec![(-1_000_000, 0), (3_000_000, 8_000_000)]);

    // Out-of-viewport system solution must fail closed.
    assert!(
        algebra("{system({=({x+y},{300})},{=({x-y},{0})})}")
            .plot
            .is_none()
    );
}

#[test]
fn included_domain_endpoint_is_not_necessarily_a_root() {
    let plot = algebra("{root2({x})<2}").plot.unwrap();
    assert!(plot.markers.iter().any(|m| m.x_micros == 0 && !m.open));
    let endpoint = plot
        .segments
        .iter()
        .flat_map(|s| &s.points)
        .find(|p| p.x_micros == 0)
        .unwrap();
    assert_eq!(endpoint.y_micros, -2_000_000);
}
