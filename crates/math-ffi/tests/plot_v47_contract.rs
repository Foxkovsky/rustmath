//! Contract tests for v4.7 visualizations: step-linked Argand root polygons/rotations
//! and discrete binomial PMF/CDF plots.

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

fn solve_ok(req: SolveRequest) -> SolveResponse {
    let resp = ffi_solve(&req);
    assert!(resp.ok && resp.verified, "solve failed: {resp:?}");
    resp
}

#[test]
fn complex_multiplication_shows_operand_vectors_result_rotation_and_step_link() {
    let resp = solve_ok(SolveRequest {
        protocol_input: "{(1+2*imag({}))*(3-4*imag({}))}".to_owned(),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    let plot = resp
        .plot
        .as_ref()
        .expect("complex product must emit Argand plot");
    assert_eq!(plot.kind, PlotKindDto::Argand);
    assert!(plot.equal_aspect);
    assert_eq!(plot.vectors.len(), 3, "expected w1, w2, and product vector");
    assert!(
        plot.vectors
            .iter()
            .any(|v| v.primary && v.x_micros == 11_000_000 && v.y_micros == 2_000_000)
    );
    let tip = plot
        .markers
        .iter()
        .find(|m| m.kind == PlotMarkerKindDto::ComplexRoot)
        .expect("step-linked result tip marker missing");
    assert!((tip.step_index.expect("tip must link to proved step") as usize) < resp.steps.len());
}

#[test]
fn complex_fourth_roots_emit_closed_regular_polygon_modulus_circle_and_step_links() {
    let resp = solve_ok(SolveRequest {
        protocol_input: "{x^4-1=0}".to_owned(),
        allow_complex: true,
        locale: LocaleDto::Ru,
        ..SolveRequest::default()
    });
    let plot = resp
        .plot
        .as_ref()
        .expect("x^4 - 1 = 0 over C must emit Argand plot");
    assert_eq!(plot.kind, PlotKindDto::Argand);
    assert_eq!(plot.markers.len(), 4);
    assert!(plot.circles.iter().any(|c| c.radius_micros == 1_000_000));
    assert!(
        plot.segments
            .iter()
            .any(|s| s.closed && s.style == PlotStrokeDto::Directrix && s.points.len() == 4),
        "closed regular 4-gon connecting 4th roots of unity missing"
    );
    for marker in &plot.markers {
        let idx = marker
            .step_index
            .expect("root marker must link to proved step") as usize;
        assert!(idx < resp.steps.len());
    }
}

#[test]
fn binomial_choose_emits_pmf_stems_cdf_curve_and_step_linked_marker_across_locales() {
    for locale in ALL_LOCALES {
        let resp = solve_ok(SolveRequest {
            protocol_input: "{choose({5},{2})}".to_owned(),
            locale,
            ..SolveRequest::default()
        });
        let plot = resp
            .plot
            .as_ref()
            .expect("choose(5, 2) must emit binomial PMF/CDF plot");
        assert_eq!(plot.kind, PlotKindDto::Function);
        assert_eq!(plot.x_label, "k");
        assert_eq!(plot.y_label, "P");
        assert!(!plot.title.is_empty());
        let stems = plot
            .segments
            .iter()
            .filter(|s| s.style == PlotStrokeDto::Primary)
            .count();
        assert_eq!(stems, 6, "expected 6 stems j = 0..=5");
        let cdf = &plot
            .segments
            .iter()
            .find(|s| s.style == PlotStrokeDto::Secondary)
            .expect("CDF missing")
            .points;
        assert!(cdf.windows(2).all(
            |pair| pair[0].x_micros == pair[1].x_micros || pair[0].y_micros == pair[1].y_micros
        ));
        for (j, value) in [31_250, 187_500, 500_000, 812_500, 968_750, 1_000_000]
            .into_iter()
            .enumerate()
        {
            let x = j as i64 * 1_000_000;
            assert!(cdf.windows(2).any(|pair| pair[0].x_micros == x
                && pair[1].x_micros == x + 1_000_000
                && pair.iter().all(|p| p.y_micros == value)));
        }
        let peak = plot
            .markers
            .iter()
            .find(|m| m.x_micros == 2_000_000 && m.label.contains("C(5, 2)"))
            .expect("step-linked C(5, 2) marker missing");
        assert_eq!(peak.y_micros, 312_500);
        let idx = peak.step_index.expect("marker must link to proved step") as usize;
        assert!(idx < resp.steps.len());
    }
}

#[test]
fn binomial_expansion_emits_pascal_row_and_central_coeff_marker_across_locales() {
    let mut titles = std::collections::BTreeSet::new();
    for locale in ALL_LOCALES {
        let resp = solve_ok(SolveRequest {
            protocol_input: "{(x+1)^4}".to_owned(),
            method: Some("binomial_expansion".to_owned()),
            locale,
            ..SolveRequest::default()
        });
        assert_eq!(resp.method_id, "binomial_expansion");
        let plot = resp
            .plot
            .expect("(x+1)^4 binomial expansion must emit Pascal row plot");
        assert_eq!(
            plot.segments
                .iter()
                .filter(|s| s.style == PlotStrokeDto::Primary)
                .count(),
            5,
            "expected 5 Pascal stems k = 0..=4"
        );
        assert!(
            plot.markers
                .iter()
                .any(|m| m.label == "C(4, 2) = 6" && m.step_index.is_some())
        );
        titles.insert(plot.title);
    }
    assert!(titles.len() >= 7);
}
