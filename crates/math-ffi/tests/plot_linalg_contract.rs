//! Contract tests for 2D eigendirection/plane-map and 2D vector algebra plots.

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

fn solve_ok(req: SolveRequest) -> SolveResponse {
    let resp = ffi_solve(&req);
    assert!(resp.ok && resp.verified, "solve failed: {resp:?}");
    resp
}

#[test]
fn two_by_two_eigen_emits_unit_circle_image_eigendirections_and_step_links_in_all_locales() {
    for locale in ALL_LOCALES {
        let resp = solve_ok(SolveRequest {
            protocol_input: "{mat({mat_row({4},{1})},{mat_row({2},{3})})}".to_owned(),
            method: Some("matrix_eigen".to_owned()),
            locale,
            ..SolveRequest::default()
        });
        let plot = resp.plot.expect("2x2 eigen plot");
        assert_eq!(plot.kind, PlotKindDto::Function);
        assert!(plot.equal_aspect);
        assert_eq!(plot.circles.len(), 1);
        assert_eq!(plot.circles[0].style, PlotStrokeDto::Guide);
        assert!(
            plot.segments
                .iter()
                .any(|s| s.closed && s.style == PlotStrokeDto::Secondary),
            "{locale:?}: expected closed unit-circle image ellipse"
        );
        let directrix_count = plot
            .segments
            .iter()
            .filter(|s| s.style == PlotStrokeDto::Directrix)
            .count();
        assert_eq!(
            directrix_count, 2,
            "{locale:?}: expected 2 eigendirection lines"
        );
        assert!(plot.vectors.len() >= 4, "{locale:?}: {:?}", plot.vectors);
        assert_eq!(plot.markers.len(), 2);
        for marker in &plot.markers {
            let idx = marker.step_index.expect("proved step link") as usize;
            assert_eq!(resp.steps[idx].confidence, "proved");
        }
    }
}

#[test]
fn three_by_three_eigen_omits_2d_plot_cleanly() {
    let resp = solve_ok(SolveRequest {
        protocol_input:
            "{mat({mat_row({2},{-1},{2})},{mat_row({5},{-3},{3})},{mat_row({-1},{0},{-2})})}"
                .to_owned(),
        method: Some("matrix_eigen".to_owned()),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    assert!(resp.plot.is_none());
}

#[test]
fn two_d_vector_operations_emit_equal_aspect_vectors_and_step_linked_markers() {
    // 2D dot product: dot([3, 4], [1, -2]) = -5
    let resp = solve_ok(SolveRequest {
        protocol_input:
            "{dot({mat({mat_row({3})},{mat_row({4})})},{mat({mat_row({1})},{mat_row({-2})})})}"
                .to_owned(),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    let plot = resp.plot.expect("2D vector plot");
    assert_eq!(plot.kind, PlotKindDto::Function);
    assert!(plot.equal_aspect);
    assert_eq!(plot.vectors.len(), 2);
    // proj_v(u) for u=(3,4), v=(1,-2): u.v=-5, |v|^2=5 => proj=(-1, 2) on opposite ray of v
    let proj_marker = plot
        .markers
        .iter()
        .find(|m| m.label == "proj_v(u)")
        .expect("projection marker missing");
    assert_eq!(proj_marker.x_micros, -1_000_000);
    assert_eq!(proj_marker.y_micros, 2_000_000);
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Secondary)
    );
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Directrix)
    );
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Guide)
    );
    assert!(plot.markers.iter().any(|m| {
        m.step_index
            .is_some_and(|i| resp.steps[i as usize].confidence == "proved")
    }));

    // 2D unit vector: [3, 4] / |[3, 4]| = [3/5, 4/5]
    let resp_unit = solve_ok(SolveRequest {
        protocol_input:
            "{frac({mat({mat_row({3})},{mat_row({4})})},{abs({mat({mat_row({3})},{mat_row({4})})})})}"
                .to_owned(),
        locale: LocaleDto::Ru,
        ..SolveRequest::default()
    });
    let plot_unit = resp_unit.plot.expect("2D unit vector plot");
    assert!(plot_unit.vectors.iter().any(|v| v.primary));
    assert!(plot_unit.vectors.iter().any(|v| !v.primary));
}

#[test]
fn two_by_two_det_emits_signed_parallelogram_unit_square_and_step_link_across_locales() {
    // det([[2, 1], [1, 3]]) = 5 > 0 (orientation-preserving)
    for locale in ALL_LOCALES {
        let resp = solve_ok(SolveRequest {
            protocol_input: "{det({mat({mat_row({2},{1})},{mat_row({1},{3})})})}".to_owned(),
            locale,
            ..SolveRequest::default()
        });
        let plot = resp.plot.expect("2x2 det plot");
        assert!(plot.equal_aspect);
        assert!(!plot.title.is_empty());
        assert_eq!(plot.vectors.len(), 2);
        assert_eq!(plot.shaded.len(), 1);
        assert!(plot.shaded[0].positive);
        assert!(
            plot.segments
                .iter()
                .any(|s| s.closed && s.style == PlotStrokeDto::Guide)
        );
        assert!(
            plot.segments
                .iter()
                .any(|s| s.closed && s.style == PlotStrokeDto::Primary)
        );
        let idx = plot.markers[0].step_index.expect("proved step link") as usize;
        assert_eq!(resp.steps[idx].confidence, "proved");
    }
    // Orientation-reversing det([[1, 2], [3, 1]]) = -5 < 0
    let neg = solve_ok(SolveRequest {
        protocol_input: "{det({mat({mat_row({1},{2})},{mat_row({3},{1})})})}".to_owned(),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    let neg_plot = neg.plot.expect("negative 2x2 det plot");
    assert_eq!(neg_plot.shaded.len(), 1);
    assert!(!neg_plot.shaded[0].positive);
    // Singular det = 0 omits shaded region
    let zero = solve_ok(SolveRequest {
        protocol_input: "{det({mat({mat_row({1},{2})},{mat_row({2},{4})})})}".to_owned(),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    assert!(zero.plot.expect("singular 2x2 det plot").shaded.is_empty());
}

#[test]
fn symbolic_or_three_by_three_det_omits_2d_plot_cleanly() {
    let det3 = solve_ok(SolveRequest {
        protocol_input:
            "{det({mat({mat_row({1},{2},{3})},{mat_row({4},{5},{6})},{mat_row({7},{8},{10})})})}"
                .to_owned(),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    assert!(det3.plot.is_none());
    let sym = solve_ok(SolveRequest {
        protocol_input: "{det({mat({mat_row({a},{b})},{mat_row({c},{d})})})}".to_owned(),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    assert!(sym.plot.is_none());
}

#[test]
fn two_d_vector_addition_and_subtraction_emit_parallelogram_guides_and_omit_2x2_sums() {
    // 2D vector addition: [3; 1] + [1; 2] = [4; 3] with parallelogram guide segments u->r, v->r
    for locale in ALL_LOCALES {
        let resp = solve_ok(SolveRequest {
            protocol_input:
                "{mat({mat_row({3})},{mat_row({1})})+mat({mat_row({1})},{mat_row({2})})}".to_owned(),
            locale,
            ..SolveRequest::default()
        });
        let plot = resp.plot.expect("2D vector addition plot");
        assert!(plot.equal_aspect);
        assert_eq!(plot.vectors.len(), 3);
        let guides: Vec<_> = plot
            .segments
            .iter()
            .filter(|s| s.style == PlotStrokeDto::Guide)
            .collect();
        assert_eq!(
            guides.len(),
            2,
            "{locale:?}: expected 2 parallelogram guide segments"
        );
        let idx = plot.markers[0].step_index.expect("proved step link") as usize;
        assert_eq!(resp.steps[idx].confidence, "proved");
    }

    // 2D vector subtraction: [4; 3] - [1; 2] = [3; 1] with triangle guide segments v->u, r->u
    let sub = solve_ok(SolveRequest {
        protocol_input: "{mat({mat_row({4})},{mat_row({3})})-mat({mat_row({1})},{mat_row({2})})}"
            .to_owned(),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    let sub_plot = sub.plot.expect("2D vector subtraction plot");
    assert_eq!(sub_plot.vectors.len(), 3);
    assert_eq!(
        sub_plot
            .segments
            .iter()
            .filter(|s| s.style == PlotStrokeDto::Guide)
            .count(),
        2
    );

    // 2x2 matrix addition must fail closed (no 2D vector plot)
    let mat_sum = solve_ok(SolveRequest {
        protocol_input:
            "{mat({mat_row({1},{2})},{mat_row({3},{4})})+mat({mat_row({5},{6})},{mat_row({7},{8})})}"
                .to_owned(),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    assert!(mat_sum.plot.is_none());
}
