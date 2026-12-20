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
