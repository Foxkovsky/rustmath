//! Contract tests for 2D `2x2` matrix-inverse and `2x2 * 2x1` linear-map plots.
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
    assert!(resp.ok, "solve failed for {protocol}: {:?}", resp.error);
    resp
}

#[test]
fn invertible_2x2_matrix_plots_unit_square_forward_and_inverse_parallelograms() {
    let mut titles = std::collections::BTreeSet::new();
    for locale in ALL_LOCALES {
        let resp = solve_protocol("{mat({mat_row({2},{1})},{mat_row({1},{1})})^(-1)}", locale);
        assert_eq!(resp.method_id, "matrix_inverse");
        let plot = resp
            .plot
            .expect("2x2 matrix inverse should emit a 2D plane-map plot");
        assert_eq!(plot.kind, PlotKindDto::Function);
        assert!(plot.equal_aspect);
        assert!(
            plot.segments
                .iter()
                .any(|s| s.style == PlotStrokeDto::Guide)
        );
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
        assert!(plot.markers.iter().any(|m| m.step_index.is_some()));
        titles.insert(plot.title);
    }
    assert!(
        titles.len() >= 7,
        "expected distinct localized titles across 8 locales, got {titles:?}"
    );
}

#[test]
fn matrix_2x2_times_2x1_vector_plots_input_and_transformed_image() {
    let resp = solve_protocol(
        "{mat({mat_row({2},{1})},{mat_row({0},{3})})*mat({mat_row({1})},{mat_row({2})})}",
        LocaleDto::En,
    );
    assert_eq!(resp.method_id, "matrix_arith");
    let plot = resp
        .plot
        .as_ref()
        .expect("2x2 * 2x1 matrix-vector product should emit a 2D linear-map plot");
    assert!(plot.equal_aspect);
    assert_eq!(plot.vectors.len(), 2);
    assert!(plot.markers.iter().any(|m| m.label.contains("A·v")));
    assert!(plot.markers.iter().any(|m| m.step_index.is_some()));
}

#[test]
fn matrix_3x3_inverse_and_2x2_matrix_product_fail_closed() {
    let inv3 = solve_protocol(
        "{mat({mat_row({1},{0},{0})},{mat_row({0},{2},{0})},{mat_row({0},{0},{3})})^(-1)}",
        LocaleDto::En,
    );
    assert!(inv3.plot.is_none());

    let mat_mul = solve_protocol(
        "{mat({mat_row({1},{2})},{mat_row({3},{4})})*mat({mat_row({2},{0})},{mat_row({1},{2})})}",
        LocaleDto::En,
    );
    assert!(mat_mul.plot.is_none());
}

#[test]
fn qr_2x2_plots_unit_circle_orthonormal_basis_and_3x3_fails_closed() {
    let mut titles = std::collections::BTreeSet::new();
    for locale in ALL_LOCALES {
        let resp = solve_protocol("{qr({mat({mat_row({1},{1})},{mat_row({1},{0})})})}", locale);
        assert_eq!(resp.method_id, "matrix_qr");
        let plot = resp
            .plot
            .expect("2x2 QR decomposition should emit a 2D orthonormal basis plot");
        assert!(plot.equal_aspect);
        assert_eq!(plot.circles.len(), 1, "expected unit circle");
        assert_eq!(plot.vectors.len(), 4, "expected a1, a2, q1, q2 vectors");
        assert!(plot.markers.iter().any(|m| m.step_index.is_some()));
        titles.insert(plot.title);
    }
    assert!(titles.len() >= 7);

    let qr3 = solve_protocol(
        "{gram_schmidt({mat({mat_row({1},{1},{0})},{mat_row({0},{1},{1})},{mat_row({0},{0},{1})})})}",
        LocaleDto::En,
    );
    assert!(
        qr3.plot.is_none(),
        "3x3 QR must fail closed without 2D plot"
    );
}

#[test]
fn rank1_2x2_nullspace_and_colspace_plot_1d_span_lines_and_step_links() {
    let mut titles = std::collections::BTreeSet::new();
    for locale in ALL_LOCALES {
        let ns = solve_protocol(
            "{nullspace({mat({mat_row({1},{2})},{mat_row({2},{4})})})}",
            locale,
        );
        assert_eq!(ns.method_id, "matrix_subspace");
        let plot = ns.plot.expect("2x2 nullspace must emit a 2D subspace plot");
        assert!(plot.equal_aspect);
        assert_eq!(plot.vectors.len(), 1);
        assert!(
            plot.segments
                .iter()
                .any(|s| s.style == PlotStrokeDto::Secondary),
            "1D nullspace must draw span line through origin"
        );
        assert!(plot.markers.iter().any(|m| m.step_index.is_some()));
        titles.insert(plot.title);
    }
    assert!(titles.len() >= 7);

    let cs = solve_protocol(
        "{colspace({mat({mat_row({1},{2})},{mat_row({2},{4})})})}",
        LocaleDto::Ru,
    );
    assert_eq!(cs.method_id, "matrix_subspace");
    let cs_plot = cs.plot.as_ref().expect("2x2 colspace must emit 2D plot");
    assert_eq!(cs_plot.vectors.len(), 1);
    assert!(cs_plot.markers.iter().any(|m| m.step_index.is_some()));
}
