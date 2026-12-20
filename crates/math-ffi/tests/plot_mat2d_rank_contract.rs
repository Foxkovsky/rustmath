//! Contract tests for 2D matrix rank plots (`MethodId::MatrixRank`).

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used)]

use math_ffi::{LocaleDto, PlotKindDto, PlotStrokeDto, SolveRequest, ffi_solve};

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

fn req(input: &str, locale: LocaleDto) -> SolveRequest {
    SolveRequest {
        protocol_input: input.to_owned(),
        locale,
        method: Some("matrix_rank".to_owned()),
        ..SolveRequest::default()
    }
}

#[test]
fn rank_two_one_and_zero_2x2_matrices_emit_distinct_verified_2d_plots() {
    for locale in ALL_LOCALES {
        let r2 = ffi_solve(&req("{mat({mat_row({2},{1})},{mat_row({1},{3})})}", locale));
        assert!(r2.ok, "rank 2 solves ({locale:?}): {:?}", r2.error);
        assert!(r2.verify.passed);
        let p2 = r2.plot.expect("2x2 rank-2 emits parallelogram plot");
        assert_eq!(p2.kind, PlotKindDto::Function);
        assert!(p2.equal_aspect);
        assert!(
            p2.segments
                .iter()
                .any(|s| s.style == PlotStrokeDto::Primary && s.closed)
        );
        assert_eq!(p2.vectors.len(), 2);
        assert_eq!(p2.markers[0].label, "rank = 2");
        assert!(p2.markers[0].step_index.is_some());
        assert!(!p2.title.is_empty());
    }

    let r1 = ffi_solve(&req(
        "{mat({mat_row({1},{2})},{mat_row({2},{4})})}",
        LocaleDto::Ru,
    ));
    assert!(r1.ok, "rank 1 solves: {:?}", r1.error);
    assert!(r1.verify.passed);
    let p1 = r1.plot.expect("2x2 rank-1 emits 1D span line plot");
    assert!(p1.title.contains("Ранг"));
    assert!(
        p1.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Secondary && !s.closed)
    );
    assert_eq!(p1.markers[0].label, "rank = 1");
    assert!(p1.markers[0].step_index.is_some());

    let r0 = ffi_solve(&req(
        "{mat({mat_row({0},{0})},{mat_row({0},{0})})}",
        LocaleDto::Ar,
    ));
    assert!(r0.ok, "rank 0 solves: {:?}", r0.error);
    assert!(r0.verify.passed);
    let p0 = r0.plot.expect("2x2 zero matrix emits origin rank-0 plot");
    assert!(p0.title.contains("رتبة"));
    assert!(p0.vectors.is_empty());
    assert_eq!(p0.markers[0].label, "rank = 0");
    assert_eq!(p0.markers[0].x_micros, 0);
    assert_eq!(p0.markers[0].y_micros, 0);
    assert!(p0.markers[0].step_index.is_some());
}

#[test]
fn non_2x2_and_symbolic_matrix_rank_fail_closed_with_no_plot() {
    let r3 = ffi_solve(&req(
        "{mat({mat_row({1},{0},{0})},{mat_row({0},{1},{0})},{mat_row({0},{0},{1})})}",
        LocaleDto::En,
    ));
    assert!(r3.ok, "3x3 rank solves: {:?}", r3.error);
    assert!(r3.verify.passed);
    assert!(
        r3.plot.is_none(),
        "3x3 rank must fail closed with no 2D plot"
    );

    let rsym = ffi_solve(&req(
        "{mat({mat_row({a},{1})},{mat_row({0},{1})})}",
        LocaleDto::En,
    ));
    assert!(rsym.ok, "parametric rank solves: {:?}", rsym.error);
    assert!(rsym.verify.passed);
    assert!(
        rsym.plot.is_none(),
        "parametric matrix rank must fail closed"
    );
}
