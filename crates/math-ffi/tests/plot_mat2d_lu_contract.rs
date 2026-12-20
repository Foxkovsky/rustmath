//! Contract tests for 2D plane-transformation plots of 2x2 LU decompositions.

#![allow(clippy::expect_used)]

use math_ffi::{LocaleDto, SolveRequest, ffi_solve};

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

#[test]
fn lu_2x2_emits_unit_u_and_lu_parallelograms_across_all_locales() {
    for locale in ALL_LOCALES {
        let resp = ffi_solve(&SolveRequest {
            protocol_input: "{lu({mat({mat_row({2},{1})},{mat_row({4},{5})})})}".to_owned(),
            locale,
            ..SolveRequest::default()
        });
        assert!(resp.ok, "LU 2x2 failed ({locale:?}): {:?}", resp.error);
        let plot = resp.plot.as_ref().expect("2x2 LU must emit 2D plot");
        assert!(plot.equal_aspect);
        assert_eq!(plot.segments.len(), 3);
        assert!(plot.segments.iter().all(|s| s.closed));
        assert_eq!(plot.vectors.len(), 4);
        assert_eq!(plot.markers.len(), 1);
        assert!(plot.markers[0].step_index.is_some());
        assert!(!plot.title.is_empty());
    }
}

#[test]
fn lu_3x3_fails_closed_without_2d_plot() {
    let resp = ffi_solve(&SolveRequest {
        protocol_input:
            "{lu({mat({mat_row({1},{2},{0})},{mat_row({3},{4},{1})},{mat_row({0},{2},{5})})})}"
                .to_owned(),
        locale: LocaleDto::En,
        ..SolveRequest::default()
    });
    assert!(resp.ok, "3x3 LU solve failed: {:?}", resp.error);
    assert!(
        resp.plot.is_none(),
        "3x3 LU must fail closed without 2D plot"
    );
}
