//! Contract tests for 2D factored-polynomial plots with exact linear-factor roots.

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

fn solve_factor(protocol: &str, locale: LocaleDto) -> math_ffi::SolveResponse {
    let resp = ffi_solve(&SolveRequest {
        protocol_input: protocol.to_owned(),
        method: Some("poly_factoring".to_owned()),
        locale,
        ..SolveRequest::default()
    });
    assert!(resp.ok, "solve failed for {protocol}: {:?}", resp.error);
    resp
}

#[test]
fn cubic_factoring_marks_all_three_exact_roots_across_all_locales() {
    for locale in ALL_LOCALES {
        let resp = solve_factor("{x^3-6*x^2+11*x-6}", locale);
        let plot = resp
            .plot
            .as_ref()
            .expect("x^3 - 6x^2 + 11x - 6 factoring must emit 2D plot");
        assert!(!plot.title.is_empty());
        assert!(!plot.segments.is_empty());
        let xs: Vec<i64> = plot.markers.iter().map(|m| m.x_micros).collect();
        assert_eq!(xs, vec![1_000_000, 2_000_000, 3_000_000]);
        assert!(plot.markers.iter().all(|m| m.step_index.is_some()));
    }
}

#[test]
fn repeated_factor_marks_multiplicity_and_non_unit_roots_work() {
    let double = solve_factor("{x^2-4*x+4}", LocaleDto::En);
    let plot = double.plot.as_ref().expect("repeated factor plot");
    assert_eq!(plot.markers.len(), 1);
    assert_eq!(plot.markers[0].x_micros, 2_000_000);
    assert!(plot.markers[0].label.contains("×2"));

    let non_monic = solve_factor("{2*x^2-3*x-2}", LocaleDto::Ru);
    let nm_plot = non_monic.plot.as_ref().expect("non-monic factor plot");
    let xs: Vec<i64> = nm_plot.markers.iter().map(|m| m.x_micros).collect();
    assert_eq!(xs, vec![-500_000, 2_000_000]);
}
