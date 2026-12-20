//! Contract tests for 2D single-variable inequality-system intersection plots.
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
fn linear_inequality_system_plots_member_curves_and_exact_open_closed_intersection() {
    // {x > 1, 2*x - 3 <= 7} => (1, 5]
    let mut titles = std::collections::BTreeSet::new();
    for locale in ALL_LOCALES {
        let resp = solve_protocol("system({x>1},{2*x-3<=7})", locale);
        assert_eq!(resp.method_id, "inequality_system");
        let plot = resp
            .plot
            .expect("1-variable inequality system should emit a 2D intersection plot");
        assert_eq!(plot.kind, PlotKindDto::Function);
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
        assert_eq!(plot.intervals.len(), 1);
        assert_eq!(plot.intervals[0].left_micros, Some(1_000_000));
        assert_eq!(plot.intervals[0].right_micros, Some(5_000_000));
        let left_m = plot
            .markers
            .iter()
            .find(|m| m.x_micros == 1_000_000)
            .expect("open left bound x = 1 missing");
        let right_m = plot
            .markers
            .iter()
            .find(|m| m.x_micros == 5_000_000)
            .expect("closed right bound x = 5 missing");
        assert!(left_m.open, "x > 1 endpoint must be open");
        assert!(!right_m.open, "x <= 5 endpoint must be closed");
        assert!(left_m.step_index.is_some() && right_m.step_index.is_some());
        titles.insert(plot.title);
    }
    assert!(
        titles.len() >= 7,
        "expected distinct localized titles across 8 locales, got {titles:?}"
    );
}

#[test]
fn quadratic_and_linear_inequality_system_intersects_cleanly() {
    // {x^2 - 4 <= 0, x > 0} => (0, 2]
    let resp = solve_protocol("system({x^2-4<=0},{x>0})", LocaleDto::Ru);
    assert_eq!(resp.method_id, "inequality_system");
    let plot = resp
        .plot
        .as_ref()
        .expect("quadratic + linear inequality system should emit a 2D plot");
    assert_eq!(plot.intervals.len(), 1);
    assert_eq!(plot.intervals[0].left_micros, Some(0));
    assert_eq!(plot.intervals[0].right_micros, Some(2_000_000));
}
