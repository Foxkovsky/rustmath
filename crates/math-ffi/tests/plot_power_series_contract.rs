//! Contract tests for power-series convergence-interval plots (`MethodId::SeriesRadius`).

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_ffi::{
    LocaleDto, PLOT_MICRO_SCALE, PlotKindDto, PlotStrokeDto, SolveRequest, SolveResponse, ffi_solve,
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

fn solve_ok(proto: &str, locale: LocaleDto) -> SolveResponse {
    let resp = ffi_solve(&SolveRequest {
        protocol_input: proto.to_owned(),
        locale,
        ..SolveRequest::default()
    });
    assert!(
        resp.ok && resp.verified,
        "solve failed for {proto}: {resp:?}"
    );
    resp
}

#[test]
fn geometric_power_series_emits_open_interval_and_step_linked_endpoints() {
    let resp = solve_ok("{sigma_def({n},{0},{inf},{x^n})}", LocaleDto::En);
    let plot = resp
        .plot
        .as_ref()
        .expect("power series x^n must emit convergence-interval plot");
    assert_eq!(plot.kind, PlotKindDto::Function);
    assert_eq!(plot.intervals.len(), 1);
    assert_eq!(plot.intervals[0].left_micros, Some(-PLOT_MICRO_SCALE));
    assert_eq!(plot.intervals[0].right_micros, Some(PLOT_MICRO_SCALE));
    assert_eq!(plot.markers.len(), 2);
    assert!(
        plot.markers
            .iter()
            .all(|m| m.open && m.step_index.is_some())
    );
    assert!(
        plot.segments
            .iter()
            .filter(|s| s.style == PlotStrokeDto::Asymptote)
            .count()
            >= 2,
        "must draw vertical boundary guides at endpoints"
    );
    assert!(
        plot.segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Primary && s.points.len() >= 10),
        "must sample partial-sum curve S_N(x)"
    );
}

#[test]
fn shifted_half_closed_power_series_distinguishes_closed_and_open_endpoints() {
    // sum_{n=1}^inf (x - 2)^n / (n * 3^n) converges on [-1, 5)
    let resp = solve_ok(
        "{sigma_def({n},{1},{inf},{(x-2)^n/(n*3^n)})}",
        LocaleDto::Ru,
    );
    let plot = resp
        .plot
        .as_ref()
        .expect("shifted power series must emit convergence plot");
    assert_eq!(plot.intervals.len(), 1);
    assert_eq!(plot.intervals[0].left_micros, Some(-PLOT_MICRO_SCALE));
    assert_eq!(plot.intervals[0].right_micros, Some(5 * PLOT_MICRO_SCALE));
    let left_m = plot
        .markers
        .iter()
        .find(|m| m.x_micros == -PLOT_MICRO_SCALE)
        .expect("left endpoint marker at -1");
    let right_m = plot
        .markers
        .iter()
        .find(|m| m.x_micros == 5 * PLOT_MICRO_SCALE)
        .expect("right endpoint marker at 5");
    assert!(
        !left_m.open,
        "left endpoint x = -1 is closed (alternating harmonic)"
    );
    assert!(
        right_m.open,
        "right endpoint x = 5 is open (harmonic diverges)"
    );
    assert!(left_m.step_index.is_some() && right_m.step_index.is_some());
}

#[test]
fn power_series_plot_localizes_cleanly_across_all_eight_locales() {
    for locale in ALL_LOCALES {
        let resp = solve_ok("{sigma_def({n},{0},{inf},{frac({x^n},{2^n})})}", locale);
        let plot = resp.plot.expect("power series plot in every locale");
        assert!(!plot.title.is_empty());
        assert_eq!(plot.intervals.len(), 1);
    }
}
