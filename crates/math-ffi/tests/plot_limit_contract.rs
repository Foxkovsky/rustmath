//! Contract tests for 2D limit convergence, removable-hole, and asymptote plots.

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

fn solve_protocol(protocol: &str, locale: LocaleDto) -> SolveResponse {
    let req = SolveRequest {
        protocol_input: protocol.to_owned(),
        locale,
        ..SolveRequest::default()
    };
    let resp = ffi_solve(&req);
    assert!(resp.ok && resp.verified, "solve failed: {resp:?}");
    resp
}

#[test]
fn removable_hole_limit_splits_curve_and_marks_open_step_linked_point_in_all_locales() {
    let proto = "{lim({x},{2},{frac({x^2-4},{x-2})})}";
    for locale in ALL_LOCALES {
        let resp = solve_protocol(proto, locale);
        let plot = resp
            .plot
            .as_ref()
            .expect("removable-hole limit must emit plot");
        assert_eq!(plot.kind, PlotKindDto::Function);
        assert_eq!(plot.x_label, "x");
        assert!(!plot.title.is_empty());
        // Curve must split strictly around x = 2 without bridging the hole.
        let primaries: Vec<_> = plot
            .segments
            .iter()
            .filter(|s| s.style == PlotStrokeDto::Primary)
            .collect();
        assert!(primaries.len() >= 2, "curve must split around hole x=2");
        for seg in &primaries {
            let has_left = seg.points.iter().any(|p| p.x_micros < 2_000_000);
            let has_right = seg.points.iter().any(|p| p.x_micros > 2_000_000);
            assert!(
                !(has_left && has_right),
                "segment must not bridge removable hole x=2"
            );
        }
        let hole = plot
            .markers
            .iter()
            .find(|m| m.x_micros == 2_000_000 && m.y_micros == 4_000_000)
            .expect("limit marker (2, 4) missing");
        assert!(hole.open, "0/0 removable hole must render as open circle");
        let idx = hole
            .step_index
            .expect("limit marker must link to proved step") as usize;
        assert!(idx < resp.steps.len());
    }
}

#[test]
fn sinc_and_infinity_and_one_sided_pole_limits_emit_appropriate_asymptotes() {
    // lim_{x -> 0} sin(x)/x = 1 (implicit variable form)
    let sinc = solve_protocol("{lim({0},{frac({sin({x})},{x})})}", LocaleDto::En);
    let plot_s = sinc.plot.as_ref().expect("sin(x)/x limit must emit plot");
    assert!(
        plot_s
            .markers
            .iter()
            .any(|m| m.x_micros == 0 && m.y_micros == 1_000_000 && m.open)
    );

    // lim_{x -> inf} (2x^2 + 1)/(x^2 - 3) = 2 => horizontal asymptote y = 2
    let inf_resp = solve_protocol("{lim({x},{inf},{frac({2*x^2+1},{x^2-3})})}", LocaleDto::Ru);
    let plot_inf = inf_resp
        .plot
        .as_ref()
        .expect("limit at infinity must emit plot");
    assert!(
        plot_inf
            .segments
            .iter()
            .any(|s| s.style == PlotStrokeDto::Asymptote
                && s.points.iter().all(|p| p.y_micros == 2_000_000))
    );
    assert!(plot_inf.markers.iter().any(|m| {
        m.y_micros == 2_000_000
            && !m.open
            && m.step_index
                .is_some_and(|i| (i as usize) < inf_resp.steps.len())
    }));

    // One-sided pole limit: lim_{x -> 0^-} 1/x = -inf => vertical asymptote x = 0, left branch only
    let pole_resp = solve_protocol("{lim_left({0},{frac({1},{x})})}", LocaleDto::En);
    let plot_p = pole_resp
        .plot
        .as_ref()
        .expect("one-sided pole limit must emit plot");
    assert!(
        plot_p.segments.iter().any(
            |s| s.style == PlotStrokeDto::Asymptote && s.points.iter().all(|p| p.x_micros == 0)
        )
    );
    assert!(
        plot_p
            .segments
            .iter()
            .filter(|s| s.style == PlotStrokeDto::Primary)
            .all(|s| s.points.iter().all(|p| p.x_micros <= 0))
    );
}
