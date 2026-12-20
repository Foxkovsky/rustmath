//! Contract tests for Riemann-sum slider overlays and step-linked definite-area plots.

#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_ffi::{LocaleDto, PlotKindDto, SolveRequest, ffi_solve};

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

fn solve_plot(protocol: &str, locale: LocaleDto) -> math_ffi::SolveResponse {
    let req = SolveRequest {
        protocol_input: protocol.to_owned(),
        locale,
        ..SolveRequest::default()
    };
    let resp = ffi_solve(&req);
    assert!(resp.ok && resp.verified, "{protocol}: {resp:?}");
    resp
}

#[test]
fn definite_integral_emits_step_linked_bounds_and_riemann_slider_across_all_locales() {
    for locale in ALL_LOCALES {
        let resp = solve_plot("{integral_def({0},{2},{x^2},{x})}", locale);
        let plot = resp.plot.expect("definite integral plot");
        assert_eq!(plot.kind, PlotKindDto::DefiniteArea);

        // Endpoint markers a=0 and b=2 link to the proved FTC step.
        let linked: Vec<_> = plot
            .markers
            .iter()
            .filter(|m| m.step_index.is_some())
            .collect();
        assert_eq!(linked.len(), 2, "{locale:?}: {linked:?}");
        for marker in &linked {
            let idx = marker.step_index.unwrap() as usize;
            assert_eq!(resp.steps[idx].confidence, "proved");
        }

        let slider = plot.param_slider.expect("Riemann slider");
        assert_eq!(slider.param_name, "n");
        assert_eq!(slider.snapshots.len(), 7);
        assert_eq!(slider.default_index, 6);

        let exact = &slider.snapshots[6];
        assert!(exact.critical);
        assert!(
            exact.regime_label.contains('='),
            "{locale:?}: {}",
            exact.regime_label
        );
        assert!(exact.shaded.as_ref().is_some_and(|s| !s.is_empty()));

        for (idx, expected_bars) in [(0, 4), (1, 4), (2, 4), (3, 8), (4, 8), (5, 8)] {
            let snap = &slider.snapshots[idx];
            assert!(!snap.critical);
            assert!(
                snap.regime_label.contains('≈'),
                "{locale:?} snap {idx}: {}",
                snap.regime_label
            );
            assert_eq!(snap.shaded.as_ref().map(Vec::len), Some(expected_bars));
        }
    }
}

#[test]
fn riemann_sums_bracket_monotone_integral_and_midpoint_refines_accurately() {
    // ∫_0^2 x^2 dx = 8/3 ≈ 2.6667; increasing integrand => L_4 < L_8 < exact < R_8 < R_4.
    let resp = solve_plot("{integral_def({0},{2},{x^2},{x})}", LocaleDto::En);
    let slider = resp.plot.unwrap().param_slider.unwrap();
    let parse_approx = |idx: usize| -> f64 {
        let label = &slider.snapshots[idx].regime_label;
        let tail = label.split('≈').nth(1).unwrap().trim();
        tail.parse::<f64>().unwrap()
    };
    let l4 = parse_approx(0);
    let m4 = parse_approx(1);
    let r4 = parse_approx(2);
    let l8 = parse_approx(3);
    let m8 = parse_approx(4);
    let r8 = parse_approx(5);
    let exact = 8.0 / 3.0;
    assert!(l4 < l8 && l8 < exact && exact < r8 && r8 < r4);
    assert!((m8 - exact).abs() < (m4 - exact).abs());
    assert!((m8 - exact).abs() < 0.02);
}

#[test]
fn signed_and_reversed_bounds_preserve_negative_riemann_contributions() {
    // ∫_0^2 (x - 1) dx = 0 (odd symmetry around x=1 => M_4 = 0, M_8 = 0).
    let resp = solve_plot("{integral_def({0},{2},{x-1},{x})}", LocaleDto::En);
    let slider = resp.plot.unwrap().param_slider.unwrap();
    let m4 = &slider.snapshots[1];
    assert!(m4.regime_label.ends_with("≈ 0"), "{}", m4.regime_label);
    let shaded = m4.shaded.as_ref().unwrap();
    assert!(shaded.iter().any(|r| r.positive));
    assert!(shaded.iter().any(|r| !r.positive));
}
