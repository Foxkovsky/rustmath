//! Interactive step-linked 2D visualization and 8-locale verification tests
//! for v4.3.0 school & competition algebra features.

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

fn solve_req(proto: &str, var: Option<&str>, locale: LocaleDto) -> SolveRequest {
    SolveRequest {
        protocol_input: proto.to_owned(),
        target_var: var.map(str::to_owned),
        locale,
        ..SolveRequest::default()
    }
}

#[test]
fn parametric_lead_quadratic_ineq_builds_slider_with_degenerate_snapshots() {
    for locale in ALL_LOCALES {
        let resp = ffi_solve(&solve_req(
            "{a*x^2 - (a + 1)*x + 1 <= 0}",
            Some("x"),
            locale,
        ));
        assert!(resp.ok && resp.verified, "failed in locale {locale:?}");
        assert!(!resp.steps.is_empty(), "empty steps in locale {locale:?}");
        let plot = resp
            .plot
            .as_ref()
            .unwrap_or_else(|| panic!("missing parametric inequality plot in {locale:?}"));
        assert_eq!(plot.kind, PlotKindDto::Function);
        assert!(!plot.title.trim().is_empty());
        let slider = plot
            .param_slider
            .as_ref()
            .expect("missing interactive parameter slider");
        assert_eq!(slider.param_name, "a");
        assert!(
            slider
                .snapshots
                .iter()
                .any(|s| s.critical && s.param_value_label == "a = 0"),
            "missing degenerate degree-drop snapshot at a = 0"
        );
        assert!(
            slider
                .snapshots
                .iter()
                .any(|s| s.critical && s.param_value_label == "a = 1"),
            "missing degenerate double-root snapshot at a = 1"
        );
        assert!(
            slider
                .snapshots
                .iter()
                .any(|s| s.markers.iter().any(|m| m.step_index.is_some())),
            "slider markers must link to proved steps"
        );
    }
}

#[test]
fn quad_trig_inequality_builds_unit_circle_plot_across_all_locales() {
    for locale in ALL_LOCALES {
        let resp = ffi_solve(&solve_req("{cos({2*x}) + sin({x}) > 0}", None, locale));
        assert!(resp.ok && resp.verified, "failed in locale {locale:?}");
        let plot = resp.plot.as_ref().expect("missing unit-circle plot");
        assert_eq!(plot.kind, PlotKindDto::Conic);
        assert_eq!(plot.circles.len(), 1, "unit circle expected");
        assert!(
            plot.segments.len() >= 2,
            "two open unit-circle arcs expected"
        );
        assert!(
            plot.markers.iter().all(|m| m.open),
            "strict inequality endpoints must render as open markers"
        );
    }
}

#[test]
fn competition_inequalities_and_nested_radicals_build_step_linked_plots() {
    for proto in [
        "{ln({x - 1}) + ln({x - 3}) <= ln({3})}",
        "{root2({x + 6}) - root2({x + 1}) > 1}",
        "{root2({x + root2({x + 2})}) = 2}",
        "{x^6 - 4*x^5 - 6*x^4 + 28*x^3 - 6*x^2 - 4*x + 1 = 0}",
    ] {
        let resp = ffi_solve(&solve_req(proto, None, LocaleDto::En));
        assert!(resp.ok && resp.verified, "failed for {proto}");
        let plot = resp
            .plot
            .as_ref()
            .unwrap_or_else(|| panic!("missing 2D plot for {proto}"));
        assert!(
            !plot.segments.is_empty(),
            "missing curve segments for {proto}"
        );
        assert!(
            plot.markers.iter().any(|m| m.step_index.is_some()),
            "markers for {proto} must link to a verified step"
        );
    }
}

#[test]
fn intersections_excluded_poles_and_parametric_equation_slider_link_to_steps() {
    // 2x2 nonlinear system intersection plot with step-linked intersection markers.
    let mut sys_req = solve_req(
        "{system({=({x^2+y^2},{25})},{=({x+y},{7})})}",
        None,
        LocaleDto::En,
    );
    sys_req.system_vars = Some(vec!["x".to_owned(), "y".to_owned()]);
    let sys_resp = ffi_solve(&sys_req);
    assert!(sys_resp.ok && sys_resp.verified);
    let sys_plot = sys_resp.plot.as_ref().expect("missing 2x2 system plot");
    assert_eq!(
        sys_plot.markers.len(),
        2,
        "two intersection markers expected"
    );
    assert!(sys_plot.markers.iter().all(|m| m.step_index.is_some()));

    // Rational equation with excluded pole renders an open domain-exclusion marker.
    let rat_resp = ffi_solve(&solve_req(
        "{frac({x^2 - 1},{x - 1}) = 2}",
        None,
        LocaleDto::En,
    ));
    assert!(rat_resp.ok && rat_resp.verified);
    let rat_plot = rat_resp.plot.as_ref().expect("missing rational eq plot");
    assert!(
        rat_plot
            .markers
            .iter()
            .any(|m| m.open && m.step_index.is_some()),
        "excluded domain pole must render as step-linked open marker"
    );

    // Parametric equation slider explores root-count changes including degenerate cases.
    let peq_resp = ffi_solve(&solve_req(
        "{a*x^2 - (a + 1)*x + 1 = 0}",
        Some("x"),
        LocaleDto::En,
    ));
    assert!(peq_resp.ok && peq_resp.verified);
    let peq_slider = peq_resp
        .plot
        .as_ref()
        .and_then(|p| p.param_slider.as_ref())
        .expect("missing parametric equation slider");
    assert!(
        peq_slider
            .snapshots
            .iter()
            .any(|s| s.critical && s.param_value_label == "a = 0"),
        "parametric equation slider must include degenerate a = 0 snapshot"
    );
}

#[test]
fn all_v43_families_render_cleanly_in_all_8_locales() {
    type LocaleCase<'a> = (&'a str, Option<&'a str>, Option<Vec<String>>);
    let inputs: &[LocaleCase<'_>] = &[
        ("{log({x}, {x + 2}) > 2}", None, None),
        ("{ln({x - 1}) + ln({x - 3}) <= ln({3})}", None, None),
        ("{root2({x + 6}) - root2({x + 1}) > 1}", None, None),
        ("{cos({2*x}) + sin({x}) > 0}", None, None),
        ("{root2({x + root2({x + 2})}) = 2}", None, None),
        ("{a*x^2 - (a + 1)*x + 1 <= 0}", Some("x"), None),
        (
            "system({x*y = 6}, {y*z = 12}, {z*x = 8})",
            None,
            Some(vec!["x".to_owned(), "y".to_owned(), "z".to_owned()]),
        ),
        (
            "{x^6 - 4*x^5 - 6*x^4 + 28*x^3 - 6*x^2 - 4*x + 1 = 0}",
            None,
            None,
        ),
        ("{mod({3^2025},{13})}", None, None),
    ];
    for &(proto, var, ref vars) in inputs {
        for locale in ALL_LOCALES {
            let mut req = solve_req(proto, var, locale);
            req.system_vars = vars.clone();
            let resp = ffi_solve(&req);
            assert!(resp.ok && resp.verified, "{proto} failed in {locale:?}");
            assert!(
                !resp.answer.trim().is_empty(),
                "empty answer for {proto} in {locale:?}"
            );
            assert!(
                resp.steps
                    .iter()
                    .all(|s| !s.text.trim().is_empty() && !s.text.contains(&s.rule_id)),
                "blank or raw-key step text for {proto} in {locale:?}"
            );
        }
    }
}
