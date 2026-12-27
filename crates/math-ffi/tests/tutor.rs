use math_ffi::{
    ErrorCodeDto, LocaleDto, PlotMarkerKindDto, SolveRequest, SolveResponse, TextSpanDto,
    ffi_solve, ffi_solve_json,
};

fn lesson(input: &str) -> SolveResponse {
    ffi_solve(&SolveRequest {
        latex: Some(input.into()),
        ..Default::default()
    })
}

#[test]
fn json_lesson_covers_every_application_locale() -> serde_json::Result<()> {
    use LocaleDto::*;
    let mut names = std::collections::BTreeSet::new();
    for locale in [En, Ru, Fr, De, Es, Ar, Zh, Pt] {
        let req = SolveRequest {
            latex: Some(r"3 \cdot x+1=7".into()),
            locale,
            ..Default::default()
        };
        let json = serde_json::to_string(&req)?;
        let result: SolveResponse = serde_json::from_str(&ffi_solve_json(&json))?;
        assert!(
            result.ok && result.verified && result.verify.passed,
            "{:?}",
            result.error
        );
        assert!(names.insert(result.method_label.clone()));
        assert_eq!(result.input_kind.as_deref(), Some("latex"));
        assert_eq!(result.confidence, "certified");
        assert_eq!(result.steps.len(), 3);
        assert_eq!(result.verified_step_count, 3);
        assert_eq!(result.answer, "x = 2");
        assert_eq!(result.domain, "x ∈ ℝ");
        let mut current = &result.problem;
        for (i, s) in result.steps.iter().enumerate() {
            assert_eq!(usize::try_from(s.index), Ok(i));
            assert_eq!(&s.before, current);
            assert!(s.before_display.is_some() && s.after_display.is_some());
            assert!(s.verified && s.confidence == "certified");
            assert!(
                s.why
                    .as_ref()
                    .is_some_and(|why| !why.explanation.is_empty())
            );
            assert!(!s.text.contains("{value}"));
            if s.kind == "transform" {
                assert!(
                    s.title_spans
                        .iter()
                        .any(|span| matches!(span, TextSpanDto::Math { .. }))
                );
            } else {
                assert_eq!(s.kind, "conclusion");
                assert_eq!(s.summary_spans, result.answer_spans);
            }
            current = &s.after;
        }
        let preview = ffi_solve(&SolveRequest {
            preview_only: true,
            ..req
        });
        assert_eq!(preview.answer_spans, result.answer_spans);
        assert!(preview.is_preview && preview.steps.is_empty() && preview.plot.is_none());
        assert_eq!(preview.verify.step_count, 0);
        assert!(preview.verified && preview.verify.passed);
    }
    Ok(())
}

#[test]
fn plot_samples_share_one_rounded_intersection() -> Result<(), &'static str> {
    let lesson = lesson("3x=1");
    assert_eq!(lesson.answer, "x = 1/3");
    let g = lesson.plot.ok_or("no graph")?;
    let m = g.markers.first().ok_or("no marker")?;
    assert_eq!(m.kind, PlotMarkerKindDto::Intersection);
    assert_eq!(m.label, lesson.answer);
    assert_eq!((m.x_micros, m.y_micros), (333_333, 1_000_000));
    assert_eq!(g.segments.len(), 2);
    for line in g.segments {
        let p = line.points.get(1).ok_or("missing shared vertex")?;
        assert_eq!((p.x_micros, p.y_micros), (m.x_micros, m.y_micros));
    }
    Ok(())
}

#[test]
fn derived_and_degenerate_cases() -> Result<(), &'static str> {
    for (input, answer, count) in [
        ("-(x-2)=3", "x = −1", 2),
        ("x=x", "x ∈ ℝ", 1),
        ("5t+1=5t+2", "∅", 2),
        ("z=4", "z = 4", 2),
        (r"\frac{x+1}{2}=\frac{3}{4}", "x = 1/2", 2),
        (r"\frac{x}{\frac{2}{3}}=6", "x = 4", 2),
        ("0.5x=1", "x = 2", 2),
        ("2(x-3)=8", "x = 7", 2),
        (r"2 \cdot -x=6", "x = −3", 2),
    ] {
        let r = lesson(input);
        assert!(r.verified, "{input}: {:?}", r.error);
        assert_eq!(r.answer, answer, "{input}");
        assert_eq!(r.steps.last().map(|s| s.kind.as_str()), Some("conclusion"));
        let plot = r.plot.ok_or("missing normal-range graph")?;
        assert_eq!(plot.segments.len(), count);
        assert_eq!(plot.markers.is_empty(), matches!(answer, "∅" | "x ∈ ℝ"));
    }
    Ok(())
}

#[test]
fn collapse_or_overflow_skips_only_the_plot() {
    for input in ["x=x+0.0000004", "x=900000000000000"] {
        let r = lesson(input);
        assert!(r.verified, "{:?}", r.error);
        assert!(r.plot.is_none());
    }
}

#[test]
fn only_structural_mismatches_permit_legacy_routing() -> Result<(), &'static str> {
    for input in ["x^2=1", r"\frac{1}{x}=2", r"\frac{x}{x}=1", "1=2", "x+y=2"] {
        let r = lesson(input);
        assert!(!r.verified);
        let e = r.error.ok_or("accepted unsupported family")?;
        assert_eq!(e.code, ErrorCodeDto::OutOfScope);
        assert_eq!(e.detail, "tutor_not_applicable");
    }
    for r in [
        lesson("x=+"),
        ffi_solve(&SolveRequest {
            latex: Some("x=2".into()),
            protocol_input: "{x=5}".into(),
            ..Default::default()
        }),
        ffi_solve(&SolveRequest {
            latex: Some("x=2".into()),
            allow_complex: true,
            ..Default::default()
        }),
    ] {
        assert!(!r.ok && !r.verified);
        assert_ne!(
            r.error.ok_or("missing diagnostic")?.detail,
            "tutor_not_applicable"
        );
    }
    Ok(())
}
