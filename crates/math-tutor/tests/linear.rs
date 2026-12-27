use math_tutor::{Answer, Lesson, Move, Presentation, linear};
use rustmath::{Budget, Error, Limits, Rational as Q, Resource, Result, Status};

fn teach(text: &str) -> Result<Lesson> {
    linear(text, Presentation::Full, &mut Budget::new(Limits::MOBILE))?
        .ok_or(Error::Invalid("expected a linear equation"))
}

#[test]
fn show_real_operations_and_no_identity_steps() -> Result<()> {
    for (input, outputs) in [
        ("x=2", vec![]),
        ("2=x", vec!["x = 2"]),
        ("-x=7", vec!["x = -7"]),
        ("x+1=0", vec!["x = -1"]),
        ("x=x", vec!["0 = 0"]),
        ("x=x+1", vec!["0 = 1"]),
        ("0x=0", vec!["0 = 0"]),
        (
            "5x+1=2x+7",
            vec![r"3 \cdot x + 1 = 7", r"3 \cdot x = 6", "x = 2"],
        ),
        (r"\frac{-x}{2}=1", vec!["x = -2"]),
        (
            r"2(x+3)=10",
            vec![r"2 \cdot x + 6 = 10", r"2 \cdot x = 4", "x = 2"],
        ),
        (r"-(x-1)=0", vec!["-x + 1 = 0", "-x = -1", "x = 1"]),
        (
            r"\frac{x+1}{2}=2",
            vec![
                r"\frac{1}{2} \cdot x + \frac{1}{2} = 2",
                r"\frac{1}{2} \cdot x = \frac{3}{2}",
                "x = 3",
            ],
        ),
    ] {
        let lesson = teach(input)?;
        let mut current = lesson.source();
        let mut shown = Vec::new();
        for step in lesson.steps() {
            assert_eq!(step.before(), current);
            assert!(step.proof().accepted());
            assert_ne!(step.before(), step.after());
            current = step.after();
            shown.push(current);
        }
        assert_eq!(shown, outputs, "{input}");
        if let Answer::Unique { equation, .. } = lesson.answer() {
            assert_eq!(equation, current)
        }
    }
    Ok(())
}

#[test]
fn operand_is_available_separately_for_localized_instructions() -> Result<()> {
    let lesson = teach("5x+1=2x+7")?;
    let actions = lesson
        .steps()
        .iter()
        .map(|s| s.action().clone())
        .collect::<Vec<_>>();
    assert_eq!(
        actions,
        vec![
            Move::Add {
                term: r"-(2 \cdot x)".into()
            },
            Move::Add { term: "-1".into() },
            Move::Divide {
                divisor: "3".into()
            },
        ]
    );
    Ok(())
}

#[test]
fn all_and_empty_are_certified_without_a_spurious_graph_marker() -> Result<()> {
    for (input, all) in [
        ("x=x", true),
        ("x=x+1", false),
        ("0x=0", true),
        ("3-2x=-2x+3", true),
        ("2x-1=2x+1", false),
        ("0x=1", false),
    ] {
        let lesson = teach(input)?;
        assert_eq!(
            lesson.answer(),
            if all {
                &Answer::AllReals
            } else {
                &Answer::Empty
            }
        );
        let graph = lesson.graph().ok_or(Error::Invalid("graph"))?;
        assert!(graph.intersection.is_none());
        assert_eq!(graph.left == graph.right, all);
        assert!(graph.vertical.0 < graph.vertical.1);
        assert_eq!(lesson.endpoint().conclusion().status, Status::Certified);
    }
    Ok(())
}

#[test]
fn coefficient_grid_checks_root_equation_and_both_plotted_operands() -> Result<()> {
    let mut count = 0;
    for a in -2..=2 {
        for c in -2..=2 {
            for y in [-7, 0, 9] {
                for d in [-5, 0, 4] {
                    check(a, y, c, d)?;
                    count += 1;
                }
            }
        }
    }
    assert_eq!(count, 225);
    Ok(())
}

fn check(a: i64, y: i64, c: i64, d: i64) -> Result<()> {
    let source = format!(r"\frac{{{a}x+({y})}}{{2}}=\frac{{{c}x+({d})}}{{3}}");
    let lesson = teach(&source)?;
    let mut b = Budget::new(Limits::MOBILE);
    let quick = linear(&source, Presentation::Preview, &mut b)?.ok_or(Error::Invalid("preview"))?;
    assert_eq!(quick.answer(), lesson.answer(), "{source}");
    assert!(quick.graph().is_none() && quick.steps().is_empty());
    assert_eq!(quick.endpoint(), lesson.endpoint());
    let graph = lesson.graph().ok_or(Error::Invalid("graph"))?;
    for (line, m, k, scale) in [(&graph.left, a, y, 2), (&graph.right, c, d, 3)] {
        for p in line {
            let at = p.x.mul(&Q::from(m), &mut b)?.add(&Q::from(k), &mut b)?;
            assert_eq!(at, p.y.mul(&Q::from(scale), &mut b)?);
            assert!(graph.vertical.0 < p.y && p.y < graph.vertical.1);
        }
    }
    let slope = 3 * a - 2 * c;
    let rhs = 2 * d - 3 * y;
    if slope == 0 {
        assert_eq!(
            lesson.answer(),
            if rhs == 0 {
                &Answer::AllReals
            } else {
                &Answer::Empty
            }
        );
        assert!(graph.intersection.is_none());
    } else {
        let Answer::Unique { root, .. } = lesson.answer() else {
            return Err(Error::Invalid("single root"));
        };
        assert_eq!(root, &Q::ratio(rhs, slope)?, "{source}");
        let at = graph
            .intersection
            .as_ref()
            .ok_or(Error::Invalid("missing intersection"))?;
        assert_eq!(&at.x, root);
        assert!(graph.horizontal.0 < *root && *root < graph.horizontal.1);
        assert!(graph.left.contains(at) && graph.right.contains(at));
    }
    Ok(())
}

#[test]
fn no_fallback_on_interruption_and_no_cancellation_of_poles() -> Result<()> {
    for other in ["x+y=1", r"\frac{x^2}{x}=2", "x^2=1", "x^0=1", "1=2", "x<2"] {
        assert!(linear(other, Presentation::Full, &mut Budget::new(Limits::MOBILE))?.is_none());
    }
    let mut b = Budget::new(Limits::MOBILE);
    b.cancellation().cancel();
    assert!(matches!(
        linear("x=2", Presentation::Full, &mut b),
        Err(Error::Resource(Resource::Cancelled))
    ));
    Ok(())
}

#[test]
fn collecting_terms_proves_both_sides_separately() -> Result<()> {
    let lesson = teach("2(x+3)=10")?;
    let first = &lesson.steps()[0];
    assert_eq!(first.action(), &Move::Simplify);
    let facts = first
        .proof()
        .obligations()
        .iter()
        .map(|o| o.kind)
        .collect::<Vec<_>>();
    assert_eq!(facts, ["left_side", "right_side"]);
    Ok(())
}
