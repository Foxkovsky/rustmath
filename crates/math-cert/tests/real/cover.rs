//! Handwritten disjoint covers. Each step fixes its incoming coordinate
//! before introducing a fresh parameter on a vertical component.
use super::{
    Binding, CertError, Certificate, Claim, Decision, Goal, Limits, Op, Outcome, Result, Task,
    Witness, apply, n, program, proof, section, var, witness, x,
};
use math_cert::real::{
    Point,
    bounds::{Claim as Range, Limit},
    section::{Branch, Choice, Report, Summary},
};

fn linear(row: usize) -> Binding {
    Binding::Linear {
        column: row + 1,
        rows: vec![row],
    }
}

fn branch(parent: usize, binding: usize, value: &str, witness: Witness) -> Branch {
    Branch {
        parent,
        binding,
        choice: Choice::Fiber {
            value: value.into(),
        },
        block: None,
        splits: vec![],
        witness,
        claim: Claim::Real {
            decision: Decision::Established,
        },
    }
}

fn replay(c: &Certificate) -> Result<Report> {
    section::verify(&c.request, c, Limits::default())
}

// xy=0, (x+y-1)z=0. Both coordinate axes have a separate free line at
// coordinate 1. Two children of different parents have the same local key.
fn nested() -> Certificate {
    let mut c = proof(
        &["x", "y", "z"],
        program(vec![
            x(),
            var("y"),
            var("z"),
            n("0"),
            n("1"),
            apply(Op::Multiply, &[0, 1]),
            apply(Op::Equal, &[5, 3]),
            apply(Op::Add, &[0, 1]),
            apply(Op::Subtract, &[7, 4]),
            apply(Op::Multiply, &[8, 2]),
            apply(Op::Equal, &[9, 3]),
            apply(Op::System, &[6, 10]),
        ]),
        vec![linear(0), linear(1)],
        witness(&["0", "-1", "1"], &["0", "1"]),
    );
    c.branches = vec![
        branch(0, 0, "0", witness(&["-1", "1"], &["1"])),
        branch(0, 1, "1", witness(&["1"], &[])),
        branch(1, 1, "1", witness(&["1"], &[])),
    ];
    c
}

#[test]
fn nested_branches_restore_distinct_prefixes_and_masks() -> Result {
    let r = replay(&nested())?;
    let [base, y, z0, z1] = r.charts.as_slice() else {
        return Err(CertError::IncompleteCasePartition);
    };
    assert_eq!(base.domain, [true, false, true, false, true]);
    assert_eq!(y.domain, [true, false, true]);
    assert_eq!(z0.domain, [true]);
    assert_eq!(z1.domain, [true]);
    assert_eq!(
        [base.coordinate, y.coordinate, z0.coordinate, z1.coordinate],
        [Some(0), Some(1), Some(2), Some(2)]
    );
    for (chart, x, y) in [(z0, "1", "0"), (z1, "0", "1")] {
        let v = chart.graph.as_ref().ok_or(CertError::RouteMismatch)?;
        for (f, n) in v.iter().zip([x, y]) {
            assert_eq!(f.numerator.first().map_or("0", String::as_str), n);
            assert_eq!(f.denominator, ["1"]);
        }
    }
    Ok(())
}

#[test]
fn every_continuation_is_consumed_exactly_once() {
    for j in 0..10 {
        let mut c = nested();
        match j {
            0 => {
                c.branches.pop();
            }
            1 => c.branches.swap(1, 2),
            2 => c.branches[2].parent = 0,
            3 => c.branches[0].parent = 1,
            4 => c.branches[0].binding = 1,
            5 => c.branches[0].choice = Choice::Fiber { value: "1".into() },
            6 => {
                c.branches[0].choice = Choice::Fiber {
                    value: "0/2".into(),
                }
            }
            7 => c.branches.push(c.branches[0].clone()),
            8 => c.branches[0].witness = witness(&["1"], &[]),
            _ => {
                c.branches[2].claim = Claim::Real {
                    decision: Decision::InconsistentAssumptions,
                }
            }
        }
        assert!(replay(&c).is_err(), "mutation {j}");
    }
}

#[test]
fn each_chart_shares_the_original_limits() -> Result {
    let c = nested();
    let mut limit = Limits::default();
    let mut spent = 0;
    section::verify_with(&c.request, &c, limit, &mut |w, _| {
        spent += w;
        Ok(())
    })?;
    limit.operations = spent - 1;
    assert!(matches!(
        section::verify(&c.request, &c, limit),
        Err(CertError::BudgetExceeded(_))
    ));
    Ok(())
}

fn lines() -> Certificate {
    let mut c = proof(
        &["x", "y"],
        program(vec![
            x(),
            var("y"),
            apply(Op::Multiply, &[0, 1]),
            apply(Op::Equal, &[2, 0]),
        ]),
        vec![linear(0)],
        witness(&["0", "1"], &["0"]),
    );
    c.branches.push(branch(0, 0, "0", witness(&["1"], &[])));
    c
}

#[test]
fn the_only_counterexample_can_lie_on_a_vertical_component() -> Result {
    let mut c = lines();
    c.request.task = Task::Real { goal: Goal::Strict };
    c.request.inputs = vec![
        program(vec![x(), apply(Op::Divide, &[0, 0])]),
        program(vec![n("1")]),
    ];
    let wrong = Decision::Counterexample { cell: 0 };
    assert_eq!(replay(&c), Err(CertError::ConclusionMismatch));
    c.branches[0].claim = Claim::Real { decision: wrong };
    assert_eq!(
        replay(&c)?.summary,
        Summary::Real {
            decision: wrong,
            chart: 1
        }
    );
    c.request.task = Task::Real { goal: Goal::Common };
    c.branches[0].claim = Claim::Real {
        decision: Decision::NoCommonDomain,
    };
    assert_eq!(
        replay(&c)?.summary,
        Summary::Real {
            decision: Decision::Established,
            chart: 0
        }
    );
    c.request.assumptions = vec![program(vec![x(), n("0"), apply(Op::Equal, &[0, 1])])];
    c.claim = Claim::Real {
        decision: Decision::InconsistentAssumptions,
    };
    assert_eq!(
        replay(&c)?.summary,
        Summary::Real {
            decision: Decision::NoCommonDomain,
            chart: 1
        }
    );
    Ok(())
}

#[test]
fn a_common_infimum_is_attained_only_on_the_second_line() -> Result {
    // At y>=1 the graph y=1, x!=0 has infimum 1. The exceptional line
    // x=0 has the same infimum and contributes its only attaining point.
    let mut c = lines();
    c.request.task = Task::Bounds;
    c.request.assumptions = vec![program(vec![
        var("y"),
        n("1"),
        apply(Op::GreaterEqual, &[0, 1]),
    ])];
    c.request.inputs = vec![program(vec![
        x(),
        var("y"),
        apply(Op::Multiply, &[0, 0]),
        apply(Op::Multiply, &[1, 1]),
        apply(Op::Add, &[2, 3]),
    ])];
    c.witness = witness(&["0", "1", "0", "1"], &["0"]);
    c.branches[0].witness = witness(&["0", "-1", "1"], &["0", "1"]);
    c.claim = Claim::Bounds {
        range: Range::Nonempty {
            infimum: Limit::Finite {
                value: Point::Rational { value: "1".into() },
            },
            supremum: Limit::Unbounded,
        },
    };
    c.branches[0].claim = c.claim.clone();
    let result = replay(&c)?;
    assert_eq!(
        result.summary,
        Summary::Bounds {
            infimum: vec![0, 1],
            supremum: vec![0, 1]
        }
    );
    for (chart, expected) in result.charts.iter().zip([vec![], vec![3]]) {
        let Outcome::Bounds(r) = &chart.outcome else {
            return Err(CertError::RouteMismatch);
        };
        assert_eq!(r.minima, expected);
        assert!(r.maxima.is_empty());
    }
    Ok(())
}

#[path = "block.rs"]
mod block;
