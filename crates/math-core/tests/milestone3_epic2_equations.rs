//! Exact preimages of real power substitutions.
#![allow(clippy::unwrap_used)]
use math_core::ast::{Answer, Completeness, Expr, Opts, Solution};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

fn checked(text: &str) -> Solution {
    let e = to_expr_for_solve(&parse_protocol(text).unwrap()).unwrap();
    let s = solve(&e, &Opts::new()).unwrap();
    assert!(verify(&s).passed());
    s
}

#[test]
fn quadratic_in_power_checks_all_preimages() -> Result<(), &'static str> {
    for (text, n, pos, neg) in [("{x^12=21+4x^6}", 6, 7, 7), ("{2x^5=15-x^10}", 5, 3, 5)] {
        let mut s = checked(text);
        let Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        } = &mut s.answer
        else {
            return Err("expected complete roots");
        };
        assert_eq!(roots.len(), 2);
        let value = |a| Expr::root(Expr::int(n), Expr::int(a));
        assert!(roots.iter().any(|r| r.expr == value(pos)));
        let negative = Expr::mul(vec![Expr::int(-1), value(neg)]);
        assert!(roots.iter().any(|r| r.expr == negative));
        roots.retain(|r| r.expr != negative);
        assert!(!verify(&s).passed());
    }
    Ok(())
}

#[test]
fn common_radicals_preserve_poles_and_inverse_powers() {
    for (text, count) in [
        ("{root({4},{x})-3 root({6},{x})-4=0}", 1),
        ("{4 root({4},{x^3})-x root2({x})=3}", 2),
        (
            "{frac({x root({3},{x})-1},{root({3},{x^2})-1})-frac({root({3},{x^2})-1},{root({3},{x})+1})=4}",
            1,
        ),
    ] {
        let mut s = checked(text);
        assert!(
            matches!(&s.answer, Answer::RootSet{ roots, completeness: Completeness::Complete } if roots.len()==count)
        );
        if let Answer::RootSet { roots, .. } = &mut s.answer {
            if text.contains("frac") {
                assert_eq!(roots[0].expr, Expr::int(8));
            }
            roots[0].expr = Expr::int(-1);
        }
        assert!(!verify(&s).passed());
    }
}

#[test]
fn absolute_identities_check_endpoints_and_poles() {
    for (text, count) in [
        ("{abs({x^2-8x+12})=x^2-8x+12}", 2),
        ("{abs({frac({x^3},{x^2-1})})=frac({x^3},{1-x^2})}", 2),
        (
            "{frac({abs({x^2-10x+16})},{abs({x^2-10x+24})})=frac({x^2-10x+16},{x^2-10x+24})}",
            3,
        ),
    ] {
        let mut s = checked(text);
        assert!(matches!(&s.answer,Answer::IntervalSet{intervals,..} if intervals.len()==count));
        if let Answer::IntervalSet { intervals, .. } = &mut s.answer {
            intervals.pop();
        }
        assert!(!verify(&s).passed());
    }
}

#[test]
fn mixed_equations_require_complete_exact_roots() {
    for (text, expected) in [
        ("{x^2*2^x+8=2x^2+2^(x+2)}", vec![-2, 1, 2]),
        ("{x+log10({1+4^x})=log10({50})}", vec![1]),
        ("{x+log10({1+3^x})=log10({1000})}", vec![2]),
    ] {
        let mut s = checked(text);
        assert!(
            matches!(&s.answer,Answer::RootSet{roots,completeness:Completeness::Complete} if roots.len()==expected.len() &&
            expected.iter().all(|&n| roots.iter().any(|r| r.expr==Expr::int(n))))
        );
        if let Answer::RootSet { roots, .. } = &mut s.answer {
            roots[0].expr = Expr::int(0);
        }
        assert!(!verify(&s).passed());
    }
}

#[test]
fn variable_bases_reverse_order_and_exclude_poles() {
    for (text, count) in [
        ("{log({x-1},{x-3})<2}", 2),
        ("{log({x+1},{2})>log({16},{x+1})}", 2),
        ("{log({2^x-1},{0.5})>x-1}", 1),
        ("{0.7^(log10({x^2-8x+8}))>=1}", 2),
        ("{x^(-3x-8)>x^7}", 1),
    ] {
        let mut s = checked(text);
        assert!(
            matches!(&s.answer,Answer::IntervalSet{intervals,..} if intervals.len()==count),
            "{text}"
        );
        let mut forged = s.clone();
        if let Answer::IntervalSet { intervals, .. } = &mut forged.answer {
            use math_core::ast::{Bound, Interval};
            intervals[0] =
                Interval::new(Bound::closed(Expr::int(0)), Bound::closed(Expr::int(1))).unwrap();
        }
        assert!(!verify(&forged).passed(), "{text}");
        s.domain.constraints.clear();
        assert!(!verify(&s).passed(), "{text}");
    }
}

#[test]
fn nested_absolute_has_seven_preimages() {
    let mut s = checked("{abs({x^2-3 abs({x})+1})=1}");
    assert!(
        matches!(&s.answer, Answer::RootSet{roots,..} if roots.len()==7 &&
        (-3..=3).all(|n|roots.iter().any(|r|r.expr==Expr::int(n))))
    );
    if let Answer::RootSet { roots, .. } = &mut s.answer {
        roots.retain(|r| r.expr != Expr::int(0));
    }
    assert!(!verify(&s).passed());
}

#[test]
fn isolated_real_root_checks_parity() {
    for (text, expected) in [
        ("{2 root({6},{5x+2})-1=0}", Expr::rat(-127, 320)),
        ("{x^(frac({1},{3}))=2}", Expr::int(8)),
        ("{x^(frac({1},{3}))=-2}", Expr::int(-8)),
    ] {
        let s = checked(text);
        assert!(
            matches!(&s.answer, Answer::RootSet {roots,..} if roots.len()==1 && roots[0].expr==expected)
        );
    }
    let e = to_expr_for_solve(&parse_protocol("{root({6},{x})=-2}").unwrap()).unwrap();
    assert!(!matches!(solve(&e, &Opts::new()), Ok(s) if matches!(s.answer, Answer::RootSet{..})));
}
