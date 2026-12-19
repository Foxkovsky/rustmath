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
