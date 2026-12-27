//! The text protocol and the editor AST must agree on a trailing real quantifier.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
use math_core::ast::to_core_node;
use math_core::{
    Answer, Bound, Confidence, Expr, Interval, Opts, SymbolId, parse_protocol, solve,
    to_expr_for_solve, verify,
};

const TRIG: &str = "{function({eval_where},{forall x},{abs({3 (sin({x}))^2+2a sin({x}) cos({x})+(cos({x}))^2+a})<=3})}";
const DERIV: &str = "{system({=({f*(x)},{(c-12) x^3+3(c-12) x^2+6x+7})},{>=({derivation_diff({x},{(c-12) x^3+3(c-12) x^2+6x+7})},{0})},{function({set_in},{forall x},{function({set_R},{0})})})}";

fn read(proto: &str) -> Expr {
    to_expr_for_solve(&parse_protocol(proto).unwrap()).unwrap()
}

fn projected(input: &str, var: &str, lower: Expr, upper: Expr) {
    let e = read(input);
    let s = solve(&e, &Opts::new()).unwrap();
    assert!(verify(&s).passed());
    assert_eq!(Confidence::Proved, s.confidence);
    let mut faked = s.clone();
    let expected = Answer::IntervalSet {
        var: SymbolId::new(var),
        intervals: vec![Interval::new(Bound::closed(lower), Bound::closed(upper.clone())).unwrap()],
    };
    assert_eq!(s.answer, expected);
    faked.answer = Answer::IntervalSet {
        var: SymbolId::new(var),
        intervals: vec![Interval::point(upper)],
    };
    assert!(!verify(&faked).passed());
}

#[test]
fn the_quantifier_in_a_postfix_evaluation_binds_only_its_variable() {
    let typed = read("{function({forall_rel},{t},{t^2>=a})}");
    let postfix = read("{function({eval_where},{forall t},{t^2>=a})}");
    assert_eq!(typed, postfix);
    assert_eq!(postfix, to_expr_for_solve(&to_core_node(&postfix)).unwrap());
    assert_eq!(
        solve(&typed, &Opts::new()).unwrap().answer,
        solve(&postfix, &Opts::new()).unwrap().answer
    );
}

#[test]
fn a_double_angle_bound_is_identical_in_the_two_input_forms() {
    projected(TRIG, "a", Expr::rat(-12, 5), Expr::int(0));
    let typed = TRIG.replace("{eval_where},{forall x}", "{forall_rel},{x}");
    assert_eq!(read(TRIG), read(&typed));
}

#[test]
fn a_universal_derivative_constraint_keeps_the_correct_free_parameter() {
    projected(DERIV, "c", Expr::int(12), Expr::int(14));
}

#[test]
fn a_product_of_seven_symbols_is_never_a_quantifier() {
    for task in [DERIV, TRIG] {
        let product = read(&task.replace("forall x", "f*o*r*a*l*l*x"));
        assert_ne!(product, read(task));
        assert!(solve(&product, &Opts::new()).is_err());
    }
    assert_eq!(read("{forall x}"), read("{f*o*r*a*l*l*x}"));
    assert_eq!(read("{xy}"), read("{x*y}"));
    assert_ne!(
        read("{function({eval_where},{forall x+y},{x>=a})}"),
        read("{function({forall_rel},{x},{x>=a})}")
    );
}
