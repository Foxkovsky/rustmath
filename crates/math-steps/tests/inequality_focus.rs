//! Distinguish the zero of the absolute-value argument from the solution endpoints.
mod common;

use common::{render, walkthrough};
use math_steps::Locale;

#[test]
fn absolute_value_shows_the_double_bound_and_the_inner_zero() {
    for (input, relation, residual) in [
        (
            "{abs({2x+1})<=5}",
            "Le(Le(Neg(5),2*x+1),5)",
            "Eq(f(x),|2*x+1|+Neg(5))",
        ),
        (
            "{5>abs({2x+1})}",
            "Lt(Lt(Neg(5),2*x+1),5)",
            "Eq(f(x),Neg(|2*x+1|)+5)",
        ),
    ] {
        let result = render(input, Locale::Fr);
        let text = walkthrough(&result);
        assert!(result.verified && text.contains(relation), "{text}");
        assert!(text.contains("Eq(2*x+1,0)"), "{text}");
        assert!(text.contains("Eq(x,Neg(1/2))"), "{text}");
        assert!(text.contains(residual), "{text}");
        assert_eq!(result.steps[0].why_id.as_deref(), Some("ineq_abs_split"));
    }
}

#[test]
fn outside_a_positive_radius_uses_two_rays() {
    let result = render("{abs({1-2x})>=3}", Locale::De);
    let text = walkthrough(&result);
    assert!(
        text.contains(" ∨ ") && text.contains("Le(") && text.contains("Ge("),
        "{text}"
    );
}
