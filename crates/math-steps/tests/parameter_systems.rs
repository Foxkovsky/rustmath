//! A family must show exactly where its free coordinates can vary.
mod common;

use common::{render, spans};
use math_steps::Locale;

const LINE: &str = "{system({frac({1},{x})+frac({1},{y})=1},{frac({a},{x})+frac({a},{y})=b})}";
const SINGLE: &str = "{system({frac({1},{x})+frac({1},{y})=1},{frac({a},{x})+frac({a},{y})=a})}";
const LOCALES: [Locale; 8] = [
    Locale::En,
    Locale::Ru,
    Locale::Fr,
    Locale::De,
    Locale::Es,
    Locale::Ar,
    Locale::Pt,
    Locale::Zh,
];

#[test]
fn the_footer_and_the_family_both_show_the_two_exclusions() {
    for input in [LINE, SINGLE] {
        for locale in LOCALES {
            let result = render(input, locale);
            let footer = spans(&result.answer_spans);
            for (plain, math) in [("y != 0", "Neq(y,0)"), ("y != 1", "Neq(y,1)")] {
                assert!(result.answer.contains(plain), "{}", result.answer);
                assert!(footer.contains(math), "{footer}");
                assert!(
                    result
                        .branches
                        .iter()
                        .any(|b| spans(&b.domain_spans).contains(math)),
                    "{math}"
                );
            }
            if input == SINGLE {
                assert_eq!(result.branches.len(), 1);
                assert!(footer.starts_with("Eq(x,"), "{footer}");
            }
        }
    }
}

#[test]
fn zero_rows_leave_two_free_nonzero_coordinates() {
    let result = render("{system({frac({a},{x})=b},{frac({a},{y})=b})}", Locale::Ru);
    let footer = spans(&result.answer_spans);
    assert!(
        footer.contains("Neq(x,0)") && footer.contains("Neq(y,0)"),
        "{footer}"
    );
}
