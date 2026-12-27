//! Deterministic generated expressions and malformed token fragments.

use math_kernel::{
    Budget,
    Interpretation::{Programmable, School},
};
use math_parse::{Diagnostic, latex, parse};

struct Rng(u64);
impl Rng {
    fn choose(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1);
        ((self.0 >> 32) as usize) % n
    }
    fn generate(&mut self, depth: u8) -> String {
        let leaves = [
            "2",
            "x",
            r"\alpha",
            "y_{12}",
            "0.25",
            r"\pi",
            r"\mathit{length}",
        ];
        if depth == 0 || self.choose(6) == 0 {
            return leaves[self.choose(leaves.len())].into();
        }
        let a = self.generate(depth - 1);
        let b = self.generate(depth - 1);
        match self.choose(13) {
            0 => format!("-({a})"),
            1 => format!("({a})^{{{b}}}"),
            2 => format!(r"\frac{{{a}}}{{{b}}}"),
            3 => format!(r"\sqrt{{{a}}}"),
            4 => format!(r"\cos({a})"),
            5 => format!(r"\lvert {a} \rvert"),
            6 => format!(r"\sqrt[{a}]{{{b}}}"),
            7 => format!(r"({a})!"),
            8 => format!(r"\operatorname{{f}}({a},{b})"),
            9 => format!(r"({a})\cdot({b})"),
            10 => format!(r"\log_{{{a}}}({b})"),
            11 => format!("({a})-({b})"),
            _ => format!("({a})+({b})"),
        }
    }
}

fn check(source: &str) -> Result<(), Diagnostic> {
    let mut b = Budget::default();
    let a = parse(source, School, &mut b)?;
    let output = latex(a.expr(), &mut b)?;
    let c = parse(&output, School, &mut b)?;
    assert!(
        a.expr().structural_eq(c.expr(), &mut b)?,
        "{source} => {output}"
    );
    Ok(())
}

#[test]
fn generated_forms_preserve_the_graph() -> Result<(), Diagnostic> {
    let mut rng = Rng(0x543a_63ed_2acf_017c);
    for _ in 0..1024 {
        let source = rng.generate(4);
        check(&source).inspect_err(|_| eprintln!("source {source}"))?;
    }
    Ok(())
}

#[test]
fn malformed_tokens_always_terminate_with_a_located_error_or_a_replayable_expression()
-> Result<(), Diagnostic> {
    let mut rng = Rng(0x62fc_babc_48d5_1210);
    let tokens = [
        "\\", "{", "}", "[", "]", "(", ")", "-", "+", "/", r"\left", r"\right", r"\begin", "α",
        r"\sqrt", r"\frac", r"\le", "x", "0", "2", "_", "^", "!", "%", "=", r"\sin", "|", "$",
        "\0", r"\pi",
    ];
    for _ in 0..4096 {
        let source = (0..1 + rng.choose(23))
            .map(|_| tokens[rng.choose(tokens.len())])
            .collect::<String>();
        let mut b = Budget::default();
        match parse(&source, Programmable, &mut b) {
            Err(e) => assert!(e.span.slice(&source).is_some()),
            Ok(parsed) => {
                let canonical = latex(parsed.expr(), &mut b)?;
                let again = parse(&canonical, Programmable, &mut b)?;
                assert!(
                    again.expr().structural_eq(parsed.expr(), &mut b)?,
                    "{source} => {canonical}"
                );
            }
        }
    }
    Ok(())
}
