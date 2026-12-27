use math_kernel::op;

/// Each pair denotes a reversible mapping. Variants remain distinct symbols.
pub(super) const GREEK: &[(&str, &str)] = &[
    (r"\alpha", "α"),
    (r"\beta", "β"),
    (r"\gamma", "γ"),
    (r"\delta", "δ"),
    (r"\epsilon", "ϵ"),
    (r"\varepsilon", "ε"),
    (r"\zeta", "ζ"),
    (r"\eta", "η"),
    (r"\theta", "θ"),
    (r"\vartheta", "ϑ"),
    (r"\iota", "ι"),
    (r"\kappa", "κ"),
    (r"\lambda", "λ"),
    (r"\mu", "μ"),
    (r"\nu", "ν"),
    (r"\xi", "ξ"),
    (r"\rho", "ρ"),
    (r"\sigma", "σ"),
    (r"\tau", "τ"),
    (r"\upsilon", "υ"),
    (r"\phi", "ϕ"),
    (r"\varphi", "φ"),
    (r"\chi", "χ"),
    (r"\psi", "ψ"),
    (r"\omega", "ω"),
    (r"\Gamma", "Γ"),
    (r"\Delta", "Δ"),
    (r"\Theta", "Θ"),
    (r"\Lambda", "Λ"),
    (r"\Xi", "Ξ"),
    (r"\Pi", "Π"),
    (r"\Sigma", "Σ"),
    (r"\Upsilon", "Υ"),
    (r"\Phi", "Φ"),
    (r"\Psi", "Ψ"),
    (r"\Omega", "Ω"),
];

pub(super) fn letter(s: &str) -> Option<&str> {
    if s.len() == 1 && s.as_bytes()[0].is_ascii_alphabetic() {
        return Some(s);
    }
    GREEK
        .iter()
        .find(|(cmd, c)| *cmd == s || *c == s)
        .map(|p| p.1)
}

pub(super) const FUNCTIONS: &[(&str, &str)] = &[
    (r"\sin", op::SIN),
    (r"\cos", op::COS),
    (r"\tan", op::TAN),
    (r"\cot", "Cot"),
    (r"\sec", "Sec"),
    (r"\csc", "Csc"),
    (r"\arcsin", "ArcSin"),
    (r"\arccos", "ArcCos"),
    (r"\arctan", "ArcTan"),
    (r"\sinh", "Sinh"),
    (r"\cosh", "Cosh"),
    (r"\tanh", "Tanh"),
    (r"\ln", op::LN),
    (r"\exp", op::EXP),
    (r"\log", op::LOG),
    (r"\lg", "Log10"),
    (r"\min", "Min"),
    (r"\max", "Max"),
    (r"\gcd", "GCD"),
    (r"\deg", "Degree"),
];

pub(super) const NAMED: &[(&str, &str)] = &[
    ("list", op::LIST),
    ("map", op::MAP),
    ("Root", op::ALGEBRAIC_ROOT),
    ("let", op::LET),
    ("require", op::REQUIRE),
    ("replace", op::REPLACE),
    ("rule", "Rule"),
    ("if", "If"),
    ("dict", "Dictionary"),
    ("get", "Get"),
    ("compose", "Compose"),
    ("diff", "Differentiate"),
    ("simplify", "Simplify"),
    ("expand", "Expand"),
    ("factor", "Factor"),
    ("lcm", "LCM"),
    ("gcd", "GCD"),
    ("max", "Max"),
    ("min", "Min"),
    ("det", "Det"),
    ("abs", op::ABS),
    ("sum", "Sum"),
    ("product", "Product"),
    ("mod", "Mod"),
];

pub(super) fn function(s: &str) -> Option<&'static str> {
    FUNCTIONS.iter().find(|p| p.0 == s).map(|p| p.1)
}

pub(super) fn constant(s: &str) -> Option<&'static str> {
    match s {
        r"\pi" | "π" => Some(op::PI),
        r"\infty" => Some(op::INFINITY),
        _ => None,
    }
}
