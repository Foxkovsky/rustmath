//! Well-known system symbols. The open graph also accepts other heads.

pub const ADD: &str = "Add";
pub const SUB: &str = "Subtract";
pub const NEG: &str = "Negate";
pub const MUL: &str = "Multiply";
pub const DIV: &str = "Divide";
pub const POW: &str = "Power";
pub const ROOT: &str = "Root";
pub const ALGEBRAIC_ROOT: &str = "AlgebraicRoot";
pub const SQRT: &str = "Sqrt";
pub const ABS: &str = "Abs";
pub const EQ: &str = "Equal";
pub const NE: &str = "NotEqual";
pub const LT: &str = "Less";
pub const LE: &str = "LessEqual";
pub const GT: &str = "Greater";
pub const GE: &str = "GreaterEqual";
pub const AND: &str = "And";
pub const OR: &str = "Or";
pub const NOT: &str = "Not";
pub const IMPLIES: &str = "Implies";
pub const IFF: &str = "Equivalent";
pub const IN: &str = "Element";
pub const LIST: &str = "List";
pub const SET: &str = "Set";
pub const MATRIX: &str = "Matrix";
pub const PI: &str = "Pi";
pub const E: &str = "ExponentialE";
pub const LOG: &str = "Log";
pub const LN: &str = "Ln";
pub const SIN: &str = "Sin";
pub const COS: &str = "Cos";
pub const TAN: &str = "Tan";
pub const EXP: &str = "Exp";
pub const FACTORIAL: &str = "Factorial";
pub const LAMBDA: &str = "Lambda";
pub const REPLACE: &str = "Replace";
pub const PATTERN: &str = "Pattern";
pub const LET: &str = "Let";
/// Keep a value only where all strict scalar arguments are defined.
pub const REQUIRE: &str = "Require";
pub const MAP: &str = "Map";
pub const REALS: &str = "Reals";
pub const INTEGERS: &str = "Integers";
pub const RATIONALS: &str = "Rationals";
pub const INFINITY: &str = "Infinity";

pub fn is_relation(op: &str) -> bool {
    matches!(op, EQ | NE | LT | LE | GT | GE | IN)
}
