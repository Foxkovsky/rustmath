//! Relation duality is shared by all substitutions and guard projections.
#![forbid(unsafe_code)]
use math_core::ast::RelOp;

fn holds(op: RelOp, a: i32, b: i32) -> bool {
    match op {
        RelOp::Lt => a < b,
        RelOp::Le => a <= b,
        RelOp::Gt => a > b,
        RelOp::Ge => a >= b,
        RelOp::Eq => a == b,
        RelOp::Neq => a != b,
        _ => false,
    }
}

#[test]
fn swapping_and_complementing_are_distinct_commuting_involutions() {
    use RelOp::{Eq, Ge, Gt, Le, Lt, Neq};
    for op in [Eq, Neq, Lt, Le, Gt, Ge] {
        assert_eq!(op.converse().converse(), op);
        assert_eq!(op.converse_if(false), op);
        assert_eq!(op.converse_if(true), op.converse());
        assert_eq!(op.complement().complement(), op);
        assert_eq!(op.converse().complement(), op.complement().converse());
        for v in [-1_i32, 0, 1] {
            assert_eq!(op.accepts(v.cmp(&0)), holds(op, v, 0));
            assert_eq!(holds(op.converse(), v, 0), holds(op, 0, v));
            assert_eq!(holds(op.complement(), v, 0), !holds(op, v, 0));
            assert_eq!(holds(op.converse(), -v, 0), holds(op, v, 0));
        }
    }
}
