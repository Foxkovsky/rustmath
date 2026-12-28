//! Handwritten radical claims and covers, with no producer dependency.
use super::*;

#[test]
fn the_two_branches_and_their_common_zero_have_different_truth() -> Result {
    // 1 / (sqrt(x²) - x) is positive only where the chosen branch
    // permits division. Its formal conjugate vanishes there.
    let q = query(
        Goal::Solve,
        vec![program(vec![
            x(),
            n("2"),
            apply(Op::Power, &[0, 1]),
            apply(Op::Sqrt, &[2]),
            apply(Op::Subtract, &[3, 0]),
            n("1"),
            apply(Op::Divide, &[5, 4]),
            n("0"),
            apply(Op::Greater, &[6, 7]),
        ])],
    );
    let w = witness(&["0", "1"], &["0"]);
    use State::{True, Undefined};
    assert_eq!(signs(&run(&q, &w)?), [True, Undefined, Undefined]);
    assert!(run(&q, &witness(&["1"], &[])).is_err());
    Ok(())
}

#[test]
fn equal_squares_do_not_identify_branches_with_different_denominators() -> Result {
    // |1/x| and sqrt(1) use the same formal square for their
    // numerators. The first numerator must be negative on x<0.
    let q = query(
        Goal::Solve,
        vec![program(vec![
            x(),
            n("1"),
            apply(Op::Divide, &[1, 0]),
            apply(Op::Abs, &[2]),
            apply(Op::Sqrt, &[1]),
            apply(Op::Multiply, &[3, 4]),
            n("1"),
            apply(Op::Equal, &[5, 6]),
        ])],
    );
    let w = witness(&["0", "-1", "0", "1"], &["-1", "0", "1"]);
    use State::{False, True, Undefined};
    assert_eq!(
        signs(&run(&q, &w)?),
        [False, True, False, Undefined, False, True, False]
    );
    for cut in [
        witness(&["0", "-1", "1"], &["0", "1"]),
        witness(&["0", "1", "1"], &["-1", "0"]),
    ] {
        assert!(run(&q, &cut).is_err());
    }
    Ok(())
}

#[test]
fn nested_squaring_preserves_the_original_branch_on_each_cell() -> Result {
    // sqrt(2 + sqrt(x)) > sqrt(x) has the spurious squared root 1.
    let q = query(
        Goal::Solve,
        vec![program(vec![
            x(),
            apply(Op::Sqrt, &[0]),
            n("2"),
            apply(Op::Add, &[2, 1]),
            apply(Op::Sqrt, &[3]),
            apply(Op::Subtract, &[4, 1]),
            n("0"),
            apply(Op::Greater, &[5, 6]),
        ])],
    );
    // x (x-1) (x-2) (x-4)
    let w = witness(&["0", "-8", "14", "-7", "1"], &["0", "1", "2", "4"]);
    use State::{False, True, Undefined};
    assert_eq!(
        signs(&run(&q, &w)?),
        [Undefined, True, True, True, True, True, True, False, False]
    );
    assert!(run(&q, &witness(&["0", "2", "-3", "1"], &["0", "1", "2"])).is_err());
    Ok(())
}
