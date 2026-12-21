//! Stage 5A regression suite: bare-matrix QR/LU, matrix assignments `A = M` for
//! eigen/rank/decomp, `MatrixRank` on linear systems (including radical/4x4/rectangular),
//! and `VectorOps` scalar triple product `det(M)`.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

use math_core::ast::{Answer, Confidence, Expr, MethodId, Opts, Solution};
use math_core::{parse_protocol, solve, to_expr_for_solve, verify};

fn solve_proto(proto: &str, opts: &Opts) -> Solution {
    let node = parse_protocol(proto).unwrap_or_else(|e| panic!("parse failed on {proto}: {e:?}"));
    let expr = to_expr_for_solve(&node).unwrap_or_else(|e| panic!("ast failed on {proto}: {e:?}"));
    let sol = solve(&expr, opts).unwrap_or_else(|e| panic!("solve failed on {proto}: {e:?}"));
    let report = verify(&sol);
    assert!(report.passed(), "verify failed on {proto}: {report:?}");
    assert_eq!(sol.confidence, Confidence::Proved);
    sol
}

#[test]
fn bare_matrix_qr_decomposition() {
    let qr = Opts::new().with_method(MethodId::MatrixQr);
    // prosk_1357: 4x2
    let s1 = solve_proto(
        "{mat({mat_row({1},{2})},{mat_row({-2},{-3})},{mat_row({2},{2})},{mat_row({-3},{4})})}",
        &qr,
    );
    assert!(matches!(s1.answer, Answer::Expr(Expr::System(_))));
    // prosk_1359: 3x2 rational
    let s2 = solve_proto(
        "{mat({mat_row({frac({2},{3})},{frac({1},{3})})},{mat_row({frac({1},{3})},{frac({2},{3})})},{mat_row({frac({2},{3})},{frac({-2},{3})})})}",
        &qr,
    );
    assert!(matches!(s2.answer, Answer::Expr(Expr::System(_))));
    // prosk_1361: 4x3
    let s3 = solve_proto(
        "{mat({mat_row({1},{1},{3})},{mat_row({2},{1},{2})},{mat_row({2},{-5},{8})},{mat_row({-1},{2},{-1})})}",
        &qr,
    );
    assert!(matches!(s3.answer, Answer::Expr(Expr::System(_))));
}

#[test]
fn assigned_matrix_eigen_and_rank() {
    let eigen = Opts::new().with_method(MethodId::MatrixEigen);
    // dem_4_134: A = 3x3
    let s1 = solve_proto(
        "{A=mat({mat_row({2},{-1},{2})},{mat_row({5},{-3},{3})},{mat_row({-1},{0},{-2})})}",
        &eigen,
    );
    assert!(matches!(s1.answer, Answer::Eigen(_)));
    // dem_4_135: A = 3x3
    let s2 = solve_proto(
        "{A=mat({mat_row({0},{1},{0})},{mat_row({-4},{4},{0})},{mat_row({-2},{1},{2})})}",
        &eigen,
    );
    assert!(matches!(s2.answer, Answer::Eigen(_)));
    // prosk_1063: A = 3x3
    let s3 = solve_proto(
        "{A=mat({mat_row({3},{2},{-5})},{mat_row({2},{6},{-10})},{mat_row({1},{2},{-3})})}",
        &eigen,
    );
    assert!(matches!(s3.answer, Answer::Eigen(_)));
    // prosk_741: A = 3x5 rank
    let rank = Opts::new().with_method(MethodId::MatrixRank);
    let r = solve_proto(
        "{A=mat({mat_row({30},{-24},{43},{-50},{-5})},{mat_row({9},{-15},{8},{5},{2})},{mat_row({4},{2},{9},{-20},{-3})})}",
        &rank,
    );
    assert_eq!(r.answer, Answer::Expr(Expr::int(2)));
    // Forging wrong rank must fail verification.
    let mut forged = r.clone();
    forged.answer = Answer::Expr(Expr::int(3));
    assert!(!verify(&forged).passed());
}

#[test]
fn matrix_rank_systems_and_scalar_triple_product() {
    let rank = Opts::new().with_method(MethodId::MatrixRank);
    // dem_3_204: 2x2 radical infinite solutions
    let s1 = solve_proto(
        "{system({=({x-root2({3}) y},{1})},{=({root2({3}) x-3y},{root2({3})})})}",
        &rank,
    );
    assert!(
        matches!(s1.answer, Answer::SystemSolution { ref free_vars, .. } if free_vars.len() == 1)
    );
    // dem_3_205: 2x2 radical inconsistent
    let s2 = solve_proto(
        "{system({=({root2({5}) x-5y},{root2({5})})},{=({x-root2({5}) y},{5})})}",
        &rank,
    );
    assert!(matches!(s2.answer, Answer::NoSolution { .. }));
    // dem_3_206: 3x3 rank-2 system
    let s3 = solve_proto(
        "{system({=({2x-y+z},{-2})},{=({x+2y+3z},{-1})},{=({x-3y-2z},{3})})}",
        &rank,
    );
    assert!(matches!(
        s3.answer,
        Answer::SystemSolution { .. } | Answer::NoSolution { .. }
    ));
    // dem_3_208: 4x4 system
    let s4 = solve_proto(
        "{system({=({3 x_1-2 x_2-5 x_3+x_4},{3})},{=({2 x_1-3 x_2+x_3+5 x_4},{-3})},{=({x_1+2 x_2-4 x_4},{-3})},{=({x_1-x_2-4 x_3+9 x_4},{22})})}",
        &rank,
    );
    assert!(matches!(s4.answer, Answer::SystemSolution { .. }));
    // dem_2_126: 3x3 scalar triple product under VectorOps
    let vec_opts = Opts::new().with_method(MethodId::VectorOps);
    let d = solve_proto(
        "{det({mat({mat_row({1},{-1},{3})},{mat_row({-2},{2},{1})},{mat_row({3},{-2},{5})})})}",
        &vec_opts,
    );
    assert_eq!(d.answer, Answer::Expr(Expr::int(-7)));
}
