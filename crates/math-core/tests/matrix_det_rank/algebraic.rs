//! Independent rank checks on algebraic sets.
use super::*;

#[test]
fn rank_drops_at_real_algebraic_roots_of_arbitrary_degree() {
    for exponent in [2, 3, 5] {
        let a = sym("a");
        let p = Expr::add(vec![Expr::pow(a.clone(), i(exponent)), i(-2)]);
        let mut s = solve_rank(vec![
            vec![a.clone(), i(0)],
            vec![Expr::add(vec![a, i(-1)]), i(0)],
            vec![i(0), p.clone()],
        ]);
        let Answer::Conditional { branches } = &mut s.answer else {
            panic!("missing algebraic condition")
        };
        assert_eq!(branches.len(), 2);
        for b in branches.iter() {
            let g = b.condition.guards().first().unwrap();
            assert_eq!(
                math_core::canon(g.lhs()).unwrap(),
                math_core::canon(&p).unwrap()
            );
            let expected = if g.op() == math_core::ast::RelOp::Eq {
                1
            } else {
                2
            };
            assert_eq!(*b.answer, Answer::Expr(i(expected)));
        }
        let b = branches
            .iter_mut()
            .find(|b| *b.answer == Answer::Expr(i(1)))
            .unwrap();
        *b.answer = Answer::Expr(i(2));
        b.steps.last_mut().unwrap().after = i(2);
        assert!(!verify(&s).passed());
    }
}

/// A product of elementary row and column additions has determinant
/// ±(a²−3)(a³−3)(a²+1). Some terms in a raw expansion exceed degree eight.
#[test]
fn checking_a_dense_rank_does_not_require_a_full_determinant_expression() {
    let a = sym("a");
    let a2 = Expr::pow(a.clone(), i(2));
    let diagonal = [
        Expr::add(vec![a2.clone(), i(-3)]),
        Expr::add(vec![Expr::pow(a.clone(), i(3)), i(-3)]),
        Expr::add(vec![a2, i(1)]),
        i(1),
        i(1),
    ];
    let mut m = vec![vec![i(0); 5]; 5];
    for (j, p) in diagonal.into_iter().enumerate() {
        m[j][j] = p;
    }
    let add = |c: Expr, p: &Expr, q: &Expr| {
        math_core::canon::canon_expand(&Expr::add(vec![p.clone(), Expr::mul(vec![c, q.clone()])]))
            .unwrap()
    };
    let h = Expr::add(vec![a, i(-1)]);
    for (dst, c, src) in [
        (3, h, 2),
        (1, i(-1), 3),
        (4, i(2), 3),
        (0, i(1), 4),
        (1, i(1), 4),
        (4, i(2), 3),
    ] {
        m[dst] = m[dst]
            .iter()
            .zip(&m[src])
            .map(|(p, q)| add(c.clone(), p, q))
            .collect();
    }
    m.swap(0, 1);
    m.swap(3, 4);
    for row in &mut m {
        for (dst, c, src) in [(0, -2, 2), (3, 2, 0), (3, -1, 1), (0, 1, 2), (1, -2, 3)] {
            row[dst] = add(i(c), &row[dst], &row[src]);
        }
        row.swap(2, 3);
    }
    let s = solve_rank(m);
    let Answer::Conditional { branches } = s.answer else {
        panic!("missing algebraic cases")
    };
    assert_eq!(branches.len(), 3);
    for b in branches {
        let rank = if b
            .condition
            .guards()
            .iter()
            .any(|g| g.op() == math_core::ast::RelOp::Eq)
        {
            4
        } else {
            5
        };
        assert_eq!(*b.answer, Answer::Expr(i(rank)));
    }
}
