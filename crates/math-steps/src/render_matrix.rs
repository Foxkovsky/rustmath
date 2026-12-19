//! Preserve component order and expose the arithmetic behind matrix steps.

use math_core::display_ast::{
    DelimKind, DisplayNode, DisplayNodeKind as Node, MatrixDelim, RelOpDto, UnaryOp,
    expr_to_display,
};
use math_core::{Answer, Expr, MatrixCheckKind, Obligation, RelOp, Step, StepDetail, canon};

use crate::{StepCard, StepDetailCard, TextSpan};

pub(super) fn theory_id<'a>(step: &'a Step, input: Option<&Expr>) -> &'a str {
    let rule = step.rule.as_str();
    match (rule, &step.obligation) {
        ("matrix_inverse_eval", _) if matches!(&step.before, Expr::Matrix(rows) if rows.first().is_some_and(|row| row.len() == 2 * rows.len())) => {
            "matrix_inverse_augment"
        }
        ("matrix_arith_expand" | "matrix_arith_eval", _)
            if matches!(input, Some(Expr::Mul(items))
                if items.iter().filter(|e| matches!(e, Expr::Matrix(_))).count() >= 2) =>
        {
            "matrix_row_column"
        }
        ("vector_ops_eval", Obligation::MatrixCheck { kind }) => match kind {
            MatrixCheckKind::VectorCross => "vector_cross_expand",
            MatrixCheckKind::VectorDot => "vector_dot_expand",
            MatrixCheckKind::VectorNorm => "vector_norm_expand",
            _ => rule,
        },
        _ => rule,
    }
}

pub(super) fn refine(cards: &mut [StepCard], steps: &[Step], answer: Option<&Answer>) {
    for (i, step) in steps.iter().enumerate() {
        let (head, rest) = cards.split_at_mut(i + 1);
        let card = &mut head[i];
        match step.rule.as_str() {
            "matrix_row_op"
                if steps
                    .first()
                    .is_some_and(|s| s.rule.as_str() == "matrix_inverse_augment") =>
            {
                if let Some(ops) = inverse_operations(step) {
                    card.title_spans = ops;
                }
            }
            "matrix_eigen_charpoly" => {
                if let Some(StepDetail::SubProof(proof)) = &step.detail {
                    card.summary_spans = vec![math(&proof.problem)];
                }
            }
            "matrix_eigen_eval" => {
                if let Some(Answer::Eigen(result)) = answer
                    && i + 1 == steps.len()
                {
                    for pair in &result.pairs {
                        let [vector] = pair.eigenvectors.as_slice() else {
                            continue;
                        };
                        let [x, y] = vector.as_slice() else { continue };
                        // A one-dimensional kernel is spanned by the normalized (1,m) or (0,1).
                        let (dependent, slope, free) = if *x == Expr::int(1) {
                            ("y", y, "x")
                        } else if *x == Expr::int(0) && *y == Expr::int(1) {
                            ("x", x, "y")
                        } else {
                            continue;
                        };
                        let Ok(rhs) = canon(&Expr::mul(vec![slope.clone(), Expr::sym(free)]))
                        else {
                            continue;
                        };
                        let shifted = Expr::add(vec![
                            Expr::sym("A"),
                            Expr::mul(vec![Expr::int(-1), pair.eigenvalue.clone(), Expr::sym("I")]),
                        ]);
                        // Scalar display sorting would move v to the left of the matrix.
                        let kernel = DisplayNode::new(Node::Rel {
                            op: RelOpDto::Eq,
                            left: Box::new(product(&shifted, &Expr::sym("v"))),
                            right: Box::new(expr_to_display(&Expr::int(0))),
                        });
                        card.title_spans.extend([
                            TextSpan::text("; "),
                            equation("λ", pair.eigenvalue.clone()),
                            TextSpan::text(": "),
                            TextSpan::math(kernel),
                            TextSpan::text(" ⇒ "),
                            equation(dependent, rhs),
                            TextSpan::text(", "),
                            equation(free, Expr::int(1)),
                        ]);
                    }
                }
            }
            _ => {}
        }
        let Some(next) = rest.first_mut() else {
            continue;
        };
        if steps[i + 1].before != step.after {
            continue;
        }
        let mut expansion = match (step.rule.as_str(), &step.before, &step.after) {
            ("matrix_arith_expand", Expr::Mul(items), _) => {
                let [Expr::Matrix(a), Expr::Matrix(b)] = items.as_slice() else {
                    continue;
                };
                let Some(first) = b.first() else { continue };
                if a.iter().any(|r| r.len() != b.len()) || b.iter().any(|r| r.len() != first.len())
                {
                    continue;
                }
                let rows = a
                    .iter()
                    .map(|row| {
                        (0..first.len())
                            .map(|j| {
                                let terms =
                                    row.iter().zip(b).map(|(x, r)| product(x, &r[j])).collect();
                                DisplayNode::new(Node::Add { terms })
                            })
                            .collect()
                    })
                    .collect();
                DisplayNode::new(Node::Matrix {
                    delim: MatrixDelim::Bracket,
                    augmented_col: None,
                    rows,
                })
            }
            ("vector_dot_expand", _, sum @ Expr::Add(_)) => {
                let display = component_sum(sum);
                if let (
                    Some(StepDetail::Calculations(raw)),
                    Some(StepDetailCard::Calculations { lines }),
                ) = (&steps[i + 1].detail, &mut next.detail)
                {
                    for (line, source) in lines.iter_mut().zip(raw) {
                        line.chain = source.chain.iter().map(component_sum).collect();
                        if line.chain.first() != Some(&display) {
                            line.chain.insert(0, display.clone());
                        }
                        line.chain.dedup();
                    }
                }
                display
            }
            ("vector_cross_expand", _, Expr::Matrix(rows)) => {
                let rows = rows
                    .iter()
                    .map(|r| r.iter().map(component_sum).collect())
                    .collect();
                DisplayNode::new(Node::Matrix {
                    delim: MatrixDelim::Bracket,
                    augmented_col: None,
                    rows,
                })
            }
            _ => continue,
        };
        next.before_display = Some(expansion.clone());
        expansion.diff = card.after_display.as_ref().and_then(|d| d.diff);
        card.after_display = Some(expansion);
    }
}

fn product(a: &Expr, b: &Expr) -> DisplayNode {
    let factors = [a, b]
        .into_iter()
        .map(|e| {
            let node = expr_to_display(e);
            if matches!(
                node.node,
                Node::Add { .. }
                    | Node::Unary {
                        op: UnaryOp::Neg,
                        ..
                    }
            ) {
                DisplayNode::new(Node::Delimited {
                    kind: DelimKind::Paren,
                    inner: Box::new(node),
                })
            } else {
                node
            }
        })
        .collect();
    DisplayNode::new(Node::Mul { factors })
}

pub(super) fn component_sum(expr: &Expr) -> DisplayNode {
    let Expr::Add(items) = expr else {
        return expr_to_display(expr);
    };
    let terms = items
        .iter()
        .map(|item| {
            if let Expr::Mul(pair) = item
                && let [a, b] = pair.as_slice()
            {
                if *a == Expr::int(-1)
                    && let Expr::Mul(inner) = b
                    && let [c, d] = inner.as_slice()
                {
                    return DisplayNode::new(Node::Unary {
                        op: UnaryOp::Neg,
                        arg: Box::new(product(c, d)),
                    });
                }
                return product(a, b);
            }
            expr_to_display(item)
        })
        .collect();
    DisplayNode::new(Node::Add { terms })
}

fn math(expr: &Expr) -> TextSpan {
    TextSpan::math(expr_to_display(expr))
}

fn equation(name: &str, rhs: Expr) -> TextSpan {
    math(&Expr::rel(RelOp::Eq, Expr::sym(name), rhs))
}

fn inverse_operations(step: &Step) -> Option<Vec<TextSpan>> {
    let (Expr::Matrix(rows), [Expr::Int(index)]) = (&step.before, step.args.as_slice()) else {
        return None;
    };
    let pivot = usize::try_from(index.to_i64()?).ok()?.checked_sub(1)?;
    if pivot >= rows.len() || rows.iter().any(|r| r.len() != 2 * rows.len()) {
        return None;
    }
    let mut column = rows
        .iter()
        .map(|r| canon(&r[pivot]).ok())
        .collect::<Option<Vec<_>>>()?;
    if !column
        .iter()
        .all(|e| matches!(e, Expr::Int(_) | Expr::Rat(_)))
    {
        return None;
    }
    let found = (pivot..rows.len()).find(|&i| column[i] != Expr::int(0))?;
    let row = |i: usize| Expr::sym(&format!("R_{}", i + 1));
    let mut ops = Vec::new();
    let mut push = |i, arrow, expr| {
        if !ops.is_empty() {
            ops.push(TextSpan::text("; "));
        }
        ops.extend([math(&row(i)), TextSpan::text(arrow), math(&expr)]);
    };
    if found != pivot {
        push(pivot, " ↔ ", row(found));
        column.swap(found, pivot);
    }
    if column[pivot] != Expr::int(1) {
        let scale = canon(&Expr::pow(column[pivot].clone(), Expr::int(-1))).ok()?;
        push(pivot, " ← ", Expr::mul(vec![scale, row(pivot)]));
    }
    for (i, factor) in column.into_iter().enumerate() {
        if i != pivot && factor != Expr::int(0) {
            let coefficient = canon(&Expr::mul(vec![Expr::int(-1), factor])).ok()?;
            push(
                i,
                " ← ",
                Expr::add(vec![row(i), Expr::mul(vec![coefficient, row(pivot)])]),
            );
        }
    }
    (!ops.is_empty()).then_some(ops)
}
