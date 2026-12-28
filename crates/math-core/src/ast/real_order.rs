//! Exact interpretation of a one-variable comparison in the replay vocabulary.
//! Both operands retain their original subexpressions, including every divisor.

use super::{Expr, FuncKind, MAX_EXPR_DEPTH, MAX_EXPR_NODES, RelOp, SymbolId};
use crate::num::{Int, Rat};
use math_cert::real::{Goal, Mode, Op, Program, Request, Term};

pub(crate) fn request(problem: &Expr, var: &SymbolId) -> Option<(RelOp, Request)> {
    let Expr::Rel(op, left, right) = problem else {
        return None;
    };
    if *op == RelOp::Neq {
        return None;
    }
    // Strict records the order of the two operands and where each exists.
    // The caller applies the original relation to that order, independently
    // of whether or not the two partial functions agree.
    Some((
        *op,
        Request {
            mode: Mode::School,
            goal: Goal::Strict,
            inputs: vec![translate(left, var)?, translate(right, var)?],
            variable: var.as_str().to_owned(),
            assumptions: Vec::new(),
        },
    ))
}

/// An order-preserving comparison on the positive part of the argument.
/// Reading both natural logs also records the original zero exclusion.
pub(crate) fn log_level(op: RelOp, arg: Expr, level: Expr) -> Expr {
    let ln = |x| Expr::func(FuncKind::Ln, vec![x]);
    Expr::rel(op, ln(arg), ln(level))
}

struct Writer<'a> {
    var: &'a SymbolId,
    terms: Vec<Term>,
}

fn translate(source: &Expr, var: &SymbolId) -> Option<Program> {
    let mut w = Writer {
        var,
        terms: Vec::new(),
    };
    w.scalar(source, 0)?;
    Some(Program { terms: w.terms })
}

impl Writer<'_> {
    fn push(&mut self, term: Term) -> Option<u32> {
        // A signed fraction needs at most four instructions.
        if self.terms.len() >= 4 * MAX_EXPR_NODES {
            return None;
        }
        let index = u32::try_from(self.terms.len()).ok()?;
        self.terms.push(term);
        Some(index)
    }

    fn integer(&mut self, n: &Int) -> Option<u32> {
        let id = self.push(Term::Number {
            decimal: n.abs().to_string(),
        })?;
        if n.is_negative() {
            self.push(Term::Apply {
                op: Op::Negate,
                args: vec![id],
            })
        } else {
            Some(id)
        }
    }

    fn fold(&mut self, op: Op, args: &[Expr], depth: usize) -> Option<u32> {
        let (first, rest) = args.split_first()?;
        let mut id = self.scalar(first, depth)?;
        for expr in rest {
            let right = self.scalar(expr, depth)?;
            id = self.push(Term::Apply {
                op,
                args: vec![id, right],
            })?;
        }
        Some(id)
    }

    fn scalar(&mut self, expr: &Expr, depth: usize) -> Option<u32> {
        if depth > MAX_EXPR_DEPTH {
            return None;
        }
        let d = depth + 1;
        let (op, args) = match expr {
            Expr::Int(n) => return self.integer(n),
            Expr::Rat(q) => (
                Op::Divide,
                vec![self.integer(&q.numer())?, self.integer(&q.denom())?],
            ),
            Expr::Symbol(x) if x == self.var => {
                return self.push(Term::Variable {
                    name: x.as_str().to_owned(),
                });
            }
            Expr::Add(parts) => return self.fold(Op::Add, parts, d),
            Expr::Mul(parts) => return self.fold(Op::Multiply, parts, d),
            // The legacy syntax spells a quotient as a product by an
            // inverse. Keep the divisor in the replay program.
            Expr::Pow(base, exponent) if exponent.as_ref() == &Expr::int(-1) => (
                Op::Divide,
                vec![self.integer(&Int::from_i64(1))?, self.scalar(base, d)?],
            ),
            Expr::Pow(base, exponent) => (
                Op::Power,
                vec![self.scalar(base, d)?, self.scalar(exponent, d)?],
            ),
            Expr::Func(kind, args) => match (kind, args.as_slice()) {
                (FuncKind::Ln, [a]) => (Op::Ln, vec![self.scalar(a, d)?]),
                (FuncKind::Log10, [a]) => (
                    Op::Log,
                    vec![self.integer(&Int::from_i64(10))?, self.scalar(a, d)?],
                ),
                // The old application stores the argument before the base.
                (FuncKind::Log, [a, b]) => (Op::Log, vec![self.scalar(b, d)?, self.scalar(a, d)?]),
                (FuncKind::Abs, [a]) => (Op::Abs, vec![self.scalar(a, d)?]),
                (FuncKind::Sqrt, [a]) => (Op::Sqrt, vec![self.scalar(a, d)?]),
                (FuncKind::Root, [n, a]) => {
                    (Op::Root, vec![self.scalar(n, d)?, self.scalar(a, d)?])
                }
                _ => return None,
            },
            _ => return None,
        };
        self.push(Term::Apply { op, args })
    }
}

/// Read a canonical rational only after successful replay.
pub(crate) fn rational(text: &str) -> Option<Rat> {
    let (a, b) = text.split_once('/').unwrap_or((text, "1"));
    Rat::new(Int::parse_decimal(a).ok()?, Int::parse_decimal(b).ok()?).ok()
}

/// A comparison is false as a membership test at every undefined point.
pub(crate) fn selected(op: RelOp, order: math_cert::real::Order) -> bool {
    use core::cmp::Ordering;
    use math_cert::real::Order;
    op.accepts(match order {
        Order::Negative => Ordering::Less,
        Order::Zero => Ordering::Equal,
        Order::Positive => Ordering::Greater,
        Order::Unavailable => return false,
    })
}

pub(crate) fn sign(order: math_cert::real::Order) -> super::SignValue {
    use super::SignValue;
    use math_cert::real::Order;
    match order {
        Order::Negative => SignValue::Neg,
        Order::Zero => SignValue::Zero,
        Order::Positive => SignValue::Pos,
        Order::Unavailable => SignValue::Undefined,
    }
}
