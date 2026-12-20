//! Structural parity under x -> -x for the single-variable monomials used
//! in logarithmic substitutions. Call only after validating that grammar.
use super::{Expr, FuncKind, SymbolId};
use crate::num::Rat;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Reflection {
    Same,
    Negated,
    OutsideDomain,
}

use Reflection::{Negated, OutsideDomain, Same};

/// For x > 0, the log-polynomial grammar has invariant terms or an
/// excluded reflection. In the product grammar both sides are nonzero,
/// so reflecting both sides with opposite signs cannot preserve equality.
/// Unknown parity must not be interpreted as exclusion of negative roots.
pub(crate) fn mirrors_log_equation(
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
    constant: fn(&Expr) -> Option<Rat>,
) -> Option<bool> {
    let a = reflect(left, var, constant)?;
    let b = reflect(right, var, constant)?;
    Some(a == b && a != OutsideDomain)
}

fn reflect(expr: &Expr, var: &SymbolId, constant: fn(&Expr) -> Option<Rat>) -> Option<Reflection> {
    let visit = |e: &Expr| reflect(e, var, constant);
    match expr {
        Expr::Symbol(s) if s == var => Some(Negated),
        Expr::Int(_) | Expr::Rat(_) | Expr::Const(_) => Some(Same),
        Expr::Mul(xs) => xs.iter().try_fold(Same, |sign, x| {
            let other = visit(x)?;
            Some(match (sign, other) {
                (OutsideDomain, _) | (_, OutsideDomain) => OutsideDomain,
                _ if sign == other => Same,
                _ => Negated,
            })
        }),
        Expr::Add(xs) => {
            // Sums in this grammar contain only constants and functions of logs.
            for x in xs {
                match visit(x)? {
                    OutsideDomain => return Some(OutsideDomain),
                    Negated => return None,
                    Same => {}
                }
            }
            Some(Same)
        }
        Expr::Pow(base, exp) => match (visit(base)?, visit(exp)?) {
            (OutsideDomain, _) | (_, OutsideDomain) => Some(OutsideDomain),
            (Same, Same) => Some(Same),
            (Negated, Same) => {
                let r = constant(exp)?;
                if r.denom().to_i64()? % 2 == 0 {
                    Some(OutsideDomain)
                } else if r.numer().to_i64()? % 2 == 0 {
                    Some(Same)
                } else {
                    Some(Negated)
                }
            }
            _ => None,
        },
        Expr::Func(FuncKind::Log | FuncKind::Log10 | FuncKind::Sqrt, args) => {
            for arg in args {
                if visit(arg)? != Same {
                    return Some(OutsideDomain);
                }
            }
            Some(Same)
        }
        Expr::Func(FuncKind::Root, args) => {
            let [degree, body] = args.as_slice() else {
                return None;
            };
            let sign = visit(body)?;
            if sign == Negated && constant(degree)?.numer().to_i64()? % 2 == 0 {
                Some(OutsideDomain)
            } else {
                Some(sign)
            }
        }
        _ => None,
    }
}
