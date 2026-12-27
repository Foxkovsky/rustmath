//! A zeroth power is one only where its base is both defined and nonzero.
//! Preserve the guards of the original rational expression before cancellation.

use super::{Expr, FuncKind, P, SymbolId, rational};

pub(crate) fn split(expr: &Expr, var: &SymbolId) -> Option<(Expr, Vec<P>)> {
    let (reduced, bases) = reduce(expr)?;
    let mut holes = Vec::new();
    for b in bases {
        let b = match &b {
            Expr::Func(FuncKind::Abs, args) if args.len() == 1 => &args[0],
            _ => &b,
        };
        let f = crate::poly::rational::extract_rational(b, var).ok()??;
        for g in f.guards {
            add(P::from_expr(&g, var).ok()??, &mut holes)?;
        }
        add(f.numer, &mut holes)?;
        add(f.denom, &mut holes)?;
    }
    Some((reduced, holes))
}

/// Replace powers only after retaining the bases of all nested zeroth powers.
/// A base may itself be undefined on an open interval.
pub(crate) fn reduce(expr: &Expr) -> Option<(Expr, Vec<Expr>)> {
    let mut bases = Vec::new();
    let value = visit(expr, &mut bases)?;
    Some((value, bases))
}

fn visit(e: &Expr, bases: &mut Vec<Expr>) -> Option<Expr> {
    let many = |items: &[Expr], out: &mut Vec<Expr>| {
        items
            .iter()
            .map(|t| visit(t, out))
            .collect::<Option<Vec<_>>>()
    };
    Some(match e {
        Expr::Pow(base, exp) => {
            let b = visit(base, bases)?;
            let n = visit(exp, bases)?;
            if rational(&n).is_some_and(|v| v.is_zero()) {
                if rational(&b).is_none_or(|v| v.is_zero()) && !bases.contains(&b) {
                    bases.push(b);
                }
                Expr::int(1)
            } else {
                Expr::pow(b, n)
            }
        }
        Expr::Add(items) => Expr::add(many(items, bases)?),
        Expr::Mul(items) => {
            let mut factors = many(items, bases)?;
            factors.retain(|e| e != &Expr::int(1));
            match factors.len() {
                0 => Expr::int(1),
                1 => factors.pop()?,
                _ => Expr::mul(factors),
            }
        }
        Expr::Func(kind, args) => Expr::func(*kind, many(args, bases)?),
        Expr::Rel(op, l, r) => Expr::rel(*op, visit(l, bases)?, visit(r, bases)?),
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) | Expr::Const(_) => e.clone(),
        _ => return None,
    })
}

fn add(p: P, holes: &mut Vec<P>) -> Option<()> {
    if p.degree()? > 0 && !holes.contains(&p) {
        holes.push(p)
    }
    Some(())
}
