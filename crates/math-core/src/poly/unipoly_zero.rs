//! A zeroth power is one only where its base is both defined and nonzero.
//! Preserve the guards of the original rational expression before cancellation.

use super::{Expr, FuncKind, P, SymbolId, rational};

pub(crate) fn split(expr: &Expr, var: &SymbolId) -> Option<(Expr, Vec<P>)> {
    let mut holes = Vec::new();
    let reduced = visit(expr, var, &mut holes)?;
    Some((reduced, holes))
}

fn visit(e: &Expr, var: &SymbolId, holes: &mut Vec<P>) -> Option<Expr> {
    let many = |items: &[Expr], out: &mut Vec<P>| {
        items
            .iter()
            .map(|t| visit(t, var, out))
            .collect::<Option<Vec<_>>>()
    };
    Some(match e {
        Expr::Pow(base, exp) => {
            let b = visit(base, var, holes)?;
            let n = visit(exp, var, holes)?;
            if rational(&n).is_some_and(|v| v.is_zero()) {
                let b = match &b {
                    Expr::Func(FuncKind::Abs, args) if args.len() == 1 => &args[0],
                    _ => &b,
                };
                let f = crate::poly::rational::extract_rational(b, var).ok()??;
                for g in f.guards {
                    add(P::from_expr(&g, var).ok()??, holes)?;
                }
                add(f.numer, holes)?;
                add(f.denom, holes)?;
                Expr::int(1)
            } else {
                Expr::pow(b, n)
            }
        }
        Expr::Add(items) => Expr::add(many(items, holes)?),
        Expr::Mul(items) => Expr::mul(many(items, holes)?),
        Expr::Func(kind, args) => Expr::func(*kind, many(args, holes)?),
        Expr::Rel(op, l, r) => Expr::rel(*op, visit(l, var, holes)?, visit(r, var, holes)?),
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
