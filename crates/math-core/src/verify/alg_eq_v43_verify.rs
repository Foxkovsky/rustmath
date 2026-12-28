//! Independent TCB verifier for v4.3.0 univariate equation fallback routes:
//! 1. Negative / high-power quadratic trinomials (`a*x^(2k) + b*x^k + c = 0`).
//! 2. Isolated real constant linear equations (`x = C`).
//!
//! Zero solver imports: independently re-derives every algebraic consequence,
//! checks every claimed root, and certifies exact real-root completeness.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ast::{Answer, BaseSet, Completeness, Expr, RelOp, Root, Step, SymbolId};
use crate::num::Rat;

use super::obligations::VerificationContext;

/// Verifies `RootIsolation` or `NoSolutionProof` steps produced by v4.3.0 routes.
pub(super) fn check(ctx: &VerificationContext<'_>, _step: &Step) -> bool {
    if ctx.active_domain.base_set != BaseSet::Real {
        return false;
    }
    let Expr::Rel(RelOp::Eq, left, right) = ctx.original_problem else {
        return false;
    };
    let syms = ctx.original_problem.free_symbols();
    if syms.len() != 1 {
        return false;
    }
    let Some(var) = syms.into_iter().next() else {
        return false;
    };
    check_power_trinomial(ctx, left, right, &var)
        || check_isolated_const_linear(ctx, left, right, &var)
}

fn check_power_trinomial(
    ctx: &VerificationContext<'_>,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> bool {
    let diff = Expr::add(vec![
        left.clone(),
        Expr::mul(vec![Expr::int(-1), right.clone()]),
    ]);
    let Some((a, b, c, k)) = parse_trinomial_tcb(&diff, var) else {
        return false;
    };
    let Some(disc) = b.checked_mul(&b).ok().and_then(|bb| {
        a.checked_mul(&c)
            .ok()
            .and_then(|ac| ac.checked_mul(&Rat::from_i64(4)).ok())
            .and_then(|f| bb.checked_sub(&f).ok())
    }) else {
        return false;
    };
    let abs_k = u32::try_from(k.unsigned_abs()).unwrap_or(1);
    let expected_count = count_real_trinomial_roots(&a, &b, &disc, k, abs_k);
    let Some(expected_count) = expected_count else {
        return false;
    };
    match ctx.answer {
        Some(Answer::NoSolution {
            base_set: BaseSet::Real,
        }) => expected_count == 0,
        Some(Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        }) if roots.len() == expected_count => {
            if roots.iter().any(|r| r.multiplicity != 1) || !distinct_roots(roots) {
                return false;
            }
            roots.iter().all(|r| {
                let Some(rv) = super::exact_eval::constant_rational(&r.expr) else {
                    return false;
                };
                if k < 0 && rv.is_zero() {
                    return false;
                }
                let Ok(ki) = i32::try_from(k) else {
                    return false;
                };
                let Ok(t) = rv.checked_pow(ki) else {
                    return false;
                };
                let Ok(t2) = t.checked_mul(&t) else {
                    return false;
                };
                let Ok(val) = a
                    .checked_mul(&t2)
                    .and_then(|x| x.checked_add(&b.checked_mul(&t)?))
                    .and_then(|x| x.checked_add(&c))
                else {
                    return false;
                };
                val.is_zero()
            })
        }
        _ => false,
    }
}

fn count_real_trinomial_roots(a: &Rat, b: &Rat, disc: &Rat, k: i64, abs_k: u32) -> Option<usize> {
    if disc.is_negative() {
        return Some(0);
    }
    let sqrt_d = disc.checked_exact_sqrt().ok()??;
    let two_a = a.checked_mul(&Rat::from_i64(2)).ok()?;
    let mut ts = vec![
        b.neg_val()
            .checked_sub(&sqrt_d)
            .ok()?
            .checked_div(&two_a)
            .ok()?,
    ];
    if !sqrt_d.is_zero() {
        ts.push(
            b.neg_val()
                .checked_add(&sqrt_d)
                .ok()?
                .checked_div(&two_a)
                .ok()?,
        );
    }
    let mut count = 0;
    for t in ts {
        if t.is_zero() {
            if k > 0 {
                count += 1;
            }
        } else if abs_k.is_multiple_of(2) {
            if t.is_positive() {
                count += 2;
            }
        } else {
            count += 1;
        }
    }
    Some(count)
}

fn parse_trinomial_tcb(diff: &Expr, var: &SymbolId) -> Option<(Rat, Rat, Rat, i64)> {
    let mut by_exp: BTreeMap<i64, Rat> = BTreeMap::new();
    collect_add_terms(diff, var, &Rat::one(), &mut by_exp)?;
    let exps: Vec<i64> = by_exp.keys().copied().filter(|&e| e != 0).collect();
    if exps.len() != 2 {
        return None;
    }
    let k = if exps[0] == 2 * exps[1] {
        exps[1]
    } else if exps[1] == 2 * exps[0] {
        exps[0]
    } else {
        return None;
    };
    if !(2..=12).contains(&k.unsigned_abs()) {
        return None;
    }
    Some((
        by_exp.get(&(2 * k))?.clone(),
        by_exp.get(&k)?.clone(),
        by_exp.get(&0).cloned().unwrap_or_else(Rat::zero),
        k,
    ))
}

fn collect_add_terms(
    expr: &Expr,
    var: &SymbolId,
    scale: &Rat,
    out: &mut BTreeMap<i64, Rat>,
) -> Option<()> {
    match expr {
        Expr::Add(xs) => {
            for x in xs {
                collect_add_terms(x, var, scale, out)?;
            }
            Some(())
        }
        Expr::Mul(xs) if xs.len() == 2 && xs[0] == Expr::int(-1) => {
            collect_add_terms(&xs[1], var, &scale.neg_val(), out)
        }
        other => {
            let (c, e) = mono_pow_tcb(other, var)?;
            let sc = c.checked_mul(scale).ok()?;
            let next = out
                .get(&e)
                .cloned()
                .unwrap_or_else(Rat::zero)
                .checked_add(&sc)
                .ok()?;
            if next.is_zero() {
                out.remove(&e);
            } else {
                out.insert(e, next);
            }
            Some(())
        }
    }
}

fn mono_pow_tcb(expr: &Expr, var: &SymbolId) -> Option<(Rat, i64)> {
    if let Some(r) = super::exact_eval::constant_rational(expr) {
        return Some((r, 0));
    }
    match expr {
        Expr::Symbol(s) if s == var => Some((Rat::one(), 1)),
        Expr::Pow(b, e) if matches!(b.as_ref(), Expr::Symbol(s) if s == var) => {
            let er = super::exact_eval::constant_rational(e).filter(Rat::is_integer)?;
            Some((Rat::one(), er.numer().to_i64()?))
        }
        Expr::Mul(xs) => {
            let (mut coeff, mut exp) = (Rat::one(), 0_i64);
            for x in xs {
                let (c, e) = mono_pow_tcb(x, var)?;
                coeff = coeff.checked_mul(&c).ok()?;
                exp = exp.checked_add(e)?;
            }
            Some((coeff, exp))
        }
        _ => None,
    }
}

fn check_isolated_const_linear(
    ctx: &VerificationContext<'_>,
    left: &Expr,
    right: &Expr,
    var: &SymbolId,
) -> bool {
    let rhs = if matches!(left, Expr::Symbol(s) if s == var) && right.free_symbols().is_empty() {
        right
    } else if matches!(right, Expr::Symbol(s) if s == var) && left.free_symbols().is_empty() {
        left
    } else {
        return false;
    };
    if super::domain_check_const::reject_unsatisfiable_const(rhs, BaseSet::Real).is_err() {
        return false;
    }
    let Some(Answer::RootSet {
        roots,
        completeness: Completeness::Complete,
    }) = ctx.answer
    else {
        return false;
    };
    roots.len() == 1
        && roots[0].multiplicity == 1
        && roots[0].expr.free_symbols().is_empty()
        && (super::eval::eval_diff_is_zero(&roots[0].expr, rhs)
            || super::trans_const_eq_holds(&roots[0].expr, rhs))
}

fn distinct_roots(roots: &[Root]) -> bool {
    for i in 0..roots.len() {
        for j in (i + 1)..roots.len() {
            if super::trans_const_eq_holds(&roots[i].expr, &roots[j].expr) {
                return false;
            }
        }
    }
    true
}
