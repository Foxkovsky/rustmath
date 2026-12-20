//! Exact candidate filtering for radical equations.

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, SymbolId, Unsupported};
use crate::canon::eval::as_rat;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::alg_eq;
use super::radical_eq::Form;

pub(super) fn product_sqrt(expr: &Expr) -> Option<(Expr, Expr)> {
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut radicand: Option<Expr> = None;
    let mut factors = Vec::new();
    for item in items {
        if let Expr::Func(FuncKind::Sqrt, args) = item
            && args.len() == 1
            && !args[0].free_symbols().is_empty()
        {
            if radicand.is_some() {
                return None;
            }
            radicand = Some(args[0].clone());
        } else if super::classify_helpers::contains_any_radical(item) {
            return None;
        } else {
            factors.push(item.clone());
        }
    }
    let rad = radicand?;
    if factors.is_empty() || factors.iter().all(|f| f.free_symbols().is_empty()) {
        return None;
    }
    let factor = if factors.len() == 1 {
        factors.remove(0)
    } else {
        Expr::mul(factors)
    };
    Some((factor, rad))
}

pub(super) fn scaled_nth_root(expr: &Expr) -> Option<(Rat, i64, Expr)> {
    let int_deg = |e: &Expr| match e {
        Expr::Int(v) => v.to_i64().filter(|d| (3..=8).contains(d)),
        _ => None,
    };
    if let Expr::Func(FuncKind::Root, args) = expr
        && args.len() == 2
    {
        return Some((Rat::one(), int_deg(&args[0])?, args[1].clone()));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut found: Option<(i64, Expr)> = None;
    for item in items {
        if let Some(val) = as_rat(item) {
            coeff = coeff.checked_mul(&val).ok()?;
        } else if found.is_none()
            && let Expr::Func(FuncKind::Root, args) = item
            && args.len() == 2
        {
            found = Some((int_deg(&args[0])?, args[1].clone()));
        } else {
            return None;
        }
    }
    let (deg, rad) = found?;
    (!coeff.is_zero()).then_some((coeff, deg, rad))
}

/// Returns the real sign of a constant expression when determinable in `Q(sqrt(d))`.
pub(super) fn constant_sign(expr: &Expr) -> Result<Option<Ordering>, Unsupported> {
    let norm = crate::canon::canon(expr)?;
    if let Some(value) = QuadSurd::try_from_expr(&norm)? {
        return Ok(value.sign_real().ok());
    }
    if let Expr::Add(items) = &norm
        && let [a, b] = items.as_slice()
        && let (Some(va), Some(vb)) = (QuadSurd::try_from_expr(a)?, QuadSurd::try_from_expr(b)?)
        && let (Ok(sa), Ok(sb)) = (va.sign_real(), vb.sign_real())
        && sa != Ordering::Equal
        && sb != Ordering::Equal
    {
        if sa == sb {
            return Ok(Some(sa));
        }
        if let (Ok(qa), Ok(qb)) = (va.checked_mul(&va), vb.checked_mul(&vb))
            && let Ok(ord) = qa.cmp_real(&qb)
        {
            return Ok(Some(match ord {
                Ordering::Greater => sa,
                Ordering::Less => sb,
                Ordering::Equal => Ordering::Equal,
            }));
        }
    }
    Ok(None)
}

/// True when the candidate satisfies the original radical equation.
pub(super) fn satisfies_form(
    form: &Form,
    problem: &Expr,
    var: &SymbolId,
    root: &Expr,
) -> Result<bool, Unsupported> {
    if let Some(point) = QuadSurd::try_from_expr(root)? {
        if let Form::Extended(ext) = form {
            return satisfies_extended_surd(ext, problem, var, &point);
        }
        return satisfies_surd(form, var, &point);
    }
    let Some((left, right)) = alg_eq::equation_parts(problem) else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    let Some(val) = alg_eq::value_at(&alg_eq::difference(left, right), var, root)? else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    if alg_eq::is_zero_value(&val) {
        return Ok(true);
    }
    if matches!(val, Expr::Int(_) | Expr::Rat(_)) {
        return Ok(false);
    }
    Err(Unsupported::OutOfScope("nested_radicals"))
}

pub(super) fn eval_rat_surd(
    expr: &Expr,
    var: &SymbolId,
    point: &QuadSurd,
) -> Result<Option<QuadSurd>, Unsupported> {
    if let Some(poly) = alg_eq::expression_unipoly(expr, var)? {
        return Ok(Some(poly.eval_surd(point)?));
    }
    let Some(form) = crate::poly::rational::extract_rational(expr, var)? else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    let denom = form.denom.eval_surd(point)?;
    if denom.is_zero() {
        return Ok(None);
    }
    let numer = form.numer.eval_surd(point)?;
    Ok(Some(numer.checked_div(&denom)?))
}

fn eval_poly_surd(
    expr: &Expr,
    var: &SymbolId,
    point: &QuadSurd,
) -> Result<Option<QuadSurd>, Unsupported> {
    eval_rat_surd(expr, var, point)
}

fn is_non_negative(value: &QuadSurd) -> Result<bool, Unsupported> {
    Ok(value.sign_real()? != Ordering::Less)
}

fn satisfies_single_sqrt(
    radicand: &Expr,
    other: &Expr,
    var: &SymbolId,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    let Some(rad) = eval_poly_surd(radicand, var, point)? else {
        return Ok(false);
    };
    if let Some((coeff, rhs_rad)) = super::radical_eq::scaled_sqrt(other) {
        let Some(rhs) = eval_poly_surd(&rhs_rad, var, point)? else {
            return Ok(false);
        };
        if !is_non_negative(&rad)? || !is_non_negative(&rhs)? {
            return Ok(false);
        }
        if coeff.is_negative() {
            return Ok(rad.is_zero() && rhs.is_zero());
        }
        let sq = QuadSurd::from_rat(
            &coeff
                .checked_mul(&coeff)
                .map_err(super::poly_extract::num_error)?,
        );
        return Ok(rad == sq.checked_mul(&rhs)?);
    }
    let Some(rhs) = eval_poly_surd(other, var, point)? else {
        return Ok(false);
    };
    if !is_non_negative(&rad)? || !is_non_negative(&rhs)? {
        return Ok(false);
    }
    Ok(rad == rhs.checked_pow(2)?)
}

fn satisfies_surd(form: &Form, var: &SymbolId, point: &QuadSurd) -> Result<bool, Unsupported> {
    match form {
        Form::SingleSqrt { radicand, other } => satisfies_single_sqrt(radicand, other, var, point),
        Form::TwoSqrt {
            first,
            second,
            other,
            minus,
        } => satisfies_two_sqrt(first, second, other, *minus, var, point),
        Form::Root {
            degree,
            radicand,
            other,
        } => {
            let deg =
                u32::try_from(*degree).map_err(|_| Unsupported::OutOfScope("nested_radicals"))?;
            let (Some(rad), Some(rhs)) = (
                eval_poly_surd(radicand, var, point)?,
                eval_poly_surd(other, var, point)?,
            ) else {
                return Ok(false);
            };
            if deg.is_multiple_of(2) && (!is_non_negative(&rad)? || !is_non_negative(&rhs)?) {
                return Ok(false);
            }
            Ok(rad == rhs.checked_pow(deg)?)
        }
        Form::ProductSqrt { factor, radicand } => {
            let (Some(rad), Some(fac)) = (
                eval_poly_surd(radicand, var, point)?,
                eval_poly_surd(factor, var, point)?,
            ) else {
                return Ok(false);
            };
            if !is_non_negative(&rad)? {
                return Ok(false);
            }
            Ok(rad.is_zero() || fac.is_zero())
        }
        Form::SquaredSqrt { poly, radicands } => {
            for r in radicands {
                let Some(rv) = eval_poly_surd(r, var, point)? else {
                    return Ok(false);
                };
                if !is_non_negative(&rv)? {
                    return Ok(false);
                }
            }
            Ok(eval_poly_surd(poly, var, point)?.is_some_and(|v| v.is_zero()))
        }
        Form::Extended(_) => Ok(false),
    }
}

fn satisfies_two_sqrt(
    first: &Expr,
    second: &Expr,
    other: &Expr,
    minus: bool,
    var: &SymbolId,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    let (Some(a), Some(b), Some(c)) = (
        eval_poly_surd(first, var, point)?,
        eval_poly_surd(second, var, point)?,
        eval_poly_surd(other, var, point)?,
    ) else {
        return Ok(false);
    };
    if !is_non_negative(&a)? || !is_non_negative(&b)? {
        return Ok(false);
    }
    let c2 = c.checked_pow(2)?;
    let four = QuadSurd::from_rat(&crate::num::Rat::from_i64(4));
    if !minus {
        if !is_non_negative(&c)? {
            return Ok(false);
        }
        let sum = c2.checked_sub(&a)?.checked_sub(&b)?;
        return Ok(is_non_negative(&sum)?
            && sum.checked_pow(2)? == four.checked_mul(&a)?.checked_mul(&b)?);
    }
    let (lhs, rhs) = if is_non_negative(&c)? { (a, b) } else { (b, a) };
    let diff = lhs.checked_sub(&rhs)?.checked_sub(&c2)?;
    Ok(is_non_negative(&diff)?
        && diff.checked_pow(2)? == four.checked_mul(&rhs)?.checked_mul(&c2)?)
}

fn satisfies_extended_surd(
    ext: &super::radical_eq_ext::ExtForm,
    problem: &Expr,
    var: &SymbolId,
    point: &QuadSurd,
) -> Result<bool, Unsupported> {
    if let super::radical_eq_ext::ExtForm::Ext2(f) = ext {
        return super::radical_eq_ext2::satisfies_surd(f, var, point);
    }
    if let super::radical_eq_ext::ExtForm::SingleAbsRadical {
        abs_inner,
        pos_eq,
        neg_eq,
        ..
    } = ext
    {
        let Some(inner_val) = eval_poly_surd(abs_inner, var, point)? else {
            return Ok(false);
        };
        let branch = if inner_val.sign_real()? == Ordering::Less {
            neg_eq
        } else {
            pos_eq
        };
        if let Some(branch_form) = super::radical_eq::parse_branch(branch) {
            return satisfies_form(&branch_form, branch, var, &point.to_expr());
        }
    }
    if let super::radical_eq_ext::ExtForm::FracPow { base, p, q, rhs } = ext {
        let (Some(b), Some(r)) = (
            eval_poly_surd(base, var, point)?,
            eval_poly_surd(rhs, var, point)?,
        ) else {
            return Ok(false);
        };
        let (bs, rs) = (b.sign_real()?, r.sign_real()?);
        if *q % 2 == 0 && (bs == Ordering::Less || rs == Ordering::Less) {
            return Ok(false);
        }
        if *p % 2 == 0 && rs == Ordering::Less {
            return Ok(false);
        }
        if *p % 2 != 0 && *q % 2 != 0 && bs != rs {
            return Ok(false);
        }
        let pu = u32::try_from(*p).map_err(|_| Unsupported::OutOfScope("nested_radicals"))?;
        let qu = u32::try_from(*q).map_err(|_| Unsupported::OutOfScope("nested_radicals"))?;
        return Ok(b.checked_pow(pu)? == r.checked_pow(qu)?);
    }
    let domain = crate::ast::Domain::real();
    if crate::verify::violated_constraint(&domain, problem, var, point).is_some() {
        return Ok(false);
    }
    let Some(val) = crate::verify::eval_at_point(problem, var, point) else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    Ok(val.is_zero())
}

/// Parses equations containing `(sqrt(u))^(2k)` (and no other radicals) by rewriting
/// `(sqrt(u))^(2k) -> u^k` while collecting every `u >= 0` domain guard.
pub(super) fn parse_squared_sqrt(left: &Expr, right: &Expr) -> Option<Form> {
    let mut radicands = Vec::new();
    let rl = rewrite_squared_sqrt(left, &mut radicands)?;
    let rr = rewrite_squared_sqrt(right, &mut radicands)?;
    if radicands.is_empty() {
        return None;
    }
    Some(Form::SquaredSqrt {
        poly: alg_eq::difference(&rl, &rr),
        radicands,
    })
}

fn rewrite_squared_sqrt(expr: &Expr, radicands: &mut Vec<Expr>) -> Option<Expr> {
    match expr {
        Expr::Pow(base, exp) => {
            if let Expr::Func(FuncKind::Sqrt, args) = base.as_ref()
                && let [u] = args.as_slice()
                && let Expr::Int(v) = exp.as_ref()
                && let Some(n) = v.to_i64()
                && n >= 2
                && n % 2 == 0
            {
                let inner = rewrite_squared_sqrt(u, radicands)?;
                if !radicands.contains(&inner) {
                    radicands.push(inner.clone());
                }
                let half = n / 2;
                return Some(if half == 1 {
                    inner
                } else {
                    Expr::pow(inner, Expr::int(half))
                });
            }
            Some(Expr::pow(
                rewrite_squared_sqrt(base, radicands)?,
                rewrite_squared_sqrt(exp, radicands)?,
            ))
        }
        Expr::Func(FuncKind::Sqrt | FuncKind::Root, _) => None,
        Expr::Add(items) => items
            .iter()
            .map(|i| rewrite_squared_sqrt(i, radicands))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(items) => items
            .iter()
            .map(|i| rewrite_squared_sqrt(i, radicands))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Func(k, args) => args
            .iter()
            .map(|a| rewrite_squared_sqrt(a, radicands))
            .collect::<Option<Vec<_>>>()
            .map(|v| Expr::func(*k, v)),
        other => Some(other.clone()),
    }
}

/// Collects every required radicand and negative-power guard of an expression.
pub(super) fn expression_guards(expr: &Expr, var: &SymbolId) -> Vec<Constraint> {
    let mut guards = Vec::new();
    collect_guards(expr, var, &mut guards);
    guards
}

fn collect_guards(expr: &Expr, var: &SymbolId, guards: &mut Vec<Constraint>) {
    match expr {
        Expr::Func(FuncKind::Sqrt, args) => {
            if let [radicand] = args.as_slice()
                && radicand.free_symbols().contains(var)
            {
                push_guard(guards, Constraint::non_negative(radicand.clone()));
            }
            args.iter().for_each(|arg| collect_guards(arg, var, guards));
        }
        Expr::Func(FuncKind::Root, args) => {
            if let [degree, radicand] = args.as_slice()
                && int_of(degree).is_none_or(|value| value % 2 == 0)
                && radicand.free_symbols().contains(var)
            {
                push_guard(guards, Constraint::non_negative(radicand.clone()));
            }
            args.iter().for_each(|arg| collect_guards(arg, var, guards));
        }
        Expr::Func(_, args) | Expr::Add(args) | Expr::Mul(args) => {
            args.iter().for_each(|arg| collect_guards(arg, var, guards));
        }
        Expr::Rel(_, left, right) => {
            collect_guards(left, var, guards);
            collect_guards(right, var, guards);
        }
        Expr::Pow(base, exp) => {
            if let Some(r) =
                as_rat(exp).or_else(|| crate::canon::canon(exp).ok().and_then(|c| as_rat(&c)))
                && base.free_symbols().contains(var)
            {
                if r.is_negative() {
                    push_guard(guards, Constraint::non_zero(base.as_ref().clone()));
                }
                if r.denom().to_i64().is_some_and(|d| d >= 2 && d % 2 == 0) {
                    push_guard(guards, Constraint::non_negative(base.as_ref().clone()));
                }
            }
            collect_guards(base, var, guards);
            collect_guards(exp, var, guards);
        }
        _ => {}
    }
}

fn push_guard(guards: &mut Vec<Constraint>, guard: Constraint) {
    if !guards.contains(&guard) {
        guards.push(guard);
    }
}

fn int_of(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(value) => value.to_i64(),
        _ => None,
    }
}
