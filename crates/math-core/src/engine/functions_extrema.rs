//! Extrema, inflection points and adaptive sign-change probes.

use core::cmp::Ordering;

use crate::ast::{Domain, Expr, Extremum, ExtremumKind, SymbolId, Unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::rational::RationalForm;
use crate::poly::unipoly::UniPoly;

use super::functions::roots_from_poly;
use super::functions_domain::in_domain;

pub(super) fn value_at(expr: &Expr, var: &SymbolId, point: &Expr) -> Option<QuadSurd> {
    let substituted = super::ode::substitute(expr, var, point);
    let value = crate::canon::canon(&substituted).ok()?;
    QuadSurd::try_from_expr(&value).ok().flatten()
}

pub(super) fn sign_at(expr: &Expr, var: &SymbolId, point: &Expr) -> Option<core::cmp::Ordering> {
    value_at(expr, var, point)?.sign_real().ok()
}

fn literal_number(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(_) | Expr::Rat(_))
}

pub(super) fn verifier_constant_shape(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) => true,
        Expr::Const(_) | Expr::Symbol(_) => false,
        Expr::Pow(base, exponent) => {
            verifier_constant_shape(base) && verifier_constant_shape(exponent)
        }
        Expr::Mul(items) | Expr::Add(items) => items.iter().all(verifier_constant_shape),
        Expr::Func(crate::ast::FuncKind::Sqrt, args) => {
            args.len() == 1 && verifier_constant_shape(&args[0])
        }
        Expr::Func(crate::ast::FuncKind::Root, args) => {
            args.len() == 2 && literal_number(&args[1]) && literal_number(&args[0])
        }
        Expr::Func(
            crate::ast::FuncKind::Abs
            | crate::ast::FuncKind::Ln
            | crate::ast::FuncKind::Log10
            | crate::ast::FuncKind::Log,
            args,
        ) => args.iter().all(verifier_constant_shape),
        _ => false,
    }
}

/// A probe offset of `min(1/2, min_neighbor_gap / 4)` so close roots are seen.
fn probe_step(point: &Expr, neighbors: &[Expr]) -> Option<Expr> {
    let current = QuadSurd::try_from_expr(point).ok().flatten()?;
    let half = Rat::one().checked_div(&Rat::from_i64(2)).ok()?;
    let cap = QuadSurd::from_rat(&half);
    let minus_one = QuadSurd::from_rat(&Rat::from_i64(-1));
    let mut best: Option<QuadSurd> = None;
    for neighbor in neighbors {
        let Ok(Some(value)) = QuadSurd::try_from_expr(neighbor) else {
            continue;
        };
        if value == current {
            continue;
        }
        let gap = value.checked_sub(&current).ok()?;
        let distance = if gap.sign_real().ok()? == Ordering::Less {
            gap.checked_mul(&minus_one).ok()?
        } else {
            gap
        };
        let closer = match &best {
            None => true,
            Some(found) => distance.cmp_real(found).ok()? == Ordering::Less,
        };
        if closer {
            best = Some(distance);
        }
    }
    let step = match best {
        Some(distance) => {
            let quarter = distance
                .checked_div(&QuadSurd::from_rat(&Rat::from_i64(4)))
                .ok()?;
            if quarter.cmp_real(&cap).ok()? == Ordering::Less {
                quarter
            } else {
                cap
            }
        }
        None => cap,
    };
    Some(step.to_expr())
}

fn probe_points(point: &Expr, neighbors: &[Expr]) -> Option<(Expr, Expr)> {
    let step = probe_step(point, neighbors)?;
    let left = Expr::add(vec![
        point.clone(),
        Expr::mul(vec![Expr::int(-1), step.clone()]),
    ]);
    let right = Expr::add(vec![point.clone(), step]);
    Some((left, right))
}

fn sign_change(
    first: &Expr,
    var: &SymbolId,
    point: &Expr,
    neighbors: &[Expr],
) -> Option<ExtremumKind> {
    let (left, right) = probe_points(point, neighbors)?;
    let left = sign_at(first, var, &left)?;
    let right = sign_at(first, var, &right)?;
    match (left, right) {
        (Ordering::Less, Ordering::Greater) => Some(ExtremumKind::LocalMin),
        (Ordering::Greater, Ordering::Less) => Some(ExtremumKind::LocalMax),
        _ => None,
    }
}

fn crosses_sign(expr: &Expr, var: &SymbolId, point: &Expr, neighbors: &[Expr]) -> bool {
    let Some((left, right)) = probe_points(point, neighbors) else {
        return false;
    };
    let (Some(left), Some(right)) = (sign_at(expr, var, &left), sign_at(expr, var, &right)) else {
        return false;
    };
    matches!(
        (left, right),
        (Ordering::Less, Ordering::Greater) | (Ordering::Greater, Ordering::Less)
    )
}

pub(super) fn extrema(
    function: &Expr,
    first: &Expr,
    second: &Expr,
    var: &SymbolId,
    critical: &[Expr],
    neighbors: &[Expr],
) -> Vec<Extremum> {
    let mut extrema = Vec::new();
    for point in critical {
        let kind = if super::functions_cusp::is_non_smooth_point(function, var, point) {
            local_corner_extremum(function, var, point)
                .or_else(|| super::functions_cusp::non_smooth_extremum_kind(function, var, point))
        } else {
            match sign_at(second, var, point) {
                Some(Ordering::Greater) => Some(ExtremumKind::LocalMin),
                Some(Ordering::Less) => Some(ExtremumKind::LocalMax),
                _ => sign_change(first, var, point, neighbors),
            }
        };
        let Some(kind) = kind else {
            continue;
        };
        let Some(y) = value_at(function, var, point)
            .map(|v| v.to_expr())
            .or_else(|| {
                let sub = super::ode::substitute(function, var, point);
                let c = crate::canon::canon(&sub).ok()?;
                verifier_constant_shape(&c).then_some(c)
            })
        else {
            continue;
        };
        extrema.push(Extremum {
            kind,
            x: point.clone(),
            y,
        });
    }
    extrema
}

pub(super) fn inflections(
    second: &Expr,
    var: &SymbolId,
    roots: Vec<Expr>,
    neighbors: &[Expr],
) -> Vec<Expr> {
    roots
        .into_iter()
        .filter(|point| crosses_sign(second, var, point, neighbors))
        .collect()
}

fn poly_sign(poly: &UniPoly, var: &SymbolId, point: &Expr) -> Option<Ordering> {
    sign_at(&poly.to_expr(var), var, point)
}

fn sign_product(left: Ordering, right: Ordering) -> Ordering {
    use Ordering::{Equal, Greater, Less};
    match (left, right) {
        (Equal, _) | (_, Equal) => Equal,
        (Greater, Greater) | (Less, Less) => Greater,
        _ => Less,
    }
}

fn rational_second_sign(
    second: &UniPoly,
    denom: &UniPoly,
    var: &SymbolId,
    point: &Expr,
) -> Option<Ordering> {
    Some(sign_product(
        poly_sign(second, var, point)?,
        poly_sign(denom, var, point)?,
    ))
}

fn rational_sign_change(
    first: &UniPoly,
    var: &SymbolId,
    point: &Expr,
    neighbors: &[Expr],
) -> Option<ExtremumKind> {
    let (left, right) = probe_points(point, neighbors)?;
    let left = poly_sign(first, var, &left)?;
    let right = poly_sign(first, var, &right)?;
    match (left, right) {
        (Ordering::Less, Ordering::Greater) => Some(ExtremumKind::LocalMin),
        (Ordering::Greater, Ordering::Less) => Some(ExtremumKind::LocalMax),
        _ => None,
    }
}

pub(super) fn derivative_numerators(
    form: &RationalForm,
) -> Result<(UniPoly, UniPoly), Unsupported> {
    let numer = &form.numer;
    let denom = &form.denom;
    let numer_prime = numer.derivative()?;
    let denom_prime = denom.derivative()?;
    let first = numer_prime
        .checked_mul(denom)?
        .checked_sub(&numer.checked_mul(&denom_prime)?)?;
    let first_prime = first.derivative()?;
    let doubled = first
        .checked_mul(&denom_prime)?
        .checked_scale(&Rat::from_i64(2))?;
    let second = first_prime.checked_mul(denom)?.checked_sub(&doubled)?;
    Ok((first, second))
}

fn pole_exprs(poles: &[QuadSurd]) -> Vec<Expr> {
    poles.iter().map(QuadSurd::to_expr).collect()
}

pub(super) type FeaturePoints = (Vec<Expr>, Vec<Expr>, Vec<Extremum>);

pub(super) fn rational_points(
    first: &UniPoly,
    second: &UniPoly,
    denom: &UniPoly,
    function: &Expr,
    var: &SymbolId,
    domain: &Domain,
    poles: &[QuadSurd],
) -> Result<FeaturePoints, Unsupported> {
    let critical = roots_from_poly(first)?
        .into_iter()
        .filter(|root| in_domain(domain, var, root))
        .collect::<Vec<_>>();
    let second_roots = roots_from_poly(second)?
        .into_iter()
        .filter(|root| in_domain(domain, var, root))
        .collect::<Vec<_>>();
    let pole_points = pole_exprs(poles);
    let mut critical_neighbors = critical.clone();
    critical_neighbors.extend(pole_points.iter().cloned());
    let mut second_neighbors = second_roots.clone();
    second_neighbors.extend(pole_points);
    let inflections = second_roots
        .into_iter()
        .filter(|point| {
            let Some((left, right)) = probe_points(point, &second_neighbors) else {
                return false;
            };
            let left = rational_second_sign(second, denom, var, &left);
            let right = rational_second_sign(second, denom, var, &right);
            matches!(
                (left, right),
                (Some(Ordering::Less), Some(Ordering::Greater))
                    | (Some(Ordering::Greater), Some(Ordering::Less))
            )
        })
        .collect();
    let mut extrema = Vec::new();
    for point in &critical {
        let kind = match rational_second_sign(second, denom, var, point) {
            Some(Ordering::Greater) => Some(ExtremumKind::LocalMin),
            Some(Ordering::Less) => Some(ExtremumKind::LocalMax),
            _ => rational_sign_change(first, var, point, &critical_neighbors),
        };
        if let Some(kind) = kind
            && let Some(value) = value_at(function, var, point)
        {
            extrema.push(Extremum {
                kind,
                x: point.clone(),
                y: value.to_expr(),
            });
        }
    }
    Ok((critical, inflections, extrema))
}

/// Exact local one-sided derivative classification at an `abs` corner.
fn local_corner_extremum(function: &Expr, var: &SymbolId, point: &Expr) -> Option<ExtremumKind> {
    let fl = local_abs_branch(function, var, point, false, 0)?;
    let fr = local_abs_branch(function, var, point, true, 0)?;
    let sl = branch_slope_sign(&fl, var, point, false)?;
    let sr = branch_slope_sign(&fr, var, point, true)?;
    match (sl, sr) {
        (Ordering::Less, Ordering::Greater) => Some(ExtremumKind::LocalMin),
        (Ordering::Greater, Ordering::Less) => Some(ExtremumKind::LocalMax),
        _ => None,
    }
}

fn branch_slope_sign(branch: &Expr, var: &SymbolId, point: &Expr, right: bool) -> Option<Ordering> {
    let mut current = branch.clone();
    for order in 1..=4usize {
        current = super::deriv_rules::differentiate(&current, var).ok()?.0;
        let sign = sign_at(&current, var, point)?;
        if sign == Ordering::Equal {
            continue;
        }
        return Some(if !right && order % 2 == 0 {
            sign.reverse()
        } else {
            sign
        });
    }
    None
}

pub(super) fn local_abs_branch(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    right: bool,
    depth: usize,
) -> Option<Expr> {
    if depth > 64 {
        return None;
    }
    let next = depth + 1;
    match expr {
        Expr::Func(crate::ast::FuncKind::Abs, args) if args.len() == 1 => {
            let inner = local_abs_branch(&args[0], var, point, right, next)?;
            let sign = local_expr_sign(&inner, var, point, right)?;
            Some(if sign == Ordering::Less {
                Expr::mul(vec![Expr::int(-1), inner])
            } else {
                inner
            })
        }
        Expr::Add(items) => items
            .iter()
            .map(|i| local_abs_branch(i, var, point, right, next))
            .collect::<Option<Vec<_>>>()
            .map(Expr::add),
        Expr::Mul(items) => items
            .iter()
            .map(|i| local_abs_branch(i, var, point, right, next))
            .collect::<Option<Vec<_>>>()
            .map(Expr::mul),
        Expr::Pow(b, e) => Some(Expr::pow(
            local_abs_branch(b, var, point, right, next)?,
            local_abs_branch(e, var, point, right, next)?,
        )),
        Expr::Func(kind, args) => args
            .iter()
            .map(|a| local_abs_branch(a, var, point, right, next))
            .collect::<Option<Vec<_>>>()
            .map(|a| Expr::func(*kind, a)),
        other => Some(other.clone()),
    }
}

pub(super) fn local_expr_sign(
    expr: &Expr,
    var: &SymbolId,
    point: &Expr,
    right: bool,
) -> Option<Ordering> {
    let mut current = expr.clone();
    for order in 0..=4usize {
        let sign = sign_at(&current, var, point)?;
        if sign != Ordering::Equal {
            return Some(if !right && order % 2 == 1 {
                sign.reverse()
            } else {
                sign
            });
        }
        current = super::deriv_rules::differentiate(&current, var).ok()?.0;
    }
    None
}

/// Finds exact roots of single-`abs`/`sign` piecewise polynomial sums like `|x| - 2x^2` or `sign(x) - 4x`.
pub(super) fn piecewise_abs_roots(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<Vec<Expr>>, Unsupported> {
    if let Some(pair) = crate::poly::unipoly::Distances::parse(expr, var).filter(|p| p.opposite) {
        let [a, b] = pair.centers;
        let mid = a
            .checked_add(&b)
            .and_then(|v| v.checked_div(&crate::num::Rat::from_i64(2)))
            .map_err(crate::canon::eval::to_unsupported)?;
        return Ok(Some(vec![crate::canon::eval::rat_to_expr(&mid)]));
    }
    let mut target: Option<Expr> = None;
    if !single_piecewise_arg(expr, var, &mut target) {
        return Ok(None);
    }
    let Some(arg) = target else {
        return Ok(None);
    };
    let mut out = Vec::new();
    for (sign_val, ord) in [(1i64, Ordering::Greater), (-1i64, Ordering::Less)] {
        let branch = replace_piecewise(expr, &arg, sign_val);
        let Some(form) = crate::poly::rational::extract_rational(&branch, var)? else {
            return Ok(None);
        };
        for root in roots_from_poly(&form.numer)? {
            if sign_at(&arg, var, &root) == Some(ord) {
                out.push(root);
            }
        }
    }
    Ok(Some(out))
}

fn single_piecewise_arg(expr: &Expr, var: &SymbolId, slot: &mut Option<Expr>) -> bool {
    match expr {
        Expr::Func(crate::ast::FuncKind::Abs | crate::ast::FuncKind::Sign, args)
            if args.len() == 1 && args[0].free_symbols().contains(var) =>
        {
            match slot {
                None => {
                    *slot = Some(args[0].clone());
                    true
                }
                Some(existing) => existing == &args[0],
            }
        }
        Expr::Add(items) | Expr::Mul(items) | Expr::Func(_, items) => items
            .iter()
            .all(|item| single_piecewise_arg(item, var, slot)),
        Expr::Pow(b, e) => single_piecewise_arg(b, var, slot) && single_piecewise_arg(e, var, slot),
        _ => true,
    }
}

fn replace_piecewise(expr: &Expr, arg: &Expr, sign_val: i64) -> Expr {
    match expr {
        Expr::Func(crate::ast::FuncKind::Abs, args) if args.len() == 1 && &args[0] == arg => {
            if sign_val < 0 {
                Expr::mul(vec![Expr::int(-1), arg.clone()])
            } else {
                arg.clone()
            }
        }
        Expr::Func(crate::ast::FuncKind::Sign, args) if args.len() == 1 && &args[0] == arg => {
            Expr::int(sign_val)
        }
        Expr::Add(items) => Expr::add(
            items
                .iter()
                .map(|i| replace_piecewise(i, arg, sign_val))
                .collect(),
        ),
        Expr::Mul(items) => Expr::mul(
            items
                .iter()
                .map(|i| replace_piecewise(i, arg, sign_val))
                .collect(),
        ),
        Expr::Pow(b, e) => Expr::pow(
            replace_piecewise(b, arg, sign_val),
            replace_piecewise(e, arg, sign_val),
        ),
        Expr::Func(k, args) => Expr::func(
            *k,
            args.iter()
                .map(|a| replace_piecewise(a, arg, sign_val))
                .collect(),
        ),
        other => other.clone(),
    }
}
