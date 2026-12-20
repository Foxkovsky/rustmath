//! Radical-equation isolation, squaring and extraneous-root filtering.

use core::cmp::Ordering;

use crate::ast::{Constraint, Expr, FuncKind, RelOp, Root, Step, SymbolId, Unsupported};
use crate::canon::eval::as_rat;
use crate::canon::{canon, canon_expand};
use crate::num::Rat;

use super::m2_radical_filter::{product_sqrt, scaled_nth_root};

/// Verified roots plus rejected extraneous candidates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RadicalSolution {
    /// Roots satisfying the original radical equation.
    pub(crate) kept: Vec<Root>,
    /// Candidates rejected by the original equation or its domain.
    pub(crate) discarded: Vec<Expr>,
}

/// One raise-both-sides rewrite, or a decision to skip it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Raise {
    /// The equation is already refuted without raising.
    Skip,
    /// Non-equivalent squaring that a later domain filter must close.
    Implication(Expr),
    /// Odd roots are injective, so the rewrite is an equivalence.
    Injective(Expr),
}

pub(super) enum Form {
    SingleSqrt {
        radicand: Expr,
        other: Expr,
    },
    TwoSqrt {
        first: Expr,
        second: Expr,
        other: Expr,
        minus: bool,
    },
    Root {
        degree: i64,
        radicand: Expr,
        other: Expr,
    },
    ProductSqrt {
        factor: Expr,
        radicand: Expr,
    },
    SquaredSqrt {
        poly: Expr,
        radicands: Vec<Expr>,
    },
    Extended(super::radical_eq_ext::ExtForm),
}

/// Collects every required radicand guard of the equation.
pub(crate) fn radical_guards(problem: &Expr, var: &SymbolId) -> Vec<Constraint> {
    expression_guards(problem, var)
}

/// Collects every required radicand guard of an arbitrary relation or expression.
pub(crate) fn expression_guards(expr: &Expr, var: &SymbolId) -> Vec<Constraint> {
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
            for arg in args {
                collect_guards(arg, var, guards);
            }
        }
        Expr::Func(FuncKind::Root, args) => {
            if let [degree, radicand] = args.as_slice()
                && int_of(degree).is_none_or(|value| value % 2 == 0)
                && radicand.free_symbols().contains(var)
            {
                push_guard(guards, Constraint::non_negative(radicand.clone()));
            }
            for arg in args {
                collect_guards(arg, var, guards);
            }
        }
        Expr::Func(_, args) => {
            for arg in args {
                collect_guards(arg, var, guards);
            }
        }
        Expr::Add(items) | Expr::Mul(items) => {
            for item in items {
                collect_guards(item, var, guards);
            }
        }
        Expr::Rel(_, left, right) => {
            collect_guards(left, var, guards);
            collect_guards(right, var, guards);
        }
        Expr::Pow(base, exp) => {
            if let Some(r) = as_rat(exp).or_else(|| canon(exp).ok().and_then(|c| as_rat(&c)))
                && r.denom().to_i64().is_some_and(|d| d >= 2 && d % 2 == 0)
                && base.free_symbols().contains(var)
            {
                push_guard(guards, Constraint::non_negative(base.as_ref().clone()));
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

/// Parses `sqrt(A) = B`, `sqrt(A) + sqrt(B) = C`, or `root(n, A) = B`.
fn parse(problem: &Expr) -> Option<Form> {
    let (left, right) = equation_parts(problem)?;
    if super::radical_eq_ext::has_abs(left) || super::radical_eq_ext::has_abs(right) {
        return super::radical_eq_ext::parse_extended(left, right);
    }
    parse_side(left, right)
        .or_else(|| parse_side(right, left))
        .or_else(|| super::m2_radical_filter::parse_squared_sqrt(left, right))
        .or_else(|| super::radical_eq_ext::parse_extended(left, right))
}

pub(super) fn parse_branch(problem: &Expr) -> Option<Form> {
    parse(problem)
}

pub(super) fn target_for_branch(problem: &Expr) -> Result<Option<Expr>, Unsupported> {
    let Some(form) = parse(problem) else {
        return Ok(None);
    };
    target_polynomial(&form)
}

use super::alg_eq::{self, difference, equation_parts};

fn parse_side(left: &Expr, right: &Expr) -> Option<Form> {
    if let Some((coeff, radicand)) = scaled_sqrt(left) {
        let other = scale_by_inv(right.clone(), &coeff)?;
        if other.free_symbols().is_empty()
            || !super::classify_helpers::contains_any_radical(&other)
            || scaled_sqrt(&other).is_some()
        {
            return Some(Form::SingleSqrt { radicand, other });
        }
    }
    if let Some((coeff, degree, radicand)) = scaled_nth_root(left)
        && (right.free_symbols().is_empty()
            || !super::classify_helpers::contains_any_radical(right))
    {
        return Some(Form::Root {
            degree,
            radicand,
            other: scale_by_inv(right.clone(), &coeff)?,
        });
    }
    if matches!(right, Expr::Int(v) if v.is_zero())
        && let Some((factor, radicand)) = product_sqrt(left)
    {
        return Some(Form::ProductSqrt { factor, radicand });
    }
    match left {
        Expr::Add(items) => isolate_terms(items, right),
        _ => None,
    }
}

fn negate(expr: &Expr) -> Expr {
    Expr::mul(vec![Expr::int(-1), expr.clone()])
}

/// Splits an additive side into scaled square roots and remaining terms.
fn isolate_terms(items: &[Expr], right: &Expr) -> Option<Form> {
    let mut radicals: Vec<(Rat, Expr)> = Vec::new();
    let mut nth: Option<(Rat, i64, Expr)> = None;
    let mut rest = Vec::new();
    for item in items {
        if let Some((coeff, radicand)) = scaled_sqrt(item) {
            radicals.push((coeff, radicand));
        } else if let Some(root_term) = scaled_nth_root(item) {
            if nth.is_some() {
                return None;
            }
            nth = Some(root_term);
        } else {
            rest.push(item.clone());
        }
    }
    let mut terms = vec![right.clone()];
    terms.extend(rest.iter().map(negate));
    let other = Expr::add(terms);
    if let Some((coeff, degree, radicand)) = nth {
        return radicals.is_empty().then(|| {
            Some(Form::Root {
                degree,
                radicand,
                other: scale_by_inv(other, &coeff)?,
            })
        })?;
    }
    match radicals.as_slice() {
        [(coeff, radicand)]
            if other.free_symbols().is_empty()
                || !super::classify_helpers::contains_any_radical(&other) =>
        {
            Some(Form::SingleSqrt {
                radicand: radicand.clone(),
                other: scale_by_inv(other, coeff)?,
            })
        }
        [(c1, first), (c2, second)] if c1.is_one() && (c2.is_one() || c2.neg_val().is_one()) => {
            Some(Form::TwoSqrt {
                first: first.clone(),
                second: second.clone(),
                other,
                minus: c2.is_negative(),
            })
        }
        [(c1, first), (c2, second)] if c1.neg_val().is_one() && c2.is_one() => {
            Some(Form::TwoSqrt {
                first: second.clone(),
                second: first.clone(),
                other,
                minus: true,
            })
        }
        _ => None,
    }
}

pub(super) fn scaled_sqrt(expr: &Expr) -> Option<(Rat, Expr)> {
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && args.len() == 1
    {
        return Some((Rat::one(), args[0].clone()));
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let mut coeff = Rat::one();
    let mut const_rad_scale = Rat::one();
    let mut radicand: Option<&Expr> = None;
    for item in items {
        if let Some(val) = as_rat(item) {
            coeff = coeff.checked_mul(&val).ok()?;
        } else if let Expr::Func(FuncKind::Sqrt, args) = item
            && args.len() == 1
        {
            if args[0].free_symbols().is_empty()
                && let Some(val) = as_rat(&args[0])
                && val.is_positive()
            {
                const_rad_scale = const_rad_scale.checked_mul(&val).ok()?;
            } else {
                if radicand.is_some() {
                    return None;
                }
                radicand = Some(&args[0]);
            }
        } else {
            return None;
        }
    }
    let rad = radicand?;
    if coeff.is_zero() {
        return None;
    }
    let combined = if const_rad_scale.is_one() {
        rad.clone()
    } else {
        canon(&Expr::mul(vec![
            super::poly_extract::rat_expr(&const_rad_scale),
            rad.clone(),
        ]))
        .ok()?
    };
    Some((coeff, combined))
}

fn scale_by_inv(expr: Expr, coeff: &Rat) -> Option<Expr> {
    if coeff.is_one() {
        return Some(expr);
    }
    let inv = Rat::one().checked_div(coeff).ok()?;
    canon(&Expr::mul(vec![Expr::Rat(inv), expr])).ok()
}

fn int_of(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(value) => value.to_i64(),
        _ => None,
    }
}

/// Returns the polynomial whose roots are the candidates after raising.
fn target_polynomial(form: &Form) -> Result<Option<Expr>, Unsupported> {
    match form {
        Form::SingleSqrt { radicand, other } => {
            if let Some((coeff, rhs_rad)) = scaled_sqrt(other) {
                let sq = coeff
                    .checked_mul(&coeff)
                    .map_err(super::poly_extract::num_error)?;
                let rhs = if sq.is_one() {
                    rhs_rad
                } else {
                    Expr::mul(vec![super::poly_extract::rat_expr(&sq), rhs_rad])
                };
                return Ok(Some(difference(radicand, &rhs)));
            }
            Ok(Some(difference(
                radicand,
                &Expr::pow(other.clone(), Expr::int(2)),
            )))
        }
        Form::TwoSqrt {
            first,
            second,
            other,
            minus: _,
        } => {
            let square = Expr::pow(other.clone(), Expr::int(2));
            let inner = Expr::add(vec![
                first.clone(),
                Expr::mul(vec![Expr::int(-1), second.clone()]),
                Expr::mul(vec![Expr::int(-1), square.clone()]),
            ]);
            let left = Expr::pow(inner, Expr::int(2));
            let right = Expr::mul(vec![Expr::int(4), second.clone(), square]);
            Ok(Some(difference(&left, &right)))
        }
        Form::Root {
            degree,
            radicand,
            other,
        } => {
            let degree =
                u32::try_from(*degree).map_err(|_| Unsupported::OutOfScope("nested_radicals"))?;
            let power = Expr::pow(other.clone(), Expr::int(i64::from(degree)));
            Ok(Some(difference(radicand, &power)))
        }
        Form::ProductSqrt { factor, radicand } => Ok(Some(Expr::mul(vec![
            Expr::pow(factor.clone(), Expr::int(2)),
            radicand.clone(),
        ]))),
        Form::SquaredSqrt { poly, .. } => Ok(Some(poly.clone())),
        Form::Extended(ext) => super::radical_eq_ext::target_polynomial(ext),
    }
}

/// Builds the raise-both-sides step for the classified radical equation.
///
/// # Errors
///
/// Returns `"nested_radicals"` for unsupported radical shapes.
pub(crate) fn raise_both_sides(problem: &Expr, _var: &SymbolId) -> Result<Raise, Unsupported> {
    let Some(form) = parse(problem) else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    if refuted_without_raising(&form)? {
        return Ok(Raise::Skip);
    }
    if let Form::Root {
        degree,
        radicand,
        other,
    } = &form
        && *degree % 2 != 0
    {
        if !(3..=8).contains(degree) {
            return Err(Unsupported::OutOfScope("nested_radicals"));
        }
        let power = canon(&Expr::pow(other.clone(), Expr::int(*degree)))?;
        return Ok(Raise::Injective(Expr::rel(
            RelOp::Eq,
            radicand.clone(),
            power,
        )));
    }
    let Some(target) = target_polynomial(&form)? else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    Ok(Raise::Implication(Expr::rel(
        RelOp::Eq,
        canon_expand(&target)?,
        Expr::int(0),
    )))
}

/// Builds verified substeps refining the raise rewrite `before -> after`.
pub(crate) fn raise_substeps(
    problem: &Expr,
    var: &SymbolId,
    before: &Expr,
    after: &Expr,
) -> Vec<Step> {
    let Some(form) = parse(problem) else {
        return Vec::new();
    };
    super::m2_radical_steps::raise_substeps(problem, var, &form, before, after)
}

fn refuted_without_raising(form: &Form) -> Result<bool, Unsupported> {
    let other = match form {
        Form::SingleSqrt { other, .. } => other,
        Form::TwoSqrt {
            minus: false,
            other,
            ..
        } => other,
        Form::TwoSqrt { minus: true, .. } => return Ok(false),
        Form::Root { degree, other, .. } => {
            if *degree % 2 != 0 {
                return Ok(false);
            }
            other
        }
        Form::ProductSqrt { .. } | Form::SquaredSqrt { .. } | Form::Extended(_) => {
            return Ok(false);
        }
    };
    Ok(super::m2_radical_filter::constant_sign(other)? == Some(Ordering::Less))
}

/// Solves the raised polynomial and filters every candidate.
///
/// # Errors
///
/// Returns `"nested_radicals"` when a root is not exactly representable.
pub(crate) fn radical_solution(
    problem: &Expr,
    var: &SymbolId,
) -> Result<RadicalSolution, Unsupported> {
    let Some(form) = parse(problem) else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    if refuted_without_raising(&form)? {
        return Ok(RadicalSolution {
            kept: Vec::new(),
            discarded: Vec::new(),
        });
    }
    let Some(target) = target_polynomial(&form)? else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    let Some(poly) = alg_eq::expression_unipoly(&target, var)? else {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    };
    if poly.is_zero() {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    }
    let extraction = alg_eq::real_roots(&poly)?;
    if extraction.unresolved_real {
        return Err(Unsupported::OutOfScope("nested_radicals"));
    }
    let mut kept = Vec::new();
    let mut discarded = Vec::new();
    for (expr, multiplicity) in extraction.roots {
        if super::m2_radical_filter::satisfies_form(&form, problem, var, &expr)? {
            kept.push(Root { expr, multiplicity });
        } else {
            discarded.push(expr);
        }
    }
    discarded.sort();
    discarded.dedup();
    Ok(RadicalSolution { kept, discarded })
}
