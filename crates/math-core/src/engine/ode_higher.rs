//! Higher-order constant-coefficient ODEs and variation of parameters.

use crate::ast::{
    Completeness, Expr, FuncKind, MathConst, OdeForm, OdeSolution, RelOp, SymbolId, Unsupported,
};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::factor::factor_unipoly;
use crate::poly::unipoly::UniPoly;

use super::ode::{self, OdeProblem};
use super::ode_ivp;

/// Exact constant coefficients `a_0 ... a_n` and forcing `g(x)` of `sum a_k y^(k) = g(x)`.
pub(super) fn constant_coefficients_with_forcing(problem: &OdeProblem) -> Option<(Vec<Rat>, Expr)> {
    let mut rest = problem.equation.clone();
    let mut coeffs = vec![Rat::zero(); usize::from(problem.order) + 1];
    for current in (1..=problem.order).rev() {
        let (coefficient, tail) =
            ode::linear_form(&rest, &problem.dependent, &problem.independent, current)?;
        coeffs[usize::from(current)] = ode::rat(&coefficient)?;
        rest = Expr::rel(RelOp::Eq, tail, Expr::int(0));
    }
    let (constant, minus_forcing) = ode::split_linear(
        &ode::residual(&rest),
        &Expr::Symbol(problem.dependent.clone()),
    )?;
    coeffs[0] = ode::rat(&constant)?;
    if ode::contains_symbol(&minus_forcing, &problem.dependent) || coeffs.iter().all(Rat::is_zero) {
        return None;
    }
    coeffs.last().filter(|value| !value.is_zero())?;
    let forcing = canon(&Expr::mul(vec![Expr::int(-1), minus_forcing])).ok()?;
    Some((coeffs, forcing))
}

/// Solves a third- or fourth-order constant-coefficient ODE (homogeneous or forced).
pub(super) fn solve_higher(problem: &OdeProblem) -> Result<Option<OdeSolution>, Unsupported> {
    if !(3..=4).contains(&problem.order) {
        return Ok(None);
    }
    let Some((coeffs, forcing)) = constant_coefficients_with_forcing(problem) else {
        return Ok(None);
    };
    let poly = UniPoly::from_coeffs(coeffs.clone())
        .map_err(|_| Unsupported::OutOfScope("ode_order_budget"))?;
    let factorization = factor_unipoly(&poly)?;
    let mut next = 0u8;
    let mut terms = Vec::new();
    for factor in factorization.factors {
        match factor.poly.degree() {
            None | Some(0) => {}
            Some(1) => {
                let root = factor
                    .poly
                    .coeff(0)
                    .neg_val()
                    .checked_div(&factor.poly.coeff(1))
                    .map_err(ode_ivp::num_error)?;
                push_linear(
                    &mut terms,
                    &problem.independent,
                    ode::number(&root),
                    factor.multiplicity,
                    &mut next,
                );
            }
            Some(2) => push_quadratic(
                &mut terms,
                &problem.independent,
                &factor.poly,
                factor.multiplicity,
                &mut next,
            )?,
            Some(_) => return Err(Unsupported::OutOfScope("ode_higher_order_factor")),
        }
    }
    if terms.is_empty() {
        return Ok(None);
    }
    if !ode::is_zero(&forcing) {
        let Some(yp) = higher_particular(&poly, &forcing, &problem.independent)? else {
            return Ok(None);
        };
        terms.push(yp);
    }
    let constants = (0..next).map(constant_name).collect();
    let value = canon(&Expr::add(terms))?;
    Ok(Some(solution(problem, value, constants)))
}

fn push_linear(
    terms: &mut Vec<Expr>,
    var: &SymbolId,
    root: Expr,
    multiplicity: u32,
    next: &mut u8,
) {
    let x = Expr::Symbol(var.clone());
    let mut polynomial = Vec::new();
    for index in 0..multiplicity {
        polynomial.push(Expr::mul(vec![
            Expr::Symbol(constant_name(*next)),
            Expr::pow(x.clone(), Expr::int(i64::from(index))),
        ]));
        *next += 1;
    }
    let envelope = Expr::pow(Expr::constant(MathConst::E), Expr::mul(vec![root, x]));
    terms.push(Expr::mul(vec![envelope, Expr::add(polynomial)]));
}

fn push_quadratic(
    terms: &mut Vec<Expr>,
    var: &SymbolId,
    poly: &UniPoly,
    multiplicity: u32,
    next: &mut u8,
) -> Result<(), Unsupported> {
    let a = poly.coeff(2);
    let b = poly.coeff(1);
    let c = poly.coeff(0);
    let disc = ode_ivp::sub(
        &ode_ivp::mul(&b, &b)?,
        &ode_ivp::mul(&ode_ivp::mul(&a, &c)?, &Rat::from_i64(4))?,
    )?;
    if disc.is_negative() {
        push_damped(terms, var, &a, &b, &disc, multiplicity, next)?;
        return Ok(());
    }
    let root = ode_ivp::sqrt_expr(&disc)?;
    let two_a = ode_ivp::mul(&a, &Rat::from_i64(2))?;
    let inverse = ode_ivp::recip(&two_a)?;
    for sign in [1, -1] {
        let numerator = if sign == 1 {
            Expr::add(vec![ode::number(&b.neg_val()), root.clone()])
        } else {
            Expr::add(vec![
                ode::number(&b.neg_val()),
                Expr::mul(vec![Expr::int(-1), root.clone()]),
            ])
        };
        let root = Expr::mul(vec![ode::number(&inverse), numerator]);
        push_linear(terms, var, root, multiplicity, next);
    }
    Ok(())
}

fn push_damped(
    terms: &mut Vec<Expr>,
    var: &SymbolId,
    a: &Rat,
    b: &Rat,
    disc: &Rat,
    multiplicity: u32,
    next: &mut u8,
) -> Result<(), Unsupported> {
    let two_a = ode_ivp::mul(a, &Rat::from_i64(2))?;
    let alpha = ode_ivp::div(&b.neg_val(), &two_a)?;
    let beta = Expr::mul(vec![
        ode::number(&ode_ivp::recip(&two_a)?),
        ode_ivp::sqrt_expr(&disc.neg_val())?,
    ]);
    let x = Expr::Symbol(var.clone());
    let mut cosine = Vec::new();
    let mut sine = Vec::new();
    for index in 0..multiplicity {
        let power = Expr::pow(x.clone(), Expr::int(i64::from(index)));
        cosine.push(Expr::mul(vec![
            Expr::Symbol(constant_name(*next)),
            power.clone(),
            Expr::func(
                FuncKind::Cos,
                vec![Expr::mul(vec![beta.clone(), x.clone()])],
            ),
        ]));
        *next += 1;
        sine.push(Expr::mul(vec![
            Expr::Symbol(constant_name(*next)),
            power,
            Expr::func(
                FuncKind::Sin,
                vec![Expr::mul(vec![beta.clone(), x.clone()])],
            ),
        ]));
        *next += 1;
    }
    let envelope = Expr::pow(
        Expr::constant(MathConst::E),
        Expr::mul(vec![ode::number(&alpha), x]),
    );
    terms.push(Expr::mul(vec![
        envelope,
        Expr::add(vec![Expr::add(cosine), Expr::add(sine)]),
    ]));
    Ok(())
}

fn constant_name(index: u8) -> SymbolId {
    SymbolId::new(format!("C{}", index + 1))
}

fn solution(problem: &OdeProblem, value: Expr, constants: Vec<SymbolId>) -> OdeSolution {
    OdeSolution {
        dependent_var: problem.dependent.clone(),
        independent_var: problem.independent.clone(),
        form: OdeForm::Explicit,
        relation: Expr::rel(RelOp::Eq, Expr::Symbol(problem.dependent.clone()), value),
        constants,
        singular_solutions: Vec::new(),
        excluded_values: Vec::new(),
        completeness: Completeness::SoundOnly,
    }
}

/// Undetermined-coefficients particular solution for `P(D) y = sum c * x^k * e^(alpha*x)`
/// (including polynomials, exponentials, `sinh`, `cosh`, and resonant multiplicity).
fn higher_particular(
    poly: &UniPoly,
    forcing: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let items: &[Expr] = match forcing {
        Expr::Add(xs) => xs,
        other => core::slice::from_ref(other),
    };
    let mut out = Vec::new();
    for item in items {
        let Some(part) = item_particular(poly, item, var)? else {
            return Ok(None);
        };
        out.push(part);
    }
    Ok(Some(canon(&Expr::add(out))?))
}

type ForcingTerm = (Rat, usize, Rat, Option<(FuncKind, Rat)>);

fn parse_forcing_term(item: &Expr, var: &SymbolId) -> Result<Option<ForcingTerm>, Unsupported> {
    let factors: &[Expr] = match item {
        Expr::Mul(xs) => xs,
        other => core::slice::from_ref(other),
    };
    let (mut coeff, mut power, mut alpha, mut hyp) = (Rat::one(), 0usize, Rat::zero(), None);
    for f in factors {
        if !ode::contains_symbol(f, var) {
            let Some(r) = ode::rat(f) else {
                return Ok(None);
            };
            coeff = ode_ivp::mul(&coeff, &r)?;
        } else if let Some((c, p)) = ode_ivp::split_power(f, var)
            && p.is_integer()
            && !p.is_negative()
            && let Some(k) = p.numer().to_i64().filter(|&k| k <= 4)
            && let Some(cr) = ode::rat(&c)
        {
            coeff = ode_ivp::mul(&coeff, &cr)?;
            power = power.saturating_add(k as usize);
        } else if let Expr::Pow(base, exp) = f
            && base.as_ref() == &Expr::constant(MathConst::E)
            && let Some(a) = super::ode_second::linear_slope(exp, var)?
        {
            alpha = ode_ivp::add(&alpha, &a)?;
        } else if let Expr::Func(k @ (FuncKind::Sinh | FuncKind::Cosh), args) = f
            && let [arg] = args.as_slice()
            && let Some(w) = super::ode_second::linear_slope(arg, var)?
            && hyp.is_none()
        {
            hyp = Some((*k, w));
        } else {
            return Ok(None);
        }
    }
    Ok(Some((coeff, power, alpha, hyp)))
}

fn item_particular(
    poly: &UniPoly,
    item: &Expr,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let Some((coeff, power, alpha, hyp)) = parse_forcing_term(item, var)? else {
        return Ok(None);
    };
    let x = Expr::Symbol(var.clone());
    let core = if let Some((kind, w)) = hyp {
        let half = ode_ivp::div(&coeff, &Rat::from_i64(2))?;
        let second = if kind == FuncKind::Cosh {
            half.clone()
        } else {
            half.neg_val()
        };
        let Some(p_plus) = poly_exp_factor(poly, &ode_ivp::add(&alpha, &w)?, power, &half, var)?
        else {
            return Ok(None);
        };
        let Some(p_minus) = poly_exp_factor(poly, &ode_ivp::sub(&alpha, &w)?, power, &second, var)?
        else {
            return Ok(None);
        };
        let arg = Expr::mul(vec![ode::number(&w), x.clone()]);
        Expr::add(vec![
            Expr::mul(vec![
                Expr::add(vec![p_plus.clone(), p_minus.clone()]),
                Expr::func(FuncKind::Cosh, vec![arg.clone()]),
            ]),
            Expr::mul(vec![
                Expr::add(vec![p_plus, Expr::mul(vec![Expr::int(-1), p_minus])]),
                Expr::func(FuncKind::Sinh, vec![arg]),
            ]),
        ])
    } else {
        let Some(poly_e) = poly_exp_factor(poly, &alpha, power, &coeff, var)? else {
            return Ok(None);
        };
        poly_e
    };
    if alpha.is_zero() {
        Ok(Some(canon(&core)?))
    } else {
        let env = Expr::pow(
            Expr::constant(MathConst::E),
            Expr::mul(vec![ode::number(&alpha), x]),
        );
        Ok(Some(canon(&Expr::mul(vec![core, env]))?))
    }
}

fn taylor_derivs(poly: &UniPoly, alpha: &Rat) -> Result<Vec<Rat>, Unsupported> {
    let order = poly.degree().unwrap_or(0);
    let mut derivs = Vec::with_capacity(order + 1);
    let mut cur = poly.clone();
    let mut fact = Rat::one();
    for r in 0..=order {
        if r > 0 {
            fact = ode_ivp::mul(&fact, &Rat::from_i64(r as i64))?;
        }
        derivs.push(ode_ivp::div(&cur.eval_rat(alpha)?, &fact)?);
        cur = cur.derivative()?;
    }
    Ok(derivs)
}

/// Solves `P(D)[e^(alpha*x) * q(x)] = coeff * x^deg * e^(alpha*x)`, returning `q(x)`.
fn poly_exp_factor(
    poly: &UniPoly,
    alpha: &Rat,
    deg: usize,
    coeff: &Rat,
    var: &SymbolId,
) -> Result<Option<Expr>, Unsupported> {
    let derivs = taylor_derivs(poly, alpha)?;
    let Some(m) = derivs.iter().position(|v| !v.is_zero()) else {
        return Ok(None);
    };
    let n = deg + 1;
    let mut mat = vec![vec![Rat::zero(); n]; n];
    for (row_idx, row) in mat.iter_mut().enumerate() {
        for (j, cell) in row.iter_mut().enumerate() {
            let exp_j = j + m;
            if exp_j < row_idx {
                continue;
            }
            let r = exp_j - row_idx;
            let Some(pr) = derivs.get(r).filter(|v| !v.is_zero()) else {
                continue;
            };
            if r < m {
                continue;
            }
            let mut fall = Rat::one();
            for t in 0..r {
                fall = ode_ivp::mul(&fall, &Rat::from_i64((exp_j - t) as i64))?;
            }
            let contrib = ode_ivp::mul(pr, &fall)?;
            *cell = ode_ivp::add(cell, &contrib)?;
        }
    }
    let mut rhs = vec![Rat::zero(); n];
    rhs[deg] = coeff.clone();
    let Some(sol) = super::ode_second::solve_linear(mat, rhs)? else {
        return Ok(None);
    };
    let x = Expr::Symbol(var.clone());
    let sum_terms: Vec<Expr> = sol
        .iter()
        .enumerate()
        .filter(|(_, c)| !c.is_zero())
        .map(|(j, c)| {
            let p = j + m;
            let mon = if p == 0 {
                Expr::int(1)
            } else {
                Expr::pow(x.clone(), Expr::int(p as i64))
            };
            Expr::mul(vec![ode::number(c), mon])
        })
        .collect();
    Ok(Some(canon(&Expr::add(sum_terms))?))
}
