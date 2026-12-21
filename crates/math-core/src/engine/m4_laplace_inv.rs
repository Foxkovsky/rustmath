//! Inverse Laplace transform via full real partial fractions over `Q`.
#![forbid(unsafe_code)]

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::factor::factor_unipoly;
use crate::poly::rational::extract_rational;
use crate::poly::unipoly::UniPoly;

use super::m4_laplace::num_error;
use super::ode;
use super::ode_ivp;
use super::systems::rref;

pub(super) fn inverse_transform(
    body: &Expr,
    s: &SymbolId,
    t: &SymbolId,
) -> Result<Expr, Unsupported> {
    if let Expr::Add(items) = body {
        let terms = items
            .iter()
            .map(|item| inverse_transform(item, s, t))
            .collect::<Result<Vec<_>, _>>()?;
        return canon(&Expr::add(terms));
    }
    inverse_rational(body, s, t)
}

fn inverse_rational(body: &Expr, s: &SymbolId, t: &SymbolId) -> Result<Expr, Unsupported> {
    let Some(form) = extract_rational(body, s)? else {
        return Err(Unsupported::OutOfScope("laplace_inverse_form"));
    };
    let Some(deg_den) = form.denom.degree() else {
        return Err(Unsupported::OutOfScope("laplace_inverse_form"));
    };
    if deg_den == 0 || form.numer.degree().is_some_and(|d| d >= deg_den) {
        return Err(Unsupported::OutOfScope("laplace_inverse_form"));
    }
    if form.numer.is_zero() {
        return Ok(Expr::int(0));
    }
    // Scale numerator and denominator so denom is monic.
    let lead = form.denom.coeff(deg_den);
    let inv_lead = lead.checked_recip().map_err(num_error)?;
    let numer = scale_poly(&form.numer, &inv_lead)?;
    let denom = scale_poly(&form.denom, &inv_lead)?;
    let factors = factor_unipoly(&denom)?;
    let mut linears = Vec::new();
    let mut quadratics = Vec::new();
    for factor in &factors.factors {
        match factor.poly.degree() {
            Some(1) if factor.poly.coeff(1).is_one() => {
                for p in 1..=factor.multiplicity {
                    linears.push((factor.poly.clone(), p));
                }
            }
            Some(2) if factor.poly.coeff(2).is_one() && factor.multiplicity <= 3 => {
                for p in 1..=factor.multiplicity {
                    quadratics.push((factor.poly.clone(), p));
                }
            }
            Some(0) | None => {}
            _ => return Err(Unsupported::OutOfScope("laplace_inverse_form")),
        }
    }
    if linears.len() + 2 * quadratics.len() != deg_den {
        return Err(Unsupported::OutOfScope("laplace_inverse_form"));
    }
    let columns = basis_columns(&denom, &linears, &quadratics)?;
    let solution = solve_pf_system(&numer, &columns, deg_den)?;
    render_inverse(&linears, &quadratics, &solution, t)
}

fn scale_poly(poly: &UniPoly, factor: &Rat) -> Result<UniPoly, Unsupported> {
    let Some(deg) = poly.degree() else {
        return Ok(UniPoly::zero());
    };
    let mut coeffs = Vec::with_capacity(deg + 1);
    for i in 0..=deg {
        coeffs.push(poly.coeff(i).checked_mul(factor).map_err(num_error)?);
    }
    UniPoly::from_coeffs(coeffs)
}

fn basis_columns(
    denom: &UniPoly,
    linears: &[(UniPoly, u32)],
    quadratics: &[(UniPoly, u32)],
) -> Result<Vec<UniPoly>, Unsupported> {
    let mut columns = Vec::new();
    for (lin, power) in linears {
        let mut div = UniPoly::one();
        for _ in 0..*power {
            div = div.checked_mul(lin)?;
        }
        let (basis, _) = denom.checked_div_rem(&div)?;
        columns.push(basis);
    }
    let x = UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()])?;
    for (quad, power) in quadratics {
        let mut div = UniPoly::one();
        for _ in 0..*power {
            div = div.checked_mul(quad)?;
        }
        let (shared, _) = denom.checked_div_rem(&div)?;
        columns.push(shared.checked_mul(&x)?);
        columns.push(shared);
    }
    Ok(columns)
}

fn solve_pf_system(
    numer: &UniPoly,
    columns: &[UniPoly],
    degree: usize,
) -> Result<Vec<Rat>, Unsupported> {
    let mut rows = vec![vec![Rat::zero(); columns.len() + 1]; degree];
    for (r, row) in rows.iter_mut().enumerate() {
        for (c, col) in columns.iter().enumerate() {
            row[c] = col.coeff(r);
        }
        row[columns.len()] = numer.coeff(r);
    }
    let reduced = rref(rows, columns.len())?;
    if reduced.inconsistent || reduced.pivots.len() != columns.len() {
        return Err(Unsupported::OutOfScope("laplace_inverse_form"));
    }
    let mut sol = vec![Rat::zero(); columns.len()];
    for (r, &col) in reduced.pivots.iter().enumerate() {
        sol[col] = reduced.matrix[r][columns.len()].clone();
    }
    Ok(sol)
}

fn render_inverse(
    linears: &[(UniPoly, u32)],
    quadratics: &[(UniPoly, u32)],
    solution: &[Rat],
    t: &SymbolId,
) -> Result<Expr, Unsupported> {
    let mut terms = Vec::new();
    let mut idx = 0;
    for (lin, power) in linears {
        let coeff = &solution[idx];
        idx += 1;
        if coeff.is_zero() {
            continue;
        }
        let root = lin.coeff(0).neg_val();
        let mut fact = Rat::one();
        for k in 1..*power {
            fact = fact
                .checked_mul(&Rat::from_i64(i64::from(k)))
                .map_err(num_error)?;
        }
        let scale = coeff.checked_div(&fact).map_err(num_error)?;
        terms.push(Expr::mul(vec![
            ode::number(&scale),
            Expr::pow(Expr::Symbol(t.clone()), Expr::int(i64::from(*power) - 1)),
            envelope(&root, t),
        ]));
    }
    for (quad, power) in quadratics {
        let m = &solution[idx];
        let n = &solution[idx + 1];
        idx += 2;
        if m.is_zero() && n.is_zero() {
            continue;
        }
        terms.push(quadratic_power_inverse(m, n, quad, *power, t)?);
    }
    canon(&Expr::add(terms))
}

/// Exact inverse Laplace of `(m*s + n) / (s^2 + p*s + q)^power` for irreducible quadratic,
/// `power in 1..=3`, with `s^2 + p*s + q = (s - alpha)^2 + beta^2`.
fn quadratic_power_inverse(
    m: &Rat,
    n: &Rat,
    quad: &UniPoly,
    power: u32,
    t: &SymbolId,
) -> Result<Expr, Unsupported> {
    let p = quad.coeff(1);
    let q = quad.coeff(0);
    let two = Rat::from_i64(2);
    let four = Rat::from_i64(4);
    let disc = p
        .checked_mul(&p)
        .and_then(|p2| q.checked_mul(&four).and_then(|fq| p2.checked_sub(&fq)))
        .map_err(num_error)?;
    if !disc.is_negative() {
        return Err(Unsupported::OutOfScope("laplace_inverse_form"));
    }
    let alpha = p.neg_val().checked_div(&two).map_err(num_error)?;
    // Rewrite m*s + n = m*(s - alpha) + d, where d = n + m*alpha.
    let d = m
        .checked_mul(&alpha)
        .and_then(|ma| n.checked_add(&ma))
        .map_err(num_error)?;
    let b2 = disc.neg_val().checked_div(&four).map_err(num_error)?;
    let beta = canon(&Expr::mul(vec![
        ode::number(&two.checked_recip().map_err(num_error)?),
        ode_ivp::sqrt_expr(&disc.neg_val())?,
    ]))?;
    let t_e = Expr::Symbol(t.clone());
    let arg = Expr::mul(vec![beta.clone(), t_e.clone()]);
    let cos_bt = Expr::func(FuncKind::Cos, vec![arg.clone()]);
    let sin_bt = Expr::func(FuncKind::Sin, vec![arg]);
    let core = match power {
        1 => quad_pow1(m, &d, &beta, &cos_bt, &sin_bt),
        2 => quad_pow2(m, &d, &beta, &b2, &t_e, &cos_bt, &sin_bt)?,
        3 => quad_pow3(m, &d, &beta, &b2, &t_e, &cos_bt, &sin_bt)?,
        _ => return Err(Unsupported::OutOfScope("laplace_inverse_form")),
    };
    let env = envelope(&alpha, t);
    canon(&Expr::mul(vec![env, core]))
}

fn quad_pow1(m: &Rat, d: &Rat, beta: &Expr, cos_bt: &Expr, sin_bt: &Expr) -> Expr {
    Expr::add(vec![
        Expr::mul(vec![ode::number(m), cos_bt.clone()]),
        Expr::mul(vec![
            ode::number(d),
            Expr::pow(beta.clone(), Expr::int(-1)),
            sin_bt.clone(),
        ]),
    ])
}

fn quad_pow2(
    m: &Rat,
    d: &Rat,
    beta: &Expr,
    b2: &Rat,
    t: &Expr,
    cos_bt: &Expr,
    sin_bt: &Expr,
) -> Result<Expr, Unsupported> {
    // m*u/(u^2+b^2)^2 -> (m/(2*b)) * t * sin(b*t)
    // d/(u^2+b^2)^2   -> (d/(2*b^3)) * (sin(b*t) - b*t*cos(b*t))
    let two = Rat::from_i64(2);
    let m_half = m.checked_div(&two).map_err(num_error)?;
    let d_half_b2 = d
        .checked_div(&two.checked_mul(b2).map_err(num_error)?)
        .map_err(num_error)?;
    let inv_b = Expr::pow(beta.clone(), Expr::int(-1));
    let t_sin = Expr::mul(vec![
        ode::number(&m_half),
        inv_b.clone(),
        t.clone(),
        sin_bt.clone(),
    ]);
    let d_part = Expr::mul(vec![
        ode::number(&d_half_b2),
        Expr::add(vec![
            Expr::mul(vec![inv_b, sin_bt.clone()]),
            Expr::mul(vec![Expr::int(-1), t.clone(), cos_bt.clone()]),
        ]),
    ]);
    Ok(Expr::add(vec![t_sin, d_part]))
}

fn quad_pow3(
    m: &Rat,
    d: &Rat,
    beta: &Expr,
    b2: &Rat,
    t: &Expr,
    cos_bt: &Expr,
    sin_bt: &Expr,
) -> Result<Expr, Unsupported> {
    // m*u/(u^2+b^2)^3 -> (m/(8*b^3)) * (t*sin(b*t) - b*t^2*cos(b*t))
    // d/(u^2+b^2)^3   -> (d/(8*b^5)) * ((3 - b^2*t^2)*sin(b*t) - 3*b*t*cos(b*t))
    let eight = Rat::from_i64(8);
    let eight_b2 = eight.checked_mul(b2).map_err(num_error)?;
    let eight_b4 = eight_b2.checked_mul(b2).map_err(num_error)?;
    let m_scale = m.checked_div(&eight_b2).map_err(num_error)?;
    let d_scale = d.checked_div(&eight_b4).map_err(num_error)?;
    let inv_b = Expr::pow(beta.clone(), Expr::int(-1));
    let t2 = Expr::pow(t.clone(), Expr::int(2));
    let m_part = Expr::mul(vec![
        ode::number(&m_scale),
        Expr::add(vec![
            Expr::mul(vec![inv_b.clone(), t.clone(), sin_bt.clone()]),
            Expr::mul(vec![Expr::int(-1), t2.clone(), cos_bt.clone()]),
        ]),
    ]);
    let d_part = Expr::mul(vec![
        ode::number(&d_scale),
        Expr::add(vec![
            Expr::mul(vec![Expr::int(3), inv_b, sin_bt.clone()]),
            Expr::mul(vec![Expr::int(-1), beta.clone(), t2, sin_bt.clone()]),
            Expr::mul(vec![Expr::int(-3), t.clone(), cos_bt.clone()]),
        ]),
    ]);
    Ok(Expr::add(vec![m_part, d_part]))
}

fn envelope(root: &Rat, t: &SymbolId) -> Expr {
    Expr::pow(
        Expr::constant(MathConst::E),
        Expr::mul(vec![ode::number(root), Expr::Symbol(t.clone())]),
    )
}
