//! Second-order particular-solution builders (undetermined coefficients).

use crate::ast::{Expr, FuncKind, MathConst, SymbolId, Unsupported};
use crate::canon::canon;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

use super::ode;
use super::ode_ivp;
use super::ode_second::{Coeffs, decompose, solve_linear};

pub(super) struct Components {
    pub(super) polynomial: UniPoly,
    pub(super) exponential: Vec<(Rat, Rat)>,
    pub(super) trigonometric: Vec<(Rat, Rat, Rat)>,
    pub(super) hyperbolic: Vec<(Rat, Rat, Rat)>,
}

pub(super) fn particular(coeffs: &Coeffs, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some(components) = decompose(&coeffs.forcing, var)? else {
        if let Some(p) = damped_trig_particular(coeffs, var)? {
            return Ok(Some(p));
        }
        return resonant::particular(coeffs, var);
    };
    let mut terms = Vec::new();
    let polynomial = polynomial_particular(coeffs, &components.polynomial, var)?;
    terms.push(polynomial);
    for (slope, coefficient) in &components.exponential {
        terms.push(exponential_particular(coeffs, slope, coefficient, var)?);
    }
    for (slope, cosine, sine) in &components.trigonometric {
        terms.push(trigonometric_particular(coeffs, slope, cosine, sine, var)?);
    }
    for (slope, cosh_c, sinh_c) in &components.hyperbolic {
        terms.push(hyperbolic_particular(coeffs, slope, cosh_c, sinh_c, var)?);
    }
    Ok(Some(canon(&Expr::add(terms))?))
}

#[path = "ode_resonant.rs"]
mod resonant;
pub(super) fn resonance(c: &Coeffs, x: &SymbolId) -> Option<(Rat, Rat)> {
    if let Some(parts) = decompose(&c.forcing, x).ok()? {
        let w = parts.trigonometric.first()?.0.clone();
        return (c.b.is_zero() && c.a.checked_mul(&w.checked_pow(2).ok()?).ok()? == c.c)
            .then_some((Rat::zero(), w));
    }
    resonant::frequencies(c, x)
}

fn polynomial_particular(
    coeffs: &Coeffs,
    polynomial: &UniPoly,
    var: &SymbolId,
) -> Result<Expr, Unsupported> {
    let Some(degree) = polynomial.degree() else {
        return Ok(Expr::int(0));
    };
    let shift = if coeffs.c.is_zero() {
        if coeffs.b.is_zero() { 2 } else { 1 }
    } else {
        0
    };
    let unknown = degree.saturating_add(1);
    let rows = degree.saturating_add(shift).saturating_add(1);
    let mut matrix = vec![vec![Rat::zero(); unknown]; rows];
    for column in 0..unknown {
        let power = column.saturating_add(shift);
        let k = Rat::from_i64(power as i64);
        add_entry(&mut matrix, power, column, &coeffs.c)?;
        if power > 0 {
            let value = ode_ivp::mul(&coeffs.b, &k)?;
            add_entry(&mut matrix, power - 1, column, &value)?;
        }
        if power > 1 {
            let value = ode_ivp::mul(
                &ode_ivp::mul(&coeffs.a, &k)?,
                &Rat::from_i64((power - 1) as i64),
            )?;
            add_entry(&mut matrix, power - 2, column, &value)?;
        }
    }
    let mut rhs = Vec::with_capacity(rows);
    for row in 0..rows {
        rhs.push(polynomial.coeff(row));
    }
    let Some(solution) = solve_linear(matrix, rhs)? else {
        return Ok(Expr::int(0));
    };
    let mut terms = Vec::new();
    for (column, value) in solution.iter().enumerate() {
        if value.is_zero() {
            continue;
        }
        let power = column.saturating_add(shift);
        let monomial = if power == 0 {
            Expr::int(1)
        } else {
            Expr::pow(Expr::Symbol(var.clone()), Expr::int(power as i64))
        };
        terms.push(Expr::mul(vec![ode::number(value), monomial]));
    }
    Ok(Expr::add(terms))
}

fn add_entry(
    matrix: &mut [Vec<Rat>],
    row: usize,
    column: usize,
    value: &Rat,
) -> Result<(), Unsupported> {
    let cell = &mut matrix[row][column];
    *cell = cell.checked_add(value).map_err(ode_ivp::num_error)?;
    Ok(())
}

fn exponential_factor(
    coeffs: &Coeffs,
    slope: &Rat,
    coefficient: &Rat,
    var: &SymbolId,
) -> Result<Expr, Unsupported> {
    let characteristic = ode_ivp::add(
        &ode_ivp::add(
            &ode_ivp::mul(&ode_ivp::mul(&coeffs.a, slope)?, slope)?,
            &ode_ivp::mul(&coeffs.b, slope)?,
        )?,
        &coeffs.c,
    )?;
    let (amplitude, multiplicity) = if !characteristic.is_zero() {
        (ode_ivp::div(coefficient, &characteristic)?, 0)
    } else {
        let derivative = ode_ivp::add(
            &ode_ivp::mul(&ode_ivp::mul(&coeffs.a, slope)?, &Rat::from_i64(2))?,
            &coeffs.b,
        )?;
        if derivative.is_zero() {
            (
                ode_ivp::div(coefficient, &ode_ivp::mul(&coeffs.a, &Rat::from_i64(2))?)?,
                2,
            )
        } else {
            (ode_ivp::div(coefficient, &derivative)?, 1)
        }
    };
    canon(&Expr::mul(vec![
        ode::number(&amplitude),
        Expr::pow(Expr::Symbol(var.clone()), Expr::int(multiplicity)),
    ]))
}

fn exponential_particular(
    coeffs: &Coeffs,
    slope: &Rat,
    coefficient: &Rat,
    var: &SymbolId,
) -> Result<Expr, Unsupported> {
    let factor = exponential_factor(coeffs, slope, coefficient, var)?;
    let exponential = Expr::pow(
        Expr::constant(MathConst::E),
        Expr::mul(vec![ode::number(slope), Expr::Symbol(var.clone())]),
    );
    canon(&Expr::mul(vec![factor, exponential]))
}

fn hyperbolic_particular(
    coeffs: &Coeffs,
    slope: &Rat,
    cosh_c: &Rat,
    sinh_c: &Rat,
    var: &SymbolId,
) -> Result<Expr, Unsupported> {
    let two = Rat::from_i64(2);
    let c_plus = ode_ivp::div(&ode_ivp::add(cosh_c, sinh_c)?, &two)?;
    let c_minus = ode_ivp::div(&ode_ivp::sub(cosh_c, sinh_c)?, &two)?;
    let p_plus = exponential_factor(coeffs, slope, &c_plus, var)?;
    let p_minus = exponential_factor(coeffs, &slope.neg_val(), &c_minus, var)?;
    let arg = Expr::mul(vec![ode::number(slope), Expr::Symbol(var.clone())]);
    let ch_term = Expr::mul(vec![
        Expr::add(vec![p_plus.clone(), p_minus.clone()]),
        Expr::func(FuncKind::Cosh, vec![arg.clone()]),
    ]);
    let sh_term = Expr::mul(vec![
        Expr::add(vec![p_plus, Expr::mul(vec![Expr::int(-1), p_minus])]),
        Expr::func(FuncKind::Sinh, vec![arg]),
    ]);
    canon(&Expr::add(vec![ch_term, sh_term]))
}

fn trigonometric_particular(
    coeffs: &Coeffs,
    slope: &Rat,
    cosine: &Rat,
    sine: &Rat,
    var: &SymbolId,
) -> Result<Expr, Unsupported> {
    let diagonal = ode_ivp::sub(
        &coeffs.c,
        &ode_ivp::mul(&ode_ivp::mul(&coeffs.a, slope)?, slope)?,
    )?;
    let cross = ode_ivp::mul(&coeffs.b, slope)?;
    let resonance = diagonal.is_zero() && cross.is_zero();
    let negative_cross = ode_ivp::mul(&cross, &Rat::from_i64(-1))?;
    let twice = ode_ivp::mul(&ode_ivp::mul(&coeffs.a, slope)?, &Rat::from_i64(2))?;
    let negative_twice = ode_ivp::mul(&twice, &Rat::from_i64(-1))?;
    let (matrix, multiplicity) = if resonance {
        (
            vec![
                vec![coeffs.b.clone(), twice],
                vec![negative_twice, coeffs.b.clone()],
            ],
            1,
        )
    } else {
        (
            vec![
                vec![diagonal.clone(), cross],
                vec![negative_cross, diagonal],
            ],
            0,
        )
    };
    let Some(solution) = solve_linear(matrix, vec![cosine.clone(), sine.clone()])? else {
        return Ok(Expr::int(0));
    };
    let inner = Expr::add(vec![
        Expr::mul(vec![
            ode::number(&solution[0]),
            Expr::func(
                FuncKind::Cos,
                vec![Expr::mul(vec![
                    ode::number(slope),
                    Expr::Symbol(var.clone()),
                ])],
            ),
        ]),
        Expr::mul(vec![
            ode::number(&solution[1]),
            Expr::func(
                FuncKind::Sin,
                vec![Expr::mul(vec![
                    ode::number(slope),
                    Expr::Symbol(var.clone()),
                ])],
            ),
        ]),
    ]);
    canon(&Expr::mul(vec![
        Expr::pow(Expr::Symbol(var.clone()), Expr::int(multiplicity)),
        inner,
    ]))
}

fn parse_damped_trig(
    expr: &Expr,
    var: &SymbolId,
) -> Result<Option<(Rat, Rat, FuncKind, Rat)>, Unsupported> {
    let Expr::Mul(items) = expr else {
        return Ok(None);
    };
    let mut coeff = Rat::one();
    let mut alpha = None;
    let mut trig = None;
    for item in items {
        if !ode::contains_symbol(item, var) {
            let Some(r) = ode::rat(item) else {
                return Ok(None);
            };
            coeff = ode_ivp::mul(&coeff, &r)?;
        } else if let Expr::Pow(base, exp) = item
            && base.as_ref() == &Expr::constant(MathConst::E)
            && let Some(a) = super::ode_second::linear_slope(exp, var)?
        {
            if alpha.replace(a).is_some() {
                return Ok(None);
            }
        } else if let Expr::Func(k @ (FuncKind::Cos | FuncKind::Sin), args) = item
            && let [arg] = args.as_slice()
            && let Some(w) = super::ode_second::linear_slope(arg, var)?
        {
            if trig.replace((*k, w)).is_some() {
                return Ok(None);
            }
        } else {
            return Ok(None);
        }
    }
    Ok(alpha.zip(trig).map(|(a, (k, w))| (coeff, a, k, w)))
}

/// Non-resonant particular solution for `c * e^(alpha*x) * cos(w*x)` or `c * e^(alpha*x) * sin(w*x)`.
fn damped_trig_particular(coeffs: &Coeffs, var: &SymbolId) -> Result<Option<Expr>, Unsupported> {
    let Some((coeff, alpha, kind, w)) = parse_damped_trig(&coeffs.forcing, var)? else {
        return Ok(None);
    };
    let a2_w2 = ode_ivp::sub(&ode_ivp::mul(&alpha, &alpha)?, &ode_ivp::mul(&w, &w)?)?;
    let u = ode_ivp::add(
        &ode_ivp::add(
            &ode_ivp::mul(&coeffs.a, &a2_w2)?,
            &ode_ivp::mul(&coeffs.b, &alpha)?,
        )?,
        &coeffs.c,
    )?;
    let two_a_alpha = ode_ivp::mul(&ode_ivp::mul(&coeffs.a, &Rat::from_i64(2))?, &alpha)?;
    let v = ode_ivp::mul(&ode_ivp::add(&two_a_alpha, &coeffs.b)?, &w)?;
    let det = ode_ivp::add(&ode_ivp::mul(&u, &u)?, &ode_ivp::mul(&v, &v)?)?;
    if det.is_zero() {
        return Ok(None);
    }
    let (big_a, big_b) = if kind == FuncKind::Cos {
        (coeff, Rat::zero())
    } else {
        (Rat::zero(), coeff)
    };
    let c_coeff = ode_ivp::div(
        &ode_ivp::sub(&ode_ivp::mul(&u, &big_a)?, &ode_ivp::mul(&v, &big_b)?)?,
        &det,
    )?;
    let s_coeff = ode_ivp::div(
        &ode_ivp::add(&ode_ivp::mul(&v, &big_a)?, &ode_ivp::mul(&u, &big_b)?)?,
        &det,
    )?;
    let x = Expr::Symbol(var.clone());
    let env = Expr::pow(
        Expr::constant(MathConst::E),
        Expr::mul(vec![ode::number(&alpha), x.clone()]),
    );
    let angle = Expr::mul(vec![ode::number(&w), x]);
    let body = Expr::add(vec![
        Expr::mul(vec![
            ode::number(&c_coeff),
            Expr::func(FuncKind::Cos, vec![angle.clone()]),
        ]),
        Expr::mul(vec![
            ode::number(&s_coeff),
            Expr::func(FuncKind::Sin, vec![angle]),
        ]),
    ]);
    Ok(Some(canon(&Expr::mul(vec![env, body]))?))
}
