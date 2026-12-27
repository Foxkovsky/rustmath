//! Exact dense univariate polynomials over `Rat`.
//!
//! Coefficients are low-to-high with no trailing zeros; every entry point is
//! budget-checked and results above [`MAX_POLY_DEGREE`] are rejected cleanly.

use crate::ast::{Expr, SymbolId, Unsupported};
use crate::canon::eval::{as_int, rat_to_expr, to_unsupported};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::lcm;
#[path = "unipoly_coordinate.rs"]
pub(crate) mod coordinate;
#[path = "unipoly_mixed.rs"]
pub(crate) mod mixed;
#[path = "unipoly_series.rs"]
pub(crate) mod series;
pub(crate) fn affine_radical(e: &Expr, v: &SymbolId) -> Option<UniPoly> {
    use crate::ast::FuncKind;
    let base = match e {
        Expr::Pow(b, k) if **k == Expr::int(-1) => b.as_ref(),
        Expr::Mul(items) if matches!(items.as_slice(),[a,Expr::Pow(_,k)] if *a==Expr::int(1)&&**k==Expr::int(-1)) =>
        {
            let Expr::Pow(b, _) = &items[1] else {
                return None;
            };
            b.as_ref()
        }
        _ => e,
    };
    let arg = match base {
        Expr::Func(FuncKind::Sqrt, args) if args.len() == 1 => args.first()?,
        Expr::Func(FuncKind::Root, args) if args.len() == 2 && args[0] == Expr::int(3) => &args[1],
        _ => return None,
    };
    if !total_polynomial(arg) {
        return None;
    }
    UniPoly::from_expr(arg, v)
        .ok()?
        .filter(|p| p.degree() == Some(1))
}
#[path = "unipoly_sign.rs"]
pub(crate) mod sign;
/// Highest degree this representation accepts.
pub const MAX_POLY_DEGREE: usize = 8;

/// Exact real distances `±|x-a| ± |x-b|` with distinct centers.
pub(crate) struct Distances {
    pub expression: Expr,
    pub centers: [Rat; 2],
    pub opposite: bool,
}

impl Distances {
    pub fn parse(expr: &Expr, var: &SymbolId) -> Option<Self> {
        let Expr::Add(terms) = expr else { return None };
        let [first, second] = terms.as_slice() else {
            return None;
        };
        let (a, left, neg_a) = distance(first, var)?;
        let (b, right, neg_b) = distance(second, var)?;
        (a != b).then(|| Self {
            expression: Expr::add(vec![left, right]),
            centers: [a, b],
            opposite: neg_a != neg_b,
        })
    }
}

fn distance(term: &Expr, var: &SymbolId) -> Option<(Rat, Expr, bool)> {
    use crate::ast::FuncKind;
    let (inner, negative) = match term {
        Expr::Mul(items) => match items.as_slice() {
            [minus, value] | [value, minus] if *minus == Expr::int(-1) => (value, true),
            _ => return None,
        },
        _ => (term, false),
    };
    let Expr::Func(kind, args) = inner else {
        return None;
    };
    let (n, rad) = match (kind, args.as_slice()) {
        (FuncKind::Abs, [arg]) => (1, arg),
        (FuncKind::Sqrt, [arg]) => (2, arg),
        (FuncKind::Root, [Expr::Int(index), arg]) => {
            let d = index.to_i64()?;
            if !matches!(d, 2 | 4 | 6 | 8) {
                return None;
            }
            (d, arg)
        }
        _ => return None,
    };
    if !total_polynomial(rad) {
        return None;
    }
    let p = UniPoly::from_expr(rad, var).ok()??;
    if p.degree()? != n as usize {
        return None;
    }
    // The penultimate coefficient identifies the only possible shift; check every coefficient.
    let shift = p
        .coeff(n as usize - 1)
        .checked_div(&Rat::from_i64(n))
        .ok()?;
    let line = UniPoly::from_coeffs(vec![shift.clone(), Rat::one()]).ok()?;
    if pow_bounded(&line, n as u32).ok()?? != p {
        return None;
    }
    let abs = Expr::func(FuncKind::Abs, vec![line.to_expr(var)]);
    let signed = if negative {
        Expr::mul(vec![Expr::int(-1), abs])
    } else {
        abs
    };
    Some((shift.neg_val(), signed, negative))
}

pub(crate) fn total_polynomial(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_) | Expr::Rat(_) | Expr::Symbol(_) => true,
        Expr::Add(v) | Expr::Mul(v) => v.iter().all(total_polynomial),
        Expr::Pow(base, exp) => {
            matches!(&**exp, Expr::Int(n) if n.to_i64().is_some_and(|k| k > 0))
                && total_polynomial(base)
        }
        _ => false,
    }
}

/// A dense univariate polynomial over the rationals.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UniPoly {
    coeffs: Vec<Rat>,
}
impl UniPoly {
    /// Returns the zero polynomial.
    pub fn zero() -> Self {
        Self { coeffs: Vec::new() }
    }
    /// Returns the constant polynomial `1`.
    pub fn one() -> Self {
        Self::trimmed(vec![Rat::one()])
    }
    /// Returns the constant polynomial `value`.
    pub fn constant(value: Rat) -> Self {
        Self::trimmed(vec![value])
    }
    /// Builds a polynomial, trimming trailing zeros and checking the budget.
    pub fn from_coeffs(coeffs: Vec<Rat>) -> Result<Self, Unsupported> {
        let poly = Self::trimmed(coeffs);
        if poly.degree().is_some_and(|degree| degree > MAX_POLY_DEGREE) {
            return Err(Unsupported::OutOfScope("polynomial_degree_exceeded"));
        }
        Ok(poly)
    }
    /// Returns true for the zero polynomial.
    pub fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }
    /// Returns the degree, or `None` for the zero polynomial.
    pub fn degree(&self) -> Option<usize> {
        self.coeffs.len().checked_sub(1)
    }
    /// Returns the leading coefficient, or `None` for zero.
    pub fn leading_coeff(&self) -> Option<&Rat> {
        self.coeffs.last()
    }
    /// Returns the coefficient of `x^index`, zero past the end.
    pub fn coeff(&self, index: usize) -> Rat {
        self.coeffs.get(index).cloned().unwrap_or_else(Rat::zero)
    }
    /// Returns all coefficients low-to-high.
    pub fn coeffs(&self) -> &[Rat] {
        &self.coeffs
    }
    /// Adds two polynomials.
    pub fn checked_add(&self, other: &Self) -> Result<Self, Unsupported> {
        self.checked_combine(other, Rat::checked_add)
    }
    /// Subtracts two polynomials.
    pub fn checked_sub(&self, other: &Self) -> Result<Self, Unsupported> {
        self.checked_combine(other, Rat::checked_sub)
    }
    /// Returns the additive inverse.
    pub fn checked_neg(&self) -> Result<Self, Unsupported> {
        Ok(Self {
            coeffs: self.coeffs.iter().map(Rat::neg_val).collect(),
        })
    }
    /// Multiplies every coefficient by `scalar`.
    pub fn checked_scale(&self, scalar: &Rat) -> Result<Self, Unsupported> {
        let mut scaled = Vec::with_capacity(self.coeffs.len());
        for coeff in &self.coeffs {
            scaled.push(coeff.checked_mul(scalar).map_err(to_unsupported)?);
        }
        Ok(Self::trimmed(scaled))
    }
    /// Multiplies two polynomials.
    pub fn checked_mul(&self, other: &Self) -> Result<Self, Unsupported> {
        let (Some(left), Some(right)) = (self.degree(), other.degree()) else {
            return Ok(Self::zero());
        };
        let degree = left.saturating_add(right);
        if degree > MAX_POLY_DEGREE {
            return Err(Unsupported::OutOfScope("polynomial_degree_exceeded"));
        }
        let mut product = vec![Rat::zero(); degree + 1];
        for (i, a) in self.coeffs.iter().enumerate() {
            for (j, b) in other.coeffs.iter().enumerate() {
                let term = a.checked_mul(b).map_err(to_unsupported)?;
                product[i + j] = product[i + j].checked_add(&term).map_err(to_unsupported)?;
            }
        }
        Ok(Self::trimmed(product))
    }
    /// Divides by `divisor`, returning `(quotient, remainder)`.
    pub fn checked_div_rem(&self, divisor: &Self) -> Result<(Self, Self), Unsupported> {
        if divisor.is_zero() {
            return Err(Unsupported::OutOfScope("division_by_zero"));
        }
        let divisor_degree = divisor
            .degree()
            .ok_or(Unsupported::OutOfScope("division_by_zero"))?;
        let divisor_lead = divisor
            .leading_coeff()
            .ok_or(Unsupported::OutOfScope("division_by_zero"))?;
        let Some(degree) = self.degree() else {
            return Ok((Self::zero(), Self::zero()));
        };
        if degree < divisor_degree {
            return Ok((Self::zero(), self.clone()));
        }
        let mut quotient = vec![Rat::zero(); degree - divisor_degree + 1];
        let mut remainder = self.coeffs.clone();
        while remainder.len() > divisor_degree {
            let current = remainder.len() - 1;
            let factor = remainder[current]
                .checked_div(divisor_lead)
                .map_err(to_unsupported)?;
            let shift = current - divisor_degree;
            quotient[shift] = quotient[shift]
                .checked_add(&factor)
                .map_err(to_unsupported)?;
            for (index, coeff) in divisor.coeffs.iter().enumerate() {
                let product = factor.checked_mul(coeff).map_err(to_unsupported)?;
                remainder[shift + index] = remainder[shift + index]
                    .checked_sub(&product)
                    .map_err(to_unsupported)?;
            }
            while remainder.last().is_some_and(Rat::is_zero) {
                remainder.pop();
            }
        }
        Ok((Self::trimmed(quotient), Self::trimmed(remainder)))
    }
    /// Returns the monic greatest common divisor (`zero` for `gcd(0, 0)`).
    pub fn checked_gcd(&self, other: &Self) -> Result<Self, Unsupported> {
        let mut left = self.clone();
        let mut right = other.clone();
        while !right.is_zero() {
            let (_, remainder) = left.checked_div_rem(&right)?;
            left = right;
            right = remainder;
        }
        left.monic()
    }
    /// Scales a non-zero polynomial to monic form.
    pub fn monic(&self) -> Result<Self, Unsupported> {
        let Some(lead) = self.leading_coeff() else {
            return Ok(Self::zero());
        };
        let mut coeffs = Vec::with_capacity(self.coeffs.len());
        for coeff in &self.coeffs {
            coeffs.push(coeff.checked_div(lead).map_err(to_unsupported)?);
        }
        Ok(Self { coeffs })
    }
    /// Returns the formal derivative.
    pub fn derivative(&self) -> Result<Self, Unsupported> {
        let mut coeffs = Vec::with_capacity(self.coeffs.len().saturating_sub(1));
        for (index, coeff) in self.coeffs.iter().enumerate().skip(1) {
            let factor = Rat::from_int(Int::from_u64(index as u64));
            coeffs.push(coeff.checked_mul(&factor).map_err(to_unsupported)?);
        }
        Ok(Self::trimmed(coeffs))
    }
    /// Evaluates the polynomial at a rational point.
    pub fn eval_rat(&self, value: &Rat) -> Result<Rat, Unsupported> {
        let mut total = Rat::zero();
        for coeff in self.coeffs.iter().rev() {
            total = total.checked_mul(value).map_err(to_unsupported)?;
            total = total.checked_add(coeff).map_err(to_unsupported)?;
        }
        Ok(total)
    }
    /// Evaluates the polynomial at a quadratic surd.
    pub fn eval_surd(&self, value: &QuadSurd) -> Result<QuadSurd, Unsupported> {
        let mut total = QuadSurd::from_rat(&Rat::zero());
        for coeff in self.coeffs.iter().rev() {
            total = total.checked_mul(value)?;
            total = total.checked_add(&QuadSurd::from_rat(coeff))?;
        }
        Ok(total)
    }
    /// Returns `(content, int_coeffs)`: `self == content * sum(ints[i] * x^i)`,
    /// with coprime integer coefficients and a positive leading one.
    pub fn primitive_int_coeffs(&self) -> Result<(Rat, Vec<Int>), Unsupported> {
        if self.is_zero() {
            return Ok((Rat::zero(), Vec::new()));
        }
        let mut denominator = Int::one();
        for coeff in &self.coeffs {
            denominator = lcm(&denominator, &coeff.denom())?;
        }
        let mut ints = Vec::with_capacity(self.coeffs.len());
        for coeff in &self.coeffs {
            let scaled = coeff
                .checked_mul(&Rat::from_int(denominator.clone()))
                .map_err(to_unsupported)?;
            ints.push(scaled.numer());
        }
        let mut gcd = ints.iter().fold(Int::zero(), |acc, value| acc.gcd(value));
        if gcd.is_zero() {
            return Err(Unsupported::OutOfScope("integer_gcd_failure"));
        }
        if ints.last().is_some_and(Int::is_negative) {
            gcd = gcd.neg_val();
        }
        let mut primitive = Vec::with_capacity(ints.len());
        for value in &ints {
            let divided = value
                .checked_div_exact(&gcd)
                .map_err(to_unsupported)?
                .ok_or(Unsupported::OutOfScope("integer_gcd_failure"))?;
            primitive.push(divided);
        }
        let content = Rat::new(gcd, denominator).map_err(to_unsupported)?;
        Ok((content, primitive))
    }
    /// Extracts a polynomial in `var`; `Ok(None)` for non-polynomial or too high.
    pub fn from_expr(expr: &Expr, var: &SymbolId) -> Result<Option<Self>, Unsupported> {
        if expr.node_count() > crate::ast::MAX_EXPR_NODES {
            return Err(Unsupported::OutOfScope("expr_node_budget_exceeded"));
        }
        parse_expr(expr, var)
    }
    /// Renders the polynomial as a canonical expression in `var`.
    pub fn to_expr(&self, var: &SymbolId) -> Expr {
        let mut terms = Vec::new();
        for (index, coeff) in self.coeffs.iter().enumerate() {
            if coeff.is_zero() {
                continue;
            }
            let power = match index {
                0 => None,
                1 => Some(Expr::Symbol(var.clone())),
                _ => Some(Expr::pow(
                    Expr::Symbol(var.clone()),
                    Expr::int(index as i64),
                )),
            };
            let term = match power {
                None => rat_to_expr(coeff),
                Some(value) if coeff.is_one() => value,
                Some(value) => Expr::mul(vec![rat_to_expr(coeff), value]),
            };
            terms.push(term);
        }
        match terms.len() {
            0 => Expr::int(0),
            1 => terms.into_iter().next().unwrap_or_else(|| Expr::int(0)),
            _ => Expr::add(terms),
        }
    }
    fn checked_combine(
        &self,
        other: &Self,
        combine: fn(&Rat, &Rat) -> Result<Rat, crate::num::NumError>,
    ) -> Result<Self, Unsupported> {
        let len = self.coeffs.len().max(other.coeffs.len());
        let mut result = Vec::with_capacity(len);
        for index in 0..len {
            let value = combine(&self.coeff(index), &other.coeff(index)).map_err(to_unsupported)?;
            result.push(value);
        }
        let poly = Self::trimmed(result);
        if poly.degree().is_some_and(|degree| degree > MAX_POLY_DEGREE) {
            return Err(Unsupported::OutOfScope("polynomial_degree_exceeded"));
        }
        Ok(poly)
    }
    fn trimmed(mut coeffs: Vec<Rat>) -> Self {
        while coeffs.last().is_some_and(Rat::is_zero) {
            coeffs.pop();
        }
        Self { coeffs }
    }
}
fn parse_expr(expr: &Expr, var: &SymbolId) -> Result<Option<UniPoly>, Unsupported> {
    match expr {
        Expr::Int(value) => Ok(Some(UniPoly::constant(Rat::from_int(value.clone())))),
        Expr::Rat(value) => Ok(Some(UniPoly::constant(value.clone()))),
        Expr::Symbol(name) if name == var => Ok(Some(UniPoly {
            coeffs: vec![Rat::zero(), Rat::one()],
        })),
        Expr::Symbol(_) => Ok(None),
        Expr::Add(items) => fold(items, var, UniPoly::zero(), add_bounded),
        Expr::Mul(items) => fold(items, var, UniPoly::one(), mul_bounded),
        Expr::Pow(base, exponent) => {
            let Some(power) = as_int(exponent)
                .and_then(|value| value.to_i64())
                .and_then(|value| u32::try_from(value).ok())
            else {
                return Ok(None);
            };
            let Some(base) = parse_expr(base, var)? else {
                return Ok(None);
            };
            pow_bounded(&base, power)
        }
        _ => Ok(None),
    }
}
fn fold(
    items: &[Expr],
    var: &SymbolId,
    mut total: UniPoly,
    combine: fn(&UniPoly, &UniPoly) -> Result<Option<UniPoly>, Unsupported>,
) -> Result<Option<UniPoly>, Unsupported> {
    for item in items {
        let Some(value) = parse_expr(item, var)? else {
            return Ok(None);
        };
        let Some(combined) = combine(&total, &value)? else {
            return Ok(None);
        };
        total = combined;
    }
    Ok(Some(total))
}
fn add_bounded(left: &UniPoly, right: &UniPoly) -> Result<Option<UniPoly>, Unsupported> {
    left.checked_add(right).map(Some)
}
fn mul_bounded(left: &UniPoly, right: &UniPoly) -> Result<Option<UniPoly>, Unsupported> {
    let (Some(a), Some(b)) = (left.degree(), right.degree()) else {
        return Ok(Some(UniPoly::zero()));
    };
    if a.saturating_add(b) > MAX_POLY_DEGREE {
        return Ok(None);
    }
    left.checked_mul(right).map(Some)
}
fn pow_bounded(base: &UniPoly, exponent: u32) -> Result<Option<UniPoly>, Unsupported> {
    let degree = base
        .degree()
        .map_or(0, |value| value.saturating_mul(exponent as usize));
    if degree > MAX_POLY_DEGREE || (exponent == 0 && base.degree() != Some(0)) {
        return Ok(None);
    }
    let mut result = UniPoly::one();
    // Degree alone cannot bound work when the base reduces to a constant.
    let mut power = base.clone();
    let mut n = exponent;
    while n != 0 {
        if n & 1 == 1 {
            result = result.checked_mul(&power)?;
        }
        n >>= 1;
        if n != 0 {
            power = power.checked_mul(&power)?;
        }
    }
    Ok(Some(result))
}

fn rational(e: &Expr) -> Option<Rat> {
    match e {
        Expr::Int(i) => Some(Rat::from_int(i.clone())),
        Expr::Rat(v) => Some(v.clone()),
        Expr::Mul(items) => items
            .iter()
            .try_fold(Rat::one(), |s, t| s.checked_mul(&rational(t)?).ok()),
        Expr::Pow(base, exp) if **exp == Expr::int(-1) => rational(base)?.checked_recip().ok(),
        _ => None,
    }
}

#[cfg(test)]
mod power_tests {
    use super::*;
    #[test]
    fn large_exponents_on_reduced_constants() {
        for base in [UniPoly::zero(), UniPoly::one()] {
            assert!(matches!(pow_bounded(&base, u32::MAX), Ok(Some(p)) if p == base));
        }
    }
}
