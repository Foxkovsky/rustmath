//! Exact arithmetic in Q[a][x]. The input degree limit belongs to the
//! family using the polynomial. Choosing cuts and proving coverage do not.
use super::{MAX_POLY_DEGREE, MultiPoly, UniPoly};
use crate::ast::SymbolId;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

/// Bound intermediate expansion before multiplying sparse polynomials.
/// Track an upper bound on the total degrees of numerator and denominator
/// independently. Two degree-eight coordinates need at most sixteen.
pub(crate) fn bounded_row(row: &crate::ast::Expr) -> bool {
    use crate::ast::{Expr, RelOp};
    fn degrees(e: &Expr) -> Option<(usize, usize)> {
        let (n, d) = match e {
            Expr::Int(_) | Expr::Rat(_) => (0, 0),
            Expr::Symbol(_) => (1, 0),
            Expr::Add(xs) | Expr::Mul(xs) => {
                let mut n = 0;
                let mut d = 0;
                for child in xs {
                    let (u, v) = degrees(child)?;
                    n = if matches!(e, Expr::Mul(_)) {
                        n + u
                    } else {
                        (n + v).max(d + u)
                    };
                    d += v;
                }
                (n, d)
            }
            Expr::Pow(base, exponent) => {
                let Expr::Int(k) = exponent.as_ref() else {
                    return None;
                };
                let m = usize::try_from(k.to_i64()?.unsigned_abs()).ok()?;
                if m > MAX_POLY_DEGREE {
                    return None;
                }
                let (u, v) = degrees(base)?;
                if m == 0 {
                    (u + v, u + v)
                } else if k.is_negative() {
                    (v * (m + 1), u * m + v)
                } else {
                    (u * m, v * m)
                }
            }
            _ => return None,
        };
        (n.max(d) <= 2 * MAX_POLY_DEGREE).then_some((n, d))
    }
    matches!(row,Expr::Rel(RelOp::Eq,a,b) if degrees(a).is_some() && degrees(b).is_some())
}

/// Coefficients in ascending powers of x. The zero polynomial has no terms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct BiPoly<const MAX_X: usize> {
    pub(crate) coeffs: Vec<UniPoly>,
}

impl<const MAX_X: usize> BiPoly<MAX_X> {
    pub(crate) fn zero() -> Self {
        Self { coeffs: Vec::new() }
    }

    pub(crate) fn one() -> Self {
        Self::from_param(UniPoly::one())
    }

    pub(crate) fn from_param(value: UniPoly) -> Self {
        Self::from_coeffs(vec![value])
    }

    pub(crate) fn from_coeffs(mut coeffs: Vec<UniPoly>) -> Self {
        while coeffs.last().is_some_and(UniPoly::is_zero) {
            coeffs.pop();
        }
        Self { coeffs }
    }

    /// Group sparse terms without converting through an expression tree.
    /// The two exponents uniquely identify a term once other symbols are excluded.
    pub(crate) fn from_multi(poly: &MultiPoly, x: &SymbolId, a: &SymbolId) -> Option<Self> {
        if x == a {
            return None;
        }
        let mut rows: Vec<Vec<Rat>> = Vec::new();
        for (powers, value) in poly.terms() {
            if powers.keys().any(|name| name != x && name != a) {
                return None;
            }
            let i = usize::try_from(*powers.get(x).unwrap_or(&0)).ok()?;
            let j = usize::try_from(*powers.get(a).unwrap_or(&0)).ok()?;
            if i > MAX_X || j > MAX_POLY_DEGREE {
                return None;
            }
            if rows.len() <= i {
                rows.resize_with(i + 1, Vec::new);
            }
            if rows[i].len() <= j {
                rows[i].resize_with(j + 1, Rat::zero);
            }
            rows[i][j] = value.clone();
        }
        let coeffs = rows
            .into_iter()
            .map(UniPoly::from_coeffs)
            .collect::<Result<_, _>>()
            .ok()?;
        Some(Self::from_coeffs(coeffs))
    }

    pub(crate) fn deg_x(&self) -> Option<usize> {
        self.coeffs.len().checked_sub(1)
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }

    pub(crate) fn coeff(&self, k: usize) -> UniPoly {
        self.coeffs.get(k).cloned().unwrap_or_else(UniPoly::zero)
    }

    pub(crate) fn lead(&self) -> Option<&UniPoly> {
        self.coeffs.last()
    }

    pub(crate) fn checked_add(&self, other: &Self) -> Option<Self> {
        let n = self.coeffs.len().max(other.coeffs.len());
        (0..n)
            .map(|i| self.coeff(i).checked_add(&other.coeff(i)).ok())
            .collect::<Option<_>>()
            .map(Self::from_coeffs)
    }

    pub(crate) fn checked_sub(&self, other: &Self) -> Option<Self> {
        let n = self.coeffs.len().max(other.coeffs.len());
        (0..n)
            .map(|i| self.coeff(i).checked_sub(&other.coeff(i)).ok())
            .collect::<Option<_>>()
            .map(Self::from_coeffs)
    }

    pub(crate) fn checked_mul(&self, other: &Self) -> Option<Self> {
        let (Some(dx), Some(dy)) = (self.deg_x(), other.deg_x()) else {
            return Some(Self::zero());
        };
        if dx + dy > MAX_X {
            return None;
        }
        let mut out = vec![UniPoly::zero(); dx + dy + 1];
        for (i, c) in self.coeffs.iter().enumerate() {
            for (j, d) in other.coeffs.iter().enumerate() {
                let product = c.checked_mul(d).ok()?;
                out[i + j] = out[i + j].checked_add(&product).ok()?;
            }
        }
        Some(Self::from_coeffs(out))
    }

    /// Specialization can drop the degree or annihilate the entire polynomial.
    pub(crate) fn eval_param(&self, value: &QuadSurd) -> Option<Vec<QuadSurd>> {
        let mut out = Vec::with_capacity(self.coeffs.len());
        for c in &self.coeffs {
            out.push(c.eval_surd(value).ok()?);
        }
        while out.last().is_some_and(QuadSurd::is_zero) {
            out.pop();
        }
        Some(out)
    }

    pub(crate) fn eval_at_x_poly(&self, x: &UniPoly) -> Option<UniPoly> {
        self.coeffs
            .iter()
            .rev()
            .try_fold(UniPoly::zero(), |acc, c| {
                acc.checked_mul(x).ok()?.checked_add(c).ok()
            })
    }

    pub(crate) fn disc_quad(&self) -> Option<UniPoly> {
        if self.coeffs.len() > 3 {
            return None;
        }
        super::parameter::discriminant(&self.coeff(0), &self.coeff(1), &self.coeff(2))
    }

    /// N'D - ND' for N and D at most quadratic. The cubic terms cancel.
    pub(crate) fn wronskian_deg2(&self, den: &Self) -> Option<Self> {
        if self.coeffs.len() > 3 || den.coeffs.len() > 3 {
            return None;
        }
        let minor = |i, j| {
            self.coeff(i)
                .checked_mul(&den.coeff(j))
                .ok()?
                .checked_sub(&self.coeff(j).checked_mul(&den.coeff(i)).ok()?)
                .ok()
        };
        Some(Self::from_coeffs(vec![
            minor(1, 0)?,
            minor(2, 0)?.checked_scale(&Rat::from_i64(2)).ok()?,
            minor(2, 1)?,
        ]))
    }
}

impl BiPoly<4> {
    /// Write an even quartic as a quadratic in t=x².
    pub(crate) fn quadratic_in_square(&self) -> Option<[UniPoly; 3]> {
        let [c, x, b, y, a] = self.coeffs.as_slice() else {
            return None;
        };
        (x.is_zero() && y.is_zero()).then(|| [c.clone(), b.clone(), a.clone()])
    }

    /// Polynomial whose roots in t are the squares of the roots of self.
    /// For D x² + E x + F eliminate x using (Dt+F)² - E²t.
    pub(crate) fn squared_roots(&self) -> Option<Vec<UniPoly>> {
        if let Some(q) = self.quadratic_in_square() {
            return Some(q.to_vec());
        }
        let f = self.coeff(0);
        let e = self.coeff(1);
        let d = self.coeff(2);
        if e.is_zero() {
            return Some(vec![f, d]);
        }
        let e2 = e.checked_mul(&e).ok()?;
        let f2 = f.checked_mul(&f).ok()?;
        if d.is_zero() {
            return Some(vec![f2, e2.checked_neg().ok()?]);
        }
        let df = d.checked_mul(&f).ok()?;
        let b = df.checked_add(&df).ok()?.checked_sub(&e2).ok()?;
        Some(vec![f2, b, d.checked_mul(&d).ok()?])
    }

    /// Decompose into x-factors and scalar factors in Q[a]. All scalar
    /// factors, including the multiplier 4A from the quadratic formula,
    /// must be checked separately at their zeros in the original problem.
    pub(crate) fn separate_factors(
        &self,
        out: &mut Vec<Self>,
        scalars: &mut Vec<UniPoly>,
    ) -> Option<()> {
        use super::parameter::{add_cut, linear_factors};
        let Some(lead) = self.lead() else {
            return Some(());
        };
        let mut content = lead.clone();
        for c in &self.coeffs[..self.coeffs.len() - 1] {
            if content.degree() == Some(0) {
                break;
            }
            content = content.checked_gcd(c).ok()?;
        }
        if content.degree().is_some_and(|d| d > 0) {
            let quotient = self
                .coeffs
                .iter()
                .map(|c| {
                    let (q, r) = c.checked_div_rem(&content).ok()?;
                    r.is_zero().then_some(q)
                })
                .collect::<Option<Vec<_>>>()?;
            add_cut(scalars, content);
            return Self::from_coeffs(quotient).separate_factors(out, scalars);
        }
        let even = self.quadratic_in_square();
        let coeffs = even
            .as_ref()
            .map_or(self.coeffs.as_slice(), |q| q.as_slice());
        if coeffs.len() == 3
            && let Some(lines) = linear_factors(coeffs)
        {
            add_cut(scalars, lead.clone());
            for [c, a] in lines {
                let factor = if even.is_some() {
                    vec![c, UniPoly::zero(), a]
                } else {
                    vec![c, a]
                };
                Self::from_coeffs(factor).separate_factors(out, scalars)?;
            }
        } else if !out.contains(self) {
            out.push(self.clone());
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{parse_protocol, to_expr};
    use std::collections::BTreeMap;

    type Poly = BiPoly<4>;

    type Check<T = ()> = Result<T, &'static str>;
    fn sparse(s: &str) -> Check<MultiPoly> {
        let proto = parse_protocol(s).map_err(|_| "protocol")?;
        let expr = to_expr(&proto).map_err(|_| "expression")?;
        MultiPoly::from_expr(&expr)
            .map_err(|_| "budget")?
            .ok_or("polynomial")
    }
    fn dense(s: &str) -> Check<Poly> {
        Poly::from_multi(&sparse(s)?, &SymbolId::new("x"), &SymbolId::new("a"))
            .ok_or("two variables")
    }
    #[test]
    fn specialization_and_substitution_agree_with_sparse_evaluation() -> Check {
        let x = SymbolId::new("x");
        let a = SymbolId::new("a");
        let expr = "{(a^2-2)*x^2+(a-1)*x+7*a^4-28}";
        let original = sparse(expr)?;
        let poly = dense(expr)?;
        let path =
            UniPoly::from_coeffs(vec![Rat::from_i64(-1), Rat::from_i64(3)]).map_err(|_| "3a-1")?;
        let composed = poly.eval_at_x_poly(&path).ok_or("substitution")?;
        for i in -5..=5 {
            let value = Rat::from_i64(i);
            let d = BTreeMap::from([
                (x.clone(), Rat::from_i64(3 * i - 1)),
                (a.clone(), value.clone()),
            ]);
            assert_eq!(composed.eval_rat(&value), original.eval(&d));
        }
        let root = QuadSurd::from_sqrt_rat(&Rat::from_i64(2)).map_err(|_| "sqrt")?;
        let line = poly.eval_param(&root).ok_or("specialization")?;
        assert_eq!(line.len(), 2);
        assert!(line[0].is_zero());
        assert_eq!(
            line[1],
            root.checked_sub(&QuadSurd::from_rat(&Rat::one()))
                .map_err(|_| "slope")?
        );
        assert!(
            dense("{(a^2-2)*(x^2-1)}")?
                .eval_param(&root)
                .ok_or("zero")?
                .is_empty()
        );
        Ok(())
    }

    #[test]
    fn multiplication_and_quotient_derivative_keep_degenerate_factors() -> Check {
        let p = dense("{a*x^2+x+1}")?;
        let q = dense("{x^2+a}")?;
        let w = p.wronskian_deg2(&q).ok_or("N'D-ND'")?;
        assert_eq!(w, dense("{-x^2+2*(a^2-1)*x+a}")?);
        let product = p.checked_mul(&q).ok_or("degree four")?;
        assert_eq!(product, dense("{a*x^4+x^3+(a^2+1)*x^2+a*x+a}")?);
        assert!(product.checked_mul(&p).is_none());
        assert!(product.disc_quad().is_none());
        assert_eq!(p.checked_sub(&p), Some(Poly::zero()));
        assert_eq!(p.checked_add(&q), Some(dense("{(a+1)*x^2+x+(a+1)}")?));
        Ok(())
    }

    #[test]
    fn conversion_rejects_bad_coordinates_and_respects_the_family_budget() -> Check {
        let x = SymbolId::new("x");
        let a = SymbolId::new("a");
        for raw in ["{x+y+a}", "{a^9*x}", "{x^5}"] {
            assert!(Poly::from_multi(&sparse(raw)?, &x, &a).is_none(), "{raw}");
        }
        assert!(BiPoly::<6>::from_multi(&sparse("{x^5}")?, &x, &a).is_some());
        assert!(Poly::from_multi(&sparse("{x}")?, &x, &x).is_none());
        Ok(())
    }
}
