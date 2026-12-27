//! Exact arithmetic in Q[a][x]. The input degree limit belongs to the
//! family using the polynomial. Choosing cuts and proving coverage do not.
use super::{MAX_POLY_DEGREE, MultiPoly, UniPoly};
use crate::ast::SymbolId;
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{parse_protocol, to_expr};
    use std::collections::BTreeMap;

    type Poly = BiPoly<4>;

    fn sparse(s: &str) -> MultiPoly {
        let expr = to_expr(&parse_protocol(s).expect("protocol")).expect("expression");
        MultiPoly::from_expr(&expr)
            .expect("budget")
            .expect("polynomial")
    }

    fn dense(s: &str) -> Poly {
        Poly::from_multi(&sparse(s), &SymbolId::new("x"), &SymbolId::new("a"))
            .expect("two variables")
    }

    #[test]
    fn specialization_and_substitution_agree_with_sparse_evaluation() {
        let x = SymbolId::new("x");
        let a = SymbolId::new("a");
        let expr = "{(a^2-2)*x^2+(a-1)*x+7*a^4-28}";
        let original = sparse(expr);
        let poly = dense(expr);
        let path = UniPoly::from_coeffs(vec![Rat::from_i64(-1), Rat::from_i64(3)]).expect("3a-1");
        let composed = poly.eval_at_x_poly(&path).expect("substitution");
        for i in -5..=5 {
            let value = Rat::from_i64(i);
            let d = BTreeMap::from([
                (x.clone(), Rat::from_i64(3 * i - 1)),
                (a.clone(), value.clone()),
            ]);
            assert_eq!(composed.eval_rat(&value), original.eval(&d));
        }
        let root = QuadSurd::from_sqrt_rat(&Rat::from_i64(2)).expect("sqrt");
        let line = poly.eval_param(&root).expect("specialization");
        assert_eq!(line.len(), 2);
        assert!(line[0].is_zero());
        assert_eq!(
            line[1],
            root.checked_sub(&QuadSurd::from_rat(&Rat::one()))
                .expect("slope")
        );
        assert!(
            dense("{(a^2-2)*(x^2-1)}")
                .eval_param(&root)
                .expect("zero")
                .is_empty()
        );
    }

    #[test]
    fn multiplication_and_quotient_derivative_keep_degenerate_factors() {
        let p = dense("{a*x^2+x+1}");
        let q = dense("{x^2+a}");
        let w = p.wronskian_deg2(&q).expect("N'D-ND'");
        assert_eq!(w, dense("{-x^2+2*(a^2-1)*x+a}"));
        let product = p.checked_mul(&q).expect("degree four");
        assert_eq!(product, dense("{a*x^4+x^3+(a^2+1)*x^2+a*x+a}"));
        assert!(product.checked_mul(&p).is_none());
        assert!(product.disc_quad().is_none());
        assert_eq!(p.checked_sub(&p), Some(Poly::zero()));
        assert_eq!(p.checked_add(&q), Some(dense("{(a+1)*x^2+x+(a+1)}")));
    }

    #[test]
    fn conversion_rejects_bad_coordinates_and_respects_the_family_budget() {
        let x = SymbolId::new("x");
        let a = SymbolId::new("a");
        for raw in ["{x+y+a}", "{a^9*x}", "{x^5}"] {
            assert!(Poly::from_multi(&sparse(raw), &x, &a).is_none(), "{raw}");
        }
        assert!(BiPoly::<6>::from_multi(&sparse("{x^5}"), &x, &a).is_some());
        assert!(Poly::from_multi(&sparse("{x}"), &x, &x).is_none());
    }
}
