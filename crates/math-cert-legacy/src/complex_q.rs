//! Independent Micro-TCB checker for exact Gaussian rational arithmetic over `Q(i)`.
//!
//! Mirrors `formal/lean/ComplexArithCert.lean`, where acceptance proves:
//! 1. Conjugate product law `z * conj(z) = (|z|^2, 0)`,
//! 2. Brahmagupta-Fibonacci multiplicativity `|z * w|^2 = |z|^2 * |w|^2`,
//! 3. Division inverse law `div?(z, w) = some q => q * w = z`,
//! 4. Exact AST evaluation soundness without division by zero.

use crate::rat::ExactRat;
use crate::schema_types::{CertComplex, CertComplexExpr};
use crate::{Budget, CertError};

#[derive(Clone, Debug, PartialEq, Eq)]
struct ExactComplex {
    re: ExactRat,
    im: ExactRat,
}

impl ExactComplex {
    fn one() -> Self {
        Self {
            re: ExactRat::one(),
            im: ExactRat::zero(),
        }
    }

    fn from_cert(c: &CertComplex, max_bits: u64) -> Result<Self, CertError> {
        Ok(Self {
            re: c.re.to_exact(max_bits)?,
            im: c.im.to_exact(max_bits)?,
        })
    }

    fn checked_add(&self, rhs: &Self, max_bits: u64) -> Result<Self, CertError> {
        Ok(Self {
            re: self.re.checked_add(&rhs.re, max_bits)?,
            im: self.im.checked_add(&rhs.im, max_bits)?,
        })
    }

    fn checked_sub(&self, rhs: &Self, max_bits: u64) -> Result<Self, CertError> {
        Ok(Self {
            re: self.re.checked_sub(&rhs.re, max_bits)?,
            im: self.im.checked_sub(&rhs.im, max_bits)?,
        })
    }

    fn neg(&self) -> Self {
        Self {
            re: self.re.neg(),
            im: self.im.neg(),
        }
    }

    fn conj(&self) -> Self {
        Self {
            re: self.re.clone(),
            im: self.im.neg(),
        }
    }

    fn checked_mul(&self, rhs: &Self, max_bits: u64) -> Result<Self, CertError> {
        let ac = self.re.checked_mul(&rhs.re, max_bits)?;
        let bd = self.im.checked_mul(&rhs.im, max_bits)?;
        let ad = self.re.checked_mul(&rhs.im, max_bits)?;
        let bc = self.im.checked_mul(&rhs.re, max_bits)?;
        Ok(Self {
            re: ac.checked_sub(&bd, max_bits)?,
            im: ad.checked_add(&bc, max_bits)?,
        })
    }

    fn checked_div(&self, rhs: &Self, max_bits: u64) -> Result<Self, CertError> {
        let rr = rhs.re.checked_mul(&rhs.re, max_bits)?;
        let ii = rhs.im.checked_mul(&rhs.im, max_bits)?;
        let norm_sq = rr.checked_add(&ii, max_bits)?;
        if norm_sq.is_zero() {
            return Err(CertError::NonCanonicalWitness);
        }
        let prod = self.checked_mul(&rhs.conj(), max_bits)?;
        Ok(Self {
            re: prod.re.checked_div(&norm_sq, max_bits)?,
            im: prod.im.checked_div(&norm_sq, max_bits)?,
        })
    }

    fn checked_pow(&self, exp: u32, max_bits: u64) -> Result<Self, CertError> {
        let mut acc = Self::one();
        let mut base = self.clone();
        let mut e = exp;
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.checked_mul(&base, max_bits)?;
            }
            e >>= 1;
            if e > 0 {
                base = base.checked_mul(&base, max_bits)?;
            }
        }
        Ok(acc)
    }
}

/// Evaluates `expr` in `Q(i)` under `budget` and checks exact equality with `claimed`.
pub fn check_complex_arith_q(
    expr: &CertComplexExpr,
    claimed: &CertComplex,
    budget: &Budget,
) -> Result<(), CertError> {
    let expected = ExactComplex::from_cert(claimed, budget.max_int_bits)?;
    let mut nodes = 0usize;
    let actual = eval_complex(expr, budget, 0, &mut nodes)?;
    if actual != expected {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

fn eval_complex(
    expr: &CertComplexExpr,
    budget: &Budget,
    depth: usize,
    nodes: &mut usize,
) -> Result<ExactComplex, CertError> {
    if depth > budget.max_depth {
        return Err(CertError::BudgetExceeded("depth"));
    }
    *nodes += 1;
    if *nodes > budget.max_nodes {
        return Err(CertError::BudgetExceeded("nodes"));
    }
    let bits = budget.max_int_bits;
    match expr {
        CertComplexExpr::Const { value } => ExactComplex::from_cert(value, bits),
        CertComplexExpr::Add { left, right } => {
            let l = eval_complex(left, budget, depth + 1, nodes)?;
            let r = eval_complex(right, budget, depth + 1, nodes)?;
            l.checked_add(&r, bits)
        }
        CertComplexExpr::Sub { left, right } => {
            let l = eval_complex(left, budget, depth + 1, nodes)?;
            let r = eval_complex(right, budget, depth + 1, nodes)?;
            l.checked_sub(&r, bits)
        }
        CertComplexExpr::Mul { left, right } => {
            let l = eval_complex(left, budget, depth + 1, nodes)?;
            let r = eval_complex(right, budget, depth + 1, nodes)?;
            l.checked_mul(&r, bits)
        }
        CertComplexExpr::Neg { inner } => Ok(eval_complex(inner, budget, depth + 1, nodes)?.neg()),
        CertComplexExpr::Conj { inner } => {
            Ok(eval_complex(inner, budget, depth + 1, nodes)?.conj())
        }
        CertComplexExpr::Div { num, den } => {
            let l = eval_complex(num, budget, depth + 1, nodes)?;
            let r = eval_complex(den, budget, depth + 1, nodes)?;
            l.checked_div(&r, bits)
        }
        CertComplexExpr::Pow { base, exp } => {
            if *exp > budget.max_exponent {
                return Err(CertError::BudgetExceeded("exponent"));
            }
            let b = eval_complex(base, budget, depth + 1, nodes)?;
            b.checked_pow(*exp, bits)
        }
    }
}
