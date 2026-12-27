//! Independent Micro-TCB checkers for exact combinatorics and number theory.
//!
//! Mirrors `formal/lean/CombinatoricsCert.lean` and `formal/lean/ModularArithCert.lean`.

use core::str::FromStr;

use malachite_base::num::basic::traits::One;
use malachite_base::num::logic::traits::SignificantBits;
use malachite_nz::natural::Natural;

use crate::schema_types::CombOp;
use crate::{Budget, CertError};

const MAX_COMB_N: u64 = 500;

/// Checks exact combinatorial evaluation (`n!`, `C(n, k)`, `P(n, k)`) against canonical decimal `claimed`.
pub fn check_combinatorics_q(
    op: CombOp,
    n: u64,
    k: u64,
    claimed: &str,
    budget: &Budget,
) -> Result<(), CertError> {
    if n > MAX_COMB_N {
        return Err(CertError::BudgetExceeded("comb_n"));
    }
    let expected = parse_canonical_decimal(claimed, budget.max_int_bits)?;
    let actual = match op {
        CombOp::Factorial => {
            if k != 0 {
                return Err(CertError::NonCanonicalWitness);
            }
            exact_factorial(n, budget.max_int_bits)?
        }
        CombOp::Choose => {
            if k > n {
                return Err(CertError::NonCanonicalWitness);
            }
            exact_choose(n, k, budget.max_int_bits)?
        }
        CombOp::Perm => {
            if k > n {
                return Err(CertError::NonCanonicalWitness);
            }
            exact_perm(n, k, budget.max_int_bits)?
        }
    };
    if actual != expected {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Checks Bézout GCD certificate: `g > 0`, `g | a`, `g | b`, and `u * a + v * b = g`.
pub fn check_bezout_gcd_q(a: u64, b: u64, g: u64, u: i64, v: i64) -> Result<(), CertError> {
    if g == 0 || !a.is_multiple_of(g) || !b.is_multiple_of(g) {
        return Err(CertError::ConclusionMismatch);
    }
    let lhs = i128::from(u)
        .checked_mul(i128::from(a))
        .and_then(|t1| i128::from(v).checked_mul(i128::from(b))?.checked_add(t1))
        .ok_or(CertError::BudgetExceeded("bezout_overflow"))?;
    if lhs != i128::from(g) {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Checks LCM via Bézout GCD witness: `g = gcd(a, b)` and `g * l = a * b`.
pub fn check_lcm_via_bezout_q(
    a: u64,
    b: u64,
    g: u64,
    l: u64,
    u: i64,
    v: i64,
) -> Result<(), CertError> {
    check_bezout_gcd_q(a, b, g, u, v)?;
    let lhs = u128::from(g)
        .checked_mul(u128::from(l))
        .ok_or(CertError::BudgetExceeded("lcm_overflow"))?;
    let rhs = u128::from(a)
        .checked_mul(u128::from(b))
        .ok_or(CertError::BudgetExceeded("lcm_overflow"))?;
    if lhs != rhs {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Checks modular inverse certificate: `m > 1`, `x < m`, and `(a * x) % m == 1`.
pub fn check_mod_inverse_q(a: u64, m: u64, x: u64) -> Result<(), CertError> {
    if m <= 1 || x >= m {
        return Err(CertError::NonCanonicalWitness);
    }
    let prod = u128::from(a % m)
        .checked_mul(u128::from(x))
        .ok_or(CertError::BudgetExceeded("mod_overflow"))?;
    if prod % u128::from(m) != 1 {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

fn parse_canonical_decimal(s: &str, max_bits: u64) -> Result<Natural, CertError> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return Err(CertError::NonCanonicalRational);
    }
    if s.len() > 1 && s.starts_with('0') {
        return Err(CertError::NonCanonicalRational);
    }
    let val = Natural::from_str(s).map_err(|_| CertError::NonCanonicalRational)?;
    if val.significant_bits() > max_bits {
        return Err(CertError::BudgetExceeded("comb_bits"));
    }
    Ok(val)
}

fn exact_factorial(n: u64, max_bits: u64) -> Result<Natural, CertError> {
    let mut acc = Natural::ONE;
    for i in 2..=n {
        acc *= Natural::from(i);
        if acc.significant_bits() > max_bits {
            return Err(CertError::BudgetExceeded("comb_bits"));
        }
    }
    Ok(acc)
}

fn exact_perm(n: u64, k: u64, max_bits: u64) -> Result<Natural, CertError> {
    let mut acc = Natural::ONE;
    for i in 0..k {
        acc *= Natural::from(n - i);
        if acc.significant_bits() > max_bits {
            return Err(CertError::BudgetExceeded("comb_bits"));
        }
    }
    Ok(acc)
}

fn exact_choose(n: u64, k: u64, max_bits: u64) -> Result<Natural, CertError> {
    let r = k.min(n - k);
    let mut acc = Natural::ONE;
    for i in 1..=r {
        acc *= Natural::from(n - r + i);
        acc /= Natural::from(i);
        if acc.significant_bits() > max_bits {
            return Err(CertError::BudgetExceeded("comb_bits"));
        }
    }
    Ok(acc)
}
