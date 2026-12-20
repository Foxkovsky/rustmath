//! Independent Micro-TCB checkers for calculus & ODE step routes:
//! `DerivStepQ`, `IntegralStepQ` (IBP & u-substitution), `FtcBarQ`, and `OdeStepQ`.
//!
//! Mirrors `DerivStepCert.lean`, `IntegralStepCert.lean`, `FtcBarCert.lean`,
//! and `OdeStepCert.lean`.

use crate::ode_poly_q::{parse_canonical_poly, poly_add, poly_deriv, poly_eval, trim_poly};
use crate::rat::{CertRat, ExactRat};
use crate::schema_types2::DerivStepKind;
use crate::{Budget, CertError};

fn check_deg(p: &[CertRat], budget: &Budget) -> Result<(), CertError> {
    if p.len() > budget.max_degree + 1 {
        return Err(CertError::BudgetExceeded("degree"));
    }
    Ok(())
}

pub(crate) fn poly_mul_exact(
    a: &[ExactRat],
    b: &[ExactRat],
    budget: &Budget,
) -> Result<Vec<ExactRat>, CertError> {
    if a.is_empty() || b.is_empty() {
        return Ok(Vec::new());
    }
    let out_len = a.len() + b.len() - 1;
    if out_len > budget.max_degree + 1 {
        return Err(CertError::BudgetExceeded("degree"));
    }
    let mut out = vec![ExactRat::zero(); out_len];
    for (i, ca) in a.iter().enumerate() {
        for (j, cb) in b.iter().enumerate() {
            let prod = ca.checked_mul(cb, budget.max_int_bits)?;
            out[i + j] = out[i + j].checked_add(&prod, budget.max_int_bits)?;
        }
    }
    Ok(trim_poly(out))
}

fn poly_compose_exact(
    f: &[ExactRat],
    g: &[ExactRat],
    budget: &Budget,
) -> Result<Vec<ExactRat>, CertError> {
    let mut acc: Vec<ExactRat> = Vec::new();
    for coeff in f.iter().rev() {
        let prod = poly_mul_exact(g, &acc, budget)?;
        acc = poly_add(std::slice::from_ref(coeff), &prod, budget.max_int_bits)?;
    }
    Ok(trim_poly(acc))
}

/// Verifies a single symbolic differentiation rule step (sum, product, or chain) over `Q[x]`.
pub fn check_deriv_step_q(
    kind: DerivStepKind,
    f_raw: &[CertRat],
    g_raw: &[CertRat],
    out_raw: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    check_deg(f_raw, budget)?;
    check_deg(g_raw, budget)?;
    check_deg(out_raw, budget)?;
    let bits = budget.max_int_bits;
    let f = parse_canonical_poly(f_raw, bits)?;
    let g = parse_canonical_poly(g_raw, bits)?;
    let out = parse_canonical_poly(out_raw, bits)?;
    let df = poly_deriv(&f, bits)?;
    let dg = poly_deriv(&g, bits)?;

    let (direct, rule_rhs) = match kind {
        DerivStepKind::SumRule => {
            let sum = poly_add(&f, &g, bits)?;
            (poly_deriv(&sum, bits)?, poly_add(&df, &dg, bits)?)
        }
        DerivStepKind::ProductRule => {
            let prod = poly_mul_exact(&f, &g, budget)?;
            let t1 = poly_mul_exact(&df, &g, budget)?;
            let t2 = poly_mul_exact(&f, &dg, budget)?;
            (poly_deriv(&prod, bits)?, poly_add(&t1, &t2, bits)?)
        }
        DerivStepKind::ChainRule => {
            let comp = poly_compose_exact(&f, &g, budget)?;
            let df_g = poly_compose_exact(&df, &g, budget)?;
            (
                poly_deriv(&comp, bits)?,
                poly_mul_exact(&df_g, &dg, budget)?,
            )
        }
    };
    if direct != out || rule_rhs != out {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies integration by parts: `v' = dv`, `rem = u' * v`, and `(u * v)' = u * dv + rem`.
pub fn check_ibp_step_q(
    u_raw: &[CertRat],
    dv_raw: &[CertRat],
    v_raw: &[CertRat],
    rem_raw: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    check_deg(u_raw, budget)?;
    check_deg(dv_raw, budget)?;
    check_deg(v_raw, budget)?;
    check_deg(rem_raw, budget)?;
    let bits = budget.max_int_bits;
    let u = parse_canonical_poly(u_raw, bits)?;
    let dv = parse_canonical_poly(dv_raw, bits)?;
    let v = parse_canonical_poly(v_raw, bits)?;
    let rem = parse_canonical_poly(rem_raw, bits)?;

    if poly_deriv(&v, bits)? != dv {
        return Err(CertError::ConclusionMismatch);
    }
    let du = poly_deriv(&u, bits)?;
    if poly_mul_exact(&du, &v, budget)? != rem {
        return Err(CertError::ConclusionMismatch);
    }
    let uv_deriv = poly_deriv(&poly_mul_exact(&u, &v, budget)?, bits)?;
    let rhs = poly_add(&poly_mul_exact(&u, &dv, budget)?, &rem, bits)?;
    if uv_deriv != rhs {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies u-substitution back-substitution: `out = F o g`, `out' = integrand`, `(F' o g)*g' = integrand`.
pub fn check_usubst_step_q(
    outer_f_raw: &[CertRat],
    inner_g_raw: &[CertRat],
    integrand_raw: &[CertRat],
    out_raw: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    check_deg(outer_f_raw, budget)?;
    check_deg(inner_g_raw, budget)?;
    check_deg(integrand_raw, budget)?;
    check_deg(out_raw, budget)?;
    let bits = budget.max_int_bits;
    let outer_f = parse_canonical_poly(outer_f_raw, bits)?;
    let inner_g = parse_canonical_poly(inner_g_raw, bits)?;
    let integrand = parse_canonical_poly(integrand_raw, bits)?;
    let out = parse_canonical_poly(out_raw, bits)?;

    if poly_compose_exact(&outer_f, &inner_g, budget)? != out {
        return Err(CertError::ConclusionMismatch);
    }
    if poly_deriv(&out, bits)? != integrand {
        return Err(CertError::ConclusionMismatch);
    }
    let df = poly_deriv(&outer_f, bits)?;
    let dg = poly_deriv(&inner_g, bits)?;
    let chain = poly_mul_exact(&poly_compose_exact(&df, &inner_g, budget)?, &dg, budget)?;
    if chain != integrand {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies FTC evaluation bar `integral_a^b p dx = [F]_a^b = fb - fa = total`.
#[allow(clippy::too_many_arguments)]
pub fn check_ftc_bar_q(
    poly_raw: &[CertRat],
    antideriv_raw: &[CertRat],
    a_raw: &CertRat,
    b_raw: &CertRat,
    fa_raw: &CertRat,
    fb_raw: &CertRat,
    total_raw: &CertRat,
    budget: &Budget,
) -> Result<(), CertError> {
    check_deg(poly_raw, budget)?;
    check_deg(antideriv_raw, budget)?;
    let bits = budget.max_int_bits;
    let p = parse_canonical_poly(poly_raw, bits)?;
    let f = parse_canonical_poly(antideriv_raw, bits)?;
    let (a, b) = (a_raw.to_exact(bits)?, b_raw.to_exact(bits)?);
    let (fa, fb, total) = (
        fa_raw.to_exact(bits)?,
        fb_raw.to_exact(bits)?,
        total_raw.to_exact(bits)?,
    );
    if poly_deriv(&f, bits)? != p
        || poly_eval(&f, &a, bits)? != fa
        || poly_eval(&f, &b, bits)? != fb
        || fb.checked_sub(&fa, bits)? != total
    {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}

/// Verifies integrating-factor ODE step `mu != 0`, `mu' = mu * p`, `(mu * y)' = mu * q`.
pub fn check_ode_step_q(
    p_raw: &[CertRat],
    q_raw: &[CertRat],
    mu_raw: &[CertRat],
    y_raw: &[CertRat],
    budget: &Budget,
) -> Result<(), CertError> {
    check_deg(p_raw, budget)?;
    check_deg(q_raw, budget)?;
    check_deg(mu_raw, budget)?;
    check_deg(y_raw, budget)?;
    let bits = budget.max_int_bits;
    let p = parse_canonical_poly(p_raw, bits)?;
    let q = parse_canonical_poly(q_raw, bits)?;
    let mu = parse_canonical_poly(mu_raw, bits)?;
    let y = parse_canonical_poly(y_raw, bits)?;
    if mu.is_empty() {
        return Err(CertError::ConclusionMismatch);
    }
    let dmu = poly_deriv(&mu, bits)?;
    if dmu != poly_mul_exact(&mu, &p, budget)? {
        return Err(CertError::ConclusionMismatch);
    }
    let mu_y_deriv = poly_deriv(&poly_mul_exact(&mu, &y, budget)?, bits)?;
    if mu_y_deriv != poly_mul_exact(&mu, &q, budget)? {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(())
}
