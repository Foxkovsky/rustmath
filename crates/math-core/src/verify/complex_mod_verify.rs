#![forbid(unsafe_code)]
//! Independent TCB verification for complex modulus equations `a*|z| + b*z = c`
//! strictly under `BaseSet::Complex`.

use crate::ast::{BaseSet, Expr, FuncKind, RelOp, Root, SymbolId, VerifyFailure};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;

use super::complex_verify_core::{Complex, split};
use super::exact_eval;
use super::obligations::VerificationContext;

const MAX_DEPTH: usize = 48;

/// Verifies the unique solution of `a*|z| + b*z = c` under `BaseSet::Complex`.
pub(super) fn check_modulus_eq(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
    roots: &[Root],
    degree: u8,
) -> Option<VerifyFailure> {
    if degree != 1 || roots.len() != 1 || roots[0].multiplicity != 1 {
        return Some(VerifyFailure::VietaMismatch);
    }
    if let Some(failure) = super::root_check::complex_nonzero_guard(ctx, var, &roots[0].expr) {
        return Some(failure);
    }
    let Some((a, b, c)) = parse_modulus_eq(ctx.original_problem, var) else {
        return Some(VerifyFailure::VietaMismatch);
    };
    let Some(expected) = unique_modulus_candidate(&a, &b, &c) else {
        return Some(VerifyFailure::VietaMismatch);
    };
    let Some(claimed) = split(&roots[0].expr) else {
        return Some(VerifyFailure::InvalidRoot(roots[0].expr.clone()));
    };
    if claimed == expected && modulus_satisfies(&a, &b, &c, &claimed) == Some(true) {
        None
    } else {
        Some(VerifyFailure::InvalidRoot(roots[0].expr.clone()))
    }
}

/// Independently proves `NoSolution` for an infeasible complex modulus equation `a*|z| + b*z = c`.
pub(crate) fn check_complex_modulus_no_solution(
    ctx: &VerificationContext<'_>,
    var: &SymbolId,
) -> bool {
    if ctx.active_domain.base_set != BaseSet::Complex {
        return false;
    }
    let syms = ctx.original_problem.free_symbols();
    if syms.len() != 1 || !syms.contains(var) {
        return false;
    }
    let Some((a, b, c)) = parse_modulus_eq(ctx.original_problem, var) else {
        return false;
    };
    let Some(candidate) = unique_modulus_candidate(&a, &b, &c) else {
        return false;
    };
    modulus_satisfies(&a, &b, &c, &candidate) == Some(false)
}

/// Parses `a * |var| + b * var = c` where `a, b ∈ Q \ {0}`, `a^2 == b^2`, `c ∈ QuadSurd[i]`.
fn parse_modulus_eq(problem: &Expr, var: &SymbolId) -> Option<(Rat, Rat, Complex)> {
    let Expr::Rel(RelOp::Eq, left, right) = problem else {
        return None;
    };
    let residual = Expr::add(vec![
        left.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), right.as_ref().clone()]),
    ]);
    let mut terms = Vec::new();
    flatten_add(&residual, &mut terms, 0)?;
    let (mut a, mut b, mut c_neg) = (
        Rat::zero(),
        Rat::zero(),
        Complex::real(QuadSurd::from_rat(&Rat::zero())),
    );
    for term in terms {
        if !term.free_symbols().contains(var) {
            c_neg = c_neg.add(&split(term)?)?;
        } else if let Some(coeff) = abs_var_coeff(term, var) {
            a = a.checked_add(&coeff).ok()?;
        } else {
            let coeff = lin_var_coeff(term, var)?;
            b = b.checked_add(&coeff).ok()?;
        }
    }
    if a.is_zero() || b.is_zero() || a.checked_mul(&a).ok()? != b.checked_mul(&b).ok()? {
        return None;
    }
    let zero_c = Complex::real(QuadSurd::from_rat(&Rat::zero()));
    let c = zero_c.sub(&c_neg)?;
    Some((a, b, c))
}

fn unique_modulus_candidate(a: &Rat, b: &Rat, c: &Complex) -> Option<Complex> {
    if c.re.is_zero() {
        return None;
    }
    let b_surd = QuadSurd::from_rat(b);
    let a_surd = QuadSurd::from_rat(a);
    let y = c.im.checked_div(&b_surd).ok()?;
    let c_re_sq = c.re.checked_mul(&c.re).ok()?;
    let ay = a_surd.checked_mul(&y).ok()?;
    let ay_sq = ay.checked_mul(&ay).ok()?;
    let num = c_re_sq.checked_sub(&ay_sq).ok()?;
    let den = QuadSurd::from_rat(&Rat::from_i64(2))
        .checked_mul(&b_surd)
        .ok()?
        .checked_mul(&c.re)
        .ok()?;
    let x = num.checked_div(&den).ok()?;
    Some(Complex::new(x, y))
}

fn modulus_satisfies(a: &Rat, b: &Rat, c: &Complex, z: &Complex) -> Option<bool> {
    let abs_z = z.abs()?;
    let a_c = Complex::real(QuadSurd::from_rat(a));
    let b_c = Complex::real(QuadSurd::from_rat(b));
    let t1 = a_c.mul(&Complex::real(abs_z))?;
    let t2 = b_c.mul(z)?;
    let lhs = t1.add(&t2)?;
    Some(lhs == *c)
}

fn abs_var_coeff(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    if let Expr::Func(FuncKind::Abs, args) = expr
        && let [Expr::Symbol(s)] = args.as_slice()
        && s == var
    {
        return Some(Rat::one());
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let (mut coeff, mut seen) = (Rat::one(), false);
    for item in items {
        if let Expr::Func(FuncKind::Abs, args) = item
            && let [Expr::Symbol(s)] = args.as_slice()
            && s == var
            && !seen
        {
            seen = true;
        } else {
            coeff = coeff
                .checked_mul(&exact_eval::constant_rational(item)?)
                .ok()?;
        }
    }
    seen.then_some(coeff)
}

fn lin_var_coeff(expr: &Expr, var: &SymbolId) -> Option<Rat> {
    if matches!(expr, Expr::Symbol(s) if s == var) {
        return Some(Rat::one());
    }
    let Expr::Mul(items) = expr else {
        return None;
    };
    let (mut coeff, mut seen) = (Rat::one(), false);
    for item in items {
        if matches!(item, Expr::Symbol(s) if s == var) && !seen {
            seen = true;
        } else {
            coeff = coeff
                .checked_mul(&exact_eval::constant_rational(item)?)
                .ok()?;
        }
    }
    seen.then_some(coeff)
}

fn flatten_add<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>, depth: usize) -> Option<()> {
    if depth > MAX_DEPTH {
        return None;
    }
    match expr {
        Expr::Add(items) => {
            for item in items {
                flatten_add(item, out, depth + 1)?;
            }
        }
        other => out.push(other),
    }
    Some(())
}
