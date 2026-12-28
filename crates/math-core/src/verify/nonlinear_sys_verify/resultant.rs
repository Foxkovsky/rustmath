//! Independent checks of a plane projection and real solutions on each fiber.
#![forbid(unsafe_code)]

use crate::ast::{
    Answer, BaseSet, Confidence, Expr, RelOp, Step, StepDetail, SubProofRole, SymbolId,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::{MAX_POLY_DEGREE, MultiPoly, UniPoly, surd_poly::fiber_zero};
use crate::verify::exact_eval;

use super::ext2::{verify_answer_soundness, verify_back_sub_gate};
use super::resultant_surd::{Row, count};
use super::{VerificationContext, substitution::check_count};

pub(super) struct Problem {
    pub(super) equations: [MultiPoly; 2],
    pub(super) poles: Vec<MultiPoly>,
}

impl Problem {
    pub(super) fn read(rows: &[Expr]) -> Option<Self> {
        let [a, b] = rows else { return None };
        let mut poles = Vec::new();
        let equations = [row_to_poly(a, &mut poles)?, row_to_poly(b, &mut poles)?];
        Some(Self { equations, poles })
    }

    fn orient(&self, x: &SymbolId, y: &SymbolId) -> Option<([Row; 2], Vec<Row>)> {
        let read = |p: &MultiPoly| Row::from_multi(p, y, x);
        let f = [read(&self.equations[0])?, read(&self.equations[1])?];
        let poles = self.poles.iter().map(read).collect::<Option<Vec<_>>>()?;
        Some((f, poles))
    }
}

/// Evaluate the original rows over both coordinate fields. Expanding
/// the substituted expressions into one radical could lose a field.
pub(super) fn check_points(
    rows: &[Expr],
    vars: &[SymbolId],
    points: &[super::ext2::Tuple],
) -> Option<bool> {
    let [x, y] = vars else {
        return None;
    };
    if !rows.iter().all(crate::poly::bivariate::bounded_row) {
        return None;
    }
    let (f, poles) = Problem::read(rows)?.orient(x, y)?;
    for point in points {
        let xv = exact_eval::constant_expr_value(point.get(x)?)?;
        let yv = exact_eval::constant_expr_value(point.get(y)?)?;
        for (factors, zero) in [(&f[..], true), (&poles[..], false)] {
            for p in factors {
                if fiber_zero(&p.eval_param(&xv)?, &yv)? != zero {
                    return Some(false);
                }
            }
        }
    }
    Some(true)
}

pub(super) fn check(
    ctx: &VerificationContext<'_>,
    step: &Step,
    rows: &[Expr],
    vars: &[SymbolId; 2],
) -> Option<()> {
    let source = Problem::read(rows)?;
    let free = step.after.free_symbols();
    for [x, y] in [[&vars[0], &vars[1]], [&vars[1], &vars[0]]] {
        if free.iter().any(|t| t != x) {
            continue;
        }
        let claimed = eq_unipoly(&step.after, x)?;
        let (f, poles) = source.orient(x, y)?;
        if covers(&f, &claimed, x).is_none() {
            continue;
        }
        return match step.rule.as_str() {
            "kernel_eliminate_variable"
                if crate::verify::is_no_op(&step.before, ctx.original_problem)
                    && step.args.is_empty() =>
            {
                verify_answer_soundness(ctx, vars)
            }
            "system_nonlinear_solve_reduced" => {
                let mut n = 0;
                for root in checked_roots(step, x, &claimed)? {
                    n += count(&f, &poles, &root)?;
                }
                check_count(ctx, n)
            }
            "system_nonlinear_back_sub" => verify_back_sub_gate(ctx, step, vars),
            _ => None,
        };
    }
    None
}

pub(super) fn eq_unipoly(e: &Expr, var: &SymbolId) -> Option<UniPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = e else {
        return None;
    };
    let diff = Expr::add(vec![
        l.as_ref().clone(),
        Expr::mul(vec![Expr::int(-1), r.as_ref().clone()]),
    ]);
    UniPoly::from_expr(&diff, var).ok()?
}

fn row_to_poly(row: &Expr, guards: &mut Vec<MultiPoly>) -> Option<MultiPoly> {
    let Expr::Rel(RelOp::Eq, l, r) = row else {
        return None;
    };
    let (nl, dl) = expr_to_frac(l, guards)?;
    let (nr, dr) = expr_to_frac(r, guards)?;
    if dl == dr {
        return nl.checked_sub(&nr).ok();
    }
    nl.checked_mul(&dr)
        .ok()?
        .checked_sub(&nr.checked_mul(&dl).ok()?)
        .ok()
}

fn expr_to_frac(e: &Expr, guards: &mut Vec<MultiPoly>) -> Option<(MultiPoly, MultiPoly)> {
    match e {
        Expr::Int(n) => Some((
            MultiPoly::constant(Rat::from_int(n.clone())),
            MultiPoly::one(),
        )),
        Expr::Rat(r) => Some((MultiPoly::constant(r.clone()), MultiPoly::one())),
        Expr::Symbol(s) => Some((MultiPoly::var(s.clone()), MultiPoly::one())),
        Expr::Add(xs) => {
            let (mut num, mut den) = (MultiPoly::zero(), MultiPoly::one());
            for x in xs {
                let (nx, dx) = expr_to_frac(x, guards)?;
                if den == dx {
                    num = num.checked_add(&nx).ok()?;
                    continue;
                }
                num = num
                    .checked_mul(&dx)
                    .ok()?
                    .checked_add(&nx.checked_mul(&den).ok()?)
                    .ok()?;
                den = den.checked_mul(&dx).ok()?;
            }
            Some((num, den))
        }
        Expr::Mul(xs) => {
            let (mut num, mut den) = (MultiPoly::one(), MultiPoly::one());
            for x in xs {
                let (nx, dx) = expr_to_frac(x, guards)?;
                num = num.checked_mul(&nx).ok()?;
                den = den.checked_mul(&dx).ok()?;
            }
            Some((num, den))
        }
        Expr::Pow(b, exp) => {
            let Expr::Int(k) = exp.as_ref() else {
                return None;
            };
            let ki = k.to_i64()?;
            if ki.unsigned_abs() > MAX_POLY_DEGREE as u64 {
                return None;
            }
            let (nb, db) = expr_to_frac(b, guards)?;
            if ki <= 0 {
                if nb.is_zero() {
                    return None;
                }
                if nb.as_constant().is_none() {
                    guards.push(nb.clone());
                }
            }
            let n = u32::try_from(ki.unsigned_abs()).ok()?;
            let pn = nb.checked_pow(n).ok()?;
            let pd = db.checked_pow(n).ok()?;
            Some(if ki > 0 { (pn, pd) } else { (pd, pn) })
        }
        _ => None,
    }
}

// An exact leading cancellation uses a unimodular row operation, so
// it works even where its multiplier vanishes. It keeps powers of
// repeated rows out of the determinant and often leaves a scalar row.
fn reduce(mut a: Row, mut b: Row) -> [Row; 2] {
    while a.coeffs.len() > 1 && b.coeffs.len() > 1 {
        if a.coeffs.len() < b.coeffs.len() {
            std::mem::swap(&mut a, &mut b);
        }
        if let Some(r) = cancel(&a, &b) {
            a = r;
        } else if a.coeffs.len() == b.coeffs.len()
            && let Some(r) = cancel(&b, &a)
        {
            b = r;
        } else {
            break;
        }
    }
    [a, b]
}

fn cancel(a: &Row, b: &Row) -> Option<Row> {
    let (q, r) = a.lead()?.checked_div_rem(b.lead()?).ok()?;
    if !r.is_zero() {
        return None;
    }
    let mut out = a.coeffs.clone();
    for (v, w) in out.iter_mut().rev().zip(b.coeffs.iter().rev()) {
        *v = v.checked_sub(&q.checked_mul(w).ok()?).ok()?;
    }
    if !out.last()?.is_zero() {
        return None;
    }
    Some(Row::from_coeffs(out))
}

// Check necessity of the proposed projection independently. Away from the
// common zeros of the leading coefficients, the Sylvester determinant detects
// exactly the common finite zeros. On their locus it can lose both degrees.
fn covers(rows: &[Row; 2], p: &UniPoly, x: &SymbolId) -> Option<()> {
    let [a, b] = reduce(rows[0].clone(), rows[1].clone());
    let r = resultant(&a.coeffs, &b.coeffs, x)?;
    if r.is_zero() || p.is_zero() {
        return None;
    }
    let outside = strip(r, p, x)?;
    if outside.as_constant().is_some() {
        return Some(());
    }
    let leading = a.lead()?.checked_gcd(b.lead()?).ok()?;
    strip(outside, &leading, x)?.as_constant()?;
    let repeated = leading.checked_gcd(&leading.derivative().ok()?).ok()?;
    let sf = leading.checked_div_rem(&repeated).ok()?.0;
    let missing = sf.checked_div_rem(&sf.checked_gcd(p).ok()?).ok()?.0;
    no_finite(&a.coeffs, &b.coeffs, &missing, x)
}

fn strip(mut r: MultiPoly, p: &UniPoly, x: &SymbolId) -> Option<MultiPoly> {
    while r.as_constant().is_none() {
        let common = common_factor(&r, p, x)?;
        if common.degree() == Some(0) {
            break;
        }
        r = r.exact_div(&lift(&common, x)?).ok()??;
    }
    Some(r)
}

// r may have much higher degree than the claimed projection. Horner
// reduction keeps the intermediate degrees bounded by deg(p).
fn common_factor(r: &MultiPoly, p: &UniPoly, x: &SymbolId) -> Option<UniPoly> {
    if p.degree()? == 0 {
        return Some(UniPoly::one());
    }
    let var = UniPoly::from_coeffs(vec![Rat::zero(), Rat::one()]).ok()?;
    let terms = r.coeffs_in(x);
    let mut rem = UniPoly::zero();
    for i in (0..=r.degree_in(x)).rev() {
        rem = rem.checked_mul(&var).ok()?;
        if let Some(c) = terms.get(&i) {
            rem = rem
                .checked_add(&UniPoly::constant(c.as_constant()?.clone()))
                .ok()?;
        }
        rem = rem.checked_div_rem(p).ok()?.1;
    }
    p.checked_gcd(&rem).ok()
}

// Split the omitted leading locus until both specialized degrees are
// fixed. A nonzero constant already proves inconsistency on a component.
fn no_finite(a: &[UniPoly], b: &[UniPoly], q: &UniPoly, x: &SymbolId) -> Option<()> {
    if q.degree()? == 0 {
        return Some(());
    }
    for (u, v) in [(a, b), (b, a)] {
        if let Some((lead, rest)) = u.split_last() {
            let zeros = q.checked_gcd(lead).ok()?;
            if zeros.degree()? != 0 {
                no_finite(rest, v, &zeros, x)?;
                return no_finite(u, v, &q.checked_div_rem(&zeros).ok()?.0, x);
            }
            if rest.is_empty() {
                return Some(());
            }
        }
    }
    let r = resultant(a, b, x)?;
    (common_factor(&r, q, x)?.degree() == Some(0)).then_some(())
}

fn lift(p: &UniPoly, x: &SymbolId) -> Option<MultiPoly> {
    MultiPoly::from_expr(&p.to_expr(x)).ok()?
}

fn resultant(a: &[UniPoly], b: &[UniPoly], x: &SymbolId) -> Option<MultiPoly> {
    let (m, n) = (a.len().checked_sub(1)?, b.len().checked_sub(1)?);
    if m == 0 && n == 0 {
        return lift(&a[0].checked_gcd(&b[0]).ok()?, x);
    }
    if m == 0 {
        return lift(&a[0], x);
    }
    if n == 0 {
        return lift(&b[0], x);
    }
    let mut matrix = vec![vec![MultiPoly::zero(); m + n]; m + n];
    let (top, bottom) = matrix.split_at_mut(n);
    for (block, coeffs) in [(top, a), (bottom, b)] {
        for (j, p) in coeffs.iter().rev().enumerate() {
            let value = lift(p, x)?;
            for (i, row) in block.iter_mut().enumerate() {
                row[i + j] = value.clone();
            }
        }
    }
    determinant(matrix)
}

// Only the zero set is needed, so row swaps do not need a sign.
fn determinant(mut a: Vec<Vec<MultiPoly>>) -> Option<MultiPoly> {
    let n = a.len();
    let mut prev = MultiPoly::one();
    for k in 0..n - 1 {
        let j = (k..n).find(|&r| !a[r][k].is_zero())?;
        a.swap(k, j);
        let (done, rest) = a.split_at_mut(k + 1);
        let row = &done[k];
        let pivot = &row[k];
        for other in rest {
            let c = std::mem::replace(&mut other[k], MultiPoly::zero());
            for (v, w) in other[k + 1..].iter_mut().zip(&row[k + 1..]) {
                let num = pivot
                    .checked_mul(v)
                    .ok()?
                    .checked_sub(&c.checked_mul(w).ok()?)
                    .ok()?;
                *v = num.exact_div(&prev).ok()??;
            }
        }
        prev = pivot.clone();
    }
    a.pop()?.pop()
}

pub(super) fn checked_roots(step: &Step, x: &SymbolId, p: &UniPoly) -> Option<Vec<QuadSurd>> {
    let Some(StepDetail::SubProof(proof)) = &step.detail else {
        return None;
    };
    if step.before != step.after
        || step.args != [Expr::Symbol(x.clone())]
        || proof.problem != step.after
        || proof.role != SubProofRole::SystemEliminated
        || proof.confidence != Confidence::Proved
        || proof.domain.base_set != BaseSet::Real
        || !proof.domain.constraints.is_empty()
        || (proof.target_vars != std::slice::from_ref(x)
            && !(proof.target_vars.is_empty() && p.degree() == Some(0)))
    {
        return None;
    }
    super::projection::check_roots(&proof.answer, p)?;
    match &proof.answer {
        Answer::RootSet { roots, .. } => roots
            .iter()
            .map(|r| crate::verify::exact_eval::constant_expr_value(&r.expr))
            .collect(),
        Answer::NoSolution { .. } => Some(Vec::new()),
        _ => None,
    }
}
