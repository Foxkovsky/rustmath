//! Joint linear elimination over the current parameter.
use super::{Axis, CertError, Evaluator, Line, Meter, Op, Q, Result, Scalar, take_row};
use crate::real::{arithmetic::P, basis::SignDomain};

pub(super) fn select(
    selected: &[usize],
    rows: &[[usize; 2]],
    used: &mut [bool],
    m: &mut Meter<'_>,
) -> Result<Vec<[usize; 2]>> {
    if selected.is_empty() || selected.len() > rows.len() {
        return Err(CertError::InvalidTargetArity);
    }
    m.pay(
        selected.len(),
        selected.len().saturating_mul(size_of::<[usize; 2]>()),
    )?;
    selected.iter().map(|&i| take_row(rows, i, used)).collect()
}

/// Any solution obeys S*y = -T for S = sum A², T = sum A*B.
/// If S vanishes, either some B is nonzero (inconsistent) or every
/// y is possible. Locate these fibers before excluding the zeros of S.
/// The caller still rechecks the full system to establish consistency.
pub(super) fn solve(
    eval: &mut Evaluator<'_>,
    axis: &Axis<'_>,
    name: &str,
    roots: &[[usize; 2]],
    fibers: bool,
    m: &mut Meter<'_>,
) -> Result<(Scalar, Vec<Q>)> {
    let forms = eval.forms(roots, &[name], axis, m)?;
    let get = |i: usize| forms[i].as_ref().ok_or(CertError::InvalidTargetArity);
    let line = eval.line;
    let mut valid = eval.known_domain(axis, m)?;
    let mut common = P::new();
    let mut sum = None;
    for &[l, r] in roots {
        let values = get(l)?.combine(Op::Subtract, get(r)?, line, m)?.0;
        let [b, a]: [Scalar; 2] = values
            .try_into()
            .map_err(|_| CertError::UnsupportedOperator)?;
        for term in [&a, &b] {
            term.require_defined(&mut valid, line, m)?;
            if common.len() != 1 {
                let p = term.numerator_copy(m)?;
                common = m.gcd(common, p)?;
            }
        }
        sum = Some(accumulate(sum, a, b, roots.len() == 1, line, m)?);
    }
    // A replayed prefix follows only the regular part. Its parent
    // already enumerated all free fibers on the preceding axis.
    let points = if fibers {
        line.common_points(&common, &valid, m)?
    } else {
        vec![]
    };
    let (s, t) = sum.ok_or(CertError::InvalidTargetArity)?;
    let value = t.unary(Op::Negate, m)?.binary(Op::Divide, &s, line, m)?;
    Ok((value, points))
}

fn accumulate(
    sum: Option<(Scalar, Scalar)>,
    a: Scalar,
    b: Scalar,
    single: bool,
    line: &Line,
    m: &mut Meter<'_>,
) -> Result<(Scalar, Scalar)> {
    if single {
        return Ok((a, b));
    }
    m.pay(line.len(), line.len().saturating_mul(4))?;
    let s = a.binary(Op::Multiply, &a, line, m)?;
    let t = a.binary(Op::Multiply, &b, line, m)?;
    match sum {
        Some((u, v)) => Ok((
            s.binary(Op::Add, &u, line, m)?,
            t.binary(Op::Add, &v, line, m)?,
        )),
        None => Ok((s, t)),
    }
}
