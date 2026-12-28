//! Recover A*y + B by induction on the original DAG. Dependence is
//! syntactic, so cancellation never permits a hidden denominator in y.
use super::{
    Axis, CertError, Evaluator, Line, Meter, Op, Q, Result, Scalar, SignDomain, Term, Value,
    take_row,
};
use crate::real::arithmetic::P;

struct Form {
    a: Option<Scalar>,
    b: Scalar,
}

impl Form {
    fn combine(&self, op: Op, r: &Self, line: &Line, m: &mut Meter<'_>) -> Result<Self> {
        let a = match (op, &self.a, &r.a) {
            (Op::Add | Op::Subtract, Some(x), Some(y)) => Some(x.binary(op, y, line, m)?),
            (Op::Add | Op::Subtract, Some(x), None) => Some(x.duplicate(m)?),
            (Op::Add, None, Some(y)) => Some(y.duplicate(m)?),
            (Op::Subtract, None, Some(y)) => Some(y.unary(Op::Negate, m)?),
            (Op::Multiply | Op::Divide, Some(x), None) => Some(x.binary(op, &r.b, line, m)?),
            (Op::Multiply, None, Some(y)) => Some(y.binary(op, &self.b, line, m)?),
            (_, None, None) => None,
            _ => return Err(CertError::UnsupportedOperator),
        };
        Ok(Self {
            a,
            b: self.b.binary(op, &r.b, line, m)?,
        })
    }
}

/// Only visit the subgraph supporting the selected rows. Unrelated
/// equations may still refer to coordinates bound later in the proof.
fn ancestors(terms: &[Term], roots: &[[usize; 2]], m: &mut Meter<'_>) -> Result<Vec<bool>> {
    m.pay(terms.len(), terms.len())?;
    let mut needed = vec![false; terms.len()];
    for &[l, r] in roots {
        needed[l] = true;
        needed[r] = true;
    }
    for (i, t) in terms.iter().enumerate().rev() {
        if needed[i]
            && let Term::Apply { args, .. } = t
        {
            m.pay(args.len(), 0)?;
            for &j in args {
                needed[j as usize] = true;
            }
        }
    }
    Ok(needed)
}

impl Evaluator<'_> {
    fn forms(
        &mut self,
        roots: &[[usize; 2]],
        name: &str,
        axis: &Axis<'_>,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<Form>>> {
        let n = self.terms.len();
        let needed = ancestors(self.terms, roots, m)?;
        m.pay(n, n.saturating_mul(size_of::<Option<Form>>()))?;
        let mut table: Vec<Option<Form>> = (0..n).map(|_| None).collect();
        let line = self.line;
        for (i, t) in self.terms.iter().enumerate() {
            if !needed[i] {
                continue;
            }
            let entry = |j: u32| {
                table[j as usize]
                    .as_ref()
                    .ok_or(CertError::InvalidTargetArity)
            };
            m.pay(line.len(), line.len().saturating_mul(2))?;
            let form = match t {
                Term::Variable { name: v } if v == name => Form {
                    a: Some(Scalar::new(vec![Q::one()], line)),
                    b: Scalar::new(vec![], line),
                },
                Term::Apply { op, args }
                    if args
                        .iter()
                        .any(|j| table[*j as usize].as_ref().is_some_and(|v| v.a.is_some())) =>
                {
                    match (*op, args.as_slice()) {
                        (Op::Negate, [id]) => {
                            let arg = entry(*id)?;
                            Form {
                                a: Some(
                                    arg.a
                                        .as_ref()
                                        .ok_or(CertError::InvalidTargetArity)?
                                        .unary(*op, m)?,
                                ),
                                b: arg.b.unary(*op, m)?,
                            }
                        }
                        (_, [l, r]) => entry(*l)?.combine(*op, entry(*r)?, line, m)?,
                        _ => return Err(CertError::UnsupportedOperator),
                    }
                }
                _ => {
                    let Value::Scalar(s) = self.read(i, axis, m)? else {
                        return Err(CertError::UnsupportedOperator);
                    };
                    Form {
                        a: None,
                        b: s.duplicate(m)?,
                    }
                }
            };
            table[i] = Some(form);
        }
        Ok(table)
    }
}

/// Any solution obeys S*y = -T for S = sum A², T = sum A*B.
/// If S vanishes, either some B is nonzero (inconsistent) or every
/// y is possible. Locate these fibers before excluding the zeros of S.
/// The caller still rechecks the full system to establish consistency.
pub(super) fn solve(
    eval: &mut Evaluator<'_>,
    axis: &Axis<'_>,
    name: &str,
    rows: &[[usize; 2]],
    selected: &[usize],
    used: &mut [bool],
    m: &mut Meter<'_>,
) -> Result<(Scalar, Vec<Q>)> {
    if selected.is_empty() || selected.len() > rows.len() {
        return Err(CertError::InvalidTargetArity);
    }
    m.pay(
        selected.len(),
        selected.len().saturating_mul(size_of::<[usize; 2]>()),
    )?;
    let roots = selected
        .iter()
        .map(|&i| take_row(rows, i, used))
        .collect::<Result<Vec<_>>>()?;
    let forms = eval.forms(&roots, name, axis, m)?;
    let get = |i: usize| forms[i].as_ref().ok_or(CertError::InvalidTargetArity);
    let line = eval.line;
    let mut valid = eval.known_domain(axis, m)?;
    let mut common = P::new();
    let mut sum = None;
    for [l, r] in roots {
        let Form { a, b } = get(l)?.combine(Op::Subtract, get(r)?, line, m)?;
        let a = a.ok_or(CertError::InvalidTargetArity)?;
        for term in [&a, &b] {
            term.require_defined(&mut valid, line, m)?;
            if common.len() != 1 {
                let p = term.numerator_copy(m)?;
                common = m.gcd(common, p)?;
            }
        }
        sum = Some(accumulate(sum, a, b, selected.len() == 1, line, m)?);
    }
    let points = line.common_points(&common, &valid, m)?;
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
