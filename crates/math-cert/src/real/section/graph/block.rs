//! Completing a chart by an exact left multiplier. Reconstruct the
//! coefficients and the scale from the original rows. The last test of
//! all rows in the parent module establishes sufficiency.
use super::{
    Axis, CertError, Evaluator, Line, Meter, Op, Plan, Q, Result, Scalar, SignDomain, form::Form,
    pivot,
};
use crate::real::{arithmetic::coefficients, section::Block};

/// Multiply the affine rows, including their constant terms, by one
/// row of the witness. The same coefficient law works for every column.
fn combine(
    weights: &[Vec<String>],
    forms: &[Form],
    line: &Line,
    m: &mut Meter<'_>,
) -> Result<Form> {
    if weights.len() != forms.len() {
        return Err(CertError::InvalidTargetArity);
    }
    m.pay(weights.len() + line.len(), line.len() + size_of::<Scalar>())?;
    let mut result = Form(vec![Scalar::new(vec![], line)]);
    for (weight, form) in weights.iter().zip(forms) {
        let w = coefficients(weight, m)?;
        if w.is_empty() {
            continue;
        }
        m.pay(line.len(), line.len() + size_of::<Scalar>())?;
        let scale = Form(vec![Scalar::new(w, line)]);
        let term = scale.combine(Op::Multiply, form, line, m)?;
        result = result.combine(Op::Add, &term, line, m)?;
    }
    Ok(result)
}

/// Check W A = d I over rational functions and derive d y = v.
/// Equality of the diagonal entries is a polynomial identity.
fn identity(
    block: &Block,
    forms: &[Form],
    line: &Line,
    m: &mut Meter<'_>,
) -> Result<(Scalar, Vec<Scalar>)> {
    let n = block.left.len();
    m.pay(n, n.saturating_mul(size_of::<Scalar>()))?;
    let mut rhs = Vec::with_capacity(n);
    let mut scale: Option<Scalar> = None;
    for (i, w) in block.left.iter().enumerate() {
        let form = combine(w, forms, line, m)?.0;
        let (c, row) = form.split_first().ok_or(CertError::InvalidTargetArity)?;
        let d = row.get(i).ok_or(CertError::InvalidTargetArity)?;
        if d.parts().0.is_empty()
            || row
                .iter()
                .enumerate()
                .any(|(j, v)| i != j && !v.parts().0.is_empty())
        {
            return Err(CertError::ConclusionMismatch);
        }
        if let Some(first) = &scale {
            m.pay(line.len(), line.len())?;
            if !first.binary(Op::Subtract, d, line, m)?.parts().0.is_empty() {
                return Err(CertError::ConclusionMismatch);
            }
        } else {
            scale = Some(d.duplicate(m)?);
        }
        rhs.push(c.unary(Op::Negate, m)?);
    }
    Ok((scale.ok_or(CertError::InvalidTargetArity)?, rhs))
}

struct Solution {
    values: Vec<Scalar>,
    points: Vec<Q>,
}

fn solve(
    eval: &mut Evaluator<'_>,
    axis: &Axis<'_>,
    block: &Block,
    names: &[&str],
    rows: &[[usize; 2]],
    m: &mut Meter<'_>,
) -> Result<Solution> {
    let line = eval.line;
    let table = eval.forms(rows, names, axis, m)?;
    let get = |i: usize| table[i].as_ref().ok_or(CertError::InvalidTargetArity);
    let mut valid = eval.known_domain(axis, m)?;
    m.pay(rows.len(), rows.len().saturating_mul(size_of::<Form>()))?;
    let mut forms = Vec::with_capacity(rows.len());
    for &[l, r] in rows {
        let form = get(l)?.combine(Op::Subtract, get(r)?, line, m)?;
        if form.0.len() > names.len() + 1 {
            return Err(CertError::UnsupportedOperator);
        }
        // Include holes in zero coefficients, even for an unused row.
        for term in &form.0 {
            term.require_defined(&mut valid, line, m)?;
        }
        forms.push(form);
    }
    // Polynomial weights, sums and products preserve definedness on
    // this intersection. Only division by d introduces a new restriction.
    let (d, mut rhs) = identity(block, &forms, line, m)?;
    let mut common = d.numerator_copy(m)?;
    for v in &rhs {
        if common.len() == 1 {
            break;
        }
        let p = v.numerator_copy(m)?;
        common = m.gcd(common, p)?;
    }
    let points = line.common_points(&common, &valid, m)?;
    for v in &mut rhs {
        m.pay(line.len(), line.len())?;
        *v = v.binary(Op::Divide, &d, line, m)?;
    }
    Ok(Solution {
        values: rhs,
        points,
    })
}

impl<'a> Plan<'a> {
    pub(super) fn complete(
        &mut self,
        eval: &mut Evaluator<'_>,
        axis: &mut Axis<'a>,
        index: usize,
        proof: Option<&Block>,
        m: &mut Meter<'_>,
    ) -> Result<()> {
        let Axis::Graph { values, valid } = axis else {
            return Err(CertError::RouteMismatch);
        };
        if values.len() == self.names.len() {
            return if proof.is_none() {
                Ok(())
            } else {
                Err(CertError::RouteMismatch)
            };
        }
        m.pay(self.names.len(), self.names.len().saturating_mul(64))?;
        let mut columns = Vec::new();
        let mut names = Vec::new();
        for (j, key) in self.names.iter().enumerate() {
            m.pay(key.len(), 0)?;
            if !values.contains_key(key.as_str()) {
                columns.push(j);
                names.push(key.as_str());
            }
        }
        if self.walk.closed() && !valid.iter().any(|v| *v) && proof.is_none() {
            for name in names {
                m.pay(eval.line.len(), eval.line.len())?;
                values.insert(name, Scalar::new(vec![], eval.line));
            }
            return Ok(());
        }
        let block = proof.ok_or(CertError::InvalidTargetArity)?;
        if block.left.len() != names.len() || block.rows.len() < names.len() {
            return Err(CertError::InvalidTargetArity);
        }
        // The children will need the original block rows again.
        m.pay(self.used.len(), self.used.len())?;
        let rows = pivot::select(&block.rows, &self.rows, &mut self.used.clone(), m)?;
        let answer = solve(eval, axis, block, &names, &rows, m)?;
        if answer.points.len() != block.free.len()
            || (self.walk.inherited(index) && !answer.points.is_empty())
        {
            return Err(CertError::IncompleteCasePartition);
        }
        // Freeze the earlier coordinates before any division by d.
        for (q, &j) in answer.points.into_iter().zip(&block.free) {
            m.pay(columns.len(), size_of::<Q>())?;
            if !columns.contains(&j) {
                return Err(CertError::InvalidTargetArity);
            }
            self.walk.fibers(index, j, axis, &self.used, vec![q], m)?;
        }
        let Axis::Graph { values, valid } = axis else {
            return Err(CertError::RouteMismatch);
        };
        for (key, value) in names.into_iter().zip(answer.values) {
            value.require_defined(valid, eval.line, m)?;
            values.insert(key, value);
        }
        Ok(())
    }
}
