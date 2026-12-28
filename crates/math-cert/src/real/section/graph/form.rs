//! Structural degree in a single coordinate or joint affine coefficients
//! in a list of coordinates. Divisors and partial operations may only
//! use coordinates that are already known.
//! Trailing zeros persist until all their domain restrictions are checked.
use super::{
    Axis, CertError, Evaluator, Line, Meter, Op, Q, Result, Scalar, SignDomain, Term, Value,
};

pub(super) struct Form(pub Vec<Scalar>);

impl Form {
    fn variable(
        name: &str,
        names: &[&str],
        shear: Option<(&str, &Q)>,
        line: &Line,
        m: &mut Meter<'_>,
    ) -> Result<Option<Self>> {
        m.pay(names.len().saturating_mul(name.len() + 1), 0)?;
        if let Some((x, s)) = shear
            && name == x
        {
            // Keep the y slot even for a zero shear. A denominator
            // depending on either input cannot become a scalar.
            let t = Scalar::new(vec![Q::zero(), Q::one()], line);
            let slope = Scalar::new(crate::real::arithmetic::constant(s.neg()), line);
            return Ok(Some(Form(vec![t, slope])));
        }
        let Some(i) = names.iter().position(|v| *v == name) else {
            return Ok(None);
        };
        m.pay(i, i.saturating_mul(size_of::<Scalar>() + line.len()))?;
        let mut terms = Vec::with_capacity(i + 2);
        terms.resize_with(i + 1, || Scalar::new(vec![], line));
        terms.push(Scalar::new(vec![Q::one()], line));
        Ok(Some(Self(terms)))
    }

    fn dependent(&self) -> bool {
        self.0.len() > 1
    }

    fn neg(&self, m: &mut Meter<'_>) -> Result<Self> {
        m.pay(
            self.0.len(),
            self.0.len().saturating_mul(size_of::<Scalar>()),
        )?;
        self.0
            .iter()
            .map(|x| x.unary(Op::Negate, m))
            .collect::<Result<_>>()
            .map(Self)
    }

    fn product(&self, r: &Self, line: &Line, m: &mut Meter<'_>) -> Result<Self> {
        let n = self.0.len().saturating_add(r.0.len() - 1);
        m.coefficients(n)?;
        m.pay(
            n,
            n.saturating_mul(size_of::<Scalar>())
                .saturating_add(n.saturating_mul(line.len())),
        )?;
        let mut out: Vec<Scalar> = (0..n).map(|_| Scalar::new(vec![], line)).collect();
        for (i, p) in self.0.iter().enumerate() {
            for (j, q) in r.0.iter().enumerate() {
                m.pay(line.len(), 2 * line.len())?;
                let t = p.binary(Op::Multiply, q, line, m)?;
                out[i + j] = out[i + j].binary(Op::Add, &t, line, m)?;
            }
        }
        Ok(Self(out))
    }

    fn pow(&self, exponent: &Scalar, line: &Line, m: &mut Meter<'_>) -> Result<Self> {
        let n = exponent
            .constant(m)?
            .canonical()
            .parse::<u32>()
            .map_err(|_| CertError::UnsupportedOperator)?;
        if n == 0 {
            return Err(CertError::UnsupportedOperator);
        }
        if n > m.limit.arithmetic.max_exponent {
            return Err(CertError::BudgetExceeded("exponent"));
        }
        m.coefficients(
            (self.0.len() - 1)
                .saturating_mul(n as usize)
                .saturating_add(1),
        )?;
        let mut result = Self(
            self.0
                .iter()
                .map(|p| p.duplicate(m))
                .collect::<Result<_>>()?,
        );
        for i in (0..n.ilog2()).rev() {
            result = result.product(&result, line, m)?;
            if n & (1 << i) != 0 {
                result = result.product(self, line, m)?;
            }
        }
        Ok(result)
    }

    pub(super) fn combine(&self, op: Op, r: &Self, line: &Line, m: &mut Meter<'_>) -> Result<Self> {
        match op {
            Op::Multiply => return self.product(r, line, m),
            Op::Power if !r.dependent() => return self.pow(&r.0[0], line, m),
            Op::Divide if !r.dependent() => {}
            Op::Add | Op::Subtract => {}
            _ => return Err(CertError::UnsupportedOperator),
        }
        let count = self.0.len().max(r.0.len());
        m.pay(
            count,
            count
                .saturating_mul(size_of::<Scalar>())
                .saturating_add(line.len()),
        )?;
        let mut out = Vec::with_capacity(count);
        let zero = Scalar::new(vec![], line);
        for i in 0..count {
            let lhs = self.0.get(i).unwrap_or(&zero);
            let rhs = if op == Op::Divide {
                &r.0[0]
            } else {
                r.0.get(i).unwrap_or(&zero)
            };
            m.pay(line.len(), line.len())?;
            out.push(lhs.binary(op, rhs, line, m)?);
        }
        Ok(Self(out))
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
    pub(super) fn forms(
        &mut self,
        roots: &[[usize; 2]],
        names: &[&str],
        axis: &Axis<'_>,
        m: &mut Meter<'_>,
    ) -> Result<Vec<Option<Form>>> {
        self.collect_forms(roots, names, axis, None, m)
    }

    pub(super) fn collect_forms(
        &mut self,
        roots: &[[usize; 2]],
        names: &[&str],
        axis: &Axis<'_>,
        shear: Option<(&str, &Q)>,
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
            m.pay(
                line.len(),
                line.len().saturating_mul(2) + 2 * size_of::<Scalar>(),
            )?;
            if let Term::Variable { name } = t
                && let Some(v) = Form::variable(name, names, shear, line, m)?
            {
                table[i] = Some(v);
                continue;
            }
            let form = match t {
                Term::Apply { op, args }
                    if args
                        .iter()
                        .any(|j| table[*j as usize].as_ref().is_some_and(Form::dependent)) =>
                {
                    match (*op, args.as_slice()) {
                        (Op::Negate, [id]) => entry(*id)?.neg(m)?,
                        (_, [l, r]) => {
                            let (a, d) = (entry(*l)?, entry(*r)?);
                            // Index j is the j-th variable in a joint form.
                            // Only scalar multiplication preserves that meaning.
                            if names.len() > 1
                                && ((*op == Op::Multiply && a.dependent() && d.dependent())
                                    || (*op == Op::Power
                                        && (d.dependent() || d.0[0].constant(m)? != Q::one())))
                            {
                                return Err(CertError::UnsupportedOperator);
                            }
                            a.combine(*op, d, line, m)?
                        }
                        _ => return Err(CertError::UnsupportedOperator),
                    }
                }
                _ => {
                    let Value::Scalar(s) = self.read(i, axis, m)? else {
                        return Err(CertError::UnsupportedOperator);
                    };
                    Form(vec![s.duplicate(m)?])
                }
            };
            table[i] = Some(form);
        }
        Ok(table)
    }
}
