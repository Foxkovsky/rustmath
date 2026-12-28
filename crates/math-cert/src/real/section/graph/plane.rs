//! Independent replay of two polynomial identities in Q[t,y].
//! Neither rank decisions nor a choice of a good projection is trusted.
use super::{
    Axis, CertError, Coordinate, Evaluator, Line, Meter, Op, Q, Result, Scalar, SignDomain,
    equations, linear,
};
use crate::real::{
    arithmetic::{P, coefficients, constant, polynomial},
    section::Plane,
};
use std::collections::BTreeMap;

type Row = Vec<P>;

fn rows(system: &linear::Request, slope: &Q, line: &Line, m: &mut Meter<'_>) -> Result<Vec<Row>> {
    system.indices(m)?;
    let [x, y] = system.variables.as_slice() else {
        return Err(CertError::InvalidTargetArity);
    };
    let sides = equations(&system.input, m)?;
    let mut evaluator = Evaluator::new(&system.input.terms, line, m)?;
    let table = evaluator.collect_forms(&sides, &[y], &Axis::Free(x), Some((x, slope)), m)?;
    let at = |j: usize| table[j].as_ref().ok_or(CertError::InvalidTargetArity);
    m.pay(sides.len(), sides.len().saturating_mul(size_of::<Row>()))?;
    sides
        .into_iter()
        .map(|[a, b]| {
            let form = at(a)?.combine(Op::Subtract, at(b)?, line, m)?;
            m.pay(form.0.len(), form.0.len().saturating_mul(size_of::<P>()))?;
            let mut row = form
                .0
                .into_iter()
                .map(|s| s.into_polynomial(m))
                .collect::<Result<Row>>()?;
            while row.last().is_some_and(P::is_empty) {
                row.pop();
            }
            Ok(row)
        })
        .collect()
}

// The nested arrays are in original equation order, then ascending
// y powers. The inner vector gives a polynomial in t.
fn sum(weights: &[Vec<Vec<String>>], rows: &[Row], m: &mut Meter<'_>) -> Result<Row> {
    if weights.len() != rows.len() {
        return Err(CertError::InvalidTargetArity);
    }
    let mut out = Row::new();
    for (w, row) in weights.iter().zip(rows) {
        if w.last().is_some_and(Vec::is_empty) || (row.is_empty() && !w.is_empty()) {
            return Err(CertError::NonCanonicalWitness);
        }
        if w.is_empty() {
            continue;
        }
        let n = row.len().saturating_add(w.len() - 1);
        m.coefficients(n)?;
        if n > out.len() {
            out.resize_with(n, P::new);
        }
        for (i, c) in w.iter().enumerate() {
            let p = coefficients(c, m)?;
            if p.is_empty() {
                continue;
            }
            m.pay(row.len(), 0)?;
            for (slot, value) in out[i..].iter_mut().zip(row) {
                let product = m.product(&p, value)?;
                *slot = m.combine(slot, &product, false)?;
            }
        }
    }
    while out.last().is_some_and(P::is_empty) {
        out.pop();
    }
    Ok(out)
}

fn remainder(a: &P, b: &P, g: &[Q], m: &mut Meter<'_>) -> Result<P> {
    let t = m.product(a, b)?;
    Ok(m.divide(&t, g)?.1)
}

// Multiply by y-u repeatedly in (Q[t]/S)[y]. This keeps t degrees
// bounded even when the lifting identity uses a high power.
fn lifting(mut sum: Row, power: usize, u: &P, s: &P, m: &mut Meter<'_>) -> Result<()> {
    m.coefficients(power + 1)?;
    let mut target = vec![P::new(); power + 1];
    target[0] = vec![Q::one()];
    for j in 1..=power {
        m.pay(j, 0)?;
        for k in (0..=j).rev() {
            let v = remainder(&target[k], u, s, m)?;
            let previous = if k == 0 { &[][..] } else { &target[k - 1][..] };
            target[k] = m.combine(previous, &v, true)?;
        }
    }
    if sum.len() <= power {
        sum.resize_with(power + 1, P::new);
    }
    for (slot, t) in sum.iter_mut().zip(target) {
        *slot = m.combine(slot, &t, true)?;
    }
    for p in sum {
        m.divides(&p, s)?;
    }
    Ok(())
}

fn domain(proof: &Plane, rows: &[Row], u: &P, m: &mut Meter<'_>) -> Result<P> {
    let max = rows
        .iter()
        .map(|p| p.len().saturating_sub(1))
        .max()
        .unwrap_or_default();
    if proof.power == 0 || proof.power > max.max(1) {
        return Err(CertError::NonCanonicalWitness);
    }
    let eliminate = sum(&proof.eliminate, rows, m)?;
    let [r] = eliminate.as_slice() else {
        return Err(CertError::CompletenessUnproved);
    };
    let mut g = m.square_free(r)?;
    if u.len() >= g.len() {
        return Err(CertError::NonCanonicalWitness);
    }
    lifting(sum(&proof.recover, rows, m)?, proof.power, u, &g, m)?;
    // Every point lies on y=u(t), and its parameter is a root of g.
    // Intersect with every original equation to show the converse.
    for row in rows {
        if g.len() == 1 {
            break;
        }
        let mut h = vec![];
        for c in row.iter().rev() {
            let v = remainder(&h, u, &g, m)?;
            h = m.combine(&v, c, false)?;
        }
        g = m.gcd(g, h)?;
    }
    let claimed = polynomial(&proof.eliminant, m)?;
    if g.len() != claimed.len() {
        return Err(CertError::CompletenessUnproved);
    }
    m.divides(&g, &claimed)?;
    Ok(claimed)
}

pub(in crate::real::section) fn check<'a>(
    system: &'a linear::Request,
    proof: &Plane,
    line: &Line,
    m: &mut Meter<'_>,
) -> Result<(Axis<'a>, Vec<Coordinate>)> {
    let slope = Q::from_pair(proof.shear, 1, m.bits())?;
    let rows = rows(system, &slope, line, m)?;
    let y = coefficients(&proof.ordinate, m)?;
    let g = domain(proof, &rows, &y, m)?;
    let sy = m.product(&constant(slope), &y)?;
    let x = m.combine(&[Q::zero(), Q::one()], &sy, true)?;
    m.pay(3 * line.len(), 3 * line.len() + 512)?;
    let valid = line.signs(&g, m)?.into_iter().map(|s| s == 0).collect();
    let values = BTreeMap::from([
        (system.variables[0].as_str(), Scalar::new(x, line)),
        (system.variables[1].as_str(), Scalar::new(y, line)),
    ]);
    let coordinates = super::coordinates(&values, &system.variables, m)?;
    Ok((Axis::Graph { values, valid }, coordinates))
}
