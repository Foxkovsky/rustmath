//! Domain-masking and `require` / `element_reals` helpers for `expression::Value`.
use super::super::{CertError, Meter, Result, State, basis::SignDomain};
use super::{Form, Value, restrict};
use State::{True, Undefined};

pub(in crate::real) fn mask_from_dependency(
    dependency: &Value,
    valid: &mut [bool],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<()> {
    let intersect = |valid: &mut [bool], mask: Vec<bool>| {
        for (v, ok) in valid.iter_mut().zip(mask) {
            *v &= ok;
        }
    };
    match dependency {
        Value::SameBase(x) => intersect(valid, x.defined_mask(line, m)?),
        Value::Exp(x) => intersect(valid, x.defined_mask(line, m)?),
        Value::SurdExp(x) => intersect(valid, x.defined_mask(line, m)?),
        Value::VarExp(x) => intersect(valid, x.defined_mask(m)?),
        Value::Factored(x) => intersect(valid, x.defined_mask(line, m)?),
        Value::LinCombo(x) => intersect(valid, x.defined_mask(m)?),
        Value::TransRad(x) => intersect(valid, x.defined_mask(m)?),
        Value::Log(x) => intersect(valid, x.defined_mask(line, m)?),
        Value::Radical(x) => restrict(valid, &x.scale),
        Value::Scalar(arg) if arg.form == Form::PLAIN => {
            for (v, ok) in valid.iter_mut().zip(&arg.valid) {
                *v &= *ok;
            }
            restrict(valid, &line.signs(&arg.q, m)?);
        }
        Value::Scalar(arg) => {
            let mask = arg
                .signs(line, m)?
                .into_iter()
                .map(|s| s.is_some())
                .collect();
            intersect(valid, mask);
        }
        _ => return Err(CertError::UnsupportedOperator),
    }
    Ok(())
}

fn apply_valid_mask(dst: &mut [bool], valid: &[bool]) {
    dst.iter_mut().zip(valid).for_each(|(v, &ok)| *v &= ok);
}

pub(super) fn mask_value(value: &Value, valid: &[bool], m: &mut Meter<'_>) -> Result<Value> {
    Ok(match value {
        Value::SameBase(x) => {
            let mut out = x.duplicate(m)?;
            apply_valid_mask(&mut out.valid, valid);
            Value::SameBase(Box::new(out))
        }
        Value::Exp(x) => {
            let mut out = x.duplicate(m)?;
            apply_valid_mask(&mut out.valid, valid);
            Value::Exp(Box::new(out))
        }
        Value::SurdExp(x) => {
            let mut out = x.duplicate(m)?;
            apply_valid_mask(&mut out.valid, valid);
            Value::SurdExp(Box::new(out))
        }
        Value::VarExp(x) => {
            let mut out = x.duplicate(m)?;
            apply_valid_mask(&mut out.valid, valid);
            Value::VarExp(Box::new(out))
        }
        Value::Factored(x) => {
            let mut out = x.duplicate(m)?;
            apply_valid_mask(&mut out.valid, valid);
            Value::Factored(Box::new(out))
        }
        Value::LinCombo(x) => {
            let mut out = x.duplicate(m)?;
            apply_valid_mask(&mut out.valid, valid);
            Value::LinCombo(Box::new(out))
        }
        Value::TransRad(x) => {
            let mut out = x.duplicate(m)?;
            out.apply_mask(valid);
            Value::TransRad(Box::new(out))
        }
        Value::Log(x) => {
            let mut out = x.duplicate(m)?;
            out.apply_mask(valid, m)?;
            Value::Log(Box::new(out))
        }
        Value::Radical(x) => {
            let mut out = x.duplicate(m)?;
            out.mask_all(valid);
            Value::Radical(Box::new(out))
        }
        Value::Scalar(x) => {
            let mut out = x.duplicate(m)?;
            apply_valid_mask(&mut out.valid, valid);
            Value::Scalar(out)
        }
        Value::Predicate(test) => Value::Predicate(
            test.iter()
                .zip(valid)
                .map(|(v, &ok)| if ok { *v } else { Undefined })
                .collect(),
        ),
        _ => return Err(CertError::UnsupportedOperator),
    })
}

pub(super) fn require(
    value: &Value,
    operands: &[&Value],
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Value> {
    m.pay(line.len(), line.len().saturating_mul(4))?;
    let mut valid = vec![true; line.len()];
    for dependency in operands {
        m.pay(line.len(), 0)?;
        mask_from_dependency(dependency, &mut valid, line, m)?;
    }
    mask_value(value, &valid, m)
}

pub(super) fn element_reals(
    value: &Value,
    line: &dyn SignDomain,
    m: &mut Meter<'_>,
) -> Result<Value> {
    let to_state = |ok: bool| if ok { True } else { Undefined };
    let states = match value {
        Value::Log(x) => x.defined_mask(line, m)?.into_iter().map(to_state).collect(),
        Value::SameBase(x) => x.defined_mask(line, m)?.into_iter().map(to_state).collect(),
        Value::Exp(x) => x.defined_mask(line, m)?.into_iter().map(to_state).collect(),
        Value::SurdExp(x) => x.defined_mask(line, m)?.into_iter().map(to_state).collect(),
        Value::VarExp(x) => x.defined_mask(m)?.into_iter().map(to_state).collect(),
        Value::Factored(x) => x.defined_mask(line, m)?.into_iter().map(to_state).collect(),
        Value::LinCombo(x) => x.defined_mask(m)?.into_iter().map(to_state).collect(),
        Value::TransRad(x) => x.defined_mask(m)?.into_iter().map(to_state).collect(),
        Value::Radical(x) => x.scale.iter().map(|&s| to_state(s != 0)).collect(),
        Value::Scalar(x) => x
            .signs(line, m)?
            .iter()
            .map(|v| to_state(v.is_some()))
            .collect(),
        _ => return Err(CertError::UnsupportedOperator),
    };
    Ok(Value::Predicate(states))
}
