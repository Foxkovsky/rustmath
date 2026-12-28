//! Shared, nonrecursive certificate programs and bounded arithmetic input.
//! Each checker supplies its own typed operations for the same wire graph.

use crate::{Budget, CertError, ExactRat as Q};
use serde::{Deserialize, Serialize};
use std::fmt;
type Result<T> = std::result::Result<T, CertError>;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Mode {
    School,
    Programmable,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Op {
    Add,
    Subtract,
    Negate,
    Multiply,
    Divide,
    Power,
    Sqrt,
    Root,
    Ln,
    Log,
    Abs,
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    And,
    Or,
    Not,
    Implies,
    Equivalent,
    Element,
    Require,
    System,
    List,
    Matrix,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Term {
    Number { decimal: String },
    Variable { name: String },
    Reals,
    Apply { op: Op, args: Vec<u32> },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Program {
    /// The last instruction is the root. All instructions must be reachable.
    pub terms: Vec<Term>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Limits {
    pub arithmetic: Budget,
    pub operations: u64,
    pub bytes: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            arithmetic: Budget {
                max_depth: 128,
                max_nodes: 65_536,
                max_degree: 2_048,
                max_exponent: 65_536,
                max_int_bits: 16_384,
            },
            operations: 2_000_000,
            bytes: 64 * 1024 * 1024,
        }
    }
}

pub(crate) struct Meter<'a> {
    pub(crate) limit: Limits,
    pub(crate) external: &'a mut dyn FnMut(u64, usize) -> Result<()>,
}
impl fmt::Debug for Meter<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Meter")
            .field("remaining", &self.limit)
            .finish_non_exhaustive()
    }
}
impl Meter<'_> {
    pub(crate) fn pay(&mut self, work: usize, bytes: usize) -> Result<()> {
        let units = u64::try_from(work).map_err(|_| CertError::BudgetExceeded("operations"))?;
        self.limit.operations = self
            .limit
            .operations
            .checked_sub(units)
            .ok_or(CertError::BudgetExceeded("operations"))?;
        self.limit.bytes = self
            .limit
            .bytes
            .checked_sub(bytes)
            .ok_or(CertError::BudgetExceeded("bytes"))?;
        (self.external)(units, bytes)
    }
    pub(crate) fn bits(&self) -> u64 {
        self.limit.arithmetic.max_int_bits
    }
}

pub(crate) fn rational(text: &str, m: &mut Meter<'_>) -> Result<Q> {
    m.pay(text.len(), text.len().saturating_mul(4))?;
    if text.len() as u64 > m.bits().saturating_add(4) {
        return Err(CertError::BudgetExceeded("coefficient"));
    }
    let (a, d) = text.split_once('/').unwrap_or((text, "1"));
    let q = Q::from_decimal_pair(a, d, m.bits())?;
    if q.canonical() != text {
        return Err(CertError::NonCanonicalRational);
    }
    Ok(q)
}

pub(crate) fn decimal(text: &str, m: &mut Meter<'_>) -> Result<Q> {
    m.pay(text.len(), text.len().saturating_mul(8))?;
    if text.len() as u64 > m.bits().saturating_add(3) {
        return Err(CertError::BudgetExceeded("literal"));
    }
    let (whole, frac) = text.split_once('.').unwrap_or((text, ""));
    if whole.is_empty()
        || (whole.starts_with('0') && whole.len() > 1)
        || text.ends_with('.')
        || frac.ends_with('0')
        || !whole
            .bytes()
            .chain(frac.bytes())
            .all(|c| c.is_ascii_digit())
    {
        return Err(CertError::NonCanonicalRational);
    }
    if frac.is_empty() {
        return rational(whole, m);
    }
    let digits = format!("{whole}{frac}");
    let n = digits.trim_start_matches('0');
    let numerator = rational(n, m)?;
    let denominator = rational(&format!("1{}", "0".repeat(frac.len())), m)?;
    numerator.checked_div(&denominator, m.bits())
}

/// Decode an untrusted JSON envelope with the same strict field and
/// duplicate-key checks as the built-in formats. This checks only the
/// encoding. The caller must still check each mathematical claim.
pub fn decode<T: serde::de::DeserializeOwned + Serialize>(
    json: &str,
    error: &'static str,
) -> Result<T> {
    crate::reject_duplicate_json_keys(json)?;
    if !json.trim_start().starts_with('{') {
        return Err(CertError::MalformedEnvelope("expected_object"));
    }
    // Serde also accepts some enums as objects and can ignore fields on
    // internally tagged unit variants. Require the exact wire shape while
    // still allowing whitespace, escaped strings and arbitrary key order.
    let malformed = |_| CertError::MalformedEnvelope(error);
    let data: serde_json::Value = serde_json::from_str(json).map_err(malformed)?;
    let cert = T::deserialize(&data).map_err(malformed)?;
    if serde_json::to_value(&cert).map_err(malformed)? != data {
        return Err(CertError::MalformedEnvelope("noncanonical_fields"));
    }
    Ok(cert)
}

impl Program {
    /// Evaluate only backward edges. The last result is the sole root,
    /// so direct use of every earlier term implies total reachability.
    pub(crate) fn evaluate<V>(
        &self,
        m: &mut Meter<'_>,
        mut eval: impl FnMut(&Term, &[&V], &mut Meter<'_>) -> Result<V>,
    ) -> Result<V> {
        let n = self.terms.len();
        if n == 0 {
            return Err(CertError::MalformedEnvelope("empty_program"));
        }
        if n > m.limit.arithmetic.max_nodes {
            return Err(CertError::BudgetExceeded("nodes"));
        }
        m.pay(n, n.saturating_mul(size_of::<V>() + 16))?;
        let mut values = Vec::with_capacity(n);
        let mut used = vec![false; n];
        let mut depths = vec![1usize; n];
        for (i, t) in self.terms.iter().enumerate() {
            let args = match t {
                Term::Apply { args, .. } => args.as_slice(),
                _ => &[],
            };
            m.pay(args.len(), args.len().saturating_mul(size_of::<&V>()))?;
            let mut operands = Vec::with_capacity(args.len());
            for index in args {
                let j = *index as usize;
                let arg = values
                    .get(j)
                    .ok_or(CertError::MalformedEnvelope("forward_reference"))?;
                depths[i] = depths[i].max(1 + depths[j]);
                used[j] = true;
                operands.push(arg);
            }
            if depths[i] > m.limit.arithmetic.max_depth {
                return Err(CertError::BudgetExceeded("depth"));
            }
            let v = eval(t, &operands, m)?;
            values.push(v);
        }
        if used[..n - 1].iter().any(|v| !*v) {
            return Err(CertError::MalformedEnvelope("unreachable_term"));
        }
        values
            .pop()
            .ok_or(CertError::MalformedEnvelope("empty_program"))
    }
}
