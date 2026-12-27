//! Independent replay of claims over one real indeterminate.
//!
//! The producer supplies a square-free cover and ordered root isolators.
//! This module checks the cover, all original domains, truth on every cell
//! and coverage of the proposed conclusion. No approximate evaluation occurs.

mod arithmetic;
mod basis;
mod expression;
mod table;
mod wire;

use crate::{Budget, CertError};
use std::fmt;
pub use wire::{
    Cell, Certificate, Decision, Goal, Location, Mode, Op, Order, Point, Program, Report, Request,
    State, Term, Witness,
};
type Result<T> = std::result::Result<T, CertError>;

/// This schema is separate from the earlier topic-specific v1 format.
pub const VERSION: u32 = 2;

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

struct Meter<'a> {
    limit: Limits,
    external: &'a mut dyn FnMut(u64, usize) -> Result<()>,
}
impl fmt::Debug for Meter<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Meter")
            .field("remaining", &self.limit)
            .finish_non_exhaustive()
    }
}
impl Meter<'_> {
    fn pay(&mut self, work: usize, bytes: usize) -> Result<()> {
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
    fn bits(&self) -> u64 {
        self.limit.arithmetic.max_int_bits
    }
}

/// Compute the sole report justified by the caller's question and an untrusted
/// witness. The callback charges a hosting request and can cancel the replay.
pub fn replay_with(
    request: &Request,
    witness: &Witness,
    limits: Limits,
    charge: &mut dyn FnMut(u64, usize) -> Result<()>,
) -> Result<Report> {
    let mut m = Meter {
        limit: limits,
        external: charge,
    };
    let arity = if matches!(request.goal, Goal::Solve | Goal::Sign) {
        1
    } else {
        2
    };
    if request.inputs.len() != arity || request.variable.is_empty() {
        return Err(CertError::InvalidTargetArity);
    }
    m.pay(request.variable.len(), 0)?;
    let line = basis::Line::check(witness, &mut m)?;
    table::evaluate(request, &line, &mut m)
}

pub fn replay(request: &Request, witness: &Witness, limits: Limits) -> Result<Report> {
    replay_with(request, witness, limits, &mut |_, _| Ok(()))
}

/// Verify evidence against a request constructed independently of the envelope.
pub fn verify_with(
    expected: &Request,
    proof: &Certificate,
    limits: Limits,
    charge: &mut dyn FnMut(u64, usize) -> Result<()>,
) -> Result<Report> {
    if proof.version != VERSION {
        return Err(CertError::UnsupportedVersion(proof.version));
    }
    if expected != &proof.request {
        return Err(CertError::ClaimMismatch);
    }
    let actual = replay_with(expected, &proof.witness, limits, charge)?;
    if actual != proof.report {
        return Err(CertError::ConclusionMismatch);
    }
    Ok(actual)
}

pub fn verify(expected: &Request, proof: &Certificate, limits: Limits) -> Result<Report> {
    verify_with(expected, proof, limits, &mut |_, _| Ok(()))
}

pub fn decode(json: &str) -> Result<Certificate> {
    crate::reject_duplicate_json_keys(json)?;
    if !json.trim_start().starts_with('{') {
        return Err(CertError::MalformedEnvelope("expected_object"));
    }
    // Serde also accepts some enums as objects and can ignore fields on
    // internally tagged unit variants. Require the exact wire shape while
    // still allowing whitespace, escaped strings and arbitrary key order.
    use serde::Deserialize;
    let malformed = |_| CertError::MalformedEnvelope("invalid_real_certificate");
    let data: serde_json::Value = serde_json::from_str(json).map_err(malformed)?;
    let cert = Certificate::deserialize(&data).map_err(malformed)?;
    if serde_json::to_value(&cert).map_err(malformed)? != data {
        return Err(CertError::MalformedEnvelope("noncanonical_fields"));
    }
    Ok(cert)
}

pub fn verify_json(expected: &Request, json: &str, limits: Limits) -> Result<Report> {
    verify(expected, &decode(json)?, limits)
}
