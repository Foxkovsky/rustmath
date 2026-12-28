//! Optional explanations and repairs. The verdict about the submitted work
//! is always retained alongside any independently rechecked alternative.
use crate::{
    Budget, Chain, ChainCheck, ChainIssue, Checked, CheckedSection, Counterexample, LinkCheck,
    Query, Reason, Result, RewriteCheck, Section, Session, State, Status, StepCheck,
    space::{Evidence, Space},
};
use serde::{Deserialize, Serialize};

/// A sample on a checked line. For section claims the full vector is
/// expressed in the exact coordinate order requested by the caller.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ReviewWitness {
    #[serde(flatten)]
    pub parameter: Counterexample,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub chart: Option<usize>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub variables: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub coordinates: Vec<String>,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ReviewMode {
    #[default]
    Validate,
    Diagnose,
    Repair,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Issue {
    LostSolutions,
    ExtraSolutions,
    ChangedSolutions,
    ExtendedDomain,
    RestrictedDomain,
    ChangedDomain,
    ValueChanged,
    WrongReason,
    Unresolved,
    MissingCase,
    InvalidFilter,
    InvalidExclusion,
    UnjustifiedAnswer,
    IncompleteDerivation,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Diagnosis {
    pub issue: Issue,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub node: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub obligation: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub witness: Option<ReviewWitness>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Change {
    ReplaceReason,
    AddMissingSolutions,
    RemoveExtraSolutions,
    CorrectSolutions,
    RestoreSignCondition,
    AddCase,
    AssembleAnswer,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Review<C, R> {
    pub original: C,
    pub diagnosis: Option<Diagnosis>,
    pub repair: Option<R>,
}

/// In a replacement the original goal, left operand and premises are fixed.
/// A guarded rewrite also carries a proof of equality of the domains.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StepRepair<P = Checked> {
    Replacement {
        change: Change,
        right: String,
        reason: Reason,
        check: Box<StepCheck<P>>,
    },
    Guarded(Box<RewriteCheck<P>>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ChainRepair<P = Checked> {
    pub change: Change,
    pub proposed: Chain,
    pub check: ChainCheck<P>,
}

pub type StepReview<P = Checked> = Review<StepCheck<P>, StepRepair<P>>;
pub type ChainReview<P = Checked> = Review<ChainCheck<P>, ChainRepair<P>>;

impl Session {
    pub fn review_step(
        &self,
        query: Query<'_>,
        reason: Option<&Reason>,
        mode: ReviewMode,
        b: &mut Budget,
    ) -> Result<StepReview> {
        review_step(self, query, reason, mode, b)
    }
    pub fn review_chain(
        &self,
        submitted: &Chain,
        mode: ReviewMode,
        b: &mut Budget,
    ) -> Result<ChainReview> {
        review_chain(self, submitted, mode, b)
    }
}

impl Section {
    pub fn review_step(
        &self,
        query: Query<'_>,
        reason: Option<&Reason>,
        mode: ReviewMode,
        b: &mut Budget,
    ) -> Result<StepReview<CheckedSection>> {
        review_step(self, query, reason, mode, b)
    }
    pub fn review_chain(
        &self,
        submitted: &Chain,
        mode: ReviewMode,
        b: &mut Budget,
    ) -> Result<ChainReview<CheckedSection>> {
        review_chain(self, submitted, mode, b)
    }
}

fn review_step<D: Space>(
    space: &D,
    query: Query<'_>,
    reason: Option<&Reason>,
    mode: ReviewMode,
    b: &mut Budget,
) -> Result<StepReview<D::Proof>> {
    let original = crate::step::verify(space, query, reason, b)?;
    let diagnosis = if mode != ReviewMode::Validate && !original.accepted() {
        Some(step_issue(&original, None, b)?)
    } else {
        None
    };
    let repair = if mode == ReviewMode::Repair && diagnosis.is_some() {
        crate::repair::step(space, &original, b)?
    } else {
        None
    };
    Ok(Review {
        original,
        diagnosis,
        repair,
    })
}

fn review_chain<D: Space>(
    space: &D,
    submitted: &Chain,
    mode: ReviewMode,
    b: &mut Budget,
) -> Result<ChainReview<D::Proof>> {
    let original = crate::chain::verify(space, submitted, b)?;
    let diagnosis = match (mode, original.issue()) {
        (ReviewMode::Validate, _) | (_, None) => None,
        (_, Some(issue)) => Some(chain_issue(&original, issue, b)?),
    };
    let repair = if mode == ReviewMode::Repair && diagnosis.is_some() {
        crate::repair::chain(space, submitted, &original, b)?
    } else {
        None
    };
    Ok(Review {
        original,
        diagnosis,
        repair,
    })
}

fn diagnose(
    issue: Issue,
    node: Option<usize>,
    check: &impl Evidence,
    b: &mut Budget,
) -> Result<Diagnosis> {
    Ok(Diagnosis {
        issue,
        node,
        obligation: None,
        witness: check.witness(b)?,
    })
}

fn discrepancy(check: &impl Evidence) -> Issue {
    let mut lost = false;
    let mut extra = false;
    let mut smaller = false;
    let mut larger = false;
    for (_, cell) in check.cells().filter(|(_, cell)| cell.admitted) {
        lost |= cell.left == State::True && cell.right != State::True;
        extra |= cell.left != State::True && cell.right == State::True;
        smaller |= cell.left.is_defined() && !cell.right.is_defined();
        larger |= !cell.left.is_defined() && cell.right.is_defined();
    }
    match (lost, extra, smaller, larger) {
        (true, true, ..) => Issue::ChangedSolutions,
        (true, false, ..) => Issue::LostSolutions,
        (false, true, ..) => Issue::ExtraSolutions,
        (_, _, true, true) => Issue::ChangedDomain,
        (_, _, true, _) => Issue::RestrictedDomain,
        (_, _, _, true) => Issue::ExtendedDomain,
        _ => Issue::ValueChanged,
    }
}

fn step_issue<P: Evidence>(
    step: &StepCheck<P>,
    node: Option<usize>,
    b: &mut Budget,
) -> Result<Diagnosis> {
    let claim = step.statement();
    match claim.status() {
        Status::Unknown => diagnose(Issue::Unresolved, node, claim, b),
        Status::Disproved => diagnose(discrepancy(claim), node, claim, b),
        Status::Certified => {
            let failed = step
                .obligations()
                .iter()
                .find(|o| o.proof.status() != Status::Certified);
            let mut issue = diagnose(
                Issue::WrongReason,
                node,
                failed.map_or(claim, |o| &o.proof),
                b,
            )?;
            issue.obligation = failed.map(|o| o.kind);
            Ok(issue)
        }
    }
}

fn chain_issue<P: Evidence>(
    chain: &ChainCheck<P>,
    issue: ChainIssue,
    b: &mut Budget,
) -> Result<Diagnosis> {
    let missing = crate::Error::Invariant("chain issue lacks evidence");
    match issue {
        ChainIssue::InvalidLink { node } => {
            match chain.links().get(node.saturating_sub(1)).ok_or(missing)? {
                LinkCheck::Step(s) => step_issue(s, Some(node), b),
                LinkCheck::Filter { subset, exact } => {
                    let proof = if subset.status() != Status::Certified {
                        subset
                    } else {
                        exact
                    };
                    diagnose(Issue::InvalidFilter, Some(node), proof.as_ref(), b)
                }
                LinkCheck::Exclude(c) => {
                    diagnose(Issue::InvalidExclusion, Some(node), c.as_ref(), b)
                }
                LinkCheck::Blocked { .. } => {
                    Err(crate::Error::Invariant("first invalid link is blocked"))
                }
            }
        }
        ChainIssue::MissingCase { parent } => {
            let split = chain
                .cases()
                .iter()
                .find(|c| c.parent == parent)
                .ok_or(missing)?;
            diagnose(Issue::MissingCase, Some(parent), &split.coverage, b)
        }
        ChainIssue::UnjustifiedAnswer {} => diagnose(
            Issue::UnjustifiedAnswer,
            None,
            chain.assembly().ok_or(missing)?,
            b,
        ),
        ChainIssue::IncompleteDerivation {} => {
            diagnose(Issue::IncompleteDerivation, None, chain.endpoint(), b)
        }
    }
}
