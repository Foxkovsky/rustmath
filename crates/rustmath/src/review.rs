//! Optional explanations and repairs. The verdict about the submitted work
//! is always retained alongside any independently rechecked alternative.
use crate::{
    Budget, Chain, ChainCheck, ChainIssue, Checked, Counterexample, LinkCheck, Query, Reason,
    Result, RewriteCheck, Session, State, Status, StepCheck,
};
use serde::{Deserialize, Serialize};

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
    pub witness: Option<Counterexample>,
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
pub enum StepRepair {
    Replacement {
        change: Change,
        right: String,
        reason: Reason,
        check: Box<StepCheck>,
    },
    Guarded(Box<RewriteCheck>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ChainRepair {
    pub change: Change,
    pub proposed: Chain,
    pub check: ChainCheck,
}

pub type StepReview = Review<StepCheck, StepRepair>;
pub type ChainReview = Review<ChainCheck, ChainRepair>;

impl Session {
    pub fn review_step(
        &self,
        query: Query<'_>,
        reason: Option<&Reason>,
        mode: ReviewMode,
        b: &mut Budget,
    ) -> Result<StepReview> {
        let original = self.verify_step(query, reason, b)?;
        let diagnosis = (mode != ReviewMode::Validate && !original.accepted())
            .then(|| step_issue(&original, None));
        let repair = if mode == ReviewMode::Repair && diagnosis.is_some() {
            self.repair_step(&original, b)?
        } else {
            None
        };
        Ok(Review {
            original,
            diagnosis,
            repair,
        })
    }

    pub fn review_chain(
        &self,
        submitted: &Chain,
        mode: ReviewMode,
        b: &mut Budget,
    ) -> Result<ChainReview> {
        let original = self.verify_chain(submitted, b)?;
        let diagnosis = if mode != ReviewMode::Validate {
            chain_issue(&original)
        } else {
            None
        };
        let repair = if mode == ReviewMode::Repair && diagnosis.is_some() {
            self.repair_chain(submitted, &original, b)?
        } else {
            None
        };
        Ok(Review {
            original,
            diagnosis,
            repair,
        })
    }
}

fn diagnose(issue: Issue, node: Option<usize>, check: &Checked) -> Diagnosis {
    Diagnosis {
        issue,
        node,
        obligation: None,
        witness: check.conclusion().counterexample.clone(),
    }
}

fn discrepancy(check: &Checked) -> Issue {
    let c = check.certificate();
    let mut lost = false;
    let mut extra = false;
    let mut smaller = false;
    let mut larger = false;
    for cell in c.report.cells.iter().filter(|cell| cell.admitted) {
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

fn step_issue(step: &StepCheck, node: Option<usize>) -> Diagnosis {
    let claim = step.statement();
    match claim.conclusion().status {
        Status::Unknown => diagnose(Issue::Unresolved, node, claim),
        Status::Disproved => diagnose(discrepancy(claim), node, claim),
        Status::Certified => {
            let failed = step
                .obligations()
                .iter()
                .find(|o| o.proof.conclusion().status != Status::Certified);
            let mut issue = diagnose(Issue::WrongReason, node, failed.map_or(claim, |o| &o.proof));
            issue.obligation = failed.map(|o| o.kind);
            issue
        }
    }
}

fn chain_issue(chain: &ChainCheck) -> Option<Diagnosis> {
    Some(match chain.issue()? {
        ChainIssue::InvalidLink { node } => match chain.links().get(node.checked_sub(1)?)? {
            LinkCheck::Step(s) => step_issue(s, Some(node)),
            LinkCheck::Filter { subset, exact } => {
                let proof = if subset.conclusion().status != Status::Certified {
                    subset
                } else {
                    exact
                };
                diagnose(Issue::InvalidFilter, Some(node), proof)
            }
            LinkCheck::Exclude(c) => diagnose(Issue::InvalidExclusion, Some(node), c),
            LinkCheck::Blocked { .. } => return None,
        },
        ChainIssue::MissingCase { parent } => {
            let split = chain.cases().iter().find(|c| c.parent == parent)?;
            diagnose(Issue::MissingCase, Some(parent), &split.coverage)
        }
        ChainIssue::UnjustifiedAnswer {} => {
            diagnose(Issue::UnjustifiedAnswer, None, chain.assembly()?)
        }
        ChainIssue::IncompleteDerivation {} => {
            diagnose(Issue::IncompleteDerivation, None, chain.endpoint())
        }
    })
}
