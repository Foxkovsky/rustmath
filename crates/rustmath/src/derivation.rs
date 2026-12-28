//! Replay an entire derivation without search or execution of definitions.
//! The caller supplies the expanded graph. The graph derives each expected
//! obligation in order and never accepts stored verdicts or control flow.
use crate::{
    Budget, CertError, Chain, ChainCheck, Checked, CheckedSection, Error, Expr, Goal, LinkCheck,
    Query, Reason, Result, RewriteCheck, Section, Session, StepCheck, Verdict, proof,
    space::{LeafProof, Space},
};
use serde::{Deserialize, Serialize};
use std::{cell::RefCell, sync::Arc, vec::IntoIter};

const VERSION: u32 = 1;

/// The exact expanded input for whole-derivation replay. The Session
/// supplies the interpretation and premises. A Section also fixes the
/// original equations and the ordered coordinates.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Submission {
    Step {
        goal: Goal,
        left: String,
        right: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        reason: Option<Reason>,
    },
    Chain(Chain),
    Rewrite {
        goal: Goal,
        left: String,
        right: String,
        guards: Vec<String>,
    },
}

impl Submission {
    /// Extra restrictions on the output of a conditional rewrite.
    /// Case guards on graph edges belong to their own local contexts.
    pub fn guards(&self) -> &[String] {
        match self {
            Self::Rewrite { guards, .. } => guards,
            _ => &[],
        }
    }
}

/// Successful replay can establish an error in the submitted reasoning.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DerivationCheck<P = Checked> {
    Step(StepCheck<P>),
    Chain(ChainCheck<P>),
    Rewrite(RewriteCheck<P>),
}

impl<P: Verdict> DerivationCheck<P> {
    pub fn accepted(&self) -> bool {
        match self {
            Self::Step(s) => s.accepted(),
            Self::Chain(c) => c.accepted(),
            Self::Rewrite(r) => r.value().is_some(),
        }
    }

    pub fn submission(&self) -> &Submission {
        match self {
            Self::Step(s) => s.submission(),
            Self::Chain(c) => c.submission(),
            Self::Rewrite(r) => r.submission(),
        }
    }
}

// Include the declared graph so changes to a reason or a blocked link
// cannot silently reuse the same sequence of mathematical requests.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Packet<S, L> {
    version: u32,
    submission: S,
    leaves: Vec<L>,
}

fn packet<'a, L>(
    submission: &'a Submission,
    leaves: Vec<&'a L>,
    b: &mut Budget,
) -> Result<Packet<&'a Submission, &'a L>> {
    b.reserve(leaves.capacity().saturating_mul(size_of::<usize>()))?;
    Ok(Packet {
        version: VERSION,
        submission,
        leaves,
    })
}

impl<P: Verdict> RewriteCheck<P> {
    /// Domain preservation precedes value or derivative equality.
    pub fn envelope<'a>(&'a self, b: &mut Budget) -> Result<impl Serialize + use<'a, P>> {
        let mut leaves = vec![self.domain_check().leaf()];
        leaves.extend(self.equality_check().map(|x| x.leaf()));
        packet(self.submission(), leaves, b)
    }

    /// Encode the envelope using the caller's output budget.
    pub fn export(&self, b: &mut Budget) -> Result<String> {
        proof::export(&self.envelope(b)?, b)
    }
}

impl<P: Verdict> StepCheck<P> {
    fn collect<'a>(&'a self, out: &mut Vec<&'a P::Leaf>) {
        out.push(self.statement().leaf());
        out.extend(self.obligations().iter().map(|o| o.proof.leaf()));
    }

    /// Export the comparison together with all of its rule obligations.
    pub fn envelope<'a>(&'a self, b: &mut Budget) -> Result<impl Serialize + use<'a, P>> {
        let mut leaves = Vec::new();
        self.collect(&mut leaves);
        packet(self.submission(), leaves, b)
    }

    /// Encode the envelope using the caller's output budget.
    pub fn export(&self, b: &mut Budget) -> Result<String> {
        proof::export(&self.envelope(b)?, b)
    }
}

impl<P: Verdict> ChainCheck<P> {
    /// Emit evidence in the graph interpreter's order. Coverage follows
    /// its parent. Assembly precedes the independent endpoint comparison.
    pub fn envelope<'a>(&'a self, b: &mut Budget) -> Result<impl Serialize + use<'a, P>> {
        let mut leaves = Vec::new();
        let mut cases = self.cases().iter().peekable();
        for i in 0..=self.links().len() {
            b.work(1)?;
            if i > 0 {
                match &self.links()[i - 1] {
                    LinkCheck::Step(s) => s.collect(&mut leaves),
                    LinkCheck::Filter { subset, exact } => {
                        leaves.extend([subset.leaf(), exact.leaf()])
                    }
                    LinkCheck::Exclude(x) => leaves.push(x.leaf()),
                    LinkCheck::Blocked { .. } => {}
                }
            }
            if let Some(case) = cases.next_if(|case| case.parent == i) {
                leaves.push(case.coverage.leaf());
            }
        }
        if cases.next().is_some() {
            return Err(Error::Invariant("unordered case proofs"));
        }
        if let Some(a) = self.assembly() {
            leaves.push(a.leaf());
        }
        leaves.push(self.endpoint().leaf());
        packet(self.submission(), leaves, b)
    }

    /// Encode the envelope using the caller's output budget.
    pub fn export(&self, b: &mut Budget) -> Result<String> {
        proof::export(&self.envelope(b)?, b)
    }
}

type Leaf<D> = <<D as Space>::Proof as LeafProof>::Leaf;

trait Restore: Space {
    fn restore(
        &self,
        scope: &Session,
        goal: Goal,
        xs: &[Expr],
        leaf: Leaf<Self>,
        b: &mut Budget,
    ) -> Result<Self::Proof>;
}

impl Restore for Session {
    fn restore(
        &self,
        scope: &Session,
        goal: Goal,
        xs: &[Expr],
        leaf: Leaf<Self>,
        b: &mut Budget,
    ) -> Result<Checked> {
        scope.recheck(goal, xs, leaf, b)
    }
}

impl Restore for Section {
    fn restore(
        &self,
        scope: &Session,
        goal: Goal,
        xs: &[Expr],
        leaf: Leaf<Self>,
        b: &mut Budget,
    ) -> Result<CheckedSection> {
        self.target_for(xs, b)?;
        scope.prove_on(self, goal, xs, Some(leaf), b)
    }
}

struct Replay<'a, D: Restore> {
    scope: &'a D,
    remaining: RefCell<IntoIter<Leaf<D>>>,
}

impl<D: Restore> Space for Replay<'_, D> {
    type Proof = D::Proof;
    fn session(&self) -> &Session {
        self.scope.session()
    }
    fn read(&self, scope: &Session, text: &str, b: &mut Budget) -> Result<Expr> {
        scope.parse(text, b)
    }
    fn target_for(&self, inputs: &[Expr], b: &mut Budget) -> Result<Option<Arc<str>>> {
        self.scope.target_for(inputs, b)
    }
    fn establish(
        &self,
        scope: &Session,
        goal: Goal,
        xs: &[Expr],
        b: &mut Budget,
    ) -> Result<Self::Proof> {
        let leaf = self
            .remaining
            .borrow_mut()
            .next()
            .ok_or(CertError::MalformedEnvelope("missing_derivation_leaf"))?;
        self.scope.restore(scope, goal, xs, leaf, b)
    }
}

fn verify<D: Restore>(
    scope: &D,
    input: &Submission,
    json: &str,
    b: &mut Budget,
) -> Result<DerivationCheck<D::Proof>> {
    b.input(json.len())?;
    b.reserve(json.len().saturating_mul(16))?;
    let packet: Packet<Submission, Leaf<D>> =
        math_cert::decode_envelope(json, "invalid_derivation")?;
    if packet.version != VERSION {
        return Err(CertError::UnsupportedVersion(packet.version).into());
    }
    if &packet.submission != input {
        return Err(CertError::ClaimMismatch.into());
    }
    let replay = Replay {
        scope,
        remaining: RefCell::new(packet.leaves.into_iter()),
    };
    let checked = match input {
        Submission::Step {
            goal,
            left,
            right,
            reason,
        } => DerivationCheck::Step(crate::step::verify(
            &replay,
            Query::compare(*goal, left, right),
            reason.as_ref(),
            b,
        )?),
        Submission::Chain(chain) => {
            DerivationCheck::Chain(crate::chain::verify(&replay, chain, b)?)
        }
        Submission::Rewrite {
            goal,
            left,
            right,
            guards,
        } => {
            let guards = guards.iter().map(String::as_str).collect::<Vec<_>>();
            DerivationCheck::Rewrite(crate::rewrite::guarded(
                &replay, *goal, left, right, &guards, b,
            )?)
        }
    };
    if replay.remaining.into_inner().len() != 0 {
        return Err(CertError::MalformedEnvelope("unused_derivation_leaf").into());
    }
    if checked.submission() != input {
        return Err(CertError::ClaimMismatch.into());
    }
    b.check()?;
    Ok(checked)
}

impl Session {
    /// Replay the expanded submission with this session's assumptions.
    /// No definitions execute, even for an argument of a named rule.
    pub fn verify_derivation_certificate(
        &self,
        input: &Submission,
        json: &str,
        b: &mut Budget,
    ) -> Result<DerivationCheck> {
        verify(self, input, json, b)
    }
}

impl Section {
    /// Replay every obligation on this system. Use `Session::restrict_claim`
    /// to reconstruct a previously expanded section without program execution.
    pub fn verify_derivation_certificate(
        &self,
        input: &Submission,
        json: &str,
        b: &mut Budget,
    ) -> Result<DerivationCheck<CheckedSection>> {
        verify(self, input, json, b)
    }
}
