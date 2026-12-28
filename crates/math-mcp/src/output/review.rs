//! Render the same proof graph for line and section claims.
use super::{Detail, Part, View};
use rustmath::{
    Budget, ChainCheck, ChainIssue, ChainReview, Checked, CheckedSection, Diagnosis, LinkCheck,
    Result, ReviewMode, RewriteCheck, Status, StepCheck, StepRepair, StepReview, Verdict,
};
use serde_json::{Value, json};

pub(crate) trait Render: Verdict {
    fn render(&self, view: &View, b: &mut Budget) -> Result<Value>;
    fn claim(&self) -> Value;
    fn region(&self) -> Option<&str>;
}

impl Render for Checked {
    fn render(&self, view: &View, _b: &mut Budget) -> Result<Value> {
        Ok(view.checked(self))
    }
    fn claim(&self) -> Value {
        json!(self.statement())
    }
    fn region(&self) -> Option<&str> {
        Some(
            self.conclusion()
                .solutions
                .as_deref()
                .unwrap_or(r"\varnothing"),
        )
    }
}

impl Render for CheckedSection {
    fn render(&self, view: &View, b: &mut Budget) -> Result<Value> {
        view.section(self, b)
    }
    fn claim(&self) -> Value {
        json!(self.statement())
    }
    // Separate sets in distinct chart coordinates cannot be concatenated.
    fn region(&self) -> Option<&str> {
        None
    }
}

impl View {
    fn step<P: Render>(&self, s: &StepCheck<P>, b: &mut Budget) -> Result<Value> {
        let mut out = s.statement().render(self, b)?;
        out["accepted"] = json!(s.accepted());
        out["reason_status"] = json!(s.reason());
        out["needs_reverse_check"] = json!(s.needs_reverse_check());
        out["claim_status"] = json!(s.statement().status());
        if !s.accepted() && s.statement().status() == Status::Certified {
            out["status"] = json!("rejected");
        }
        let mut obligations = Vec::new();
        for o in s.obligations() {
            if self.show(Part::Obligations)
                || self.show(Part::Certificate)
                || self.show(Part::Cells)
                || o.proof.status() != Status::Certified
            {
                obligations.push(json!({"kind":o.kind,"check":o.proof.render(self,b)?}));
            }
        }
        if !obligations.is_empty() {
            out["obligations"] = Value::Array(obligations);
        }
        Ok(out)
    }

    /// Expose one complete replay request for the top-level check. Keep the
    /// mathematical verdict even if a future request could not carry the packet.
    fn attach(
        &self,
        out: &mut Value,
        mut claim: Value,
        input: &rustmath::Submission,
        packet: impl serde::Serialize,
        b: &mut Budget,
    ) -> Result<()> {
        let map = claim
            .as_object_mut()
            .ok_or(rustmath::Error::Invariant("claim has no scope"))?;
        map.remove("left");
        map.remove("right");
        claim["goal"] = json!("derivation");
        claim["submission"] = json!(input);
        let limits = b.limits();
        let size = claim.to_string().len();
        let cap = limits
            .input_bytes
            .min(limits.output_bytes.saturating_sub(b.usage().output_bytes))
            .saturating_sub(size);
        let Some(data) = crate::wire::bounded(&packet, cap) else {
            out["replay_omitted"] = json!("size_limit");
            return Ok(());
        };
        b.output(data.len() + size)?;
        b.reserve(data.len().saturating_mul(16))?;
        let certificate: Value = serde_json::from_slice(&data)
            .map_err(|_| rustmath::Error::Invariant("malformed derivation output"))?;
        out["replay"] = json!({"claim":claim,"certificate":certificate});
        Ok(())
    }

    fn whole_step<P: Render>(&self, s: &StepCheck<P>, b: &mut Budget) -> Result<Value> {
        let mut out = self.step(s, b)?;
        if self.show(Part::Derivation) {
            self.attach(
                &mut out,
                s.statement().claim(),
                s.submission(),
                s.envelope(b)?,
                b,
            )?;
        }
        Ok(out)
    }

    pub fn derivation<P: Render>(
        &self,
        r: &rustmath::DerivationCheck<P>,
        b: &mut Budget,
    ) -> Result<Value> {
        match r {
            rustmath::DerivationCheck::Step(s) => self.step(s, b),
            rustmath::DerivationCheck::Chain(c) => self.chain(c, b),
            rustmath::DerivationCheck::Rewrite(r) => self.rewrite(r, b),
        }
    }

    pub fn review_step<P: Render>(
        &self,
        review: &StepReview<P>,
        mode: ReviewMode,
        b: &mut Budget,
    ) -> Result<Value> {
        let out = self.whole_step(&review.original, b)?;
        let patch = match &review.repair {
            Some(StepRepair::Replacement {
                change,
                right,
                reason,
                check,
            }) => Some(json!({
                "status":"certified","change":change,"right":right,"reason":reason,
                "verification":self.whole_step(check,b)?
            })),
            Some(StepRepair::Guarded(check)) => Some(json!({
                "status":"certified","change":"restore_domain","value":check.value(),"guards":check.guards(),
                "verification":self.rewrite(check,b)?
            })),
            None => None,
        };
        Ok(reviewed(out, &review.diagnosis, mode, patch))
    }

    pub fn review_chain<P: Render>(
        &self,
        review: &ChainReview<P>,
        mode: ReviewMode,
        b: &mut Budget,
    ) -> Result<Value> {
        let out = self.chain(&review.original, b)?;
        let patch = if let Some(fix) = &review.repair {
            Some(json!({
                "status":"certified","change":fix.change,"chain":fix.proposed,
                "verification":self.chain(&fix.check,b)?
            }))
        } else {
            None
        };
        Ok(reviewed(out, &review.diagnosis, mode, patch))
    }

    pub fn rewrite<P: Render>(&self, r: &RewriteCheck<P>, b: &mut Budget) -> Result<Value> {
        let domain = r.domain_check();
        let mut out = json!({"status":r.status(),"goal":r.goal(),"guards":r.guards(),
            "value":r.value(),"accepted":r.value().is_some(),"domain_claim":domain.claim()});
        if self.show(Part::Derivation) {
            self.attach(&mut out, domain.claim(), r.submission(), r.envelope(b)?, b)?;
        }
        let full =
            self.show(Part::Obligations) || self.show(Part::Certificate) || self.show(Part::Cells);
        if let Some(region) = domain.region() {
            out["domain"] = json!(region);
        }
        if full || domain.region().is_none() || domain.status() != Status::Certified {
            out["domain_check"] = domain.render(self, b)?;
        }
        if let Some(eq) = r.equality_check() {
            out["value_claim"] = eq.claim();
            if full || eq.status() != Status::Certified {
                out["value_check"] = eq.render(self, b)?;
            }
        } else if domain.status() == Status::Certified {
            out["reason"] = json!("empty_domain");
        }
        Ok(out)
    }

    fn link<P: Render>(&self, link: &LinkCheck<P>, b: &mut Budget) -> Result<Value> {
        Ok(match link {
            LinkCheck::Step(s) => self.step(s, b)?,
            LinkCheck::Exclude(proof) => {
                json!({"excluded":link.accepted(),"check":proof.render(self,b)?})
            }
            LinkCheck::Filter { subset, exact } => json!({"accepted":link.accepted(),
                "subset":subset.render(self,b)?,"exact":exact.render(self,b)?}),
            LinkCheck::Blocked { ancestor } => json!({"blocked_by":ancestor}),
        })
    }

    fn chain<P: Render>(&self, r: &ChainCheck<P>, b: &mut Budget) -> Result<Value> {
        let outcome = if r.accepted() {
            "certified"
        } else if r.endpoint().status() == Status::Unknown {
            "unknown"
        } else {
            "rejected"
        };
        let mut out = json!({"status":outcome,"accepted":r.accepted(),"first_issue":r.issue(),
            "endpoint":r.endpoint().render(self,b)?,"step_count":r.links().len()});
        if self.show(Part::Derivation) {
            self.attach(
                &mut out,
                r.endpoint().claim(),
                r.submission(),
                r.envelope(b)?,
                b,
            )?;
        }
        if let Some(assembly) = r.assembly() {
            out["assembly"] = assembly.render(self, b)?;
        }
        let full = self.show(Part::Steps) || self.show(Part::Certificate) || self.show(Part::Cells);
        if full || r.issue().is_some() || self.detail != Detail::Minimal {
            let mut links = Vec::with_capacity(r.links().len());
            for (i, link) in r.links().iter().enumerate() {
                let mut v = if full || !link.accepted() {
                    self.link(link, b)?
                } else if let LinkCheck::Step(s) = link {
                    json!({"accepted":true,"reason_status":s.reason(),"generated_candidates":s.needs_reverse_check()})
                } else {
                    json!({"accepted":true})
                };
                v["node"] = json!(i + 1);
                links.push(v);
            }
            out["steps"] = Value::Array(links);
        }
        if !r.cases().is_empty()
            && (full
                || self.detail != Detail::Minimal
                || matches!(r.issue(), Some(ChainIssue::MissingCase { .. })))
        {
            let mut cases = Vec::with_capacity(r.cases().len());
            for c in r.cases() {
                cases.push(json!({"parent":c.parent,"coverage":c.coverage.render(self,b)?}));
            }
            out["cases"] = Value::Array(cases);
        }
        Ok(out)
    }
}

fn reviewed(
    mut out: Value,
    diagnosis: &Option<Diagnosis>,
    mode: ReviewMode,
    patch: Option<Value>,
) -> Value {
    if let Some(d) = diagnosis {
        out["diagnosis"] = json!(d);
        if mode == ReviewMode::Repair {
            out["repair"] = patch.unwrap_or_else(|| json!({"status":"no_verified_repair"}));
        }
    }
    out
}
