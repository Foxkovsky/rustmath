//! Presentation uses only native results. Failing a rule and refuting a
//! mathematical statement are different outcomes.

use crate::tools::read;
use rustmath::{
    Budget, ChainCheck, ChainIssue, Checked, Error, LinkCheck, Result, RewriteCheck, Status,
    StepCheck,
};
use rustmath::{ChainReview, Diagnosis, ReviewMode, StepRepair, StepReview};
use rustmath::{
    CheckedSection, Computation, Evaluation, ExactReal, Goal, SectionOutcome, SectionTask, latex,
};
use serde::Deserialize;
use serde_json::{Value, json};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Detail {
    Minimal,
    #[default]
    Standard,
    Detailed,
    Proof,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Part {
    Cells,
    SolutionPoints,
    Certificate,
    Usage,
    Steps,
    Obligations,
}

pub(crate) struct View {
    detail: Detail,
    include: Vec<Part>,
}

impl View {
    pub fn from(args: &Value) -> Result<Self> {
        Ok(Self {
            detail: read(args, "detail")?.unwrap_or_default(),
            include: read(args, "include")?.unwrap_or_default(),
        })
    }

    fn show(&self, item: Part) -> bool {
        self.include.contains(&item)
            || match item {
                Part::Certificate => self.detail == Detail::Proof,
                Part::Cells => false,
                _ => matches!(self.detail, Detail::Detailed | Detail::Proof),
            }
    }

    pub fn usage(&self, result: &mut Value, b: &Budget) {
        if self.show(Part::Usage) {
            let u = b.usage();
            result["usage"] = json!({"input_bytes":u.input_bytes,"output_bytes":u.output_bytes,
                "allocated_bytes_estimate":u.bytes,"operations":u.operations,"nodes":u.nodes,
                "max_depth":u.max_depth,"max_bits":u.max_bits});
        }
    }

    pub fn evaluate(&self, evaluation: &Evaluation, b: &mut Budget) -> Result<Value> {
        let x = &evaluation.expansion;
        let mut expansion = json!({
            "certified":false,"expression":latex(&x.expression, b)?,
            "contains_function":x.contains_function,"rewrites":x.rewrites
        });
        if self.detail != Detail::Minimal {
            expansion["input"] = json!(latex(&x.original, b)?);
            expansion["bindings"] = json!(x.bindings);
        }
        if x.rewrites > 0 {
            expansion["rule_status"] = json!("not_checked");
        }
        if x.contains_function {
            expansion["note"] = json!("Function previews depend on their original environment");
        }
        Ok(
            json!({"status":"ok","expansion":expansion,"result":self.computation(&evaluation.result)}),
        )
    }

    fn computation(&self, result: &Computation) -> Value {
        let (kind, mut data) = match result {
            Computation::Scalar(proof) => ("scalar", self.rewrite(proof)),
            Computation::Signs(proof) => ("signs", self.checked(proof)),
            Computation::Predicate(proof) => ("predicate", self.checked(proof)),
            Computation::List(items) => {
                let values: Vec<_> = items.iter().map(|x| self.computation(x)).collect();
                return json!({"kind":"list","items":values,"domain_policy":"intersection"});
            }
            Computation::Symbolic(value) => {
                return json!({"kind":"symbolic","status":"not_checked","value":value});
            }
        };
        data["kind"] = json!(kind);
        data
    }

    pub fn bound<S: serde::Serialize, C: serde::Serialize, E: serde::Serialize>(
        &self,
        c: &rustmath::Replayed<S, C, E>,
        b: &mut Budget,
    ) -> Result<Value> {
        let mut v = json!(c.conclusion());
        v["claim"] = json!(c.statement());
        if self.show(Part::Certificate) {
            let text = c.export(b)?;
            let len = v["claim"].to_string().len().saturating_add(text.len());
            if len > b.limits().input_bytes {
                return Err(Error::Resource(rustmath::Resource::Input));
            }
            v["certificate"] = json!(c.certificate());
        }
        Ok(v)
    }

    pub fn analysis(&self, c: &rustmath::CheckedAnalysis, b: &mut Budget) -> Result<Value> {
        let mut v = self.bound(c, b)?;
        if self.show(Part::Cells) {
            let evidence = c.certificate();
            v["cells"] = json!(evidence.report.cells);
            v["points"] = json!(evidence.witness.points);
            v["extension"] = json!(evidence.report.extension);
        }
        Ok(v)
    }

    pub fn section(&self, c: &CheckedSection, b: &mut Budget) -> Result<Value> {
        fn point(xs: Vec<ExactReal>, b: &mut Budget) -> Result<Vec<String>> {
            xs.iter().map(|x| x.latex(b)).collect()
        }
        fn points(xs: Option<Vec<Vec<ExactReal>>>, b: &mut Budget) -> Result<Value> {
            let data = xs
                .map(|set| {
                    set.into_iter()
                        .map(|p| point(p, b))
                        .collect::<Result<Vec<_>>>()
                })
                .transpose()?;
            Ok(json!(data))
        }
        let mut v = self.bound(c, b)?;
        if let Some(p) = c.counterexample_point(b)? {
            v["counterexample"]["coordinates"] = json!(point(p, b)?);
        }
        if self.show(Part::Cells) {
            let charts = c.conclusion().charts();
            for (i, chart) in charts.iter().enumerate() {
                let (grid, _) = c
                    .certificate()
                    .chart(i)
                    .ok_or(Error::Invariant("no section grid"))?;
                let data = if charts.len() == 1 {
                    &mut v
                } else {
                    &mut v["charts"][i]
                };
                data["points"] = json!(grid.points);
                data["cells"] = match chart.outcome() {
                    SectionOutcome::Real(r) => json!(r.cells),
                    SectionOutcome::Bounds(r) => json!(r.cells),
                };
            }
        }
        if self.show(Part::SolutionPoints) && c.conclusion().status() == Status::Certified {
            match c.statement().goal {
                SectionTask::Real { goal: Goal::Solve } => {
                    v["solution_points"] = points(c.finite_solutions(b)?, b)?
                }
                SectionTask::Bounds => {
                    v["minimizer_points"] = points(c.finite_minimizers(b)?, b)?;
                    v["maximizer_points"] = points(c.finite_maximizers(b)?, b)?;
                }
                _ => {}
            }
        }
        Ok(v)
    }

    pub fn solved(&self, c: &Checked, b: &mut Budget) -> Result<Value> {
        let mut v = self.checked(c);
        if self.show(Part::SolutionPoints) && c.conclusion().status == Status::Certified {
            v["solution_points"] = json!(c.solution_points(b)?);
        }
        Ok(v)
    }

    pub fn checked(&self, c: &Checked) -> Value {
        let mut v = json!(c.conclusion());
        v["claim"] = json!(c.statement());
        if self.detail == Detail::Minimal {
            for (key, value) in [("right_domain", "domain"), ("right_solutions", "solutions")] {
                if v[key] == v[value]
                    && let Some(map) = v.as_object_mut()
                {
                    map.remove(key);
                }
            }
        }
        if self.show(Part::Cells) {
            v["cells"] = json!(c.certificate().report.cells);
            v["points"] = json!(c.certificate().witness.points);
        }
        if self.show(Part::Certificate) {
            v["certificate"] = json!(c.certificate())
        }
        v
    }

    pub fn step(&self, s: &StepCheck) -> Value {
        let mut out = self.checked(s.statement());
        out["accepted"] = json!(s.accepted());
        out["reason_status"] = json!(s.reason());
        out["needs_reverse_check"] = json!(s.needs_reverse_check());
        out["claim_status"] = json!(s.statement().conclusion().status);
        if !s.accepted() && s.statement().conclusion().status == Status::Certified {
            out["status"] = json!("rejected");
        }
        let obligations = s
            .obligations()
            .iter()
            .filter(|o| {
                self.show(Part::Obligations)
                    || self.show(Part::Certificate)
                    || o.proof.conclusion().status != Status::Certified
            })
            .map(|o| json!({"kind":o.kind,"check":self.checked(&o.proof)}))
            .collect::<Vec<_>>();
        if !obligations.is_empty() {
            out["obligations"] = Value::Array(obligations)
        }
        out
    }

    pub fn review_step(&self, review: &StepReview, mode: ReviewMode) -> Value {
        let out = self.step(&review.original);
        let patch = review.repair.as_ref().map(|fix| match fix {
            StepRepair::Replacement{change,right,reason,check} => json!({
                "status":"certified","change":change,"right":right,"reason":reason,
                "verification":self.step(check)
            }),
            StepRepair::Guarded(check) => json!({
                "status":"certified","change":"restore_domain","value":check.value(),"guards":check.guards(),
                "verification":self.rewrite(check)
            })
        });
        reviewed(out, &review.diagnosis, mode, patch)
    }

    pub fn review_chain(&self, review: &ChainReview, mode: ReviewMode) -> Value {
        let out = self.chain(&review.original);
        let patch = review.repair.as_ref().map(|fix| {
            json!({
                "status":"certified","change":fix.change,"chain":fix.proposed,
                "verification":self.chain(&fix.check)
            })
        });
        reviewed(out, &review.diagnosis, mode, patch)
    }

    pub fn rewrite(&self, r: &RewriteCheck) -> Value {
        let mut out = json!({"status":r.status(),"goal":r.goal(),"domain":r.domain(),"guards":r.guards(),
            "value":r.value(),"domain_claim":r.domain_check().statement()});
        let full =
            self.show(Part::Obligations) || self.show(Part::Certificate) || self.show(Part::Cells);
        if full || r.domain_check().conclusion().status != Status::Certified {
            out["domain_check"] = self.checked(r.domain_check());
        }
        if let Some(eq) = r.equality_check() {
            out["value_claim"] = json!(eq.statement());
            if full || eq.conclusion().status != Status::Certified {
                out["value_check"] = self.checked(eq)
            }
        } else if r.domain_check().conclusion().status == Status::Certified {
            out["reason"] = json!("empty_domain")
        }
        out
    }

    fn link(&self, link: &LinkCheck) -> Value {
        match link {
            LinkCheck::Step(s) => self.step(s),
            LinkCheck::Exclude(proof) => {
                json!({"excluded":link.accepted(),"check":self.checked(proof)})
            }
            LinkCheck::Filter { subset, exact } => {
                json!({"accepted":link.accepted(),"subset":self.checked(subset),"exact":self.checked(exact)})
            }
            LinkCheck::Blocked { ancestor } => json!({"blocked_by":ancestor}),
        }
    }

    pub fn chain(&self, r: &ChainCheck) -> Value {
        let outcome = if r.accepted() {
            "certified"
        } else if r.endpoint().conclusion().status == Status::Unknown {
            "unknown"
        } else {
            "rejected"
        };
        let mut out = json!({"status":outcome,"accepted":r.accepted(),"first_issue":r.issue(),
            "endpoint":self.checked(r.endpoint()),"step_count":r.links().len()});
        if let Some(assembly) = r.assembly() {
            out["assembly"] = self.checked(assembly);
        }
        let full = self.show(Part::Steps) || self.show(Part::Certificate) || self.show(Part::Cells);
        if full || r.issue().is_some() || self.detail != Detail::Minimal {
            let links=r.links().iter().enumerate().map(|(i,link)| {
                let mut v=if full||!link.accepted() {self.link(link)}
                else if let LinkCheck::Step(s)=link {
                    json!({"accepted":true,"reason_status":s.reason(),"generated_candidates":s.needs_reverse_check()})
                } else {json!({"accepted":true})};
                v["node"]=json!(i+1);
                v
            }).collect::<Vec<_>>();
            out["steps"] = Value::Array(links);
        }
        if !r.cases().is_empty()
            && (full
                || self.detail != Detail::Minimal
                || matches!(r.issue(), Some(ChainIssue::MissingCase { .. })))
        {
            out["cases"] = Value::Array(
                r.cases()
                    .iter()
                    .map(|c| json!({"parent":c.parent,"coverage":self.checked(&c.coverage)}))
                    .collect(),
            );
        }
        out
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

pub(crate) fn wrap(result: Result<Value>) -> Value {
    let (error, content) = match result {
        Ok(data) => (false, data),
        Err(e) => {
            let mut out = json!({"status":"unknown","code":e.code(),"message":e.to_string()});
            if let Error::Parse(d) = e {
                out["span"] = json!({"start":d.span.start,"end":d.span.end,"unit":"utf8_byte"});
            }
            (true, out)
        }
    };
    let Some(text) = crate::wire::text(&content) else {
        return json!({"isError":true,"content":[{"type":"text","text":"Response too large. Request fewer details"}],
            "structuredContent":{"status":"unknown","code":"response_limit"}});
    };
    json!({"isError":error,"content":[{"type":"text","text":text}],"structuredContent":content})
}
