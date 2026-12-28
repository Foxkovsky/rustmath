//! Solve or compare on a checked one-coordinate projection. The original
//! equations, question and premises are replayed independently of the
//! univariate programs used during search.

mod graph;
mod pivot;
mod project;

use crate::{
    BoundsConclusion, Budget, Conclusion, Error, Expr, Goal, LinearSpace, Mode, Query, Result,
    Session, Status, bind, bounds, latex, linear, present, proof,
};
use math_cert::real::{
    self,
    section::{self, Certificate, Claim, Outcome, Projection, Report, Request, Task},
};
use serde::{Serialize, Serializer};

/// Additional question on the locus specified by the caller.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SectionQuery<'a> {
    Real(Query<'a>),
    Bounds(&'a str),
}

impl<'a> From<Query<'a>> for SectionQuery<'a> {
    fn from(q: Query<'a>) -> Self {
        Self::Real(q)
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct SectionStatement {
    #[serde(rename = "interpretation")]
    pub mode: Mode,
    pub variables: Vec<String>,
    /// Original equations or augmented matrix in these coordinates.
    pub section: String,
    #[serde(serialize_with = "serialize_goal")]
    pub goal: Task,
    pub left: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub right: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub assumptions: Vec<String>,
}

fn serialize_goal<S: Serializer>(task: &Task, s: S) -> std::result::Result<S::Ok, S::Error> {
    match task {
        Task::Bounds => s.serialize_str("bounds"),
        Task::Real { goal } => goal.serialize(s),
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(untagged)]
pub enum SectionResult {
    Real(Conclusion),
    Bounds(BoundsConclusion),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum SectionSpace {
    /// Ordered definitions on the projection domain.
    Graph { definitions: Vec<String> },
    #[serde(untagged)]
    Linear(LinearSpace),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct SectionConclusion {
    /// Every region, root and counterexample below is expressed in
    /// this original coordinate. A point or empty space uses column zero.
    pub coordinate: String,
    pub space: SectionSpace,
    /// Projection of the original system, including all holes and residual rows.
    pub projection_domain: String,
    /// The projection after imposing all extra premises, before evaluating the question.
    pub admissible_domain: String,
    /// Coordinates on the projection domain, before extra assumptions.
    pub parametrization: String,
    #[serde(flatten)]
    pub result: SectionResult,
    #[serde(skip)]
    checked: Report,
}

impl SectionConclusion {
    /// Recomputed cell table in the projected coordinate.
    pub fn outcome(&self) -> &Outcome {
        &self.checked.outcome
    }

    pub fn status(&self) -> Status {
        match &self.result {
            SectionResult::Real(r) => r.status,
            SectionResult::Bounds(r) => r.status,
        }
    }
}

pub type CheckedSection = proof::Replayed<SectionStatement, SectionConclusion, Certificate>;

impl Session {
    /// Bind an explicit ordered coordinate list to a system and restrict the
    /// current assumptions and question to its solution space. The projection
    /// is bijective, including at a single solution or for an empty system.
    pub fn on_section<'a>(
        &self,
        query: impl Into<SectionQuery<'a>>,
        section: &str,
        variables: &[&str],
        b: &mut Budget,
    ) -> Result<CheckedSection> {
        self.section(query.into(), section, variables, None, b)
    }

    /// Check the full expanded question independently, without running
    /// definitions, solving the system or substituting into the source.
    pub fn verify_section_certificate<'a>(
        &self,
        query: impl Into<SectionQuery<'a>>,
        section: &str,
        variables: &[&str],
        json: &str,
        b: &mut Budget,
    ) -> Result<CheckedSection> {
        self.section(query.into(), section, variables, Some(json), b)
    }

    fn section(
        &self,
        query: SectionQuery<'_>,
        section: &str,
        variables: &[&str],
        json: Option<&str>,
        b: &mut Budget,
    ) -> Result<CheckedSection> {
        let read = |s: &str, b: &mut Budget| {
            if json.is_some() {
                self.parse(s, b)
            } else {
                self.interpret(s, b)
            }
        };
        let (task, goal, left, right) = match query {
            SectionQuery::Bounds(s) => (Task::Bounds, Goal::Sign, s, None),
            SectionQuery::Real(q) => {
                if q.goal == Goal::Derivative {
                    return Err(Error::Unsupported(
                        "specify the differentiation coordinate separately",
                    ));
                }
                (Task::Real { goal: q.goal }, q.goal, q.left, q.right)
            }
        };
        let equation = read(section, b)?;
        let mut inputs = vec![read(left, b)?];
        if let Some(y) = right {
            inputs.push(read(y, b)?);
        }
        let expected = Request {
            system: self.affine_request(&equation, variables, json.is_some(), b)?,
            assumptions: bind::assumptions(self, b)?,
            task,
            inputs: bind::inputs(goal, &inputs, b)?,
        };
        let (certificate, report) = if let Some(json) = json {
            b.input(json.len())?;
            b.reserve(json.len().saturating_mul(16))?;
            let proof = section::decode(json)?;
            let report = replay(&expected, &proof, b)?;
            (proof, report)
        } else {
            self.search_section(expected, &equation, &inputs, b)?
        };
        self.finish_section(&equation, &inputs, certificate, report, b)
    }

    fn search_section(
        &self,
        mut request: Request,
        equation: &Expr,
        inputs: &[Expr],
        b: &mut Budget,
    ) -> Result<(Certificate, Report)> {
        let proposal = match linear::propose(equation, &request.system, b) {
            Ok((space, rank)) => Ok(Projection::Affine { space, rank }),
            Err(Error::Unsupported(_)) => graph::propose(&request.system, b),
            Err(e) => return Err(e),
        };
        match proposal {
            Ok(projection) => {
                let proof = self.section_evidence(request, equation, inputs, projection, b)?;
                let report = replay(&proof.request, &proof, b)?;
                return Ok((proof, report));
            }
            Err(Error::Unsupported(_)) => {}
            Err(e) => return Err(e),
        }
        // A non-unique fiber can obstruct just one orientation. All
        // attempts spend the same budget, including rejected witnesses.
        for j in 0..request.system.variables.len() {
            let Some(projection) = pivot::plan(&request.system, j, b)? else {
                continue;
            };
            let proof = self.section_evidence(request, equation, inputs, projection, b)?;
            match replay(&proof.request, &proof, b) {
                Ok(report) => return Ok((proof, report)),
                Err(Error::Evidence(crate::CertError::IncompleteCasePartition)) => {
                    request = proof.request
                }
                Err(e) => return Err(e),
            }
        }
        Err(graph::NO_GRAPH)
    }

    fn section_evidence(
        &self,
        request: Request,
        equation: &Expr,
        inputs: &[Expr],
        projection: Projection,
        b: &mut Budget,
    ) -> Result<Certificate> {
        let (projected, terms) =
            project::substitute(self, &request.system, equation, &projection, inputs, b)?;
        let (witness, claim) = match request.task {
            Task::Bounds => {
                let table = projected.variation_table(&terms[0], b)?;
                let range = bounds::propose(&terms[0], &table, b)?;
                (table.witness, Claim::Bounds { range })
            }
            Task::Real { goal } => {
                let c = projected.real_evidence(goal, &terms, b)?;
                (
                    c.witness,
                    Claim::Real {
                        decision: c.report.decision,
                    },
                )
            }
        };
        Ok(Certificate {
            version: real::VERSION,
            request,
            projection,
            witness,
            claim,
        })
    }

    fn finish_section(
        &self,
        equation: &Expr,
        inputs: &[Expr],
        evidence: Certificate,
        checked: Report,
        b: &mut Budget,
    ) -> Result<CheckedSection> {
        let request = &evidence.request;
        let variables = linear::labels(&request.system, b)?;
        let coordinate = variables[checked.coordinate].clone();
        let (space, parametrization) = match &evidence.projection {
            Projection::Affine { space, rank } => {
                let (space, text) = linear::describe(&variables, space, rank, b)?;
                (SectionSpace::Linear(space), text)
            }
            Projection::Graph { bindings, .. } => {
                graph::describe(equation, bindings, &request.system, &checked, &variables, b)?
            }
        };
        let line = present::Line::render(&checked.domain, &evidence.witness.points, b)?;
        let projection_domain = line.region(|_, v| *v, b)?;
        let admissible_domain = line.region(
            |i, _| match &checked.outcome {
                Outcome::Real(r) => r.cells[i].admitted,
                Outcome::Bounds(r) => r.cells[i].admitted,
            },
            b,
        )?;
        let statement = SectionStatement {
            mode: request.system.mode,
            variables,
            section: latex(equation, b)?,
            goal: request.task,
            left: latex(&inputs[0], b)?,
            right: inputs.get(1).map(|x| latex(x, b)).transpose()?,
            assumptions: self.premises_latex(b)?,
        };
        let result = describe(&evidence, &checked, bind::predicate(&inputs[0]), b)?;
        b.check()?;
        Ok(CheckedSection::from_replay(
            statement,
            SectionConclusion {
                coordinate,
                space,
                parametrization,
                projection_domain,
                admissible_domain,
                result,
                checked,
            },
            evidence,
        ))
    }
}

fn describe(
    evidence: &Certificate,
    report: &Report,
    predicate: bool,
    b: &mut Budget,
) -> Result<SectionResult> {
    let empty = !report.domain.iter().any(|ok| *ok);
    match (evidence.request.task, &evidence.claim, &report.outcome) {
        (Task::Real { goal }, Claim::Real { .. }, Outcome::Real(r)) => {
            let mut answer = present::project(goal, r, &evidence.witness, predicate, b)?;
            if empty {
                if matches!(goal, Goal::Solve | Goal::Sign) {
                    answer.status = Status::Certified;
                }
                answer.reason = Some("inconsistent_system");
            }
            Ok(SectionResult::Real(answer))
        }
        (Task::Bounds, Claim::Bounds { range }, Outcome::Bounds(r)) => {
            let mut answer = bounds::conclude(range, &evidence.witness, r, b)?;
            if empty {
                answer.status = Status::Certified;
                answer.reason = Some("inconsistent_system");
            }
            Ok(SectionResult::Bounds(answer))
        }
        _ => Err(Error::Invariant("unexpected section report")),
    }
}

fn replay(expected: &Request, c: &Certificate, b: &mut Budget) -> Result<Report> {
    let host = b.limits();
    proof::metered(b, |mut limits, charge| {
        limits.operations = host.operations;
        limits.bytes = host.bytes;
        section::verify_with(expected, c, limits, charge)
    })
}
