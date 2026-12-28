//! Solve or compare on a checked one-coordinate projection. The original
//! equations, question and premises are replayed independently of the
//! univariate programs used during search.

mod block;
mod build;
mod cover;
mod graph;
mod pivot;
mod plane;
mod project;
mod union;
pub use union::{
    SectionBound, SectionBounds, SectionConclusion, SectionCounterexample, SectionUnion,
};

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
    /// A separating coordinate t=x+s y and both coordinates in terms of t.
    Plane {
        projection: String,
        definitions: Vec<String>,
    },
    #[serde(untagged)]
    Linear(LinearSpace),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct SectionChart {
    /// Every region, root and counterexample below is expressed in
    /// this coordinate. Plane sections may use a fresh linear projection.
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
    checked: section::Chart,
}

impl SectionChart {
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
    /// current assumptions and question to its solution space. Disjoint charts each
    /// use a single original coordinate to identify every point exactly once.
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
        let (task, left, right) = match query {
            SectionQuery::Bounds(s) => (Task::Bounds, s, None),
            SectionQuery::Real(q) => {
                if q.goal == Goal::Derivative {
                    return Err(Error::Unsupported(
                        "specify the differentiation coordinate separately",
                    ));
                }
                (Task::Real { goal: q.goal }, q.left, q.right)
            }
        };
        let equation = read(section, b)?;
        let mut inputs = vec![read(left, b)?];
        if let Some(y) = right {
            inputs.push(read(y, b)?);
        }
        let system = self.affine_request(&equation, variables, json.is_some(), b)?;
        let proof = json
            .map(|s| -> Result<_> {
                b.input(s.len())?;
                b.reserve(s.len().saturating_mul(16))?;
                Ok(section::decode(s)?)
            })
            .transpose()?;
        self.answer_on(system, &equation, task, &inputs, proof, b)
    }

    pub(crate) fn prove_on(
        &self,
        section: &crate::Section,
        goal: Goal,
        inputs: &[Expr],
        proof: Option<Certificate>,
        b: &mut Budget,
    ) -> Result<CheckedSection> {
        b.reserve(section.names.len().saturating_mul(size_of::<String>()))?;
        for name in section.names.iter() {
            b.reserve(name.len())?;
        }
        let system = math_cert::linear::Request {
            mode: bind::mode(self),
            variables: section.names.to_vec(),
            input: bind::program(&section.equation, b)?,
        };
        self.answer_on(
            system,
            &section.equation,
            Task::Real { goal },
            inputs,
            proof,
            b,
        )
    }

    fn answer_on(
        &self,
        system: math_cert::linear::Request,
        equation: &Expr,
        task: Task,
        inputs: &[Expr],
        proof: Option<Certificate>,
        b: &mut Budget,
    ) -> Result<CheckedSection> {
        let goal = match task {
            Task::Bounds => Goal::Sign,
            Task::Real { goal } => goal,
        };
        let expected = Request {
            system,
            assumptions: bind::assumptions(self, b)?,
            task,
            inputs: bind::inputs(goal, inputs, b)?,
        };
        let (certificate, report) = if let Some(proof) = proof {
            let report = replay(&expected, &proof, b)?;
            (proof, report)
        } else {
            self.search_section(expected, equation, inputs, b)?
        };
        self.finish_section(equation, inputs, certificate, report, b)
    }

    fn search_section(
        &self,
        mut request: Request,
        equation: &Expr,
        inputs: &[Expr],
        b: &mut Budget,
    ) -> Result<(Certificate, Report)> {
        let builder = cover::Proposal {
            source: self,
            equation,
            inputs,
        };
        match basic(equation, &request.system, b) {
            Ok(projection) => return builder.single(request, projection, b),
            Err(Error::Unsupported(_)) => {}
            Err(e) => return Err(e),
        }
        // Prefer a single free coordinate when another orientation permits
        // one. A remaining common zero needs its own proved chart.
        let mut candidates = Vec::new();
        let mut products = Vec::new();
        let mut blocks = Vec::new();
        for j in 0..request.system.variables.len() {
            let Some((projection, width)) = pivot::plan(&request.system, j, &mut blocks, b)? else {
                continue;
            };
            if width > 1 {
                b.reserve(2 * size_of::<(usize, usize, Projection)>())?;
                products.push((width, j, projection));
                continue;
            }
            let proof = builder
                .evidence(&request, projection, false, b)?
                .bind(request);
            match replay(&proof.request, &proof, b) {
                Ok(report) => return Ok((proof, report)),
                Err(Error::Evidence(crate::CertError::IncompleteCasePartition)) => {
                    request = proof.request;
                    b.reserve(2 * size_of::<Projection>())?;
                    candidates.push(proof.projection);
                }
                Err(e) => return Err(e),
            }
        }
        for projection in candidates
            .into_iter()
            .chain(pivot::ranked(products, b)?)
            .chain(blocks)
        {
            let proof = match builder.evidence(&request, projection, true, b) {
                Ok(data) => data.bind(request),
                Err(Error::Unsupported(_)) => continue,
                Err(e) => return Err(e),
            };
            match replay(&proof.request, &proof, b) {
                Ok(report) => return Ok((proof, report)),
                Err(Error::Evidence(crate::CertError::IncompleteCasePartition)) => {
                    request = proof.request;
                }
                Err(e) => return Err(e),
            }
        }
        let projection = plane::propose(&request.system, equation, b)?;
        builder.single(request, projection, b)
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
        b.reserve(
            checked
                .charts
                .len()
                .saturating_mul(size_of::<SectionChart>()),
        )?;
        let mut charts = Vec::with_capacity(checked.charts.len());
        for (i, chart) in checked.charts.into_iter().enumerate() {
            charts.push(render_chart(
                equation,
                &evidence,
                &variables,
                i,
                chart,
                bind::predicate(&inputs[0]),
                b,
            )?);
        }
        let statement = SectionStatement {
            mode: request.system.mode,
            variables,
            section: latex(equation, b)?,
            goal: request.task,
            left: latex(&inputs[0], b)?,
            right: inputs.get(1).map(|x| latex(x, b)).transpose()?,
            assumptions: self.premises_latex(b)?,
        };
        let result = union::conclude(&evidence, charts, checked.summary, b)?;
        b.check()?;
        Ok(CheckedSection::from_replay(statement, result, evidence))
    }
}

fn render_chart(
    equation: &Expr,
    evidence: &Certificate,
    variables: &[String],
    i: usize,
    chart: section::Chart,
    predicate: bool,
    b: &mut Budget,
) -> Result<SectionChart> {
    let request = &evidence.request;
    let (witness, claim) = evidence
        .chart(i)
        .ok_or(Error::Invariant("missing chart evidence"))?;
    let coordinate = match chart.coordinate {
        Some(j) => variables[j].clone(),
        None => plane::parameter(&request.system)?.to_owned(),
    };
    let (space, parametrization) = match &evidence.projection {
        Projection::Affine { space, rank } => {
            let (space, text) = linear::describe(variables, space, rank, b)?;
            (SectionSpace::Linear(space), text)
        }
        other => graph::describe(
            equation,
            match other {
                Projection::Graph { bindings, .. }
                    if i == 0 && bindings.len() + 1 == variables.len() =>
                {
                    Some(bindings)
                }
                _ => None,
            },
            other,
            &request.system,
            &chart,
            variables,
            b,
        )?,
    };
    let line = present::Line::render(&chart.domain, &witness.points, b)?;
    let projection_domain = line.region(|_, v| *v, b)?;
    let admissible_domain = line.region(
        |j, _| match &chart.outcome {
            Outcome::Real(r) => r.cells[j].admitted,
            Outcome::Bounds(r) => r.cells[j].admitted,
        },
        b,
    )?;
    let result = describe(request.task, claim, witness, &chart, predicate, b)?;
    Ok(SectionChart {
        coordinate,
        space,
        parametrization,
        projection_domain,
        admissible_domain,
        result,
        checked: chart,
    })
}

fn describe(
    task: Task,
    claim: &Claim,
    witness: &real::Witness,
    report: &section::Chart,
    predicate: bool,
    b: &mut Budget,
) -> Result<SectionResult> {
    let empty = !report.domain.iter().any(|ok| *ok);
    match (task, claim, &report.outcome) {
        (Task::Real { goal }, Claim::Real { .. }, Outcome::Real(r)) => {
            let mut answer = present::project(goal, r, witness, predicate, b)?;
            if empty {
                if matches!(goal, Goal::Solve | Goal::Sign) {
                    answer.status = Status::Certified;
                }
                answer.reason = Some("inconsistent_system");
            }
            Ok(SectionResult::Real(answer))
        }
        (Task::Bounds, Claim::Bounds { range }, Outcome::Bounds(r)) => {
            let mut answer = bounds::conclude(range, witness, r, b)?;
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

fn basic(
    equation: &Expr,
    system: &math_cert::linear::Request,
    b: &mut Budget,
) -> Result<Projection> {
    match linear::propose(equation, system, b) {
        Ok((space, rank)) => Ok(Projection::Affine { space, rank }),
        Err(Error::Unsupported(_)) => graph::propose(system, b),
        Err(e) => Err(e),
    }
}
