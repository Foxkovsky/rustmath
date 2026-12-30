use crate::{
    Budget, CertError, Certificate, Conclusion, Error, Expr, Goal, Result, Session, bind, latex,
    present,
};
use math_cert::real::{self, Mode, Report, Request};
use serde::Serialize;

/// The question is supplied independently of the certificate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Query<'a> {
    pub goal: Goal,
    pub left: &'a str,
    pub right: Option<&'a str>,
}

impl<'a> Query<'a> {
    pub fn solve(predicate: &'a str) -> Self {
        Self {
            goal: Goal::Solve,
            left: predicate,
            right: None,
        }
    }

    pub fn sign(expression: &'a str) -> Self {
        Self {
            goal: Goal::Sign,
            left: expression,
            right: None,
        }
    }

    /// Require the same domain and check every value of the proposed derivative.
    pub fn derivative(source: &'a str, candidate: &'a str) -> Self {
        Self::compare(Goal::Derivative, source, candidate)
    }

    pub fn compare(goal: Goal, left: &'a str, right: &'a str) -> Self {
        Self {
            goal,
            left,
            right: Some(right),
        }
    }

    pub(crate) fn parse(self, session: &Session, b: &mut Budget) -> Result<Vec<Expr>> {
        let mut inputs = vec![session.interpret(self.left, b)?];
        if let Some(second) = self.right {
            inputs.push(session.interpret(second, b)?);
        }
        Ok(inputs)
    }
}

/// Canonical LaTeX of the exact claim that crossed the replay boundary.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Statement {
    #[serde(rename = "interpretation")]
    pub mode: Mode,
    pub variable: String,
    pub goal: Goal,
    pub left: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub right: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub assumptions: Vec<String>,
}

/// Only independent replay can construct a checked result. An exported
/// certificate becomes untrusted data whenever it changes hands.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Replayed<S, C, E> {
    statement: S,
    conclusion: C,
    evidence: E,
}

impl<S, C, E: Serialize> Replayed<S, C, E> {
    pub(crate) fn from_replay(statement: S, conclusion: C, evidence: E) -> Self {
        Self {
            statement,
            conclusion,
            evidence,
        }
    }
    pub fn statement(&self) -> &S {
        &self.statement
    }
    pub fn conclusion(&self) -> &C {
        &self.conclusion
    }
    pub fn certificate(&self) -> &E {
        &self.evidence
    }
    pub fn into_certificate(self) -> E {
        self.evidence
    }
    pub fn export(&self, b: &mut Budget) -> Result<String> {
        export(&self.evidence, b)
    }
}

pub type Checked = Replayed<Statement, Conclusion, Certificate>;

pub(crate) fn export(value: &impl Serialize, b: &mut Budget) -> Result<String> {
    b.check()?;
    let text = serde_json::to_string(value)
        .map_err(|_| Error::Invariant("could not encode certificate"))?;
    b.reserve(text.len())?;
    b.output(text.len())?;
    math_cert::reject_duplicate_json_keys(&text)?;
    Ok(text)
}

fn replay(
    expected: &Request,
    evidence: Option<&Certificate>,
    witness: &real::Witness,
    b: &mut Budget,
) -> Result<Report> {
    metered(b, |limits, charge| {
        if let Some(proof) = evidence {
            real::verify_with(expected, proof, limits, charge)
        } else {
            real::replay_with(expected, witness, limits, charge)
        }
    })
}

pub(crate) fn metered<T>(
    b: &mut Budget,
    replay: impl FnOnce(
        real::Limits,
        &mut dyn FnMut(u64, usize) -> std::result::Result<(), CertError>,
    ) -> std::result::Result<T, CertError>,
) -> Result<T> {
    let host = b.limits();
    let mut limits = real::Limits::default();
    let arithmetic = &mut limits.arithmetic;
    arithmetic.max_depth = arithmetic.max_depth.min(host.depth);
    arithmetic.max_nodes = arithmetic.max_nodes.min(host.nodes);
    arithmetic.max_int_bits = arithmetic.max_int_bits.min(host.integer_bits as u64);
    let mut charge = |steps, bytes| {
        b.work(steps)
            .and_then(|()| b.reserve(bytes))
            .map_err(|_| CertError::BudgetExceeded("host"))
    };
    let result = replay(limits, &mut charge);
    // Preserve the host's more specific interruption reason.
    b.check()?;
    Ok(result?)
}

impl Session {
    /// Run a fresh query. Evidence is produced by exact algebra and then
    /// checked by a separate implementation in `math-cert`.
    pub fn run(&self, query: Query<'_>, b: &mut Budget) -> Result<Checked> {
        let inputs = query.parse(self, b)?;
        self.prove(query.goal, &inputs, b)
    }

    pub fn solve(&self, predicate: &str, b: &mut Budget) -> Result<Checked> {
        self.run(Query::solve(predicate), b)
    }

    pub fn check_equivalence(&self, left: &str, right: &str, b: &mut Budget) -> Result<Checked> {
        self.run(Query::compare(Goal::Strict, left, right), b)
    }

    /// Reconstruct the question from LaTeX without calling search.
    pub fn verify_certificate(
        &self,
        query: Query<'_>,
        json: &str,
        b: &mut Budget,
    ) -> Result<Checked> {
        b.input(json.len())?;
        b.reserve(json.len().saturating_mul(16))?;
        let certificate = real::decode(json)?;
        // A certificate only binds the mathematical statement. Do not
        // trust this session's program or execute it during replay.
        let mut inputs = vec![self.parse(query.left, b)?];
        if let Some(second) = query.right {
            inputs.push(self.parse(second, b)?);
        }
        self.recheck(query.goal, &inputs, certificate, b)
    }

    pub(crate) fn recheck(
        &self,
        goal: Goal,
        inputs: &[Expr],
        certificate: Certificate,
        b: &mut Budget,
    ) -> Result<Checked> {
        let expected = bind::request(self, goal, inputs, b)?;
        replay(&expected, Some(&certificate), &certificate.witness, b)?;
        self.finish(inputs, certificate, b)
    }

    pub(crate) fn prove(&self, goal: Goal, inputs: &[Expr], b: &mut Budget) -> Result<Checked> {
        let evidence = self.real_evidence(goal, inputs, b)?;
        self.finish(inputs, evidence, b)
    }

    pub(crate) fn real_evidence(
        &self,
        goal: Goal,
        inputs: &[Expr],
        b: &mut Budget,
    ) -> Result<Certificate> {
        let request = bind::request(self, goal, inputs, b)?;
        let assumptions = self.context.assumptions();
        let partition = if goal == Goal::Derivative {
            math_algebra::cover_derivative(
                &inputs[0],
                &inputs[1],
                assumptions,
                &request.variable,
                b,
            )?
        } else {
            math_algebra::cover(&inputs[0], inputs.get(1), assumptions, &request.variable, b)?
        };
        let witness = bind::witness(partition, b)?;
        // Sign rules on a proposed partition can be inconclusive. This is
        // a search failure only here. External replay rejects such a proof.
        let report = match replay(&request, None, &witness, b) {
            Err(Error::Evidence(CertError::TranscendentalSignUnproved)) => {
                return Err(Error::Unsupported(
                    "undetermined sign of a transcendental expression",
                ));
            }
            result => result?,
        };
        Ok(Certificate {
            version: real::VERSION,
            request,
            witness,
            report,
        })
    }

    pub(crate) fn premises_latex(&self, b: &mut Budget) -> Result<Vec<String>> {
        Ok(self
            .context
            .assumptions()
            .iter()
            .map(|x| latex(x, b))
            .collect::<std::result::Result<_, _>>()?)
    }

    fn finish(&self, inputs: &[Expr], evidence: Certificate, b: &mut Budget) -> Result<Checked> {
        let request = &evidence.request;
        let statement = Statement {
            goal: request.goal,
            mode: request.mode,
            variable: Self::target_latex(&request.variable, b)?,
            left: latex(&inputs[0], b)?,
            right: inputs.get(1).map(|x| latex(x, b)).transpose()?,
            assumptions: self.premises_latex(b)?,
        };
        let conclusion = present::conclude(&evidence, crate::bind::predicate(&inputs[0]), b)?;
        b.check()?;
        Ok(Checked::from_replay(statement, conclusion, evidence))
    }
}
