//! Certified rational substitution. A point is either a previous exact
//! result or a declarative LaTeX descriptor with its own local symbol t.

use crate::{
    AtPoint, Budget, Error, ExactReal, Expr, Goal, Mode, Result, Session, Status, bind, latex, op,
    present, proof,
};
use math_cert::real::{
    self, Point,
    image::{self, Argument, Certificate, Report, Request},
};
use serde::Serialize;

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ValueStatement {
    #[serde(rename = "interpretation")]
    pub mode: Mode,
    pub goal: &'static str,
    pub variable: String,
    pub left: String,
    pub at: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub assumptions: Vec<String>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum PointResult {
    OutsideAssumptions,
    Undefined,
    Value {
        /// Readable LaTeX, using a radical for quadratic roots.
        value: String,
        /// Reusable LaTeX for a subsequent `at` argument.
        exact: String,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ValueConclusion {
    pub status: Status,
    #[serde(flatten)]
    pub result: PointResult,
}

pub type CheckedValue = proof::Replayed<ValueStatement, ValueConclusion, Certificate>;

impl CheckedValue {
    pub fn value(&self, b: &mut Budget) -> Result<Option<ExactReal>> {
        b.check()?;
        match &self.certificate().report {
            Report::Value { value } => Ok(Some(ExactReal::from_point(value, b)?)),
            Report::Undefined | Report::OutsideAssumptions => Ok(None),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum PointInput<'a> {
    Latex(&'a str),
    Exact(&'a ExactReal),
}

impl<'a> From<&'a str> for PointInput<'a> {
    fn from(value: &'a str) -> Self {
        Self::Latex(value)
    }
}

impl<'a> From<&'a ExactReal> for PointInput<'a> {
    fn from(value: &'a ExactReal) -> Self {
        Self::Exact(value)
    }
}

impl ExactReal {
    /// Copyable point input. Retains the isolating interval, including
    /// for quadratic roots which are normally displayed as radicals.
    pub fn latex(&self, b: &mut Budget) -> Result<String> {
        let at = present::descriptor(&self.point(b)?, b)?;
        b.output(at.len())?;
        Ok(at)
    }

    pub(crate) fn point(&self, b: &mut Budget) -> Result<Point> {
        b.work(1)?;
        if let Some(q) = self.as_rational() {
            b.bits(q.bits())?;
            b.reserve(q.bits())?;
            return Ok(Point::Rational {
                value: q.to_string(),
            });
        }
        let p = self
            .0
            .defining_polynomial()
            .ok_or(Error::Invariant("missing defining polynomial"))?;
        let range = self.isolator();
        b.reserve(range.lower().bits().saturating_add(range.upper().bits()))?;
        Ok(Point::Isolated {
            polynomial: bind::coefficients(p.coefficients(), b)?,
            lower: range.lower().to_string(),
            upper: range.upper().to_string(),
        })
    }
}

impl PointInput<'_> {
    fn bind(self, s: &Session, b: &mut Budget) -> Result<Point> {
        let source = match self {
            Self::Latex(source) => source,
            Self::Exact(x) => return x.point(b),
        };
        // t and constants are local to the argument. Session definitions
        // must never change a descriptor or be executed during replay.
        let expr = s.parse(source, b)?;
        let mut program = |id| bind::program(&expr.at(id)?, b);
        let desc = match expr.system_call(expr.root()) {
            Some((op::ALGEBRAIC_ROOT, [p, l, h])) => Argument::Root {
                polynomial: program(*p)?,
                lower: program(*l)?,
                upper: program(*h)?,
            },
            Some((op::SQRT, [x])) => Argument::SquareRoot {
                radicand: program(*x)?,
                negative: false,
            },
            Some((op::NEG, [x])) => match expr.system_call(*x) {
                Some((op::SQRT, [q])) => Argument::SquareRoot {
                    radicand: program(*q)?,
                    negative: true,
                },
                _ => Argument::Rational(program(expr.root())?),
            },
            _ => Argument::Rational(program(expr.root())?),
        };
        proof::metered(b, |limits, charge| image::describe_with(&desc, limits, charge))
            .map_err(|e| match e {
                Error::Evidence(crate::CertError::BudgetExceeded(_)) => e,
                Error::Evidence(_) => Error::Invalid(
                    "expected a rational, a signed square root or a polynomial in t with rational bounds",
                ),
                other => other,
            })
    }
}

impl Session {
    /// Evaluate a rational expression in a real algebraic argument.
    pub fn evaluate_at<'a>(
        &self,
        source: &str,
        at: impl Into<PointInput<'a>>,
        b: &mut Budget,
    ) -> Result<CheckedValue> {
        let expr = self.interpret(source, b)?;
        let request = self.value_request(&expr, at.into(), b)?;
        let x = ExactReal::from_point(&request.argument, b)?;
        let f = math_algebra::reduce(&expr, &request.question.variable, b)?;
        let report = if !self.context.assumptions().is_empty()
            && matches!(
                self.prove(Goal::Sign, &[self.parse("1", b)?], b)?
                    .at(&x, b)?,
                AtPoint::OutsideAssumptions
            ) {
            Report::OutsideAssumptions
        } else if let Some(y) = f.value_at(&x.0, b)? {
            Report::Value {
                value: ExactReal(y).point(b)?,
            }
        } else {
            Report::Undefined
        };
        let proof = Certificate {
            version: real::VERSION,
            request,
            report,
        };
        // The entire request was constructed above from the caller's data.
        verify(&proof.request, &proof, b)?;
        self.finish_value(&expr, proof, b)
    }

    /// Check the expanded input and the original point against external
    /// evidence. Does not run definitions, root isolation or value search.
    pub fn verify_value_certificate<'a>(
        &self,
        source: &str,
        at: impl Into<PointInput<'a>>,
        json: &str,
        b: &mut Budget,
    ) -> Result<CheckedValue> {
        b.input(json.len())?;
        b.reserve(json.len().saturating_mul(16))?;
        let evidence = image::decode(json)?;
        let expr = self.parse(source, b)?;
        let expected = self.value_request(&expr, at.into(), b)?;
        verify(&expected, &evidence, b)?;
        self.finish_value(&expr, evidence, b)
    }

    fn value_request(&self, expr: &Expr, at: PointInput<'_>, b: &mut Budget) -> Result<Request> {
        let question = bind::request(self, Goal::Sign, std::slice::from_ref(expr), b)?;
        let argument = at.bind(self, b)?;
        Ok(Request { question, argument })
    }

    fn finish_value(
        &self,
        expr: &Expr,
        evidence: Certificate,
        b: &mut Budget,
    ) -> Result<CheckedValue> {
        let request = &evidence.request;
        let statement = ValueStatement {
            mode: request.question.mode,
            goal: "value",
            left: latex(expr, b)?,
            variable: Self::target_latex(&request.question.variable, b)?,
            at: present::descriptor(&request.argument, b)?,
            assumptions: self.premises_latex(b)?,
        };
        b.output(statement.at.len())?;
        let result = match &evidence.report {
            Report::OutsideAssumptions => PointResult::OutsideAssumptions,
            Report::Undefined => PointResult::Undefined,
            Report::Value { value } => {
                let exact = present::descriptor(value, b)?;
                let value = present::point(value, b)?;
                b.output(exact.len().saturating_add(value.len()))?;
                PointResult::Value { value, exact }
            }
        };
        let conclusion = ValueConclusion {
            status: Status::Certified,
            result,
        };
        b.check()?;
        Ok(CheckedValue::from_replay(statement, conclusion, evidence))
    }
}

fn verify(expected: &Request, evidence: &Certificate, b: &mut Budget) -> Result<()> {
    proof::metered(b, |limits, charge| {
        image::verify_with(expected, evidence, limits, charge)
    })
}
