//! Optimize on a complete real partition. The search uses exact algebraic
//! images. The checker compares directly against the two proposals.

use crate::{
    AnalysisStatement, Budget, Error, ExactReal, Expr, Goal, Order, Rational, Result, Session,
    Status, bind, present, proof,
};
use math_algebra::Fraction;
use math_cert::real::{
    self,
    analysis::{self, Cell},
    bounds::{self, Certificate, Claim, Limit},
};
use serde::Serialize;

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Bound {
    Unbounded,
    Finite {
        value: String,
        /// Copyable input for `evaluate_at`, including an isolator.
        exact: String,
        attained: bool,
        /// Complete set of arguments attaining this value.
        optimizers: String,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Bounds {
    Empty,
    Nonempty { infimum: Bound, supremum: Bound },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct BoundsConclusion {
    pub status: Status,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<&'static str>,
    pub domain: String,
    #[serde(flatten)]
    pub result: Bounds,
}

pub type CheckedBounds = proof::Replayed<AnalysisStatement, BoundsConclusion, Certificate>;

impl CheckedBounds {
    /// Returns `None` on an empty domain or if unbounded below.
    pub fn infimum(&self, b: &mut Budget) -> Result<Option<ExactReal>> {
        self.finite_bound(true, b)
    }

    /// Returns `None` on an empty domain or if unbounded above.
    pub fn supremum(&self, b: &mut Budget) -> Result<Option<ExactReal>> {
        self.finite_bound(false, b)
    }

    fn finite_bound(&self, lower: bool, b: &mut Budget) -> Result<Option<ExactReal>> {
        b.check()?;
        if let Claim::Nonempty { infimum, supremum } = &self.certificate().claim {
            let edge = if lower { infimum } else { supremum };
            if let Limit::Finite { value } = edge {
                return Ok(Some(ExactReal::from_point(value, b)?));
            }
        }
        Ok(None)
    }
}

impl Session {
    /// Exact greatest lower bound, least upper bound and all arguments of
    /// attainment for a rational function under the current assumptions.
    pub fn bounds(&self, source: &str, b: &mut Budget) -> Result<CheckedBounds> {
        let expr = self.interpret(source, b)?;
        let table = self.variation_table(&expr, b)?;
        let claim = propose(&expr, &table, b)?;
        let evidence = Certificate {
            version: real::VERSION,
            request: table.request,
            witness: table.witness,
            claim,
        };
        let report = verify(&evidence.request, &evidence, b)?;
        self.finish_bounds(&expr, evidence, report, b)
    }

    /// Rebuild the question from the expanded statement. Verification
    /// does not execute definitions or search for algebraic images.
    pub fn verify_bounds_certificate(
        &self,
        source: &str,
        json: &str,
        b: &mut Budget,
    ) -> Result<CheckedBounds> {
        b.input(json.len())?;
        b.reserve(json.len().saturating_mul(16))?;
        let evidence = bounds::decode(json)?;
        let expr = self.parse(source, b)?;
        let request = bind::request(self, Goal::Sign, std::slice::from_ref(&expr), b)?;
        let report = verify(&request, &evidence, b)?;
        self.finish_bounds(&expr, evidence, report, b)
    }

    fn finish_bounds(
        &self,
        expr: &Expr,
        evidence: Certificate,
        report: bounds::Report,
        b: &mut Budget,
    ) -> Result<CheckedBounds> {
        let statement = self.analysis_statement(expr, &evidence.request, "bounds", b)?;
        let conclusion = conclude(&evidence.claim, &evidence.witness, &report, b)?;
        b.check()?;
        Ok(CheckedBounds::from_replay(statement, conclusion, evidence))
    }
}

pub(crate) fn conclude(
    claim: &Claim,
    witness: &real::Witness,
    report: &bounds::Report,
    b: &mut Budget,
) -> Result<BoundsConclusion> {
    let line = present::Line::render(&report.cells, &witness.points, b)?;
    let premises = report.cells.iter().any(|c| c.admitted);
    let result = match claim {
        Claim::Empty => Bounds::Empty,
        Claim::Nonempty { infimum, supremum } => Bounds::Nonempty {
            infimum: render(&line, infimum, &report.minima, b)?,
            supremum: render(&line, supremum, &report.maxima, b)?,
        },
    };
    Ok(BoundsConclusion {
        status: if premises {
            Status::Certified
        } else {
            Status::Unknown
        },
        reason: (!premises).then_some("inconsistent_assumptions"),
        domain: line.region(|_, c| c.in_domain(), b)?,
        result,
    })
}

fn verify(
    expected: &real::Request,
    evidence: &Certificate,
    b: &mut Budget,
) -> Result<bounds::Report> {
    proof::metered(b, |limits, charge| {
        bounds::verify_with(expected, evidence, limits, charge)
    })
}

fn render(
    line: &present::Line<'_, Cell>,
    edge: &Limit,
    winners: &[usize],
    b: &mut Budget,
) -> Result<Bound> {
    let Limit::Finite { value } = edge else {
        return Ok(Bound::Unbounded);
    };
    let exact = present::descriptor(value, b)?;
    let value = present::point(value, b)?;
    b.output(exact.len().saturating_add(value.len()))?;
    Ok(Bound::Finite {
        value,
        exact,
        attained: !winners.is_empty(),
        optimizers: line.region(|i, _| winners.binary_search(&i).is_ok(), b)?,
    })
}

#[derive(Default)]
struct Candidates {
    values: Vec<ExactReal>,
    below: bool,
    above: bool,
}

impl Candidates {
    fn diverge(&mut self, positive: bool) {
        self.above |= positive;
        self.below |= !positive;
    }

    fn record(&mut self, x: ExactReal, b: &mut Budget) -> Result<()> {
        b.reserve(size_of::<ExactReal>())?;
        self.values.push(x);
        Ok(())
    }

    /// Compare leading terms on each reachable tail independently.
    fn tail(&mut self, f: &Fraction, left: bool, b: &mut Budget) -> Result<()> {
        let p = f.numerator();
        let q = f.denominator();
        let Some(n) = p.degree() else {
            return self.record(Rational::zero().into(), b);
        };
        let d = q.degree().ok_or(Error::Invariant("zero denominator"))?;
        if n > d {
            let positive = p.coefficient(n).sign().is_gt() == q.coefficient(d).sign().is_gt();
            self.diverge(positive ^ (left && (n - d) % 2 == 1));
            return Ok(());
        }
        self.record(p.coefficient(d).div(&q.coefficient(d), b)?.into(), b)
    }

    fn edge(&self, lower: bool, b: &mut Budget) -> Result<Limit> {
        if (lower && self.below) || (!lower && self.above) {
            return Ok(Limit::Unbounded);
        }
        let (mut best, others) = self
            .values
            .split_first()
            .ok_or(Error::Invariant("missing finite candidate"))?;
        let desired = if lower {
            std::cmp::Ordering::Less
        } else {
            std::cmp::Ordering::Greater
        };
        for candidate in others {
            if candidate.try_cmp(best, b)? == desired {
                best = candidate;
            }
        }
        Ok(Limit::Finite {
            value: best.point(b)?,
        })
    }
}

pub(crate) fn propose(expr: &Expr, table: &analysis::Certificate, b: &mut Budget) -> Result<Claim> {
    let cells = &table.report.cells;
    if !cells.iter().any(|c| c.in_domain()) {
        return Ok(Claim::Empty);
    }
    let f = math_algebra::reduce(expr, &table.request.variable, b)?;
    let mut candidates = Candidates::default();
    if cells[0].in_domain() {
        candidates.tail(&f, true, b)?;
    }
    if cells[cells.len() - 1].in_domain() {
        candidates.tail(&f, false, b)?;
    }
    for (j, p) in table.witness.points.iter().enumerate() {
        b.work(1)?;
        let i = 2 * j + 1;
        let (left, right) = (cells[i - 1], cells[i + 1]);
        if !(cells[i].in_domain() || left.in_domain() || right.in_domain()) {
            continue;
        }
        let r = ExactReal::from_point(p, b)?;
        if let Some(y) = f.finite_limit_at(&r.0, b)? {
            candidates.record(ExactReal(y), b)?;
        } else {
            // At a pole the direction of approach and the derivative
            // determine which infinity is reachable from each side.
            if left.in_domain() {
                candidates.diverge(left.derivative == Order::Positive);
            }
            if right.in_domain() {
                candidates.diverge(right.derivative == Order::Negative);
            }
        }
    }
    Ok(Claim::Nonempty {
        infimum: candidates.edge(true, b)?,
        supremum: candidates.edge(false, b)?,
    })
}
