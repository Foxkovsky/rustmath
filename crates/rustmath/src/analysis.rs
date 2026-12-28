//! Project the independently checked sign table of a rational function.
//! Directions and strict extrema are relative to the admitted domain.
//! Intrinsic holes and poles describe the expression before restrictions.

use crate::{
    Budget, Error, Expr, Goal, Mode, Order, Result, Session, SignSets, Status, bind, latex,
    present::{self, Line},
    proof,
};
use math_algebra::Poly;
use math_cert::real::{
    self,
    analysis::{self, Cell, Certificate, Extension},
};
use serde::Serialize;

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct AnalysisStatement {
    #[serde(rename = "interpretation")]
    pub mode: Mode,
    pub variable: String,
    pub goal: &'static str,
    pub left: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub assumptions: Vec<String>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Direction {
    Increasing,
    Decreasing,
    Constant,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Variation {
    pub direction: Direction,
    pub interval: String,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Infinity {
    Negative,
    Positive,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct VerticalAsymptote {
    pub at: String,
    /// Absent if the domain cannot approach the pole from that side.
    pub left: Option<Infinity>,
    pub right: Option<Infinity>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct EndBehavior {
    /// On each reported tail f minus this polynomial tends to zero.
    pub polynomial: String,
    /// Zero includes the zero polynomial.
    pub degree: usize,
    /// True if the function agrees with the polynomial everywhere it exists.
    pub exact: bool,
    pub negative_tail: bool,
    pub positive_tail: bool,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct AnalysisConclusion {
    pub status: Status,
    pub proof_scope: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<&'static str>,
    pub intrinsic_domain: String,
    pub intrinsic_holes: String,
    pub intrinsic_poles: String,
    pub domain: String,
    pub signs: SignSets,
    pub derivative_signs: SignSets,
    pub variation: Vec<Variation>,
    pub strict_local_minima: String,
    pub strict_local_maxima: String,
    pub isolated_points: String,
    pub vertical_asymptotes: Vec<VerticalAsymptote>,
    pub end_behavior: Option<EndBehavior>,
}

pub type CheckedAnalysis = proof::Replayed<AnalysisStatement, AnalysisConclusion, Certificate>;

impl Session {
    /// Compute one verified partition for a rational function, its
    /// derivative, the reduced denominator and the caller's assumptions.
    pub fn analyze(&self, source: &str, b: &mut Budget) -> Result<CheckedAnalysis> {
        let expr = self.interpret(source, b)?;
        let evidence = self.variation_table(&expr, b)?;
        self.finish_analysis(&expr, evidence, b)
    }

    pub(crate) fn variation_table(&self, expr: &Expr, b: &mut Budget) -> Result<Certificate> {
        let request = bind::request(self, Goal::Sign, std::slice::from_ref(expr), b)?;
        let partition =
            math_algebra::cover_variation(expr, self.context.assumptions(), &request.variable, b)?;
        let witness = bind::witness(partition, b)?;
        let report = proof::metered(b, |limits, charge| {
            analysis::replay_with(&request, &witness, limits, charge)
        })?;
        Ok(Certificate {
            version: real::VERSION,
            request,
            witness,
            report,
        })
    }

    pub(crate) fn analysis_statement(
        &self,
        expr: &Expr,
        request: &real::Request,
        goal: &'static str,
        b: &mut Budget,
    ) -> Result<AnalysisStatement> {
        Ok(AnalysisStatement {
            mode: request.mode,
            variable: Self::target_latex(&request.variable, b)?,
            goal,
            left: latex(expr, b)?,
            assumptions: self.premises_latex(b)?,
        })
    }

    /// Check the expanded claim without executing any program definitions.
    pub fn verify_analysis_certificate(
        &self,
        source: &str,
        json: &str,
        b: &mut Budget,
    ) -> Result<CheckedAnalysis> {
        b.input(json.len())?;
        b.reserve(json.len().saturating_mul(16))?;
        let evidence = analysis::decode(json)?;
        let expr = self.parse(source, b)?;
        let request = bind::request(self, Goal::Sign, std::slice::from_ref(&expr), b)?;
        proof::metered(b, |limits, charge| {
            analysis::verify_with(&request, &evidence, limits, charge)
        })?;
        self.finish_analysis(&expr, evidence, b)
    }

    fn finish_analysis(
        &self,
        expr: &Expr,
        evidence: Certificate,
        b: &mut Budget,
    ) -> Result<CheckedAnalysis> {
        let request = &evidence.request;
        let statement = self.analysis_statement(expr, request, "analysis", b)?;
        let report = &evidence.report;
        let line = Line::render(&report.cells, &evidence.witness.points, b)?;
        let conclusion = project(&line, report.extension.as_ref(), &request.variable, b)?;
        b.check()?;
        Ok(CheckedAnalysis::from_replay(
            statement, conclusion, evidence,
        ))
    }
}

fn project(
    line: &Line<'_, Cell>,
    extension: Option<&Extension>,
    variable: &str,
    b: &mut Budget,
) -> Result<AnalysisConclusion> {
    let premises = line.cells.iter().any(|c| c.admitted);
    let status = if premises {
        Status::Certified
    } else {
        Status::Unknown
    };
    let reason = (!premises).then_some("inconsistent_assumptions");
    let sign = |c: &Cell| {
        if c.admitted {
            c.sign
        } else {
            Order::Unavailable
        }
    };
    let derivative = |c: &Cell| {
        if c.admitted {
            c.derivative
        } else {
            Order::Unavailable
        }
    };
    Ok(AnalysisConclusion {
        status,
        reason,
        proof_scope: "rational_sign_table_and_extension",
        intrinsic_domain: line.region(|_, c| c.defined(), b)?,
        intrinsic_holes: line.region(
            |_, c| !c.defined() && matches!(c.denominator, Order::Positive | Order::Negative),
            b,
        )?,
        intrinsic_poles: line.region(|_, c| c.denominator == Order::Zero, b)?,
        domain: line.region(|_, c| c.in_domain(), b)?,
        signs: line.signs(sign, b)?,
        derivative_signs: line.signs(derivative, b)?,
        variation: variation(line, b)?,
        strict_local_minima: line.region(|i, _| turn(line.cells, i) == Some(Turn::Minimum), b)?,
        strict_local_maxima: line.region(|i, _| turn(line.cells, i) == Some(Turn::Maximum), b)?,
        isolated_points: line.region(|i, _| turn(line.cells, i) == Some(Turn::Isolated), b)?,
        vertical_asymptotes: verticals(line, b)?,
        end_behavior: end_behavior(line.cells, extension, variable, b)?,
    })
}

fn direction(c: Cell) -> Result<Direction> {
    match c.derivative {
        Order::Positive => Ok(Direction::Increasing),
        Order::Negative => Ok(Direction::Decreasing),
        Order::Zero => Ok(Direction::Constant),
        Order::Unavailable => Err(Error::Invariant(
            "undefined derivative on an admitted interval",
        )),
    }
}

/// A zero at a single point need not change direction. Adjacent runs can
/// share a turning point, but can never cross an exclusion.
fn variation(line: &Line<'_, Cell>, b: &mut Budget) -> Result<Vec<Variation>> {
    let cells = line.cells;
    let mut result = Vec::new();
    let mut i = 0;
    while i < cells.len() {
        b.work(1)?;
        if !cells[i].in_domain() {
            i += 2;
            continue;
        }
        let d = direction(cells[i])?;
        let start = if i > 0 && cells[i - 1].in_domain() {
            i - 1
        } else {
            i
        };
        while i + 2 < cells.len()
            && cells[i + 1].in_domain()
            && cells[i + 2].in_domain()
            && direction(cells[i + 2])? == d
        {
            b.work(1)?;
            i += 2;
        }
        let end = if i + 1 < cells.len() && cells[i + 1].in_domain() {
            i + 1
        } else {
            i
        };
        let interval = line.interval(start, end);
        b.reserve(interval.len().saturating_add(size_of::<Variation>()))?;
        b.output(interval.len())?;
        result.push(Variation {
            direction: d,
            interval,
        });
        i += 2;
    }
    Ok(result)
}

#[derive(Eq, PartialEq)]
enum Turn {
    Minimum,
    Maximum,
    Isolated,
}

fn turn(cells: &[Cell], i: usize) -> Option<Turn> {
    if i.is_multiple_of(2) || !cells[i].in_domain() {
        return None;
    }
    let slope = |c: Cell| c.in_domain().then_some(c.derivative);
    let (left, right) = (slope(cells[i - 1]), slope(cells[i + 1]));
    if left.is_none() && right.is_none() {
        return Some(Turn::Isolated);
    }
    if left.is_none_or(|s| s == Order::Negative) && right.is_none_or(|s| s == Order::Positive) {
        return Some(Turn::Minimum);
    }
    if left.is_none_or(|s| s == Order::Positive) && right.is_none_or(|s| s == Order::Negative) {
        return Some(Turn::Maximum);
    }
    None
}

fn approach(c: Cell) -> Result<Option<Infinity>> {
    if !c.in_domain() {
        return Ok(None);
    }
    match c.sign {
        Order::Positive => Ok(Some(Infinity::Positive)),
        Order::Negative => Ok(Some(Infinity::Negative)),
        _ => Err(Error::Invariant("missing sign at a pole")),
    }
}

fn verticals(line: &Line<'_, Cell>, b: &mut Budget) -> Result<Vec<VerticalAsymptote>> {
    let mut result = Vec::new();
    for (j, point) in line.points.iter().enumerate() {
        b.work(1)?;
        let i = 2 * j + 1;
        if line.cells[i].denominator != Order::Zero {
            continue;
        }
        let left = approach(line.cells[i - 1])?;
        let right = approach(line.cells[i + 1])?;
        if left.is_some() || right.is_some() {
            b.reserve(point.len().saturating_add(size_of::<VerticalAsymptote>()))?;
            b.output(point.len())?;
            result.push(VerticalAsymptote {
                at: point.clone(),
                left,
                right,
            });
        }
    }
    Ok(result)
}

fn end_behavior(
    cells: &[Cell],
    extension: Option<&Extension>,
    variable: &str,
    b: &mut Budget,
) -> Result<Option<EndBehavior>> {
    let negative_tail = cells.first().is_some_and(|c| c.in_domain());
    let positive_tail = cells.last().is_some_and(|c| c.in_domain());
    if !negative_tail && !positive_tail {
        return Ok(None);
    }
    let f = extension.ok_or(Error::Invariant("no extension on an admitted tail"))?;
    let coeffs = f
        .polynomial_part
        .iter()
        .map(|q| present::coefficient(q, b))
        .collect::<Result<Vec<_>>>()?;
    let degree = coeffs.len().saturating_sub(1);
    let polynomial = latex(&Poly::from_coefficients(coeffs).to_expr(variable, b)?, b)?;
    Ok(Some(EndBehavior {
        polynomial,
        degree,
        exact: f.denominator.len() == 1,
        negative_tail,
        positive_tail,
    }))
}
