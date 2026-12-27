//! Project replayed cells to exact sets. No new sampling or root search.

use crate::{Budget, Certificate, Error, Goal, Order, Result, State};
use math_algebra::{Poly, Q};
use math_cert::real::{Cell, Decision, Location, Point};
use serde::Serialize;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    Certified,
    Disproved,
    Unknown,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Counterexample {
    /// A rational sample or a uniquely specified algebraic root, in LaTeX.
    pub point: String,
    pub left: State,
    pub right: State,
    /// Sign of left minus right when both operands are defined scalars.
    pub order: Order,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct SignSets {
    pub negative: String,
    pub zero: String,
    pub positive: String,
}

/// Each displayed set is restricted to the true points of the premises.
/// `complete` describes the evaluated partition, independently of status.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Conclusion {
    pub status: Status,
    pub complete: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<&'static str>,
    pub domain: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub right_domain: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub solutions: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub right_solutions: Option<String>,
    /// True on the left but missing on the right, even if undefined there.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lost: Option<String>,
    /// True on the right but missing on the left.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub extra: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub signs: Option<SignSets>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub counterexample: Option<Counterexample>,
}

pub(crate) fn rational(value: &str) -> String {
    let Some((num, den)) = value.split_once('/') else {
        return value.to_string();
    };
    let (sign, n) = num.strip_prefix('-').map_or(("", num), |n| ("-", n));
    format!(r"{sign}\frac{{{n}}}{{{den}}}")
}

/// Only invoked on canonical rationals already accepted by math-cert.
pub(crate) fn coefficient(value: &str, b: &mut Budget) -> Result<Q> {
    if let Some((p, q)) = value.split_once('/') {
        return Ok(Q::decimal(p, b)?.div(&Q::decimal(q, b)?, b)?);
    }
    Ok(Q::decimal(value, b)?)
}

fn quadratic(c: &Q, linear: &Q, lower: &Q, b: &mut Budget) -> Result<String> {
    let center = linear.neg().div(&Q::from(2), b)?;
    let delta = center.mul(&center, b)?.sub(c, b)?;
    // A monic quadratic is positive outside its two roots. A strict
    // isolator has nonzero endpoints with opposite values.
    let smaller = lower.mul(&lower.add(linear, b)?, b)?.add(c, b)? > Q::zero();
    if let Some(root) = delta.exact_sqrt(b)? {
        let q = if smaller {
            center.sub(&root, b)?
        } else {
            center.add(&root, b)?
        };
        return Ok(rational(&q.to_string()));
    }
    let sign = if smaller {
        "-"
    } else if center.is_zero() {
        ""
    } else {
        "+"
    };
    let shift = if center.is_zero() {
        String::new()
    } else {
        rational(&center.to_string())
    };
    let radicand = rational(&delta.to_string());
    Ok(format!(r"{shift}{sign}\sqrt{{{radicand}}}"))
}

/// Always copyable as a point input. A display radical can involve
/// arithmetic which is outside the input grammar for selected points.
pub(crate) fn descriptor(value: &Point, b: &mut Budget) -> Result<String> {
    render_point(value, false, b)
}

pub(crate) fn point(value: &Point, b: &mut Budget) -> Result<String> {
    render_point(value, true, b)
}

fn render_point(value: &Point, pretty: bool, b: &mut Budget) -> Result<String> {
    let text = match value {
        Point::Rational { value } => rational(value),
        Point::Isolated {
            lower,
            upper,
            polynomial,
        } => {
            let coeffs = polynomial
                .iter()
                .map(|q| coefficient(q, b))
                .collect::<Result<Vec<_>>>()?;
            match &coeffs[..] {
                [constant, _] if pretty => rational(&constant.neg().to_string()),
                [c, d, _] if pretty => quadratic(c, d, &coefficient(lower, b)?, b)?,
                _ => {
                    let expr = Poly::from_coefficients(coeffs).to_expr("t", b)?;
                    let p = crate::latex(&expr, b)?;
                    let (lo, hi) = (rational(lower), rational(upper));
                    format!(r"\operatorname{{Root}}\left({p},({lo},{hi})\right)")
                }
            }
        }
    };
    b.reserve(text.len())?;
    Ok(text)
}

/// Maximal adjacent runs of admitted points and intervals. Both
/// presentation and proof export must agree on endpoint inclusion.
pub(crate) fn runs(
    cells: &[Cell],
    test: impl Fn(&Cell) -> bool,
    b: &mut Budget,
) -> Result<Vec<(usize, usize)>> {
    runs_by(cells, |_, c| c.admitted && test(c), b)
}

fn runs_by<T>(
    cells: &[T],
    test: impl Fn(usize, &T) -> bool,
    b: &mut Budget,
) -> Result<Vec<(usize, usize)>> {
    b.work(cells.len() as u64)?;
    b.reserve(cells.len().saturating_mul(size_of::<(usize, usize)>()))?;
    let included = |i: usize| cells.get(i).is_some_and(|c| test(i, c));
    let mut i = 0;
    let mut parts = Vec::new();
    while i < cells.len() {
        if included(i) {
            let start = i;
            while included(i + 1) {
                i += 1;
            }
            parts.push((start, i));
        }
        i += 1;
    }
    Ok(parts)
}

pub(crate) struct Line<'a, T = Cell> {
    pub(crate) cells: &'a [T],
    pub(crate) points: Vec<String>,
}

impl<'a, T> Line<'a, T> {
    pub(crate) fn render(cells: &'a [T], points: &[Point], b: &mut Budget) -> Result<Self> {
        if cells.len() != points.len().saturating_mul(2).saturating_add(1) {
            return Err(Error::Invariant("incomplete partition"));
        }
        let points = points
            .iter()
            .map(|q| point(q, b))
            .collect::<Result<Vec<_>>>()?;
        Ok(Self { cells, points })
    }

    pub(crate) fn interval(&self, first: usize, last: usize) -> String {
        if first == 0 && last + 1 == self.cells.len() {
            return r"\mathbb{R}".into();
        }
        let (l, lo) = match first {
            0 => ("(", r"-\infty"),
            n if n % 2 == 0 => ("(", self.points[n / 2 - 1].as_str()),
            n => ("[", self.points[n / 2].as_str()),
        };
        let (r, hi) = match last {
            n if n + 1 == self.cells.len() => (")", r"\infty"),
            n if n % 2 == 0 => (")", self.points[n / 2].as_str()),
            n => ("]", self.points[n / 2].as_str()),
        };
        format!("{l}{lo},{hi}{r}")
    }

    pub(crate) fn region(
        &self,
        test: impl Fn(usize, &T) -> bool,
        b: &mut Budget,
    ) -> Result<String> {
        let mut pieces = Vec::new();
        let mut group = Vec::new();
        for (start, i) in runs_by(self.cells, test, b)? {
            if start == i && i % 2 == 1 {
                group.push(self.points[i / 2].as_str());
            } else {
                flush(&mut pieces, &mut group);
                pieces.push(self.interval(start, i));
            }
        }
        flush(&mut pieces, &mut group);
        let text = if pieces.is_empty() {
            r"\varnothing".into()
        } else {
            pieces.join(r" \cup ")
        };
        b.reserve(text.len().saturating_mul(2))?;
        b.output(text.len())?;
        Ok(text)
    }

    pub(crate) fn signs(&self, sign: impl Fn(&T) -> Order, b: &mut Budget) -> Result<SignSets> {
        Ok(SignSets {
            negative: self.region(|_, c| sign(c) == Order::Negative, b)?,
            zero: self.region(|_, c| sign(c) == Order::Zero, b)?,
            positive: self.region(|_, c| sign(c) == Order::Positive, b)?,
        })
    }
}

impl Line<'_, Cell> {
    fn set(&self, test: impl Fn(&Cell) -> bool, b: &mut Budget) -> Result<String> {
        self.region(|_, c| c.admitted && test(c), b)
    }

    fn counterexample(&self, index: usize, b: &mut Budget) -> Result<Counterexample> {
        let cell = self
            .cells
            .get(index)
            .ok_or(Error::Invariant("bad counterexample index"))?;
        let point = match &cell.location {
            Location::Interior { sample } => rational(sample),
            Location::Boundary { index } => self.points[*index].clone(),
        };
        b.output(point.len())?;
        Ok(Counterexample {
            point,
            left: cell.left,
            right: cell.right,
            order: cell.order,
        })
    }
}

fn flush(parts: &mut Vec<String>, points: &mut Vec<&str>) {
    if !points.is_empty() {
        parts.push(format!(r"\{{{}\}}", points.join(",")));
        points.clear();
    }
}

pub(crate) fn conclude(cert: &Certificate, predicate: bool, b: &mut Budget) -> Result<Conclusion> {
    project(cert.request.goal, &cert.report, &cert.witness, predicate, b)
}

pub(crate) fn project(
    goal: Goal,
    report: &math_cert::real::Report,
    witness: &math_cert::real::Witness,
    predicate: bool,
    b: &mut Budget,
) -> Result<Conclusion> {
    let line = Line::render(&report.cells, &witness.points, b)?;
    let (status, reason, counterexample) = match report.decision {
        Decision::Established => (Status::Certified, None, None),
        Decision::Counterexample { cell } => {
            (Status::Disproved, None, Some(line.counterexample(cell, b)?))
        }
        Decision::InconsistentAssumptions => {
            (Status::Unknown, Some("inconsistent_assumptions"), None)
        }
        Decision::EmptyDerivativeDomain => (Status::Unknown, Some("empty_domain"), None),
        Decision::NoCommonDomain => (Status::Unknown, Some("no_common_domain"), None),
    };
    let pair = !matches!(goal, Goal::Solve | Goal::Sign);
    let domain = line.set(|c| c.left.is_defined(), b)?;
    let right_domain = pair
        .then(|| line.set(|c| c.right.is_defined(), b))
        .transpose()?;
    let solutions = predicate
        .then(|| line.set(|c| c.left == State::True, b))
        .transpose()?;
    let both = pair && predicate;
    let right_solutions = both
        .then(|| line.set(|c| c.right == State::True, b))
        .transpose()?;
    let lost = both
        .then(|| line.set(|c| c.left == State::True && c.right != State::True, b))
        .transpose()?;
    let extra = both
        .then(|| line.set(|c| c.left != State::True && c.right == State::True, b))
        .transpose()?;
    let signs = if goal == Goal::Sign {
        Some(line.signs(
            |c| {
                if c.admitted {
                    c.order
                } else {
                    Order::Unavailable
                }
            },
            b,
        )?)
    } else {
        None
    };
    Ok(Conclusion {
        status,
        complete: true,
        reason,
        domain,
        right_domain,
        solutions,
        right_solutions,
        lost,
        extra,
        signs,
        counterexample,
    })
}
