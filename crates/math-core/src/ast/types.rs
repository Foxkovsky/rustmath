//! Solver output, obligation and unsupported-result types.

use std::collections::BTreeMap;

use super::{
    BaseSet, ComplexForm, ConditionalBranch, ConicProperties, Domain, EigenResult, Endpoint, Expr,
    FunctionAnalysis, Interval, MethodId, OdeSolution, ParseError, RuleId, SeriesConvergence, Step,
    SymbolId, VerifyFailure,
};

pub use super::obligation::{IntegralSubst, LimitStepKind, Obligation};

/// How strongly a result was established.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub enum Confidence {
    /// Symbolically verified on the active domain.
    Proved,
    /// Checked numerically only; never reported as `Proved`.
    Numeric,
}

impl Confidence {
    /// Returns [`Confidence::Proved`].
    #[must_use]
    pub fn proved() -> Self {
        Self::Proved
    }

    /// Returns [`Confidence::Numeric`].
    #[must_use]
    pub fn numeric() -> Self {
        Self::Numeric
    }

    /// Combines two confidences, keeping the weaker one.
    #[must_use]
    pub fn combine(self, other: Self) -> Self {
        match (self, other) {
            (Self::Proved, Self::Proved) => Self::Proved,
            _ => Self::Numeric,
        }
    }
}

/// Whether the emitted roots are provably complete.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Completeness {
    /// No root was lost or fabricated.
    Complete,
    /// Every emitted root is verified, completeness unproved.
    SoundOnly,
}

/// A root together with its multiplicity.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Root {
    /// Root expression.
    pub expr: Expr,
    /// Multiplicity, at least one.
    pub multiplicity: u8,
}

/// One branch `base + period * param` of a periodic solution family.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct PeriodicFamily {
    /// Principal angle expression.
    pub base: Expr,
    /// Positive period expression.
    pub period: Expr,
    /// Integer parameter symbol, for example `k`.
    pub param: SymbolId,
}

/// One open or closed interval shifted by an integer period.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct PeriodicInterval {
    /// Left endpoint expression.
    pub lower: Expr,
    /// Right endpoint expression.
    pub upper: Expr,
    /// Whether the left endpoint belongs to the set.
    pub lower_closed: bool,
    /// Whether the right endpoint belongs to the set.
    pub upper_closed: bool,
    /// Positive period of the interval family.
    pub period: Expr,
    /// Integer parameter symbol, for example `k`.
    pub param: SymbolId,
}

/// How a divergent limit or integral fails to converge.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum DivergenceKind {
    /// Diverges to positive infinity.
    PosInfinity,
    /// Diverges to negative infinity.
    NegInfinity,
    /// The limit does not exist.
    DoesNotExist,
}

/// Final answer shape.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Answer {
    // M1
    /// Single expression answer.
    Expr(Expr),
    /// Root set with a completeness claim.
    RootSet {
        /// Emitted roots in deterministic order.
        roots: Vec<Root>,
        /// Completeness claim.
        completeness: Completeness,
    },
    /// Proven to have no solution in the base set.
    NoSolution {
        /// Base set used for the proof.
        base_set: BaseSet,
    },
    /// Equation that holds for every value in the domain.
    Identity(Domain),
    /// Periodic trigonometric solution family.
    PeriodicSet {
        /// Solved variable.
        var: SymbolId,
        /// Non-empty solution families.
        families: Vec<PeriodicFamily>,
        /// Completeness claim.
        completeness: Completeness,
    },
    // M2
    /// Solution set of an inequality.
    IntervalSet {
        /// Target variable.
        var: SymbolId,
        /// Non-empty, sorted and coalesced intervals.
        intervals: Vec<Interval>,
    },
    /// Periodic trigonometric inequality solution set.
    PeriodicIntervalSet {
        /// Target variable.
        var: SymbolId,
        /// Non-empty interval families.
        intervals: Vec<PeriodicInterval>,
    },
    /// Solution of a linear system.
    SystemSolution {
        /// Pivot assignments.
        assignments: BTreeMap<SymbolId, Expr>,
        /// Free variables in canonical order.
        free_vars: Vec<SymbolId>,
        /// Completeness claim.
        completeness: Completeness,
    },
    /// Multi-solution nonlinear system answer.
    SolutionTuples {
        /// Ordered unknowns every tuple binds.
        vars: Vec<SymbolId>,
        /// Non-empty tuples sorted deterministically by their values.
        tuples: Vec<BTreeMap<SymbolId, Expr>>,
        /// Completeness claim.
        completeness: Completeness,
    },
    /// Parametric case split.
    Conditional {
        /// Flat mutually exclusive branches.
        branches: Vec<ConditionalBranch>,
    },
    // M3
    /// Principal antiderivative without the integration constant.
    Antiderivative {
        /// Antiderivative expression.
        expr: Expr,
        /// Integration variable.
        var: SymbolId,
        /// Integration constant symbol.
        constant: SymbolId,
    },
    /// A divergent limit or integral.
    Diverges {
        /// Kind of divergence.
        kind: DivergenceKind,
    },
    // M4
    /// Complex rectangular/polar/exponential form.
    Complex(ComplexForm),
    /// Series convergence result.
    Series(SeriesConvergence),
    /// Matrix eigenpairs.
    Eigen(EigenResult),
    /// Conic properties.
    Conic(ConicProperties),
    /// Function analysis.
    FunctionAnalysis(FunctionAnalysis),
    /// ODE solution.
    Ode(OdeSolution),
}

/// Exact matrix transformation certified by an `Obligation::MatrixStep`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum MatrixStepKind {
    /// `A` becomes the augmented matrix `[A | I]`.
    AugmentIdentity,
    /// A linear system becomes its augmented matrix `[A | b]`.
    AugmentSystem,
    /// Two matrices are row-equivalent.
    RowOp,
    /// An augmented matrix `[A | b]` becomes the equivalent system.
    ExtractSystem,
}

/// A complete alternative method result.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct AlternativeSolution {
    /// Method used.
    pub method: MethodId,
    /// Explicit unknowns (empty for expressions, one for equations, k for systems).
    pub target_vars: Vec<SymbolId>,
    /// Verified steps.
    pub steps: Vec<Step>,
    /// Final answer.
    pub answer: Answer,
    /// Active domain.
    pub domain: Domain,
    /// Verification confidence.
    pub confidence: Confidence,
}

/// A complete solution returned by `solve`.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Solution {
    /// Original problem expression.
    pub problem: Expr,
    /// Primary method.
    pub method: MethodId,
    /// Explicit unknowns so `verify(&Solution)` is self-contained.
    pub target_vars: Vec<SymbolId>,
    /// Verified steps of the primary method.
    pub steps: Vec<Step>,
    /// Final answer.
    pub answer: Answer,
    /// Additional verified methods.
    pub alternatives: Vec<AlternativeSolution>,
    /// Active domain.
    pub domain: Domain,
    /// Verification confidence.
    pub confidence: Confidence,
    /// Number of methods that could produce an alternative result.
    pub alternative_eligible_count: u32,
}

/// Structured out-of-scope or budget failure.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Unsupported {
    /// The construct belongs to a later milestone.
    OutOfScope(&'static str),
    /// Additional assumptions are required.
    NeedsAssumption {
        /// Why the solver cannot proceed.
        reason: &'static str,
        /// Symbols that need assumptions.
        symbols: Vec<SymbolId>,
    },
    /// The step budget was exhausted.
    StepLimitExceeded {
        /// Method that ran out of budget.
        method: MethodId,
        /// Configured limit.
        limit: usize,
    },
    /// Verification rejected the result.
    VerificationFailed {
        /// Rule whose step failed.
        rule: RuleId,
        /// Verification failure.
        failure: VerifyFailure,
    },
    /// The input could not be parsed or converted.
    ParseFailure(ParseError),
}

impl Answer {
    /// Scope of a root or assignment claim, independent of how each value was checked.
    pub fn completeness(&self) -> Option<Completeness> {
        match self {
            Self::RootSet { completeness, .. }
            | Self::PeriodicSet { completeness, .. }
            | Self::SystemSolution { completeness, .. }
            | Self::SolutionTuples { completeness, .. } => Some(*completeness),
            Self::Ode(solution) => Some(solution.completeness),
            Self::Conditional { branches }
                if branches
                    .iter()
                    .any(|b| b.answer.completeness() == Some(Completeness::SoundOnly)) =>
            {
                Some(Completeness::SoundOnly)
            }
            _ => None,
        }
    }

    /// Extracts exact finite real roots from a complete `NoSolution`, `RootSet`, or point-only `IntervalSet`.
    ///
    /// Returns `None` for `SoundOnly` root sets, non-real `NoSolution`, non-point intervals,
    /// or other answer shapes.
    #[must_use]
    pub fn as_finite_real_roots(&self) -> Option<Vec<Expr>> {
        match self {
            Self::NoSolution {
                base_set: BaseSet::Real,
            } => Some(Vec::new()),
            Self::RootSet {
                roots,
                completeness: Completeness::Complete,
            } => Some(roots.iter().map(|r| r.expr.clone()).collect()),
            Self::IntervalSet { var: _, intervals } => {
                let mut out = Vec::with_capacity(intervals.len());
                for iv in intervals {
                    if !iv.lower().is_inclusive() || !iv.upper().is_inclusive() {
                        return None;
                    }
                    match (iv.lower().endpoint(), iv.upper().endpoint()) {
                        (Endpoint::Finite(lo), Endpoint::Finite(hi)) if lo == hi => {
                            out.push(lo.clone());
                        }
                        _ => return None,
                    }
                }
                Some(out)
            }
            _ => None,
        }
    }

    /// Keep a nonempty collection of candidates without claiming exhaustiveness.
    pub(crate) fn restrict_to_witnesses(&mut self) -> Option<()> {
        let marker = match self {
            Self::RootSet {
                roots,
                completeness,
            } if !roots.is_empty() => completeness,
            Self::PeriodicSet {
                families,
                completeness,
                ..
            } if !families.is_empty() => completeness,
            Self::SolutionTuples {
                tuples,
                completeness,
                ..
            } if !tuples.is_empty() => completeness,
            _ => return None,
        };
        *marker = Completeness::SoundOnly;
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Bound;

    #[test]
    fn as_finite_real_roots_enforces_complete_real_points() {
        let x = SymbolId::new("x");
        assert_eq!(
            Answer::NoSolution {
                base_set: BaseSet::Real,
            }
            .as_finite_real_roots(),
            Some(Vec::new())
        );
        assert_eq!(
            Answer::NoSolution {
                base_set: BaseSet::Complex,
            }
            .as_finite_real_roots(),
            None
        );
        assert_eq!(
            Answer::RootSet {
                roots: vec![Root {
                    expr: Expr::int(2),
                    multiplicity: 1,
                }],
                completeness: Completeness::Complete,
            }
            .as_finite_real_roots(),
            Some(vec![Expr::int(2)])
        );
        assert_eq!(
            Answer::RootSet {
                roots: vec![Root {
                    expr: Expr::int(2),
                    multiplicity: 1,
                }],
                completeness: Completeness::SoundOnly,
            }
            .as_finite_real_roots(),
            None
        );
        let pt = Interval::new(Bound::closed(Expr::int(3)), Bound::closed(Expr::int(3)))
            .ok()
            .unwrap_or_else(|| unreachable!());
        assert_eq!(
            Answer::IntervalSet {
                var: x.clone(),
                intervals: vec![pt],
            }
            .as_finite_real_roots(),
            Some(vec![Expr::int(3)])
        );
        let span = Interval::new(Bound::closed(Expr::int(1)), Bound::closed(Expr::int(3)))
            .ok()
            .unwrap_or_else(|| unreachable!());
        assert_eq!(
            Answer::IntervalSet {
                var: x,
                intervals: vec![span],
            }
            .as_finite_real_roots(),
            None
        );
    }
}
