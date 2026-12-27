//! Intermediate representation for 1D parametric quantifier, cardinality,
//! range-inclusion, and root-location queries.
#![forbid(unsafe_code)]

use crate::ast::{RelOp, SymbolId};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::unipoly::UniPoly;

/// Exact real number `base + coeff * sqrt(rad)` where `base, coeff, rad` lie
/// in the same quadratic field `Q(sqrt(d))` and `rad >= 0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct RadicalNum {
    pub(super) base: QuadSurd,
    pub(super) coeff: QuadSurd,
    pub(super) rad: QuadSurd,
}

impl RadicalNum {
    /// Wraps a `QuadSurd` with zero outer radical part.
    pub(super) fn from_surd(value: QuadSurd) -> Self {
        Self {
            base: value,
            coeff: QuadSurd::from_rat(&Rat::zero()),
            rad: QuadSurd::from_rat(&Rat::one()),
        }
    }

    /// Wraps a rational number.
    pub(super) fn from_rat(value: &Rat) -> Self {
        Self::from_surd(QuadSurd::from_rat(value))
    }

    /// Builds `base + coeff * sqrt(rad)`, failing when `rad < 0`.
    pub(super) fn new(base: QuadSurd, coeff: QuadSurd, rad: QuadSurd) -> Option<Self> {
        let rsign = rad.sign_real().ok()?;
        if rsign == core::cmp::Ordering::Less {
            return None;
        }
        if coeff.is_zero() || rsign == core::cmp::Ordering::Equal {
            return Some(Self::from_surd(base));
        }
        if rad.b().is_zero() && rad.a().is_one() {
            let sum = base.checked_add(&coeff).ok()?;
            return Some(Self::from_surd(sum));
        }
        Some(Self { base, coeff, rad })
    }
}

use crate::canon::interval::real_set;
pub(super) use real_set::Card;
pub(super) type RBound = real_set::Bound<RadicalNum>;
pub(super) type RealIv = real_set::Interval<RadicalNum>;
pub(super) type RealSet = real_set::RealSet<RadicalNum>;

impl real_set::RealPoint for RadicalNum {
    fn compare(&self, other: &Self) -> Option<core::cmp::Ordering> {
        super::alg::cmp_radical(self, other)
    }
}

pub(super) use crate::canon::interval::domain::{DomIv, EndSpec, VarDom};

pub(super) type BiPoly = crate::poly::bivariate::BiPoly<4>;

/// Boolean predicate in `x` with parameter `param`.
#[derive(Clone, Debug)]
pub(super) enum BodyPred {
    /// Rational relation `den != 0 && num / den op 0` with `deg_x <= 2`.
    RatRel {
        op: RelOp,
        num: BiPoly,
        den: BiPoly,
    },
    /// Factored rational relation `prod(num_i^e_i) / prod(den_j^f_j) op 0`, each `deg_x <= 2`.
    FactoredRel {
        op: RelOp,
        num_factors: Vec<(BiPoly, u32)>,
        den_factors: Vec<(BiPoly, u32)>,
    },
    And(Vec<BodyPred>),
    Or(Vec<BodyPred>),
    Not(Box<BodyPred>),
    Implies(Box<BodyPred>, Box<BodyPred>),
    True,
}

/// 1D quantifier kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum QuantKind {
    ForAll,
    Exists,
    NotExists,
    ExistsUnique,
}

/// Constraint on ordered roots `r_1 <= r_2` of a parametric quadratic.
#[derive(Clone, Debug)]
pub(super) enum RootConstraint {
    Distinct,
    CmpBound {
        root_idx: u8,
        op: RelOp,
        bound: UniPoly,
    },
}

/// Top-level query node over one free parameter `param`.
#[derive(Clone, Debug)]
pub(super) enum QueryNode {
    Quant1D {
        kind: QuantKind,
        dom: VarDom,
        body: BodyPred,
    },
    CardConst {
        dom: VarDom,
        body: BodyPred,
        op: RelOp,
        target: usize,
    },
    CardCmp {
        dom1: VarDom,
        body1: BodyPred,
        op: RelOp,
        dom2: VarDom,
        body2: BodyPred,
    },
    /// Root count of `A(p) u^2 + B(p) u + C(p) = 0` where `u = (x - shift(p))^2`.
    EvenCardConst {
        shift: UniPoly,
        x_dom: VarDom,
        u_poly: BiPoly,
        op: RelOp,
        target: usize,
    },
    /// Compare root counts on two `x`-domains for `u = (x - shift(p))^2`.
    EvenCardCmp {
        shift: UniPoly,
        x_dom1: VarDom,
        x_dom2: VarDom,
        u_poly: BiPoly,
        op: RelOp,
    },
    SetSubset {
        lhs_dom: VarDom,
        lhs_body: BodyPred,
        nonempty: bool,
        rhs_dom: VarDom,
        rhs_body: BodyPred,
    },
    SetEq {
        lhs_dom: VarDom,
        lhs_body: BodyPred,
        rhs_dom: VarDom,
        rhs_body: BodyPred,
    },
    RangeSubset {
        target: DomIv,
        dom: VarDom,
        num: BiPoly,
        den: BiPoly,
    },
    RootLoc {
        quad: BiPoly,
        constraints: Vec<RootConstraint>,
    },
    And(Vec<QueryNode>),
    Or(Vec<QueryNode>),
}

/// Complete single-parameter query ready for exact 1D CAD cell scanning.
#[derive(Clone, Debug)]
pub(super) struct QueryTask {
    pub(super) param: SymbolId,
    pub(super) param_dom: VarDom,
    pub(super) node: QueryNode,
}
