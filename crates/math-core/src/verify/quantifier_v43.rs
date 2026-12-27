//! Independent cuts for an unbounded polynomial predicate. The verifier
//! evaluates the full set of x using its sign chart, not Descartes counts.
use super::ir::{VBiPoly, VDom, VNode, VPred, VQuant};
use crate::ast::RelOp;
use crate::num::Rat;
use crate::poly::{UniPoly, parameter::add_cut};

fn polynomial(pred: &VPred) -> Option<(RelOp, VBiPoly)> {
    match pred {
        VPred::RatRel { op, num, den } if *den == VBiPoly::one() => Some((*op, num.clone())),
        VPred::FactoredRel {
            op,
            num_factors,
            den_factors,
        } if den_factors.is_empty() => {
            let mut product = VBiPoly::one();
            for (p, n) in num_factors {
                if *n > 2 {
                    return None;
                }
                for _ in 0..*n {
                    product = product.checked_mul(p)?;
                }
            }
            Some((*op, product))
        }
        _ => None,
    }
}

/// A, D and (on a ray) the value at zero control all sign changes.
/// At an isolated drop of degree the verifier evaluates all coefficients.
pub(super) fn polynomial_cuts(node: &VNode) -> Option<Vec<UniPoly>> {
    let (dom, body) = match node {
        VNode::Quant1D { dom, body, .. } | VNode::CardConst { dom, body, .. } => (dom, body),
        _ => return None,
    };
    let ray = *dom == VDom::const_iv(Some((Rat::zero(), false)), None);
    if !ray && *dom != VDom::all_reals() {
        return None;
    }
    let (op, poly) = polynomial(body)?;
    let degree = poly.deg_x().unwrap_or(0);
    if degree > 2 {
        return None;
    }
    // An infinite domain contains infinitely many non-roots of any
    // nonzero polynomial. Its zero set has at most degree many points.
    let identity = match node {
        VNode::Quant1D {
            kind: VQuant::ForAll,
            ..
        } => op == RelOp::Eq,
        VNode::Quant1D { .. } => op == RelOp::Neq,
        VNode::CardConst {
            op: cmp, target, ..
        } => {
            let cutoff =
                *target > degree || (*target == degree && matches!(cmp, RelOp::Gt | RelOp::Le));
            op == RelOp::Neq || op == RelOp::Eq && cutoff
        }
        _ => return None,
    };
    let mut cuts = Vec::new();
    if identity {
        // All common zeros must occur among the zeros of any one
        // nonzero coefficient. No gcd from the proposed proof is needed.
        if let Some(p) = poly
            .coeffs
            .iter()
            .filter(|p| !p.is_zero())
            .min_by_key(|p| p.degree())
        {
            add_cut(&mut cuts, p.clone());
        }
    } else {
        if let Some(p) = poly.lead() {
            add_cut(&mut cuts, p.clone());
        }
        if ray {
            add_cut(&mut cuts, poly.coeff(0));
        }
        if degree == 2 {
            add_cut(&mut cuts, poly.disc_quad()?);
        }
    }
    Some(cuts)
}
