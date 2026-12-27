//! Certificates on the punctured plane. Reconstruct the reciprocal matrix
//! from the equations. Never use a reported denominator to infer its domain.
use std::collections::BTreeMap;

use super::alg_systems_v43_verify::{extract_recip_matrix_tcb, minors};
use super::obligations::VerificationContext;
use super::sym_surd::{nonzero, sym_expr, zero_constraints};
use super::system_verify_param::{implied_row, inconsistent_pair};
use super::zero_simplify::poly_zero_mod;
use super::{answer_domain, domain_check_imply, param_partition, param_verify};
use crate::ast::{
    Answer, BaseSet, Completeness, ConditionalBranch, Constraint, Domain, Expr, SymbolId,
};
use crate::poly::MultiPoly as P;

type Values = BTreeMap<SymbolId, Expr>;

struct Pair<'a> {
    vars: &'a [SymbolId],
    domain: &'a Domain,
    zeros: Vec<P>,
    rows: Vec<(Vec<P>, P)>,
}

struct Graph {
    numerator: P,
    denominator: P,
    restriction: Option<Constraint>,
}

impl<'a> Pair<'a> {
    fn read(problem: &Expr, vars: &'a [SymbolId], domain: &'a Domain) -> Option<Self> {
        let Expr::System(eqs) = problem else {
            return None;
        };
        if domain.base_set != BaseSet::Real
            || eqs.len() != 2
            || vars.len() != 2
            || vars[0] == vars[1]
        {
            return None;
        }
        let required = param_partition::problem_intrinsic_domain(problem, BaseSet::Real);
        let axes = vars
            .iter()
            .map(|x| Constraint::non_zero(Expr::Symbol(x.clone())))
            .collect::<Vec<_>>();
        // Inversion is bijective precisely on this domain. A cancelled
        // inner denominator may impose further, unsupported exclusions.
        if !axes
            .iter()
            .all(|c| required.constraints.contains(c) && domain_check_imply::proves(domain, c))
            || required.constraints.iter().any(|c| {
                !axes.contains(c) && c.expr().free_symbols().iter().any(|s| vars.contains(s))
            })
        {
            return None;
        }
        let (matrix, rhs) = extract_recip_matrix_tcb(eqs, vars)?;
        Some(Self {
            vars,
            domain,
            zeros: zero_constraints(domain),
            rows: matrix.into_iter().zip(rhs).collect(),
        })
    }

    fn zero(&self, p: &P) -> bool {
        poly_zero_mod(p, &self.zeros)
    }

    fn regular(&self) -> Option<(P, Vec<P>)> {
        let (m, r): (Vec<_>, Vec<_>) = self.rows.iter().cloned().unzip();
        let (det, nums) = minors(&m, &r)?;
        nonzero(self.domain, &det).then_some((det, nums))
    }

    fn impossible(&self) -> bool {
        inconsistent_pair(self.domain, &self.rows) || self.forces_zero()
    }

    fn forces_zero(&self) -> bool {
        if self.rows.iter().any(|(row, e)| {
            self.zero(e) && (0..2).any(|j| nonzero(self.domain, &row[j]) && self.zero(&row[1 - j]))
        }) {
            return true;
        }
        self.regular().is_some_and(|(_, nums)| {
            nums.iter().any(|p| self.zero(p))
                || nums[0]
                    .checked_mul(&nums[1])
                    .is_ok_and(|product| self.zero(&product))
        })
    }

    // With nonzero A, the equation A/x+B/y=E fixes x for every
    // y != 0 except Ey=B. The second row must follow for every such y.
    fn graph(&self, free: &SymbolId, index: usize) -> Option<Graph> {
        let j = self.vars.iter().position(|v| v == free)?;
        let (row, e) = &self.rows[index];
        let (a, b) = (&row[1 - j], &row[j]);
        if !nonzero(self.domain, a) || !implied_row(self.domain, &self.rows, 1 - index, &self.zeros)
        {
            return None;
        }
        let t = P::var(free.clone());
        let numerator = a.checked_mul(&t).ok()?;
        let denominator = e.checked_mul(&t).ok()?.checked_sub(b).ok()?;
        let restriction = if self.zero(e) {
            nonzero(self.domain, b).then_some(())?;
            None
        } else if self.zero(b) {
            nonzero(self.domain, e).then_some(())?;
            None
        } else {
            // Exclude the zero right side paired with a zero coefficient.
            if !nonzero(self.domain, e) && !nonzero(self.domain, b) {
                return None;
            }
            Some(Constraint::non_zero(denominator.to_expr()))
        };
        Some(Graph {
            numerator,
            denominator,
            restriction,
        })
    }

    fn equals(&self, claim: &Expr, n: &P, d: &P) -> Option<()> {
        let r = sym_expr(claim)?;
        if !r.b().is_zero()
            || !answer_domain::defined(self.domain, claim)
            || !nonzero(self.domain, r.den())
        {
            return None;
        }
        let diff = d
            .checked_mul(r.a())
            .ok()?
            .checked_sub(&n.checked_mul(r.den()).ok()?)
            .ok()?;
        self.zero(&diff).then_some(())
    }

    fn solution(&self, claims: &Values, free: &[SymbolId]) -> Option<()> {
        match free {
            [] => {
                let (det, nums) = self.regular()?;
                for (v, p) in self.vars.iter().zip(nums) {
                    if !nonzero(self.domain, &p) {
                        return None;
                    }
                    self.equals(claims.get(v)?, &det, &p)?;
                }
                Some(())
            }
            [y] => {
                let x = self.vars.iter().find(|v| *v != y)?;
                let claim = claims.get(x)?;
                (0..2).find_map(|i| {
                    let g = self.graph(y, i)?;
                    if g.restriction
                        .as_ref()
                        .is_some_and(|c| !domain_check_imply::proves(self.domain, c))
                    {
                        return None;
                    }
                    self.equals(claim, &g.numerator, &g.denominator)
                })
            }
            [_, _] => self
                .rows
                .iter()
                .all(|(row, e)| self.zero(e) && row.iter().all(|a| self.zero(a)))
                .then_some(()),
            _ => None,
        }
    }
}

pub(super) fn rows(problem: &Expr, vars: &[SymbolId], domain: &Domain) -> Option<Vec<(Vec<P>, P)>> {
    Some(Pair::read(problem, vars, domain)?.rows)
}

/// An inconsistent linear system and a consistent system whose solution
/// lies on a forbidden axis need different conclusions. Prove the stated one.
pub(super) fn exclusion(
    ctx: &VerificationContext<'_>,
    input: &Expr,
    branch: &ConditionalBranch,
    rule: &str,
) -> bool {
    let domain = param_verify::branch_domain(
        ctx.original_problem,
        input,
        BaseSet::Real,
        &branch.condition,
    );
    let Some(pair) = Pair::read(input, ctx.target_vars, &domain) else {
        return rule == "system_parametric_split";
    };
    match rule {
        "system_reciprocal_zero" => pair.forces_zero(),
        "system_parametric_split" => inconsistent_pair(&domain, &pair.rows),
        _ => false,
    }
}

pub(super) fn check(ctx: &VerificationContext<'_>) -> Option<()> {
    let pair = Pair::read(ctx.original_problem, ctx.target_vars, ctx.active_domain)?;
    match ctx.answer? {
        Answer::NoSolution {
            base_set: BaseSet::Real,
        } => pair.impossible().then_some(()),
        Answer::SystemSolution {
            assignments,
            free_vars,
            completeness: Completeness::Complete,
        } => pair.solution(assignments, free_vars),
        _ => None,
    }
}

/// The only extra restriction that can be justified on a free coordinate.
/// The declaration can select a pivot, but cannot supply its coefficients.
pub(super) fn projection(
    problem: &Expr,
    vars: &[SymbolId],
    branch: &ConditionalBranch,
) -> Option<Constraint> {
    let Answer::SystemSolution { free_vars, .. } = &*branch.answer else {
        return None;
    };
    let [free] = free_vars.as_slice() else {
        return None;
    };
    if vars.len() != 2 || !matches!(problem, Expr::System(_)) {
        return None;
    }
    let input = param_verify::substitute_params(problem, &branch.condition);
    let active = param_verify::branch_domain(problem, &input, BaseSet::Real, &branch.condition);
    let pair = Pair::read(&input, vars, &active)?;
    // Either row can describe the same excluded point. A one-way
    // implication for the first pivot must not mask an exact certificate
    // from the second. Both candidates come from the original equations.
    let mut implied = None;
    for c in (0..2).filter_map(|i| pair.graph(free, i)?.restriction) {
        if branch.domain.constraints.contains(&c) {
            return Some(c);
        }
        if implied.is_none() && domain_check_imply::proves(&branch.domain, &c) {
            implied = Some(c);
        }
    }
    implied
}
