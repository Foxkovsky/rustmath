//! Factor a common polynomial or exponentiate a strictly increasing logarithmic equation.
use super::{
    Answer, BTreeSet, Completeness, Expr, KernelOutcome, Obligation, Rat, RelOp, Root, SymbolId,
    functions_domain, ineq_roots, kernels, rat_expr,
};
use crate::poly::unipoly::mixed::{Mixed, parse};

pub(super) fn solve(e: &Expr, x: &SymbolId) -> Option<KernelOutcome> {
    let mut roots = BTreeSet::new();
    let power = |b: &Rat| Expr::pow(rat_expr(b), Expr::Symbol(x.clone()));
    let (relation, rule) = match parse(e, x)? {
        Mixed::Product(a, b, base) => {
            let (q, r) = b.checked_div_rem(&a).ok()?;
            if !r.is_zero() || q.degree() != Some(0) {
                return None;
            }
            let c = q.coeff(0).neg_val();
            let k = (-16..=16).find(|&k| base.checked_pow(k).ok().as_ref() == Some(&c))?;
            roots.insert(Expr::int(i64::from(k)));
            for v in ineq_roots::roots_of(&a).ok()? {
                roots.insert(v.to_expr());
            }
            let factor = Expr::add(vec![power(&base), rat_expr(&c.neg_val())]);
            (
                Expr::rel(
                    RelOp::Eq,
                    Expr::mul(vec![a.to_expr(x), factor]),
                    Expr::int(0),
                ),
                "quad_factor_common",
            )
        }
        Mixed::Sum(base, target) => {
            let ten = Rat::from_i64(10);
            let second = base.checked_mul(&ten).ok()?;
            let k = (-16..=16).find(|&k| {
                ten.checked_pow(k)
                    .and_then(|v| v.checked_add(&second.checked_pow(k)?))
                    .ok()
                    .as_ref()
                    == Some(&target)
            })?;
            roots.insert(Expr::int(i64::from(k)));
            (
                Expr::rel(
                    RelOp::Eq,
                    Expr::add(vec![power(&ten), power(&second)]),
                    rat_expr(&target),
                ),
                "log_eq_exponentiate",
            )
        }
    };
    Some(finish(e, relation, rule, roots))
}

fn finish(e: &Expr, relation: Expr, rule: &'static str, roots: BTreeSet<Expr>) -> KernelOutcome {
    let roots = roots
        .into_iter()
        .map(|expr| Root {
            expr,
            multiplicity: 1,
        })
        .collect();
    let mut out = kernels::outcome(
        relation.clone(),
        Obligation::ImplicationStep,
        Some(Answer::RootSet {
            roots,
            completeness: Completeness::Complete,
        }),
        vec![],
    );
    let mut guards = BTreeSet::new();
    functions_domain::collect_domain(e, &mut guards);
    out.guards = guards.into_iter().collect();
    out.step.rule = Some(rule);
    let last = kernels::outcome(
        relation,
        Obligation::DomainFilter { discarded: vec![] },
        None,
        vec![],
    )
    .step;
    out.extra_steps
        .push((Some("kernel_filter_domain_roots"), last));
    out
}
