//! A rational fallback for explicit scalar quantifiers, including
//! cardinalities that do not depend on discriminant cuts.
use super::super::{ineq_extra::sorted_roots, param_cells};
use super::alg::{certified_poly_roots, outer_samples};
use crate::ast::{
    Expr, MethodId, Opts, RelOp, Report, Solution, SymbolId, Unsupported, binders::call_args,
};
use crate::canon::surd::QuadSurd;
use crate::num::Rat;
use crate::poly::{MultiPoly, UniPoly, bivariate::BiPoly, parameter, unipoly::total_polynomial};

#[cfg(test)]
#[path = "quantifier_v43_tests.rs"]
mod tests;

#[derive(Clone, Copy)]
enum Quantifier {
    All,
    Count(RelOp, usize),
}

impl Quantifier {
    /// `None` denotes an infinite solution set, including a nonempty open interval.
    fn accepts(self, all: bool, finite: Option<usize>) -> bool {
        let Self::Count(op, bound) = self else {
            return all;
        };
        let cmp = finite.map_or(core::cmp::Ordering::Greater, |n| n.cmp(&bound));
        super::alg::rel_holds(op, cmp)
    }

    fn distinguishes_finite_counts(self) -> bool {
        (1..=2).any(|n| self.accepts(false, Some(n)) != self.accepts(false, Some(0)))
    }
}

struct Query {
    kind: Quantifier,
    positive: bool,
    op: RelOp,
    var: SymbolId,
    poly: BiPoly<2>,
}

fn applies(input: &Expr) -> bool {
    match input {
        Expr::Rel(_, l, _) => call_args(l, "card_set", 1).is_some(),
        Expr::FuncCall { name, order: 0, .. } => matches!(
            name.as_str(),
            "forall_rel" | "exists_rel" | "exists_uniq_rel" | "nexists_rel"
        ),
        _ => false,
    }
}

fn predicate(input: &Expr) -> Option<(Quantifier, &[Expr])> {
    use Quantifier::{All, Count};
    if let Expr::Rel(op, l, r) = input {
        let [set] = call_args(l, "card_set", 1)? else {
            return None;
        };
        let Expr::Int(n) = r.as_ref() else {
            return None;
        };
        return Some((
            Count(*op, usize::try_from(n.to_i64()?).ok()?),
            call_args(set, "set_builder", 2)?,
        ));
    }
    let Expr::FuncCall {
        name,
        order: 0,
        args,
    } = input
    else {
        return None;
    };
    let kind = match name.as_str() {
        "forall_rel" => All,
        "exists_rel" => Count(RelOp::Gt, 0),
        "nexists_rel" => Count(RelOp::Eq, 0),
        "exists_uniq_rel" => Count(RelOp::Eq, 1),
        _ => return None,
    };
    Some((kind, args))
}

fn parse(input: &Expr) -> Option<Query> {
    let (kind, args) = predicate(input)?;
    let [binder, Expr::Rel(op, l, r)] = args else {
        return None;
    };
    let [Expr::Symbol(x), set] = call_args(binder, "set_in", 2)? else {
        return None;
    };
    let positive = if matches!(call_args(set,"set_R",1),Some([z]) if *z==Expr::int(0)) {
        false
    } else if matches!(call_args(set,"interval_oo",2),Some([z,inf]) if *z==Expr::int(0)&&inf.is_pos_infinity())
    {
        true
    } else {
        return None;
    };
    if !total_polynomial(l) || !total_polynomial(r) {
        return None;
    }
    // Only the two polynomial operands contribute parameters. The
    // protocol call also contains the names of the binder and the set.
    let mut vars = l.free_symbols();
    vars.extend(r.free_symbols());
    vars.remove(x);
    if vars.len() != 1 {
        return None;
    }
    let var = vars.pop_first()?;
    let diff = MultiPoly::from_expr(l)
        .ok()??
        .checked_sub(&MultiPoly::from_expr(r).ok()??)
        .ok()?;
    let poly = BiPoly::from_multi(&diff, x, &var)?;
    Some(Query {
        kind,
        positive,
        op: *op,
        var,
        poly,
    })
}

// On an open cell only degree, multiplicity or a crossing of zero
// can change the number of roots in the chosen domain.
fn critical(q: &Query) -> Option<Vec<QuadSurd>> {
    let (a, b, c) = (q.poly.coeff(2), q.poly.coeff(1), q.poly.coeff(0));
    let identity = match q.op {
        RelOp::Eq => !q.kind.distinguishes_finite_counts(),
        RelOp::Neq => matches!(q.kind, Quantifier::Count(..)),
        _ => false,
    };
    let points = if identity {
        let common = a.checked_gcd(&b).ok()?.checked_gcd(&c).ok()?;
        certified_poly_roots(&common)?
    } else {
        let mut cuts = if a.is_zero() {
            certified_poly_roots(&b)?
        } else {
            let mut cuts = certified_poly_roots(&a)?;
            cuts.extend(certified_poly_roots(&parameter::discriminant(&c, &b, &a)?)?);
            cuts
        };
        if q.positive || a.is_zero() && b.is_zero() {
            cuts.extend(certified_poly_roots(&c)?);
        }
        cuts
    };
    if points.iter().any(|r| !r.b().is_zero()) {
        return None;
    }
    sorted_roots(points).ok()
}

// For a real-rooted polynomial of degree ≤ 2, Descartes' count is exact.
fn roots(p: &UniPoly, positive: bool) -> Option<(usize, bool)> {
    let mut n = p.degree()?;
    let mut simple = true;
    if n == 2 {
        let ac = p.coeff(2).checked_mul(&p.coeff(0)).ok()?;
        let ac4 = ac.checked_mul(&Rat::from_i64(4)).ok()?;
        let b = p.coeff(1);
        let bb = b.checked_mul(&b).ok()?;
        if bb < ac4 {
            return Some((0, false));
        }
        simple = bb != ac4;
    }
    if positive {
        let mut last = None;
        n = 0;
        for c in p.coeffs().iter().filter(|c| !c.is_zero()) {
            let sign = c.is_negative();
            if last.replace(sign).is_some_and(|s| s != sign) {
                n += 1;
            }
        }
    }
    Some((if simple { n } else { n.min(1) }, simple))
}

fn accepts(q: &Query, p: &UniPoly) -> Option<bool> {
    let closed = matches!(q.op, RelOp::Eq | RelOp::Le | RelOp::Ge);
    if p.is_zero() {
        return Some(q.kind.accepts(closed, (!closed).then_some(0)));
    }
    let (n, simple) = roots(p, q.positive)?;
    let right = p.leading_coeff()?.is_positive();
    let accepts_sign = |pos: bool| match q.op {
        RelOp::Eq => false,
        RelOp::Neq => true,
        RelOp::Gt | RelOp::Ge => pos,
        RelOp::Lt | RelOp::Le => !pos,
    };
    let both = n != 0 && simple;
    let open = accepts_sign(right) || (both && accepts_sign(!right));
    let all = accepts_sign(right) && (!both || accepts_sign(!right)) && (closed || n == 0);
    Some(
        q.kind
            .accepts(all, (!open).then_some(if closed { n } else { 0 })),
    )
}

pub(in crate::engine) fn check_options(input: &Expr, opts: &Opts) -> Result<(), Unsupported> {
    if !applies(input) {
        return Ok(());
    }
    let method = MethodId::InequalityParametric;
    if opts.system_vars().is_some()
        || opts.allow_complex()
        || opts.method().is_some_and(|m| m != method)
        || opts.area_mode()
        || opts.analysis_mode().is_some()
        || opts.deriv_order().is_some()
    {
        return Err(Unsupported::OutOfScope("quantifier_options"));
    }
    if opts.max_steps() == 0 {
        return Err(Unsupported::StepLimitExceeded { method, limit: 0 });
    }
    Ok(())
}

pub(in crate::engine) fn try_solve(
    input: &Expr,
    opts: &Opts,
) -> Result<Option<(Solution, Report)>, Unsupported> {
    if !applies(input) {
        return Ok(None);
    }
    check_options(input, opts)?;
    let q = parse(input).ok_or(Unsupported::OutOfScope("quantifier_form"))?;
    if opts.target_var().is_some_and(|v| v != &q.var) {
        return Err(Unsupported::OutOfScope("quantifier_options"));
    }
    let intervals = project(&q).ok_or(Unsupported::OutOfScope("quantifier_sign"))?;
    param_cells::finish(input, &q.var, intervals, "param_v43_quad_solve")
        .map(Some)
        .ok_or(Unsupported::OutOfScope("quantifier_verification_failed"))
}

fn project(q: &Query) -> Option<Vec<crate::ast::Interval>> {
    let cuts = critical(q)?;
    let evaluate = |values: &[QuadSurd]| {
        values
            .iter()
            .map(|t| {
                let p = UniPoly::from_coeffs(
                    q.poly
                        .coeffs
                        .iter()
                        .map(|c| c.eval_rat(t.a()).ok())
                        .collect::<Option<Vec<_>>>()?,
                )
                .ok()?;
                accepts(q, &p)
            })
            .collect::<Option<Vec<_>>>()
    };
    let open = evaluate(&outer_samples(&cuts)?)?;
    let points = evaluate(&cuts)?;
    param_cells::assemble_intervals(&cuts, &open, &points)
}
