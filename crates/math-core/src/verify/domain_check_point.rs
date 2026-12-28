//! Decide membership at an algebraic point without treating unknown as false.
use super::{
    BTreeSet, BaseSet, Constraint, Domain, Expr, FuncKind, MathConst, Ordering, QuadSurd,
    collect_required, covers, exact_eval, known_positive, substitute_expr, surd_sign,
};
/// Returns the first scope or derived guard violated at `point`.
pub(crate) fn violated_constraint(
    domain: &Domain,
    problem: &Expr,
    var: &crate::ast::SymbolId,
    point: &QuadSurd,
) -> Option<Constraint> {
    let mut required = BTreeSet::new();
    collect_required(problem, domain.base_set, &mut required);
    for constraint in domain.constraints.iter().chain(required.iter()) {
        let symbols = constraint.expr().free_symbols();
        if !symbols.is_empty() && !symbols.contains(var) {
            if required.contains(constraint) && !covers(domain, constraint) {
                return Some(constraint.clone());
            }
            continue;
        }
        if constraint_holds(constraint, var, point) != Some(true) {
            return Some(constraint.clone());
        }
    }
    None
}
/// Three-valued domain membership at `point`:
/// `Some(true)` iff all constraints are provably satisfied,
/// `Some(false)` iff at least one constraint is provably violated,
/// `None` if an unevaluable constraint prevents a definite decision.
pub(in crate::verify) fn domain_holds_at(
    domain: &Domain,
    problem: &Expr,
    var: &crate::ast::SymbolId,
    point: &QuadSurd,
) -> Option<bool> {
    let mut required = BTreeSet::new();
    collect_required(problem, domain.base_set, &mut required);
    let mut saw_unknown = false;
    for constraint in domain.constraints.iter().chain(required.iter()) {
        let symbols = constraint.expr().free_symbols();
        if !symbols.is_empty() && !symbols.contains(var) {
            if required.contains(constraint) && !covers(domain, constraint) {
                return Some(false);
            }
            continue;
        }
        match constraint_holds(constraint, var, point) {
            Some(true) => {}
            Some(false) => return Some(false),
            None => saw_unknown = true,
        }
    }
    (!saw_unknown).then_some(true)
}
pub(in crate::verify) fn constraint_holds(
    constraint: &Constraint,
    var: &crate::ast::SymbolId,
    point: &QuadSurd,
) -> Option<bool> {
    let expr = constraint.expr();
    if let Expr::Func(FuncKind::Sqrt, args) = expr
        && let [arg] = args.as_slice()
    {
        let inner = match constraint {
            Constraint::NonNegative(_) => Constraint::NonNegative(arg.clone()),
            Constraint::Positive(_) | Constraint::NonZero(_) => Constraint::Positive(arg.clone()),
            Constraint::Zero(_) => Constraint::Zero(arg.clone()),
            Constraint::Negative(_) => return Some(false),
        };
        return constraint_holds(&inner, var, point);
    }
    let sign = if let Some(value) = exact_eval::eval_at_point(expr, var, point) {
        surd_sign(&value)?
    } else if matches!(expr, Expr::Add(_))
        && let Some(s) = crate::verify::ineq_shapes_rad::sign_at(expr, &Expr::int(0), var, point)
    {
        // A nested radical need not fit in the field of the sample. Its sign
        // can still be certified without taking the square root.
        s
    } else if let Expr::Pow(base, exp) = expr
        && pow_positive_at(base, exp, var, point)
    {
        Ordering::Greater
    } else if let Some(s) =
        crate::verify::exact_log_sum_sign(&substitute_expr(expr, var, &point.to_expr()))
    {
        s
    } else if crate::verify::exp_subst_eval::const_exp_product_positive(&substitute_expr(
        expr,
        var,
        &point.to_expr(),
    )) {
        Ordering::Greater
    } else {
        return None;
    };
    Some(constraint.accepts(sign))
}
fn pow_positive_at(base: &Expr, exp: &Expr, var: &crate::ast::SymbolId, point: &QuadSurd) -> bool {
    let base_pos = known_positive(base)
        || exact_eval::eval_at_point(base, var, point)
            .and_then(|v| surd_sign(&v))
            .is_some_and(|s| s == Ordering::Greater);
    if !base_pos || matches!(exp, Expr::Const(MathConst::I | MathConst::Infinity)) {
        return false;
    }
    if exact_eval::eval_at_point(exp, var, point).is_some() {
        return true;
    }
    let mut req = BTreeSet::new();
    collect_required(exp, BaseSet::Real, &mut req);
    !req.is_empty()
        && req
            .iter()
            .all(|c| constraint_holds(c, var, point) == Some(true))
}
