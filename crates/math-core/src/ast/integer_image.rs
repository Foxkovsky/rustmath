//! Syntax of the sum of distinct integers in the image of a closed interval.
use super::{Expr, SymbolId, binders::call_args};

pub(crate) struct Image<'a> {
    pub(crate) body: &'a Expr,
    pub(crate) var: &'a SymbolId,
    pub(crate) lo: &'a Expr,
    pub(crate) hi: &'a Expr,
    pub(crate) target: &'a SymbolId,
}

pub(crate) fn intersection<'a>(cond: &'a Expr, target: &SymbolId) -> Option<(&'a Expr, &'a Expr)> {
    let [Expr::Symbol(y), set] = call_args(cond, "set_in", 2)? else {
        return None;
    };
    let [l, r] = call_args(set, "set_inter", 2)? else {
        return None;
    };
    (y == target).then_some((l, r))
}

fn integers_in(e: &Expr) -> Option<(&SymbolId, &Expr)> {
    let [cond, Expr::Symbol(y)] = call_args(e, "sum_cond", 2)? else {
        return None;
    };
    let (a, b) = intersection(cond, y)?;
    let is_z = |v: &Expr| call_args(v, "set_Z", 1) == Some(&[Expr::int(0)][..]);
    if is_z(a) {
        Some((y, b))
    } else if is_z(b) {
        Some((y, a))
    } else {
        None
    }
}

fn interval(e: &Expr) -> Option<(&Expr, &Expr)> {
    let [lo, hi] = call_args(e, "interval_cc", 2)? else {
        return None;
    };
    Some((lo, hi))
}
impl<'a> Image<'a> {
    pub(crate) fn read(e: &'a Expr) -> Option<Self> {
        let (target, builder) = integers_in(e)?;
        let [body, domain] = call_args(builder, "set_builder", 2)? else {
            return None;
        };
        let [Expr::Symbol(var), segment] = call_args(domain, "set_in", 2)? else {
            return None;
        };
        let (lo, hi) = interval(segment)?;
        Some(Self {
            body,
            var,
            lo,
            hi,
            target,
        })
    }
    pub(crate) fn interval_sum(&self, lo: Expr, hi: Expr) -> Expr {
        let call = |name: &str, args: Vec<Expr>| Expr::func_call(SymbolId::new(name), 0, args);
        let y = Expr::Symbol(self.target.clone());
        let segment = call("interval_cc", vec![lo, hi]);
        let integers = call("set_Z", vec![Expr::int(0)]);
        let values = call("set_inter", vec![integers, segment]);
        let cond = call("set_in", vec![y.clone(), values]);
        call("sum_cond", vec![cond, y])
    }
    pub(crate) fn bounds<'b>(&self, reduced: &'b Expr) -> Option<(&'b Expr, &'b Expr)> {
        let (target, segment) = integers_in(reduced)?;
        (target == self.target).then_some(())?;
        interval(segment)
    }
}

pub(crate) fn progression(
    first: &crate::num::Int,
    last: &crate::num::Int,
    n: &crate::num::Int,
) -> Expr {
    Expr::mul(vec![
        Expr::add(vec![Expr::Int(first.clone()), Expr::Int(last.clone())]),
        Expr::Int(n.clone()),
        Expr::rat(1, 2),
    ])
}
