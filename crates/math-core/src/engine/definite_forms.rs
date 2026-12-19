//! Evaluate elementary primitives at exact algebraic or special-angle endpoints.
use super::super::{kernels::KernelOutcome, m4_complex_steps::assemble, m4_ode_support::kernel};
use crate::ast::ftc_forms::*;
use crate::ast::{Answer, Expr as E, FuncKind as F, MathConst as C, Obligation, SymbolId};
use crate::canon::{canon, surd::QuadSurd};
use Form::*;

fn point(form: Form, x: &E) -> Option<E> {
    let u = match (form, x) {
        (Log, E::Func(F::Ln, args)) if args.len() == 1 => {
            let t = sqrt(add(args[0].clone(), i(1)));
            div(add(t.clone(), i(-1)), add(t, i(1)))
        }
        _ => form.inner(x.clone()),
    };
    let u = canon(&u).ok()?;
    if matches!(form, Log | Reciprocal | Algebraic) {
        return Some(u);
    }
    for (a, b) in [(0, 1), (1, 6), (1, 4), (1, 3)] {
        let angle = canon(&div(mul(i(a), E::Const(C::Pi)), i(b))).ok()?;
        if canon(&tan(angle.clone())).ok()? == u {
            return Some(angle);
        }
    }
    None
}
pub(super) fn solve(body: &E, var: &SymbolId, lo: &E, hi: &E) -> Option<KernelOutcome> {
    let x = E::Symbol(var.clone());
    let form = FORMS
        .into_iter()
        .find(|f| canon(&f.body(x.clone())).as_ref() == Ok(body))?;
    if form == Reciprocal {
        let sign = |p| QuadSurd::try_from_expr(p).ok()??.sign_real().ok();
        if sign(lo)? != sign(hi)? || sign(lo)?.is_eq() {
            return None;
        }
    }
    let a = point(form, lo)?;
    let b = point(form, hi)?;
    let diff = |a, b| add(b, mul(i(-1), a));
    let result = match form {
        Log => E::ln(div(b.clone(), a.clone())),
        Reciprocal => div(diff(exp(b.clone()), exp(a.clone())), i(2)),
        _ => form.scale(diff(a.clone(), b.clone())),
    };
    let value = canon(&result).ok()?;
    let primitive = form.primitive(x);
    let bar = E::eval_bar(primitive.clone(), Some(var.clone()), lo.clone(), hi.clone());
    let first = kernel("integrate_ftc_bar", bar, Obligation::FtcEvalBar);
    let mut last = kernel(
        "integrate_definite",
        value.clone(),
        Obligation::DefiniteIntegralCheck,
    );
    last.args = vec![primitive, a, b];
    assemble(vec![first, last], Some(Answer::Expr(value)))
}
