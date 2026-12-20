//! Exact inverse reductions for logarithms, exponentials and absolute values.

use std::collections::BTreeMap;

use crate::ast::{Expr, FuncKind, MathConst};
use crate::canon::surd::QuadSurd;
use crate::num::{Int, Rat};

use super::exact_eval::{as_int, constant_expr_value, log_value, valid_exp_base};

const MAX_AFFINE_DEPTH: usize = 64;
const MAX_AFFINE_TERMS: usize = 64;

pub(crate) fn minus_one() -> QuadSurd {
    QuadSurd::from_rat(&Rat::from_i64(-1))
}
pub(super) fn reduction_body(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Pow(base, exponent) => power_reduction_body(base, exponent),
        Expr::Add(items) => super::exact_eval_power::log_sum_reduction(items),
        Expr::Mul(items) => super::exact_eval_root::sqrt_square_product(items)
            .or_else(|| super::power_product::power_product_reduction(items))
            .or_else(|| super::power_product::const_power_cancel(expr)),
        Expr::Func(kind, args) => match kind {
            FuncKind::Ln => ln_reduction(args),
            FuncKind::Log10 => log10_reduction(args),
            FuncKind::Log => log_reduction(args),
            FuncKind::Abs => abs_reduction(args),
            FuncKind::Root => super::exact_eval_root::root_reduction(args),
            FuncKind::Sqrt => super::exact_eval_root::sqrt_reduction(args),
            FuncKind::Mixed => Expr::mixed_to_sum(args),
            FuncKind::Percent => percent_reduction(args),
            FuncKind::Gcd => super::exact_eval_int::gcd_reduction(args),
            FuncKind::Lcm => super::exact_eval_int::lcm_reduction(args),
            FuncKind::Mod => super::exact_eval_int::mod_reduction(args),
            _ => super::exact_eval_trig::origin_reduction(*kind, args),
        },
        _ => None,
    }
}

pub(super) fn power_reduction_body(base: &Expr, exponent: &Expr) -> Option<Expr> {
    if let Some(reduced) = super::exact_eval_power::unit_base_power_reduction(base, exponent)
        .or_else(|| super::exact_eval_root::power_root_or_zero_reduction(base, exponent))
        .or_else(|| super::power_product::nested_power_reduction(base, exponent))
    {
        return Some(reduced);
    }
    if let Some(simplified) = simplify_arg(exponent) {
        return Some(Expr::pow(base.clone(), simplified));
    }
    if let Some(reduced) = exp_log_inverse_reduction(base, exponent) {
        return Some(reduced);
    }
    if let Some(reduced) = super::exact_eval_power::free_log_power_reduction(base, exponent)
        .or_else(|| super::exact_eval_power::scaled_log_power_reduction(base, exponent))
        .or_else(|| super::domain_filter_log_ext::split_shifted_power(base, exponent))
    {
        return Some(reduced);
    }
    if matches!(base, Expr::Const(MathConst::E)) && as_int(exponent).is_some_and(Int::is_zero) {
        return Some(Expr::int(1));
    }
    let power = as_int(exponent).and_then(Int::to_i64)?;
    int_power_reduction(base, power)
}

fn exp_log_inverse_reduction(base: &Expr, exponent: &Expr) -> Option<Expr> {
    if base == &Expr::Const(MathConst::E)
        && let Expr::Func(FuncKind::Ln, args) = exponent
        && let [argument] = args.as_slice()
        && valid_log_reduction_arg(argument)
    {
        return Some(argument.clone());
    }
    if base == &Expr::Const(MathConst::E)
        && let Expr::Add(items) = exponent
        && let Some(Expr::Func(FuncKind::Ln, args)) =
            super::exact_eval_power::log_sum_reduction(items)
        && let [argument] = args.as_slice()
        && valid_log_reduction_arg(argument)
    {
        return Some(argument.clone());
    }
    if matches!(base, Expr::Int(value) if *value == Int::from_u64(10))
        && let Expr::Func(FuncKind::Log10, args) = exponent
        && let [argument] = args.as_slice()
        && valid_log_reduction_arg(argument)
    {
        return Some(argument.clone());
    }
    if let Expr::Func(FuncKind::Log, args) = exponent
        && let [argument, log_base] = args.as_slice()
        && super::exact_eval::valid_exp_base(log_base)
        && valid_log_reduction_arg(argument)
    {
        if log_base == base {
            return Some(argument.clone());
        }
        if let Some((p, q)) = super::exact_eval_power::common_base_exponents(base, log_base) {
            let exp = if q == 1 {
                Expr::int(p)
            } else {
                Expr::rat(p, q)
            };
            return Some(Expr::pow(argument.clone(), exp));
        }
    }
    None
}

fn int_power_reduction(base: &Expr, power: i64) -> Option<Expr> {
    if power == 1 {
        return Some(base.clone());
    }
    if power == 0 && base == &Expr::Const(MathConst::E) {
        return Some(Expr::int(1));
    }
    match base {
        Expr::Func(FuncKind::Abs, args)
            if args.len() == 1 && power > 0 && power % 2 == 0 && !contains_imaginary(&args[0]) =>
        {
            Some(Expr::pow(args[0].clone(), Expr::int(power)))
        }
        Expr::Func(FuncKind::Root, args) if args.len() == 2 => {
            let degree = as_int(&args[0]).and_then(Int::to_i64)?;
            let valid_rad = degree % 2 != 0
                || !args[1].free_symbols().is_empty()
                || is_provably_non_negative_const(&args[1]);
            (degree >= 2 && degree == power && valid_rad).then(|| args[1].clone())
        }
        Expr::Func(FuncKind::Sqrt, args)
            if args.len() == 1
                && power > 0
                && power % 2 == 0
                && (!args[0].free_symbols().is_empty()
                    || is_provably_non_negative_const(&args[0])) =>
        {
            Some(if power == 2 {
                args[0].clone()
            } else {
                Expr::pow(args[0].clone(), Expr::int(power / 2))
            })
        }
        Expr::Mul(items)
            if (2..=8).contains(&power)
                && items
                    .iter()
                    .any(|item| matches!(item, Expr::Func(FuncKind::Sqrt | FuncKind::Root, _))) =>
        {
            Some(Expr::mul(
                items
                    .iter()
                    .map(|item| Expr::pow(item.clone(), Expr::int(power)))
                    .collect(),
            ))
        }
        _ => None,
    }
}

fn valid_log_reduction_arg(arg: &Expr) -> bool {
    !arg.free_symbols().is_empty()
        || super::exact_eval::constant_expr_value(arg)
            .is_some_and(|v| v.sign_real().ok() == Some(core::cmp::Ordering::Greater))
        || super::exact_eval::is_provably_positive_const(arg)
}

fn contains_imaginary(expr: &Expr) -> bool {
    matches!(expr, Expr::Const(MathConst::I)) || expr.any_child(contains_imaginary)
}

fn simplify_arg(argument: &Expr) -> Option<Expr> {
    if let Some(value) = QuadSurd::try_from_expr(argument).ok().flatten()
        && value.b().is_zero()
    {
        let simplified = value.to_expr();
        return (simplified != *argument).then_some(simplified);
    }
    if let Expr::Func(FuncKind::Abs, args) = argument
        && let Some(reduced) = abs_reduction(args)
    {
        return Some(reduced);
    }
    simplify_const_affine(argument)
        .or_else(|| super::power_product::const_power_cancel(argument))
        .filter(|simplified| simplified != argument)
}

fn simplify_const_affine(expr: &Expr) -> Option<Expr> {
    if !expr.free_symbols().is_empty() {
        return None;
    }
    let (constant, terms) = collect_affine(expr, 0)?;
    if terms.is_empty() {
        return Some(rat_to_expr(&constant));
    }
    if constant.is_zero() && terms.len() == 1 {
        let (atom, coeff) = terms.into_iter().next()?;
        if coeff.is_one() {
            return Some(atom);
        }
        return Some(Expr::mul(vec![rat_to_expr(&coeff), atom]));
    }
    None
}

fn collect_affine(expr: &Expr, depth: usize) -> Option<(Rat, BTreeMap<Expr, Rat>)> {
    if depth > MAX_AFFINE_DEPTH {
        return None;
    }
    match expr {
        Expr::Int(v) => Some((Rat::from_int(v.clone()), BTreeMap::new())),
        Expr::Rat(q) => Some((q.clone(), BTreeMap::new())),
        Expr::Add(items) => add_affine(items, depth + 1),
        Expr::Mul(items) => {
            if let Some(folded) = super::power_product::const_power_cancel(expr)
                && let Some(r) = super::exact_eval::as_rat(&folded)
            {
                return Some((r, BTreeMap::new()));
            }
            mul_affine(items, depth + 1)
        }
        _ => {
            if !super::rat_interval::is_finite_real_const(expr, 0) {
                return None;
            }
            let mut terms = BTreeMap::new();
            terms.insert(expr.clone(), Rat::one());
            Some((Rat::zero(), terms))
        }
    }
}

fn add_affine(items: &[Expr], depth: usize) -> Option<(Rat, BTreeMap<Expr, Rat>)> {
    let mut constant = Rat::zero();
    let mut terms: BTreeMap<Expr, Rat> = BTreeMap::new();
    for item in items {
        let (c, map) = collect_affine(item, depth)?;
        constant = constant.checked_add(&c).ok()?;
        for (atom, coeff) in map {
            let next = match terms.remove(&atom) {
                Some(prev) => prev.checked_add(&coeff).ok()?,
                None => coeff,
            };
            if !next.is_zero() {
                terms.insert(atom, next);
            }
            if terms.len() > MAX_AFFINE_TERMS {
                return None;
            }
        }
    }
    Some((constant, terms))
}

fn mul_affine(items: &[Expr], depth: usize) -> Option<(Rat, BTreeMap<Expr, Rat>)> {
    let mut constant = Rat::one();
    let mut terms: BTreeMap<Expr, Rat> = BTreeMap::new();
    for item in items {
        let (c, map) = collect_affine(item, depth)?;
        if terms.is_empty() {
            let scalar = constant;
            constant = scalar.checked_mul(&c).ok()?;
            for (atom, coeff) in map {
                let scaled = scalar.checked_mul(&coeff).ok()?;
                if !scaled.is_zero() {
                    terms.insert(atom, scaled);
                }
                if terms.len() > MAX_AFFINE_TERMS {
                    return None;
                }
            }
        } else if map.is_empty() {
            constant = constant.checked_mul(&c).ok()?;
            for coeff in terms.values_mut() {
                *coeff = coeff.checked_mul(&c).ok()?;
            }
            terms.retain(|_, coeff| !coeff.is_zero());
        } else {
            return None;
        }
    }
    Some((constant, terms))
}

fn rat_to_expr(value: &Rat) -> Expr {
    if value.is_integer() {
        Expr::Int(value.numer())
    } else {
        Expr::Rat(value.clone())
    }
}

fn is_positive_arg(argument: &Expr) -> bool {
    matches!(argument, Expr::Const(MathConst::E))
        || constant_expr_value(argument).and_then(|value| value.sign_real().ok())
            == Some(core::cmp::Ordering::Greater)
}
/// True when the constant expression is provably `>= 0`.
pub(crate) fn is_provably_non_negative_const(expr: &Expr) -> bool {
    is_provably_positive_const(expr)
        || constant_expr_value(expr).is_some_and(|value| value.is_zero())
}

pub(crate) fn is_provably_positive_const(expr: &Expr) -> bool {
    if is_positive_atom(expr) {
        return true;
    }
    if !expr.free_symbols().is_empty() {
        return false;
    }
    if super::domain_filter_log_ext::is_interval_positive(expr) {
        return true;
    }
    let Some((constant, terms)) = collect_affine(expr, 0) else {
        return false;
    };
    if constant.is_negative() {
        return false;
    }
    let all_pos = terms
        .iter()
        .all(|(atom, coeff)| coeff.is_positive() && is_positive_atom(atom));
    all_pos && (constant.is_positive() || !terms.is_empty())
}

fn is_positive_atom(expr: &Expr) -> bool {
    is_positive_arg(expr)
        || match expr {
            Expr::Const(MathConst::Pi) => true,
            Expr::Func(FuncKind::Factorial, args) if args.len() == 1 => {
                as_int(&args[0]).is_some_and(|v| !v.is_negative())
            }
            Expr::Mul(items) if !items.is_empty() => items.iter().all(is_positive_atom),
            Expr::Pow(base, exp) => {
                valid_exp_base(base)
                    && exp.free_symbols().is_empty()
                    && constant_expr_value(exp).is_some()
            }
            _ => false,
        }
}
fn constant_atom(expr: &Expr) -> Option<Expr> {
    expr.free_symbols()
        .is_empty()
        .then(|| Expr::sym(&format!("{expr}")))
}

fn ten() -> QuadSurd {
    QuadSurd::from_rat(&Rat::from_i64(10))
}

fn ln_reduction(args: &[Expr]) -> Option<Expr> {
    let [argument] = args else {
        return None;
    };
    if let Some(simplified) = simplify_arg(argument) {
        return Some(Expr::ln(simplified));
    }
    if argument == &Expr::Const(MathConst::E) {
        return Some(Expr::int(1));
    }
    if let Expr::Pow(base, exponent) = argument
        && base.as_ref() == &Expr::Const(MathConst::E)
    {
        return Some(exponent.as_ref().clone());
    }
    if matches!(argument, Expr::Int(value) if value.is_one()) {
        return Some(Expr::int(0));
    }
    if let Some(value) = constant_expr_value(argument) {
        if value == super::eval::one_surd() {
            return Some(Expr::int(0));
        }
        return (value.sign_real().ok() == Some(core::cmp::Ordering::Greater))
            .then(|| constant_atom(&Expr::ln(argument.clone())))
            .flatten();
    }
    is_positive_arg(argument)
        .then(|| constant_atom(&Expr::ln(argument.clone())))
        .flatten()
}
fn log10_reduction(args: &[Expr]) -> Option<Expr> {
    let [argument] = args else {
        return None;
    };
    if let Some(simplified) = simplify_arg(argument) {
        return Some(Expr::log10(simplified));
    }
    if let Expr::Pow(base, exponent) = argument
        && matches!(base.as_ref(), Expr::Int(value) if *value == Int::from_u64(10))
    {
        return Some(exponent.as_ref().clone());
    }
    if matches!(argument, Expr::Int(value) if value.is_one()) {
        return Some(Expr::int(0));
    }
    if let Some(value) = constant_expr_value(argument)
        && let Some(log) = log_value(&value, &ten())
    {
        return Some(log.to_expr());
    }
    is_positive_arg(argument)
        .then(|| constant_atom(&Expr::log10(argument.clone())))
        .flatten()
}

fn log_reduction(args: &[Expr]) -> Option<Expr> {
    let [argument, base] = args else {
        return None;
    };
    if matches!(base, Expr::Const(MathConst::E)) {
        return Some(Expr::ln(argument.clone()));
    }
    if super::exact_eval::constant_rational(base) == Some(Rat::from_i64(10)) {
        return Some(Expr::log10(argument.clone()));
    }
    if let Some(simplified) = simplify_arg(argument) {
        return Some(Expr::log(simplified, base.clone()));
    }
    if let Some(simplified) = simplify_arg(base) {
        return Some(Expr::log(argument.clone(), simplified));
    }
    if let Some(ratio) = super::exact_eval::log_power_ratio(argument, base) {
        return Some(ratio);
    }
    if !valid_exp_base(base) {
        let base_minus_one = Expr::add(vec![base.clone(), Expr::int(-1)]);
        if matches!(argument, Expr::Int(v) if v.is_one())
            && super::domain_filter_log_ext::is_interval_positive(base)
            && super::domain_filter_log_ext::is_interval_nonzero(&base_minus_one)
        {
            return Some(Expr::int(0));
        }
        return None;
    }
    if let Expr::Pow(power_base, exponent) = argument
        && power_base.as_ref() == base
    {
        return Some(exponent.as_ref().clone());
    }
    if let (Some(argument_value), Some(base_value)) =
        (constant_expr_value(argument), constant_expr_value(base))
        && let Some(log) = log_value(&argument_value, &base_value)
    {
        return Some(log.to_expr());
    }
    is_positive_arg(argument)
        .then(|| constant_atom(&Expr::log(argument.clone(), base.clone())))
        .flatten()
}

fn percent_reduction(args: &[Expr]) -> Option<Expr> {
    let [argument] = args else { return None };
    Some(Expr::mul(vec![
        argument.clone(),
        Expr::pow(Expr::int(100), Expr::int(-1)),
    ]))
}

fn abs_reduction(args: &[Expr]) -> Option<Expr> {
    let [argument] = args else { return None };
    if let Expr::Pow(base, exponent) = argument
        && !contains_imaginary(base)
        && let Some(power) = as_int(exponent)
        && power.is_positive()
        && power.to_i64().is_some_and(|value| value % 2 == 0)
    {
        return Some(argument.clone());
    }
    if let Some(value) = constant_expr_value(argument)
        && let Some(sign) = value.sign_real().ok()
    {
        return if sign == core::cmp::Ordering::Less {
            Some(value.checked_mul(&minus_one()).ok()?.to_expr())
        } else {
            Some(value.to_expr())
        };
    }
    if super::domain_filter_log_ext::is_interval_positive(argument) {
        return Some(argument.clone());
    }
    if super::domain_filter_log_ext::is_interval_negative(argument) {
        return Some(Expr::mul(vec![Expr::int(-1), argument.clone()]));
    }
    None
}
