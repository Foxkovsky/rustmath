//! Elementary substitution forms with the original denominators intact.
use crate::ast::{Expr as E, FuncKind as F, MathConst as C};
pub(crate) fn i(k: i64) -> E {
    E::int(k)
}

pub(crate) fn add(a: E, b: E) -> E {
    E::add(vec![a, b])
}
pub(crate) fn mul(a: E, b: E) -> E {
    E::mul(vec![a, b])
}
pub(crate) fn pow(a: E, k: i64) -> E {
    E::pow(a, i(k))
}
pub(crate) fn div(a: E, b: E) -> E {
    mul(a, pow(b, -1))
}
pub(crate) fn sqrt(a: E) -> E {
    E::func(F::Sqrt, vec![a])
}
pub(crate) fn exp(a: E) -> E {
    E::pow(E::Const(C::E), a)
}
pub(crate) fn tan(a: E) -> E {
    E::func(F::Tan, vec![a])
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Form {
    Cubic,
    Reciprocal,
    Log,
    Trig,
    Secant,
    Shift,
    Algebraic,
}
use Form::*;
pub(crate) const FORMS: [Form; 7] = [Cubic, Reciprocal, Log, Trig, Secant, Shift, Algebraic];

impl Form {
    pub(crate) fn body(self, x: E) -> E {
        let x2 = pow(x.clone(), 2);
        let shift = add(x.clone(), i(3));
        match self {
            Cubic => div(x2, add(i(1), pow(x, 6))),
            Reciprocal => div(exp(div(i(1), x2)), pow(x, 3)),
            Log => div(i(1), sqrt(add(exp(x), i(1)))),
            Trig => div(i(1), add(i(1), mul(i(2), pow(E::func(F::Sin, vec![x]), 2)))),
            Secant => div(i(1), mul(x, sqrt(add(x2, mul(i(-1), i(1)))))),
            Shift => div(i(1), add(sqrt(shift.clone()), sqrt(pow(shift, 3)))),
            Algebraic => div(i(1), sqrt(pow(add(i(1), x2), 3))),
        }
    }
    pub(crate) fn inner(self, x: E) -> E {
        match self {
            Cubic => pow(x, 3),
            Reciprocal => pow(x, -2),
            Log => {
                let u = sqrt(add(exp(x), i(1)));
                div(add(u.clone(), i(-1)), add(u, i(1)))
            }
            Trig => mul(sqrt(i(3)), tan(x)),
            Secant => sqrt(add(pow(x, 2), i(-1))),
            Shift => sqrt(add(x, i(3))),
            Algebraic => div(x.clone(), sqrt(add(i(1), pow(x, 2)))),
        }
    }
    pub(crate) fn scale(self, v: E) -> E {
        match self {
            Cubic => div(v, i(3)),
            Reciprocal => div(mul(i(-1), v), i(2)),
            Trig => div(v, sqrt(i(3))),
            Shift => mul(i(2), v),
            _ => v,
        }
    }
    pub(crate) fn primitive(self, x: E) -> E {
        let u = self.inner(x);
        self.scale(match self {
            Reciprocal => exp(u),
            Log => E::ln(u),
            Algebraic => u,
            _ => E::func(F::Atan, vec![u]),
        })
    }
}
