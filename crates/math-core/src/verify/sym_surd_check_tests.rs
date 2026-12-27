//! Root certificate regressions for sign, multiplicity and overflow.
use super::*;
use crate::ast::FuncKind;

fn x() -> SymbolId {
    SymbolId::new("x")
}
fn sq() -> Expr {
    Expr::pow(Expr::sym("x"), Expr::int(2))
}
fn equals_zero(left: Expr) -> Expr {
    Expr::rel(RelOp::Eq, left, Expr::int(0))
}
fn root(expr: Expr, multiplicity: u8) -> Root {
    Root { expr, multiplicity }
}
fn domain_with(c: crate::ast::Constraint) -> Domain {
    let mut d = Domain::real();
    d.insert(c);
    d
}
fn sqrt(inner: Expr) -> Expr {
    Expr::func(FuncKind::Sqrt, vec![inner])
}
fn x_squared_plus_one() -> Expr {
    equals_zero(Expr::add(vec![sq(), Expr::int(1)]))
}

#[test]
fn rejects_sqrt_of_negative_one_as_root() {
    let roots = [root(sqrt(Expr::int(-1)), 1)];
    assert!(check_roots(&x_squared_plus_one(), &Domain::real(), &x(), &roots).is_some());
}
#[test]
fn rejects_root_set_for_negative_discriminant() {
    let p = Expr::sym("p");
    let domain = domain_with(crate::ast::Constraint::zero(Expr::add(vec![
        Expr::pow(p.clone(), Expr::int(2)),
        Expr::int(1),
    ])));
    let roots = [root(p, 1)];
    assert!(check_roots(&x_squared_plus_one(), &domain, &x(), &roots).is_some());
}

#[test]
fn rejects_unknown_discriminant_sign() {
    let p = Expr::sym("p");
    let problem = equals_zero(Expr::add(vec![
        sq(),
        Expr::mul(vec![Expr::int(-1), p.clone()]),
    ]));
    let roots = [
        root(Expr::mul(vec![Expr::int(-1), sqrt(p.clone())]), 1),
        root(sqrt(p), 1),
    ];
    assert!(check_roots(&problem, &Domain::real(), &x(), &roots).is_some());
}

#[test]
fn accepts_symbolic_roots_with_positive_discriminant() {
    let p = Expr::sym("p");
    let problem = equals_zero(Expr::add(vec![
        sq(),
        Expr::mul(vec![Expr::int(-1), p.clone()]),
    ]));
    let roots = [
        root(Expr::mul(vec![Expr::int(-1), sqrt(p.clone())]), 1),
        root(sqrt(p.clone()), 1),
    ];
    let dom = domain_with(crate::ast::Constraint::positive(p));
    assert!(check_roots(&problem, &dom, &x(), &roots).is_none());
}

#[test]
fn accepts_zero_discriminant_double_root() {
    let roots = [root(Expr::int(0), 2)];
    assert!(check_roots(&equals_zero(sq()), &Domain::real(), &x(), &roots).is_none());
}

#[test]
fn discriminant_reports_overflow_instead_of_zero() {
    let base = Expr::pow(Expr::sym("x"), Expr::int(3_000_000_000));
    let b = MultiPoly::from_expr(&base).ok().flatten().unwrap();
    assert!(discriminant(&MultiPoly::one(), &b, &MultiPoly::zero()).is_err());
}
