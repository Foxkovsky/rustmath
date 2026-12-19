//! Compare product-rule terms without multiplying all their denominators together.
use crate::ast::Expr;

pub(super) fn equivalent(a: &Expr, b: &Expr) -> bool {
    let (Some(left), Some(mut right)) = (terms(a), terms(b)) else {
        return false;
    };
    if left.len() != right.len() {
        return false;
    }
    for term in left {
        let Some(i) = right
            .iter()
            .position(|v| &term == v || super::trig_equiv::equivalent(&term, v))
        else {
            return false;
        };
        right.swap_remove(i);
    }
    true
}

pub(super) fn fold_integers(factors: &mut Vec<Expr>) {
    let Some(c) = factors
        .iter()
        .filter_map(|f| match f {
            Expr::Int(n) => Some(n.to_i64()),
            _ => None,
        })
        .try_fold(1i64, |a, b| a.checked_mul(b?))
    else {
        return;
    };
    factors.retain(|f| !matches!(f, Expr::Int(_)));
    if c != 1 || factors.is_empty() {
        factors.push(Expr::int(c));
    }
    factors.sort();
}

fn terms(expr: &Expr) -> Option<Vec<Expr>> {
    let Expr::Add(items) = expr else { return None };
    let mut terms = Vec::new();
    for item in items {
        if let Expr::Mul(factors) = item
            && let Some((i, Expr::Add(sum))) = factors
                .iter()
                .enumerate()
                .find(|(_, f)| matches!(f, Expr::Add(_)))
        {
            if terms.len() + sum.len() > 6 || sum.is_empty() {
                return None;
            }
            for value in sum {
                let mut product = factors.clone();
                product[i] = value.clone();
                terms.push(Expr::mul(product));
            }
        } else {
            terms.push(item.clone());
        }
        if terms.len() > 6 {
            return None;
        }
    }
    Some(terms)
}
