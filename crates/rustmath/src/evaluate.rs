//! Separate execution from conclusions about the expanded mathematics.

use crate::{
    Budget, Checked, Error, Expansion, Expr, Goal, Result, RewriteCheck, Session, bind, latex, op,
};

#[derive(Debug)]
pub struct Evaluation {
    pub expansion: Expansion,
    pub result: Computation,
}

/// Proofs belong to the mathematical leaves. A list has the intersection
/// of its element domains. A symbolic result makes no assertion.
#[derive(Debug)]
pub enum Computation {
    Scalar(Box<RewriteCheck>),
    Predicate(Box<Checked>),
    Signs(Box<Checked>),
    List(Vec<Computation>),
    Symbolic(String),
}

impl Session {
    /// Evaluate a LaTeX program, then try independently checked operations
    /// on the result. A function display never becomes a scalar variable.
    pub fn evaluate(&self, source: &str, b: &mut Budget) -> Result<Evaluation> {
        let expansion = self.expand(source, b)?;
        let result = if expansion.contains_function {
            Computation::Symbolic(latex(&expansion.expression, b)?)
        } else {
            self.compute(&expansion.expression, b)?
        };
        b.check()?;
        Ok(Evaluation { expansion, result })
    }

    fn compute(&self, expr: &Expr, b: &mut Budget) -> Result<Computation> {
        b.work(1)?;
        if let Some((op::LIST, items)) = expr.system_call(expr.root()) {
            b.reserve(items.len().saturating_mul(size_of::<Computation>()))?;
            let mut outputs = Vec::with_capacity(items.len());
            for &item in items {
                outputs.push(self.compute(&expr.at(item)?, b)?);
            }
            return Ok(Computation::List(outputs));
        }
        let inputs = std::slice::from_ref(expr);
        let result = if bind::predicate(expr) {
            self.prove(Goal::Solve, inputs, b)
                .map(|p| Computation::Predicate(Box::new(p)))
        } else {
            match self.normalize(Goal::Strict, expr.clone(), b) {
                Ok(q) => Ok(Computation::Scalar(Box::new(q))),
                Err(Error::Unsupported(_)) => self
                    .prove(Goal::Sign, inputs, b)
                    .map(|p| Computation::Signs(Box::new(p))),
                Err(e) => Err(e),
            }
        };
        match result {
            Err(Error::Unsupported(_)) => Ok(Computation::Symbolic(latex(expr, b)?)),
            other => other,
        }
    }
}
