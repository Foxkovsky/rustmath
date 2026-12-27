use crate::{Budget, Context, Error, Expr, Interpretation, Profile, Result, latex, parse};
use math_kernel::Builder;
use std::sync::Arc;

/// An immutable snapshot. Clone to fork, retain an older value to restore.
#[derive(Debug, Clone)]
pub struct Session {
    pub(crate) context: Context,
    pub(crate) variable: Option<Arc<str>>,
}

impl Default for Session {
    fn default() -> Self {
        Self::new(Interpretation::School, Profile::Interactive)
    }
}

impl Session {
    pub fn new(mode: Interpretation, profile: Profile) -> Self {
        Self {
            context: Context::new(mode, profile),
            variable: None,
        }
    }

    pub fn context(&self) -> &Context {
        &self.context
    }

    pub fn budget(&self) -> Budget {
        Budget::new(self.context.profile().limits())
    }

    pub fn variable(&self) -> Option<&str> {
        self.variable.as_deref()
    }

    pub fn variable_latex(&self, b: &mut Budget) -> Result<Option<String>> {
        self.variable()
            .map(|name| Self::target_latex(name, b))
            .transpose()
    }

    pub fn parse(&self, source: &str, b: &mut Budget) -> Result<Expr> {
        Ok(parse(source, self.context.mode(), b)?.into_expr())
    }

    /// The variable is a single user symbol written in LaTeX.
    /// Without an explicit target, infer the sole free name or default to x.
    pub fn for_variable(&self, name: &str, b: &mut Budget) -> Result<Self> {
        let expr = self.parse(name, b)?;
        let symbol = expr
            .term(expr.root())?
            .as_user()
            .ok_or(Error::Invalid("expected a single free symbol as target"))?;
        if self.context.binding(symbol).is_some() {
            return Err(Error::Invalid("a bound name cannot be a target variable"));
        }
        Ok(Self {
            variable: Some(Arc::from(symbol)),
            ..self.clone()
        })
    }

    pub fn assuming(&self, source: &str, b: &mut Budget) -> Result<Self> {
        let condition = self.interpret(source, b)?;
        self.assuming_expr(condition, b)
    }

    /// Reconstruct a premise of an already expanded proof without
    /// executing definitions or any instruction from the expression.
    pub fn assuming_claim(&self, source: &str, b: &mut Budget) -> Result<Self> {
        self.assuming_expr(self.parse(source, b)?, b)
    }

    pub(crate) fn assuming_expr(&self, condition: Expr, b: &mut Budget) -> Result<Self> {
        if !crate::bind::predicate(&condition) {
            return Err(Error::Invalid("an assumption must be a predicate"));
        }
        let context = self.context.assuming(condition, b)?;
        Ok(Self {
            context,
            ..self.clone()
        })
    }

    pub(crate) fn target(&self, inputs: &[Expr], b: &mut Budget) -> Result<Arc<str>> {
        let mut target = self.variable.clone();
        for expr in inputs.iter().chain(self.context.assumptions()) {
            for name in expr.names(b)? {
                if target.as_ref().is_some_and(|x| *x != name) {
                    return Err(Error::Unsupported(
                        "expected one free variable across inputs and premises",
                    ));
                }
                target = Some(name);
            }
        }
        Ok(target.unwrap_or_else(|| Arc::from("x")))
    }

    pub(crate) fn target_latex(name: &str, b: &mut Budget) -> Result<String> {
        let mut builder = Builder::new()?;
        let root = builder.user(name, b)?;
        Ok(latex(&builder.freeze(root)?, b)?)
    }
}
