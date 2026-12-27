use super::{Data, Error, Id, Namespace, Result, Runtime, Term, Value, op};
use crate::Rational;

impl Value {
    pub(super) fn atom(display: Id) -> Self {
        Self {
            display,
            required: None,
            data: None,
            contains_function: false,
        }
    }

    pub(super) fn scalar(self) -> Result<Id> {
        if self.data.is_some() {
            return Err(Error::Invalid("expected a scalar argument"));
        }
        Ok(self.display)
    }
}

impl Runtime<'_> {
    pub(super) fn store(&mut self, display: Id, data: Data, required: Option<Id>) -> Result<Value> {
        self.b.reserve(128)?;
        let key = self.data.len();
        let contains_function = match &data {
            Data::List(values) => values.iter().any(|v| v.contains_function),
            _ => true,
        };
        self.data.push(data);
        Ok(Value {
            display,
            data: Some(key),
            contains_function,
            required,
        })
    }

    // One expression represents the intersection of several domains.
    // A strict call can discard any argument, including a list or function
    // created by another strict call, without hiding its undefined points.
    pub(super) fn demand(&mut self, args: &[Value]) -> Result<Option<Id>> {
        self.b.work(args.len() as u64)?;
        self.b
            .reserve(args.len().saturating_add(1).saturating_mul(size_of::<Id>()))?;
        let mut deps = Vec::with_capacity(args.len() + 1);
        for id in args.iter().filter_map(|arg| arg.required) {
            if deps.last() != Some(&id) {
                deps.push(id);
            }
        }
        match deps.as_slice() {
            [] => Ok(None),
            [only] => Ok(Some(*only)),
            _ => {
                let one = self.arena.number("1", self.b)?;
                deps.insert(0, one);
                Ok(Some(self.arena.call(op::REQUIRE, &deps, self.b)?))
            }
        }
    }

    pub(super) fn restrict(&mut self, mut value: Value, guard: Option<Id>) -> Result<Value> {
        let Some(test) = guard else { return Ok(value) };
        if value.required == guard || value.display == test {
            return Ok(value);
        }
        value.display = self
            .arena
            .call(op::REQUIRE, &[value.display, test], self.b)?;
        value.required = match value.required {
            None => guard,
            Some(other) if value.data.is_some() => {
                let one = self.arena.number("1", self.b)?;
                Some(self.arena.call(op::REQUIRE, &[one, other, test], self.b)?)
            }
            Some(_) => Some(value.display),
        };
        Ok(value)
    }

    pub(super) fn aggregate(&mut self, name: &str, values: &[Value]) -> Result<Value> {
        let required = self.demand(values)?;
        self.b.reserve(
            values
                .len()
                .saturating_mul(size_of::<Value>() + size_of::<Id>()),
        )?;
        let items: Vec<_> = values.iter().map(|v| v.display).collect();
        let display = self.arena.call(name, &items, self.b)?;
        let data = if name == op::LIST {
            Data::List(values.into())
        } else {
            if values.is_empty() {
                return Err(Error::Invalid("composition needs at least one function"));
            }
            Data::Compose(values.into())
        };
        self.store(display, data, required)
    }

    // A deliberately conservative totality test. It is safe to keep an
    // extra domain obligation for a call that might be partial.
    fn total(&mut self, head: Id, args: &[Value]) -> Result<bool> {
        let Some(name) = self.arena.term(head)?.as_system() else {
            return Ok(false);
        };
        if args.iter().any(|a| a.required.is_some()) {
            return Ok(false);
        }
        match (name, args) {
            (op::ADD | op::SUB | op::MUL, [_, _]) | (op::NEG | op::ABS, [_]) => Ok(true),
            (op::DIV | op::POW, [_, n]) => {
                let Term::Number(text) = self.arena.term(n.display)? else {
                    return Ok(false);
                };
                let literal = Rational::decimal(text, self.b)?;
                Ok(!literal.is_zero() && (name == op::DIV || literal.is_integer()))
            }
            _ => Ok(false),
        }
    }

    pub(super) fn symbolic(&mut self, head: Value, args: &[Value]) -> Result<Value> {
        let head_id = head.scalar()?;
        if !matches!(
            self.arena.term(head_id)?,
            Term::Symbol(..) | Term::Apply { .. }
        ) {
            return Err(Error::Invalid("a number cannot be applied"));
        }
        self.b.reserve(args.len().saturating_mul(size_of::<Id>()))?;
        let operands: Vec<_> = args.iter().map(|x| x.scalar()).collect::<Result<_>>()?;
        let display = self.arena.apply(head_id, &operands, self.b)?;
        let required = (!self.total(head_id, args)?).then_some(display);
        Ok(Value {
            display,
            required,
            data: None,
            contains_function: false,
        })
    }

    pub(super) fn rule(&self, args: &[Id]) -> Result<(Id, Id, Id)> {
        match args {
            [subject, pattern, template] => Ok((*subject, *pattern, *template)),
            [subject, rule] => {
                if let Term::Apply { head, args } = self.arena.term(*rule)?
                    && self.arena.term(*head)?.as_system() == Some("Rule")
                    && let [lhs, rhs] = args.as_ref()
                {
                    return Ok((*subject, *lhs, *rhs));
                }
                Err(Error::Invalid("replace expects a rule"))
            }
            _ => Err(Error::Invalid(
                "replace expects a subject, pattern and template",
            )),
        }
    }

    pub(super) fn replace(&mut self, subject: Value, pattern: Id, template: Id) -> Result<Value> {
        let old = subject.scalar()?;
        let edit = self.arena.replace_all(old, pattern, template, self.b)?;
        self.rewrites = self.rewrites.saturating_add(edit.matches);
        if edit.root == old {
            return Ok(subject);
        }
        let mut result = Value::atom(edit.root);
        if matches!(self.arena.term(edit.root)?, Term::Apply { .. }) {
            result.required = Some(edit.root);
        }
        self.restrict(result, subject.required)
    }

    pub(super) fn simplified(&mut self, operand: Value) -> Result<Value> {
        let expr = self.arena.snapshot(operand.scalar()?, self.b)?;
        let names = expr.names(self.b)?;
        let name = names.first().map_or("x", AsRef::as_ref);
        let fraction = math_algebra::reduce(&expr, name, self.b)?;
        let reduced = fraction.guarded_expr(name, self.b)?;
        let mut out = Value::atom(self.import(&reduced)?);
        if fraction.guards().next().is_some() || !fraction.denominator().is_one() {
            out.required = Some(out.display);
        }
        Ok(out)
    }

    fn scalar(&mut self, id: Id) -> Result<Rational> {
        let expr = self.arena.snapshot(id, self.b)?;
        if !expr.names(self.b)?.is_empty() {
            return Err(Error::Unsupported("a branch condition must be closed"));
        }
        math_algebra::reduce(&expr, "x", self.b)?
            .as_scalar(self.b)?
            .ok_or(Error::Invalid("undefined or non-rational branch operand"))
    }

    pub(super) fn condition(&mut self, condition: Value) -> Result<bool> {
        let Term::Apply { head, args } = self.arena.term(condition.scalar()?)?.clone() else {
            return Err(Error::Invalid("expected a comparison for a branch"));
        };
        let [left, right] = args.as_ref() else {
            return Err(Error::Invalid("expected a binary comparison"));
        };
        let Term::Symbol(Namespace::System, op) = self.arena.term(head)?.clone() else {
            return Err(Error::Invalid("expected a comparison"));
        };
        let a = self.scalar(*left)?;
        let b = self.scalar(*right)?;
        self.b.work((a.bits() + b.bits()) as u64)?;
        Ok(match op.as_ref() {
            op::EQ => a == b,
            op::NE => a != b,
            op::LT => a < b,
            op::LE => a <= b,
            op::GT => a > b,
            op::GE => a >= b,
            _ => return Err(Error::Invalid("expected a comparison")),
        })
    }
}
