//! Explicit continuations keep the host call stack independent of program
//! recursion. Operands are strict except for binders and conditional arms.

use super::{
    BTreeMap, Data, Error, Expansion, Expr, Id, Name, Namespace, Result, Runtime, Scope, Term,
    Value, op,
};
use crate::Session;

enum Action {
    Visit(Id, Scope),
    Save(Id, Scope),
    Call(usize),
    Invoke(Value, Vec<Value>),
    Pipe(Value),
    Restrict(Id),
    List(usize),
    Branch(Scope, Id, Id),
    Replace(Id, Id),
    Derive(Scope, Name, Name),
    Let(Scope, Name, Id),
}

#[derive(Default)]
struct Stack {
    depth: usize,
    todo: Vec<(usize, Action)>,
    results: Vec<Value>,
}

impl Stack {
    fn push(&mut self, action: Action) {
        self.todo.push((self.depth, action));
    }
    fn child(&mut self, action: Action) {
        self.todo.push((self.depth.saturating_add(1), action));
    }
    fn visit(&mut self, id: Id, scope: Scope) {
        self.child(Action::Visit(id, scope));
    }
    fn restrict(&mut self, guard: Option<Id>) {
        if let Some(test) = guard {
            self.push(Action::Restrict(test));
        }
    }
    fn pop(&mut self) -> Result<Value> {
        self.results
            .pop()
            .ok_or(Error::Invariant("value stack underflow"))
    }
    fn take(&mut self, n: usize) -> Result<Vec<Value>> {
        let start = self
            .results
            .len()
            .checked_sub(n)
            .ok_or(Error::Invariant("missing operands"))?;
        Ok(self.results.split_off(start))
    }
}

impl Runtime<'_> {
    pub(super) fn run(mut self, original: Expr) -> Result<Expansion> {
        let root = self.import(&original)?;
        let mut stack = Stack::default();
        stack.visit(root, 0);
        while let Some((depth, action)) = stack.todo.pop() {
            self.b.work(1)?;
            self.b.depth(depth)?;
            stack.depth = depth;
            self.step(action, &mut stack)?;
        }
        let value = stack.pop()?;
        if !stack.results.is_empty() {
            return Err(Error::Invariant("program returned multiple results"));
        }
        let bindings = self
            .used
            .into_iter()
            .map(|name| Session::target_latex(&name, self.b))
            .collect::<Result<_>>()?;
        self.b.check()?;
        Ok(Expansion {
            original,
            expression: self.arena.freeze(value.display)?,
            contains_function: value.contains_function,
            rewrites: self.rewrites,
            bindings,
        })
    }

    fn step(&mut self, action: Action, stack: &mut Stack) -> Result<()> {
        match action {
            Action::Visit(id, scope) => return self.visit(id, scope, stack),
            Action::Save(id, scope) => {
                let value = stack
                    .results
                    .last()
                    .ok_or(Error::Invariant("missing evaluation result"))?;
                self.cache.insert((id, scope), *value);
            }
            Action::Call(n) => {
                let args = stack.take(n)?;
                let head = stack.pop()?;
                return self.invoke(head, args, stack);
            }
            Action::Invoke(head, args) => return self.invoke(head, args, stack),
            Action::Pipe(function) => {
                let value = stack.pop()?;
                return self.invoke(function, vec![value], stack);
            }
            Action::Restrict(test) => {
                let value = stack.pop()?;
                stack.results.push(self.restrict(value, Some(test))?);
            }
            Action::List(n) => {
                let values = stack.take(n)?;
                stack.results.push(self.aggregate(op::LIST, &values)?);
            }
            Action::Branch(scope, yes, no) => {
                let selected = if self.condition(stack.pop()?)? {
                    yes
                } else {
                    no
                };
                stack.visit(selected, scope);
            }
            Action::Replace(pattern, template) => {
                let subject = stack.pop()?;
                let result = self.replace(subject, pattern, template)?;
                stack.results.push(result);
            }
            Action::Derive(scope, target, formal) => {
                let input = self.arena.snapshot(stack.pop()?.scalar()?, self.b)?;
                let f = math_algebra::reduce(&input, &formal, self.b)?;
                let derivative = f.derivative(self.b)?.guarded_expr(&target, self.b)?;
                stack.visit(self.import(&derivative)?, scope);
            }
            Action::Let(scope, name, body) => {
                let value = stack.pop()?;
                stack.restrict(value.required);
                stack.visit(body, self.bind(scope, name, value)?);
            }
        }
        Ok(())
    }

    fn closure(&mut self, id: Id, param: Id, body: Id, scope: Scope) -> Result<Value> {
        let parameter = self.name(param)?;
        let display = self.quote(id, scope)?;
        self.store(
            display,
            Data::Closure {
                parameter,
                body,
                scope,
            },
            None,
        )
    }

    fn visit(&mut self, id: Id, scope: Scope, stack: &mut Stack) -> Result<()> {
        if let Some(value) = self.cache.get(&(id, scope)) {
            stack.results.push(*value);
            return Ok(());
        }
        self.b.reserve(512)?;
        stack.push(Action::Save(id, scope));
        match self.arena.term(id)?.clone() {
            Term::Symbol(Namespace::User, name) => self.resolve(id, name, scope, stack)?,
            Term::Apply { head, args } => {
                self.b.work(args.len() as u64)?;
                self.b.reserve(args.len().saturating_mul(288))?;
                match (self.arena.term(head)?.as_system(), args.as_ref()) {
                    (Some(op::REPLACE), operands) => {
                        let (subject, pattern, template) = self.rule(operands)?;
                        stack.push(Action::Replace(pattern, template));
                        stack.visit(subject, scope);
                    }
                    (Some(op::PATTERN | "Rule"), _) => {
                        return Err(Error::Invalid("pattern syntax requires replace"));
                    }
                    (Some("Differentiate"), [expr, param]) => {
                        let target = self.name(*param)?;
                        // No LaTeX input can spell this internal name. The
                        // formal is eliminated before offering the result.
                        let formal: Name = format!("@diff{}", self.frames.len()).into();
                        let symbol = self.arena.user(&formal, self.b)?;
                        let local = self.bind(scope, target.clone(), Value::atom(symbol))?;
                        stack.push(Action::Derive(scope, target, formal));
                        stack.visit(*expr, local);
                    }
                    (Some(op::LAMBDA), [param, body]) => {
                        stack.results.push(self.closure(id, *param, *body, scope)?);
                    }
                    (Some(op::LET), [param, value, body]) => {
                        stack.push(Action::Let(scope, self.name(*param)?, *body));
                        stack.visit(*value, scope);
                    }
                    (Some("If"), [test, yes, no]) => {
                        stack.push(Action::Branch(scope, *yes, *no));
                        stack.visit(*test, scope);
                    }
                    (Some(op::LAMBDA | op::LET | "If" | "Differentiate"), _) => {
                        return Err(Error::Invalid(
                            "incorrect number of binder or branch arguments",
                        ));
                    }
                    _ => {
                        stack.push(Action::Call(args.len()));
                        for &arg in args.iter().rev() {
                            stack.visit(arg, scope);
                        }
                        stack.visit(head, scope);
                    }
                }
            }
            _ => stack.results.push(Value::atom(id)),
        }
        Ok(())
    }

    fn resolve(&mut self, id: Id, name: Name, scope: Scope, stack: &mut Stack) -> Result<()> {
        let frame = &self.frames[scope];
        if let Some(value) = frame.locals.get(&name) {
            stack.results.push(*value);
        } else if let Some(def) = frame.globals.binding(&name) {
            if def.parameters().is_empty() {
                self.enter(name, scope, &[], stack)?;
            } else {
                stack
                    .results
                    .push(self.store(id, Data::Named(name, scope), None)?);
            }
        } else {
            stack.results.push(Value::atom(id));
        }
        Ok(())
    }

    fn enter(&mut self, name: Name, scope: Scope, args: &[Value], stack: &mut Stack) -> Result<()> {
        let dynamic = &self.frames[scope].globals;
        let def = dynamic
            .binding(&name)
            .ok_or(Error::Invariant("definition disappeared"))?;
        if def.parameters().len() != args.len() {
            return Err(Error::Invalid("function arity mismatch"));
        }
        self.b.work(args.len() as u64)?;
        self.b.reserve(args.len().saturating_mul(224))?;
        let locals = def
            .parameters()
            .iter()
            .cloned()
            .zip(args.iter().copied())
            .collect::<BTreeMap<_, _>>();
        let globals = def.globals(dynamic).clone();
        let body = def.body().clone();
        self.used.insert(name);
        let id = self.import(&body)?;
        stack.visit(id, self.frame(globals, locals)?);
        Ok(())
    }

    fn invoke(&mut self, head: Value, args: Vec<Value>, stack: &mut Stack) -> Result<()> {
        let Some(key) = head.data else {
            return self.builtin(head, &args, stack);
        };
        stack.restrict(head.required);
        stack.restrict(self.demand(&args)?);
        match self.data[key].clone() {
            Data::Named(name, scope) => self.enter(name, scope, &args, stack)?,
            Data::Closure {
                parameter,
                body,
                scope,
            } => {
                let [value] = args.as_slice() else {
                    return Err(Error::Invalid("lambda needs one argument"));
                };
                stack.visit(body, self.bind(scope, parameter, *value)?);
            }
            Data::Compose(parts) => {
                self.b.reserve(parts.len().saturating_mul(224))?;
                let (last, rest) = parts
                    .split_last()
                    .ok_or(Error::Invariant("empty composition"))?;
                for &f in rest {
                    stack.child(Action::Pipe(f));
                }
                stack.child(Action::Invoke(*last, args));
            }
            Data::List(_) => return Err(Error::Invalid("a list cannot be applied")),
        }
        Ok(())
    }

    fn builtin(&mut self, head: Value, args: &[Value], stack: &mut Stack) -> Result<()> {
        match (self.arena.term(head.display)?.as_system(), args) {
            (Some("Simplify"), [operand]) => stack.results.push(self.simplified(*operand)?),
            (Some("Simplify"), _) => {
                return Err(Error::Invalid("simplify expects a single argument"));
            }
            (Some(op::LIST), _) => stack.results.push(self.aggregate(op::LIST, args)?),
            (Some("Compose"), _) => stack.results.push(self.aggregate("Compose", args)?),
            (Some(op::MAP), [function, list]) => {
                let Some(Data::List(elements)) = list.data.map(|i| &self.data[i]) else {
                    return Err(Error::Invalid("map expects a list"));
                };
                self.b.reserve(elements.len().saturating_mul(448))?;
                stack.restrict(function.required);
                stack.restrict(list.required);
                stack.push(Action::List(elements.len()));
                for &item in elements.iter().rev() {
                    stack.child(Action::Invoke(*function, vec![item]));
                }
            }
            (Some(op::MAP), _) => return Err(Error::Invalid("map expects a function and a list")),
            _ => stack.results.push(self.symbolic(head, args)?),
        }
        Ok(())
    }
}
