//! Render a lexical closure without evaluating its body. Binder names in
//! the displayed term must not capture free names of the arguments.

use super::{Error, Id, Namespace, Result, Runtime, Scope, Term, Value, op};
use std::collections::HashMap;

type Key = (Id, Scope);

enum Task {
    Visit(Key),
    Build(Key, Key, Vec<Key>),
}

impl Runtime<'_> {
    fn fresh(&mut self, scope: Scope, parameter: Id) -> Result<(Scope, Id)> {
        let name = self.name(parameter)?;
        loop {
            self.serial = self.serial.saturating_add(1);
            self.b.work(1)?;
            self.b.reserve(128)?;
            let fresh = format!("v_{}", self.serial);
            if self.names.insert(fresh.as_str().into()) {
                let variable = self.arena.user(&fresh, self.b)?;
                return Ok((self.bind(scope, name, Value::atom(variable))?, variable));
            }
        }
    }

    pub(super) fn quote(&mut self, root: Id, scope: Scope) -> Result<Id> {
        if self.frames[scope].locals.is_empty() {
            return Ok(root);
        }
        let mut todo = vec![Task::Visit((root, scope))];
        let mut done = HashMap::new();
        while let Some(task) = todo.pop() {
            self.b.work(1)?;
            match task {
                Task::Build(key, head, args) => {
                    let ids: Vec<_> = args.iter().map(|arg| done[arg]).collect();
                    let id = self.arena.apply(done[&head], &ids, self.b)?;
                    done.insert(key, id);
                }
                Task::Visit(key) => self.quote_part(key, &mut todo, &mut done)?,
            }
        }
        done.get(&(root, scope))
            .copied()
            .ok_or(Error::Invariant("closure has no display term"))
    }

    fn quote_part(
        &mut self,
        key: Key,
        todo: &mut Vec<Task>,
        done: &mut HashMap<Key, Id>,
    ) -> Result<()> {
        if done.contains_key(&key) {
            return Ok(());
        }
        let (id, scope) = key;
        self.b.reserve(256)?;
        match self.arena.term(id)?.clone() {
            Term::Apply { head, args } => {
                self.b.reserve(args.len().saturating_mul(256))?;
                let mut keys: Vec<_> = args.iter().map(|&a| (a, scope)).collect();
                match (self.arena.term(head)?.as_system(), args.as_ref()) {
                    (Some(op::LAMBDA), [param, _]) | (Some(op::LET), [param, _, _]) => {
                        let (child, fresh) = self.fresh(scope, *param)?;
                        keys[0] = (fresh, child);
                        keys[args.len() - 1].1 = child;
                    }
                    _ => {}
                }
                todo.push(Task::Build(key, (head, scope), keys.clone()));
                todo.push(Task::Visit((head, scope)));
                todo.extend(keys.into_iter().map(Task::Visit));
            }
            Term::Symbol(Namespace::User, name) => {
                let replacement = self.frames[scope].locals.get(&name);
                done.insert(key, replacement.map_or(id, |v| v.display));
            }
            _ => {
                done.insert(key, id);
            }
        }
        Ok(())
    }
}
