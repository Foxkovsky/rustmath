//! Syntax of parameter extrema under a pair of equations or a root binding.
//! Every condition is accounted for before any projection is attempted.

use super::{Expr, RelOp, SymbolId, binders::call_args};

pub(crate) struct Target<'a> {
    pub parameter: &'a SymbolId,
    pub objective: &'a Expr,
    pub minimum: bool,
    pub arguments: bool,
}

impl<'a> Target<'a> {
    fn read(e: &'a Expr) -> Option<Self> {
        let Expr::FuncCall {
            name,
            order: 0,
            args,
        } = e
        else {
            return None;
        };
        let [binder, objective] = args.as_slice() else {
            return None;
        };
        let (minimum, arguments) = match name.as_str() {
            "opt_min" => (true, false),
            "opt_max" => (false, false),
            "opt_argmin" => (true, true),
            "opt_argmax" => (false, true),
            _ => return None,
        };
        Some(Self {
            parameter: real(binder)?,
            objective,
            minimum,
            arguments,
        })
    }
}

fn real(e: &Expr) -> Option<&SymbolId> {
    if let Expr::Symbol(x) = e {
        return Some(x);
    }
    let [Expr::Symbol(x), set] = call_args(e, "set_in", 2)? else {
        return None;
    };
    (call_args(set, "set_R", 1) == Some(&[Expr::int(0)][..])).then_some(x)
}

pub(crate) enum Relation<'a> {
    Roots {
        unknown: SymbolId,
        equation: &'a Expr,
    },
    Pair(&'a Expr, &'a Expr),
}

pub(crate) struct Task<'a> {
    pub pair: [SymbolId; 2],
    pub relation: Relation<'a>,
    pub targets: Vec<Target<'a>>,
    pub restrictions: Vec<&'a Expr>,
}

impl<'a> Task<'a> {
    pub fn read(e: &'a Expr) -> Option<Self> {
        let task = if let Some([goal, cond]) = call_args(e, "eval_where", 2) {
            Self::conditional(goal, cond)?
        } else if let Expr::System(rows) = e {
            Self::roots(rows)?
        } else {
            Self::builder(e)?
        };
        let [x, y] = &task.pair;
        let t = task.targets.first()?.parameter;
        if x == y || x == t || y == t || task.targets.iter().any(|g| g.parameter != t) {
            return None;
        }
        let bound = |s: &SymbolId| s == x || s == y || s == t;
        if task
            .targets
            .iter()
            .any(|g| !g.objective.free_symbols().iter().all(bound))
        {
            return None;
        }
        Some(task)
    }

    fn roots(rows: &'a [Expr]) -> Option<Self> {
        let (last, rest) = rows.split_last()?;
        let (first, extra) = rest.split_first()?;
        let Expr::Rel(RelOp::Eq, l, r) = first else {
            return None;
        };
        let [Expr::Symbol(u), Expr::Symbol(v)] = call_args(l, "set_list", 2)? else {
            return None;
        };
        let [var, equation] = call_args(r, "set_builder", 2)? else {
            return None;
        };
        let unknown = real(var)?;
        let target = Target::read(last)?;
        if [u, v, target.parameter].contains(&unknown) {
            return None;
        }
        // The editor can repeat the objective as a standalone row.
        // An arbitrary extra expression or predicate is never a label.
        let restrictions = match extra {
            [row] if row == target.objective => vec![],
            rows => rows.iter().collect(),
        };
        Some(Self {
            pair: [u.clone(), v.clone()],
            relation: Relation::Roots {
                unknown: unknown.clone(),
                equation,
            },
            targets: vec![target],
            restrictions,
        })
    }

    fn conditional(goal: &'a Expr, cond: &'a Expr) -> Option<Self> {
        let targets = if let Some([a, b]) = call_args(goal, "tuple_expr", 2) {
            vec![Target::read(a)?, Target::read(b)?]
        } else {
            vec![Target::read(goal)?]
        };
        let t = targets.first()?.parameter;
        if let Expr::System(rows) = cond {
            return Self::system(rows, targets);
        }
        // The implicit roots of an equation in u are named u_1 and u_2.
        let mut names = cond.free_symbols();
        names.remove(t);
        if names.len() != 1 {
            return None;
        }
        let u = names.first()?;
        let pair = [1, 2].map(|i| SymbolId::new(format!("{u}_{i}")));
        Some(Self {
            pair,
            relation: Relation::Roots {
                unknown: u.clone(),
                equation: cond,
            },
            targets,
            restrictions: vec![],
        })
    }

    fn system(rows: &'a [Expr], targets: Vec<Target<'a>>) -> Option<Self> {
        let t = targets.first()?.parameter;
        let (mut pair, mut restrictions, mut declarations) = (Vec::new(), Vec::new(), Vec::new());
        let mut vars = std::collections::BTreeSet::new();
        for row in rows {
            if matches!(row, Expr::Rel(..)) {
                let mut names = row.free_symbols();
                names.remove(t);
                if names.is_empty() {
                    restrictions.push(row);
                } else {
                    vars.extend(names);
                    pair.push(row);
                }
            } else if call_args(row, "set_in", 2).is_some() {
                declarations.push(real(row)?);
            } else {
                return None;
            }
        }
        let [a, b] = pair.as_slice() else { return None };
        if vars.len() != 2 || declarations.iter().any(|n| *n != t && !vars.contains(*n)) {
            return None;
        }
        Some(Self {
            pair: [vars.pop_first()?, vars.pop_first()?],
            relation: Relation::Pair(a, b),
            targets,
            restrictions,
        })
    }

    fn builder(e: &'a Expr) -> Option<Self> {
        let mut goal = Target::read(e)?;
        let [obj, source] = call_args(goal.objective, "set_builder", 2)? else {
            return None;
        };
        let [Expr::Symbol(x), Expr::System(scope)] = call_args(source, "eval_where", 2)? else {
            return None;
        };
        let [other, Expr::System(eqs)] = scope.as_slice() else {
            return None;
        };
        let y = real(other)?;
        goal.objective = obj;
        let task = Self::system(eqs, vec![goal])?;
        (x != y && task.pair.contains(x) && task.pair.contains(y)).then_some(task)
    }
}
