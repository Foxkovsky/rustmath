//! Search for a projection with a triangular sequence of definitions.
//! A term needs every operand. A symbol needs just one available definition.
//! Other equations remain in the projected system, even competing definitions.

use crate::{Budget, Error, Expr, Result};
use math_cert::{
    linear::Request,
    real::{
        Op, Term,
        section::{Binding, Projection, Side},
    },
};
use math_kernel::{Builder, Id, op};
use std::collections::{BTreeMap, VecDeque};

pub(super) const EQUALITIES: Error =
    Error::Unsupported("expected equations on an affine space or a rational graph");
pub(super) const NO_GRAPH: Error = Error::Unsupported(
    "no projection with a single free coordinate and verified rational definitions",
);

#[derive(Default)]
struct Column {
    nodes: Vec<usize>,
    defined_by_row: bool,
}

#[derive(Default)]
struct Node {
    users: Vec<usize>,
    targets: Vec<(usize, Binding)>,
    arity: usize,
}

struct Network {
    nodes: Vec<Node>,
    constants: Vec<usize>,
    columns: Vec<Column>,
}

pub(super) fn rows(terms: &[Term]) -> Result<impl ExactSizeIterator<Item = usize> + '_> {
    let ids = match terms.last().ok_or(EQUALITIES)? {
        Term::Apply {
            op: Op::System,
            args,
        } => Some(args.as_slice()),
        _ => None,
    };
    Ok((0..ids.map_or(1, <[u32]>::len))
        .map(move |i| ids.map_or(terms.len() - 1, |v| v[i] as usize)))
}

impl Network {
    fn new(request: &Request, b: &mut Budget) -> Result<Self> {
        let terms = &request.input.terms;
        let n = terms.len();
        let k = request.variables.len();
        b.reserve(n.saturating_mul(176))?;
        b.reserve(k.saturating_mul(144))?;
        let names = request
            .variables
            .iter()
            .enumerate()
            .map(|(i, s)| (s.as_str(), i))
            .collect::<BTreeMap<_, _>>();
        let mut net = Self {
            nodes: std::iter::repeat_with(Node::default).take(n).collect(),
            constants: Vec::new(),
            columns: std::iter::repeat_with(Column::default).take(k).collect(),
        };
        for (i, t) in terms.iter().enumerate() {
            b.work(1)?;
            match t {
                Term::Variable { name } => {
                    let j = names
                        .get(name.as_str())
                        .ok_or(Error::Invalid("undeclared coordinate in section"))?;
                    net.columns[*j].nodes.push(i);
                }
                Term::Apply { args, .. } => {
                    b.work(args.len() as u64)?;
                    b.reserve(args.len().saturating_mul(2 * size_of::<usize>()))?;
                    net.nodes[i].arity = args.len();
                    for j in args {
                        net.nodes[*j as usize].users.push(i);
                    }
                }
                _ => net.constants.push(i),
            }
        }
        net.index_rows(terms, &names, b)?;
        Ok(net)
    }

    fn index_rows(
        &mut self,
        terms: &[Term],
        names: &BTreeMap<&str, usize>,
        b: &mut Budget,
    ) -> Result<()> {
        let rows = rows(terms)?;
        b.reserve(rows.len().saturating_mul(4 * size_of::<(usize, Binding)>()))?;
        for (row, id) in rows.enumerate() {
            b.work(1)?;
            let Term::Apply {
                op: Op::Equal,
                args,
            } = &terms[id]
            else {
                return Err(EQUALITIES);
            };
            let &[l, r] = args.as_slice() else {
                return Err(EQUALITIES);
            };
            for (lhs, rhs, target) in [(l, r, Side::Left), (r, l, Side::Right)] {
                if let Term::Variable { name } = &terms[lhs as usize] {
                    let j = names[name.as_str()];
                    self.nodes[rhs as usize]
                        .targets
                        .push((j, Binding::Explicit { row, target }));
                    self.columns[j].defined_by_row = true;
                }
            }
        }
        Ok(())
    }

    fn plan(
        &self,
        coordinate: usize,
        skip: &mut [bool],
        b: &mut Budget,
    ) -> Result<Option<Projection>> {
        let n = self.nodes.len();
        let k = self.columns.len();
        b.reserve(n.saturating_mul(2 * size_of::<usize>()))?;
        b.reserve(k.saturating_mul(size_of::<Binding>() + 1))?;
        b.work(n as u64)?;
        let mut remaining = self.nodes.iter().map(|p| p.arity).collect::<Vec<_>>();
        let mut queue = VecDeque::with_capacity(n);
        let mut bindings = Vec::with_capacity(k);
        let mut known = vec![false; k];
        known[coordinate] = true;
        queue.extend(self.constants.iter().copied());
        queue.extend(self.columns[coordinate].nodes.iter().copied());
        while let Some(node) = queue.pop_front() {
            let item = &self.nodes[node];
            b.work((1 + item.targets.len() + item.users.len()) as u64)?;
            for (j, definition) in &item.targets {
                let j = *j;
                if !known[j] {
                    known[j] = true;
                    bindings.push(definition.clone());
                    queue.extend(self.columns[j].nodes.iter().copied());
                }
            }
            if bindings.len() + 1 == k {
                return Ok(Some(Projection::Graph {
                    coordinate,
                    bindings,
                }));
            }
            for &j in &item.users {
                remaining[j] -= 1;
                if remaining[j] == 0 {
                    queue.push_back(j);
                }
            }
        }
        // Every coordinate reached from a failed start has a closure
        // contained in the same set. It cannot reach the missing variables.
        b.work(k as u64)?;
        for (blocked, seen) in skip.iter_mut().zip(known) {
            *blocked |= seen;
        }
        Ok(None)
    }
}

pub(super) fn propose(request: &Request, b: &mut Budget) -> Result<Projection> {
    let net = Network::new(request, b)?;
    b.reserve(net.columns.len())?;
    let mut skip = vec![false; net.columns.len()];
    let mut required = net
        .columns
        .iter()
        .enumerate()
        .filter(|(_, col)| !col.defined_by_row);
    if let Some((j, _)) = required.next() {
        if required.next().is_some() {
            return Err(NO_GRAPH);
        }
        return net.plan(j, &mut skip, b)?.ok_or(NO_GRAPH);
    }
    for j in 0..net.columns.len() {
        if skip[j] {
            continue;
        }
        if let Some(found) = net.plan(j, &mut skip, b)? {
            return Ok(found);
        }
    }
    Err(NO_GRAPH)
}

pub(super) fn equation(expr: &Expr, row: usize, target: Side) -> Result<(Id, Id)> {
    let root = expr.root();
    let id = match expr.system_call(root) {
        Some(("System", rows)) => *rows.get(row).ok_or(EQUALITIES)?,
        _ if row == 0 => root,
        _ => return Err(EQUALITIES),
    };
    let Some((op::EQ, [l, r])) = expr.system_call(id) else {
        return Err(EQUALITIES);
    };
    Ok(match target {
        Side::Left => (*l, *r),
        Side::Right => (*r, *l),
    })
}

/// Each right side refers to the same arena. Its imported symbol leaves
/// are IDs of existing expressions, so repeated use does not unroll a DAG.
pub(super) fn instantiate<'a>(
    expr: &'a Expr,
    names: &'a [String],
    bindings: &[Binding],
    arena: &mut Builder,
    symbols: &mut BTreeMap<&'a str, Id>,
    b: &mut Budget,
) -> Result<(Id, Vec<super::cover::Probe>)> {
    let mut probes = Vec::new();
    for (i, binding) in bindings.iter().enumerate() {
        b.work(1)?;
        let (name, value) = match binding {
            Binding::Explicit { row, target } => {
                let (lhs, rhs) = equation(expr, *row, *target)?;
                let name = expr.term(lhs)?.as_user().ok_or(EQUALITIES)?;
                (name, arena.import_with(&expr.at(rhs)?, symbols, b)?)
            }
            Binding::Linear { column, rows } => {
                let name = names[*column].as_str();
                // A turn fixes the former parameter and makes this
                // coordinate free, or constant on a deeper continuation.
                if symbols.contains_key(name) {
                    continue;
                }
                let (value, tests) = super::pivot::eliminate(expr, name, rows, arena, symbols, b)?;
                b.reserve(2 * size_of::<super::cover::Probe>())?;
                probes.push(super::cover::Probe {
                    binding: i,
                    column: *column,
                    tests,
                });
                (name, value)
            }
        };
        symbols.insert(name, value);
    }
    Ok((arena.import_with(expr, symbols, b)?, probes))
}

/// Print explicit definitions in source form. For a joint binding the
/// recomputed quotient is valid only on the separate projection domain.
pub(super) fn describe(
    expr: &Expr,
    bindings: Option<&[Binding]>,
    request: &Request,
    report: &math_cert::real::section::Chart,
    labels: &[String],
    b: &mut Budget,
) -> Result<(super::SectionSpace, String)> {
    let coordinate = &labels[report.coordinate];
    let n = labels.len() - 1;
    b.reserve(n.saturating_mul(size_of::<String>()))?;
    let mut definitions = Vec::with_capacity(n);
    let quotient = |column: usize, b: &mut Budget| -> Result<_> {
        let values = report
            .graph
            .as_ref()
            .ok_or(Error::Invariant("no graph coordinates"))?;
        let x = &request.variables[report.coordinate];
        let value = super::project::graph_value(&values[column], b)?.value_expr(x, b)?;
        Ok((labels[column].clone(), crate::latex(&value, b)?))
    };
    for i in 0..n {
        let (name, rhs) = match bindings.map(|v| &v[i]) {
            Some(Binding::Explicit { row, target }) => {
                let (l, r) = equation(expr, *row, *target)?;
                (
                    crate::latex(&expr.at(l)?, b)?,
                    crate::latex(&expr.at(r)?, b)?,
                )
            }
            Some(Binding::Linear { column, .. }) => quotient(*column, b)?,
            None => quotient(if i >= report.coordinate { i + 1 } else { i }, b)?,
        };
        b.reserve((name.len() + rhs.len() + 3).saturating_mul(3))?;
        definitions.push(format!("{name}={rhs}"));
    }
    let text = match definitions.as_slice() {
        [] => format!("{coordinate}={coordinate}"),
        [row] => row.clone(),
        _ => format!(r"\begin{{cases}}{}\end{{cases}}", definitions.join(r"\\")),
    };
    Ok((super::SectionSpace::Graph { definitions }, text))
}
