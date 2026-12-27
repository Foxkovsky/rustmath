//! Proof graphs with backward edges, branch-local contexts and independent
//! endpoint checks. Rebuild the graph and its evidence on every request.

use crate::{
    Budget, Checked, Error, Expr, Goal, Reason, Result, Session, Status, StepCheck,
    bind::predicate,
    compose::{call, fold},
};
use math_kernel::op;
use serde::{Deserialize, Serialize};

/// The input is node zero. Each link produces the next one-based node.
/// Siblings are cases. Each must have an explicit guard.
#[derive(Clone, Debug, Eq, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Chain {
    pub start: String,
    pub steps: Vec<Link>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub answer: Option<String>,
    /// Defaults to equality of solution sets for predicates and strict
    /// equality for partial functions.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub goal: Option<Goal>,
}

#[derive(Clone, Debug, Eq, PartialEq, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Link {
    Step {
        from: usize,
        to: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        goal: Option<Goal>,
        #[serde(skip_serializing_if = "Option::is_none")]
        when: Option<String>,
        #[serde(skip_serializing_if = "Option::is_none")]
        reason: Option<Reason>,
    },
    /// Discard spurious candidates after a forward implication.
    Filter { from: usize, to: String },
    /// Discharge a guarded case by proving it has no solutions.
    Exclude { from: usize, when: String },
}

impl Link {
    pub fn from(&self) -> usize {
        match self {
            Self::Step { from, .. } | Self::Filter { from, .. } | Self::Exclude { from, .. } => {
                *from
            }
        }
    }

    fn guard(&self) -> Option<&str> {
        match self {
            Self::Step { when, .. } => when.as_deref(),
            Self::Exclude { when, .. } => Some(when),
            Self::Filter { .. } => None,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LinkCheck {
    Step(Box<StepCheck>),
    Filter {
        /// Every retained point was a candidate.
        subset: Box<Checked>,
        /// All and only original solutions in this branch were retained.
        exact: Box<Checked>,
    },
    Exclude(Box<Checked>),
    Blocked {
        ancestor: usize,
    },
}

fn holds(proof: &Checked) -> bool {
    proof.conclusion().status == Status::Certified
}

impl LinkCheck {
    pub fn accepted(&self) -> bool {
        match self {
            Self::Step(proof) => proof.accepted(),
            Self::Filter { subset, exact } => holds(subset) && holds(exact),
            Self::Exclude(proof) => holds(proof),
            Self::Blocked { .. } => false,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CaseCheck {
    pub parent: usize,
    pub coverage: Checked,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ChainIssue {
    InvalidLink { node: usize },
    MissingCase { parent: usize },
    UnjustifiedAnswer {},
    IncompleteDerivation {},
}

/// Inspect the endpoint separately even when an intermediate justification
/// failed. A correct answer cannot repair a broken proof.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ChainCheck {
    links: Vec<LinkCheck>,
    cases: Vec<CaseCheck>,
    endpoint: Checked,
    assembly: Option<Checked>,
    issue: Option<ChainIssue>,
}

impl ChainCheck {
    pub fn links(&self) -> &[LinkCheck] {
        &self.links
    }
    pub fn cases(&self) -> &[CaseCheck] {
        &self.cases
    }
    /// Independently checked original versus final answer.
    pub fn endpoint(&self) -> &Checked {
        &self.endpoint
    }
    /// Guarded union of terminal statements versus an explicit answer.
    pub fn assembly(&self) -> Option<&Checked> {
        self.assembly.as_ref()
    }
    pub fn issue(&self) -> Option<ChainIssue> {
        self.issue
    }
    pub fn accepted(&self) -> bool {
        self.issue.is_none()
    }
}

struct Node {
    value: Expr,
    guard: Option<Expr>,
    children: Vec<usize>,
    scope: Session,
    pending: bool,
    closed: bool,
}

struct Graph<'a> {
    nodes: Vec<Node>,
    goal: Goal,
    chain: &'a Chain,
    answer: Option<Expr>,
}

fn validate_goal(goal: Goal, predicates: bool) -> Result<()> {
    match goal {
        Goal::Strict => Ok(()),
        Goal::Solutions if predicates => Ok(()),
        _ => Err(Error::Invalid(
            "chains must establish strict equality or equal solution sets",
        )),
    }
}

impl Session {
    pub fn verify_chain(&self, chain: &Chain, b: &mut Budget) -> Result<ChainCheck> {
        Graph::read(self, chain, b)?.check(b)
    }
}

impl<'a> Graph<'a> {
    fn read(session: &Session, chain: &'a Chain, b: &mut Budget) -> Result<Self> {
        if chain.steps.is_empty() {
            return Err(Error::Invalid("expected a nonempty derivation"));
        }
        let count = chain.steps.len().saturating_add(1);
        b.reserve(count.saturating_mul(size_of::<Node>() + size_of::<LinkCheck>() + 64))?;
        let start = session.interpret(&chain.start, b)?;
        let pred = predicate(&start);
        let goal = chain
            .goal
            .unwrap_or(if pred { Goal::Solutions } else { Goal::Strict });
        validate_goal(goal, pred)?;
        let root = Node {
            value: start,
            guard: None,
            children: Vec::new(),
            scope: session.clone(),
            pending: false,
            closed: false,
        };
        let answer = chain
            .answer
            .as_deref()
            .map(|text| session.interpret(text, b))
            .transpose()?;
        let mut graph = Self {
            nodes: vec![root],
            goal,
            chain,
            answer,
        };
        for link in &chain.steps {
            graph.add(link, b)?;
        }
        let mut all = Vec::with_capacity(count * 2);
        for n in &graph.nodes {
            all.push(n.value.clone());
            all.extend(n.guard.iter().cloned());
        }
        all.extend(graph.answer.iter().cloned());
        let target = session.target(&all, b)?;
        for node in &mut graph.nodes {
            node.scope.variable = Some(target.clone());
        }
        Ok(graph)
    }

    fn add(&mut self, link: &Link, b: &mut Budget) -> Result<()> {
        b.work(1)?;
        let index = self.nodes.len();
        let parent = self
            .nodes
            .get_mut(link.from())
            .ok_or(Error::Invalid("a dependency must precede its consumer"))?;
        if parent.closed {
            return Err(Error::Invalid("an excluded case cannot have descendants"));
        }
        let conditional = link.guard().is_some();
        if (conditional || !parent.children.is_empty()) && self.goal != Goal::Solutions {
            return Err(Error::Invalid(
                "case splitting requires a solution-set claim",
            ));
        }
        let guard = link
            .guard()
            .map(|s| parent.scope.interpret(s, b))
            .transpose()?;
        let scope = if let Some(g) = &guard {
            parent.scope.assuming_expr(g.clone(), b)?
        } else {
            parent.scope.clone()
        };
        let mut pending = parent.pending;
        let to = match link {
            Link::Step { to, goal, .. } => {
                match goal.unwrap_or(self.goal) {
                    Goal::Implies if self.goal == Goal::Solutions => pending = true,
                    Goal::Strict => {}
                    Goal::Solutions if self.goal == Goal::Solutions => {}
                    _ => return Err(Error::Invalid("invalid step direction in this chain")),
                }
                to.as_str()
            }
            Link::Filter { to, .. } if pending => {
                pending = false;
                to.as_str()
            }
            Link::Filter { .. } => {
                return Err(Error::Invalid("filter needs a preceding candidate step"));
            }
            Link::Exclude { .. } => "0=1",
        };
        let value = scope.interpret(to, b)?;
        if predicate(&parent.value) != predicate(&value) {
            return Err(Error::Invalid("a step must preserve the expression kind"));
        }
        parent.children.push(index);
        self.nodes.push(Node {
            value,
            scope,
            guard,
            pending,
            children: Vec::new(),
            closed: matches!(link, Link::Exclude { .. }),
        });
        Ok(())
    }

    fn coverage(&self, index: usize, b: &mut Budget) -> Result<Option<CaseCheck>> {
        let n = &self.nodes[index];
        if n.children.is_empty()
            || (n.children.len() == 1 && self.nodes[n.children[0]].guard.is_none())
        {
            return Ok(None);
        }
        let guards = n
            .children
            .iter()
            .map(|i| {
                self.nodes[*i]
                    .guard
                    .clone()
                    .ok_or(Error::Invalid("sibling branches require explicit guards"))
            })
            .collect::<Result<Vec<_>>>()?;
        let union = fold(op::OR, &guards, b)?;
        let coverage = n.scope.prove(Goal::Implies, &[n.value.clone(), union], b)?;
        Ok(Some(CaseCheck {
            parent: index,
            coverage,
        }))
    }

    fn link(&self, index: usize, b: &mut Budget) -> Result<LinkCheck> {
        let link = &self.chain.steps[index - 1];
        let source = &self.nodes[link.from()];
        let dest = &self.nodes[index];
        let scope = &dest.scope;
        Ok(match link {
            Link::Step { goal, reason, .. } => {
                let xs = [source.value.clone(), dest.value.clone()];
                LinkCheck::Step(Box::new(scope.step(
                    goal.unwrap_or(self.goal),
                    &xs,
                    reason.as_ref(),
                    b,
                )?))
            }
            Link::Filter { .. } => {
                let retained = [dest.value.clone(), source.value.clone()];
                let expected = [self.nodes[0].value.clone(), dest.value.clone()];
                let subset = Box::new(scope.prove(Goal::Implies, &retained, b)?);
                let exact = Box::new(scope.prove(Goal::Solutions, &expected, b)?);
                LinkCheck::Filter { subset, exact }
            }
            Link::Exclude { .. } => {
                let guard = dest
                    .guard
                    .as_ref()
                    .ok_or(Error::Invariant("excluded branch needs a guard"))?;
                let branch = call(op::AND, &[&source.value, guard], b)?;
                let proof = source
                    .scope
                    .prove(Goal::Implies, &[branch, dest.value.clone()], b)?;
                LinkCheck::Exclude(Box::new(proof))
            }
        })
    }

    fn assemble(&self, b: &mut Budget) -> Result<Expr> {
        let mut terms = vec![None; self.nodes.len()];
        for (i, node) in self.nodes.iter().enumerate().rev() {
            let item = if node.children.is_empty() {
                node.value.clone()
            } else {
                let parts = node
                    .children
                    .iter()
                    .map(|child| {
                        terms[*child]
                            .take()
                            .ok_or(Error::Invariant("unresolved child"))
                    })
                    .collect::<Result<Vec<_>>>()?;
                fold(op::OR, &parts, b)?
            };
            let item = match &node.guard {
                Some(g) => call(op::AND, &[g, &item], b)?,
                None => item,
            };
            terms[i] = Some(item);
        }
        terms[0]
            .take()
            .ok_or(Error::Invariant("missing terminal statement"))
    }

    fn check(&self, b: &mut Budget) -> Result<ChainCheck> {
        let mut links = Vec::new();
        let mut cases = Vec::new();
        let mut issue = None;
        let mut blocked = vec![None; self.nodes.len()];
        for i in 0..self.nodes.len() {
            if i > 0 {
                if let Some(ancestor) = blocked[self.chain.steps[i - 1].from()] {
                    blocked[i] = Some(ancestor);
                    links.push(LinkCheck::Blocked { ancestor });
                    continue;
                }
                let check = self.link(i, b)?;
                let accepted = check.accepted();
                links.push(check);
                if !accepted {
                    issue.get_or_insert(ChainIssue::InvalidLink { node: i });
                    blocked[i] = Some(i);
                    continue;
                }
            }
            if let Some(split) = self.coverage(i, b)? {
                if !holds(&split.coverage) {
                    issue.get_or_insert(ChainIssue::MissingCase { parent: i });
                }
                cases.push(split);
            }
        }
        let root = &self.nodes[0];
        let tail = self.assemble(b)?;
        let assembly = if let Some(answer) = &self.answer {
            let proof = root
                .scope
                .prove(self.goal, &[tail.clone(), answer.clone()], b)?;
            if !holds(&proof) {
                issue.get_or_insert(ChainIssue::UnjustifiedAnswer {});
            }
            Some(proof)
        } else {
            None
        };
        let answer = self.answer.clone().unwrap_or(tail);
        let endpoint = root
            .scope
            .prove(self.goal, &[root.value.clone(), answer], b)?;
        if !holds(&endpoint) {
            issue.get_or_insert(ChainIssue::IncompleteDerivation {});
        }
        Ok(ChainCheck {
            links,
            cases,
            endpoint,
            assembly,
            issue,
        })
    }
}
