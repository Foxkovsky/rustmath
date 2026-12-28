//! Preserve the complete expanded graph independently of which leaves
//! were needed. A rejected ancestor may block an otherwise valid step.
use super::{Chain, Graph, Link};
use crate::{Budget, Error, Result, Submission, latex};

impl<D> Graph<'_, D> {
    pub(super) fn snapshot(&self, b: &mut Budget) -> Result<Box<Submission>> {
        let n = self.chain.steps.len();
        b.reserve(
            n.saturating_mul(size_of::<Link>())
                .saturating_add(size_of::<Submission>()),
        )?;
        let mut steps = Vec::with_capacity(n);
        for (link, node) in self.chain.steps.iter().zip(&self.nodes[1..]) {
            b.work(1)?;
            let from = link.from();
            let guard = node.guard.as_ref().map(|x| latex(x, b)).transpose()?;
            steps.push(match link {
                Link::Step { goal, .. } => Link::Step {
                    from,
                    goal: *goal,
                    when: guard,
                    to: latex(&node.value, b)?,
                    reason: node.rule.as_ref().map(|r| r.name.clone()),
                },
                Link::Filter { .. } => Link::Filter {
                    from,
                    to: latex(&node.value, b)?,
                },
                Link::Exclude { .. } => Link::Exclude {
                    from,
                    when: guard.ok_or(Error::Invariant("excluded branch without guard"))?,
                },
            });
        }
        let chain = Chain {
            start: latex(&self.nodes[0].value, b)?,
            steps,
            goal: self.chain.goal,
            answer: self.answer.as_ref().map(|x| latex(x, b)).transpose()?,
        };
        Ok(Box::new(Submission::Chain(chain)))
    }
}
