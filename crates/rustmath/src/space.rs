//! Shared execution of proof obligations on a line and on a section.
//! The caller fixes the ambient space for the entire derivation. A branch
//! may extend the premises, but cannot change the coordinates or system.
use crate::{
    Budget, Checked, CheckedSection, Error, Expr, Goal, Result, SectionOutcome, Session, Status,
};
use crate::{ExactReal, Query, ReviewWitness, SectionResult, SectionTask};
use math_cert::real::Cell;
use std::sync::Arc;

pub(crate) use sealed::Replayed as LeafProof;
mod sealed {
    use serde::{Serialize, de::DeserializeOwned};

    pub trait Replayed {
        type Leaf: Serialize + DeserializeOwned;
        fn leaf(&self) -> &Self::Leaf;
    }
    impl<S, C, E: Serialize + DeserializeOwned> Replayed for crate::Replayed<S, C, E> {
        type Leaf = E;
        fn leaf(&self) -> &E {
            self.certificate()
        }
    }
}

/// Status of a replayed claim, including conclusions over several charts.
pub trait Verdict: sealed::Replayed {
    fn status(&self) -> Status;
    /// Canonical LaTeX of the second operand of a comparison.
    fn right(&self) -> Option<&str>;
}

impl Verdict for Checked {
    fn right(&self) -> Option<&str> {
        self.statement().right.as_deref()
    }
    fn status(&self) -> Status {
        self.conclusion().status
    }
}

impl Verdict for CheckedSection {
    fn right(&self) -> Option<&str> {
        self.statement().right.as_deref()
    }
    fn status(&self) -> Status {
        self.conclusion().status()
    }
}

pub(crate) trait Evidence: Verdict {
    fn names(&self) -> &[String];
    fn query(&self) -> Result<Query<'_>>;
    fn witness(&self, b: &mut Budget) -> Result<Option<ReviewWitness>>;
    fn boundary(&self, chart: usize, index: usize, b: &mut Budget) -> Result<Vec<ExactReal>>;
    /// Each cell is paired with its chart. The same parameter can mean
    /// different points on two charts, including different free fibers.
    fn cells(&self) -> impl Iterator<Item = (usize, &Cell)>;
}

impl Evidence for Checked {
    fn names(&self) -> &[String] {
        std::slice::from_ref(&self.certificate().request.variable)
    }

    fn query(&self) -> Result<Query<'_>> {
        let q = self.statement();
        Ok(Query {
            goal: q.goal,
            left: &q.left,
            right: self.right(),
        })
    }

    fn witness(&self, b: &mut Budget) -> Result<Option<ReviewWitness>> {
        let Some(w) = &self.conclusion().counterexample else {
            return Ok(None);
        };
        b.reserve(w.point.len())?;
        Ok(Some(ReviewWitness {
            parameter: w.clone(),
            chart: None,
            variables: vec![],
            coordinates: vec![],
        }))
    }

    fn boundary(&self, _chart: usize, index: usize, b: &mut Budget) -> Result<Vec<ExactReal>> {
        let point = self
            .certificate()
            .witness
            .points
            .get(index)
            .ok_or(Error::Invariant("no boundary"))?;
        b.reserve(size_of::<ExactReal>())?;
        Ok(vec![ExactReal::from_point(point, b)?])
    }

    fn cells(&self) -> impl Iterator<Item = (usize, &Cell)> {
        self.certificate().report.cells.iter().map(|c| (0, c))
    }
}

impl Evidence for CheckedSection {
    fn names(&self) -> &[String] {
        &self.certificate().request.system.variables
    }

    fn query(&self) -> Result<Query<'_>> {
        let q = self.statement();
        let SectionTask::Real { goal } = q.goal else {
            return Err(Error::Invariant("expected a relational claim"));
        };
        Ok(Query {
            goal,
            left: &q.left,
            right: self.right(),
        })
    }

    fn witness(&self, b: &mut Budget) -> Result<Option<ReviewWitness>> {
        let Some((i, vector)) = self.counterexample_on(b)? else {
            return Ok(None);
        };
        let variables = &self.statement().variables;
        b.reserve(variables.len().saturating_mul(2 * size_of::<String>()))?;
        for v in variables {
            b.reserve(v.len())?;
        }
        let coordinates = vector.iter().map(|x| x.latex(b)).collect::<Result<_>>()?;
        let SectionResult::Real(r) = &self.conclusion().charts()[i].result else {
            return Err(Error::Invariant("no real claim"));
        };
        let w = r
            .counterexample
            .as_ref()
            .ok_or(Error::Invariant("no witness on chart"))?;
        b.reserve(w.point.len())?;
        Ok(Some(ReviewWitness {
            parameter: w.clone(),
            chart: Some(i),
            variables: variables.clone(),
            coordinates,
        }))
    }

    fn boundary(&self, chart: usize, index: usize, b: &mut Budget) -> Result<Vec<ExactReal>> {
        let t = self.parameter(chart, index, b)?;
        self.vector(chart, &t, b)
    }

    fn cells(&self) -> impl Iterator<Item = (usize, &Cell)> {
        self.conclusion()
            .charts()
            .iter()
            .enumerate()
            .flat_map(|(i, chart)| {
                let cells = match chart.outcome() {
                    SectionOutcome::Real(r) => r.cells.as_slice(),
                    SectionOutcome::Bounds(_) => &[],
                };
                cells.iter().map(move |cell| (i, cell))
            })
    }
}

/// A snapshot of a session restricted to the given equations. The
/// equations are expanded once. Each proof still checks the full system.
#[derive(Clone, Debug)]
pub struct Section {
    pub(crate) session: Session,
    pub(crate) equation: Expr,
    pub(crate) names: Arc<[String]>,
}

impl Session {
    /// Bind an ordered list of coordinate names for reviewing steps and
    /// derivations. Only a successful query establishes a usable projection.
    pub fn restrict(&self, section: &str, variables: &[&str], b: &mut Budget) -> Result<Section> {
        let names = self.coordinate_names(variables, false, b)?;
        self.bind_section(self.interpret(section, b)?, names, b)
    }

    /// Reconstruct an already expanded system without running the session's program.
    pub fn restrict_claim(
        &self,
        section: &str,
        variables: &[&str],
        b: &mut Budget,
    ) -> Result<Section> {
        let names = self.coordinate_names(variables, true, b)?;
        self.bind_section(self.parse(section, b)?, names, b)
    }

    fn bind_section(&self, equation: Expr, names: Vec<String>, b: &mut Budget) -> Result<Section> {
        let section = Section {
            session: self.clone(),
            equation,
            names: names.into(),
        };
        section.target_for(std::slice::from_ref(&section.equation), b)?;
        Ok(section)
    }
}

pub(crate) trait Space {
    type Proof: Evidence;
    fn session(&self) -> &Session;
    fn read(&self, scope: &Session, text: &str, b: &mut Budget) -> Result<Expr> {
        scope.interpret(text, b)
    }
    fn target_for(&self, inputs: &[Expr], b: &mut Budget) -> Result<Option<Arc<str>>>;
    fn establish(
        &self,
        scope: &Session,
        goal: Goal,
        xs: &[Expr],
        b: &mut Budget,
    ) -> Result<Self::Proof>;
}

impl Space for Session {
    type Proof = Checked;
    fn session(&self) -> &Session {
        self
    }
    fn target_for(&self, inputs: &[Expr], b: &mut Budget) -> Result<Option<Arc<str>>> {
        Ok(Some(self.target(inputs, b)?))
    }
    fn establish(
        &self,
        scope: &Session,
        goal: Goal,
        xs: &[Expr],
        b: &mut Budget,
    ) -> Result<Self::Proof> {
        scope.prove(goal, xs, b)
    }
}

impl Space for Section {
    type Proof = CheckedSection;
    fn session(&self) -> &Session {
        &self.session
    }
    fn target_for(&self, inputs: &[Expr], b: &mut Budget) -> Result<Option<Arc<str>>> {
        for x in inputs.iter().chain(self.session.context.assumptions()) {
            for name in x.names(b)? {
                b.work(self.names.len() as u64)?;
                if !self.names.iter().any(|s| s == name.as_ref()) {
                    return Err(Error::Invalid("unknown coordinate in section"));
                }
            }
        }
        Ok(None)
    }
    fn establish(
        &self,
        scope: &Session,
        goal: Goal,
        xs: &[Expr],
        b: &mut Budget,
    ) -> Result<Self::Proof> {
        self.target_for(xs, b)?;
        scope.prove_on(self, goal, xs, None, b)
    }
}
