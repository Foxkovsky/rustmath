//! Shared execution of proof obligations on a line and on a section.
//! The caller fixes the ambient space for the entire derivation. A branch
//! may extend the premises, but cannot change the coordinates or system.
use crate::{
    Budget, Checked, CheckedSection, Error, Expr, Goal, Result, SectionOutcome, Session, Status,
};
use math_cert::real::Cell;
use std::sync::Arc;

/// Status of a replayed claim, including conclusions over several charts.
pub trait Verdict {
    fn status(&self) -> Status;
}

impl Verdict for Checked {
    fn status(&self) -> Status {
        self.conclusion().status
    }
}

impl Verdict for CheckedSection {
    fn status(&self) -> Status {
        self.conclusion().status()
    }
}

pub(crate) trait Evidence: Verdict {
    /// Each cell is paired with its chart. The same parameter can mean
    /// different points on two charts, including different free fibers.
    fn cells(&self) -> impl Iterator<Item = (usize, &Cell)>;
}

impl Evidence for Checked {
    fn cells(&self) -> impl Iterator<Item = (usize, &Cell)> {
        self.certificate().report.cells.iter().map(|c| (0, c))
    }
}

impl Evidence for CheckedSection {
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
        let equation = self.interpret(section, b)?;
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
        scope.prove_on(self, goal, xs, b)
    }
}
