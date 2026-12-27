use crate::Graph;
use rustmath::{
    Affine, AffineEquation, Budget, Checked, Error, Goal, Interpretation, Profile, Query, Rational,
    Reason, Result, Session, Status, StepCheck, latex,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Presentation {
    /// Check the final answer without building a path for the live editor.
    Preview,
    Full,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Answer {
    Unique { root: Rational, equation: String },
    AllReals,
    Empty,
}

/// Arithmetic operands are canonical LaTeX, separate from localized prose.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Move {
    Simplify,
    Exchange,
    Add { term: String },
    Divide { divisor: String },
}

impl Move {
    fn reason(&self) -> Reason {
        match self {
            Self::Simplify => Reason::SignTable {},
            Self::Exchange => Reason::Swap {},
            Self::Add { term } => Reason::Add { term: term.clone() },
            Self::Divide { divisor } => Reason::Divide {
                divisor: divisor.clone(),
            },
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Transition {
    action: Move,
    proof: StepCheck,
}

impl Transition {
    pub fn action(&self) -> &Move {
        &self.action
    }
    pub fn proof(&self) -> &StepCheck {
        &self.proof
    }
    pub fn before(&self) -> &str {
        &self.proof.statement().statement().left
    }
    pub fn after(&self) -> &str {
        self.proof
            .statement()
            .statement()
            .right
            .as_deref()
            .unwrap_or_default()
    }
}

#[derive(Clone, Debug)]
pub struct Lesson {
    answer: Answer,
    endpoint: Checked,
    steps: Vec<Transition>,
    graph: Option<Graph>,
    presentation: Presentation,
}

impl Lesson {
    pub fn variable(&self) -> &str {
        &self.endpoint.statement().variable
    }
    pub fn source(&self) -> &str {
        &self.endpoint.statement().left
    }
    pub fn answer(&self) -> &Answer {
        &self.answer
    }
    pub fn endpoint(&self) -> &Checked {
        &self.endpoint
    }
    pub fn steps(&self) -> &[Transition] {
        &self.steps
    }
    pub fn graph(&self) -> Option<&Graph> {
        self.graph.as_ref()
    }
    pub fn presentation(&self) -> Presentation {
        self.presentation
    }
}

fn propose(eq: &AffineEquation, b: &mut Budget) -> Result<Answer> {
    let delta = eq.left.difference(&eq.right, b)?;
    if delta.slope.is_zero() {
        return Ok(if delta.intercept.is_zero() {
            Answer::AllReals
        } else {
            Answer::Empty
        });
    }
    let root = delta.intercept.neg().div(&delta.slope, b)?;
    let value = latex(&root.to_expr(b)?, b)?;
    let equation = format!("{} = {value}", eq.variable);
    Ok(Answer::Unique { root, equation })
}

/// Enforce the endpoint against the original input even for previews and
/// equations that arrive with an already isolated variable.
pub fn linear(source: &str, presentation: Presentation, b: &mut Budget) -> Result<Option<Lesson>> {
    let course = Session::new(Interpretation::School, Profile::Mobile);
    let Some(eq) = course.affine_equation(source, b)? else {
        return Ok(None);
    };
    let course = course.for_variable(&eq.variable, b)?;
    let answer = propose(&eq, b)?;
    let claim = match &answer {
        Answer::AllReals => "0=0",
        Answer::Empty => "0=1",
        Answer::Unique { equation, .. } => equation.as_str(),
    };
    let endpoint = course.run(Query::compare(Goal::Solutions, source, claim), b)?;
    if endpoint.conclusion().status != Status::Certified {
        return Err(Error::Invariant("the proposed affine answer failed replay"));
    }
    let (steps, graph) = match presentation {
        Presentation::Preview => (vec![], None),
        Presentation::Full => {
            let steps = Path::derive(&eq, &course, b)?;
            let graph = Graph::new(&eq, &answer, b)?;
            (steps, Some(graph))
        }
    };
    Ok(Some(Lesson {
        answer,
        endpoint,
        steps,
        graph,
        presentation,
    }))
}

struct Path<'a> {
    eq: &'a AffineEquation,
    session: &'a Session,
    current: String,
    steps: Vec<Transition>,
}

impl<'a> Path<'a> {
    fn derive(
        eq: &'a AffineEquation,
        session: &'a Session,
        b: &mut Budget,
    ) -> Result<Vec<Transition>> {
        let mut path = Self {
            eq,
            session,
            current: eq.source.clone(),
            steps: vec![],
        };
        let (mut l, mut r) = (eq.left.clone(), eq.right.clone());
        let flip = l.slope.is_zero() && !r.slope.is_zero();
        let complex = needs_collection(session, &eq.source, b)?;
        let solved = l.slope.is_one() && l.intercept.is_zero() && r.slope.is_zero();
        if flip || complex || solved || (l.slope.is_zero() && r.slope.is_zero()) {
            path.push(Move::Simplify, &l, &r, b)?;
        }
        if flip {
            std::mem::swap(&mut l, &mut r);
            path.push(Move::Exchange, &l, &r, b)?;
        }
        if !r.slope.is_zero() {
            let transfer = Affine {
                slope: r.slope.clone(),
                intercept: Rational::zero(),
            };
            l = l.difference(&transfer, b)?;
            r.slope = Rational::zero();
            path.subtract(transfer, &l, &r, b)?;
        }
        if !l.slope.is_zero() {
            if !l.intercept.is_zero() {
                let transfer = Affine::constant(l.intercept.clone());
                r = r.difference(&transfer, b)?;
                l.intercept = Rational::zero();
                path.subtract(transfer, &l, &r, b)?;
            }
            if !l.slope.is_one() {
                let divisor = eq.term(&Affine::constant(l.slope.clone()), b)?;
                r.intercept = r.intercept.div(&l.slope, b)?;
                l.slope = Rational::one();
                path.push(Move::Divide { divisor }, &l, &r, b)?;
            }
        }
        Ok(path.steps)
    }

    fn subtract(&mut self, transfer: Affine, l: &Affine, r: &Affine, b: &mut Budget) -> Result<()> {
        let term = Affine {
            slope: transfer.slope.neg(),
            intercept: transfer.intercept.neg(),
        };
        let term = self.eq.term(&term, b)?;
        self.push(Move::Add { term }, l, r, b)
    }

    fn push(&mut self, action: Move, left: &Affine, right: &Affine, b: &mut Budget) -> Result<()> {
        let next = self.eq.equation(left, right, b)?;
        if self.current == next {
            return Ok(());
        }
        let query = Query::compare(Goal::Solutions, &self.current, &next);
        let proof = self.session.verify_step(query, Some(&action.reason()), b)?;
        if !proof.accepted() {
            return Err(Error::Invariant("unjustified tutorial step"));
        }
        self.steps.push(Transition { action, proof });
        self.current = next;
        Ok(())
    }
}

/// Show distribution and collection explicitly. A simple fraction such as
/// -x/2 can go straight to division by the coefficient.
fn needs_collection(s: &Session, source: &str, b: &mut Budget) -> Result<bool> {
    use rustmath::op;
    let x = s.parse(source, b)?;
    let Some((op::EQ, args)) = x.system_call(x.root()) else {
        return Ok(false);
    };
    for side in args {
        let mut sums = 0;
        let mut uses = 0;
        let expr = x.at(*side)?;
        for id in expr.postorder(b)? {
            if let Some((head, args)) = expr.system_call(id) {
                if matches!(head, op::ADD | op::SUB) {
                    sums += 1;
                }
                if matches!(head, op::MUL | op::NEG | op::DIV)
                    && args
                        .iter()
                        .any(|id| matches!(expr.system_call(*id), Some((op::ADD | op::SUB, _))))
                {
                    return Ok(true);
                }
                for arg in args {
                    if expr.term(*arg)?.as_user().is_some() {
                        uses += 1
                    }
                }
            }
        }
        if sums > 1 || uses > 1 {
            return Ok(true);
        }
    }
    Ok(false)
}
