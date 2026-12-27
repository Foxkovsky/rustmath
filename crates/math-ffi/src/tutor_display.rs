//! Present a checked school expression with the existing display vocabulary.
//! Both the accessible plain text and the tree follow the same precedence.
use crate::dto_display::{
    AtomKind, DelimKind, DisplayNode as Node, DisplayNodeKind as Kind, RelOpDto, UnaryOp,
};
use rustmath::{Budget, Error, Expr, Id, Interpretation, Result, Term, op, parse};

#[derive(Clone)]
pub(super) struct Formula {
    pub text: String,
    pub node: Node,
}

impl Formula {
    pub fn read(source: &str, b: &mut Budget) -> Result<Self> {
        let parsed = parse(source, Interpretation::School, b)?;
        let x = parsed.expr();
        render(x, x.root(), 0, b)
    }

    pub fn atom(text: &str, kind: AtomKind) -> Self {
        Self {
            text: text.to_owned(),
            node: Node::atom(kind, text),
        }
    }

    fn new(text: String, kind: Kind) -> Self {
        Self {
            text,
            node: Node::new(kind),
        }
    }

    fn group(self) -> Self {
        Self::new(
            format!("({})", self.text),
            Kind::Delimited {
                kind: DelimKind::Paren,
                inner: Box::new(self.node),
            },
        )
    }

    fn neg(self) -> Self {
        Self::new(
            format!("−{}", self.text),
            Kind::Unary {
                op: UnaryOp::Neg,
                arg: Box::new(self.node),
            },
        )
    }

    fn binary(self, head: &str, rhs: Self) -> Result<Self> {
        let (l, r) = (&self.text, &rhs.text);
        Ok(match head {
            op::ADD => Self::new(
                format!("{l} + {r}"),
                Kind::Add {
                    terms: vec![self.node, rhs.node],
                },
            ),
            op::SUB => Self::new(
                format!("{l} − {r}"),
                Kind::Add {
                    terms: vec![self.node, rhs.neg().node],
                },
            ),
            op::MUL => Self::new(
                format!("{l} · {r}"),
                Kind::Mul {
                    factors: vec![self.node, rhs.node],
                },
            ),
            op::DIV => Self::new(
                format!("{l}/{r}"),
                Kind::Frac {
                    num: Box::new(self.node),
                    den: Box::new(rhs.node),
                },
            ),
            op::POW => Self::new(
                format!("{l}^{r}"),
                Kind::Pow {
                    base: Box::new(self.node),
                    exp: Box::new(rhs.node),
                },
            ),
            op::EQ => Self::new(
                format!("{l} = {r}"),
                Kind::Rel {
                    op: RelOpDto::Eq,
                    left: Box::new(self.node),
                    right: Box::new(rhs.node),
                },
            ),
            _ => return Err(Error::Invariant("unexpected tutorial operator")),
        })
    }
}

fn render(x: &Expr, id: Id, outer: u8, b: &mut Budget) -> Result<Formula> {
    b.work(1)?;
    b.reserve(size_of::<Node>())?;
    match x.term(id)? {
        Term::Number(n) => return Ok(Formula::atom(n, AtomKind::Number)),
        Term::Symbol(_, name) => return Ok(Formula::atom(name, AtomKind::Symbol)),
        Term::Apply { .. } => (),
    }
    let (head, args) = x
        .system_call(id)
        .ok_or(Error::Invariant("non-arithmetic tutorial node"))?;
    let (prec, left, right) = match head {
        op::EQ => (1, 2, 2),
        op::ADD | op::SUB => (2, 2, 3),
        op::MUL => (3, 3, 4),
        op::DIV => (3, 4, 4),
        op::NEG => (4, 5, 5),
        op::POW => (5, 6, 5),
        _ => return Err(Error::Invariant("invalid tutorial display operator")),
    };
    let f = match args {
        [a] if head == op::NEG => render(x, *a, left, b)?.neg(),
        [a, d] => render(x, *a, left, b)?.binary(head, render(x, *d, right, b)?)?,
        _ => return Err(Error::Invariant("invalid tutorial arity")),
    };
    b.reserve(f.text.len())?;
    Ok(if prec < outer { f.group() } else { f })
}
