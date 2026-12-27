use math_kernel::{Error, Resource};
use std::fmt;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}
impl Span {
    pub const fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }
    pub fn slice(self, text: &str) -> Option<&str> {
        text.get(self.start..self.end)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Syntax,
    Ambiguous,
    UnknownCommand,
    InvalidName,
    Unsupported,
    Resource(Resource),
    InvalidGraph,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub kind: Kind,
    pub span: Span,
    pub message: &'static str,
}

impl Diagnostic {
    pub(crate) fn new(kind: Kind, span: Span, message: &'static str) -> Self {
        Self {
            kind,
            span,
            message,
        }
    }
    pub(crate) fn syntax(span: Span, message: &'static str) -> Self {
        Self::new(Kind::Syntax, span, message)
    }
}

impl From<Resource> for Diagnostic {
    fn from(limit: Resource) -> Self {
        Self::new(Kind::Resource(limit), Span::default(), limit.code())
    }
}

impl From<Error> for Diagnostic {
    fn from(error: Error) -> Self {
        match error {
            Error::Resource(limit) => Self::from(limit),
            Error::InvalidNumber => Self::syntax(Span::default(), "malformed decimal"),
            _ => Self::new(
                Kind::InvalidGraph,
                Span::default(),
                "invalid symbolic expression",
            ),
        }
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} at bytes {}..{}",
            self.message, self.span.start, self.span.end
        )
    }
}
impl std::error::Error for Diagnostic {}
