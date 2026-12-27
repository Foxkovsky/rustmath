use math_cert::CertError;
use math_kernel::Resource;
use math_parse::{Diagnostic, Kind};
use std::fmt;

pub type Result<T> = std::result::Result<T, Error>;

/// A failed computation or rejected proof says nothing about the theorem.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Error {
    Parse(Diagnostic),
    Invalid(&'static str),
    Unsupported(&'static str),
    Resource(Resource),
    Graph(math_kernel::Error),
    Algebra(math_algebra::Error),
    Evidence(CertError),
    Invariant(&'static str),
}

impl Error {
    pub fn code(&self) -> &'static str {
        match self {
            Self::Parse(d) => match d.kind {
                Kind::Ambiguous => "ambiguous_latex",
                Kind::Unsupported | Kind::UnknownCommand => "unsupported_latex",
                _ => "invalid_latex",
            },
            Self::Invalid(_) => "invalid_request",
            Self::Unsupported(_) => "unsupported",
            Self::Resource(r) => r.code(),
            Self::Graph(_) => "graph",
            Self::Algebra(_) => "algebra",
            Self::Evidence(CertError::BudgetExceeded(_)) => "replay_limit",
            Self::Evidence(_) => "rejected_evidence",
            Self::Invariant(_) => "internal_invariant",
        }
    }
}

impl From<Diagnostic> for Error {
    fn from(d: Diagnostic) -> Self {
        match d.kind {
            Kind::Resource(resource) => Self::Resource(resource),
            _ => Self::Parse(d),
        }
    }
}
impl From<math_kernel::Error> for Error {
    fn from(e: math_kernel::Error) -> Self {
        match e {
            math_kernel::Error::Resource(r) => Self::Resource(r),
            math_kernel::Error::InvalidRule => {
                Self::Invalid("expected first-order terms and declared placeholders in replace")
            }
            other => Self::Graph(other),
        }
    }
}
impl From<math_algebra::Error> for Error {
    fn from(e: math_algebra::Error) -> Self {
        match e {
            math_algebra::Error::Unsupported(message) => Self::Unsupported(message),
            math_algebra::Error::Resource(r) => Self::Resource(r),
            other => Self::Algebra(other),
        }
    }
}
impl From<Resource> for Error {
    fn from(e: Resource) -> Self {
        Self::Resource(e)
    }
}
impl From<CertError> for Error {
    fn from(e: CertError) -> Self {
        Self::Evidence(e)
    }
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Parse(d) => write!(f, "{d}"),
            Self::Invalid(s) | Self::Unsupported(s) | Self::Invariant(s) => f.write_str(s),
            Self::Graph(e) => write!(f, "{e}"),
            Self::Algebra(e) => write!(f, "{e}"),
            Self::Resource(e) => write!(f, "request stopped ({e})"),
            Self::Evidence(e) => write!(f, "certificate rejected ({e:?})"),
        }
    }
}
impl std::error::Error for Error {}
