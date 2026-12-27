//! Structural values and per-request policy shared by all RustMath products.
//!
//! The kernel assigns no mathematical semantics to an unknown application.
//! Expression identity, source occurrences and proven equality are separate.
#![forbid(unsafe_code)]

mod arena;
mod budget;
mod context;
pub mod op;
mod pattern;
mod traverse;
pub use pattern::Replacement;

pub use arena::{Builder, Edge, Error, Expr, Id, Namespace, Term};
pub use budget::{Budget, Cancellation, Limits, Resource, Usage};
pub use context::{Context, Definition, Interpretation, Profile};
