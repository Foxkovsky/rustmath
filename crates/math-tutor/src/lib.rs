//! Teaching routes over the native mathematical API. The tutor proposes a
//! readable order of operations. Only replay grants the mathematical verdict.
#![forbid(unsafe_code)]

mod linear;
mod plot;

pub use linear::{Answer, Lesson, Move, Presentation, Transition, linear};
pub use plot::{Graph, Point};
