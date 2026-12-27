//! Exact graph samples. Only the presentation adapter may round coordinates.

use super::Answer;
use rustmath::{Affine, AffineEquation, Budget, Error, Rational as Q, Result};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Point {
    pub x: Q,
    pub y: Q,
}

impl Point {
    fn on(line: &Affine, x: &Q, b: &mut Budget) -> Result<Self> {
        Ok(Self {
            x: x.clone(),
            y: line.at(x, b)?,
        })
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Graph {
    pub horizontal: (Q, Q),
    pub vertical: (Q, Q),
    pub left: Vec<Point>,
    pub right: Vec<Point>,
    pub intersection: Option<Point>,
}

impl Graph {
    pub(crate) fn new(eq: &AffineEquation, answer: &Answer, b: &mut Budget) -> Result<Self> {
        let intersection = if let Answer::Unique { root, .. } = answer {
            let at = Point::on(&eq.left, root, b)?;
            if at.y != eq.right.at(root, b)? {
                return Err(Error::Invariant("intersection is off the second line"));
            }
            Some(at)
        } else {
            None
        };
        let radius = if let Some(at) = &intersection {
            at.x.abs().mul(&Q::ratio(3, 2)?, b)?.add(&Q::one(), b)?
        } else {
            Q::from(2)
        };
        let horizontal = (radius.neg(), radius);
        let sample = |line: &Affine, b: &mut Budget| -> Result<Vec<Point>> {
            let mut segment = vec![Point::on(line, &horizontal.0, b)?];
            segment.extend(intersection.iter().cloned());
            segment.push(Point::on(line, &horizontal.1, b)?);
            Ok(segment)
        };
        let left = sample(&eq.left, b)?;
        let right = sample(&eq.right, b)?;
        let mut ys = left.iter().chain(&right).map(|p| &p.y);
        let first = ys
            .next()
            .ok_or(Error::Invariant("missing graph endpoints"))?;
        let (min, max) = ys.fold((first, first), |(lo, hi), y| (lo.min(y), hi.max(y)));
        let gap = if min == max {
            Q::one()
        } else {
            max.sub(min, b)?.div(&Q::from(8), b)?
        };
        let vertical = (min.sub(&gap, b)?, max.add(&gap, b)?);
        Ok(Self {
            horizontal,
            vertical,
            left,
            right,
            intersection,
        })
    }
}
