//! The graph is illustrative. A collapsed or out-of-range projection is
//! omitted and cannot change any data about the exact answer.
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto, PlotSegmentDto,
    PlotStrokeDto,
};
use math_tutor::{Graph, Point};
use rustmath::{Budget, Rational, Result};

fn micros(value: &Rational, b: &mut Budget) -> Result<Option<i64>> {
    let n = value
        .mul(&Rational::from(PLOT_MICRO_SCALE), b)?
        .nearest_i64(b)?;
    // The consumer converts these integers to doubles before scaling.
    Ok(n.filter(|v| v.unsigned_abs() < (1 << 53)))
}

fn sample(p: &Point, b: &mut Budget) -> Result<Option<PlotPointDto>> {
    Ok(micros(&p.x, b)?
        .zip(micros(&p.y, b)?)
        .map(|(x, y)| PlotPointDto::new(x, y)))
}

fn project(line: &[Point], b: &mut Budget) -> Result<Option<Vec<PlotPointDto>>> {
    let mut points = Vec::<PlotPointDto>::new();
    for (i, p) in line.iter().enumerate() {
        let Some(at) = sample(p, b)? else {
            return Ok(None);
        };
        if let Some(prev) = points.last()
            && (prev.x_micros >= at.x_micros
                || prev.y_micros.cmp(&at.y_micros) != line[i - 1].y.cmp(&p.y))
        {
            return Ok(None);
        }
        points.push(at);
    }
    Ok(Some(points))
}

fn faithful(g: &Graph, left: &[PlotPointDto], right: &[PlotPointDto], lo: i64, hi: i64) -> bool {
    if lo >= hi || left.len() != right.len() {
        return false;
    }
    // Preserve order and coincidence, including the shared intersection.
    // Avoid showing two apparently identical lines for an inconsistent pair.
    let mut separated = false;
    for (i, (a, d)) in left.iter().zip(right).enumerate() {
        if a.x_micros != d.x_micros
            || a.y_micros.min(d.y_micros) <= lo
            || a.y_micros.max(d.y_micros) >= hi
            || a.y_micros.cmp(&d.y_micros) != g.left[i].y.cmp(&g.right[i].y)
        {
            return false;
        }
        separated |= a.y_micros.abs_diff(d.y_micros) >= hi.abs_diff(lo).div_ceil(96);
    }
    g.left == g.right || separated
}

pub(super) fn plot(
    g: &Graph,
    variable: &str,
    title: &str,
    answer: &str,
    b: &mut Budget,
) -> Result<Option<PlotDataDto>> {
    let (Some(left), Some(right)) = (project(&g.left, b)?, project(&g.right, b)?) else {
        return Ok(None);
    };
    let (Some(lo), Some(hi)) = (micros(&g.vertical.0, b)?, micros(&g.vertical.1, b)?) else {
        return Ok(None);
    };
    let (Some(first), Some(last)) = (left.first(), left.last()) else {
        return Ok(None);
    };
    if !faithful(g, &left, &right, lo, hi) || first.x_micros >= last.x_micros {
        return Ok(None);
    }
    let mut markers = vec![];
    if let Some(p) = &g.intersection {
        let Some(at) = sample(p, b)? else {
            return Ok(None);
        };
        if left.get(1) != Some(&at) || right.get(1) != Some(&at) {
            return Ok(None);
        }
        markers.push(PlotMarkerDto {
            x_micros: at.x_micros,
            y_micros: at.y_micros,
            label: answer.into(),
            kind: PlotMarkerKindDto::Intersection,
            ..Default::default()
        });
    }
    let (x_min_micros, x_max_micros) = (first.x_micros, last.x_micros);
    let mut segments = vec![PlotSegmentDto {
        points: left,
        style: PlotStrokeDto::Primary,
        closed: false,
    }];
    if g.left != g.right {
        segments.push(PlotSegmentDto {
            points: right,
            style: PlotStrokeDto::Secondary,
            closed: false,
        });
    }
    Ok(Some(PlotDataDto {
        title: title.into(),
        x_label: variable.into(),
        y_label: if variable == "y" { "z" } else { "y" }.into(),
        x_min_micros,
        x_max_micros,
        y_min_micros: lo,
        y_max_micros: hi,
        segments,
        markers,
        ..Default::default()
    }))
}
