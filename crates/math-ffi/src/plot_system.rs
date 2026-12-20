//! 2D intersection plots for verified 2x2 linear and algebraic systems.

use std::collections::BTreeMap;

use math_core::ast::{Answer, BaseSet, Completeness, Expr, RelOp, Report, Solution, SymbolId};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotCircleDto, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotPointDto, PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_builder::{
    DEFAULT_HALF_SPAN, MAX_ABS_COORD, eval_const_micros, from_micros, proved_last_step, to_micros,
    viewport_from_points,
};

const EPS: f64 = 1e-11;
const CURVE_SAMPLES: usize = 128;
const JUMP_LIMIT: i64 = 40 * PLOT_MICRO_SCALE;

/// Quadratic polynomial `a*x^2 + b*x*y + c*y^2 + d*x + e*y + f`.
#[derive(Clone, Copy, Default)]
struct Quad2([f64; 6]);

enum SystemCurve {
    Line(f64, f64, f64),
    Circle(f64, f64, f64),
    ExplicitY(f64, f64, f64, f64, f64),
    ExplicitX(f64, f64, f64, f64),
}

/// Builds a verified 2D intersection plot for a 2x2 real system with finite solutions.
#[must_use]
pub(crate) fn build_system_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    if solution.domain.base_set != BaseSet::Real || !report.passed() {
        return None;
    }
    let Expr::System(eqs) = &solution.problem else {
        return None;
    };
    if eqs.len() != 2 || solution.target_vars.len() != 2 {
        return None;
    }
    let (x_var, y_var) = ordered_axes(&solution.target_vars);
    let step_index = proved_last_step(solution, report)?;
    let markers = extract_intersections(solution, &x_var, &y_var, step_index)?;
    let curves = [
        classify_equation(&eqs[0], &x_var, &y_var)?,
        classify_equation(&eqs[1], &x_var, &y_var)?,
    ];
    let equal_aspect = curves.iter().any(|c| matches!(c, SystemCurve::Circle(..)));
    let bounds = viewport_from_points(&collect_anchors(&markers, &curves)?, DEFAULT_HALF_SPAN);
    let mut segments = Vec::new();
    let mut circles = Vec::new();
    for (idx, curve) in curves.iter().enumerate() {
        let style = if idx == 0 {
            PlotStrokeDto::Primary
        } else {
            PlotStrokeDto::Secondary
        };
        render_curve(curve, style, bounds, &markers, &mut segments, &mut circles)?;
    }
    if segments.is_empty() && circles.is_empty() {
        return None;
    }
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: system_title(locale),
        x_label: x_var.as_str().to_owned(),
        y_label: y_var.as_str().to_owned(),
        x_min_micros: bounds.0,
        x_max_micros: bounds.1,
        y_min_micros: bounds.2,
        y_max_micros: bounds.3,
        equal_aspect,
        segments,
        shaded: Vec::new(),
        markers,
        vectors: Vec::new(),
        circles,
        intervals: Vec::new(),
        param_slider: None,
    })
}

fn ordered_axes(vars: &[SymbolId]) -> (SymbolId, SymbolId) {
    if vars[1].as_str() == "x" && vars[0].as_str() == "y" {
        (vars[1].clone(), vars[0].clone())
    } else {
        (vars[0].clone(), vars[1].clone())
    }
}

fn extract_intersections(
    solution: &Solution,
    x_var: &SymbolId,
    y_var: &SymbolId,
    step_index: u32,
) -> Option<Vec<PlotMarkerDto>> {
    match &solution.answer {
        Answer::SystemSolution {
            assignments,
            free_vars,
            completeness,
        } if free_vars.is_empty() && *completeness == Completeness::Complete => {
            Some(vec![marker_from_map(
                assignments,
                x_var,
                y_var,
                step_index,
            )?])
        }
        Answer::SolutionTuples {
            vars,
            tuples,
            completeness,
        } if vars.len() == 2 && !tuples.is_empty() && *completeness == Completeness::Complete => {
            tuples
                .iter()
                .map(|m| marker_from_map(m, x_var, y_var, step_index))
                .collect()
        }
        _ => None,
    }
}

fn marker_from_map(
    map: &BTreeMap<SymbolId, Expr>,
    x_var: &SymbolId,
    y_var: &SymbolId,
    step_index: u32,
) -> Option<PlotMarkerDto> {
    let (x_expr, y_expr) = (map.get(x_var)?, map.get(y_var)?);
    Some(PlotMarkerDto {
        x_micros: eval_const_micros(x_expr)?,
        y_micros: eval_const_micros(y_expr)?,
        label: format!("({x_expr}, {y_expr})"),
        kind: PlotMarkerKindDto::Intercept,
        step_index: Some(step_index),
        open: false,
    })
}

fn collect_anchors(markers: &[PlotMarkerDto], curves: &[SystemCurve]) -> Option<Vec<PlotPointDto>> {
    let mut pts: Vec<PlotPointDto> = markers
        .iter()
        .map(|m| PlotPointDto::new(m.x_micros, m.y_micros))
        .collect();
    for curve in curves {
        if let SystemCurve::Circle(cx, cy, r) = *curve {
            pts.push(PlotPointDto::new(to_micros(cx - r)?, to_micros(cy - r)?));
            pts.push(PlotPointDto::new(to_micros(cx + r)?, to_micros(cy + r)?));
        }
    }
    Some(pts)
}

fn classify_equation(eq: &Expr, x: &SymbolId, y: &SymbolId) -> Option<SystemCurve> {
    let Expr::Rel(RelOp::Eq, lhs, rhs) = eq else {
        return None;
    };
    let [a, b, c, d, e, f] = extract_quad2(lhs, x, y)?.sub(extract_quad2(rhs, x, y)?).0;
    if ![a, b, c, d, e, f].iter().all(|v| v.is_finite()) {
        return None;
    }
    if a.abs() <= EPS && b.abs() <= EPS && c.abs() <= EPS {
        return (d.abs() + e.abs() > EPS).then_some(SystemCurve::Line(d, e, f));
    }
    if b.abs() <= EPS && a.abs() > EPS && (a - c).abs() <= EPS * a.abs().max(1.0) {
        let (cx, cy) = (-d / (2.0 * a), -e / (2.0 * a));
        let r_sq = cx * cx + cy * cy - f / a;
        return (r_sq > EPS).then(|| SystemCurve::Circle(cx, cy, r_sq.sqrt()));
    }
    if c.abs() <= EPS && (b.abs() + e.abs()) > EPS {
        return Some(SystemCurve::ExplicitY(a, b, d, e, f));
    }
    if a.abs() <= EPS && b.abs() <= EPS && d.abs() > EPS {
        return Some(SystemCurve::ExplicitX(c, d, e, f));
    }
    None
}

fn extract_quad2(expr: &Expr, x: &SymbolId, y: &SymbolId) -> Option<Quad2> {
    match expr {
        Expr::Int(v) => Some(Quad2::scalar(v.to_i64()? as f64)),
        Expr::Rat(q) => Some(Quad2::scalar(
            (q.numer().to_i64()? as f64) / (q.denom().to_i64()? as f64),
        )),
        Expr::Symbol(s) if s == x => Some(Quad2([0.0, 0.0, 0.0, 1.0, 0.0, 0.0])),
        Expr::Symbol(s) if s == y => Some(Quad2([0.0, 0.0, 0.0, 0.0, 1.0, 0.0])),
        Expr::Add(items) => items.iter().try_fold(Quad2::default(), |acc, it| {
            Some(acc.add(extract_quad2(it, x, y)?))
        }),
        Expr::Mul(items) => items.iter().try_fold(Quad2::scalar(1.0), |acc, it| {
            acc.mul(extract_quad2(it, x, y)?)
        }),
        Expr::Pow(base, exp) => {
            let Expr::Int(n) = exp.as_ref() else {
                return None;
            };
            let b = extract_quad2(base, x, y)?;
            match n.to_i64()? {
                0 => Some(Quad2::scalar(1.0)),
                1 => Some(b),
                2 => b.mul(b),
                _ => None,
            }
        }
        _ => None,
    }
}

impl Quad2 {
    const fn scalar(f: f64) -> Self {
        Self([0.0, 0.0, 0.0, 0.0, 0.0, f])
    }

    fn degree(self) -> u8 {
        let [a, b, c, d, e, _] = self.0;
        if a.abs() > EPS || b.abs() > EPS || c.abs() > EPS {
            2
        } else if d.abs() > EPS || e.abs() > EPS {
            1
        } else {
            0
        }
    }

    fn add(self, rhs: Self) -> Self {
        let mut out = [0.0; 6];
        for (i, slot) in out.iter_mut().enumerate() {
            *slot = self.0[i] + rhs.0[i];
        }
        Self(out)
    }

    fn sub(self, rhs: Self) -> Self {
        let mut out = [0.0; 6];
        for (i, slot) in out.iter_mut().enumerate() {
            *slot = self.0[i] - rhs.0[i];
        }
        Self(out)
    }

    fn mul(self, rhs: Self) -> Option<Self> {
        if self.degree() + rhs.degree() > 2 {
            return None;
        }
        let [a1, b1, c1, d1, e1, f1] = self.0;
        let [a2, b2, c2, d2, e2, f2] = rhs.0;
        Some(Self([
            a1 * f2 + f1 * a2 + d1 * d2,
            b1 * f2 + f1 * b2 + d1 * e2 + e1 * d2,
            c1 * f2 + f1 * c2 + e1 * e2,
            d1 * f2 + f1 * d2,
            e1 * f2 + f1 * e2,
            f1 * f2,
        ]))
    }
}

fn render_curve(
    curve: &SystemCurve,
    style: PlotStrokeDto,
    bounds: (i64, i64, i64, i64),
    markers: &[PlotMarkerDto],
    segments: &mut Vec<PlotSegmentDto>,
    circles: &mut Vec<PlotCircleDto>,
) -> Option<()> {
    let (x_min, x_max, y_min, y_max) = bounds;
    match *curve {
        SystemCurve::Line(d, e, f) if e.abs() <= EPS => {
            let x = to_micros(-f / d)?;
            segments.push(PlotSegmentDto {
                points: vec![PlotPointDto::new(x, y_min), PlotPointDto::new(x, y_max)],
                closed: false,
                style,
            });
        }
        SystemCurve::Line(d, e, f) => {
            sample_explicit_y(
                (0.0, 0.0, d, e, f),
                style,
                (x_min, x_max),
                markers,
                segments,
            );
        }
        SystemCurve::Circle(cx, cy, r) => circles.push(PlotCircleDto {
            cx_micros: to_micros(cx)?,
            cy_micros: to_micros(cy)?,
            radius_micros: to_micros(r)?,
            style,
        }),
        SystemCurve::ExplicitY(a, b, d, e, f) => {
            if b.abs() > EPS
                && let Some(pole) = to_micros(-e / b)
                && pole > x_min
                && pole < x_max
            {
                segments.push(PlotSegmentDto {
                    points: vec![
                        PlotPointDto::new(pole, y_min),
                        PlotPointDto::new(pole, y_max),
                    ],
                    closed: false,
                    style: PlotStrokeDto::Asymptote,
                });
            }
            sample_explicit_y((a, b, d, e, f), style, (x_min, x_max), markers, segments);
        }
        SystemCurve::ExplicitX(c, d, e, f) => {
            sample_explicit_x((c, d, e, f), style, (y_min, y_max), markers, segments);
        }
    }
    Some(())
}

fn sample_explicit_y(
    coeffs: (f64, f64, f64, f64, f64),
    style: PlotStrokeDto,
    range: (i64, i64),
    markers: &[PlotMarkerDto],
    out: &mut Vec<PlotSegmentDto>,
) {
    let (a, b, d, e, f) = coeffs;
    let pole = (b.abs() > EPS).then(|| to_micros(-e / b)).flatten();
    let xs = grid_with_pins(range.0, range.1, markers.iter().map(|m| m.x_micros), pole);
    let mut cur: Vec<PlotPointDto> = Vec::new();
    for x_m in xs {
        if pole.is_some_and(|p| p == x_m)
            || cur
                .last()
                .is_some_and(|prev| pole.is_some_and(|p| prev.x_micros < p && p < x_m))
        {
            flush(out, &mut cur, style);
            if pole == Some(x_m) {
                continue;
            }
        }
        let x = from_micros(x_m);
        let denom = b * x + e;
        let Some(y_m) = (denom.abs() > 1e-9)
            .then(|| to_micros(-(a * x * x + d * x + f) / denom))
            .flatten()
            .filter(|y| y.abs() <= MAX_ABS_COORD)
        else {
            flush(out, &mut cur, style);
            continue;
        };
        if cur
            .last()
            .is_some_and(|prev| (y_m - prev.y_micros).abs() > JUMP_LIMIT)
        {
            flush(out, &mut cur, style);
        }
        cur.push(PlotPointDto::new(x_m, y_m));
    }
    flush(out, &mut cur, style);
}

fn sample_explicit_x(
    coeffs: (f64, f64, f64, f64),
    style: PlotStrokeDto,
    range: (i64, i64),
    markers: &[PlotMarkerDto],
    out: &mut Vec<PlotSegmentDto>,
) {
    let (c, d, e, f) = coeffs;
    let ys = grid_with_pins(range.0, range.1, markers.iter().map(|m| m.y_micros), None);
    let mut cur: Vec<PlotPointDto> = Vec::new();
    for y_m in ys {
        let y = from_micros(y_m);
        let Some(x_m) =
            to_micros(-(c * y * y + e * y + f) / d).filter(|x| x.abs() <= MAX_ABS_COORD)
        else {
            flush(out, &mut cur, style);
            continue;
        };
        cur.push(PlotPointDto::new(x_m, y_m));
    }
    flush(out, &mut cur, style);
}

fn grid_with_pins(
    lo: i64,
    hi: i64,
    pins: impl Iterator<Item = i64>,
    pole: Option<i64>,
) -> Vec<i64> {
    let steps = CURVE_SAMPLES as i64;
    let mut xs: Vec<i64> = (0..=steps)
        .map(|i| lo + (i128::from(hi - lo) * i128::from(i) / i128::from(steps)) as i64)
        .collect();
    xs.extend(pins.filter(|&p| p >= lo && p <= hi));
    if let Some(p) = pole
        && p > lo
        && p < hi
    {
        let eps = ((hi - lo) / 2_000).max(1_000);
        xs.extend(
            [p - eps, p + eps]
                .into_iter()
                .filter(|&x| x >= lo && x <= hi),
        );
    }
    xs.sort_unstable();
    xs.dedup();
    xs
}

fn flush(out: &mut Vec<PlotSegmentDto>, cur: &mut Vec<PlotPointDto>, style: PlotStrokeDto) {
    if cur.len() >= 2 {
        out.push(PlotSegmentDto {
            points: std::mem::take(cur),
            closed: false,
            style,
        });
    } else {
        cur.clear();
    }
}

fn system_title(locale: LocaleDto) -> String {
    locale
        .pick([
            "System Graph",
            "График системы",
            "Gráfica del sistema",
            "Graphique du système",
            "Systemgraph",
            "الرسم البياني للنظام",
            "方程组图像",
            "Gráfico do sistema",
        ])
        .to_owned()
}
