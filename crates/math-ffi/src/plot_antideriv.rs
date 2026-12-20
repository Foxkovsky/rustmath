//! 2D antiderivative family plots (`F(x) + C` with constant slider `C` and integrand `f(x)`).

use math_core::ast::{Expr, Report, Solution, SymbolId};
use math_core::num::fixed_eval;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto,
    PlotParamSliderDto, PlotParamSnapshotDto, PlotPointDto, PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_builder::{MAX_ABS_COORD, from_micros, proved_last_step, viewport_from_points};
use crate::plot_sampling::sample_curve;

const ANTIDERIV_TITLE: [&str; 8] = [
    "Antiderivative Family F(x) + C",
    "Семейство первообразных F(x) + C",
    "Familia de primitivas F(x) + C",
    "Famille de primitives F(x) + C",
    "Stammfunktionsschar F(x) + C",
    "عائلة الدوال الأصلية F(x) + C",
    "原函数族 F(x) + C",
    "Família de primitivas F(x) + C",
];

const SHIFT_SUMMARY: [&str; 8] = [
    "Vertical shift C (slope = f(x))",
    "Вертикальный сдвиг C (наклон = f(x))",
    "Desplazamiento vertical C (pendiente = f(x))",
    "Décalage vertical C (pente = f(x))",
    "Vertikale Verschiebung C (Steigung = f(x))",
    "إزاحة رأسية C (الميل = f(x))",
    "竖直平移 C（斜率 = f(x)）",
    "Deslocamento vertical C (inclinação = f(x))",
];

const C_VALUES: [i64; 5] = [-2, -1, 0, 1, 2];

/// Builds a 2D family plot of `F(x) + C` alongside `f(x)` for single-variable indefinite integrals.
#[must_use]
pub(crate) fn build_antideriv_plot(
    solution: &Solution,
    report: &Report,
    primitive: &Expr,
    var: &SymbolId,
    constant: &SymbolId,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let Expr::Integral {
        body, bounds: None, ..
    } = &solution.problem
    else {
        return None;
    };
    if body.free_symbols().iter().any(|s| s != var)
        || primitive.free_symbols().iter().any(|s| s != var)
    {
        return None;
    }
    let half = 5 * PLOT_MICRO_SCALE / 2;
    let range = (-half, half);
    let base_prim = sample_curve(primitive, var, range, 120, &[], &[]);
    if base_prim.is_empty() {
        return None;
    }
    let integrand_segs = recolor(
        sample_curve(body, var, range, 120, &[], &[]),
        PlotStrokeDto::Secondary,
    );
    let last_step = proved_last_step(solution, report);
    let snapshots = build_family_snapshots(
        primitive,
        var,
        constant,
        &base_prim,
        &integrand_segs,
        last_step,
        locale,
    );
    assemble_antideriv_plot(var, constant, snapshots, locale)
}

fn build_family_snapshots(
    primitive: &Expr,
    var: &SymbolId,
    constant: &SymbolId,
    base_prim: &[PlotSegmentDto],
    integrand_segs: &[PlotSegmentDto],
    last_step: Option<u32>,
    locale: LocaleDto,
) -> Vec<PlotParamSnapshotDto> {
    let anchor_x = pick_anchor_x(primitive, var);
    let anchor_y = anchor_x.and_then(|x| {
        fixed_eval::eval(primitive, var, x)
            .ok()
            .filter(|v| v.abs() <= MAX_ABS_COORD / 2)
    });
    let mut out = Vec::with_capacity(C_VALUES.len());
    for c_int in C_VALUES {
        let mut segments = integrand_segs.to_vec();
        for other_c in C_VALUES {
            if other_c != c_int {
                segments.extend(shift_segments(
                    base_prim,
                    other_c * PLOT_MICRO_SCALE,
                    PlotStrokeDto::Guide,
                ));
            }
        }
        segments.extend(shift_segments(
            base_prim,
            c_int * PLOT_MICRO_SCALE,
            PlotStrokeDto::Primary,
        ));
        let mut markers = Vec::new();
        if let (Some(ax), Some(ay)) = (anchor_x, anchor_y) {
            let shifted_y = ay.saturating_add(c_int * PLOT_MICRO_SCALE);
            if shifted_y.abs() <= MAX_ABS_COORD {
                let label = format!(
                    "F({}) + ({c_int}) = {:.2}",
                    ax / PLOT_MICRO_SCALE,
                    from_micros(shifted_y)
                );
                markers.push(PlotMarkerDto {
                    x_micros: ax,
                    y_micros: shifted_y,
                    label,
                    kind: PlotMarkerKindDto::Vertex,
                    step_index: last_step,
                    open: false,
                });
            }
        }
        out.push(PlotParamSnapshotDto {
            param_value_label: format!("{} = {c_int}", constant.as_str()),
            regime_label: locale.pick(SHIFT_SUMMARY).to_owned(),
            segments,
            shaded: None,
            markers,
            critical: c_int == 0,
        });
    }
    out
}

fn assemble_antideriv_plot(
    var: &SymbolId,
    constant: &SymbolId,
    snapshots: Vec<PlotParamSnapshotDto>,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let default_idx = C_VALUES.iter().position(|&v| v == 0)?;
    let default_snap = snapshots.get(default_idx)?;
    let mut pts = Vec::new();
    for snap in &snapshots {
        for seg in &snap.segments {
            pts.extend(seg.points.iter().copied());
        }
    }
    let (x_min, x_max, y_min, y_max) = viewport_from_points(&pts, 3 * PLOT_MICRO_SCALE);
    let y_cap = 12 * PLOT_MICRO_SCALE;
    let y_min = y_min.max(-y_cap);
    let y_max = y_max.min(y_cap);
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(ANTIDERIV_TITLE).to_owned(),
        x_label: var.as_str().to_owned(),
        y_label: "y".to_owned(),
        x_min_micros: x_min,
        x_max_micros: x_max,
        y_min_micros: y_min,
        y_max_micros: y_max,
        equal_aspect: false,
        segments: default_snap.segments.clone(),
        shaded: Vec::new(),
        markers: default_snap.markers.clone(),
        vectors: Vec::new(),
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider: Some(PlotParamSliderDto {
            param_name: constant.as_str().to_owned(),
            default_index: u32::try_from(default_idx).ok()?,
            snapshots,
        }),
    })
}

fn pick_anchor_x(primitive: &Expr, var: &SymbolId) -> Option<i64> {
    [
        0_i64,
        PLOT_MICRO_SCALE,
        -PLOT_MICRO_SCALE,
        2 * PLOT_MICRO_SCALE,
    ]
    .into_iter()
    .find(|&candidate| {
        fixed_eval::eval(primitive, var, candidate).is_ok_and(|y| y.abs() <= MAX_ABS_COORD / 2)
    })
}

fn shift_segments(
    base: &[PlotSegmentDto],
    dy_micros: i64,
    style: PlotStrokeDto,
) -> Vec<PlotSegmentDto> {
    base.iter()
        .filter_map(|seg| {
            let points: Vec<PlotPointDto> = seg
                .points
                .iter()
                .filter_map(|p| {
                    let y = p.y_micros.saturating_add(dy_micros);
                    (y.abs() <= MAX_ABS_COORD).then_some(PlotPointDto::new(p.x_micros, y))
                })
                .collect();
            (points.len() >= 2).then_some(PlotSegmentDto {
                points,
                closed: false,
                style,
            })
        })
        .collect()
}

fn recolor(mut segs: Vec<PlotSegmentDto>, style: PlotStrokeDto) -> Vec<PlotSegmentDto> {
    for seg in &mut segs {
        seg.style = style;
    }
    segs
}
