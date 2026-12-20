//! Deterministic Left, Midpoint, and Right Riemann-sum snapshot overlays for definite integrals.
//!
//! Approximations are explicitly marked with `≈` and strictly separated from the
//! proved exact symbolic answer; moving the slider never modifies the solution.

use math_core::ast::{Answer, Expr, SymbolId};
use math_core::num::fixed_eval;

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotMarkerDto, PlotParamSliderDto, PlotParamSnapshotDto, PlotPointDto,
    PlotSegmentDto, PlotShadedRegionDto, PlotStrokeDto,
};
use crate::plot_builder::{MAX_ABS_COORD, from_micros};

const EXACT_CHIP: [&str; 8] = [
    "Exact",
    "Точно",
    "Exacto",
    "Exact",
    "Exakt",
    "دقيق",
    "精确",
    "Exato",
];
const LEFT_LABEL: [&str; 8] = [
    "Left",
    "Слева",
    "Izquierda",
    "Gauche",
    "Links",
    "يسار",
    "左矩形",
    "Esquerda",
];
const MID_LABEL: [&str; 8] = [
    "Midpoint",
    "Середина",
    "Punto medio",
    "Point milieu",
    "Mittelpunkt",
    "منتصف",
    "中点",
    "Ponto médio",
];
const RIGHT_LABEL: [&str; 8] = [
    "Right",
    "Справа",
    "Derecha",
    "Droite",
    "Rechts",
    "يمين",
    "右矩形",
    "Direita",
];

#[derive(Clone, Copy)]
enum RiemannRule {
    Left,
    Midpoint,
    Right,
}

impl RiemannRule {
    fn chip(self, n: i64) -> String {
        let prefix = match self {
            Self::Left => "L",
            Self::Midpoint => "M",
            Self::Right => "R",
        };
        let sub = match n {
            4 => "₄",
            8 => "₈",
            _ => "",
        };
        if sub.is_empty() {
            format!("{prefix}{n}")
        } else {
            format!("{prefix}{sub}")
        }
    }

    fn label(self, locale: LocaleDto) -> &'static str {
        match self {
            Self::Left => locale.pick(LEFT_LABEL),
            Self::Midpoint => locale.pick(MID_LABEL),
            Self::Right => locale.pick(RIGHT_LABEL),
        }
    }
}

/// Inputs required to construct a Riemann-sum exploration slider on a definite-area plot.
pub(crate) struct RiemannContext<'a> {
    pub(crate) body: &'a Expr,
    pub(crate) var: &'a SymbolId,
    pub(crate) a: i64,
    pub(crate) b: i64,
    pub(crate) signed_sign: i64,
    pub(crate) is_geometric_area: bool,
    pub(crate) curve_segments: &'a [PlotSegmentDto],
    pub(crate) exact_shaded: &'a [PlotShadedRegionDto],
    pub(crate) markers: &'a [PlotMarkerDto],
    pub(crate) answer: &'a Answer,
    pub(crate) locale: LocaleDto,
}

/// Builds discrete `L₄, M₄, R₄, L₈, M₈, R₈, Exact` snapshots when all sample bars are finite.
#[must_use]
pub(crate) fn build_riemann_slider(ctx: &RiemannContext<'_>) -> Option<PlotParamSliderDto> {
    let specs = [
        (RiemannRule::Left, 4_i64),
        (RiemannRule::Midpoint, 4_i64),
        (RiemannRule::Right, 4_i64),
        (RiemannRule::Left, 8_i64),
        (RiemannRule::Midpoint, 8_i64),
        (RiemannRule::Right, 8_i64),
    ];
    let mut snapshots = Vec::with_capacity(specs.len() + 1);
    for (rule, n) in specs {
        snapshots.push(build_rule_snapshot(ctx, rule, n)?);
    }
    let exact_chip = ctx.locale.pick(EXACT_CHIP);
    let exact_regime = match ctx.answer {
        Answer::Expr(expr) => format!("{exact_chip} = {expr}"),
        _ => exact_chip.to_owned(),
    };
    snapshots.push(PlotParamSnapshotDto {
        param_value_label: exact_chip.to_owned(),
        regime_label: exact_regime,
        segments: ctx.curve_segments.to_vec(),
        markers: ctx.markers.to_vec(),
        shaded: Some(ctx.exact_shaded.to_vec()),
        critical: true,
    });
    let default_index = u32::try_from(snapshots.len() - 1).unwrap_or(0);
    Some(PlotParamSliderDto {
        param_name: "n".to_owned(),
        default_index,
        snapshots,
    })
}

fn build_rule_snapshot(
    ctx: &RiemannContext<'_>,
    rule: RiemannRule,
    n: i64,
) -> Option<PlotParamSnapshotDto> {
    let mut rects = Vec::with_capacity(usize::try_from(n).ok()?);
    let mut segments = Vec::with_capacity(ctx.curve_segments.len() + usize::try_from(n).ok()?);
    let mut area_micro_sq: i128 = 0;

    for i in 0..n {
        let x0 = ctx.a + (i128::from(ctx.b - ctx.a) * i128::from(i) / i128::from(n)) as i64;
        let x1 = ctx.a + (i128::from(ctx.b - ctx.a) * i128::from(i + 1) / i128::from(n)) as i64;
        let sample_x = match rule {
            RiemannRule::Left => x0,
            RiemannRule::Midpoint => x0 + (x1 - x0) / 2,
            RiemannRule::Right => x1,
        };
        let height = fixed_eval::eval(ctx.body, ctx.var, sample_x).ok()?;
        if height.abs() > MAX_ABS_COORD {
            return None;
        }
        let width = i128::from(x1 - x0);
        let contrib = if ctx.is_geometric_area {
            i128::from(height.abs()) * width
        } else {
            i128::from(height) * width * i128::from(ctx.signed_sign)
        };
        area_micro_sq += contrib;

        let poly = vec![
            PlotPointDto::new(x0, 0),
            PlotPointDto::new(x0, height),
            PlotPointDto::new(x1, height),
            PlotPointDto::new(x1, 0),
        ];
        rects.push(PlotShadedRegionDto {
            polygon: poly.clone(),
            positive: height >= 0,
        });
        segments.push(PlotSegmentDto {
            points: poly,
            closed: true,
            style: PlotStrokeDto::Secondary,
        });
    }

    // Draw curve segments last so the exact integrand stays crisp over rectangle outlines.
    segments.extend(ctx.curve_segments.iter().cloned());
    let approx_micros = (area_micro_sq / i128::from(PLOT_MICRO_SCALE)) as i64;
    let approx_text = format_approx(approx_micros);
    Some(PlotParamSnapshotDto {
        param_value_label: rule.chip(n),
        regime_label: format!("{} (n={n}) ≈ {approx_text}", rule.label(ctx.locale)),
        segments,
        markers: ctx.markers.to_vec(),
        shaded: Some(rects),
        critical: false,
    })
}

fn format_approx(micros: i64) -> String {
    let val = from_micros(micros);
    let rounded = format!("{val:.3}");
    let trimmed = rounded.trim_end_matches('0').trim_end_matches('.');
    if trimmed == "-0" || trimmed.is_empty() {
        "0".to_owned()
    } else {
        trimmed.to_owned()
    }
}
