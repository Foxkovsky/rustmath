//! Discrete probability / Pascal-row PMF & CDF plots for binomial combinatorics.

use math_core::ast::{Answer, Expr, FuncKind, Report, Solution};

use crate::dto::LocaleDto;
use crate::dto_plot::{
    PLOT_MICRO_SCALE, PlotDataDto, PlotKindDto, PlotMarkerDto, PlotMarkerKindDto, PlotPointDto,
    PlotSegmentDto, PlotStrokeDto,
};
use crate::plot_builder::proved_last_step;

const BINOMIAL_TITLE: [&str; 8] = [
    "Binomial Distribution (PMF & CDF)",
    "Биномиальное распределение (PMF и CDF)",
    "Distribución binomial (PMF y CDF)",
    "Distribution binomiale (PMF et CDF)",
    "Binomialverteilung (PMF & CDF)",
    "التوزيع ذو الحدين",
    "二项分布（概率与累积分布）",
    "Distribuição binomial (PMF e CDF)",
];

const PASCAL_ROW_TITLE: [&str; 8] = [
    "Pascal Row & Binomial Coefficients",
    "Строка Паскаля и биномиальные коэффициенты",
    "Fila de Pascal y coeficientes binomiales",
    "Ligne de Pascal et coefficients binomiaux",
    "Pascal-Zeile und Binomialkoeffizienten",
    "صف باسكال ومعاملات ذات الحدين",
    "杨辉三角行与二项式系数",
    "Linha de Pascal e coeficientes binomiais",
];

/// Builds a discrete PMF stem + CDF plot for `C(n, k)` (`1 <= n <= 16`, `0 <= k <= n`).
#[must_use]
pub(crate) fn build_combinatorics_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let Expr::Func(FuncKind::Choose, args) = &solution.problem else {
        return None;
    };
    let [n_expr, k_expr] = args.as_slice() else {
        return None;
    };
    let (n, k) = (small_u32(n_expr)?, small_u32(k_expr)?);
    if !(1..=16).contains(&n) || k > n {
        return None;
    }
    let Answer::Expr(ans_expr) = &solution.answer else {
        return None;
    };
    let (segments, selected_y) = build_pmf_cdf_segments(n, k);
    let last_step = proved_last_step(solution, report);
    let markers = vec![PlotMarkerDto {
        x_micros: i64::from(k) * PLOT_MICRO_SCALE,
        y_micros: selected_y,
        label: format!("C({n}, {k}) = {ans_expr}"),
        kind: PlotMarkerKindDto::Vertex,
        step_index: last_step,
        open: false,
    }];
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(BINOMIAL_TITLE).to_owned(),
        x_label: "k".to_owned(),
        y_label: "P".to_owned(),
        x_min_micros: -PLOT_MICRO_SCALE,
        x_max_micros: (i64::from(n) + 1) * PLOT_MICRO_SCALE,
        y_min_micros: -PLOT_MICRO_SCALE / 10,
        y_max_micros: (11 * PLOT_MICRO_SCALE) / 10,
        equal_aspect: false,
        segments,
        shaded: Vec::new(),
        markers,
        vectors: Vec::new(),
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider: None,
    })
}

/// Builds a Pascal-row PMF/CDF plot for `(u + v)^n` (`1 <= n <= 16`) binomial expansions.
#[must_use]
pub(crate) fn build_binomial_expansion_plot(
    solution: &Solution,
    report: &Report,
    locale: LocaleDto,
) -> Option<PlotDataDto> {
    let Expr::Pow(_, exp_expr) = &solution.problem else {
        return None;
    };
    let n = small_u32(exp_expr)?;
    if !(1..=16).contains(&n) {
        return None;
    }
    let mid = n / 2;
    let peak_coeff = binomial_u64(n, mid);
    let (segments, selected_y) = build_pmf_cdf_segments(n, mid);
    let last_step = proved_last_step(solution, report);
    let markers = vec![PlotMarkerDto {
        x_micros: i64::from(mid) * PLOT_MICRO_SCALE,
        y_micros: selected_y,
        label: format!("C({n}, {mid}) = {peak_coeff}"),
        kind: PlotMarkerKindDto::Vertex,
        step_index: last_step,
        open: false,
    }];
    Some(PlotDataDto {
        kind: PlotKindDto::Function,
        title: locale.pick(PASCAL_ROW_TITLE).to_owned(),
        x_label: "k".to_owned(),
        y_label: "P".to_owned(),
        x_min_micros: -PLOT_MICRO_SCALE,
        x_max_micros: (i64::from(n) + 1) * PLOT_MICRO_SCALE,
        y_min_micros: -PLOT_MICRO_SCALE / 10,
        y_max_micros: (11 * PLOT_MICRO_SCALE) / 10,
        equal_aspect: false,
        segments,
        shaded: Vec::new(),
        markers,
        vectors: Vec::new(),
        circles: Vec::new(),
        intervals: Vec::new(),
        param_slider: None,
    })
}

fn build_pmf_cdf_segments(n: u32, k: u32) -> (Vec<PlotSegmentDto>, i64) {
    let total = 1_u64 << n;
    let mut segments = Vec::new();
    // The CDF is constant between consecutive integers, including both tails.
    let mut cdf_points = vec![
        PlotPointDto::new(-PLOT_MICRO_SCALE, 0),
        PlotPointDto::new(0, 0),
    ];
    let mut cdf_acc: u64 = 0;
    let mut selected_y: i64 = 0;
    for j in 0..=n {
        let c_nj = binomial_u64(n, j);
        cdf_acc += c_nj;
        let x_m = i64::from(j) * PLOT_MICRO_SCALE;
        let pmf_m = scaled_prob(c_nj, total);
        let cdf_m = scaled_prob(cdf_acc, total);
        if j == k {
            selected_y = pmf_m;
        }
        segments.push(PlotSegmentDto {
            points: vec![PlotPointDto::new(x_m, 0), PlotPointDto::new(x_m, pmf_m)],
            closed: false,
            style: PlotStrokeDto::Primary,
        });
        cdf_points.push(PlotPointDto::new(x_m, cdf_m));
        cdf_points.push(PlotPointDto::new(x_m + PLOT_MICRO_SCALE, cdf_m));
    }
    segments.push(PlotSegmentDto {
        points: cdf_points,
        closed: false,
        style: PlotStrokeDto::Secondary,
    });
    (segments, selected_y)
}

fn small_u32(expr: &Expr) -> Option<u32> {
    let Expr::Int(v) = expr else {
        return None;
    };
    u32::try_from(v.to_i64()?).ok()
}

fn binomial_u64(n: u32, k: u32) -> u64 {
    let r = k.min(n - k);
    let mut acc: u64 = 1;
    for i in 1..=r {
        acc = acc * u64::from(n - r + i) / u64::from(i);
    }
    acc
}

fn scaled_prob(num: u64, den: u64) -> i64 {
    let scaled = (u128::from(num) * u128::from(PLOT_MICRO_SCALE as u64) + u128::from(den) / 2)
        / u128::from(den);
    i64::try_from(scaled).unwrap_or(PLOT_MICRO_SCALE)
}
