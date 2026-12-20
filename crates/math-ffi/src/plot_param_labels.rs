//! Localized titles and regime captions for parametric exploration plots.

use crate::dto::LocaleDto;

const TITLE_PARAM: [&str; 8] = [
    "Parameter Exploration",
    "Исследование параметра",
    "Exploración del parámetro",
    "Exploration du paramètre",
    "Parameter-Erkundung",
    "استكشاف المعامل",
    "参数探索",
    "Exploração do parâmetro",
];

const REGIME_IDENTITY: [&str; 8] = [
    "Degenerate: infinitely many solutions",
    "Вырожденный случай: бесконечно много решений",
    "Caso degenerado: infinitas soluciones",
    "Cas dégénéré : une infinité de solutions",
    "Entarteter Fall: unendlich viele Lösungen",
    "حالة خاصة: عدد لا نهائي من الحلول",
    "退化情形：无穷多解",
    "Caso degenerado: infinitas soluções",
];

const REGIME_NO_SOL_DEGEN: [&str; 8] = [
    "Degenerate: no solution",
    "Вырожденный случай: нет решений",
    "Caso degenerado: sin solución",
    "Cas dégénéré : aucune solution",
    "Entarteter Fall: keine Lösung",
    "حالة خاصة: لا يوجد حل",
    "退化情形：无解",
    "Caso degenerado: sem solução",
];

const REGIME_NO_ROOTS: [&str; 8] = [
    "No real roots",
    "Нет вещественных корней",
    "Sin raíces reales",
    "Aucune racine réelle",
    "Keine reellen Nullstellen",
    "لا توجد جذور حقيقية",
    "无实根",
    "Sem raízes reais",
];

const REGIME_DOUBLE: [&str; 8] = [
    "1 double root",
    "1 кратный корень",
    "1 raíz doble",
    "1 racine double",
    "1 doppelte Nullstelle",
    "جذر مزدوج واحد",
    "1 个重根",
    "1 raiz dupla",
];

const REGIME_ONE_DEGEN: [&str; 8] = [
    "Degenerate: 1 real root",
    "Вырожденный случай: 1 корень",
    "Caso degenerado: 1 raíz real",
    "Cas dégénéré : 1 racine réelle",
    "Entarteter Fall: 1 reelle Nullstelle",
    "حالة خاصة: جذر حقيقي واحد",
    "退化情形：1 个实根",
    "Caso degenerado: 1 raiz real",
];

const REGIME_ONE: [&str; 8] = [
    "1 real root",
    "1 вещественный корень",
    "1 raíz real",
    "1 racine réelle",
    "1 reelle Nullstelle",
    "جذر حقيقي واحد",
    "1 个实根",
    "1 raiz real",
];

pub(crate) fn parametric_title(locale: LocaleDto) -> String {
    locale.pick(TITLE_PARAM).to_owned()
}

pub(crate) fn regime_identity(locale: LocaleDto) -> String {
    locale.pick(REGIME_IDENTITY).to_owned()
}

pub(crate) fn regime_none(critical: bool, locale: LocaleDto) -> String {
    locale
        .pick(if critical {
            REGIME_NO_SOL_DEGEN
        } else {
            REGIME_NO_ROOTS
        })
        .to_owned()
}

pub(crate) fn regime_double(locale: LocaleDto) -> String {
    locale.pick(REGIME_DOUBLE).to_owned()
}

pub(crate) fn regime_one(critical: bool, locale: LocaleDto) -> String {
    locale
        .pick(if critical {
            REGIME_ONE_DEGEN
        } else {
            REGIME_ONE
        })
        .to_owned()
}

const REGIME_UNIQUE_SYS: [&str; 8] = [
    "Unique intersection",
    "Единственное пересечение",
    "Intersección única",
    "Intersection unique",
    "Eindeutiger Schnittpunkt",
    "تقاطع وحيد",
    "唯一交点",
    "Interseção única",
];

pub(crate) fn regime_unique_system(locale: LocaleDto) -> String {
    locale.pick(REGIME_UNIQUE_SYS).to_owned()
}

pub(crate) fn regime_many(count: usize, locale: LocaleDto) -> String {
    let ru = if (2..=4).contains(&(count % 10)) && !(12..=14).contains(&(count % 100)) {
        "вещественных корня"
    } else {
        "вещественных корней"
    };
    let suffix = locale.pick([
        "real roots",
        ru,
        "raíces reales",
        "racines réelles",
        "reelle Nullstellen",
        "جذور حقيقية",
        "个实根",
        "raízes reais",
    ]);
    format!("{count} {suffix}")
}
