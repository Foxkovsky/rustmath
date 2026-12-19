//! Localized M4 label text for the answer renderers.

use crate::Locale;
use math_core::{Asymptote, Completeness, ConicKind, ConvergenceVerdict, OdeForm, SeriesTestKind};

pub(super) struct Label([&'static str; 8]);

impl Label {
    pub(super) fn get(&self, locale: Locale) -> &'static str {
        self.0[match locale {
            Locale::En => 0,
            Locale::Ru => 1,
            Locale::Es => 2,
            Locale::Fr => 3,
            Locale::De => 4,
            Locale::Ar => 5,
            Locale::Zh => 6,
            Locale::Pt => 7,
        }]
    }
}

// Columns: English, Russian, Spanish, French, German, Arabic, Simplified Chinese, Brazilian Portuguese.
#[rustfmt::skip]
impl Label {
    pub(super) const MODULUS: Self = Self(["modulus", "модуль", "módulo", "module", "Betrag", "المقياس", "模", "módulo"]);
    pub(super) const ARGUMENT: Self = Self(["argument", "аргумент", "argumento", "argument", "Argument", "السعة", "辐角", "argumento"]);
    pub(super) const POLAR: Self = Self(["polar", "полярная", "forma polar", "forme polaire", "Polarform", "الصيغة القطبية", "极坐标形式", "forma polar"]);
    pub(super) const EXPONENTIAL: Self = Self(["exponential", "показательная", "forma exponencial", "forme exponentielle", "Exponentialform", "الصيغة الأسية", "指数形式", "forma exponencial"]);
    pub(super) const RADIUS: Self = Self(["radius", "радиус", "radio", "rayon", "Radius", "نصف القطر", "半径", "raio"]);
    pub(super) const SUM: Self = Self(["sum", "сумма", "suma", "somme", "Summe", "المجموع", "和", "soma"]);
    pub(super) const NUMERIC: Self = Self(["numerically checked", "проверено численно", "verificado numéricamente", "vérification numérique effectuée", "numerisch überprüft", "تم التحقق عدديًا", "已进行数值检验", "verificado numericamente"]);
    pub(super) const LEFT: Self = Self(["converges absolutely in the interior and conditionally at the left endpoint", "внутри интервала сходится абсолютно, на левом конце условно", "converge absolutamente en el interior del intervalo y condicionalmente en el extremo izquierdo", "convergence absolue à l’intérieur de l’intervalle et conditionnelle à l’extrémité gauche", "im Inneren des Intervalls absolut und am linken Randpunkt bedingt konvergent", "تتقارب تقاربًا مطلقًا داخل الفترة وشرطيًا عند الطرف الأيسر", "在区间内部绝对收敛，在左端点条件收敛", "converge absolutamente no interior do intervalo e condicionalmente na extremidade esquerda"]);
    pub(super) const RIGHT: Self = Self(["converges absolutely in the interior and conditionally at the right endpoint", "внутри интервала сходится абсолютно, на правом конце условно", "converge absolutamente en el interior del intervalo y condicionalmente en el extremo derecho", "convergence absolue à l’intérieur de l’intervalle et conditionnelle à l’extrémité droite", "im Inneren des Intervalls absolut und am rechten Randpunkt bedingt konvergent", "تتقارب تقاربًا مطلقًا داخل الفترة وشرطيًا عند الطرف الأيمن", "在区间内部绝对收敛，在右端点条件收敛", "converge absolutamente no interior do intervalo e condicionalmente na extremidade direita"]);
    pub(super) const ABSOLUTE: Self = Self(["converges absolutely", "сходится абсолютно", "converge absolutamente", "convergence absolue", "absolut konvergent", "تتقارب تقاربًا مطلقًا", "绝对收敛", "converge absolutamente"]);
    pub(super) const CONDITIONAL: Self = Self(["converges conditionally", "сходится условно", "converge condicionalmente", "convergence conditionnelle", "bedingt konvergent", "تتقارب تقاربًا شرطيًا", "条件收敛", "converge condicionalmente"]);
    pub(super) const DIVERGES: Self = Self(["diverges", "расходится", "diverge", "divergence", "divergent", "تتباعد", "发散", "diverge"]);
    pub(super) const UNKNOWN_VERDICT: Self = Self(["unknown verdict", "неизвестный результат", "resultado desconocido", "résultat inconnu", "unbekanntes Ergebnis", "نتيجة غير معروفة", "结果未知", "resultado desconhecido"]);
    pub(super) const FINITE: Self = Self(["direct finite sum", "прямая конечная сумма", "suma finita directa", "somme finie directe", "direkte endliche Summe", "جمع منتهٍ مباشر", "有限项直接求和", "soma finita direta"]);
    pub(super) const TELESCOPING: Self = Self(["telescoping sum", "телескопическая сумма", "suma telescópica", "somme télescopique", "Teleskopsumme", "مجموع تلسكوبي", "裂项相消求和", "soma telescópica"]);
    pub(super) const GEOMETRIC: Self = Self(["geometric series", "геометрический ряд", "serie geométrica", "série géométrique", "geometrische Reihe", "متسلسلة هندسية", "等比级数", "série geométrica"]);
    pub(super) const P_SERIES: Self = Self(["p-series", "обобщённый гармонический ряд", "serie p", "série de Riemann", "verallgemeinerte harmonische Reihe", "متسلسلة من نوع p", "p 级数", "série p"]);
    pub(super) const NTH_TERM: Self = Self(["nth-term divergence", "расходимость по общему члену", "criterio de divergencia del término general", "divergence par le terme général", "Divergenzkriterium für das n-te Glied", "اختبار التباعد بالحد العام", "通项判别法（发散）", "teste de divergência pelo termo geral"]);
    pub(super) const RATIO: Self = Self(["ratio test", "признак Даламбера", "criterio del cociente", "critère de d’Alembert", "Quotientenkriterium", "اختبار النسبة", "比值判别法", "teste da razão"]);
    pub(super) const ROOT: Self = Self(["root test", "радикальный признак Коши", "criterio de la raíz", "critère de Cauchy", "Wurzelkriterium", "اختبار الجذر", "根值判别法", "teste da raiz"]);
    pub(super) const LEIBNIZ: Self = Self(["Leibniz test", "признак Лейбница", "criterio de Leibniz", "critère de Leibniz", "Leibniz-Kriterium", "اختبار لايبنتس", "莱布尼茨判别法", "teste de Leibniz"]);
    pub(super) const COMPARISON: Self = Self(["limit comparison", "предельный признак сравнения", "comparación por el límite", "comparaison par passage à la limite", "Grenzwertvergleichskriterium", "اختبار المقارنة بالنهاية", "极限比较判别法", "comparação pelo limite"]);
    pub(super) const INTEGRAL: Self = Self(["integral test", "интегральный признак", "criterio de la integral", "critère intégral", "Integralkriterium", "اختبار التكامل", "积分判别法", "teste da integral"]);
    pub(super) const UNKNOWN_TEST: Self = Self(["unknown test", "неизвестный признак", "criterio desconocido", "critère inconnu", "unbekanntes Kriterium", "اختبار غير معروف", "判别法未知", "teste desconhecido"]);
    pub(super) const EIGENVALUE: Self = Self(["eigenvalue", "собственное значение", "valor propio", "valeur propre", "Eigenwert", "القيمة الذاتية", "特征值", "autovalor"]);
    pub(super) const MULTIPLICITY: Self = Self(["multiplicity", "кратность", "multiplicidad", "multiplicité", "Vielfachheit", "التعدد", "重数", "multiplicidade"]);
    pub(super) const VECTORS: Self = Self(["vectors", "векторы", "vectores", "vecteurs", "Vektoren", "المتجهات", "向量", "vetores"]);
    pub(super) const CHAR_POLY: Self = Self(["char_poly", "хар. многочлен", "polinomio característico", "polynôme caractéristique", "charakteristisches Polynom", "كثير الحدود المميز", "特征多项式", "polinômio característico"]);
    pub(super) const CIRCLE: Self = Self(["circle", "окружность", "circunferencia", "cercle", "Kreis", "دائرة", "圆", "circunferência"]);
    pub(super) const ELLIPSE: Self = Self(["ellipse", "эллипс", "elipse", "ellipse", "Ellipse", "قطع ناقص", "椭圆", "elipse"]);
    pub(super) const PARABOLA: Self = Self(["parabola", "парабола", "parábola", "parabole", "Parabel", "قطع مكافئ", "抛物线", "parábola"]);
    pub(super) const HYPERBOLA: Self = Self(["hyperbola", "гипербола", "hipérbola", "hyperbole", "Hyperbel", "قطع زائد", "双曲线", "hipérbole"]);
    pub(super) const POINT: Self = Self(["degenerate point", "вырожденная точка", "cónica degenerada en un punto", "conique dégénérée en un point", "zu einem Punkt entarteter Kegelschnitt", "قطع مخروطي منحل إلى نقطة", "退化为一点", "cônica degenerada em um ponto"]);
    pub(super) const LINES: Self = Self(["degenerate lines", "вырожденные прямые", "cónica degenerada en dos rectas", "conique dégénérée en deux droites", "entartetes Geradenpaar", "قطع مخروطي منحل إلى مستقيمين", "退化为两条直线", "cônica degenerada em duas retas"]);
    pub(super) const EMPTY: Self = Self(["degenerate empty set", "вырожденное пустое множество", "cónica degenerada sin puntos reales", "conique dégénérée sans point réel", "entarteter Kegelschnitt ohne reelle Punkte", "قطع مخروطي منحل بلا نقاط حقيقية", "退化为空集", "cônica degenerada sem pontos reais"]);
    pub(super) const UNKNOWN_CONIC: Self = Self(["unknown conic", "неизвестная кривая", "cónica desconocida", "conique inconnue", "unbekannter Kegelschnitt", "قطع مخروطي غير معروف", "未知圆锥曲线", "cônica desconhecida"]);
    pub(super) const CENTER: Self = Self(["center", "центр", "centro", "centre", "Mittelpunkt", "المركز", "中心", "centro"]);
    pub(super) const ROTATION: Self = Self(["rotation", "поворот", "rotación", "rotation", "Drehung", "الدوران", "旋转", "rotação"]);
    pub(super) const FOCI: Self = Self(["foci", "фокусы", "focos", "foyers", "Brennpunkte", "البؤر", "焦点", "focos"]);
    pub(super) const VERTICES: Self = Self(["vertices", "вершины", "vértices", "sommets", "Scheitelpunkte", "الرؤوس", "顶点", "vértices"]);
    pub(super) const ECCENTRICITY: Self = Self(["eccentricity", "эксцентриситет", "excentricidad", "excentricité", "numerische Exzentrizität", "الاختلاف المركزي", "离心率", "excentricidade"]);
    pub(super) const ASYMPTOTES: Self = Self(["asymptotes", "асимптоты", "asíntotas", "asymptotes", "Asymptoten", "المقاربات", "渐近线", "assíntotas"]);
    pub(super) const DIRECTRICES: Self = Self(["directrices", "директрисы", "directrices", "directrices", "Leitlinien", "الأدلة", "准线", "diretrizes"]);
    pub(super) const ANALYSIS: Self = Self(["Function analysis", "Анализ функции", "Análisis de la función", "Étude de fonction", "Funktionsuntersuchung", "دراسة الدالة", "函数分析", "Análise da função"]);
    pub(super) const FUNCTION: Self = Self(["function of", "функция от", "función de", "fonction de", "Funktion von", "دالة في", "自变量为", "função de"]);
    pub(super) const EVEN: Self = Self(["even parity", "чётная", "par", "paire", "gerade", "زوجية", "偶函数", "par"]);
    pub(super) const ODD: Self = Self(["odd parity", "нечётная", "impar", "impaire", "ungerade", "فردية", "奇函数", "ímpar"]);
    pub(super) const NEITHER: Self = Self(["neither even nor odd", "общего вида", "ni par ni impar", "ni paire ni impaire", "weder gerade noch ungerade", "ليست زوجية ولا فردية", "非奇非偶函数", "nem par nem ímpar"]);
    pub(super) const UNKNOWN_PARITY: Self = Self(["unknown parity", "неизвестная чётность", "paridad desconocida", "parité inconnue", "unbekannte Parität", "الزوجية والفردية غير محددتين", "奇偶性未知", "paridade desconhecida"]);
    pub(super) const ZERO: Self = Self(["zero", "нуль", "cero", "zéro", "Nullstelle", "صفر الدالة", "零点", "zero"]);
    pub(super) const ZEROS: Self = Self(["zeros", "нули", "ceros", "zéros", "Nullstellen", "أصفار الدالة", "零点", "zeros"]);
    pub(super) const X_INTERCEPTS: Self = Self(["x-intercepts", "нули", "ceros", "zéros", "Nullstellen", "أصفار الدالة", "零点", "zeros"]);
    pub(super) const Y_INTERCEPT: Self = Self(["y-intercept", "значение в нуле", "ordenada en el origen", "ordonnée à l’origine", "y-Achsenabschnitt", "المقطع الصادي", "纵截距", "intercepto no eixo y"]);
    pub(super) const NONE: Self = Self(["none", "не определено", "no definida", "non définie", "nicht definiert", "غير معرّف", "不存在", "indefinido"]);
    pub(super) const VERTICAL: Self = Self(["vertical asymptote", "вертикальная асимптота", "asíntota vertical", "asymptote verticale", "senkrechte Asymptote", "مقارب رأسي", "垂直渐近线", "assíntota vertical"]);
    pub(super) const HORIZONTAL: Self = Self(["horizontal asymptote", "горизонтальная асимптота", "asíntota horizontal", "asymptote horizontale", "waagerechte Asymptote", "مقارب أفقي", "水平渐近线", "assíntota horizontal"]);
    pub(super) const OBLIQUE: Self = Self(["oblique asymptote", "наклонная асимптота", "asíntota oblicua", "asymptote oblique", "schiefe Asymptote", "مقارب مائل", "斜渐近线", "assíntota oblíqua"]);
    pub(super) const ASYMPTOTE: Self = Self(["asymptote", "асимптота", "asíntota", "asymptote", "Asymptote", "مقارب", "渐近线", "assíntota"]);
    pub(super) const CRITICAL: Self = Self(["critical points", "критические точки", "puntos críticos", "points critiques", "kritische Stellen", "النقاط الحرجة", "临界点", "pontos críticos"]);
    pub(super) const MIN: Self = Self(["local minimum at", "локальный минимум при", "mínimo local en", "minimum local pour", "lokales Minimum bei", "قيمة صغرى محلية عند", "局部极小值位于", "mínimo local em"]);
    pub(super) const MAX: Self = Self(["local maximum at", "локальный максимум при", "máximo local en", "maximum local pour", "lokales Maximum bei", "قيمة عظمى محلية عند", "局部极大值位于", "máximo local em"]);
    pub(super) const EXTREMUM: Self = Self(["extremum at", "экстремум при", "extremo en", "extremum pour", "Extremum bei", "قيمة قصوى عند", "极值位于", "extremo em"]);
    pub(super) const MIN_POINT: Self = Self(["local min at", "локальный минимум в", "mínimo local en", "minimum local en", "lokales Minimum bei", "قيمة صغرى محلية عند", "局部极小值点", "mínimo local em"]);
    pub(super) const MAX_POINT: Self = Self(["local max at", "локальный максимум в", "máximo local en", "maximum local en", "lokales Maximum bei", "قيمة عظمى محلية عند", "局部极大值点", "máximo local em"]);
    pub(super) const EXTREMUM_POINT: Self = Self(["extremum at", "экстремум в", "extremo en", "extremum en", "Extremum bei", "قيمة قصوى عند", "极值点", "extremo em"]);
    pub(super) const INFLECTION: Self = Self(["inflection points", "точки перегиба", "puntos de inflexión", "points d’inflexion", "Wendepunkte", "نقاط الانعطاف", "拐点", "pontos de inflexão"]);
    pub(super) const SAMPLES: Self = Self(["graph samples", "точек графика", "puntos muestreados de la gráfica", "points échantillonnés sur la courbe", "Anzahl der Abtastpunkte", "عدد نقاط الرسم البياني", "图像采样点数", "pontos amostrados no gráfico"]);
    pub(super) const EXPLICIT: Self = Self(["explicit solution", "явное решение", "solución explícita", "solution explicite", "explizite Lösung", "حل صريح", "显式解", "solução explícita"]);
    pub(super) const IMPLICIT: Self = Self(["implicit solution", "неявное решение", "solución implícita", "solution implicite", "implizite Lösung", "حل ضمني", "隐式解", "solução implícita"]);
    pub(super) const PARTICULAR: Self = Self(["particular solution", "частное решение", "solución particular", "solution particulière", "partikuläre Lösung", "حل خاص", "特解", "solução particular"]);
    pub(super) const UNKNOWN_FORM: Self = Self(["unknown solution form", "неизвестная форма решения", "forma de solución desconocida", "forme de solution inconnue", "unbekannte Lösungsform", "صيغة الحل غير معروفة", "解的形式未知", "forma de solução desconhecida"]);
    pub(super) const GENERAL_TITLE: Self = Self(["General solution", "Общее решение", "Solución general", "Solution générale", "Allgemeine Lösung", "الحل العام", "通解", "Solução geral"]);
    pub(super) const IMPLICIT_TITLE: Self = Self(["Implicit solution", "Неявное решение", "Solución implícita", "Solution implicite", "Implizite Lösung", "الحل الضمني", "隐式解", "Solução implícita"]);
    pub(super) const PARTICULAR_TITLE: Self = Self(["Particular solution", "Частное решение", "Solución particular", "Solution particulière", "Partikuläre Lösung", "الحل الخاص", "特解", "Solução particular"]);
    pub(super) const COMPLETE: Self = Self(["complete", "полное", "completa", "complète", "vollständig", "كامل", "完整解", "completa"]);
    pub(super) const SOUND: Self = Self(["sound only", "частичное", "correcta, sin garantía de completitud", "correcte, sans garantie d’exhaustivité", "korrekt, Vollständigkeit nicht belegt", "صحيح دون إثبات الاكتمال", "仅保证正确性", "correta, sem garantia de completude"]);
    pub(super) const UNKNOWN_COMPLETENESS: Self = Self(["unknown completeness", "неизвестная полнота", "completitud desconocida", "exhaustivité inconnue", "Vollständigkeit unbekannt", "الاكتمال غير معروف", "完整性未知", "completude desconhecida"]);
    pub(super) const CONSTANTS: Self = Self(["constants", "константы", "constantes", "constantes", "Konstanten", "الثوابت", "常数", "constantes"]);
    pub(super) const SINGULAR: Self = Self(["singular solutions", "особые решения", "soluciones singulares", "solutions singulières", "singuläre Lösungen", "الحلول المفردة", "奇解", "soluções singulares"]);
    pub(super) const EXCLUDED: Self = Self(["excluded values", "исключённые значения", "valores excluidos", "valeurs exclues", "ausgeschlossene Werte", "القيم المستبعدة", "排除的值", "valores excluídos"]);
    pub(super) const SINGULAR_SHORT: Self = Self(["singular", "особые", "singulares", "singulières", "singuläre Lösungen", "الحلول المفردة", "奇解", "singulares"]);
    pub(super) const EXCLUDED_SHORT: Self = Self(["excluded", "исключены", "excluidos", "valeurs exclues", "ausgeschlossen", "المستبعدة", "排除的值", "excluídos"]);
}

pub(super) fn verdict_text(value: &math_core::SeriesConvergence, locale: Locale) -> String {
    // At opposite ends absolute values agree, so a lone included endpoint is conditional.
    if value.radius.is_some()
        && let Some(interval) = &value.interval
    {
        match (
            interval.lower().is_inclusive(),
            interval.upper().is_inclusive(),
        ) {
            (true, false) => return Label::LEFT.get(locale).into(),
            (false, true) => return Label::RIGHT.get(locale).into(),
            _ => {}
        }
    }
    let label = match value.verdict {
        ConvergenceVerdict::ConvergesAbsolutely => Label::ABSOLUTE,
        ConvergenceVerdict::ConvergesConditionally => Label::CONDITIONAL,
        ConvergenceVerdict::Diverges => Label::DIVERGES,
        _ => Label::UNKNOWN_VERDICT,
    };
    label.get(locale).into()
}

pub(super) fn series_test_text(test: SeriesTestKind, locale: Locale) -> String {
    let label = match test {
        SeriesTestKind::DirectFinite => Label::FINITE,
        SeriesTestKind::Telescoping => Label::TELESCOPING,
        SeriesTestKind::Geometric => Label::GEOMETRIC,
        SeriesTestKind::PSeries => Label::P_SERIES,
        SeriesTestKind::NthTermDivergence => Label::NTH_TERM,
        SeriesTestKind::RatioTest => Label::RATIO,
        SeriesTestKind::RootTest => Label::ROOT,
        SeriesTestKind::AlternatingLeibniz => Label::LEIBNIZ,
        SeriesTestKind::LimitComparison => Label::COMPARISON,
        SeriesTestKind::IntegralTest => Label::INTEGRAL,
        _ => Label::UNKNOWN_TEST,
    };
    label.get(locale).into()
}

pub(super) fn conic_kind_text(kind: ConicKind, locale: Locale) -> String {
    let label = match kind {
        ConicKind::Circle => Label::CIRCLE,
        ConicKind::Ellipse => Label::ELLIPSE,
        ConicKind::Parabola => Label::PARABOLA,
        ConicKind::Hyperbola => Label::HYPERBOLA,
        ConicKind::DegeneratePoint => Label::POINT,
        ConicKind::DegenerateLines => Label::LINES,
        ConicKind::DegenerateEmpty => Label::EMPTY,
        _ => Label::UNKNOWN_CONIC,
    };
    label.get(locale).into()
}

pub(super) fn parity_text(parity: math_core::Parity, locale: Locale) -> String {
    let label = match parity {
        math_core::Parity::Even => Label::EVEN,
        math_core::Parity::Odd => Label::ODD,
        math_core::Parity::Neither => Label::NEITHER,
        _ => Label::UNKNOWN_PARITY,
    };
    label.get(locale).into()
}

pub(super) fn zeros_text(count: usize, locale: Locale) -> &'static str {
    if count == 1 {
        Label::ZERO
    } else {
        Label::ZEROS
    }
    .get(locale)
}

pub(super) fn asymptote_label(item: &Asymptote, locale: Locale) -> &'static str {
    let label = match item.kind {
        math_core::AsymptoteKind::Vertical => Label::VERTICAL,
        math_core::AsymptoteKind::Horizontal => Label::HORIZONTAL,
        math_core::AsymptoteKind::Oblique => Label::OBLIQUE,
        _ => Label::ASYMPTOTE,
    };
    label.get(locale)
}

pub(super) fn asymptote_text(item: &Asymptote, locale: Locale) -> String {
    format!("{} {}", asymptote_label(item, locale), item.expr)
}

pub(super) fn extremum_text(item: &math_core::Extremum, locale: Locale) -> String {
    let label = match item.kind {
        math_core::ExtremumKind::LocalMin => Label::MIN,
        math_core::ExtremumKind::LocalMax => Label::MAX,
        _ => return format!("{} x = {}", Label::EXTREMUM.get(locale), item.x),
    };
    format!("{} x = {} (y = {})", label.get(locale), item.x, item.y)
}

pub(super) fn ode_form_text(form: OdeForm, locale: Locale) -> String {
    let label = match form {
        OdeForm::Explicit => Label::EXPLICIT,
        OdeForm::Implicit => Label::IMPLICIT,
        OdeForm::Particular => Label::PARTICULAR,
        _ => Label::UNKNOWN_FORM,
    };
    label.get(locale).into()
}

pub(super) fn completeness_text(completeness: Completeness, locale: Locale) -> String {
    let label = match completeness {
        Completeness::Complete => Label::COMPLETE,
        Completeness::SoundOnly => Label::SOUND,
        _ => Label::UNKNOWN_COMPLETENESS,
    };
    label.get(locale).into()
}
