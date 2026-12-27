//! Localized answer, property and step captions.

use crate::Locale;

#[derive(Clone, Copy)]
pub(super) struct Label([&'static str; 8]);

impl Label {
    pub(super) const NUMERIC_WITNESSES: Self = Self([
        "Found solutions checked numerically. Others may exist.",
        "Найденные решения проверены численно. Возможны и другие.",
        "Soluciones comprobadas numéricamente. Podría haber otras.",
        "Solutions vérifiées numériquement. D’autres sont possibles.",
        "Lösungen numerisch geprüft. Weitere sind möglich.",
        "تم التحقق من الحلول المعروضة عدديًا. قد توجد حلول أخرى.",
        "已对列出的解做数值检验，可能还有其他解。",
        "Soluções verificadas numericamente. Pode haver outras.",
    ]);
    pub(super) const PROVED_WITNESSES: Self = Self([
        "Listed solutions proven correct. Others may exist.",
        "Верность найденных решений доказана. Возможны и другие.",
        "Se demostró que las soluciones indicadas son válidas. Podría haber otras.",
        "Validité des solutions indiquées démontrée. D’autres sont possibles.",
        "Angegebene Lösungen nachweislich korrekt. Weitere sind möglich.",
        "ثبتت صحة الحلول المعروضة. قد توجد حلول أخرى.",
        "已证明所列解均正确，可能还有其他解。",
        "A validade das soluções listadas foi provada. Pode haver outras.",
    ]);
    pub(super) const READ_INVERSE: Self = Self([
        "Read the inverse from the right block",
        "Выпишем обратную матрицу из правого блока",
        "Leemos la inversa en el bloque derecho",
        "Lire la matrice inverse dans le bloc de droite",
        "Die inverse Matrix im rechten Block ablesen",
        "نقرأ المصفوفة العكسية من الجزء الأيمن",
        "从右侧分块读出逆矩阵",
        "Lemos a inversa no bloco da direita",
    ]);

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
    pub(super) const PARTIAL_INTEGRATE: Self = Self(["Integrate each partial fraction", "Проинтегрируем каждую простейшую дробь", "Integrar cada fracción parcial", "Intégrer chaque élément simple", "Die Partialbrüche einzeln integrieren", "نكامل كل كسر جزئي على حدة", "对各部分分式分别积分", "Integrar cada fração parcial"]);
    pub(super) const PRODUCT_INTEGRATE: Self = Self(["Integrate the product derivative", "Проинтегрируем производную произведения", "Integrar la derivada del producto", "Intégrer la dérivée du produit", "Die Produktableitung integrieren", "نكامل مشتقة حاصل الضرب", "对乘积的导数积分", "Integrar a derivada do produto"]);
    pub(super) const DIVIDE_FACTOR: Self = Self(["Divide by the integrating factor", "Разделим на интегрирующий множитель", "Dividir por el factor integrante", "Diviser par le facteur intégrant", "Durch den integrierenden Faktor teilen", "نقسم على عامل التكامل", "两边除以积分因子", "Dividir pelo fator integrante"]);
    pub(super) const EQUATE_EXPONENTS: Self = Self(["Equate the exponents by injectivity", "Приравняем показатели по инъективности", "Igualar los exponentes por inyectividad", "Égaler les exposants par injectivité", "Exponenten wegen der Injektivität gleichsetzen", "نساوي الأسين لأن الدالة متباينة", "由单射性令指数相等", "Igualar os expoentes pela injetividade"]);
    pub(super) const INJECTIVITY: Self = Self(["Use injectivity", "Используем инъективность", "Usar la inyectividad", "Utiliser l’injectivité", "Injektivität nutzen", "نستخدم خاصية التباين", "利用单射性", "Usar a injetividade"]);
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
    pub(super) const KIND: Self = Self(["Kind", "Вид", "Tipo", "Type", "Typ", "النوع", "类型", "Tipo"]);
    pub(super) const CANONICAL: Self = Self(["Canonical", "Каноническое", "Forma canónica", "Forme canonique", "Normalform", "الصيغة القياسية", "标准方程", "Forma canônica"]);
    pub(super) const TITLE_CENTER: Self = Self(["Center", "Центр", "Centro", "Centre", "Mittelpunkt", "المركز", "中心", "Centro"]);
    pub(super) const TITLE_FOCI: Self = Self(["Foci", "Фокусы", "Focos", "Foyers", "Brennpunkte", "البؤر", "焦点", "Focos"]);
    pub(super) const TITLE_VERTICES: Self = Self(["Vertices", "Вершины", "Vértices", "Sommets", "Scheitelpunkte", "الرؤوس", "顶点", "Vértices"]);
    pub(super) const TITLE_ECCENTRICITY: Self = Self(["Eccentricity", "Эксцентриситет", "Excentricidad", "Excentricité", "Numerische Exzentrizität", "الاختلاف المركزي", "离心率", "Excentricidade"]);
    pub(super) const TITLE_ASYMPTOTES: Self = Self(["Asymptotes", "Асимптоты", "Asíntotas", "Asymptotes", "Asymptoten", "خطوط التقارب", "渐近线", "Assíntotas"]);
    pub(super) const TITLE_DIRECTRICES: Self = Self(["Directrices", "Директрисы", "Directrices", "Directrices", "Leitlinien", "الأدلة", "准线", "Diretrizes"]);
    pub(super) const CONIC: Self = Self(["Conic section", "Коническое сечение", "Sección cónica", "Conique", "Kegelschnitt", "القطع المخروطي", "圆锥曲线", "Seção cônica"]);
    pub(super) const TITLE_ZERO: Self = Self(["Zero", "Нуль", "Cero", "Zéro", "Nullstelle", "الصفر", "零点", "Zero"]);
    pub(super) const TITLE_ZEROS: Self = Self(["Zeros", "Нули", "Ceros", "Zéros", "Nullstellen", "الأصفار", "零点", "Zeros"]);
    pub(super) const PARITY: Self = Self(["Parity", "Чётность", "Paridad", "Parité", "Symmetrie", "الزوجية والفردية", "奇偶性", "Paridade"]);
    pub(super) const DOMAIN: Self = Self(["Domain", "Область определения", "Dominio", "Ensemble de définition", "Definitionsbereich", "مجال التعريف", "定义域", "Domínio"]);
    pub(super) const INTERCEPT: Self = Self(["y-intercept", "Пересечение с осью Oy", "Ordenada en el origen", "Ordonnée à l’origine", "y-Achsenabschnitt", "المقطع الصادي", "纵截距", "Intercepto em y"]);
    pub(super) const TITLE_ASYMPTOTE: Self = Self(["Asymptote", "Асимптота", "Asíntota", "Asymptote", "Asymptote", "خط التقارب", "渐近线", "Assíntota"]);
    pub(super) const TITLE_CRITICAL: Self = Self(["Critical", "Критические", "Puntos críticos", "Points critiques", "Kritische Stellen", "النقاط الحرجة", "临界点", "Pontos críticos"]);
    pub(super) const TITLE_EXTREMUM: Self = Self(["Extremum", "Экстремум", "Extremo", "Extremum", "Extrempunkt", "نقطة قصوى", "极值点", "Extremo"]);
    pub(super) const TITLE_INFLECTION: Self = Self(["Inflection", "Перегиб", "Punto de inflexión", "Point d’inflexion", "Wendepunkt", "نقطة الانعطاف", "拐点", "Ponto de inflexão"]);
    pub(super) const CHARACTERISTIC: Self = Self(["Characteristic", "Характеристический", "Polinomio característico", "Polynôme caractéristique", "Charakteristisches Polynom", "كثيرة الحدود المميزة", "特征多项式", "Polinômio característico"]);
    pub(super) const EIGENPAIR: Self = Self(["Eigenpair", "Собственная пара", "Par propio", "Couple propre", "Eigenpaar", "زوج ذاتي", "特征对", "Par próprio"]);
    pub(super) const EIGENPAIRS: Self = Self(["Eigenpairs", "Собственные пары", "Pares propios", "Couples propres", "Eigenpaare", "الأزواج الذاتية", "特征对", "Pares próprios"]);
    pub(super) const RECTANGULAR: Self = Self(["Rectangular", "Алгебраическая", "Forma binómica", "Forme algébrique", "Kartesische Form", "الصيغة الجبرية", "代数形式", "Forma algébrica"]);
    pub(super) const TITLE_MODULUS: Self = Self(["Modulus", "Модуль", "Módulo", "Module", "Betrag", "المقياس", "模", "Módulo"]);
    pub(super) const TITLE_ARGUMENT: Self = Self(["Argument", "Аргумент", "Argumento", "Argument", "Argument", "السعة", "辐角", "Argumento"]);
    pub(super) const TITLE_POLAR: Self = Self(["Polar", "Полярная", "Forma polar", "Forme polaire", "Polarform", "الصيغة القطبية", "极坐标形式", "Forma polar"]);
    pub(super) const TITLE_EXPONENTIAL: Self = Self(["Exponential", "Показательная", "Forma exponencial", "Forme exponentielle", "Exponentialform", "الصيغة الأسية", "指数形式", "Forma exponencial"]);
    pub(super) const COMPLEX: Self = Self(["Complex form", "Комплексная форма", "Formas del número complejo", "Formes du nombre complexe", "Komplexe Darstellungen", "صور العدد المركب", "复数形式", "Formas do número complexo"]);
    pub(super) const VERDICT: Self = Self(["Verdict", "Результат", "Resultado", "Conclusion", "Ergebnis", "النتيجة", "结论", "Resultado"]);
    pub(super) const TEST: Self = Self(["Test", "Признак", "Criterio", "Critère", "Kriterium", "الاختبار", "判别法", "Teste"]);
    pub(super) const TITLE_RADIUS: Self = Self(["Radius", "Радиус", "Radio", "Rayon", "Radius", "نصف القطر", "半径", "Raio"]);
    pub(super) const INTERVAL: Self = Self(["Interval", "Интервал", "Intervalo", "Intervalle", "Intervall", "الفترة", "区间", "Intervalo"]);
    pub(super) const TITLE_SUM: Self = Self(["Sum", "Сумма", "Suma", "Somme", "Summe", "المجموع", "和", "Soma"]);
    pub(super) const SERIES: Self = Self(["Series", "Ряд", "Serie", "Série", "Reihe", "المتسلسلة", "级数", "Série"]);
    pub(super) const HOMOGENEOUS: Self = Self(["Homogeneous solution: ", "Однородное решение: ", "Solución homogénea: ", "Solution homogène : ", "Homogene Lösung: ", "الحل المتجانس: ", "齐次解：", "Solução homogênea: "]);
    pub(super) const TITLE_PARTICULAR: Self = Self([". Particular solution: ", ". Частное решение: ", ". Solución particular: ", ". Solution particulière : ", ". Partikuläre Lösung: ", ". الحل الخاص: ", "。特解：", ". Solução particular: "]);
    pub(super) const ADD_SOLUTIONS: Self = Self([". Add the two solutions", ". Сложим оба решения", ". Sumamos ambas soluciones", ". Additionnons les deux solutions", ". Beide Lösungen addieren", ". نجمع الحلين", "。将两解相加", ". Somamos as duas soluções"]);
    pub(super) const CLOSED_FORM: Self = Self(["State the closed form of the sum", "Запишем формулу суммы", "Escribimos la suma en forma cerrada", "Écrivons la somme sous forme close", "Geschlossene Summenformel angeben", "نكتب الصيغة المغلقة للمجموع", "写出和的闭式", "Escrevemos a soma em forma fechada"]);
    pub(super) const DIFFERENTIATE: Self = Self(["Differentiate before evaluating at the point", "Сначала найдём производную", "Derivamos antes de evaluar en el punto", "Dérivons avant de calculer la valeur au point donné", "Vor dem Einsetzen ableiten", "نشتق قبل التعويض بالنقطة", "先求导，再代入给定点", "Derivamos antes de calcular o valor no ponto"]);
    pub(super) const EVALUATE_DERIVATIVE: Self = Self(["Substitute the given point into the derivative", "Подставим заданную точку в производную", "Sustituimos el valor dado en la derivada", "Remplaçons la variable par la valeur donnée dans la dérivée", "Gegebenen Wert in die Ableitung einsetzen", "نعوّض بالقيمة المعطاة في المشتقة", "将给定值代入导数", "Substituímos o valor dado na derivada"]);
    pub(super) const EXACT_VALUE: Self = Self(["Evaluate the result exactly", "Вычислим точное значение", "Calculamos el valor exacto", "Calculons la valeur exacte", "Exakten Wert berechnen", "نحسب القيمة الدقيقة", "求出精确值", "Calculamos o valor exato"]);
    pub(super) const RESONANCE: Self = Self(["The forcing exponent is a simple characteristic root. Multiply the resonant trial by x", "Показатель экспоненты правой части — простой характеристический корень. Умножим резонансную часть пробного решения на x", "El exponente del término no homogéneo es una raíz característica simple. Multiplicamos por x la parte resonante de la solución propuesta", "L’exposant du second membre est une racine caractéristique simple. Multiplions par x la partie résonante de la solution d’essai", "Der Exponent der Störfunktion ist eine einfache charakteristische Nullstelle. Den resonanten Teil des Ansatzes mit x multiplizieren", "أسّ الحد غير المتجانس جذر مميز بسيط. نضرب الجزء الرنيني من الحل المفترض في x", "非齐次项的指数系数是特征方程的单根。将试探解中的共振部分乘以 x", "O expoente do termo não homogêneo é uma raiz característica simples. Multiplicamos por x a parte ressonante da solução proposta"]);
    pub(super) const WRONSKIAN: Self = Self(["Compute the Wronskian and integrate the derivatives of the two parameters", "Вычислим вронскиан и проинтегрируем производные обоих параметров", "Calculamos el wronskiano e integramos las derivadas de ambos parámetros", "Calculons le wronskien et intégrons les dérivées des deux paramètres", "Wronski-Determinante berechnen und die Ableitungen beider Parameter integrieren", "نحسب محدد ورونسكي ونكامل مشتقتي المعلمتين", "计算朗斯基行列式，对两个参数的导数分别积分", "Calculamos o wronskiano e integramos as derivadas dos dois parâmetros"]);
    pub(super) const FACTOR: Self = Self(["Factor the left side of the equation", "Разложим левую часть уравнения на множители", "Factorizamos el lado izquierdo de la ecuación", "Factorisons le membre de gauche", "Linke Seite der Gleichung faktorisieren", "نحلل الطرف الأيسر للمعادلة إلى عوامل", "将方程左边因式分解", "Fatoramos o lado esquerdo da equação"]);
    pub(super) const CANDIDATES: Self = Self(["Solve the reduced equation to find candidate roots", "Решим полученное уравнение и найдём возможные корни", "Resolvemos la ecuación reducida para hallar las posibles raíces", "Résolvons l’équation réduite pour trouver les racines possibles", "Reduzierte Gleichung lösen, um mögliche Wurzeln zu finden", "نحل المعادلة المبسطة لإيجاد الجذور المحتملة", "解化简后的方程，求出候选根", "Resolvemos a equação reduzida para encontrar as possíveis raízes"]);
    pub(super) const CHECK_ROOTS: Self = Self(["Check the candidates in the original equation", "Проверим найденные корни в исходном уравнении", "Comprobamos las posibles raíces en la ecuación original", "Vérifions les racines possibles dans l’équation initiale", "Mögliche Lösungen in der Ausgangsgleichung prüfen", "نتحقق من الجذور المحتملة في المعادلة الأصلية", "将候选根代回原方程检验", "Verificamos as possíveis raízes na equação original"]);
    pub(super) const EIGENBASIS: Self = Self(["Find a basis of eigenvectors or complete a Jordan chain", "Найдём базис собственных векторов или построим жорданову цепочку", "Hallamos una base de vectores propios o completamos una cadena de Jordan", "Trouvons une base de vecteurs propres ou complétons une chaîne de Jordan", "Eigenvektorbasis bestimmen oder Jordan-Kette vervollständigen", "نجد أساسًا من المتجهات الذاتية أو نكمل سلسلة جوردان", "求一组特征向量基或补全若尔当链", "Encontramos uma base de autovetores ou completamos uma cadeia de Jordan"]);
    pub(super) const EVALUATE: Self = Self(["Evaluate the resulting expression", "Вычислим значение полученного выражения", "Calculamos el valor de la expresión obtenida", "Calculons la valeur de l’expression obtenue", "Erhaltenen Ausdruck auswerten", "نحسب قيمة التعبير الناتج", "计算所得表达式的值", "Calculamos o valor da expressão obtida"]);
    pub(super) const COMMON_RADICAL: Self = Self(["Express the quotient in powers of a common radical", "Выразим частное через степени корня с общим показателем", "Expresamos el cociente mediante potencias de un mismo radical", "Écrivons le quotient à l’aide de puissances d’un même radical", "Quotienten durch Potenzen derselben Wurzel ausdrücken", "نكتب خارج القسمة بدلالة قوى جذر مشترك", "用同一根式的幂表示该商", "Escrevemos o quociente usando potências de um mesmo radical"]);
    pub(super) const REDUCED: Self = Self(["The fraction is already in lowest terms", "Дробь уже несократима", "La fracción ya es irreducible", "La fraction est déjà irréductible", "Der Bruch ist bereits vollständig gekürzt", "الكسر في أبسط صورة", "分数已是最简形式", "A fração já é irredutível"]);
    pub(super) const VARIABLES: Self = Self(["Keep the symbolic expression and identify its variables", "Сохраним точное выражение и укажем его переменные", "Conservamos la expresión simbólica e identificamos sus variables", "Gardons l’expression symbolique et repérons ses variables", "Symbolischen Ausdruck beibehalten und Variablen bestimmen", "نبقي التعبير الرمزي ونحدد متغيراته", "保留符号表达式并指出其中的变量", "Mantemos a expressão simbólica e identificamos suas variáveis"]);
    pub(super) const DIMENSIONS: Self = Self(["Count the rows and columns of the given matrix", "Определим размер заданной матрицы", "Contamos las filas y columnas de la matriz", "Comptons les lignes et les colonnes de la matrice", "Zeilen und Spalten der Matrix zählen", "نعدّ صفوف المصفوفة وأعمدتها", "数出矩阵的行数和列数", "Contamos as linhas e colunas da matriz"]);
    pub(super) const ROWS: Self = Self(["Rows ", "Строки ", "Filas: ", "Lignes : ", "Zeilen: ", "الصفوف: ", "行数：", "Linhas: "]);
    pub(super) const COLUMNS: Self = Self([", columns ", ", столбцы ", ", columnas: ", ", colonnes : ", ", Spalten: ", "، الأعمدة: ", "，列数：", ", colunas: "]);
    pub(super) const NUMERATOR: Self = Self(["Numerator ", "Числитель ", "Numerador: ", "Numérateur : ", "Zähler: ", "البسط: ", "分子：", "Numerador: "]);
    pub(super) const DENOMINATOR: Self = Self([", denominator ", ", знаменатель ", ", denominador: ", ", dénominateur : ", ", Nenner: ", "، المقام: ", "，分母：", ", denominador: "]);
    pub(super) const FREE_VARIABLES: Self = Self(["Free variables ", "Свободные переменные ", "Variables libres: ", "Variables libres : ", "Freie Variablen: ", "المتغيرات الحرة: ", "自由变量：", "Variáveis livres: "]);
    pub(super) const REAL_TERM: Self = Self(["Real term ", "Действительное слагаемое ", "Término real: ", "Terme réel : ", "Reeller Term: ", "الحد الحقيقي: ", "实数项：", "Termo real: "]);
    pub(super) const IMAGINARY_TERM: Self = Self([", imaginary term ", ", мнимое слагаемое ", ", término imaginario: ", ", terme imaginaire : ", ", imaginärer Term: ", "، الحد التخيلي: ", "，虚数项：", ", termo imaginário: "]);
    pub(super) const OTHERWISE: Self = Self(["otherwise", "иначе", "en otro caso", "sinon", "sonst", "وإلا", "否则", "caso contrário"]);
    pub(super) const IF: Self = Self(["if ", "если ", "si ", "si ", "falls ", "إذا كان ", "若 ", "se "]);
    pub(super) const AND: Self = Self([" and ", " и ", " y ", " et ", " und ", " و ", " 且 ", " e "]);
    pub(super) const VERIFIED_ANSWER: Self = Self(["Verified answer", "Проверенный ответ", "Respuesta verificada", "Réponse vérifiée", "Geprüfte Antwort", "إجابة متحقق منها", "已验证的答案", "Resposta verificada"]);
    pub(super) const FREE: Self = Self(["free", "свободные", "libres", "libres", "frei", "حرة", "自由", "livres"]);
    pub(super) const VERIFIED_SOLUTION: Self = Self(["Verified solution", "Проверенное решение", "Solución verificada", "Solution vérifiée", "Geprüfte Lösung", "حل متحقق منه", "已验证的解", "Solução verificada"]);
    pub(super) const NOT_DIFFERENTIABLE: Self = Self(["not differentiable", "функция не дифференцируема", "la función no es derivable", "la fonction n’est pas dérivable", "nicht differenzierbar", "الدالة غير قابلة للاشتقاق", "函数不可导", "a função não é derivável"]);
    pub(super) const TWO_ROOTS: Self = Self([" (2 roots in ", " (2 корня в ", " (2 raíces en ", " (2 racines dans ", " (2 Wurzeln in ", " (جذران في ", " (两个根属于 ", " (2 raízes em "]);
    pub(super) const REPEATED_ROOT: Self = Self([" (1 repeated root)", " (1 кратный корень)", " (1 raíz doble)", " (1 racine double)", " (1 doppelte Wurzel)", " (جذر مضاعف واحد)", " (一个二重根)", " (1 raiz dupla)"]);
    pub(super) const NO_ROOTS: Self = Self([" (no roots in ", " (нет корней в ", " (sin raíces en ", " (aucune racine dans ", " (keine Wurzeln in ", " (لا جذور في ", " (无根于 ", " (sem raízes em "]);
    pub(super) const PROVED: Self = Self(["Symbolically proved", "Символически доказано", "Demostrado simbólicamente", "Démontré symboliquement", "Symbolisch bewiesen", "مثبت رمزيًا", "已通过符号证明", "Demonstrado simbolicamente"]);
    pub(super) const TITLE_NUMERIC: Self = Self(["Numerically checked", "Проверено численно", "Comprobado numéricamente", "Vérifié numériquement", "Numerisch geprüft", "تم التحقق عدديًا", "已通过数值检验", "Verificado numericamente"]);
    pub(super) const UNVERIFIED: Self = Self(["Unverified", "Не проверено", "Sin verificar", "Non vérifié", "Nicht geprüft", "لم يتم التحقق", "未验证", "Não verificado"]);
    pub(super) const NO_COMPLEX: Self = Self(["No complex solution", "Комплексных корней нет", "Sin soluciones complejas", "Aucune solution complexe", "Keine komplexe Lösung", "لا يوجد حل في الأعداد المركبة", "无复数解", "Sem solução complexa"]);
    pub(super) const NO_REAL: Self = Self(["No real solution", "Действительных корней нет", "Sin soluciones reales", "Aucune solution réelle", "Keine reelle Lösung", "لا يوجد حل حقيقي", "无实数解", "Sem solução real"]);
    pub(super) const IDENTITY: Self = Self(["True for every value in the domain", "Верно при всех значениях из области определения", "Se cumple para todo valor del dominio", "Vrai pour toute valeur du domaine", "Gilt für alle Werte im Definitionsbereich", "صحيح لكل قيمة في مجال التعريف", "对定义域内的所有值都成立", "Válido para todo valor do domínio"]);
    pub(super) const DOES_NOT_EXIST: Self = Self(["Does not exist", "Не существует", "No existe", "N’existe pas", "Existiert nicht", "غير موجود", "不存在", "Não existe"]);
    pub(super) const TITLE_DIVERGES: Self = Self(["Diverges", "Расходится", "Diverge", "Diverge", "Divergiert", "متباعد", "发散", "Diverge"]);
    pub(super) const INDETERMINATE: Self = Self(["indeterminate", "неопределённость", "indeterminación", "forme indéterminée", "unbestimmter Ausdruck", "صيغة غير معيّنة", "未定式", "indeterminação"]);
    pub(super) const OR: Self = Self([" or ", " или ", " o ", " ou ", " oder ", " أو ", " 或 ", " ou "]);
    pub(super) const UNSUPPORTED: Self = Self(["Unsupported answer", "Неподдерживаемый ответ", "Respuesta no compatible", "Réponse non prise en charge", "Nicht unterstützte Antwort", "إجابة غير مدعومة", "不支持此答案", "Resposta não compatível"]);
    pub(super) const DIVISION_ZERO: Self = Self(["Division by zero is undefined", "Деление на ноль не определено", "La división por cero no está definida", "La division par zéro n’est pas définie", "Die Division durch null ist nicht definiert", "القسمة على صفر غير معرّفة", "除数不能为零", "A divisão por zero não é definida"]);
    pub(super) const UNDEFINED_REAL: Self = Self(["Expression is undefined over the real numbers", "Выражение не определено на множестве действительных чисел", "La expresión no está definida en los números reales", "L’expression n’est pas définie dans les réels", "Der Ausdruck ist über den reellen Zahlen nicht definiert", "التعبير غير معرّف في الأعداد الحقيقية", "该表达式在实数范围内无定义", "A expressão não está definida nos números reais"]);
    pub(super) const SINGULAR_MATRIX: Self = Self(["The matrix is singular (determinant is zero) and has no inverse", "Матрица вырождена (определитель равен нулю), обратной матрицы не существует", "La matriz es singular (su determinante es cero) y no tiene inversa", "La matrice est singulière (son déterminant est nul) et n’est pas inversible", "Die Matrix ist singulär (Determinante null) und nicht invertierbar", "المصفوفة منفردة لأن محددها يساوي صفرًا، فلا معكوس لها", "矩阵的行列式为零，因此矩阵不可逆", "A matriz é singular (o determinante é zero) e não tem inversa"]);
    pub(super) const INTEGRAL_SEARCH: Self = Self(["The solver could not find an elementary antiderivative. Some integrals require special functions.", "Решателю не удалось найти первообразную в элементарных функциях. Для некоторых интегралов нужны специальные функции.", "No se ha encontrado una primitiva elemental. Algunas integrales requieren funciones especiales.", "Le solveur n’a pas trouvé de primitive élémentaire. Certaines intégrales nécessitent des fonctions spéciales.", "Es konnte keine elementare Stammfunktion gefunden werden. Für manche Integrale braucht man spezielle Funktionen.", "لم يتمكن البرنامج من إيجاد دالة أصلية بدلالة الدوال الابتدائية. تتطلب بعض التكاملات دوال خاصة.", "求解器未能找到用初等函数表示的原函数。有些积分需要用特殊函数表示。", "O solucionador não encontrou uma primitiva elementar. Algumas integrais exigem funções especiais."]);
    pub(super) const POLYNOMIAL_SEARCH: Self = Self(["The solver could not find all roots of this polynomial in exact form. Check the graph for possible real roots.", "Решателю не удалось найти все корни этого многочлена в точном виде. Посмотрите на графике, где могут быть действительные корни.", "No se han podido hallar todas las raíces exactas de este polinomio. Busca posibles raíces reales en la gráfica.", "Le solveur n’a pas pu déterminer toutes les racines exactes de ce polynôme. Repérez les racines réelles possibles sur le graphique.", "Es konnten nicht alle Nullstellen dieses Polynoms exakt bestimmt werden. Suche im Graphen nach möglichen reellen Nullstellen.", "لم يتمكن البرنامج من إيجاد جميع جذور كثيرة الحدود هذه بصيغة دقيقة. ابحث في الرسم البياني عن الجذور الحقيقية المحتملة.", "求解器未能求出该多项式所有根的精确值。可通过图像寻找可能的实根。", "O solucionador não conseguiu encontrar todas as raízes exatas deste polinômio. Procure possíveis raízes reais no gráfico."]);
    pub(super) const METHOD_MISMATCH: Self = Self(["The selected method does not apply to this problem. Try another method", "Выбранный способ не подходит для этой задачи. Попробуйте другой способ", "El método elegido no se aplica a este problema. Prueba otro", "La méthode choisie ne s’applique pas à ce problème. Essayez-en une autre", "Die gewählte Methode passt nicht zu dieser Aufgabe. Wähle eine andere", "الطريقة المختارة لا تناسب هذه المسألة. جرّب طريقة أخرى", "所选方法不适用于此题，请尝试其他方法", "O método escolhido não se aplica a este problema. Tente outro"]);
    pub(super) const PRIME_DOMAIN: Self = Self(["Prime factorization requires an integer greater than 1", "Разложение на простые множители определено для целых чисел больше 1", "La descomposición en factores primos requiere un entero mayor que 1", "La décomposition en facteurs premiers nécessite un entier supérieur à 1", "Die Primfaktorzerlegung erfordert eine ganze Zahl größer als 1", "يتطلب التحليل إلى عوامل أولية عددًا صحيحًا أكبر من 1", "分解质因数需要大于 1 的整数", "A fatoração em números primos exige um inteiro maior que 1"]);
    pub(super) const COMBINATORICS_DOMAIN: Self = Self(["Factorial and combinatorics require non-negative integers within bounds", "Факториал и комбинаторные функции определены для неотрицательных целых чисел", "El factorial y las funciones combinatorias requieren enteros no negativos dentro de los límites admitidos", "La factorielle et les fonctions combinatoires nécessitent des entiers positifs ou nuls dans les limites admises", "Fakultät und kombinatorische Funktionen erfordern nichtnegative ganze Zahlen im zulässigen Bereich", "تتطلب دوال المضروب والتوافقيات أعدادًا صحيحة غير سالبة ضمن الحدود المسموح بها", "阶乘和组合函数的参数必须是允许范围内的非负整数", "O fatorial e as funções combinatórias exigem inteiros não negativos dentro dos limites permitidos"]);
    pub(super) const RADICAL_PARAMETERS: Self = Self(["The expression with a root needs restrictions on the parameters. Try substituting their values", "Для выражения с корнем нужны ограничения на параметры. Попробуйте подставить их значения", "Hay que restringir los parámetros del radical. Prueba a sustituirlos por valores concretos", "Il faut imposer des conditions aux paramètres de la racine. Essayez de remplacer les paramètres par leurs valeurs", "Der Wurzelausdruck erfordert Einschränkungen für die Parameter. Setze konkrete Werte ein", "يتطلب التعبير الجذري قيودًا على المعلمات. جرّب التعويض بقيمها", "含根式的表达式需要限制参数的取值，请尝试代入具体数值", "É preciso restringir os parâmetros do radical. Tente substituí-los por valores específicos"]);
    pub(super) const SELECT_VARIABLE: Self = Self(["Multiple variables detected — choose which variable to solve for", "Уравнение содержит несколько переменных — выберите переменную для решения", "Hay varias variables. Elige la incógnita que quieres despejar", "Plusieurs variables détectées. Choisissez l’inconnue à déterminer", "Mehrere Variablen erkannt. Wähle aus, nach welcher Variablen aufgelöst werden soll", "توجد عدة متغيرات. اختر المتغير المطلوب إيجاد قيمته", "检测到多个变量，请选择要求解的变量", "Há várias variáveis. Escolha a incógnita que deseja isolar"]);
}
