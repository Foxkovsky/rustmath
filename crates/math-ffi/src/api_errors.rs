//! FFI error response construction and localized fixed messages.

use math_core::{AnalysisMode, Expr, FuncKind, ParseError, RelOp, Unsupported};

use crate::dto::{
    ErrorCodeDto, LocaleDto, SolveErrorDto, SolveRequest, SolveResponse, VerifySummaryDto,
};
use crate::dto_detail::ActionHintDto;

const PARSE_PREFIX: [&str; 8] = [
    "Parse error: ",
    "Ошибка разбора: ",
    "Error de análisis: ",
    "Erreur d’analyse : ",
    "Syntaxfehler: ",
    "خطأ في التحليل: ",
    "解析错误：",
    "Erro de análise: ",
];
const PARSE_ERROR: [&str; 8] = [
    "The input could not be parsed",
    "Не удалось разобрать ввод",
    "No se pudo analizar la entrada",
    "Impossible d’analyser la saisie",
    "Die Eingabe konnte nicht analysiert werden",
    "تعذّر تحليل الإدخال",
    "无法解析输入内容",
    "Não foi possível analisar a entrada",
];

pub(super) fn recovery_hint(
    error: &Unsupported,
    expr: &Expr,
    mode: Option<AnalysisMode>,
    locale: LocaleDto,
) -> Option<&'static str> {
    let Unsupported::OutOfScope(reason) = error else {
        return None;
    };
    match (*reason, expr) {
        ("expression_undefined_over_reals", _) => real_domain_hint(expr, locale),
        ("method_problem_mismatch", Expr::Rel(RelOp::Eq, ..))
            if mode == Some(AnalysisMode::FunctionProperties) => Some(locale.pick([
                "Turn off function analysis to solve the equation. To analyze a function, enter an expression without an equals sign.",
                "Чтобы решить уравнение, отключите исследование функции. Для исследования функции введите выражение без знака равенства.",
                "Desactiva el análisis de funciones para resolver la ecuación. Para analizar una función, introduce una expresión sin el signo igual.",
                "Désactivez l’étude de fonction pour résoudre l’équation. Pour étudier une fonction, saisissez une expression sans signe égal.",
                "Schalte die Funktionsuntersuchung aus, um die Gleichung zu lösen. Gib für die Funktionsuntersuchung einen Term ohne Gleichheitszeichen ein.",
                "أوقف وضع دراسة الدالة لحل المعادلة. لدراسة دالة، أدخل تعبيرًا من دون علامة المساواة.",
                "如需求解方程，请关闭函数分析模式。如需分析函数，请输入不含等号的表达式。",
                "Desative a análise de função para resolver a equação. Para analisar uma função, insira uma expressão sem o sinal de igualdade.",
            ])),
        ("division_by_zero", Expr::Func(FuncKind::Mod, args))
            if matches!(args.as_slice(), [_, n] if n == &Expr::int(0)) => Some(locale.pick([
                "The divisor cannot be zero. Change the second argument of mod.",
                "Делитель не может быть нулём. Измените второй аргумент mod.",
                "El divisor no puede ser cero. Cambia el segundo argumento de mod.",
                "Le diviseur ne peut pas être nul. Modifiez le deuxième argument de mod.",
                "Der Divisor darf nicht null sein. Ändere das zweite Argument von mod.",
                "لا يجوز أن يكون المقسوم عليه صفرًا. غيّر الوسيط الثاني للدالة mod.",
                "除数不能为零，请修改 mod 的第二个参数。",
                "O divisor não pode ser zero. Altere o segundo argumento de mod.",
            ])),
        ("division_by_zero", Expr::Sum { .. }) => Some(locale.pick([
            "Division by zero in the sum. Check the denominator at each index, including both endpoints.",
            "В сумме возникает деление на ноль. Проверьте знаменатель при каждом значении индекса, включая обе границы.",
            "Hay una división por cero en la suma. Revisa el denominador para cada índice, incluidos ambos extremos.",
            "Division par zéro dans la somme. Vérifiez le dénominateur pour chaque indice, bornes comprises.",
            "Division durch null in der Summe. Prüfe den Nenner für jeden Index einschließlich beider Grenzen.",
            "توجد قسمة على صفر في المجموع. تحقّق من المقام عند كل قيمة لدليل الجمع، بما فيها الحدّان.",
            "求和时出现了除以零的情况。请检查每个下标对应的分母，包括上下限。",
            "Há uma divisão por zero na soma. Confira o denominador para cada índice, incluindo os dois extremos.",
        ])),
        _ => None,
    }
}

fn real_domain_hint(expr: &Expr, locale: LocaleDto) -> Option<&'static str> {
    let Expr::Func(kind, _) = expr else {
        return None;
    };
    match kind {
        FuncKind::Ln => Some(locale.pick([
            "For a real logarithm, enter a positive argument",
            "В действительных числах аргумент логарифма должен быть положительным",
            "Para calcular un logaritmo real, introduce un argumento positivo",
            "Pour calculer un logarithme réel, saisissez un argument strictement positif",
            "Gib für einen reellen Logarithmus ein positives Argument ein",
            "لحساب لوغاريتم حقيقي، أدخل عددًا موجبًا",
            "在实数范围内，对数的真数必须为正数",
            "Para calcular um logaritmo real, insira um argumento positivo",
        ])),
        FuncKind::Sqrt => Some(locale.pick([
            "A real square root requires a nonnegative radicand",
            "В действительных числах под квадратным корнем должно быть неотрицательное число",
            "Para que la raíz cuadrada sea real, el radicando debe ser no negativo",
            "Pour obtenir une racine carrée réelle, le radicande doit être positif ou nul",
            "Für eine reelle Quadratwurzel darf der Radikand nicht negativ sein",
            "للحصول على جذر تربيعي حقيقي، يجب ألا يكون العدد تحت الجذر سالبًا",
            "在实数范围内，平方根的被开方数必须非负",
            "Para que a raiz quadrada seja real, o radicando deve ser maior ou igual a zero",
        ])),
        _ => None,
    }
}

pub(super) fn error_response(
    request: &SolveRequest,
    code: ErrorCodeDto,
    message: String,
    detail: String,
    available_actions: Vec<ActionHintDto>,
) -> SolveResponse {
    SolveResponse {
        ok: false,
        problem: request.protocol_input.clone(),
        verify: VerifySummaryDto {
            passed: false,
            step_count: 0,
            overall_confidence: "none".to_owned(),
            confidence_label: request
                .locale
                .pick([
                    "Unverified",
                    "Не проверено",
                    "Sin verificar",
                    "Non vérifié",
                    "Nicht überprüft",
                    "لم يتم التحقق",
                    "未验证",
                    "Não verificado",
                ])
                .to_owned(),
        },
        error: Some(SolveErrorDto {
            code,
            message,
            detail,
        }),
        is_preview: request.preview_only,
        available_actions,
        editor_protocol: request.protocol_input.clone(),
        ..SolveResponse::default()
    }
}

pub(super) fn parse_message(error: &ParseError, locale: LocaleDto) -> String {
    let prefix = locale.pick(PARSE_PREFIX);
    let detail = locale.pick(match error.code {
        "empty_input" => [
            "empty input",
            "пустой ввод",
            "entrada vacía",
            "saisie vide",
            "leere Eingabe",
            "الإدخال فارغ",
            "输入为空",
            "entrada vazia",
        ],
        "expected_operand" => [
            "incomplete expression — expected a number or variable",
            "неполное выражение — ожидается число или переменная",
            "expresión incompleta: se esperaba un número o una variable",
            "expression incomplète : un nombre ou une variable est attendu",
            "unvollständiger Ausdruck – Zahl oder Variable erwartet",
            "التعبير غير مكتمل، يُتوقع عدد أو متغير",
            "表达式不完整，需要数字或变量",
            "expressão incompleta: era esperado um número ou uma variável",
        ],
        "unclosed_group" | "unclosed_brace" | "unclosed_paren" => [
            "unclosed bracket or parenthesis",
            "незакрытая скобка",
            "falta cerrar un paréntesis, corchete o llave",
            "parenthèse, crochet ou accolade non fermé",
            "fehlende schließende Klammer",
            "قوس غير مغلق",
            "括号未闭合",
            "parêntese, colchete ou chave sem fechamento",
        ],
        "unexpected_token" | "trailing_tokens" => [
            "unexpected symbol in expression",
            "неожиданный символ в выражении",
            "símbolo inesperado en la expresión",
            "symbole inattendu dans l’expression",
            "unerwartetes Zeichen im Ausdruck",
            "رمز غير متوقع في التعبير",
            "表达式中有意外符号",
            "símbolo inesperado na expressão",
        ],
        _ => [
            &error.message,
            "проверьте синтаксис выражения",
            "comprueba la sintaxis de la expresión",
            "vérifiez la syntaxe de l’expression",
            "überprüfe die Syntax des Ausdrucks",
            "تحقق من صياغة التعبير",
            "请检查表达式的语法",
            "verifique a sintaxe da expressão",
        ],
    });
    format!("{prefix}{detail}")
}

pub(super) fn fixed_message(code: ErrorCodeDto, locale: LocaleDto) -> String {
    locale
        .pick(match code {
            ErrorCodeDto::ParseError => PARSE_ERROR,
            ErrorCodeDto::OutOfScope => [
                "This problem is outside the supported scope",
                "Эта задача выходит за рамки поддерживаемых",
                "Este tipo de problema no es compatible",
                "Ce type de problème n’est pas pris en charge",
                "Dieser Aufgabentyp wird nicht unterstützt",
                "هذا النوع من المسائل غير مدعوم",
                "暂不支持此类问题",
                "Este tipo de problema não é compatível",
            ],
            ErrorCodeDto::NeedsAssumption => [
                "Additional assumptions are required",
                "Требуются дополнительные предположения",
                "Se necesitan hipótesis adicionales",
                "Des hypothèses supplémentaires sont nécessaires",
                "Zusätzliche Annahmen sind erforderlich",
                "يلزم وضع افتراضات إضافية",
                "需要额外的假设条件",
                "São necessárias hipóteses adicionais",
            ],
            ErrorCodeDto::StepLimitExceeded => [
                "The step limit was reached",
                "Достигнут предел числа шагов",
                "Se alcanzó el límite de pasos",
                "Le nombre maximal d’étapes a été atteint",
                "Die maximale Anzahl an Schritten wurde erreicht",
                "تم بلوغ الحد الأقصى لعدد الخطوات",
                "已达到步数上限",
                "O limite de etapas foi atingido",
            ],
            ErrorCodeDto::VerificationFailed => [
                "The result could not be verified",
                "Не удалось проверить результат",
                "No se pudo verificar el resultado",
                "Impossible de vérifier le résultat",
                "Das Ergebnis konnte nicht überprüft werden",
                "تعذّر التحقق من النتيجة",
                "无法验证结果",
                "Não foi possível verificar o resultado",
            ],
            ErrorCodeDto::InternalRenderError => [
                "The result could not be rendered",
                "Не удалось отобразить результат",
                "No se pudo mostrar el resultado",
                "Impossible d’afficher le résultat",
                "Das Ergebnis konnte nicht angezeigt werden",
                "تعذّر عرض النتيجة",
                "无法显示结果",
                "Não foi possível exibir o resultado",
            ],
        })
        .to_owned()
}

#[test]
fn unknown_parse_errors_do_not_leak_english_diagnostics() {
    let error = ParseError::new("unknown", 0, "raw diagnostic");
    assert_eq!(
        parse_message(&error, LocaleDto::En),
        "Parse error: raw diagnostic"
    );
    assert_eq!(
        parse_message(&error, LocaleDto::Zh),
        "解析错误：请检查表达式的语法"
    );
    assert_eq!(
        parse_message(&error, LocaleDto::Pt),
        "Erro de análise: verifique a sintaxe da expressão"
    );
}
