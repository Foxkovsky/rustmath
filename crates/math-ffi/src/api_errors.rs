//! FFI error response construction and localized fixed messages.

use math_core::{Expr, FuncKind, ParseError};

use crate::dto::{
    ErrorCodeDto, LocaleDto, SolveErrorDto, SolveRequest, SolveResponse, VerifySummaryDto,
};
use crate::dto_detail::ActionHintDto;

pub(super) fn real_domain_hint(expr: &Expr, locale: LocaleDto) -> Option<&'static str> {
    let Expr::Func(kind, _) = expr else {
        return None;
    };
    match (kind, locale) {
        (FuncKind::Ln, LocaleDto::En) => Some("For a real logarithm, enter a positive argument"),
        (FuncKind::Ln, LocaleDto::Ru) => {
            Some("В действительных числах аргумент логарифма должен быть положительным")
        }
        (FuncKind::Sqrt, LocaleDto::En) => {
            Some("A real square root requires a nonnegative radicand")
        }
        (FuncKind::Sqrt, LocaleDto::Ru) => {
            Some("В действительных числах под квадратным корнем должно быть неотрицательное число")
        }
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
            confidence_label: match request.locale {
                LocaleDto::En => "Unverified".to_owned(),
                LocaleDto::Ru => "Не проверено".to_owned(),
            },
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
    let ru = locale == LocaleDto::Ru;
    let detail = match error.code {
        "empty_input" => Some(if ru {
            "пустой ввод"
        } else {
            "empty input"
        }),
        "expected_operand" => Some(if ru {
            "неполное выражение — ожидается число или переменная"
        } else {
            "incomplete expression — expected a number or variable"
        }),
        "unclosed_group" | "unclosed_brace" | "unclosed_paren" => Some(if ru {
            "незакрытая скобка"
        } else {
            "unclosed bracket or parenthesis"
        }),
        "unexpected_token" | "trailing_tokens" => Some(if ru {
            "неожиданный символ в выражении"
        } else {
            "unexpected symbol in expression"
        }),
        _ => None,
    };
    match (locale, detail) {
        (LocaleDto::En, Some(text)) => format!("Parse error: {text}"),
        (LocaleDto::Ru, Some(text)) => format!("Ошибка разбора: {text}"),
        (LocaleDto::En, None) => format!("Parse error: {}", error.message),
        (LocaleDto::Ru, None) => "Ошибка разбора: проверьте синтаксис выражения".to_owned(),
    }
}

pub(super) fn fixed_message(code: ErrorCodeDto, locale: LocaleDto) -> String {
    let english = match code {
        ErrorCodeDto::ParseError => "The input could not be parsed",
        ErrorCodeDto::OutOfScope => "This problem is outside the supported scope",
        ErrorCodeDto::NeedsAssumption => "Additional assumptions are required",
        ErrorCodeDto::StepLimitExceeded => "The step limit was reached",
        ErrorCodeDto::VerificationFailed => "The result could not be verified",
        ErrorCodeDto::InternalRenderError => "The result could not be rendered",
    };
    match locale {
        LocaleDto::En => english.to_owned(),
        LocaleDto::Ru => match code {
            ErrorCodeDto::ParseError => "Не удалось разобрать ввод".to_owned(),
            ErrorCodeDto::OutOfScope => "Эта задача выходит за рамки поддерживаемых".to_owned(),
            ErrorCodeDto::NeedsAssumption => "Требуются дополнительные предположения".to_owned(),
            ErrorCodeDto::StepLimitExceeded => "Достигнут предел числа шагов".to_owned(),
            ErrorCodeDto::VerificationFailed => "Не удалось проверить результат".to_owned(),
            ErrorCodeDto::InternalRenderError => "Не удалось отобразить результат".to_owned(),
        },
    }
}
