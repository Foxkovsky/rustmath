use crate::{Diagnostic, Span};
use math_kernel::Budget;

#[derive(Clone, Copy, Debug)]
pub(super) struct Token<'s> {
    pub raw: &'s str,
    pub span: Span,
}

fn interior(input: &str) -> Result<Span, Diagnostic> {
    let s = input.trim();
    let start = input.len() - input.trim_start().len();
    for (open, close) in [("$$", "$$"), ("$", "$"), (r"\(", r"\)"), (r"\[", r"\]")] {
        if let Some(after) = s.strip_prefix(open) {
            let body = after.strip_suffix(close).ok_or_else(|| {
                Diagnostic::syntax(Span::new(start, start + s.len()), "unclosed math delimiter")
            })?;
            let first = start + open.len();
            return Ok(Span::new(first, first + body.len()));
        }
    }
    Ok(Span::new(start, start + s.len()))
}

fn take(s: &str) -> usize {
    let Some(c) = s.chars().next() else {
        return 0;
    };
    if c == '\\' {
        let n = s[1..].bytes().take_while(u8::is_ascii_alphabetic).count();
        return if n > 0 {
            n + 1
        } else {
            1 + s[1..].chars().next().map_or(0, char::len_utf8)
        };
    }
    if c.is_ascii_digit() {
        let n = s.bytes().take_while(u8::is_ascii_digit).count();
        if let Some(frac) = s[n..].strip_prefix('.') {
            return n + 1 + frac.bytes().take_while(u8::is_ascii_digit).count();
        }
        return n;
    }
    c.len_utf8()
}

fn space(raw: &str) -> bool {
    raw.chars().all(char::is_whitespace)
        || matches!(
            raw,
            r"\,"
                | r"\!"
                | r"\;"
                | r"\:"
                | r"\ "
                | r"\quad"
                | r"\qquad"
                | r"\thinspace"
                | r"\enspace"
                | "~"
        )
}

fn sizing_command(raw: &str) -> bool {
    matches!(
        raw,
        r"\left"
            | r"\right"
            | r"\big"
            | r"\Big"
            | r"\bigg"
            | r"\Bigg"
            | r"\bigl"
            | r"\bigr"
            | r"\Bigl"
            | r"\Bigr"
    )
}

fn pair<'s>(
    fences: &mut Vec<&'s str>,
    size: Token<'s>,
    raw: &'s str,
    span: &mut Span,
) -> Result<&'s str, Diagnostic> {
    // The direction carries meaning for bars even after sizing is discarded.
    let raw = match (size.raw, raw) {
        (r"\left" | r"\bigl" | r"\Bigl", "|") => r"\lvert",
        (r"\right" | r"\bigr" | r"\Bigr", "|") => r"\rvert",
        _ => raw,
    };
    let expected = match raw {
        "(" => Some(")"),
        "[" => Some("]"),
        r"\{" => Some(r"\}"),
        r"\lvert" => Some(r"\rvert"),
        "|" => Some("|"),
        _ => None,
    };
    if size.raw == r"\left" {
        fences.push(
            expected.ok_or_else(|| Diagnostic::syntax(*span, "expected an opening delimiter"))?,
        );
    } else if size.raw == r"\right" {
        if fences.pop() != Some(raw) {
            return Err(Diagnostic::syntax(*span, "mismatched sized delimiters"));
        }
    } else if expected.is_none() && !matches!(raw, ")" | "]" | r"\}" | r"\rvert") {
        return Err(Diagnostic::syntax(
            *span,
            "expected a delimiter after sizing command",
        ));
    }
    span.start = size.span.start;
    Ok(raw)
}

pub(super) fn tokens<'s>(
    input: &'s str,
    budget: &mut Budget,
) -> Result<Vec<Token<'s>>, Diagnostic> {
    budget.input(input.len())?;
    budget.work(input.len() as u64)?;
    let region = interior(input)?;
    let mut list = Vec::new();
    let mut index = region.start;
    let mut fences = Vec::new();
    let mut sizing: Option<Token<'s>> = None;
    while index < region.end {
        let rest = &input[index..region.end];
        let first = index;
        index += take(rest);
        let mut raw = &input[first..index];
        let mut span = Span::new(first, index);
        if space(raw) {
            continue;
        }
        if let Some(size) = sizing.take() {
            raw = pair(&mut fences, size, raw, &mut span)?;
        } else if sizing_command(raw) {
            sizing = Some(Token { raw, span });
            continue;
        }
        if raw.ends_with('.') || raw == "." {
            return Err(Diagnostic::syntax(
                span,
                "a decimal point needs digits on both sides",
            ));
        }
        if matches!(raw, "%" | "#" | "$" | "\x60" | "'" | r"\" | "\0") {
            return Err(Diagnostic::syntax(span, "unexpected input in math mode"));
        }
        budget.reserve(2 * size_of::<Token>())?;
        list.push(Token { raw, span });
    }
    if sizing.is_some() || !fences.is_empty() {
        return Err(Diagnostic::syntax(region, "unclosed sizing command"));
    }
    list.push(Token {
        raw: "",
        span: Span::new(index, index),
    });
    Ok(list)
}
