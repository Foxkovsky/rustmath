//! Shared transport limits. Frames are bounded both by encoded length and
//! by JSON structural punctuation outside strings, before tree allocation.
use serde_json::Value;
use std::io::{self, Write};

pub(crate) const MAX_LINE: usize = 1024 * 1024;
pub(crate) const MAX_OUTPUT: usize = 4 * MAX_LINE;
pub(crate) const MAX_TOKENS: usize = 65_536;
pub(crate) const MAX_ID: usize = 256;

fn within_structure_limit(bytes: &[u8]) -> bool {
    let (mut quoted, mut escaped) = (false, false);
    let mut count = 0;
    for c in bytes {
        if escaped {
            escaped = false;
        } else if *c == b'"' {
            quoted = !quoted;
        } else if quoted {
            escaped = *c == b'\\';
        } else if matches!(*c, b'[' | b'{' | b',' | b':') {
            count += 1;
            if count > MAX_TOKENS {
                return false;
            }
        }
    }
    true
}

pub(crate) fn parse(line: &[u8]) -> Option<Value> {
    if line.len() > MAX_LINE || !within_structure_limit(line) {
        return None;
    }
    let text = std::str::from_utf8(line).ok()?;
    rustmath::reject_duplicate_json_keys(text).ok()?;
    serde_json::from_str(text).ok()
}

struct Capped {
    data: Vec<u8>,
    limit: usize,
}

impl Write for Capped {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if buf.len() > self.limit.saturating_sub(self.data.len()) {
            return Err(io::Error::other("output limit"));
        }
        self.data.extend_from_slice(buf);
        Ok(buf.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

pub(crate) fn bounded(value: &impl serde::Serialize, limit: usize) -> Option<Vec<u8>> {
    let mut writer = Capped {
        data: vec![],
        limit,
    };
    serde_json::to_writer(&mut writer, value).ok()?;
    Some(writer.data)
}

pub(crate) fn encode(value: &Value) -> Option<Vec<u8>> {
    bounded(value, MAX_OUTPUT)
}

/// Tool results carry JSON twice, once in text and once in structured data.
pub(crate) fn text(value: &Value) -> Option<String> {
    String::from_utf8(bounded(value, MAX_OUTPUT / 2)?).ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn structure_budget_counts_delimiters_only_outside_strings() {
        let v = json!({"string":r#"\"[,:{\\,"#.repeat(MAX_TOKENS/2)});
        assert_eq!(parse(v.to_string().as_bytes()), Some(v));
        let flat = format!("[{}0]", "0,".repeat(MAX_TOKENS));
        assert!(flat.len() < MAX_LINE);
        assert!(parse(flat.as_bytes()).is_none());
    }

    #[test]
    fn serialized_bytes_include_utf8_and_escaping() {
        let v = json!({"alpha":"π\n\""});
        let data = v.to_string().into_bytes();
        assert!(bounded(&v, data.len() - 1).is_none());
        assert_eq!(bounded(&v, data.len()), Some(data));
        let huge = json!("\n".repeat(MAX_OUTPUT / 4));
        assert!(text(&huge).is_none());
        assert!(encode(&huge).is_some());
    }
}
