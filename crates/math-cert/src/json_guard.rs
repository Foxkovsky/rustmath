//! Duplicate-key JSON scanner executed prior to serde deserialization.

use std::collections::BTreeSet;

use crate::CertError;

/// Maximum accepted raw JSON certificate byte length (1 MiB) to cap untrusted parse DoS.
pub const MAX_CERT_JSON_BYTES: usize = 1_048_576;

/// Scans raw JSON text and rejects oversized payloads, deep nesting, or duplicate keys.
pub fn reject_duplicate_json_keys(input: &str) -> Result<(), CertError> {
    if input.len() > MAX_CERT_JSON_BYTES {
        return Err(CertError::BudgetExceeded("json_bytes"));
    }
    let bytes = input.as_bytes();
    let mut pos = 0usize;
    scan_value(bytes, &mut pos, 0)?;
    skip_ws(bytes, &mut pos);
    if pos != bytes.len() {
        return Err(CertError::MalformedEnvelope("trailing_json_tokens"));
    }
    Ok(())
}

fn scan_value(bytes: &[u8], pos: &mut usize, depth: usize) -> Result<(), CertError> {
    if depth > 64 {
        return Err(CertError::BudgetExceeded("json_depth"));
    }
    skip_ws(bytes, pos);
    match bytes.get(*pos).copied() {
        Some(b'{') => scan_object(bytes, pos, depth + 1),
        Some(b'[') => scan_array(bytes, pos, depth + 1),
        Some(b'"') => scan_string(bytes, pos).map(|_| ()),
        Some(b't' | b'f' | b'n' | b'-' | b'0'..=b'9') => scan_primitive(bytes, pos),
        _ => Err(CertError::MalformedEnvelope("unexpected_json_token")),
    }
}

fn scan_object(bytes: &[u8], pos: &mut usize, depth: usize) -> Result<(), CertError> {
    *pos += 1;
    let mut keys = BTreeSet::new();
    skip_ws(bytes, pos);
    if bytes.get(*pos) == Some(&b'}') {
        *pos += 1;
        return Ok(());
    }
    loop {
        skip_ws(bytes, pos);
        let key = scan_string(bytes, pos)?;
        if !keys.insert(key) {
            return Err(CertError::DuplicateKey);
        }
        skip_ws(bytes, pos);
        if bytes.get(*pos) != Some(&b':') {
            return Err(CertError::MalformedEnvelope("expected_colon"));
        }
        *pos += 1;
        scan_value(bytes, pos, depth)?;
        skip_ws(bytes, pos);
        match bytes.get(*pos) {
            Some(&b',') => *pos += 1,
            Some(&b'}') => {
                *pos += 1;
                return Ok(());
            }
            _ => return Err(CertError::MalformedEnvelope("expected_object_end")),
        }
    }
}

fn scan_array(bytes: &[u8], pos: &mut usize, depth: usize) -> Result<(), CertError> {
    *pos += 1;
    skip_ws(bytes, pos);
    if bytes.get(*pos) == Some(&b']') {
        *pos += 1;
        return Ok(());
    }
    loop {
        scan_value(bytes, pos, depth)?;
        skip_ws(bytes, pos);
        match bytes.get(*pos) {
            Some(&b',') => *pos += 1,
            Some(&b']') => {
                *pos += 1;
                return Ok(());
            }
            _ => return Err(CertError::MalformedEnvelope("expected_array_end")),
        }
    }
}

fn scan_string(bytes: &[u8], pos: &mut usize) -> Result<String, CertError> {
    if bytes.get(*pos) != Some(&b'"') {
        return Err(CertError::MalformedEnvelope("expected_string"));
    }
    let start = *pos;
    *pos += 1;
    while let Some(&b) = bytes.get(*pos) {
        *pos += 1;
        if b == b'\\' {
            if *pos >= bytes.len() {
                return Err(CertError::MalformedEnvelope("unterminated_escape"));
            }
            *pos += 1;
        } else if b == b'"' {
            let slice = core::str::from_utf8(&bytes[start..*pos])
                .map_err(|_| CertError::MalformedEnvelope("invalid_utf8"))?;
            return serde_json::from_str::<String>(slice)
                .map_err(|_| CertError::MalformedEnvelope("invalid_json_string"));
        }
    }
    Err(CertError::MalformedEnvelope("unterminated_string"))
}

fn scan_primitive(bytes: &[u8], pos: &mut usize) -> Result<(), CertError> {
    while let Some(&b) = bytes.get(*pos) {
        if matches!(b, b' ' | b'\t' | b'\r' | b'\n' | b',' | b'}' | b']') {
            break;
        }
        *pos += 1;
    }
    Ok(())
}

fn skip_ws(bytes: &[u8], pos: &mut usize) {
    while matches!(bytes.get(*pos), Some(b' ' | b'\t' | b'\r' | b'\n')) {
        *pos += 1;
    }
}
