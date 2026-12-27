//! Validate the authenticated local endpoint before allocating a frame.
//! The protocol mirrors method and tool identity in modern HTTP requests.

use super::{Reply, ResponseData};
use crate::rpc::{CURRENT, LEGACY, VERSION, failure, unsupported};
use base64::{Engine, engine::general_purpose::STANDARD};
use hyper::{HeaderMap, Method, StatusCode as Code, http::request::Parts};
use serde_json::Value;
use subtle::ConstantTimeEq;

pub struct Access {
    secret: Box<[u8]>,
    hosts: [String; 2],
}

impl Access {
    pub fn new(secret: String, port: u16) -> std::io::Result<Self> {
        if !(32..=256).contains(&secret.len())
            || !secret
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"-._~+/=".contains(&c))
        {
            return Err(std::io::Error::other(
                "expected a 32 to 256 character bearer token",
            ));
        }
        Ok(Self {
            secret: secret.into_bytes().into_boxed_slice(),
            hosts: [format!("127.0.0.1:{port}"), format!("localhost:{port}")],
        })
    }

    pub fn check(&self, parts: &Parts) -> Reply<()> {
        let headers = &parts.headers;
        let host = one(headers, "host").ok_or(Code::FORBIDDEN)?;
        if !self.hosts.iter().any(|h| h.eq_ignore_ascii_case(host))
            || parts.uri.authority().is_some()
            || !self.valid_origin(headers, host)
        {
            return Err(Code::FORBIDDEN.into());
        }
        if !self.authenticated(headers) {
            return Err(Code::UNAUTHORIZED.into());
        }
        if parts.uri.path() != "/rustmath" || parts.uri.query().is_some() {
            return Err(Code::NOT_FOUND.into());
        }
        if parts.method != Method::POST {
            return Err(Code::METHOD_NOT_ALLOWED.into());
        }
        let content = one(headers, "content-type").and_then(|s| s.split(';').next());
        if !content.is_some_and(|s| s.trim().eq_ignore_ascii_case("application/json"))
            || headers.contains_key("content-encoding")
        {
            return Err(Code::UNSUPPORTED_MEDIA_TYPE.into());
        }
        if !accepts(headers, "application/json") || !accepts(headers, "text/event-stream") {
            return Err(Code::NOT_ACCEPTABLE.into());
        }
        Ok(())
    }

    fn valid_origin(&self, headers: &HeaderMap, host: &str) -> bool {
        !headers.contains_key("origin")
            || one(headers, "origin")
                .is_some_and(|origin| origin.eq_ignore_ascii_case(&format!("http://{host}")))
    }

    fn authenticated(&self, headers: &HeaderMap) -> bool {
        let Some((kind, token)) = one(headers, "authorization").and_then(|s| s.split_once(' '))
        else {
            return false;
        };
        kind.eq_ignore_ascii_case("Bearer") && bool::from(self.secret.ct_eq(token.as_bytes()))
    }
}

fn one<'a>(headers: &'a HeaderMap, name: &str) -> Option<&'a str> {
    let mut values = headers.get_all(name).iter();
    let value = values.next()?.to_str().ok()?;
    values.next().is_none().then_some(value)
}

fn accepts(headers: &HeaderMap, media: &str) -> bool {
    headers
        .get_all("accept")
        .iter()
        .filter_map(|v| v.to_str().ok())
        .flat_map(|s| s.split(','))
        .any(|part| {
            let mut fields = part.split(';').map(str::trim);
            fields.next().is_some_and(|m| m.eq_ignore_ascii_case(media))
                && fields.all(|s| match s.split_once('=') {
                    Some((k, v)) if k.trim().eq_ignore_ascii_case("q") => {
                        v.trim().parse::<f32>().is_ok_and(|q| q > 0. && q <= 1.)
                    }
                    _ => true,
                })
        })
}

fn decode(name: &str) -> Option<String> {
    if let Some(encoded) = name
        .strip_prefix("=?base64?")
        .and_then(|s| s.strip_suffix("?="))
    {
        String::from_utf8(STANDARD.decode(encoded).ok()?).ok()
    } else {
        Some(name.to_string())
    }
}

fn mirrored(headers: &HeaderMap, request: &Value) -> bool {
    if one(headers, "mcp-method") != request["method"].as_str() {
        return false;
    }
    let params = &request["params"];
    let name = match request["method"].as_str() {
        Some("tools/call" | "prompts/get") => &params["name"],
        Some("resources/read") => &params["uri"],
        _ => return !headers.contains_key("mcp-name"),
    };
    one(headers, "mcp-name")
        .and_then(decode)
        .is_some_and(|s| Some(s.as_str()) == name.as_str())
}

pub struct Envelope {
    pub legacy: Option<&'static str>,
    pub modern: bool,
}

pub fn validate(headers: &HeaderMap, request: &Value) -> Reply<Envelope> {
    let id = &request["id"];
    let mismatch = || ResponseData::json(Code::BAD_REQUEST, failure(id, -32020, "Header mismatch"));
    let meta = request["params"]["_meta"].get(VERSION);
    let version = one(headers, "mcp-protocol-version");
    if request["method"] == "initialize"
        && meta.is_none()
        && !headers.contains_key("mcp-protocol-version")
    {
        return Ok(Envelope {
            legacy: None,
            modern: false,
        });
    }
    let version = version.ok_or_else(mismatch)?;
    if let Some(legacy) = LEGACY.iter().find(|r| **r == version) {
        if meta.is_some() {
            return Err(mismatch());
        }
        let revision = (request["method"] != "initialize").then_some(*legacy);
        return Ok(Envelope {
            legacy: revision,
            modern: false,
        });
    }
    if version != CURRENT {
        return Err(ResponseData::json(
            Code::BAD_REQUEST,
            unsupported(id, version),
        ));
    }
    if meta.and_then(Value::as_str) != Some(CURRENT)
        || request.get("id").is_some() && !mirrored(headers, request)
    {
        return Err(mismatch());
    }
    Ok(Envelope {
        legacy: None,
        modern: true,
    })
}
