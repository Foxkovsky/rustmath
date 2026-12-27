#![cfg(feature = "streamable-http")]

use serde_json::{Value, json};
use std::{
    io::{BufRead, BufReader, Read, Write},
    net::TcpStream,
    process::{Child, Command, Stdio},
    time::Duration,
};

type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;

struct Service {
    child: Child,
    addr: String,
    token: String,
}

const MODERN: &str = "2026-07-28";
const BINARY: &str = env!("CARGO_BIN_EXE_rustmath-mcp-http");

impl Service {
    fn new() -> Result<Self> {
        let mut secret = [0_u8; 32];
        getrandom::fill(&mut secret).map_err(|e| e.to_string())?;
        let token = base64::Engine::encode(&base64::engine::general_purpose::STANDARD, secret);
        let mut child = Command::new(BINARY)
            .env("RUSTMATH_HTTP_TOKEN", &token)
            .env("RUSTMATH_HTTP_PORT", "0")
            .stderr(Stdio::piped())
            .stdout(Stdio::null())
            .spawn()?;
        let mut line = String::new();
        BufReader::new(child.stderr.take().ok_or("missing endpoint")?).read_line(&mut line)?;
        let addr = line
            .trim()
            .strip_prefix("http://")
            .and_then(|s| s.strip_suffix("/rustmath"))
            .ok_or("invalid endpoint")?
            .to_owned();
        assert!(addr.starts_with("127.0.0.1:"));
        Ok(Self { child, addr, token })
    }

    fn send(&self, headers: &str, data: &str) -> Result<(u16, Value)> {
        let mut stream = TcpStream::connect(&self.addr)?;
        stream.set_read_timeout(Some(Duration::from_secs(8)))?;
        write!(
            stream,
            "POST /rustmath HTTP/1.1\r\nHost: {}\r\n{headers}Content-Length: {}\r\nConnection: close\r\n\r\n{data}",
            self.addr,
            data.len()
        )?;
        let mut response = String::new();
        stream.read_to_string(&mut response)?;
        let (header, body) = response
            .split_once("\r\n\r\n")
            .ok_or("invalid HTTP framing")?;
        let status = header
            .split_whitespace()
            .nth(1)
            .ok_or("missing status")?
            .parse::<u16>()?;
        let parsed = if body.is_empty() {
            Value::Null
        } else {
            serde_json::from_str(body)?
        };
        Ok((status, parsed))
    }

    fn standard(&self) -> String {
        format!(
            "Authorization: Bearer {}\r\nAccept: application/json, text/event-stream\r\nContent-Type: application/json; charset=utf-8\r\n",
            self.token
        )
    }
    fn post(&self, headers: &str, data: &Value) -> Result<(u16, Value)> {
        self.send(&(self.standard() + headers), &data.to_string())
    }
    fn modern(&self, method: &str) -> String {
        format!("MCP-Protocol-Version: {MODERN}\r\nMcp-Method: {method}\r\n")
    }
}

impl Drop for Service {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn message(method: &str) -> Value {
    json!({"jsonrpc":"2.0","id":"a","method":method,"params":{
        "_meta":{"io.modelcontextprotocol/protocolVersion":MODERN,"io.modelcontextprotocol/clientCapabilities":{}}
    }})
}

#[test]
fn single_response_transport_mirrors_method_name_and_version() -> Result {
    let service = Service::new()?;
    let headers = service.modern("tools/call");
    let mut m = message("tools/call");
    m["params"]["name"] = json!("solve");
    m["params"]["arguments"] = json!({"expression":"2x=4"});
    for name in ["solve", "=?base64?c29sdmU=?="] {
        let (status, response) = service.post(&format!("{headers}mCP-NAME: {name}\r\n"), &m)?;
        assert_eq!(status, 200);
        assert_eq!(
            response["result"]["structuredContent"]["solutions"],
            r"\{2\}"
        );
    }
    for h in [
        String::new(),
        headers.clone(),
        service.modern("tools/list"),
        format!("{headers}Mcp-Name: parse\r\n"),
        format!("{headers}Mcp-Name: solve\r\nMcp-Name: solve\r\n"),
        format!("{headers}Mcp-Name: =?base64?bad?=\r\n"),
    ] {
        let (status, response) = service.post(&h, &m)?;
        assert_eq!(status, 400);
        assert_eq!(response["error"]["code"], -32020);
    }
    let mut unknown = message("tools/list");
    unknown["params"]["_meta"]["io.modelcontextprotocol/protocolVersion"] = json!("2099-01-01");
    let (status, reply) = service.post(
        "MCP-Protocol-Version: 2099-01-01\r\nMcp-Method: tools/list\r\n",
        &unknown,
    )?;
    assert_eq!(status, 400);
    assert_eq!(reply["error"]["code"], -32022);
    let (status, reply) = service.post(&service.modern("missing"), &message("missing"))?;
    assert_eq!(status, 404);
    assert_eq!(reply["error"]["code"], -32601);
    Ok(())
}

#[test]
fn explicit_local_authorization_and_frame_limits() -> Result {
    let service = Service::new()?;
    let m = message("ping");
    let headers = service.modern("ping");
    assert_eq!(service.send(&headers, &m.to_string())?.0, 401);
    assert_eq!(
        service.post(&format!("{headers}Origin: null\r\n"), &m)?.0,
        403
    );
    let local = format!("{headers}Origin: http://{}\r\n", service.addr);
    assert_eq!(service.post(&local, &m)?.0, 200);
    let full = service.standard() + &local;
    assert_eq!(
        service
            .send(
                &full.replace("text/event-stream", "text/event-stream;q=0"),
                &m.to_string()
            )?
            .0,
        406
    );
    let text = m.to_string();
    let limit = text.clone() + &" ".repeat(1024 * 1024 - text.len());
    assert_eq!(service.send(&full, &limit)?.0, 200);
    assert_eq!(service.send(&full, &(limit + " "))?.0, 413);
    assert_eq!(service.send(&full, r#"{"id":1,"id":2}"#)?.0, 400);
    assert_eq!(service.post(&headers, &m)?.0, 200);
    Ok(())
}

#[test]
fn older_handshake_and_modern_discovery_coexist_without_implicit_math_state() -> Result {
    let service = Service::new()?;
    for version in ["2025-11-25", "2025-06-18"] {
        let params = json!({"protocolVersion":version,"capabilities":{},"clientInfo":{"name":"checks","version":"1"}});
        let init = json!({"jsonrpc":"2.0","id":0,"method":"initialize","params":params});
        let (status, reply) = service.post("", &init)?;
        assert_eq!(status, 200);
        assert_eq!(reply["result"]["protocolVersion"], version);
        let headers = format!("MCP-Protocol-Version: {version}\r\n");
        let done = json!({"jsonrpc":"2.0","method":"notifications/initialized"});
        assert_eq!(service.post(&headers, &done)?, (202, Value::Null));
        let list = json!({"jsonrpc":"2.0","id":1,"method":"tools/list"});
        assert_eq!(service.post(&headers, &list)?.0, 200);
    }
    let (status, reply) = service.post(
        &service.modern("server/discover"),
        &message("server/discover"),
    )?;
    assert_eq!(status, 200);
    assert_eq!(reply["result"]["supportedVersions"][0], MODERN);
    Ok(())
}

#[test]
fn no_listener_without_explicit_owner_credentials() -> Result {
    let out = Command::new(BINARY)
        .env_remove("RUSTMATH_HTTP_TOKEN")
        .output()?;
    assert!(!out.status.success());
    assert!(!String::from_utf8_lossy(&out.stderr).contains("http://"));
    Ok(())
}
