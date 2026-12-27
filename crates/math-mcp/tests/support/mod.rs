//! Line client for a real instance of the server binary.

use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{self, Receiver};
use std::time::Duration;

pub type Result<T = ()> = std::result::Result<T, Box<dyn std::error::Error>>;

pub struct Client {
    child: Child,
    lines: Receiver<std::io::Result<String>>,
    next: u64,
}

impl Client {
    pub fn new() -> Result<Self> {
        let mut child = Command::new(env!(concat!("CARGO_BIN_EXE_", "rustmath-mcp")))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let stdout = child.stdout.take().ok_or("missing output")?;
        let (tx, lines) = mpsc::channel();
        std::thread::spawn(move || {
            for line in BufReader::new(stdout).lines() {
                if tx.send(line).is_err() {
                    break;
                }
            }
        });
        Ok(Self {
            child,
            lines,
            next: 0,
        })
    }

    pub fn send(&mut self, line: &str) -> Result {
        let input = self.child.stdin.as_mut().ok_or("missing input")?;
        writeln!(input, "{line}")?;
        input.flush()?;
        Ok(())
    }
    pub fn receive(&self) -> Result<Value> {
        Ok(serde_json::from_str(
            &self.lines.recv_timeout(Duration::from_secs(8))??,
        )?)
    }
    pub fn request(&mut self, method: &str, params: Value) -> Result<Value> {
        self.next += 1;
        self.send(
            &json!({"jsonrpc":"2.0","id":self.next,"method":method,"params":params}).to_string(),
        )?;
        let response = self.receive()?;
        assert_eq!(response["jsonrpc"], "2.0");
        assert_eq!(response["id"], self.next);
        Ok(response)
    }

    pub fn modern(&mut self, method: &str, mut params: Value) -> Result<Value> {
        params["_meta"] = json!({"io.modelcontextprotocol/protocolVersion":"2026-07-28",
            "io.modelcontextprotocol/clientCapabilities":{}});
        let response = self.request(method, params)?;
        if let Some(result) = response.get("result") {
            assert_eq!(result["resultType"], "complete");
            assert_eq!(
                result["_meta"]["io.modelcontextprotocol/serverInfo"]["name"],
                "rustmath-mcp"
            );
        }
        Ok(response)
    }
    pub fn invoke(&mut self, name: &str, args: Value, is_error: bool) -> Result<Value> {
        let response = self.modern("tools/call", json!({"name":name,"arguments":args}))?;
        let result = &response["result"];
        assert_eq!(result["isError"], is_error, "{response}");
        let rendered = result["content"][0]["text"]
            .as_str()
            .ok_or("missing text")?;
        let data = &result["structuredContent"];
        assert_eq!(serde_json::from_str::<Value>(rendered)?, *data);
        assert!(data["status"].is_string());
        Ok(data.clone())
    }
    pub fn call(&mut self, name: &str, args: Value) -> Result<Value> {
        self.invoke(name, args, false)
    }
}

impl Drop for Client {
    fn drop(&mut self) {
        drop(self.child.stdin.take());
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
