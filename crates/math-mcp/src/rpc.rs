//! The current revision carries version and capabilities on each request.
//! A process can also negotiate one of the revisions with an initial handshake.

use crate::{catalog, sessions::Sessions, tools};
use rustmath::Cancellation;
use serde_json::{Value, json};

pub(crate) const CURRENT: &str = "2026-07-28";
pub(crate) const LEGACY: [&str; 2] = ["2025-11-25", "2025-06-18"];
pub(crate) const VERSION: &str = "io.modelcontextprotocol/protocolVersion";
const CLIENT: &str = "io.modelcontextprotocol/clientCapabilities";
const INFO: &str = "io.modelcontextprotocol/serverInfo";

#[derive(Clone, Debug, Default)]
pub(crate) struct Server {
    negotiated: Option<&'static str>,
    sessions: Sessions,
}

fn identity() -> Value {
    json!({"name":"rustmath-mcp","version":env!("CARGO_PKG_VERSION"),"title":"RustMath"})
}
fn capabilities() -> Value {
    json!({"tools":{"listChanged":false}})
}

pub(crate) fn failure(id: &Value, code: i64, message: &str) -> Value {
    json!({"jsonrpc":"2.0","id":id,"error":{"code":code,"message":message}})
}

fn versions() -> [&'static str; 3] {
    [CURRENT, LEGACY[0], LEGACY[1]]
}

pub(crate) fn unsupported(id: &Value, requested: &str) -> Value {
    let mut error = failure(id, -32022, "Unsupported protocol version");
    error["error"]["data"] = json!({"supported":versions(),"requested":requested});
    error
}

pub(crate) struct Prepared {
    pub next: Option<Server>,
    pub bytes: Vec<u8>,
    #[cfg(feature = "streamable-http")]
    pub missing: bool,
}

fn sanitized_id(raw: &Value) -> &Value {
    match raw {
        Value::String(_) | Value::Number(_) | Value::Null => raw,
        _ => &Value::Null,
    }
}

fn catch_prepare<F>(request: &Value, f: F) -> Result<Value, Prepared>
where
    F: FnOnce() -> Value,
{
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_err(|_| {
        let bytes = if request.is_object() && request.get("id").is_none() {
            Vec::new()
        } else {
            failure(
                sanitized_id(&request["id"]),
                -32603,
                "Internal error while evaluating request",
            )
            .to_string()
            .into_bytes()
        };
        Prepared {
            next: None,
            bytes,
            #[cfg(feature = "streamable-http")]
            missing: false,
        }
    })
}

impl Server {
    #[cfg(feature = "streamable-http")]
    pub(crate) fn for_request(&mut self, revision: Option<&'static str>) {
        self.negotiated = revision;
    }
    /// Prepare a reply before publishing state. Transport cancellation
    /// can discard the transaction without refunding actual work.
    pub(crate) fn prepare(&self, request: &Value, cancel: Cancellation) -> Prepared {
        let mut candidate = self.clone();
        let reply = match catch_prepare(request, || candidate.handle(request, cancel)) {
            Ok(reply) => reply,
            Err(prepared) => return prepared,
        };
        let Some(bytes) = crate::wire::encode(&reply) else {
            let error = failure(
                &request["id"],
                -32603,
                "Response too large. Request fewer details",
            );
            return Prepared {
                next: None,
                bytes: error.to_string().into_bytes(),
                #[cfg(feature = "streamable-http")]
                missing: false,
            };
        };
        let success = reply.get("error").is_none() && reply["result"]["isError"] != true;
        Prepared {
            next: success.then_some(candidate),
            bytes,
            #[cfg(feature = "streamable-http")]
            missing: reply["error"]["code"] == -32601,
        }
    }

    pub(crate) fn handle(&mut self, request: &Value, cancel: Cancellation) -> Value {
        let id = &request["id"];
        let method = request["method"].as_str().unwrap_or_default();
        let fallback = json!({});
        let params = request.get("params").unwrap_or(&fallback);
        let invalid = |message| failure(id, -32602, message);
        if !params.is_object() || params.get("_meta").is_some_and(|m| !m.is_object()) {
            return invalid("Expected an object for parameters and metadata");
        }
        let meta = &params["_meta"];
        let modern = meta.get(VERSION).is_some();
        if modern {
            let Some(revision) = meta[VERSION].as_str() else {
                return invalid("Invalid protocol version");
            };
            if revision != CURRENT {
                return unsupported(id, revision);
            }
            if !meta[CLIENT].is_object() {
                return invalid("Missing client capabilities");
            }
            if method == "initialize" {
                return failure(id, -32601, "Use server/discover for this revision");
            }
        } else if method == "initialize" {
            return self.initialize(id, params);
        } else if self.negotiated.is_none() && method != "ping" {
            return invalid("Supply per-request protocol metadata or initialize the client");
        }
        let mut result = match method {
            "server/discover" if modern => json!({
                "supportedVersions":versions(), "capabilities":capabilities()
            }),
            "ping" => json!({}),
            "tools/list" if params.get("cursor").is_none() => json!({"tools":catalog::list()}),
            "tools/list" => return invalid("This catalog has no further pages"),
            "tools/call" => {
                let Some(name) = params["name"].as_str() else {
                    return invalid("Expected a tool name");
                };
                let Some(spec) = catalog::get(name) else {
                    return invalid("Unknown tool");
                };
                let args = params.get("arguments").unwrap_or(&fallback);
                if !args.is_object() {
                    return invalid("Expected a tool arguments object");
                }
                tools::call(spec, args, &mut self.sessions, cancel)
            }
            _ => return failure(id, -32601, "Method not found"),
        };
        if modern {
            result["resultType"] = json!("complete");
            if matches!(method, "server/discover" | "tools/list") {
                // Only discovery and the static catalog are public. Tools
                // never cache a result or expose a context through metadata.
                result["ttlMs"] = json!(60_000);
                result["cacheScope"] = json!("public");
            }
            result["_meta"] = json!({(INFO):identity()});
        }
        json!({"jsonrpc":"2.0","id":id,"result":result})
    }

    fn initialize(&mut self, id: &Value, params: &Value) -> Value {
        if self.negotiated.is_some() {
            return failure(id, -32600, "Already initialized");
        }
        let client = &params["clientInfo"];
        if !params["protocolVersion"].is_string()
            || !params["capabilities"].is_object()
            || !client["name"].is_string()
            || !client["version"].is_string()
        {
            return failure(
                id,
                -32602,
                "Expected protocolVersion, capabilities and clientInfo",
            );
        }
        let revision = LEGACY
            .into_iter()
            .find(|r| params["protocolVersion"] == *r)
            .unwrap_or(LEGACY[0]);
        self.negotiated = Some(revision);
        json!({"jsonrpc":"2.0","id":id,"result":{
            "protocolVersion":revision, "serverInfo":identity(), "capabilities":capabilities(),
            "instructions":"Write all mathematical inputs in LaTeX. Inspect the interpretation, verdict, domain and obligations. A checked implication can still have extra candidates."
        }})
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[allow(clippy::panic)]
    fn panic_in_prepare_returns_internal_error_without_advancing_state() {
        let req = json!({"jsonrpc": "2.0", "id": 42, "method": "tools/list"});
        let Err(prepared) = catch_prepare(&req, || -> Value { panic!("simulated kernel panic") })
        else {
            unreachable!();
        };
        assert!(prepared.next.is_none());
        let body: Value = serde_json::from_slice(&prepared.bytes).unwrap_or(Value::Null);
        assert_eq!(body["jsonrpc"], "2.0");
        assert_eq!(body["id"], 42);
        assert_eq!(body["error"]["code"], -32603);

        // Notification without "id" must not produce a JSON-RPC reply body.
        let notif = json!({"jsonrpc": "2.0", "method": "notifications/initialized"});
        let Err(notif_out) = catch_prepare(&notif, || -> Value { panic!("simulated") }) else {
            unreachable!();
        };
        assert!(notif_out.next.is_none());
        assert!(notif_out.bytes.is_empty());

        // Non-scalar "id" is sanitized to null, and server state stays usable afterwards.
        let bad_id = json!({"jsonrpc": "2.0", "id": {"bad": true}, "method": "tools/list"});
        let Err(bad_out) = catch_prepare(&bad_id, || -> Value { panic!("simulated") }) else {
            unreachable!();
        };
        let bad_body: Value = serde_json::from_slice(&bad_out.bytes).unwrap_or(Value::Null);
        assert!(bad_body["id"].is_null());
        assert_eq!(bad_body["error"]["code"], -32603);

        let server = Server::default();
        let ping = json!({"jsonrpc": "2.0", "id": 43, "method": "ping"});
        let after = server.prepare(&ping, Cancellation::default());
        let ok_body: Value = serde_json::from_slice(&after.bytes).unwrap_or(Value::Null);
        assert!(ok_body.get("result").is_some());
    }
}
