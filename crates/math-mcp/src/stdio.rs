//! Bound input before parsing. One reader handles cancellation while a
//! single worker computes in order. A full queue cannot block cancellation.

use crate::rpc::{Server, failure};
use crate::wire::{MAX_ID, MAX_LINE, parse};
use rustmath::Cancellation;
use serde_json::Value;
use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};
use std::sync::{
    Mutex,
    mpsc::{self, TrySendError},
};

const MAX_PENDING: usize = 16;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Id {
    Number(i64),
    Text(String),
}

fn id(value: &Value) -> Option<Id> {
    if let Some(n) = value.as_i64() {
        Some(Id::Number(n))
    } else {
        value
            .as_str()
            .filter(|s| s.len() <= MAX_ID)
            .map(|s| Id::Text(s.to_owned()))
    }
}

#[derive(Default)]
struct Active(Mutex<BTreeMap<Id, Cancellation>>);
impl Active {
    fn begin(&self, key: &Id) -> io::Result<Option<Cancellation>> {
        let mut map = self
            .0
            .lock()
            .map_err(|_| io::Error::other("request state"))?;
        if map.contains_key(key) {
            return Ok(None);
        }
        let token = Cancellation::default();
        map.insert(key.clone(), token.clone());
        Ok(Some(token))
    }
    fn cancel(&self, key: &Id) -> io::Result<()> {
        let map = self
            .0
            .lock()
            .map_err(|_| io::Error::other("request state"))?;
        if let Some(token) = map.get(key) {
            token.cancel()
        }
        Ok(())
    }
    fn finish(&self, key: &Id, commit: impl FnOnce()) -> io::Result<bool> {
        let mut map = self
            .0
            .lock()
            .map_err(|_| io::Error::other("request state"))?;
        if map.remove(key).is_some_and(|c| !c.is_cancelled()) {
            commit();
            return Ok(true);
        }
        Ok(false)
    }
}

struct QueueItem {
    key: Id,
    frame: Box<[u8]>,
    cancel: Cancellation,
}
struct Sink<W>(Mutex<W>);
impl<W: Write> Sink<W> {
    fn send(&self, value: &Value) -> io::Result<()> {
        self.send_frame(&serde_json::to_vec(value)?)
    }
    fn send_frame(&self, bytes: &[u8]) -> io::Result<()> {
        let mut out = self
            .0
            .lock()
            .map_err(|_| io::Error::other("protocol writer"))?;
        out.write_all(bytes)?;
        out.write_all(b"\n")?;
        out.flush()
    }
}

fn process<W: Write>(
    items: mpsc::Receiver<QueueItem>,
    active: &Active,
    out: &Sink<W>,
) -> io::Result<()> {
    let mut server = Server::default();
    for QueueItem { key, frame, cancel } in items {
        if cancel.is_cancelled() {
            active.finish(&key, || {})?;
            continue;
        }
        // The reader validated these exact bytes. Keep expanded trees
        // out of the waiting queue, even for arrays of tiny values.
        let request = serde_json::from_slice(&frame)?;
        let (next, response) = server.prepare(&request, cancel);
        if active.finish(&key, || {
            if let Some(state) = next {
                server = state
            }
        })? {
            out.send_frame(&response)?;
        }
    }
    Ok(())
}

pub(crate) fn serve(input: impl BufRead, output: impl Write + Send) -> io::Result<()> {
    let active = Active::default();
    let sink = Sink(Mutex::new(output));
    let (tx, rx) = mpsc::sync_channel(MAX_PENDING);
    std::thread::scope(|scope| {
        let worker = scope.spawn(|| process(rx, &active, &sink));
        let status = receive(input, &tx, &active, &sink);
        drop(tx);
        worker
            .join()
            .map_err(|_| io::Error::other("worker stopped"))??;
        status
    })
}

fn receive<W: Write>(
    mut input: impl BufRead,
    tx: &mpsc::SyncSender<QueueItem>,
    active: &Active,
    out: &Sink<W>,
) -> io::Result<()> {
    let mut line = Vec::new();
    while read_line(&mut input, &mut line)? {
        let Some(request) = parse(&line) else {
            out.send(&failure(
                &Value::Null,
                -32700,
                "Invalid, duplicate or oversized JSON",
            ))?;
            continue;
        };
        if request["jsonrpc"] != "2.0" || !request["method"].is_string() {
            out.send(&failure(&Value::Null, -32600, "Expected JSON-RPC request"))?;
            continue;
        }
        let Some(raw) = request.get("id") else {
            if request["method"] == "notifications/cancelled"
                && let Some(key) = id(&request["params"]["requestId"])
            {
                active.cancel(&key)?;
            }
            continue;
        };
        let Some(key) = id(raw) else {
            out.send(&failure(
                &Value::Null,
                -32600,
                "Expected an integer or a string id of at most 256 bytes",
            ))?;
            continue;
        };
        let Some(cancel) = active.begin(&key)? else {
            out.send(&failure(raw, -32600, "Duplicate active id"))?;
            continue;
        };
        match tx.try_send(QueueItem {
            key,
            frame: line.as_slice().into(),
            cancel,
        }) {
            Ok(()) => {}
            Err(TrySendError::Full(item)) => {
                active.finish(&item.key, || {})?;
                out.send(&failure(raw, -32603, "Request queue is full"))?;
            }
            Err(TrySendError::Disconnected(_)) => {
                return Err(io::Error::other("worker disconnected"));
            }
        }
    }
    Ok(())
}

/// Retain at most MAX_LINE + 1 bytes even if no newline arrives.
fn read_line(input: &mut impl BufRead, buffer: &mut Vec<u8>) -> io::Result<bool> {
    buffer.clear();
    loop {
        let bytes = input.fill_buf()?;
        if bytes.is_empty() {
            return Ok(!buffer.is_empty());
        }
        let newline = bytes.iter().position(|c| *c == b'\n');
        let end = newline.unwrap_or(bytes.len());
        let take = end.min((MAX_LINE + 1).saturating_sub(buffer.len()));
        buffer.extend_from_slice(&bytes[..take]);
        input.consume(end + usize::from(newline.is_some()));
        if newline.is_some() {
            return Ok(true);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    #[test]
    fn cancellation_and_commit_are_serialized() -> io::Result<()> {
        let pending = Active::default();
        let key = Id::Number(12);
        let mut committed = false;
        let token = pending
            .begin(&key)?
            .ok_or(io::Error::other("registration"))?;
        assert!(pending.begin(&key)?.is_none());
        pending.cancel(&Id::Text("12".into()))?;
        assert!(!token.is_cancelled());
        pending.cancel(&key)?;
        assert!(token.is_cancelled());
        assert!(!pending.finish(&key, || committed = true)?);
        assert!(!committed);
        let next = pending
            .begin(&key)?
            .ok_or(io::Error::other("registration"))?;
        assert!(pending.finish(&key, || committed = true)?);
        pending.cancel(&key)?;
        assert!(committed && !next.is_cancelled());
        Ok(())
    }

    #[test]
    fn oversized_input_does_not_consume_the_following_request() -> io::Result<()> {
        let mut data = vec![b'a'; MAX_LINE * 2];
        data.extend_from_slice(b"\n{}\n");
        let mut input = &data[..];
        let mut line = Vec::new();
        assert!(read_line(&mut input, &mut line)?);
        assert_eq!(line.len(), MAX_LINE + 1);
        assert!(parse(&line).is_none());
        assert!(read_line(&mut input, &mut line)?);
        assert_eq!(parse(&line), Some(json!({})));
        Ok(())
    }
}

#[cfg(test)]
mod queue_tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn reader_handles_cancellation_while_queue_is_full() -> io::Result<()> {
        let active = Active::default();
        let sink = Sink(Mutex::new(Vec::new()));
        let (tx, rx) = mpsc::sync_channel(1);
        let frame = r#"{"jsonrpc":"2.0","id":1,"method":"ping"}"#;
        let input = format!(
            "{frame}\n{}\n{}\n",
            json!({"jsonrpc":"2.0","id":2,"method":"ping"}),
            json!({"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":1}})
        );
        receive(input.as_bytes(), &tx, &active, &sink)?;
        let item = rx.try_recv().map_err(io::Error::other)?;
        assert_eq!(item.frame.as_ref(), frame.as_bytes());
        assert!(item.cancel.is_cancelled());
        let bytes = sink.0.into_inner().map_err(|_| io::Error::other("sink"))?;
        let response: Value = serde_json::from_slice(&bytes)?;
        assert_eq!(response["id"], 2);
        assert_eq!(response["error"]["code"], -32603);
        Ok(())
    }

    #[test]
    fn compact_ids_bound_the_active_table() {
        assert!(id(&json!("x".repeat(MAX_ID))).is_some());
        assert!(id(&json!("x".repeat(MAX_ID + 1))).is_none());
    }
}
