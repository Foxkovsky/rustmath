//! Single owner of mathematical state. Connection handlers retain only
//! bounded frames while waiting. A slow reader never owns this thread.

use super::{Reply, ResponseData, headers::Envelope};
use crate::{
    active::{Active, Id, MAX_PENDING, id},
    rpc::{Prepared, Server, failure},
    wire,
};
use hyper::{StatusCode as Code, body::Bytes};
use rustmath::Cancellation;
use serde_json::Value;
use std::{
    io,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
        mpsc,
    },
    time::{Duration, Instant},
};
use tokio::sync::oneshot;

struct Job {
    key: Id,
    cancel: Cancellation,
    frame: Bytes,
    envelope: Envelope,
    deadline: Instant,
    reply: oneshot::Sender<ResponseData>,
}

pub struct Queue {
    active: Arc<Active>,
    tx: mpsc::SyncSender<Job>,
    serial: AtomicU64,
}

struct Pending<'a>(&'a Active, Option<Id>);

impl Drop for Pending<'_> {
    fn drop(&mut self) {
        // Fresh transport keys ensure an old connection cannot cancel a
        // new modern request that happens to carry the same JSON id.
        if let Some(key) = &self.1 {
            let _ = self.0.cancel(key);
        }
    }
}

impl Queue {
    pub fn spawn() -> io::Result<Self> {
        let active = Arc::new(Active::default());
        let registry = active.clone();
        let (tx, rx) = mpsc::sync_channel(MAX_PENDING);
        std::thread::Builder::new()
            .name("mathematics".into())
            .spawn(move || {
                let mut state = Server::default();
                for job in rx {
                    if run(job, &registry, &mut state).is_err() {
                        break;
                    }
                }
            })?;
        Ok(Self {
            active,
            tx,
            serial: AtomicU64::new(1),
        })
    }

    pub fn notification(&self, message: &Value, envelope: &Envelope) -> Reply<()> {
        if !envelope.modern
            && message["method"] == "notifications/cancelled"
            && let Some(key) = id(&message["params"]["requestId"])
        {
            self.active
                .cancel(&key)
                .map_err(|_| Code::INTERNAL_SERVER_ERROR)?;
        }
        Ok(())
    }

    pub async fn submit(
        &self,
        frame: Bytes,
        envelope: Envelope,
        root: &Value,
    ) -> Reply<ResponseData> {
        let mut key = id(root).ok_or(Code::BAD_REQUEST)?;
        if envelope.modern {
            key = Id::Http(self.serial.fetch_add(1, Ordering::Relaxed));
        }
        let cancel = self
            .active
            .begin(&key)
            .map_err(|_| Code::INTERNAL_SERVER_ERROR)?
            .ok_or_else(|| {
                ResponseData::json(
                    Code::BAD_REQUEST,
                    failure(root, -32600, "Duplicate active id"),
                )
            })?;
        let _pending = Pending(&self.active, envelope.modern.then(|| key.clone()));
        let (reply, rx) = oneshot::channel();
        let job = Job {
            key: key.clone(),
            cancel,
            frame,
            envelope,
            reply,
            deadline: Instant::now() + Duration::from_secs(8),
        };
        if self.tx.try_send(job).is_err() {
            self.active
                .finish(&key, || {})
                .map_err(|_| Code::INTERNAL_SERVER_ERROR)?;
            return Err(Code::SERVICE_UNAVAILABLE.into());
        }
        rx.await.map_err(|_| Code::SERVICE_UNAVAILABLE.into())
    }
}

fn run(job: Job, active: &Active, state: &mut Server) -> io::Result<()> {
    let Job {
        key,
        cancel,
        frame,
        reply,
        envelope,
        deadline,
    } = job;
    if cancel.is_cancelled() || Instant::now() >= deadline {
        active.finish(&key, || {})?;
        let _ = reply.send(Code::REQUEST_TIMEOUT.into());
        return Ok(());
    }
    // Parse the same immutable bytes already accepted on the read side.
    let Some(request) = wire::parse(&frame) else {
        active.finish(&key, || {})?;
        let _ = reply.send(Code::BAD_REQUEST.into());
        return Ok(());
    };
    state.for_request(envelope.legacy);
    let response = state.prepare(&request, cancel);
    let _ = reply.send(commit(active, &key, state, response, deadline)?);
    Ok(())
}

fn commit(
    active: &Active,
    key: &Id,
    state: &mut Server,
    response: Prepared,
    deadline: Instant,
) -> io::Result<ResponseData> {
    let mut timely = false;
    let committed = active.finish(key, || {
        timely = Instant::now() < deadline;
        if timely && let Some(next) = response.next {
            *state = next;
        }
    })?;
    let result = if !committed || !timely {
        Code::REQUEST_TIMEOUT.into()
    } else {
        let status = if response.missing {
            Code::NOT_FOUND
        } else {
            Code::OK
        };
        ResponseData {
            status,
            body: response.bytes,
        }
    };
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn action(args: Value) -> Value {
        json!({"jsonrpc":"2.0","id":7,"method":"tools/call",
            "params":{"name":"session","arguments":args}})
    }

    #[test]
    fn cancellation_and_expiry_before_commit_both_preserve_the_snapshot() -> io::Result<()> {
        let active = Active::default();
        let mut state = Server::default();
        state.for_request(Some("2025-11-25"));
        let opened = state.handle(
            &action(json!({"action":"open","interpretation":"programmable"})),
            Cancellation::default(),
        );
        let handle = &opened["result"]["structuredContent"]["session"];
        assert!(handle.is_string());
        let edit =
            action(json!({"session":handle,"action":"define","signature":"f(t)","body":"t^2"}));
        let inspect = action(json!({"session":handle,"action":"inspect"}));
        let key = Id::Number(7);
        for (cancel, expired, want) in [(true, false, 0), (false, true, 0), (false, false, 1)] {
            let token = active.begin(&key)?.ok_or(io::Error::other("duplicate"))?;
            let response = state.prepare(&edit, token);
            assert!(response.next.is_some());
            if cancel {
                active.cancel(&key)?;
            }
            let deadline = Instant::now() + Duration::from_secs(if expired { 0 } else { 10 });
            let reply = commit(&active, &key, &mut state, response, deadline)?;
            assert_eq!(reply.status == Code::OK, want == 1);
            let report = state.handle(&inspect, Cancellation::default());
            assert_eq!(report["result"]["structuredContent"]["revision"], want);
        }
        Ok(())
    }

    #[test]
    fn late_disconnect_cannot_cancel_another_modern_request() -> io::Result<()> {
        let active = Active::default();
        let first = Id::Http(1);
        let second = Id::Http(2);
        let _token = active.begin(&first)?;
        let pending = Pending(&active, Some(first.clone()));
        active.finish(&first, || {})?;
        let next = active
            .begin(&second)?
            .ok_or(io::Error::other("duplicate"))?;
        drop(pending);
        assert!(!next.is_cancelled());
        let next_guard = Pending(&active, Some(second));
        drop(next_guard);
        assert!(next.is_cancelled());
        Ok(())
    }
}
