//! Optional single-owner loopback service. The regular stdio binary has
//! no listener. This server sends one JSON response for each request.

mod headers;
mod worker;

use crate::{active, rpc::failure, wire};
use headers::Access;
use http_body_util::{BodyExt, Full, Limited};
use hyper::{
    Request, Response, StatusCode as Code,
    body::{Bytes, Incoming},
    server::conn::http1,
    service::service_fn,
};
use hyper_util::rt::{TokioIo, TokioTimer};
use serde_json::Value;
use std::{convert::Infallible, env, io, net::Ipv4Addr, sync::Arc, time::Duration};
use tokio::{net::TcpListener, sync::Semaphore, time::timeout};
use worker::Queue;

const MAX_CONNECTIONS: usize = 24;
const REQUEST_TIME: Duration = Duration::from_secs(16);
const BODY_TIME: Duration = Duration::from_secs(5);

struct ResponseData {
    status: Code,
    body: Vec<u8>,
}
type Reply<T> = Result<T, ResponseData>;

impl From<Code> for ResponseData {
    fn from(status: Code) -> Self {
        Self {
            status,
            body: vec![],
        }
    }
}

impl ResponseData {
    fn json(status: Code, value: Value) -> Self {
        Self {
            status,
            body: value.to_string().into_bytes(),
        }
    }

    fn send(self) -> Response<Full<Bytes>> {
        let mut response = Response::new(Full::new(Bytes::from(self.body)));
        *response.status_mut() = self.status;
        let h = response.headers_mut();
        h.insert(
            "cache-control",
            hyper::header::HeaderValue::from_static("no-store"),
        );
        if self.status == Code::UNAUTHORIZED {
            h.insert(
                "www-authenticate",
                hyper::header::HeaderValue::from_static("Bearer"),
            );
        }
        if self.status == Code::METHOD_NOT_ALLOWED {
            h.insert("allow", hyper::header::HeaderValue::from_static("POST"));
        }
        if self.status != Code::ACCEPTED {
            h.insert(
                "content-type",
                hyper::header::HeaderValue::from_static("application/json"),
            );
        }
        response
    }
}

struct Service {
    access: Access,
    queue: Queue,
}

impl Service {
    async fn request(&self, req: Request<Incoming>) -> Reply<ResponseData> {
        let (parts, body) = req.into_parts();
        self.access.check(&parts)?;
        let limited = Limited::new(body, wire::MAX_LINE);
        let frame = timeout(BODY_TIME, limited.collect())
            .await
            .map_err(|_| Code::REQUEST_TIMEOUT)?
            .map_err(|_| Code::PAYLOAD_TOO_LARGE)?
            .to_bytes();
        let mut request = wire::parse(&frame).ok_or_else(|| {
            ResponseData::json(
                Code::BAD_REQUEST,
                failure(&Value::Null, -32700, "Invalid or duplicate JSON"),
            )
        })?;
        if request["jsonrpc"] != "2.0"
            || !request["method"].is_string()
            || request.get("id").is_some_and(|id| active::id(id).is_none())
        {
            return Err(ResponseData::json(
                Code::BAD_REQUEST,
                failure(
                    &Value::Null,
                    -32600,
                    "Expected JSON-RPC request or notification",
                ),
            ));
        }
        let version = headers::validate(&parts.headers, &request)?;
        if request.get("id").is_none() {
            self.queue.notification(&request, &version)?;
            return Ok(Code::ACCEPTED.into());
        }
        let id = request["id"].take();
        drop(request);
        self.queue.submit(frame, version, &id).await
    }
}

async fn listen(port: u16, token: String) -> io::Result<()> {
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, port)).await?;
    let addr = listener.local_addr()?;
    let service = Arc::new(Service {
        access: Access::new(token, addr.port())?,
        queue: Queue::spawn()?,
    });
    let slots = Arc::new(Semaphore::new(MAX_CONNECTIONS));
    eprintln!("http://{addr}/rustmath");
    loop {
        let permit = slots
            .clone()
            .acquire_owned()
            .await
            .map_err(io::Error::other)?;
        let (socket, peer) = listener.accept().await?;
        if !peer.ip().is_loopback() {
            continue;
        }
        let app = service.clone();
        tokio::spawn(async move {
            let _slot = permit;
            let handler = service_fn(move |request| {
                let app = app.clone();
                async move {
                    let result = app.request(request).await.unwrap_or_else(|reply| reply);
                    Ok::<_, Infallible>(result.send())
                }
            });
            let mut http = http1::Builder::new();
            http.keep_alive(false)
                .max_headers(64)
                .max_buf_size(32 * 1024)
                .timer(TokioTimer::new())
                .header_read_timeout(BODY_TIME);
            let work = http.serve_connection(TokioIo::new(socket), handler);
            let _ = timeout(REQUEST_TIME, work).await;
        });
    }
}

pub fn serve() -> io::Result<()> {
    let token = env::var("RUSTMATH_HTTP_TOKEN")
        .map_err(|_| io::Error::other("RUSTMATH_HTTP_TOKEN is required"))?;
    let port = env::var("RUSTMATH_HTTP_PORT")
        .unwrap_or_else(|_| "0".into())
        .parse::<u16>()
        .map_err(|_| io::Error::other("invalid local port"))?;
    tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()?
        .block_on(listen(port, token))
}
