//! Internal transport entry points for the RustMath server executables.
//! No request can switch transports or change a listening address.

#![forbid(unsafe_code)]
mod active;
mod catalog;
#[cfg(feature = "streamable-http")]
mod http;
mod output;
mod rpc;
mod sessions;
mod stdio;
mod tools;
mod wire;

pub fn serve_stdio() -> std::io::Result<()> {
    stdio::serve(std::io::stdin().lock(), std::io::stdout())
}

#[cfg(feature = "streamable-http")]
pub fn serve_http() -> std::io::Result<()> {
    http::serve()
}
