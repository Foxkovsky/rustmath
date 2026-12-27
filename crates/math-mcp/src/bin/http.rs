//! Explicit opt-in local HTTP transport.
#![forbid(unsafe_code)]

fn main() -> std::io::Result<()> {
    math_mcp::serve_http()
}
