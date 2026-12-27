//! Only newline-delimited protocol messages go to stdout.
#![forbid(unsafe_code)]

fn main() -> std::io::Result<()> {
    math_mcp::serve_stdio()
}
