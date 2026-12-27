//! Local Model Context Protocol server. The library owns all mathematical
//! decisions. Only newline-delimited protocol messages go to stdout.

#![forbid(unsafe_code)]
mod catalog;
mod output;
mod rpc;
mod sessions;
mod stdio;
mod tools;
mod wire;

fn main() -> std::io::Result<()> {
    stdio::serve(std::io::stdin().lock(), std::io::stdout())
}
