#![forbid(unsafe_code)]
//! Standalone runnable binary for Track 1 (`ecp5_live_bench`):
//!   cargo run --offline --release -p noble-workflow-tools --example ecp5_live_bench -- all

#[path = "../src/ecp5_bench.rs"]
mod ecp5_bench;

use std::env;
use std::process;

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if let Err(err) = ecp5_bench::run_cli(&args) {
        eprintln!("{err}");
        process::exit(1);
    }
}
