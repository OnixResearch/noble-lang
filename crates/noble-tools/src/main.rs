#![forbid(unsafe_code)]
//! Unified `noble-tools` CLI binary.

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

fn repo_root() -> PathBuf {
    if let Ok(v) = env::var("NOBLE_REPO_ROOT") {
        let p = PathBuf::from(v);
        if p.is_dir() {
            return p;
        }
    }
    env::current_dir().unwrap_or_else(|_| PathBuf::from("."))
}

fn print_usage() {
    eprintln!(
        "usage: noble-tools <subcommand> [args...]\n\
         \n\
         Subcommands:\n\
           linkset          [verify-suite | check <MANIFEST> | authorize <MANIFEST> <POLICY> | solve <INPUT>]\n\
           json-lower       [--self-test | --input <FILE>] [--json]\n\
           wasm-uleb-check  [--self-test | --decode-hex <HEX>] [--json]\n\
           mcp-server       [--self-test]\n\
           crypto-so        [build --out-dir <DIR> ... | verify-and-smoke ... | iroh-hotswap ... | inspect-chunks]\n\
           release-bundle   [--stage-dir <DIR> --witness-bin <BIN> --pack-bin <BIN> ... | --blake3-file <FILE>]\n\
           option-b-sketch  <render-sw-lean|sign-dev-manifest> [args...]\n\
           view             <FILE.nssa> [--style rust|c|nssa-annotated] [--json]\n\
           workflow         <build|verify|pack|run|inspect|view> [args...]"
    );
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some(sub) = args.first().map(String::as_str) else {
        print_usage();
        return ExitCode::from(2);
    };
    let root = repo_root();
    let res = match sub {
        "linkset" => noble_tools::linkset::run_cli(&root, &args[1..]),
        "json-lower" => noble_tools::json_lower::run_cli(&args[1..]),
        "wasm-uleb-check" => noble_tools::wasm_uleb_check::run_cli(&args[1..]),
        "mcp-server" => noble_tools::mcp_server::run_cli(&root, &args[1..]),
        "crypto-so" => noble_tools::crypto_so::run_cli(&root, &args[1..]),
        "release-bundle" => noble_tools::release_bundle::run_cli(&root, &args[1..]),
        "option-b-sketch" => noble_tools::option_b_sketch::run_cli(&args[1..]),
        "view" => noble_tools::view::run_view_cli(&args[1..]).map_err(|e| e.to_string()),
        "workflow" => noble_tools::workflow_cli::run_cli(&args[1..]),
        "--help" | "-h" | "help" => {
            print_usage();
            return ExitCode::SUCCESS;
        }
        other => {
            eprintln!("error: unknown subcommand '{other}'");
            print_usage();
            return ExitCode::from(2);
        }
    };

    match res {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::from(1)
        }
    }
}
