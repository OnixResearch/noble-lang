#![forbid(unsafe_code)]

use noble_pcc::cli::try_dispatch_pcc_cli;

fn print_usage() {
    eprintln!(
        "noble-pcc 0.1.0 — Trusted Noble SSA Proof-Carrying Code Consumer\n\n\
         Subcommands:\n  verify-static-pvh-entry  verify-lms-envelope  boundary-audit  check-claim-registry"
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--version" { println!("noble-pcc 0.1.0"); return; }
    if args.len() == 2 && matches!(args[1].as_str(), "--help" | "-h") { print_usage(); return; }
    if let Some(sub) = args.get(1).map(String::as_str) {
        if matches!(sub, "check-linkset" | "admit-linkset" | "list-contracts" | "verify-linked-pcc" | "verify-store-world-pcc" | "verify-store-world-regalloc-pcc") {
            println!("{}", serde_json::json!({"status": "error", "verified": false, "error_code": "E_USAGE", "error": format!("legacy Option A `{sub}` was archived on the `legacy` branch")}));
            std::process::exit(2);
        }
    }
    if try_dispatch_pcc_cli(&args) { return; }
    print_usage();
    std::process::exit(2);
}
