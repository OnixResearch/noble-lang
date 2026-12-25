#![forbid(unsafe_code)]
fn main() {
    let (args, usage) = (std::env::args().collect::<Vec<_>>(), || {
        eprintln!(
            "noble-pcc 0.1.0 — Trusted Noble SSA Proof-Carrying Code Consumer\n\n\
             Subcommands:\n  verify-static-pvh-entry  verify-lms-envelope  \
             boundary-audit  check-claim-registry"
        )
    });
    match args.get(1).map(String::as_str) {
        Some("--version") if args.len() == 2 => println!("noble-pcc 0.1.0"),
        Some("--help" | "-h") if args.len() == 2 => usage(),
        Some(
            sub @ ("check-linkset"
            | "admit-linkset"
            | "list-contracts"
            | "verify-linked-pcc"
            | "verify-store-world-pcc"
            | "verify-store-world-regalloc-pcc"),
        ) => {
            let payload = serde_json::json!({
                "status": "error",
                "verified": false,
                "error_code": "E_USAGE",
                "error": format!("legacy Option A `{sub}` was archived on the `legacy` branch"),
            });
            println!("{payload}");
            std::process::exit(2);
        }
        _ if noble_pcc::cli::try_dispatch_pcc_cli(&args) => {}
        _ => {
            usage();
            std::process::exit(2);
        }
    }
}
