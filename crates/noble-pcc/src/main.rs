#![forbid(unsafe_code)]

use noble_pcc::cli::try_dispatch_pcc_cli;

fn print_usage() {
    eprintln!(
        "noble-pcc 0.1.0 — Trusted Noble SSA Proof-Carrying Code Consumer\n\n\
         Subcommands:\n\
           verify-static-pvh-entry Verify a strictly file-backed, W^X-compliant StaticPvh ELF64 RX range via LoaderImage<StaticPvh>\n\
           verify-lms-envelope     Verify a CNSA 2.0 NIST SP 800-208 LMS (`LMS_SHAKE_M32_H5`) signed envelope\n\
           boundary-audit          Re-validate a ReleaseReceipt offline and emit an honest Proven/Assumed/Residual-TCB boundary audit report\n\
           check-claim-registry    Evaluate closed ClaimRegistry release-kernel gates & emit deterministic AsciiDoc vault claim table\n\
           (Legacy pre-Option-B CLI subcommands — including check-linkset, admit-linkset, and verify-release-profile — were archived on the `legacy` branch.)"
    );
}

fn exit_json_err(status: &str, bool_key: &str, code: impl AsRef<str>, msg: &str, exit_code: i32) -> ! {
    let mut obj = serde_json::Map::new();
    obj.insert("status".into(), serde_json::json!(status));
    obj.insert(bool_key.into(), serde_json::json!(false));
    obj.insert("error_code".into(), serde_json::json!(code.as_ref()));
    obj.insert("error".into(), serde_json::json!(msg));
    let val = serde_json::Value::Object(obj);
    if exit_code == 1 { println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default()); } else { println!("{val}"); }
    std::process::exit(exit_code);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--version" { println!("noble-pcc 0.1.0"); return; }
    if args.len() == 2 && matches!(args[1].as_str(), "--help" | "-h") { print_usage(); return; }
    if let Some(sub) = args.get(1).map(String::as_str) {
        match sub {
            "check-linkset" | "admit-linkset" | "list-contracts" | "verify-linked-pcc"
            | "verify-store-world-pcc" | "verify-store-world-regalloc-pcc" => {
                exit_json_err("error", "verified", "E_USAGE", &format!("legacy Option A `{sub}` was archived on the `legacy` branch"), 2);
            }
            _ => {}
        }
    }
    if try_dispatch_pcc_cli(&args) { return; }
    print_usage();
    std::process::exit(2);
}
