#![forbid(unsafe_code)]

use noble_pcc::cli::{cli_arg_val_checked, cli_arg_vals, try_dispatch_pcc_cli};
use noble_pcc::linkset::{authorize_now, check_locked, AdmitPolicy, LinksetManifest};

fn print_usage() {
    eprintln!(
        "noble-pcc 0.1.0 — Trusted Noble SSA Proof-Carrying Code Consumer\n\
         \n\
         Subcommands:\n\
           check-linkset           Verify locked linkset manifest C1–C4, C6–C7 + noble-linkset/v1 BLAKE3 integrity\n\
           admit-linkset           Verify locked linkset + C5 runtime policy admission (--policy <POLICY.json>) without mutating linkset_blake3\n\
           verify-static-pvh-entry Verify a strictly file-backed, W^X-compliant StaticPvh ELF64 RX range via LoaderImage<StaticPvh>\n\
           verify-release-profile  Verify a compiled-in R5 static PVH release profile via Verus static PVH boot/PT audit, bridge/graph/ratchet gates & optional `--require-live-replay`\n\
           verify-lms-envelope     Verify a CNSA 2.0 NIST SP 800-208 LMS (`LMS_SHAKE_M32_H5`) signed envelope\n\
           boundary-audit          Re-validate a ReleaseReceipt offline and emit an honest Proven/Assumed/Residual-TCB boundary audit report\n\
           check-claim-registry    Evaluate closed ClaimRegistry release-kernel gates & emit deterministic AsciiDoc vault claim table\n\
           (Legacy pre-Option-B CLI subcommands live in `noble-pcc-legacy`.)"
    );
}

fn exit_json_err(
    status: &str,
    bool_key: &str,
    code: impl AsRef<str>,
    msg: &str,
    exit_code: i32,
) -> ! {
    let mut obj = serde_json::Map::new();
    obj.insert("status".to_string(), serde_json::json!(status));
    obj.insert(bool_key.to_string(), serde_json::json!(false));
    obj.insert("error_code".to_string(), serde_json::json!(code.as_ref()));
    obj.insert("error".to_string(), serde_json::json!(msg));
    let val = serde_json::Value::Object(obj);
    if exit_code == 1 {
        println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default());
    } else {
        println!("{val}");
    }
    std::process::exit(exit_code);
}

fn checked_arg_or_exit(rest: &[String], flag: &str, bool_key: &str) -> Option<String> {
    match cli_arg_val_checked(rest, flag) {
        Ok(v) => v,
        Err(err) => exit_json_err("error", bool_key, err.code, &err.message, 2),
    }
}

fn dispatch_check_linkset(rest: &[String]) {
    let Some(manifest_path) = rest.first().filter(|s| !s.trim().is_empty() && !s.starts_with("--"))
    else {
        exit_json_err("error", "verified", "E_USAGE", "check-linkset requires <MANIFEST.json>", 2);
    };
    let raw = std::fs::read_to_string(manifest_path).unwrap_or_else(|e| {
        exit_json_err(
            "error",
            "verified",
            "E_IO",
            &format!("failed reading `{manifest_path}`: {e}"),
            2,
        )
    });
    let manifest: LinksetManifest = serde_json::from_str(&raw).unwrap_or_else(|e| {
        exit_json_err(
            "rejected",
            "verified",
            "E_LINKSET_PARSE",
            &format!("invalid linkset manifest JSON: {e}"),
            1,
        )
    });
    match check_locked(&manifest) {
        Ok(receipt) => println!(
            "{}",
            serde_json::to_string_pretty(&receipt).unwrap_or_default()
        ),
        Err(err) => exit_json_err("rejected", "verified", err.code, &err.message, 1),
    }
}

fn read_file_or_admit_exit(path: &str, label: &str) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|e| {
        exit_json_err(
            "error",
            "admitted",
            "E_IO",
            &format!("failed reading {label} `{path}`: {e}"),
            2,
        )
    })
}

fn dispatch_admit_linkset(rest: &[String]) {
    let Some(manifest_path) = rest.first().filter(|s| !s.trim().is_empty() && !s.starts_with("--"))
    else {
        exit_json_err(
            "error",
            "admitted",
            "E_USAGE",
            "admit-linkset requires <MANIFEST.json> --policy <POLICY.json>",
            2,
        );
    };
    let flags = &rest[1..];
    let policy_path = match checked_arg_or_exit(flags, "--policy", "admitted") {
        Some(p) => p,
        None => exit_json_err(
            "error",
            "admitted",
            "E_USAGE",
            "admit-linkset requires --policy <POLICY.json>",
            2,
        ),
    };
    let bundle_paths = cli_arg_vals(flags, "--receipt-bundle")
        .unwrap_or_else(|msg| exit_json_err("error", "admitted", "E_USAGE", &msg, 2));
    if !bundle_paths.is_empty() || checked_arg_or_exit(flags, "--trusted-commitments", "admitted").is_some() {
        exit_json_err(
            "error",
            "admitted",
            "E_USAGE",
            "legacy offline --receipt-bundle/--trusted-commitments linkset admission lives in `noble-pcc-legacy admit-linkset`",
            2,
        );
    }
    let raw_manifest = read_file_or_admit_exit(manifest_path, "manifest");
    let raw_policy = read_file_or_admit_exit(&policy_path, "policy");
    let manifest: LinksetManifest = serde_json::from_str(&raw_manifest).unwrap_or_else(|e| {
        exit_json_err("rejected", "admitted", "E_LINKSET_PARSE", &format!("invalid linkset manifest JSON: {e}"), 1)
    });
    let policy: AdmitPolicy = serde_json::from_str(&raw_policy).unwrap_or_else(|e| {
        exit_json_err("rejected", "admitted", "E_POLICY_PARSE", &format!("invalid policy JSON: {e}"), 1)
    });
    match authorize_now(&manifest, &policy) {
        Ok(receipt) => println!("{}", serde_json::to_string_pretty(&receipt).unwrap_or_default()),
        Err(err) => exit_json_err("rejected", "admitted", err.code, &err.message, 1),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--version" {
        println!("noble-pcc 0.1.0");
        return;
    }
    if args.len() == 2 && matches!(args[1].as_str(), "--help" | "-h") {
        print_usage();
        return;
    }
    if let Some(sub) = args.get(1).map(String::as_str) {
        match sub {
            "check-linkset" => {
                dispatch_check_linkset(&args[2..]);
                return;
            }
            "admit-linkset" => {
                dispatch_admit_linkset(&args[2..]);
                return;
            }
            "list-contracts"
            | "verify-linked-pcc"
            | "verify-store-world-pcc"
            | "verify-store-world-regalloc-pcc" => {
                exit_json_err(
                    "error",
                    "verified",
                    "E_USAGE",
                    &format!("legacy `{sub}` lives in `noble-pcc-legacy {sub}`"),
                    2,
                );
            }
            _ => {}
        }
    }
    if try_dispatch_pcc_cli(&args) {
        return;
    }
    print_usage();
    std::process::exit(2);
}
