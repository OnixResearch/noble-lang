#![forbid(unsafe_code)]

use noble_pcc::cli::{cli_arg_val_checked, cli_arg_vals};
use noble_pcc_legacy::cli::{parse_verify_release_profile_args, try_dispatch_legacy_pcc_cli};
use noble_pcc_legacy::linkset::{authorize_now, check_locked, AdmitPolicy, LinksetManifest};
use noble_pcc_legacy::r5_release_profile::run_verify_release_profile;

fn print_usage() {
    eprintln!(
        "noble-pcc-legacy 0.1.0 — Legacy Pre-Option-B PCC, Linkset & R5 PVH Profile CLI\n\
         \n\
         Subcommands:\n\
           check-linkset                   Verify locked linkset manifest C1–C4, C6–C7 + noble-linkset/v1 BLAKE3 integrity\n\
           admit-linkset                   Verify locked linkset + C5 runtime policy admission (--policy <POLICY.json>)\n\
           verify-release-profile          Verify compiled-in R5 static PVH release profile via Verus boot/PT + bridge/graph/ratchet gates\n\
           verify-elf-pcc                  Verify scalar ELF64 PCC certificate in Lean 4.35\n\
           verify-leaf-pcc                 Verify HW-56 proved leaf kernel against ELF64\n\
           verify-linked-pcc               Verify compositional linked ELF64 binary\n\
           verify-store-world-pcc          Verify StoreWorld linked ELF64 binary\n\
           verify-store-world-regalloc-pcc Verify register-allocated StoreWorld ELF64 binary\n\
           certify-sw-base                 Build & certify X86_64StoreWorldSem base .olean cache\n\
           prove-elf-btv                   Prove & embed scalar ELF64 BTV note\n\
           verify-mem-pcc          Verify memory/loop/SIMD ELF64 PCC certificate\n\
           prove-mem-btv           Prove & embed memory/loop/SIMD ELF64 BTV note\n\
           verify-nanoda-export    Independently verify a Lean NDJSON export with nanoda_bin\n\
           verify-elf              Verify FFI ELF64 `.note.noble.cert` integrity receipt"
    );
}

fn exit_json_err(
    status: &str,
    bool_keys: &[&str],
    extra: &[(&str, &str)],
    code: impl AsRef<str>,
    msg: &str,
    pretty: bool,
    exit_code: i32,
) -> ! {
    let mut obj = serde_json::Map::new();
    obj.insert("status".into(), serde_json::json!(status));
    for &k in bool_keys {
        obj.insert(k.into(), serde_json::json!(false));
    }
    for &(k, v) in extra {
        obj.insert(k.into(), serde_json::json!(v));
    }
    obj.insert("error_code".into(), serde_json::json!(code.as_ref()));
    obj.insert("error".into(), serde_json::json!(msg));
    let val = serde_json::Value::Object(obj);
    if pretty {
        println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default());
    } else {
        println!("{val}");
    }
    std::process::exit(exit_code);
}

fn read_json_or_exit<T: serde::de::DeserializeOwned>(
    path: &str,
    label: &str,
    bool_key: &str,
    parse_code: &str,
) -> T {
    let raw = std::fs::read_to_string(path).unwrap_or_else(|e| {
        exit_json_err("error", &[bool_key], &[], "E_IO", &format!("failed reading {label} `{path}`: {e}"), false, 2)
    });
    serde_json::from_str(&raw).unwrap_or_else(|e| {
        exit_json_err("rejected", &[bool_key], &[], parse_code, &format!("invalid {label} JSON: {e}"), true, 1)
    })
}

fn dispatch_check_linkset(rest: &[String]) {
    let Some(path) = rest.first().filter(|s| !s.trim().is_empty() && !s.starts_with("--")) else {
        exit_json_err("error", &["verified"], &[], "E_USAGE", "check-linkset requires <MANIFEST.json>", false, 2);
    };
    let manifest: LinksetManifest = read_json_or_exit(path, "linkset manifest", "verified", "E_LINKSET_PARSE");
    match check_locked(&manifest) {
        Ok(receipt) => println!("{}", serde_json::to_string_pretty(&receipt).unwrap_or_default()),
        Err(err) => exit_json_err("rejected", &["verified"], &[], err.code, &err.message, true, 1),
    }
}

fn dispatch_admit_linkset(rest: &[String]) {
    let Some(manifest_path) = rest.first().filter(|s| !s.trim().is_empty() && !s.starts_with("--")) else {
        exit_json_err("error", &["admitted"], &[], "E_USAGE", "admit-linkset requires <MANIFEST.json> --policy <POLICY.json>", false, 2);
    };
    let flags = &rest[1..];
    let policy_path = cli_arg_val_checked(flags, "--policy")
        .unwrap_or_else(|e| exit_json_err("error", &["admitted"], &[], e.code, &e.message, false, 2))
        .unwrap_or_else(|| exit_json_err("error", &["admitted"], &[], "E_USAGE", "admit-linkset requires --policy <POLICY.json>", false, 2));
    let _bundles = cli_arg_vals(flags, "--receipt-bundle")
        .unwrap_or_else(|msg| exit_json_err("error", &["admitted"], &[], "E_USAGE", &msg, false, 2));
    let manifest: LinksetManifest = read_json_or_exit(manifest_path, "linkset manifest", "admitted", "E_LINKSET_PARSE");
    let policy: AdmitPolicy = read_json_or_exit(&policy_path, "policy", "admitted", "E_POLICY_PARSE");
    match authorize_now(&manifest, &policy) {
        Ok(receipt) => println!("{}", serde_json::to_string_pretty(&receipt).unwrap_or_default()),
        Err(err) => exit_json_err("rejected", &["admitted"], &[], err.code, &err.message, true, 1),
    }
}

fn dispatch_verify_release_profile(rest: &[String]) {
    let parsed = parse_verify_release_profile_args(rest).unwrap_or_else(|e| {
        exit_json_err("error", &["passed", "admitted"], &[], e.code, &e.message, false, 2)
    });
    match run_verify_release_profile(&parsed) {
        Ok(report) => println!("{}", serde_json::to_string_pretty(&report).unwrap_or_default()),
        Err(err) => exit_json_err(
            "rejected",
            &["passed", "admitted"],
            &[("profile", parsed.profile.as_str())],
            err.code,
            &err.message,
            true,
            1,
        ),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 || matches!(args[1].as_str(), "--help" | "-h" | "help") {
        print_usage();
        std::process::exit(if args.len() < 2 { 2 } else { 0 });
    }
    match args[1].as_str() {
        "check-linkset" => { dispatch_check_linkset(&args[2..]); return; }
        "admit-linkset" => { dispatch_admit_linkset(&args[2..]); return; }
        "verify-release-profile" => { dispatch_verify_release_profile(&args[2..]); return; }
        _ => {}
    }
    if try_dispatch_legacy_pcc_cli(&args) {
        return;
    }
    print_usage();
    std::process::exit(2);
}
