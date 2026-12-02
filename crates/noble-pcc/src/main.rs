#![forbid(unsafe_code)]

use std::path::PathBuf;

use noble_pcc::cli::{
    cli_arg_val, cli_has_flag, parse_lean_trust_options, try_dispatch_pcc_cli,
};
use noble_pcc::pcc_elf::{DEFAULT_LEAN_BIN, DEFAULT_PROOF_DIR};
use noble_pcc::pcc_linked::{
    list_contracts_json, run_verify_linked_pcc_with_profile, VerifyLinkedPccArgs,
    DEFAULT_LINKED_LEAN_TIMEOUT_MS,
};
use noble_ssa::nssa_call_ir::TargetIsaProfile;

fn print_usage() {
    eprintln!(
        "noble-pcc 0.1.0 — Trusted Noble SSA Proof-Carrying Code Consumer\n\
         \n\
         Subcommands:\n\
           verify-elf-pcc          Verify scalar ELF64 PCC certificate in Lean 4.35\n\
           verify-linked-pcc       Verify compositional linked ELF64 binary (validateLinkedBinary + checkProgSafe + nanoda_bin 8MB + --target-profile)\n\
           list-contracts          List canonical content-addressed abstract contracts (contract_blake3) & admitted implementations\n\
           coverage-report         Emit canonical loader-view ELF64 PF_X coverage report from verified PCC receipts\n\
           check-coverage-gate     Fail-closed CI monotonicity gate on absolute unverified_text_bytes\n\
           prove-elf-btv           Prove & embed scalar ELF64 BTV note\n\
           verify-mem-pcc          Verify memory/loop/SIMD ELF64 PCC certificate (+ nanoda_bin / leanchecker-paranoid)\n\
           prove-mem-btv           Prove & embed memory/loop/SIMD ELF64 BTV note\n\
           verify-nanoda-export    Independently verify a Lean NDJSON export with nanoda_bin\n\
           verify-elf              Verify FFI ELF64 `.note.noble.cert` integrity receipt\n\
           register-refinement     Register a verified SSA refinement in BLAKE3 store\n\
           resolve-pinned          Resolve a pinned implementation from BLAKE3 store\n\
           resolve-and-check-call  Resolve callee by BLAKE3 hash & check call preconditions\n\
           propagate-hash          Propagate hash updates across namespace/files\n\
           refinement-store        Grouped store commands (register|resolve-pinned|resolve-and-check-call|propagate-hash)"
    );
}

fn dispatch_verify_linked_pcc(rest: &[String]) {
    let ssa_path = match cli_arg_val(rest, "--ssa").or_else(|| cli_arg_val(rest, "--nssa")) {
        Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
        _ => {
            println!(
                "{}",
                serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-linked-pcc requires --ssa <FILE.nssa> --elf <LINKED.so> --witness <WITNESS.json> [--target-profile x86_64-baseline|x86_64-avx2|x86_64-avx512] [--callee-store <STORE.json>] [--register-store <STORE.json>] [--proof-dir <DIR>] [--olean-dir <DIR>] [--independent-kernel]"})
            );
            std::process::exit(2);
        }
    };
    let elf_path = match cli_arg_val(rest, "--elf") {
        Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
        _ => {
            println!(
                "{}",
                serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-linked-pcc requires --elf <LINKED.so>"})
            );
            std::process::exit(2);
        }
    };
    let witness_path = match cli_arg_val(rest, "--witness") {
        Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
        _ => {
            println!(
                "{}",
                serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-linked-pcc requires --witness <WITNESS.json>"})
            );
            std::process::exit(2);
        }
    };
    let target_profile = match cli_arg_val(rest, "--target-profile") {
        Some(s) => match TargetIsaProfile::parse_cli(&s) {
            Ok(p) => p,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({"status":"rejected","verified":false,"error_code":err.code,"error":err.message})
                );
                std::process::exit(2);
            }
        },
        None => TargetIsaProfile::X86_64Avx512,
    };
    let elf_symbol = cli_arg_val(rest, "--elf-symbol");
    let proof_dir = PathBuf::from(
        cli_arg_val(rest, "--proof-dir").unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
    );
    let lean_bin = PathBuf::from(
        cli_arg_val(rest, "--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
    );
    let olean_dir = cli_arg_val(rest, "--olean-dir").map(PathBuf::from);
    let callee_store = cli_arg_val(rest, "--callee-store").map(PathBuf::from);
    let register_store = cli_arg_val(rest, "--register-store").map(PathBuf::from);
    let independent_kernel = cli_has_flag(rest, "--independent-kernel");
    let timeout_ms = cli_arg_val(rest, "--timeout-ms")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(DEFAULT_LINKED_LEAN_TIMEOUT_MS);
    let trust = match parse_lean_trust_options(rest) {
        Ok(t) => t,
        Err(err) => {
            println!(
                "{}",
                serde_json::json!({"status":"rejected","verified":false,"error_code":err.code,"error":err.message})
            );
            std::process::exit(2);
        }
    };
    let largs = VerifyLinkedPccArgs {
        ssa_path,
        elf_path,
        witness_path,
        elf_symbol,
        proof_dir,
        lean_bin,
        olean_dir,
        callee_store,
        register_store,
        independent_kernel,
        timeout_ms,
        trust,
    };
    match run_verify_linked_pcc_with_profile(&largs, target_profile) {
        Ok(receipt) => {
            let mut val = serde_json::to_value(&receipt).unwrap_or_default();
            if let Some(obj) = val.as_object_mut() {
                obj.insert(
                    "target_profile".to_string(),
                    serde_json::Value::String(target_profile.as_str().to_string()),
                );
                obj.insert(
                    "binding_model".to_string(),
                    serde_json::Value::String("verified-late-binding".to_string()),
                );
            }
            println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default());
        }
        Err(err) => {
            println!(
                "{}",
                serde_json::to_string_pretty(&serde_json::json!({
                    "status": "rejected",
                    "verified": false,
                    "error_code": err.code,
                    "error": err.message,
                    "lean_ms": err.lean_ms.unwrap_or(0),
                    "axioms": err.axioms,
                    "lean_output": err.lean_output,
                }))
                .unwrap_or_default()
            );
            std::process::exit(1);
        }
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
    if args.get(1).map(String::as_str) == Some("list-contracts") {
        println!(
            "{}",
            serde_json::to_string_pretty(&list_contracts_json()).unwrap_or_default()
        );
        return;
    }
    if args.get(1).map(String::as_str) == Some("verify-linked-pcc") {
        dispatch_verify_linked_pcc(&args[2..]);
        return;
    }
    if try_dispatch_pcc_cli(&args) {
        return;
    }
    print_usage();
    std::process::exit(2);
}
