#![forbid(unsafe_code)]

use std::path::PathBuf;

use noble_pcc::cli::{
    cli_arg_val_checked, cli_arg_vals, cli_has_flag, parse_lean_trust_options, try_dispatch_pcc_cli,
};
use noble_pcc::linkset::{
    authorize_now, authorize_now_with_receipts, check_locked, AdmitPolicy, LinksetManifest,
    NodeReceiptAttestation,
};
use noble_pcc::pcc_elf::{PccElfError, DEFAULT_LEAN_BIN, DEFAULT_PROOF_DIR};
use noble_pcc::pcc_linked::{
    list_contracts_json, run_verify_linked_pcc_with_profile, VerifyLinkedPccArgs,
    DEFAULT_LINKED_LEAN_TIMEOUT_MS,
};
use noble_pcc::pcc_store_world::{
    run_verify_store_world_pcc_with_registration, StoreWorldProgram, StoreWorldVerifySpec,
    VerifyStoreWorldPccArgs, DEFAULT_STORE_WORLD_LEAN_TIMEOUT_MS,
};
use noble_pcc::refinement_store::{
    parse_u64_dec_or_hex, run_register_refinement_with_options, ProofScope, RegisterRefinementArgs,
    RegisterRefinementOptions, DEFAULT_TARGET_CPU,
};
use noble_ssa::ir::X86_64_TRIPLE;
use noble_ssa::nssa_call_ir::TargetIsaProfile;

fn print_usage() {
    eprintln!(
        "noble-pcc 0.1.0 — Trusted Noble SSA Proof-Carrying Code Consumer\n\
         \n\
         Subcommands:\n\
           verify-elf-pcc          Verify scalar ELF64 PCC certificate in Lean 4.35\n\
           verify-leaf-pcc         Verify one of the 6 HW-56 proved leaf kernels directly against a final ELF64 (--vaddr or --symbol) + nanoda_bin 8MB + leanchecker-paranoid\n\
           verify-linked-pcc       Verify compositional linked ELF64 binary (validateLinkedBinary + checkProgSafe + nanoda_bin 8MB + --target-profile)\n\
           verify-store-world-pcc  Verify NSSA-2A StoreWorld linked ELF64 binary (validateStoreWorldLinked_sound + checkStoreWorldSafe_sound + nanoda_bin 8MB + leanchecker-paranoid)\n\
           check-linkset           Verify locked linkset manifest C1–C4, C6–C7 + noble-linkset/v1 BLAKE3 integrity\n\
           admit-linkset           Verify locked linkset + C5 runtime policy admission (--policy <POLICY.json> [--receipt-bundle <BUNDLE.json>]... [--require-independent-kernel]) without mutating linkset_blake3\n\
           list-contracts          List canonical content-addressed abstract contracts (contract_blake3) & admitted implementations\n\
           coverage-report         Emit canonical loader-view ELF64 PF_X coverage report from verified PCC receipts\n\
           check-coverage-gate     Fail-closed CI monotonicity gate on absolute unverified_text_bytes\n\
           prove-elf-btv           Prove & embed scalar ELF64 BTV note\n\
           verify-mem-pcc          Verify memory/loop/SIMD ELF64 PCC certificate (+ nanoda_bin / leanchecker-paranoid)\n\
           prove-mem-btv           Prove & embed memory/loop/SIMD ELF64 BTV note\n\
           verify-nanoda-export    Independently verify a Lean NDJSON export with nanoda_bin\n\
           verify-elf              Verify FFI ELF64 `.note.noble.cert` integrity receipt\n\
           register-refinement     Register a verified SSA refinement in BLAKE3 store (pinned prover by default; --allow-unpinned-prover for unpinned-dev diagnostics)\n\
           resolve-pinned          Resolve a pinned implementation from BLAKE3 store\n\
           resolve-and-check-call  Resolve callee by BLAKE3 hash & check call preconditions\n\
           propagate-hash          Propagate hash updates across namespace/files\n\
           refinement-store        Grouped store commands (register|resolve-pinned|resolve-and-check-call|propagate-hash)"
    );
}

fn parse_linked_ssa_arg(rest: &[String]) -> Result<Option<PathBuf>, PccElfError> {
    let ssa = cli_arg_val_checked(rest, "--ssa")?;
    let nssa = cli_arg_val_checked(rest, "--nssa")?;
    match (ssa, nssa) {
        (Some(_), Some(_)) => Err(PccElfError::new(
            "E_USAGE",
            "verify-linked-pcc: --ssa and --nssa are mutually exclusive aliases",
        )),
        (Some(p), None) | (None, Some(p)) => Ok(Some(PathBuf::from(p))),
        (None, None) => Ok(None),
    }
}

fn dispatch_verify_linked_pcc(rest: &[String]) {
    let checked_arg = |flag: &str| -> Option<String> {
        match cli_arg_val_checked(rest, flag) {
            Ok(v) => v,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "verified": false,
                        "error_code": err.code,
                        "error": err.message,
                    })
                );
                std::process::exit(2);
            }
        }
    };
    let ssa_path = match parse_linked_ssa_arg(rest) {
        Ok(Some(p)) => p,
        Ok(None) => {
            println!(
                "{}",
                serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-linked-pcc requires --ssa <FILE.nssa> --elf <LINKED.so> --witness <WITNESS.json> [--target-profile x86_64-baseline|x86_64-avx2|x86_64-avx512] [--callee-store <STORE.json>] [--expected-callee-store-blake3 <HEX>] [--require-pinned-store] [--allow-unpinned-callee-store] [--register-store <STORE.json>] [--expected-dest-store-blake3 <HEX|absent>] [--proof-dir <DIR>] [--olean-dir <DIR>] [--independent-kernel]"})
            );
            std::process::exit(2);
        }
        Err(err) => {
            println!(
                "{}",
                serde_json::json!({"status":"error","verified":false,"error_code":err.code,"error":err.message})
            );
            std::process::exit(2);
        }
    };
    let elf_path = match checked_arg("--elf") {
        Some(p) => PathBuf::from(p),
        None => {
            println!(
                "{}",
                serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-linked-pcc requires --elf <LINKED.so>"})
            );
            std::process::exit(2);
        }
    };
    let witness_path = match checked_arg("--witness") {
        Some(p) => PathBuf::from(p),
        None => {
            println!(
                "{}",
                serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-linked-pcc requires --witness <WITNESS.json>"})
            );
            std::process::exit(2);
        }
    };
    let target_profile = match checked_arg("--target-profile") {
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
    let elf_symbol = checked_arg("--elf-symbol");
    let proof_dir = PathBuf::from(
        checked_arg("--proof-dir").unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
    );
    let lean_bin = PathBuf::from(
        checked_arg("--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
    );
    let olean_dir = checked_arg("--olean-dir").map(PathBuf::from);
    let callee_store = checked_arg("--callee-store").map(PathBuf::from);
    let expected_callee_store_blake3 = checked_arg("--expected-callee-store-blake3");
    let require_pinned_store = cli_has_flag(rest, "--require-pinned-store");
    let allow_unpinned_callee_store = cli_has_flag(rest, "--allow-unpinned-callee-store");
    let register_store = checked_arg("--register-store").map(PathBuf::from);
    let expected_dest_store_blake3 = checked_arg("--expected-dest-store-blake3");
    let independent_kernel = cli_has_flag(rest, "--independent-kernel");
    let timeout_ms = match checked_arg("--timeout-ms") {
        Some(s) => match s.parse::<u64>() {
            Ok(v) => v,
            Err(_) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "verified": false,
                        "error_code": "E_USAGE",
                        "error": format!("invalid --timeout-ms `{s}` (expected unsigned integer)")
                    })
                );
                std::process::exit(2);
            }
        },
        None => DEFAULT_LINKED_LEAN_TIMEOUT_MS,
    };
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
        expected_callee_store_blake3,
        require_pinned_store,
        allow_unpinned_callee_store,
        register_store,
        expected_dest_store_blake3,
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

fn dispatch_check_linkset(rest: &[String]) {
    let Some(manifest_path) = rest.first().filter(|s| !s.trim().is_empty() && !s.starts_with("--"))
    else {
        println!(
            "{}",
            serde_json::json!({
                "status": "error",
                "verified": false,
                "error_code": "E_USAGE",
                "error": "check-linkset requires <MANIFEST.json>"
            })
        );
        std::process::exit(2);
    };
    let raw = match std::fs::read_to_string(manifest_path) {
        Ok(s) => s,
        Err(e) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "verified": false,
                    "error_code": "E_IO",
                    "error": format!("failed reading `{manifest_path}`: {e}")
                })
            );
            std::process::exit(2);
        }
    };
    let manifest: LinksetManifest = match serde_json::from_str(&raw) {
        Ok(m) => m,
        Err(e) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "rejected",
                    "verified": false,
                    "error_code": "E_LINKSET_PARSE",
                    "error": format!("invalid linkset manifest JSON: {e}")
                })
            );
            std::process::exit(1);
        }
    };
    match check_locked(&manifest) {
        Ok(receipt) => {
            println!(
                "{}",
                serde_json::to_string_pretty(&receipt).unwrap_or_default()
            );
        }
        Err(err) => {
            println!(
                "{}",
                serde_json::to_string_pretty(&serde_json::json!({
                    "status": "rejected",
                    "verified": false,
                    "error_code": err.code,
                    "error": err.message,
                }))
                .unwrap_or_default()
            );
            std::process::exit(1);
        }
    }
}

fn dispatch_admit_linkset(rest: &[String]) {
    let Some(manifest_path) = rest.first().filter(|s| !s.trim().is_empty() && !s.starts_with("--"))
    else {
        println!(
            "{}",
            serde_json::json!({
                "status": "error",
                "admitted": false,
                "error_code": "E_USAGE",
                "error": "admit-linkset requires <MANIFEST.json> --policy <POLICY.json> [--receipt-bundle <BUNDLE.json>]... [--require-independent-kernel]"
            })
        );
        std::process::exit(2);
    };
    let flags = &rest[1..];
    let policy_path = match cli_arg_val_checked(flags, "--policy") {
        Ok(Some(p)) => p,
        Ok(None) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "admitted": false,
                    "error_code": "E_USAGE",
                    "error": "admit-linkset requires --policy <POLICY.json>"
                })
            );
            std::process::exit(2);
        }
        Err(err) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "admitted": false,
                    "error_code": err.code,
                    "error": err.message,
                })
            );
            std::process::exit(2);
        }
    };
    let bundle_paths = match cli_arg_vals(flags, "--receipt-bundle") {
        Ok(v) => v,
        Err(msg) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "admitted": false,
                    "error_code": "E_USAGE",
                    "error": msg,
                })
            );
            std::process::exit(2);
        }
    };
    let require_independent_kernel = cli_has_flag(flags, "--require-independent-kernel");

    let raw_manifest = match std::fs::read_to_string(manifest_path) {
        Ok(s) => s,
        Err(e) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "admitted": false,
                    "error_code": "E_IO",
                    "error": format!("failed reading `{manifest_path}`: {e}")
                })
            );
            std::process::exit(2);
        }
    };
    let raw_policy = match std::fs::read_to_string(&policy_path) {
        Ok(s) => s,
        Err(e) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "admitted": false,
                    "error_code": "E_IO",
                    "error": format!("failed reading `{policy_path}`: {e}")
                })
            );
            std::process::exit(2);
        }
    };
    let manifest: LinksetManifest = match serde_json::from_str(&raw_manifest) {
        Ok(m) => m,
        Err(e) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "rejected",
                    "admitted": false,
                    "error_code": "E_LINKSET_PARSE",
                    "error": format!("invalid linkset manifest JSON: {e}")
                })
            );
            std::process::exit(1);
        }
    };
    let policy: AdmitPolicy = match serde_json::from_str(&raw_policy) {
        Ok(p) => p,
        Err(e) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "rejected",
                    "admitted": false,
                    "error_code": "E_POLICY_PARSE",
                    "error": format!("invalid policy JSON: {e}")
                })
            );
            std::process::exit(1);
        }
    };

    if bundle_paths.is_empty() {
        // Structural/policy-only check: NEVER returns `admitted: true` or
        // `certificate_bundles_verified: true`!
        match authorize_now(&manifest, &policy) {
            Ok(receipt) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&receipt).unwrap_or_default()
                );
            }
            Err(err) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "status": "rejected",
                        "admitted": false,
                        "error_code": err.code,
                        "error": err.message,
                    }))
                    .unwrap_or_default()
                );
                std::process::exit(1);
            }
        }
        return;
    }

    // Genuine receipt-backed admission: every bundle MUST pass consumer PCC verification into a
    // sealed `NodeReceiptAttestation` before calling `authorize_now_with_receipts`.
    let mut attestations = Vec::with_capacity(bundle_paths.len());
    for bp in &bundle_paths {
        let raw_bundle = match std::fs::read_to_string(bp) {
            Ok(s) => s,
            Err(e) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "admitted": false,
                        "error_code": "E_IO",
                        "error": format!("failed reading receipt bundle `{bp}`: {e}")
                    })
                );
                std::process::exit(2);
            }
        };
        match NodeReceiptAttestation::verify_from_receipt_bundle_json(
            &raw_bundle,
            None,
            require_independent_kernel,
        ) {
            Ok(att) => attestations.push(att),
            Err(err) => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "status": "rejected",
                        "admitted": false,
                        "error_code": err.code,
                        "error": err.message,
                    }))
                    .unwrap_or_default()
                );
                std::process::exit(1);
            }
        }
    }

    match authorize_now_with_receipts(&manifest, &policy, &attestations, require_independent_kernel)
    {
        Ok(receipt) => {
            println!(
                "{}",
                serde_json::to_string_pretty(&receipt).unwrap_or_default()
            );
        }
        Err(err) => {
            println!(
                "{}",
                serde_json::to_string_pretty(&serde_json::json!({
                    "status": "rejected",
                    "admitted": false,
                    "error_code": err.code,
                    "error": err.message,
                }))
                .unwrap_or_default()
            );
            std::process::exit(1);
        }
    }
}

fn parse_register_refinement_cli(
    rest: &[String],
) -> Result<(RegisterRefinementArgs, RegisterRefinementOptions), PccElfError> {
    let store_path = cli_arg_val_checked(rest, "--store")?
        .map(PathBuf::from)
        .ok_or_else(|| {
            PccElfError::new("E_USAGE", "register-refinement requires --store <STORE.json>")
        })?;
    let ref_path = cli_arg_val_checked(rest, "--ref")?
        .map(PathBuf::from)
        .ok_or_else(|| {
            PccElfError::new("E_USAGE", "register-refinement requires --ref <REF.nssa>")
        })?;
    let impl_path = cli_arg_val_checked(rest, "--impl")?
        .map(PathBuf::from)
        .ok_or_else(|| {
            PccElfError::new("E_USAGE", "register-refinement requires --impl <FAST.nssa>")
        })?;
    let fn_name = cli_arg_val_checked(rest, "--fn")?.ok_or_else(|| {
        PccElfError::new("E_USAGE", "register-refinement requires --fn <NAME>")
    })?;
    let target_cpu = cli_arg_val_checked(rest, "--target-cpu")?
        .unwrap_or_else(|| DEFAULT_TARGET_CPU.to_string());
    let target_triple = cli_arg_val_checked(rest, "--target-triple")?
        .unwrap_or_else(|| X86_64_TRIPLE.to_string());
    let unroll = match cli_arg_val_checked(rest, "--unroll")? {
        Some(raw) => Some(raw.trim().parse::<u32>().map_err(|_| {
            PccElfError::new("E_USAGE", format!("invalid --unroll `{raw}` (expected u32)"))
        })?),
        None => None,
    };
    let assurance_tier = cli_arg_val_checked(rest, "--assurance-tier")?;
    let pcc_proof_cache_key = cli_arg_val_checked(rest, "--pcc-cache-key")?;
    let stmt_blake3 = cli_arg_val_checked(rest, "--stmt-blake3")?;
    let required_out_bytes = match cli_arg_val_checked(rest, "--required-out-bytes")? {
        Some(raw) => Some(
            parse_u64_dec_or_hex(&raw, "--required-out-bytes")
                .map_err(|e| PccElfError::new(e.code, e.message))?,
        ),
        None => None,
    };
    let proof_scope = match cli_arg_val_checked(rest, "--proof-scope")? {
        Some(raw) => Some(
            ProofScope::parse_cli(&raw).map_err(|e| PccElfError::new(e.code, e.message))?,
        ),
        None => None,
    };
    let requires_avx2_popcnt = if cli_has_flag(rest, "--requires-avx2-popcnt") {
        Some(true)
    } else {
        None
    };
    let requires_avx512bw = if cli_has_flag(rest, "--requires-avx512bw") {
        Some(true)
    } else {
        None
    };
    let allow_unpinned_prover = cli_has_flag(rest, "--allow-unpinned-prover");

    let args = RegisterRefinementArgs {
        store_path,
        ref_path,
        impl_path,
        fn_name,
        target_cpu,
        target_triple,
        unroll,
        assurance_tier,
        pcc_proof_cache_key,
        proof_scope,
        stmt_blake3,
        required_out_bytes,
        requires_avx2_popcnt,
        requires_avx512bw,
    };
    let opts = RegisterRefinementOptions {
        allow_unpinned_prover,
        opt_bin_override: None,
        alive_bin_override: None,
    };
    Ok((args, opts))
}

fn dispatch_register_refinement(rest: &[String]) {
    let (rargs, opts) = match parse_register_refinement_cli(rest) {
        Ok(v) => v,
        Err(err) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "verified": false,
                    "code": err.code,
                    "error": err.message,
                })
            );
            std::process::exit(2);
        }
    };
    match run_register_refinement_with_options(&rargs, &opts) {
        Ok(val) => println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default()),
        Err(err) => {
            println!(
                "{}",
                serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
            );
            std::process::exit(1);
        }
    }
}

/// Validate BOTH `--ssa` and `--nssa` unconditionally via `cli_arg_val_checked` (R11 P2).
/// Never short-circuits `--nssa` validation when `--ssa` is present, and rejects when both
/// aliases are supplied or either is malformed/duplicated with `E_USAGE`.
fn parse_store_world_ssa_arg(rest: &[String]) -> Result<Option<PathBuf>, PccElfError> {
    let ssa = cli_arg_val_checked(rest, "--ssa")?;
    let nssa = cli_arg_val_checked(rest, "--nssa")?;
    match (ssa, nssa) {
        (Some(_), Some(_)) => Err(PccElfError::new(
            "E_USAGE",
            "verify-store-world-pcc: --ssa and --nssa are mutually exclusive aliases",
        )),
        (Some(p), None) | (None, Some(p)) => Ok(Some(PathBuf::from(p))),
        (None, None) => Ok(None),
    }
}

fn dispatch_verify_store_world_pcc(rest: &[String]) {
    let checked_arg = |flag: &str| -> Option<String> {
        match cli_arg_val_checked(rest, flag) {
            Ok(v) => v,
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "verified": false,
                        "error_code": err.code,
                        "error": err.message,
                    })
                );
                std::process::exit(2);
            }
        }
    };
    let ssa_path = match parse_store_world_ssa_arg(rest) {
        Ok(p) => p,
        Err(err) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "verified": false,
                    "error_code": err.code,
                    "error": err.message,
                })
            );
            std::process::exit(2);
        }
    };
    let program_raw = checked_arg("--program");
    if ssa_path.is_some() == program_raw.is_some() {
        println!(
            "{}",
            serde_json::json!({
                "status": "error",
                "verified": false,
                "error_code": "E_USAGE",
                "error": "verify-store-world-pcc requires exactly one of --ssa <FILE.nssa> or --program <wire_echo_be|kv_wire_tx>, plus --elf <LINKED.so> --witness <WITNESS.json> [--elf-symbol <SYM>] [--vaddr <ADDR>] [--callee-store <DIR_OR_JSON>] [--expected-callee-store-blake3 <HEX>] [--require-pinned-store] [--allow-unpinned-callee-store] [--register-store <DIR_OR_JSON>] [--expected-dest-store-blake3 <HEX|absent>] [--proof-dir <DIR>] [--olean-dir <DIR>] [--independent-kernel] [--allow-unpinned-semantics]"
            })
        );
        std::process::exit(2);
    }
    let spec = if let Some(sp) = ssa_path {
        StoreWorldVerifySpec::SsaFile(sp)
    } else {
        match StoreWorldProgram::parse_cli(program_raw.as_deref().unwrap_or("")) {
            Ok(p) => StoreWorldVerifySpec::Builtin(p),
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "rejected",
                        "verified": false,
                        "error_code": err.code,
                        "error": err.message,
                    })
                );
                std::process::exit(2);
            }
        }
    };
    let elf_path = match checked_arg("--elf") {
        Some(p) => PathBuf::from(p),
        None => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "verified": false,
                    "error_code": "E_USAGE",
                    "error": "verify-store-world-pcc requires --elf <LINKED.so>"
                })
            );
            std::process::exit(2);
        }
    };
    let witness_path = match checked_arg("--witness") {
        Some(p) => PathBuf::from(p),
        None => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "verified": false,
                    "error_code": "E_USAGE",
                    "error": "verify-store-world-pcc requires --witness <WITNESS.json>"
                })
            );
            std::process::exit(2);
        }
    };
    let elf_symbol = checked_arg("--elf-symbol");
    let vaddr = match checked_arg("--vaddr") {
        Some(raw) => match noble_pcc::pcc_leaf::parse_vaddr_dec_or_hex(&raw) {
            Ok(v) => Some(v),
            Err(err) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "verified": false,
                        "error_code": err.code,
                        "error": err.message,
                    })
                );
                std::process::exit(2);
            }
        },
        None => None,
    };
    if elf_symbol.is_some() && vaddr.is_some() {
        println!(
            "{}",
            serde_json::json!({
                "status": "error",
                "verified": false,
                "error_code": "E_USAGE",
                "error": "verify-store-world-pcc: --elf-symbol and --vaddr are mutually exclusive"
            })
        );
        std::process::exit(2);
    }
    let proof_dir = PathBuf::from(
        checked_arg("--proof-dir").unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
    );
    let lean_bin = PathBuf::from(
        checked_arg("--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
    );
    let olean_dir = checked_arg("--olean-dir").map(PathBuf::from);
    let callee_store = checked_arg("--callee-store").map(PathBuf::from);
    let expected_callee_store_blake3 = checked_arg("--expected-callee-store-blake3");
    let require_pinned_store = cli_has_flag(rest, "--require-pinned-store");
    let allow_unpinned_callee_store = cli_has_flag(rest, "--allow-unpinned-callee-store");
    let register_store = checked_arg("--register-store").map(PathBuf::from);
    let expected_dest_store_blake3 = checked_arg("--expected-dest-store-blake3");
    let independent_kernel = cli_has_flag(rest, "--independent-kernel");
    let timeout_ms = match checked_arg("--timeout-ms") {
        Some(s) => match s.parse::<u64>() {
            Ok(v) => v,
            Err(_) => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "verified": false,
                        "error_code": "E_USAGE",
                        "error": format!("invalid --timeout-ms `{s}` (expected unsigned integer)")
                    })
                );
                std::process::exit(2);
            }
        },
        None => DEFAULT_STORE_WORLD_LEAN_TIMEOUT_MS,
    };
    let trust = match parse_lean_trust_options(rest) {
        Ok(t) => t,
        Err(err) => {
            println!(
                "{}",
                serde_json::json!({
                    "status": "rejected",
                    "verified": false,
                    "error_code": err.code,
                    "error": err.message,
                })
            );
            std::process::exit(2);
        }
    };
    let sw_args = VerifyStoreWorldPccArgs {
        spec,
        elf_path,
        witness_path,
        elf_symbol,
        vaddr,
        proof_dir,
        lean_bin,
        olean_dir,
        callee_store,
        expected_callee_store_blake3,
        require_pinned_store,
        allow_unpinned_callee_store,
        register_store,
        expected_dest_store_blake3,
        independent_kernel,
        timeout_ms,
        trust,
    };
    match run_verify_store_world_pcc_with_registration(&sw_args) {
        Ok((receipt, registered)) => {
            let mut val = serde_json::to_value(&receipt).unwrap_or_default();
            if let (Some(obj), Some(reg)) = (val.as_object_mut(), registered) {
                obj.insert(
                    "registered_callee_module".to_string(),
                    serde_json::Value::String(reg.lean_module),
                );
                obj.insert(
                    "registered_callee_olean_blake3".to_string(),
                    serde_json::Value::String(reg.olean_blake3),
                );
                obj.insert(
                    "registered_callee_contract_digest".to_string(),
                    serde_json::Value::String(reg.contract_digest),
                );
                obj.insert(
                    "store_index_blake3".to_string(),
                    serde_json::Value::String(reg.store_index_blake3),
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
    if args.get(1).map(String::as_str) == Some("check-linkset") {
        dispatch_check_linkset(&args[2..]);
        return;
    }
    if args.get(1).map(String::as_str) == Some("admit-linkset") {
        dispatch_admit_linkset(&args[2..]);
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
    if args.get(1).map(String::as_str) == Some("verify-store-world-pcc") {
        dispatch_verify_store_world_pcc(&args[2..]);
        return;
    }
    if args.get(1).map(String::as_str) == Some("register-refinement") {
        dispatch_register_refinement(&args[2..]);
        return;
    }
    if args.get(1).map(String::as_str) == Some("refinement-store")
        && matches!(
            args.get(2).map(String::as_str),
            Some("register" | "register-refinement")
        )
    {
        dispatch_register_refinement(&args[3..]);
        return;
    }
    if try_dispatch_pcc_cli(&args) {
        return;
    }
    print_usage();
    std::process::exit(2);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn to_args(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| (*s).to_string()).collect()
    }

    #[test]
    fn register_refinement_cli_defaults_to_strict_pinned_prover() {
        let (args, opts) = parse_register_refinement_cli(&to_args(&[
            "--store",
            "store.json",
            "--ref",
            "ref.nssa",
            "--impl",
            "fast.nssa",
            "--fn",
            "rwkv7_offset_poly",
        ]))
        .expect("valid register-refinement CLI args");
        assert_eq!(args.fn_name, "rwkv7_offset_poly");
        assert!(!opts.allow_unpinned_prover);

        let (_args2, opts2) = parse_register_refinement_cli(&to_args(&[
            "--store",
            "store.json",
            "--ref",
            "ref.nssa",
            "--impl",
            "fast.nssa",
            "--fn",
            "rwkv7_offset_poly",
            "--allow-unpinned-prover",
        ]))
        .expect("diagnostic opt-in flag parsed");
        assert!(opts2.allow_unpinned_prover);
    }

    #[test]
    fn store_world_ssa_and_nssa_validated_without_short_circuit() {
        assert_eq!(
            parse_store_world_ssa_arg(&to_args(&["--ssa", "a.nssa"]))
                .expect("valid --ssa"),
            Some(PathBuf::from("a.nssa"))
        );
        assert_eq!(
            parse_store_world_ssa_arg(&to_args(&["--nssa", "b.nssa"]))
                .expect("valid --nssa"),
            Some(PathBuf::from("b.nssa"))
        );
        assert_eq!(
            parse_store_world_ssa_arg(&to_args(&["--program", "wire_echo_be"]))
                .expect("neither --ssa nor --nssa"),
            None
        );

        // Both supplied -> E_USAGE
        let err_both = parse_store_world_ssa_arg(&to_args(&["--ssa", "a.nssa", "--nssa", "b.nssa"]))
            .expect_err("supplying both --ssa and --nssa MUST fail with E_USAGE");
        assert_eq!(err_both.code, "E_USAGE");

        // Valid --ssa followed by malformed/trailing --nssa -> MUST NOT short-circuit!
        let err_trailing_nssa =
            parse_store_world_ssa_arg(&to_args(&["--ssa", "a.nssa", "--nssa"]))
                .expect_err("trailing --nssa alongside valid --ssa MUST fail with E_USAGE");
        assert_eq!(err_trailing_nssa.code, "E_USAGE");

        // Valid --ssa followed by duplicate --nssa -> MUST fail with E_USAGE
        let err_dup_nssa = parse_store_world_ssa_arg(&to_args(&[
            "--ssa", "a.nssa", "--nssa", "b.nssa", "--nssa", "c.nssa",
        ]))
        .expect_err("duplicate --nssa alongside --ssa MUST fail with E_USAGE");
        assert_eq!(err_dup_nssa.code, "E_USAGE");
    }
}
