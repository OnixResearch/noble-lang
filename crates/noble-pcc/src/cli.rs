//! Shared CLI dispatcher for all trusted `noble-pcc` verification and refinement-store commands.
//!
//! Invoked directly by the `noble-pcc` binary and delegated to by `noble-lower` for backward-
//! compatible invocation of PCC verification subcommands.

use std::path::PathBuf;

use noble_ssa::ir::X86_64_TRIPLE;

use crate::pcc_elf::{
    parse_expected_olean_blake3_csv, run_prove_elf_btv, run_verify_elf_pcc, LeanTrustOptions,
    PccElfError, ProveElfBtvArgs, VerifyElfPccArgs, DEFAULT_LEAN_BIN, DEFAULT_PROOF_DIR,
};
use crate::pcc_leaf::{
    parse_vaddr_dec_or_hex, run_verify_leaf_pcc, LeafElfTarget, LeafKernel, VerifyLeafPccArgs,
    DEFAULT_LEAF_LEAN_TIMEOUT_MS,
};
use crate::pcc_linked::{
    run_verify_linked_pcc, VerifyLinkedPccArgs, DEFAULT_LINKED_LEAN_TIMEOUT_MS,
};
use crate::pcc_mem::{
    parse_bounds_csv, run_prove_mem_btv, run_verify_mem_pcc, run_verify_nanoda_export, ProofMode,
    ProveMemBtvArgs, VerifyMemPccArgs, DEFAULT_INDEPENDENT_KERNEL_TIMEOUT_MS, DEFAULT_MEM_FUEL,
    DEFAULT_MEM_LEAN_TIMEOUT_MS, DEFAULT_MEM_UNROLL,
};
use crate::pcc_report::{
    run_check_coverage_gate_with_options, run_coverage_report, CoverageGateOptions,
    CoverageReportArgs,
};
use crate::refinement_store::{
    parse_u64_dec_or_hex, resolve_and_check_call, run_propagate_hash, run_register_refinement,
    run_resolve_pinned, ProofScope, PropagateHashArgs, RegisterRefinementArgs,
    ResolveAndCheckCallArgs, ResolvePinnedArgs, DEFAULT_CALL_STACK_BYTES, DEFAULT_TARGET_CPU,
};
use crate::verify_elf::{verify_elf_file_with_expectations, VerifyElfExpectations};

pub fn cli_arg_val(args: &[String], flag: &str) -> Option<String> {
    args.windows(2).find(|w| w[0] == flag).map(|w| w[1].clone())
}

pub fn cli_arg_vals(args: &[String], flag: &str) -> Result<Vec<String>, String> {
    let mut vals = Vec::new();
    let mut i = 0usize;
    while i < args.len() {
        if args[i] == flag {
            let Some(next) = args.get(i + 1) else {
                return Err(format!("{flag} requires a value"));
            };
            if next.trim().is_empty() || next.starts_with("--") {
                return Err(format!("{flag} requires a non-flag value, got `{next}`"));
            }
            vals.push(next.clone());
            i += 2;
        } else {
            i += 1;
        }
    }
    Ok(vals)
}

pub fn cli_has_flag(args: &[String], flag: &str) -> bool {
    args.iter().any(|a| a == flag)
}

pub fn parse_lean_trust_options(args: &[String]) -> Result<LeanTrustOptions, PccElfError> {
    let expected_lean_sha256 = cli_arg_val(args, "--expected-lean-sha256");
    let expected_libleanshared_sha256 = cli_arg_val(args, "--expected-libleanshared-sha256");
    let allow_unpinned_lean = cli_has_flag(args, "--allow-unpinned-lean");
    let allow_unpinned_semantics = cli_has_flag(args, "--allow-unpinned-semantics");
    let expected_source_closure = cli_arg_val(args, "--expected-source-closure");
    let expected_olean_blake3 = match cli_arg_val(args, "--expected-olean-blake3") {
        Some(raw) => parse_expected_olean_blake3_csv(&raw)?,
        None => std::collections::BTreeMap::new(),
    };
    let require_pinned_oleans = cli_has_flag(args, "--require-pinned-oleans");
    Ok(LeanTrustOptions {
        expected_lean_sha256,
        expected_libleanshared_sha256,
        allow_unpinned_lean,
        allow_unpinned_semantics,
        expected_source_closure,
        expected_olean_blake3,
        require_pinned_oleans,
    })
}

/// Dispatches trusted PCC & refinement-store CLI subcommands.
///
/// Returns `true` if `args[1]` matched a PCC subcommand (and was executed), or `false` if
/// `args[1]` is not a `noble-pcc` subcommand.
pub fn try_dispatch_pcc_cli(args: &[String]) -> bool {
    let sub = match args.get(1).map(String::as_str) {
        Some(s) => s,
        None => return false,
    };

    // Support `noble-pcc refinement-store <register|resolve-pinned|resolve-and-check-call|propagate-hash> ...`
    if sub == "refinement-store" {
        let action = args.get(2).map(String::as_str).unwrap_or("");
        let mapped = match action {
            "register" | "register-refinement" => "register-refinement",
            "resolve-pinned" => "resolve-pinned",
            "resolve-and-check-call" => "resolve-and-check-call",
            "propagate-hash" => "propagate-hash",
            other => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "verified": false,
                        "code": "E_USAGE",
                        "error": format!("refinement-store requires subcommand <register|resolve-pinned|resolve-and-check-call|propagate-hash>, got `{other}`"),
                    })
                );
                std::process::exit(2);
            }
        };
        let mut forwarded = Vec::with_capacity(args.len());
        forwarded.push(args[0].clone());
        forwarded.push(mapped.to_string());
        forwarded.extend_from_slice(&args[3..]);
        return try_dispatch_pcc_cli(&forwarded);
    }

    let rest = &args[2..];

    match sub {
        "verify-elf" => {
            let elf_path = match rest.first().filter(|s| !s.starts_with("--")) {
                Some(p) => PathBuf::from(p),
                None => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"verify-elf requires <PATH_TO_SO_OR_ELF> [--expected-cert <CERT_BLAKE3>] [--expected-exec-hash <EXEC_BLAKE3>]"})
                    );
                    std::process::exit(2);
                }
            };
            let expected_cert = cli_arg_val(rest, "--expected-cert");
            if cli_has_flag(rest, "--expected-cert")
                && expected_cert
                    .as_deref()
                    .is_none_or(|v| v.trim().is_empty() || v.starts_with("--"))
            {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"verify-elf --expected-cert requires <CERT_BLAKE3>"})
                );
                std::process::exit(2);
            }
            let expected_exec_hash = cli_arg_val(rest, "--expected-exec-hash");
            if cli_has_flag(rest, "--expected-exec-hash")
                && expected_exec_hash
                    .as_deref()
                    .is_none_or(|v| v.trim().is_empty() || v.starts_with("--"))
            {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"verify-elf --expected-exec-hash requires <EXEC_BLAKE3>"})
                );
                std::process::exit(2);
            }
            let expectations = VerifyElfExpectations {
                expected_cert_blake3: expected_cert,
                expected_exec_sections_blake3: expected_exec_hash,
            };
            let path_str = elf_path.display().to_string();
            match verify_elf_file_with_expectations(&elf_path, &expectations) {
                Ok(report) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&report).unwrap_or_default()
                    );
                }
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&err.to_json(Some(&path_str)))
                            .unwrap_or_default()
                    );
                    std::process::exit(1);
                }
            }
            true
        }
        "register-refinement" => {
            let store_path = match cli_arg_val(rest, "--store") {
                Some(p) => PathBuf::from(p),
                None => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"register-refinement requires --store <STORE.json>"})
                    );
                    std::process::exit(2);
                }
            };
            let ref_path = match cli_arg_val(rest, "--ref") {
                Some(p) => PathBuf::from(p),
                None => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"register-refinement requires --ref <REF.nssa>"})
                    );
                    std::process::exit(2);
                }
            };
            let impl_path = match cli_arg_val(rest, "--impl") {
                Some(p) => PathBuf::from(p),
                None => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"register-refinement requires --impl <FAST.nssa>"})
                    );
                    std::process::exit(2);
                }
            };
            let fn_name = match cli_arg_val(rest, "--fn") {
                Some(n) => n,
                None => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"register-refinement requires --fn <NAME>"})
                    );
                    std::process::exit(2);
                }
            };
            let target_cpu =
                cli_arg_val(rest, "--target-cpu").unwrap_or_else(|| DEFAULT_TARGET_CPU.to_string());
            let target_triple =
                cli_arg_val(rest, "--target-triple").unwrap_or_else(|| X86_64_TRIPLE.to_string());
            let unroll = cli_arg_val(rest, "--unroll").and_then(|s| s.parse::<u32>().ok());
            let assurance_tier = cli_arg_val(rest, "--assurance-tier");
            let pcc_proof_cache_key = cli_arg_val(rest, "--pcc-cache-key");
            let stmt_blake3 = cli_arg_val(rest, "--stmt-blake3");
            let required_out_bytes = match cli_arg_val(rest, "--required-out-bytes") {
                Some(raw) => match parse_u64_dec_or_hex(&raw, "--required-out-bytes") {
                    Ok(n) => Some(n),
                    Err(err) => {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                        );
                        std::process::exit(2);
                    }
                },
                None => None,
            };
            let proof_scope = match cli_arg_val(rest, "--proof-scope") {
                Some(raw) => match ProofScope::parse_cli(&raw) {
                    Ok(s) => Some(s),
                    Err(err) => {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                        );
                        std::process::exit(2);
                    }
                },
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
            let rargs = RegisterRefinementArgs {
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
            match run_register_refinement(&rargs) {
                Ok(val) => println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default()),
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                    );
                    std::process::exit(1);
                }
            }
            true
        }
        "resolve-pinned" => {
            let store_path = match cli_arg_val(rest, "--store") {
                Some(p) => PathBuf::from(p),
                None => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"resolve-pinned requires --store <STORE.json>"})
                    );
                    std::process::exit(2);
                }
            };
            let ref_hash = match cli_arg_val(rest, "--ref-hash") {
                Some(h) => h,
                None => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"resolve-pinned requires --ref-hash <H_REF>"})
                    );
                    std::process::exit(2);
                }
            };
            let pin = cli_arg_val(rest, "--pin");
            let target_cpu =
                cli_arg_val(rest, "--target-cpu").unwrap_or_else(|| DEFAULT_TARGET_CPU.to_string());
            let target_triple =
                cli_arg_val(rest, "--target-triple").unwrap_or_else(|| X86_64_TRIPLE.to_string());
            let call_len = match cli_arg_val(rest, "--call-len") {
                Some(raw) => match raw.trim().parse::<u64>() {
                    Ok(n) => Some(n),
                    Err(_) => {
                        println!(
                            "{}",
                            serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":format!("invalid --call-len `{raw}` (expected non-negative u64)")})
                        );
                        std::process::exit(2);
                    }
                },
                None => None,
            };
            let pargs = ResolvePinnedArgs {
                store_path,
                ref_hash,
                pin,
                target_cpu,
                target_triple,
                call_len,
            };
            match run_resolve_pinned(&pargs) {
                Ok(val) => println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default()),
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                    );
                    std::process::exit(1);
                }
            }
            true
        }
        "resolve-and-check-call" => {
            let store_path = match cli_arg_val(rest, "--store") {
                Some(p) => PathBuf::from(p),
                None => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"resolve-and-check-call requires --store <STORE.json>"})
                    );
                    std::process::exit(2);
                }
            };
            let target_hash = match cli_arg_val(rest, "--target-hash")
                .or_else(|| cli_arg_val(rest, "--ref-hash"))
            {
                Some(h) => h,
                None => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"resolve-and-check-call requires --target-hash <H_REF>"})
                    );
                    std::process::exit(2);
                }
            };
            let parse_req_u64 = |flag: &str| -> u64 {
                match cli_arg_val(rest, flag) {
                    Some(raw) => match parse_u64_dec_or_hex(&raw, flag) {
                        Ok(v) => v,
                        Err(err) => {
                            println!(
                                "{}",
                                serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                            );
                            std::process::exit(2);
                        }
                    },
                    None => {
                        println!(
                            "{}",
                            serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":format!("resolve-and-check-call requires {flag} <u64>")})
                        );
                        std::process::exit(2);
                    }
                }
            };
            let rdi = parse_req_u64("--rdi");
            let rsi = parse_req_u64("--rsi");
            let rdx_len = parse_req_u64("--rdx-len");
            let out_bytes = parse_req_u64("--out-bytes");
            let rsp = parse_req_u64("--rsp");
            let stack_bytes = match cli_arg_val(rest, "--stack-bytes") {
                Some(raw) => match parse_u64_dec_or_hex(&raw, "--stack-bytes") {
                    Ok(v) => v,
                    Err(err) => {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                        );
                        std::process::exit(2);
                    }
                },
                None => DEFAULT_CALL_STACK_BYTES,
            };
            let required_out_bytes = match cli_arg_val(rest, "--required-out-bytes") {
                Some(raw) => match parse_u64_dec_or_hex(&raw, "--required-out-bytes") {
                    Ok(v) => Some(v),
                    Err(err) => {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                        );
                        std::process::exit(2);
                    }
                },
                None => None,
            };
            let pin = cli_arg_val(rest, "--pin");
            let target_cpu =
                cli_arg_val(rest, "--target-cpu").unwrap_or_else(|| DEFAULT_TARGET_CPU.to_string());
            let target_triple =
                cli_arg_val(rest, "--target-triple").unwrap_or_else(|| X86_64_TRIPLE.to_string());
            let expected_stmt_blake3 = cli_arg_val(rest, "--expected-stmt-blake3");
            let expected_store_blake3 = cli_arg_val(rest, "--expected-store-blake3");
            let cargs = ResolveAndCheckCallArgs {
                store_path,
                target_hash,
                pin,
                target_cpu,
                target_triple,
                rdi,
                rsi,
                rdx_len,
                out_bytes,
                required_out_bytes,
                rsp,
                stack_bytes,
                expected_stmt_blake3,
                expected_store_blake3,
            };
            match resolve_and_check_call(&cargs) {
                Ok(val) => println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default()),
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                    );
                    std::process::exit(1);
                }
            }
            true
        }
        "propagate-hash" => {
            let ns_path = match cli_arg_val(rest, "--ns") {
                Some(p) => PathBuf::from(p),
                None => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"propagate-hash requires --ns <NS.json>"})
                    );
                    std::process::exit(2);
                }
            };
            let from_hash = match cli_arg_val(rest, "--from") {
                Some(h) => h,
                None => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"propagate-hash requires --from <H_OLD>"})
                    );
                    std::process::exit(2);
                }
            };
            let to_hash = match cli_arg_val(rest, "--to") {
                Some(h) => h,
                None => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"propagate-hash requires --to <H_NEW>"})
                    );
                    std::process::exit(2);
                }
            };
            let dir_path = match cli_arg_val(rest, "--dir") {
                Some(p) => PathBuf::from(p),
                None => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":"E_USAGE","error":"propagate-hash requires --dir <DIR>"})
                    );
                    std::process::exit(2);
                }
            };
            let apply = cli_has_flag(rest, "--apply");
            let pargs = PropagateHashArgs {
                ns_path,
                from_hash,
                to_hash,
                dir_path,
                apply,
            };
            match run_propagate_hash(&pargs) {
                Ok(val) => println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default()),
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&err.to_json()).unwrap_or_default()
                    );
                    std::process::exit(1);
                }
            }
            true
        }
        "prove-elf-btv" => {
            let elf_path = match cli_arg_val(rest, "--elf") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","proved":false,"error_code":"E_USAGE","error":"prove-elf-btv requires --elf <PATH> --ssa <PATH> --fn <FN_NAME> [--proof-dir <DIR>] [--lean-bin <PATH>] [--out-elf <PATH>]"})
                    );
                    std::process::exit(2);
                }
            };
            let ssa_path = match cli_arg_val(rest, "--ssa") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","proved":false,"error_code":"E_USAGE","error":"prove-elf-btv requires --ssa <PATH>"})
                    );
                    std::process::exit(2);
                }
            };
            let fn_name = match cli_arg_val(rest, "--fn") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => p,
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","proved":false,"error_code":"E_USAGE","error":"prove-elf-btv requires --fn <FN_NAME>"})
                    );
                    std::process::exit(2);
                }
            };
            let proof_dir = PathBuf::from(
                cli_arg_val(rest, "--proof-dir").unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
            );
            let lean_bin = PathBuf::from(
                cli_arg_val(rest, "--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
            );
            let out_elf_path = cli_arg_val(rest, "--out-elf").map(PathBuf::from);
            let trust = match parse_lean_trust_options(rest) {
                Ok(t) => t,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"rejected","proved":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            };
            let pargs = ProveElfBtvArgs {
                elf_path,
                ssa_path,
                fn_name,
                proof_dir,
                lean_bin,
                out_elf_path,
                trust,
            };
            match run_prove_elf_btv(&pargs) {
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
                            "proved": false,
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
            true
        }
        "verify-elf-pcc" => {
            let elf_path = match cli_arg_val(rest, "--elf") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-elf-pcc requires --elf <PATH> --expected-ssa <PATH> --fn <FN_NAME> [--proof-dir <DIR>] [--lean-bin <PATH>]"})
                    );
                    std::process::exit(2);
                }
            };
            let expected_ssa_path = match cli_arg_val(rest, "--expected-ssa") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"rejected","verified":false,"error_code":"E_PCC_MISSING_EXPECTED_SSA","error":"verify-elf-pcc requires non-empty --expected-ssa <PATH>"})
                    );
                    std::process::exit(2);
                }
            };
            let fn_name = match cli_arg_val(rest, "--fn") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => p,
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-elf-pcc requires --fn <FN_NAME>"})
                    );
                    std::process::exit(2);
                }
            };
            let proof_dir = PathBuf::from(
                cli_arg_val(rest, "--proof-dir").unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
            );
            let lean_bin = PathBuf::from(
                cli_arg_val(rest, "--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
            );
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
            let vargs = VerifyElfPccArgs {
                elf_path,
                expected_ssa_path,
                fn_name: fn_name.clone(),
                proof_dir,
                lean_bin,
                trust,
            };
            match run_verify_elf_pcc(&vargs) {
                Ok(receipt) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&receipt).unwrap_or_default()
                    );
                }
                Err(fail) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&fail.error.to_verify_json(
                            &fn_name,
                            fail.text_blake3.as_deref(),
                            fail.ssa_blake3.as_deref(),
                        ))
                        .unwrap_or_default()
                    );
                    std::process::exit(1);
                }
            }
            true
        }
        "prove-mem-btv" => {
            let elf_path = match cli_arg_val(rest, "--elf") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","proved":false,"error_code":"E_USAGE","error":"prove-mem-btv requires --elf <PATH> --ssa <PATH> --fn <FN_NAME> [--bounds <0,1,2,4>] [--max-unroll <N>] [--fuel <N>] [--timeout-ms <MS>] [--proof-dir <DIR>] [--lean-bin <PATH>] [--out-elf <PATH>]"})
                    );
                    std::process::exit(2);
                }
            };
            let ssa_path = match cli_arg_val(rest, "--ssa") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","proved":false,"error_code":"E_USAGE","error":"prove-mem-btv requires --ssa <PATH>"})
                    );
                    std::process::exit(2);
                }
            };
            let fn_name = match cli_arg_val(rest, "--fn") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => p,
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","proved":false,"error_code":"E_USAGE","error":"prove-mem-btv requires --fn <FN_NAME>"})
                    );
                    std::process::exit(2);
                }
            };
            let bounded_lengths = match cli_arg_val(rest, "--bounds") {
                Some(raw) => match parse_bounds_csv(&raw) {
                    Ok(v) => v,
                    Err(err) => {
                        println!(
                            "{}",
                            serde_json::json!({"status":"rejected","proved":false,"error_code":err.code,"error":err.message})
                        );
                        std::process::exit(2);
                    }
                },
                None => Vec::new(),
            };
            let max_unroll = cli_arg_val(rest, "--max-unroll")
                .and_then(|s| s.parse::<usize>().ok())
                .unwrap_or(DEFAULT_MEM_UNROLL);
            let fuel = cli_arg_val(rest, "--fuel")
                .and_then(|s| s.parse::<usize>().ok())
                .unwrap_or(DEFAULT_MEM_FUEL);
            let timeout_ms = cli_arg_val(rest, "--timeout-ms")
                .and_then(|s| s.parse::<u64>().ok())
                .unwrap_or(DEFAULT_MEM_LEAN_TIMEOUT_MS);
            let proof_dir = PathBuf::from(
                cli_arg_val(rest, "--proof-dir").unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
            );
            let lean_bin = PathBuf::from(
                cli_arg_val(rest, "--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
            );
            let out_elf_path = cli_arg_val(rest, "--out-elf").map(PathBuf::from);
            let proof_mode = match cli_arg_val(rest, "--proof-mode") {
                Some(raw) => match ProofMode::parse_cli(&raw) {
                    Ok(m) => m,
                    Err(err) => {
                        println!(
                            "{}",
                            serde_json::json!({"status":"rejected","proved":false,"error_code":err.code,"error":err.message})
                        );
                        std::process::exit(2);
                    }
                },
                None => ProofMode::Bounded,
            };
            let cold_verify =
                cli_has_flag(rest, "--cold-verify") || cli_has_flag(rest, "--no-olean-cache");
            let trust = match parse_lean_trust_options(rest) {
                Ok(t) => t,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"rejected","proved":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            };
            let pargs = ProveMemBtvArgs {
                elf_path,
                ssa_path,
                fn_name,
                proof_dir,
                lean_bin,
                out_elf_path,
                bounded_lengths,
                max_unroll,
                fuel,
                timeout_ms,
                proof_mode,
                cold_verify,
                trust,
            };
            match run_prove_mem_btv(&pargs) {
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
                            "proved": false,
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
            true
        }
        "verify-mem-pcc" => {
            let elf_path = match cli_arg_val(rest, "--elf") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-mem-pcc requires --elf <PATH> --expected-ssa <PATH> --fn <FN_NAME> [--bounds <0,1,2,4>] [--max-unroll <N>] [--fuel <N>] [--timeout-ms <MS>] [--proof-dir <DIR>] [--lean-bin <PATH>]"})
                    );
                    std::process::exit(2);
                }
            };
            let expected_ssa_path = match cli_arg_val(rest, "--expected-ssa") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"rejected","verified":false,"error_code":"E_PCC_MISSING_EXPECTED_SSA","error":"verify-mem-pcc requires non-empty --expected-ssa <PATH>"})
                    );
                    std::process::exit(2);
                }
            };
            let fn_name = match cli_arg_val(rest, "--fn") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => p,
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-mem-pcc requires --fn <FN_NAME>"})
                    );
                    std::process::exit(2);
                }
            };
            let bounded_lengths = match cli_arg_val(rest, "--bounds") {
                Some(raw) => match parse_bounds_csv(&raw) {
                    Ok(v) => Some(v),
                    Err(err) => {
                        println!(
                            "{}",
                            serde_json::json!({"status":"rejected","verified":false,"error_code":err.code,"error":err.message})
                        );
                        std::process::exit(2);
                    }
                },
                None => None,
            };
            let max_unroll = cli_arg_val(rest, "--max-unroll").and_then(|s| s.parse::<usize>().ok());
            let fuel = cli_arg_val(rest, "--fuel").and_then(|s| s.parse::<usize>().ok());
            let timeout_ms = cli_arg_val(rest, "--timeout-ms")
                .and_then(|s| s.parse::<u64>().ok())
                .unwrap_or(DEFAULT_MEM_LEAN_TIMEOUT_MS);
            let proof_dir = PathBuf::from(
                cli_arg_val(rest, "--proof-dir").unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
            );
            let lean_bin = PathBuf::from(
                cli_arg_val(rest, "--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
            );
            let proof_mode = match cli_arg_val(rest, "--proof-mode") {
                Some(raw) => match ProofMode::parse_cli(&raw) {
                    Ok(m) => Some(m),
                    Err(err) => {
                        println!(
                            "{}",
                            serde_json::json!({"status":"rejected","verified":false,"error_code":err.code,"error":err.message})
                        );
                        std::process::exit(2);
                    }
                },
                None => None,
            };
            let cold_verify =
                cli_has_flag(rest, "--cold-verify") || cli_has_flag(rest, "--no-olean-cache");
            let independent_kernel = cli_has_flag(rest, "--independent-kernel");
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
            let vargs = VerifyMemPccArgs {
                elf_path,
                expected_ssa_path,
                fn_name: fn_name.clone(),
                proof_dir,
                lean_bin,
                bounded_lengths,
                max_unroll,
                fuel,
                timeout_ms,
                proof_mode,
                cold_verify,
                independent_kernel,
                trust,
            };
            match run_verify_mem_pcc(&vargs) {
                Ok(receipt) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&receipt).unwrap_or_default()
                    );
                }
                Err(fail) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&fail.error.to_verify_json(
                            &fn_name,
                            fail.text_blake3.as_deref(),
                            fail.ssa_blake3.as_deref(),
                        ))
                        .unwrap_or_default()
                    );
                    std::process::exit(1);
                }
            }
            true
        }
        "verify-linked-pcc" => {
            let ssa_path = match cli_arg_val(rest, "--ssa").or_else(|| cli_arg_val(rest, "--nssa")) {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-linked-pcc requires --ssa <FILE.nssa> --elf <LINKED.so> --witness <WITNESS.json> [--callee-store <STORE.json>] [--register-store <STORE.json>] [--proof-dir <DIR>] [--olean-dir <DIR>] [--independent-kernel]"})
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
            match run_verify_linked_pcc(&largs) {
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
                            "lean_ms": err.lean_ms.unwrap_or(0),
                            "axioms": err.axioms,
                            "lean_output": err.lean_output,
                        }))
                        .unwrap_or_default()
                    );
                    std::process::exit(1);
                }
            }
            true
        }
        "verify-leaf-pcc" => {
            let leaf_raw = match cli_arg_val(rest, "--leaf") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => p,
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-leaf-pcc requires --leaf <resp_index_lf_avx512|fnv1a_hash_u8|bytes_eq_avx512|rfc1071_cksum_u8|virtio_rx_consume_validate|virtio_rx_recycle_avail> --elf <PATH> (--vaddr <HEX_OR_DEC> | --symbol <SYM>) [--out <RECEIPT.json>] [--proof-dir <DIR>] [--olean-dir <DIR>] [--independent-kernel]"})
                    );
                    std::process::exit(2);
                }
            };
            let leaf = match LeafKernel::parse_cli(&leaf_raw) {
                Ok(l) => l,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"rejected","verified":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            };
            let elf_path = match cli_arg_val(rest, "--elf") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-leaf-pcc requires --elf <PATH>"})
                    );
                    std::process::exit(2);
                }
            };
            let vaddr_arg = cli_arg_val(rest, "--vaddr");
            let sym_arg = cli_arg_val(rest, "--symbol");
            let target = match (vaddr_arg, sym_arg) {
                (Some(raw_v), None) if !raw_v.trim().is_empty() && !raw_v.starts_with("--") => {
                    match parse_vaddr_dec_or_hex(&raw_v) {
                        Ok(v) => LeafElfTarget::Vaddr(v),
                        Err(err) => {
                            println!(
                                "{}",
                                serde_json::json!({"status":"error","verified":false,"error_code":err.code,"error":err.message})
                            );
                            std::process::exit(2);
                        }
                    }
                }
                (None, Some(sym)) if !sym.trim().is_empty() && !sym.starts_with("--") => {
                    LeafElfTarget::Symbol(sym)
                }
                (Some(_), Some(_)) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-leaf-pcc accepts either --vaddr or --symbol, not both"})
                    );
                    std::process::exit(2);
                }
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-leaf-pcc requires either --vaddr <HEX_OR_DEC> or --symbol <SYM>"})
                    );
                    std::process::exit(2);
                }
            };
            let proof_dir = PathBuf::from(
                cli_arg_val(rest, "--proof-dir").unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
            );
            let lean_bin = PathBuf::from(
                cli_arg_val(rest, "--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
            );
            let olean_dir = cli_arg_val(rest, "--olean-dir").map(PathBuf::from);
            let out_path = cli_arg_val(rest, "--out").map(PathBuf::from);
            if cli_has_flag(rest, "--out")
                && out_path
                    .as_deref()
                    .and_then(|p| p.to_str())
                    .is_none_or(|v| v.trim().is_empty() || v.starts_with("--"))
            {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-leaf-pcc --out requires <RECEIPT.json>"})
                );
                std::process::exit(2);
            }
            let independent_kernel = cli_has_flag(rest, "--independent-kernel");
            let timeout_ms = cli_arg_val(rest, "--timeout-ms")
                .and_then(|s| s.parse::<u64>().ok())
                .unwrap_or(DEFAULT_LEAF_LEAN_TIMEOUT_MS);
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
            let largs = VerifyLeafPccArgs {
                leaf,
                elf_path,
                target,
                proof_dir,
                lean_bin,
                olean_dir,
                out_path,
                independent_kernel,
                timeout_ms,
                trust,
            };
            match run_verify_leaf_pcc(&largs) {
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
                            "lean_ms": err.lean_ms.unwrap_or(0),
                            "axioms": err.axioms,
                            "lean_output": err.lean_output,
                        }))
                        .unwrap_or_default()
                    );
                    std::process::exit(1);
                }
            }
            true
        }
        "verify-nanoda-export" => {
            let export_path = match cli_arg_val(rest, "--export") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-nanoda-export requires --export <PATH> [--theorem <NAME>] [--lean-bin <PATH>]"})
                    );
                    std::process::exit(2);
                }
            };
            let theorem_name =
                cli_arg_val(rest, "--theorem").unwrap_or_else(|| "noble_mem_btv_sound".to_string());
            let lean_bin = PathBuf::from(
                cli_arg_val(rest, "--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
            );
            let timeout_ms = cli_arg_val(rest, "--timeout-ms")
                .and_then(|s| s.parse::<u64>().ok())
                .unwrap_or(DEFAULT_INDEPENDENT_KERNEL_TIMEOUT_MS);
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
            match run_verify_nanoda_export(
                &export_path,
                &theorem_name,
                &lean_bin,
                timeout_ms,
                &trust,
            ) {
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
                            "lean_ms": err.lean_ms.unwrap_or(0),
                            "lean_output": err.lean_output,
                        }))
                        .unwrap_or_default()
                    );
                    std::process::exit(1);
                }
            }
            true
        }
        "coverage-report" => {
            let elf_path = match cli_arg_val(rest, "--elf") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","error_code":"E_USAGE","error":"coverage-report requires --elf <PATH.elf> [--receipt <RECEIPT.json>]... [--out <REPORT.json>]"})
                    );
                    std::process::exit(2);
                }
            };
            let receipt_paths = match cli_arg_vals(rest, "--receipt") {
                Ok(v) => v.into_iter().map(PathBuf::from).collect(),
                Err(msg) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","error_code":"E_USAGE","error":msg})
                    );
                    std::process::exit(2);
                }
            };
            let out_path = cli_arg_val(rest, "--out").map(PathBuf::from);
            if cli_has_flag(rest, "--out")
                && out_path
                    .as_deref()
                    .and_then(|p| p.to_str())
                    .is_none_or(|v| v.trim().is_empty() || v.starts_with("--"))
            {
                println!(
                    "{}",
                    serde_json::json!({"status":"error","error_code":"E_USAGE","error":"coverage-report --out requires <REPORT.json>"})
                );
                std::process::exit(2);
            }
            let require_independent_kernel = cli_has_flag(rest, "--require-independent-kernel");
            let cargs = CoverageReportArgs {
                elf_path,
                receipt_paths,
                out_path,
                require_independent_kernel,
            };
            match run_coverage_report(&cargs) {
                Ok(report) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&report).unwrap_or_default()
                    );
                }
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&serde_json::json!({
                            "status": "rejected",
                            "error_code": err.code,
                            "error": err.message,
                        }))
                        .unwrap_or_default()
                    );
                    std::process::exit(1);
                }
            }
            true
        }
        "check-coverage-gate" => {
            let current_path = match cli_arg_val(rest, "--current") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","passed":false,"error_code":"E_USAGE","error":"check-coverage-gate requires --current <REPORT.json> --baseline <BASELINE.json>"})
                    );
                    std::process::exit(2);
                }
            };
            let baseline_path = match cli_arg_val(rest, "--baseline") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
                _ => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","passed":false,"error_code":"E_USAGE","error":"check-coverage-gate requires --baseline <BASELINE.json>"})
                    );
                    std::process::exit(2);
                }
            };
            let require_verified_slots = if cli_has_flag(rest, "--require-verified-slots") {
                match cli_arg_val(rest, "--require-verified-slots")
                    .and_then(|s| s.parse::<usize>().ok())
                {
                    Some(v) => Some(v),
                    None => {
                        println!(
                            "{}",
                            serde_json::json!({"status":"error","passed":false,"error_code":"E_USAGE","error":"check-coverage-gate --require-verified-slots requires <usize>"})
                        );
                        std::process::exit(2);
                    }
                }
            } else {
                None
            };
            let min_verified_exec_bytes = if cli_has_flag(rest, "--min-verified-exec-bytes") {
                match cli_arg_val(rest, "--min-verified-exec-bytes")
                    .and_then(|s| s.parse::<u64>().ok())
                {
                    Some(v) => Some(v),
                    None => {
                        println!(
                            "{}",
                            serde_json::json!({"status":"error","passed":false,"error_code":"E_USAGE","error":"check-coverage-gate --min-verified-exec-bytes requires <u64>"})
                        );
                        std::process::exit(2);
                    }
                }
            } else {
                None
            };
            let require_provenance = cli_has_flag(rest, "--require-provenance");
            let gate_opts = CoverageGateOptions {
                require_verified_slots,
                min_verified_exec_bytes,
                require_provenance,
            };
            match run_check_coverage_gate_with_options(&current_path, &baseline_path, &gate_opts) {
                Ok(report) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&report).unwrap_or_default()
                    );
                }
                Err(fail) => {
                    if let Some(ref gate_report) = fail.report {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(gate_report).unwrap_or_default()
                        );
                    } else {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&serde_json::json!({
                                "status": "rejected",
                                "passed": false,
                                "error_code": fail.error.code,
                                "error": fail.error.message,
                            }))
                            .unwrap_or_default()
                        );
                    }
                    std::process::exit(1);
                }
            }
            true
        }
        _ => false,
    }
}
