//! Legacy CLI argument parsers and subcommand dispatcher extracted out of core `noble-pcc`.
//!
//! Handles pre-StoreWorld scalar/mem BTV, Alive2 refinement store, FFI ELF cert verification,
//! and standalone `verify-nanoda-export`.

use std::path::PathBuf;

use noble_ssa::ir::X86_64_TRIPLE;

use noble_pcc::cli::{
    cli_arg_val, cli_arg_val_checked, cli_has_flag, parse_lean_trust_options,
    parse_opt_u32_checked, parse_opt_u64_checked, parse_opt_usize_checked,
};
use noble_pcc::pcc_leaf::parse_expected_manifest_pin;
use noble_pcc::pcc_elf::{PccElfError, DEFAULT_LEAN_BIN, DEFAULT_PROOF_DIR};

use crate::pcc_elf_btv::{
    run_prove_elf_btv, run_verify_elf_pcc, ProveElfBtvArgs, VerifyElfPccArgs,
};
use crate::pcc_mem::{
    parse_bounds_csv, run_prove_mem_btv, run_verify_mem_pcc, run_verify_nanoda_export, ProofMode,
    ProveMemBtvArgs, VerifyMemPccArgs, DEFAULT_INDEPENDENT_KERNEL_TIMEOUT_MS, DEFAULT_MEM_FUEL,
    DEFAULT_MEM_LEAN_TIMEOUT_MS, DEFAULT_MEM_UNROLL,
};
use crate::refinement_store::{
    parse_u64_dec_or_hex, resolve_and_check_call, run_register_refinement_with_options,
    run_resolve_pinned, ProofScope, RegisterRefinementArgs, RegisterRefinementOptions,
    ResolveAndCheckCallArgs, ResolvePinnedArgs, TargetCpuCapabilities, DEFAULT_TARGET_CPU,
};
use crate::verify_elf::{verify_elf_file_with_expectations, VerifyElfExpectations};

/// Parse optional `--bounds <CSV>` CLI flag (`R34 P2-2`):
/// - Returns `Ok(None)` ONLY when `--bounds` is omitted (allowing default `[0, 1, 2, 4]`).
/// - Rejects duplicate `--bounds`, trailing `--bounds` without a value, or another `--flag`
///   with `E_USAGE`.
/// - Delegates any explicit value (including `""` or `" , "`) to `parse_bounds_csv`, failing
///   closed with `E_PCC_MEM_BOUNDED_LENGTHS_INVALID` when empty.
pub fn parse_bounds_cli_arg(args: &[String]) -> Result<Option<Vec<u64>>, PccElfError> {
    let mut found: Option<&str> = None;
    let mut i = 0usize;
    while i < args.len() {
        if args[i] == "--bounds" {
            let Some(val) = args.get(i + 1) else {
                return Err(PccElfError::new(
                    "E_USAGE",
                    "--bounds requires a value",
                ));
            };
            if val.starts_with("--") {
                return Err(PccElfError::new(
                    "E_USAGE",
                    format!("--bounds requires a CSV value, got flag `{val}`"),
                ));
            }
            if found.is_some() {
                return Err(PccElfError::new(
                    "E_USAGE",
                    "duplicate singleton flag --bounds",
                ));
            }
            found = Some(val.as_str());
            i += 2;
        } else {
            i += 1;
        }
    }
    match found {
        Some(raw) => Ok(Some(parse_bounds_csv(raw)?)),
        None => Ok(None),
    }
}

/// Parse `noble-pcc resolve-pinned` CLI flags fail-closed via `cli_arg_val_checked`
/// (rejecting duplicate singleton flags and trailing/malformed `--pin` with `E_USAGE`, R11 P2).
pub fn parse_resolve_pinned_args(rest: &[String]) -> Result<ResolvePinnedArgs, PccElfError> {
    let store_path = cli_arg_val_checked(rest, "--store")?
        .map(PathBuf::from)
        .ok_or_else(|| {
            PccElfError::new(
                "E_USAGE",
                "resolve-pinned requires --store <STORE.json>",
            )
        })?;
    let ref_hash = cli_arg_val_checked(rest, "--ref-hash")?.ok_or_else(|| {
        PccElfError::new(
            "E_USAGE",
            "resolve-pinned requires --ref-hash <H_REF>",
        )
    })?;
    let pin = cli_arg_val_checked(rest, "--pin")?;
    let fn_name = cli_arg_val_checked(rest, "--fn-name")?;
    let target_cpu = cli_arg_val_checked(rest, "--target-cpu")?
        .unwrap_or_else(|| DEFAULT_TARGET_CPU.to_string());
    let target_triple = cli_arg_val_checked(rest, "--target-triple")?
        .unwrap_or_else(|| X86_64_TRIPLE.to_string());
    let call_len = match cli_arg_val_checked(rest, "--call-len")? {
        Some(raw) => match raw.trim().parse::<u64>() {
            Ok(n) => Some(n),
            Err(_) => {
                return Err(PccElfError::new(
                    "E_USAGE",
                    format!("invalid --call-len `{raw}` (expected non-negative u64)"),
                ));
            }
        },
        None => None,
    };
    Ok(ResolvePinnedArgs {
        store_path,
        ref_hash,
        pin,
        fn_name,
        target_cpu,
        target_triple,
        call_len,
    })
}

/// Parse `noble-pcc resolve-and-check-call` CLI flags fail-closed via `cli_arg_val_checked`
/// (rejecting duplicate singleton flags, missing `--fn-name`, and trailing/malformed pin flags
/// with `E_USAGE`, R10 P2 + R39 P1-2).
pub fn parse_resolve_and_check_call_args(
    rest: &[String],
) -> Result<ResolveAndCheckCallArgs, PccElfError> {
    let store_path = cli_arg_val_checked(rest, "--store")?
        .map(PathBuf::from)
        .ok_or_else(|| {
            PccElfError::new(
                "E_USAGE",
                "resolve-and-check-call requires --store <STORE.json>",
            )
        })?;
    let target_hash_flag = cli_arg_val_checked(rest, "--target-hash")?;
    let ref_hash_flag = cli_arg_val_checked(rest, "--ref-hash")?;
    let target_hash = match (target_hash_flag, ref_hash_flag) {
        (Some(_), Some(_)) => {
            return Err(PccElfError::new(
                "E_USAGE",
                "resolve-and-check-call: --target-hash and --ref-hash are mutually exclusive",
            ));
        }
        (Some(h), None) | (None, Some(h)) => h,
        (None, None) => {
            return Err(PccElfError::new(
                "E_USAGE",
                "resolve-and-check-call requires --target-hash <H_REF>",
            ));
        }
    };
    let fn_name = cli_arg_val_checked(rest, "--fn-name")?.ok_or_else(|| {
        PccElfError::new(
            "E_USAGE",
            "resolve-and-check-call requires --fn-name <FN_NAME>",
        )
    })?;
    let parse_req_u64 = |flag: &str| -> Result<u64, PccElfError> {
        let raw = cli_arg_val_checked(rest, flag)?.ok_or_else(|| {
            PccElfError::new("E_USAGE", format!("resolve-and-check-call requires {flag} <u64>"))
        })?;
        parse_u64_dec_or_hex(&raw, flag).map_err(|err| PccElfError::new(err.code, err.message))
    };
    let rdi = parse_req_u64("--rdi")?;
    let rsi = parse_req_u64("--rsi")?;
    let rdx_len = parse_req_u64("--rdx-len")?;
    let out_bytes = parse_req_u64("--out-bytes")?;
    let rsp = parse_req_u64("--rsp")?;
    let stack_bytes = parse_req_u64("--stack-bytes")?;
    let required_out_bytes = match cli_arg_val_checked(rest, "--required-out-bytes")? {
        Some(raw) => Some(
            parse_u64_dec_or_hex(&raw, "--required-out-bytes")
                .map_err(|err| PccElfError::new(err.code, err.message))?,
        ),
        None => None,
    };
    let pin = cli_arg_val_checked(rest, "--pin")?;
    let target_cpu = cli_arg_val_checked(rest, "--target-cpu")?
        .unwrap_or_else(|| DEFAULT_TARGET_CPU.to_string());
    let target_triple = cli_arg_val_checked(rest, "--target-triple")?
        .unwrap_or_else(|| X86_64_TRIPLE.to_string());
    let has_avx2_popcnt_shorthand = cli_has_flag(rest, "--target-has-avx2-popcnt");
    let target_caps = TargetCpuCapabilities {
        has_avx2: cli_has_flag(rest, "--target-has-avx2") || has_avx2_popcnt_shorthand,
        has_popcnt: cli_has_flag(rest, "--target-has-popcnt") || has_avx2_popcnt_shorthand,
        has_avx512bw: cli_has_flag(rest, "--target-has-avx512bw"),
        xcr0_ymm_enabled: cli_has_flag(rest, "--target-xcr0-ymm"),
        xcr0_zmm_enabled: cli_has_flag(rest, "--target-xcr0-zmm"),
        xcr0_opmask_enabled: cli_has_flag(rest, "--target-xcr0-opmask"),
    };
    let expected_stmt_blake3 = cli_arg_val_checked(rest, "--expected-stmt-blake3")?;
    let expected_store_blake3 = cli_arg_val_checked(rest, "--expected-store-blake3")?;
    Ok(ResolveAndCheckCallArgs {
        store_path,
        target_hash,
        pin,
        fn_name,
        target_cpu,
        target_triple,
        target_caps,
        rdi,
        rsi,
        rdx_len,
        out_bytes,
        required_out_bytes,
        rsp,
        stack_bytes,
        expected_stmt_blake3,
        expected_store_blake3,
    })
}

/// Unified strict parser for `register-refinement` CLI arguments (`R41-P2-3`, `R41-P2-4`).
///
/// Uses `cli_arg_val_checked` for EVERY value-taking flag (including `--required-out-bytes`,
/// `--unroll`, `--expected-prior-store-blake3`) and is invoked by BOTH `noble-pcc` `main.rs` AND
/// `cli::run_register_refinement_cli` (used by `noble-lower`).
pub fn parse_register_refinement_args(
    rest: &[String],
) -> Result<(RegisterRefinementArgs, RegisterRefinementOptions), PccElfError> {
    let store_path = cli_arg_val_checked(rest, "--store")?
        .map(PathBuf::from)
        .ok_or_else(|| {
            PccElfError::new(
                "E_USAGE",
                "register-refinement requires --store <STORE.json>",
            )
        })?;
    let ref_path = cli_arg_val_checked(rest, "--ref")?
        .map(PathBuf::from)
        .ok_or_else(|| {
            PccElfError::new(
                "E_USAGE",
                "register-refinement requires --ref <REF.nssa>",
            )
        })?;
    let impl_path = cli_arg_val_checked(rest, "--impl")?
        .map(PathBuf::from)
        .ok_or_else(|| {
            PccElfError::new(
                "E_USAGE",
                "register-refinement requires --impl <FAST.nssa>",
            )
        })?;
    let fn_name = cli_arg_val_checked(rest, "--fn")?.ok_or_else(|| {
        PccElfError::new("E_USAGE", "register-refinement requires --fn <NAME>")
    })?;
    let expected_prior_store_blake3 =
        match cli_arg_val_checked(rest, "--expected-prior-store-blake3")? {
            Some(raw) => parse_expected_manifest_pin(
                &raw,
                "--expected-prior-store-blake3",
                "E_USAGE",
            )?,
            None => {
                return Err(PccElfError::new(
                    "E_USAGE",
                    "register-refinement requires --expected-prior-store-blake3 <64-HEX|absent>",
                ));
            }
        };
    let target_cpu = cli_arg_val_checked(rest, "--target-cpu")?
        .unwrap_or_else(|| DEFAULT_TARGET_CPU.to_string());
    let target_triple = cli_arg_val_checked(rest, "--target-triple")?
        .unwrap_or_else(|| X86_64_TRIPLE.to_string());
    let unroll = parse_opt_u32_checked(rest, "--unroll")?;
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
        Some(raw) => {
            Some(ProofScope::parse_cli(&raw).map_err(|e| PccElfError::new(e.code, e.message))?)
        }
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
        expected_prior_store_blake3,
    };
    let opts = RegisterRefinementOptions {
        allow_unpinned_prover,
        opt_bin_override: None,
        alive_bin_override: None,
        native_pcc_binding: None,
    };
    Ok((args, opts))
}

/// Unified `register-refinement` CLI entrypoint invoked by BOTH `noble-pcc` and `noble-lower`
/// (`R41-P2-3`).
pub fn run_register_refinement_cli(rest: &[String]) {
    let (rargs, opts) = match parse_register_refinement_args(rest) {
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

/// Dispatches trusted PCC & refinement-store CLI subcommands.
///
/// Returns `true` if `args[1]` matched a PCC subcommand (and was executed), or `false` if
/// `args[1]` is not a `noble-pcc` subcommand.
/// Strictly parse `verify-elf-pcc` arguments, including `--cold-verify` / `--no-olean-cache`
/// (R16 P2 hygiene so scalar verification supports clean cold builds from pinned `src_snapshot/`).
pub fn parse_verify_elf_pcc_args(rest: &[String]) -> Result<VerifyElfPccArgs, PccElfError> {
    let elf_path = PathBuf::from(cli_arg_val_checked(rest, "--elf")?.ok_or_else(|| {
        PccElfError::new(
            "E_USAGE",
            "verify-elf-pcc requires --elf <PATH> --expected-ssa <PATH> --fn <FN_NAME> [--proof-dir <DIR>] [--lean-bin <PATH>] [--cold-verify]",
        )
    })?);
    let expected_ssa_path =
        PathBuf::from(cli_arg_val_checked(rest, "--expected-ssa")?.ok_or_else(|| {
            PccElfError::new(
                "E_PCC_MISSING_EXPECTED_SSA",
                "verify-elf-pcc requires non-empty --expected-ssa <PATH>",
            )
        })?);
    let fn_name = cli_arg_val_checked(rest, "--fn")?.ok_or_else(|| {
        PccElfError::new("E_USAGE", "verify-elf-pcc requires --fn <FN_NAME>")
    })?;
    let proof_dir = PathBuf::from(
        cli_arg_val_checked(rest, "--proof-dir")?.unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
    );
    let lean_bin = PathBuf::from(
        cli_arg_val_checked(rest, "--lean-bin")?.unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
    );
    let cold_verify =
        cli_has_flag(rest, "--cold-verify") || cli_has_flag(rest, "--no-olean-cache");
    let trust = parse_lean_trust_options(rest)?;
    Ok(VerifyElfPccArgs {
        elf_path,
        expected_ssa_path,
        fn_name,
        proof_dir,
        lean_bin,
        cold_verify,
        trust,
    })
}

/// Strictly parse `prove-mem-btv` arguments using `cli_arg_val_checked` and strict checked
/// singleton numeric parsing for `--max-unroll`, `--fuel`, and `--timeout-ms` (failing closed
/// with `E_USAGE` on malformed or duplicate values, R40-P2).
pub fn parse_prove_mem_btv_args(rest: &[String]) -> Result<ProveMemBtvArgs, PccElfError> {
    let elf_path = PathBuf::from(cli_arg_val_checked(rest, "--elf")?.ok_or_else(|| {
        PccElfError::new(
            "E_USAGE",
            "prove-mem-btv requires --elf <PATH> --ssa <PATH> --fn <FN_NAME> [--bounds <0,1,2,4>] [--max-unroll <N>] [--fuel <N>] [--timeout-ms <MS>] [--proof-dir <DIR>] [--lean-bin <PATH>] [--out-elf <PATH>]",
        )
    })?);
    let ssa_path = PathBuf::from(cli_arg_val_checked(rest, "--ssa")?.ok_or_else(|| {
        PccElfError::new("E_USAGE", "prove-mem-btv requires --ssa <PATH>")
    })?);
    let fn_name = cli_arg_val_checked(rest, "--fn")?.ok_or_else(|| {
        PccElfError::new("E_USAGE", "prove-mem-btv requires --fn <FN_NAME>")
    })?;
    let bounded_lengths = parse_bounds_cli_arg(rest)?.unwrap_or_default();
    let max_unroll = parse_opt_usize_checked(rest, "--max-unroll")?.unwrap_or(DEFAULT_MEM_UNROLL);
    let fuel = parse_opt_usize_checked(rest, "--fuel")?.unwrap_or(DEFAULT_MEM_FUEL);
    let timeout_ms =
        parse_opt_u64_checked(rest, "--timeout-ms")?.unwrap_or(DEFAULT_MEM_LEAN_TIMEOUT_MS);
    let proof_dir = PathBuf::from(
        cli_arg_val_checked(rest, "--proof-dir")?.unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
    );
    let lean_bin = PathBuf::from(
        cli_arg_val_checked(rest, "--lean-bin")?.unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
    );
    let out_elf_path = cli_arg_val_checked(rest, "--out-elf")?.map(PathBuf::from);
    let proof_mode = match cli_arg_val_checked(rest, "--proof-mode")? {
        Some(raw) => ProofMode::parse_cli(&raw)?,
        None => ProofMode::Bounded,
    };
    let cold_verify =
        cli_has_flag(rest, "--cold-verify") || cli_has_flag(rest, "--no-olean-cache");
    let trust = parse_lean_trust_options(rest)?;
    Ok(ProveMemBtvArgs {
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
    })
}

/// Strictly parse `verify-mem-pcc` arguments using `cli_arg_val_checked` and strict checked
/// singleton numeric parsing for `--max-unroll`, `--fuel`, and `--timeout-ms` (failing closed
/// with `E_USAGE` on malformed or duplicate values, R40-P2).
pub fn parse_verify_mem_pcc_args(rest: &[String]) -> Result<VerifyMemPccArgs, PccElfError> {
    let elf_path = PathBuf::from(cli_arg_val_checked(rest, "--elf")?.ok_or_else(|| {
        PccElfError::new(
            "E_USAGE",
            "verify-mem-pcc requires --elf <PATH> --expected-ssa <PATH> --fn <FN_NAME> [--bounds <0,1,2,4>] [--max-unroll <N>] [--fuel <N>] [--timeout-ms <MS>] [--proof-dir <DIR>] [--lean-bin <PATH>]",
        )
    })?);
    let expected_ssa_path =
        PathBuf::from(cli_arg_val_checked(rest, "--expected-ssa")?.ok_or_else(|| {
            PccElfError::new(
                "E_PCC_MISSING_EXPECTED_SSA",
                "verify-mem-pcc requires non-empty --expected-ssa <PATH>",
            )
        })?);
    let fn_name = cli_arg_val_checked(rest, "--fn")?.ok_or_else(|| {
        PccElfError::new("E_USAGE", "verify-mem-pcc requires --fn <FN_NAME>")
    })?;
    let bounded_lengths = parse_bounds_cli_arg(rest)?;
    let max_unroll = parse_opt_usize_checked(rest, "--max-unroll")?;
    let fuel = parse_opt_usize_checked(rest, "--fuel")?;
    let timeout_ms =
        parse_opt_u64_checked(rest, "--timeout-ms")?.unwrap_or(DEFAULT_MEM_LEAN_TIMEOUT_MS);
    let proof_dir = PathBuf::from(
        cli_arg_val_checked(rest, "--proof-dir")?.unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
    );
    let lean_bin = PathBuf::from(
        cli_arg_val_checked(rest, "--lean-bin")?.unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
    );
    let proof_mode = match cli_arg_val_checked(rest, "--proof-mode")? {
        Some(raw) => Some(ProofMode::parse_cli(&raw)?),
        None => None,
    };
    let cold_verify =
        cli_has_flag(rest, "--cold-verify") || cli_has_flag(rest, "--no-olean-cache");
    let independent_kernel = cli_has_flag(rest, "--independent-kernel");
    let trust = parse_lean_trust_options(rest)?;
    Ok(VerifyMemPccArgs {
        elf_path,
        expected_ssa_path,
        fn_name,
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
    })
}


pub fn try_dispatch_legacy_pcc_cli(args: &[String]) -> bool {
    let sub = match args.get(1).map(String::as_str) {
        Some(s) => s,
        None => return false,
    };

    // Support `noble-pcc refinement-store <register|resolve-pinned|resolve-and-check-call> ...`
    if sub == "refinement-store" {
        let action = args.get(2).map(String::as_str).unwrap_or("");
        let mapped = match action {
            "register" | "register-refinement" => "register-refinement",
            "resolve-pinned" => "resolve-pinned",
            "resolve-and-check-call" => "resolve-and-check-call",
            "propagate-hash" => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "verified": false,
                        "code": "E_USAGE",
                        "error": "workspace-mutating `propagate-hash` is not part of trusted `noble-pcc` (read-only verification TCB); invoke untrusted `noble-lower propagate-hash` instead",
                    })
                );
                std::process::exit(2);
            }
            other => {
                println!(
                    "{}",
                    serde_json::json!({
                        "status": "error",
                        "verified": false,
                        "code": "E_USAGE",
                        "error": format!("refinement-store requires subcommand <register|resolve-pinned|resolve-and-check-call>, got `{other}`"),
                    })
                );
                std::process::exit(2);
            }
        };
        let mut forwarded = Vec::with_capacity(args.len());
        forwarded.push(args[0].clone());
        forwarded.push(mapped.to_string());
        forwarded.extend_from_slice(&args[3..]);
        return try_dispatch_legacy_pcc_cli(&forwarded);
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
            let expected_cert = match cli_arg_val_checked(rest, "--expected-cert") {
                Ok(v) => v,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            };
            let expected_exec_hash = match cli_arg_val_checked(rest, "--expected-exec-hash") {
                Ok(v) => v,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            };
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
            run_register_refinement_cli(rest);
            true
        }
        "resolve-pinned" => {
            let pargs = match parse_resolve_pinned_args(rest) {
                Ok(a) => a,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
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
            let cargs = match parse_resolve_and_check_call_args(rest) {
                Ok(a) => a,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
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
            println!(
                "{}",
                serde_json::json!({
                    "status": "error",
                    "verified": false,
                    "code": "E_USAGE",
                    "error": "workspace-mutating `propagate-hash` is not part of trusted `noble-pcc` (read-only verification TCB); invoke untrusted `noble-lower propagate-hash` instead",
                })
            );
            std::process::exit(2);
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
            let pargs = ProveElfBtvArgs {
                elf_path,
                ssa_path,
                fn_name,
                proof_dir,
                lean_bin,
                out_elf_path,
                cold_verify,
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
            let vargs = match parse_verify_elf_pcc_args(rest) {
                Ok(a) => a,
                Err(err) => {
                    let status = if err.code == "E_USAGE" {
                        "error"
                    } else {
                        "rejected"
                    };
                    println!(
                        "{}",
                        serde_json::json!({"status":status,"verified":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            };
            let fn_name = vargs.fn_name.clone();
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
            let pargs = match parse_prove_mem_btv_args(rest) {
                Ok(a) => a,
                Err(err) => {
                    let status = if err.code == "E_USAGE" {
                        "error"
                    } else {
                        "rejected"
                    };
                    println!(
                        "{}",
                        serde_json::json!({"status":status,"proved":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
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
            let vargs = match parse_verify_mem_pcc_args(rest) {
                Ok(a) => a,
                Err(err) => {
                    let status = if err.code == "E_USAGE" {
                        "error"
                    } else {
                        "rejected"
                    };
                    println!(
                        "{}",
                        serde_json::json!({"status":status,"verified":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            };
            let fn_name = vargs.fn_name.clone();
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
            let timeout_ms = match parse_opt_u64_checked(rest, "--timeout-ms") {
                Ok(Some(v)) => v,
                Ok(None) => DEFAULT_INDEPENDENT_KERNEL_TIMEOUT_MS,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","verified":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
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
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_pcc::cli::parse_verify_leaf_pcc_args;
    use noble_pcc::pcc_leaf::LeafElfTarget;

    fn to_args(slice: &[&str]) -> Vec<String> {
        slice.iter().map(|s| (*s).to_string()).collect()
    }

    #[test]
    fn r9_p2_trailing_pin_flag_without_value_rejects_with_e_usage() {
        let trailing = to_args(&[
            "--callee-store",
            "/tmp/store",
            "--expected-callee-store-blake3",
        ]);
        let err_trailing = cli_arg_val_checked(&trailing, "--expected-callee-store-blake3")
            .expect_err("trailing --expected-callee-store-blake3 MUST fail with E_USAGE");
        assert_eq!(err_trailing.code, "E_USAGE");

        let followed_by_flag = to_args(&[
            "--expected-callee-store-blake3",
            "--independent-kernel",
        ]);
        let err_flag = cli_arg_val_checked(&followed_by_flag, "--expected-callee-store-blake3")
            .expect_err("--expected-callee-store-blake3 followed by another flag MUST fail with E_USAGE");
        assert_eq!(err_flag.code, "E_USAGE");

        let trailing_olean_pin = to_args(&["--require-pinned-oleans", "--expected-olean-blake3"]);
        let err_trust = parse_lean_trust_options(&trailing_olean_pin)
            .expect_err("trailing --expected-olean-blake3 MUST fail with E_USAGE");
        assert_eq!(err_trust.code, "E_USAGE");

        let valid = to_args(&[
            "--callee-store",
            "/tmp/store",
            "--expected-callee-store-blake3",
            &"ab".repeat(32),
        ]);
        assert_eq!(
            cli_arg_val_checked(&valid, "--expected-callee-store-blake3")
                .expect("valid pin")
                .as_deref(),
            Some("ab".repeat(32).as_str())
        );

        // R10 P2: duplicate singleton flags & valid-first + malformed-second MUST fail with E_USAGE
        let dup_valid = to_args(&[
            "--expected-callee-store-blake3",
            &"ab".repeat(32),
            "--expected-callee-store-blake3",
            &"cd".repeat(32),
        ]);
        assert_eq!(
            cli_arg_val_checked(&dup_valid, "--expected-callee-store-blake3")
                .expect_err("duplicate singleton flag MUST fail with E_USAGE")
                .code,
            "E_USAGE"
        );
        let valid_then_malformed = to_args(&[
            "--expected-callee-store-blake3",
            &"ab".repeat(32),
            "--expected-callee-store-blake3",
        ]);
        assert_eq!(
            cli_arg_val_checked(&valid_then_malformed, "--expected-callee-store-blake3")
                .expect_err("valid first + malformed second occurrence MUST fail with E_USAGE")
                .code,
            "E_USAGE"
        );

        // R10 P2 + R39 P1-2: resolve-and-check-call requires `--fn-name` and fails closed with
        // E_USAGE on missing/trailing/duplicate `--fn-name`, `--expected-stmt-blake3`, or
        // `--expected-store-blake3` instead of silently turning into None!
        let base_call_missing_fn = [
            "--store",
            "/tmp/store.json",
            "--target-hash",
            &"11".repeat(32),
            "--rdi",
            "0x1000",
            "--rsi",
            "0x2000",
            "--rdx-len",
            "64",
            "--out-bytes",
            "64",
            "--rsp",
            "0x700008",
        ];
        assert_eq!(
            parse_resolve_and_check_call_args(&to_args(&base_call_missing_fn))
                .expect_err("omitting --fn-name on resolve-and-check-call MUST fail with E_USAGE")
                .code,
            "E_USAGE"
        );
        let base_call = [
            "--store",
            "/tmp/store.json",
            "--target-hash",
            &"11".repeat(32),
            "--fn-name",
            "rwkv_poly",
            "--rdi",
            "0x1000",
            "--rsi",
            "0x2000",
            "--rdx-len",
            "64",
            "--out-bytes",
            "64",
            "--rsp",
            "0x700008",
            "--stack-bytes",
            "4096",
        ];
        let parsed_call = parse_resolve_and_check_call_args(&to_args(&base_call))
            .expect("valid resolve-and-check-call args with --fn-name and --stack-bytes must parse");
        assert_eq!(parsed_call.fn_name, "rwkv_poly");
        assert_eq!(parsed_call.stack_bytes, 4096);
        assert_eq!(parsed_call.target_caps, TargetCpuCapabilities::default());
        let mut dup_fn_name: Vec<&str> = base_call.to_vec();
        dup_fn_name.extend_from_slice(&["--fn-name", "other_fn"]);
        assert_eq!(
            parse_resolve_and_check_call_args(&to_args(&dup_fn_name))
                .expect_err("duplicate --fn-name MUST fail with E_USAGE")
                .code,
            "E_USAGE"
        );
        let mut trailing_stmt: Vec<&str> = base_call.to_vec();
        trailing_stmt.push("--expected-stmt-blake3");
        assert_eq!(
            parse_resolve_and_check_call_args(&to_args(&trailing_stmt))
                .expect_err("trailing --expected-stmt-blake3 MUST fail with E_USAGE")
                .code,
            "E_USAGE"
        );
        let mut trailing_store: Vec<&str> = base_call.to_vec();
        trailing_store.push("--expected-store-blake3");
        assert_eq!(
            parse_resolve_and_check_call_args(&to_args(&trailing_store))
                .expect_err("trailing --expected-store-blake3 MUST fail with E_USAGE")
                .code,
            "E_USAGE"
        );
        let mut dup_pin: Vec<&str> = base_call.to_vec();
        dup_pin.extend_from_slice(&[
            "--expected-store-blake3",
            "aaaa",
            "--expected-store-blake3",
            "bbbb",
        ]);
        assert_eq!(
            parse_resolve_and_check_call_args(&to_args(&dup_pin))
                .expect_err("duplicate --expected-store-blake3 MUST fail with E_USAGE")
                .code,
            "E_USAGE"
        );

        // R11 P2: resolve-pinned --pin uses cli_arg_val_checked (rejects trailing & duplicate --pin)
        let base_pinned = ["--store", "/tmp/store.json", "--ref-hash", &"22".repeat(32)];
        let mut trailing_pin = base_pinned.to_vec();
        trailing_pin.push("--pin");
        assert_eq!(
            parse_resolve_pinned_args(&to_args(&trailing_pin))
                .expect_err("trailing --pin on resolve-pinned MUST fail with E_USAGE")
                .code,
            "E_USAGE"
        );
        let mut dup_resolve_pin = base_pinned.to_vec();
        dup_resolve_pin.extend_from_slice(&["--pin", "aaaa", "--pin", "bbbb"]);
        assert_eq!(
            parse_resolve_pinned_args(&to_args(&dup_resolve_pin))
                .expect_err("duplicate --pin on resolve-pinned MUST fail with E_USAGE")
                .code,
            "E_USAGE"
        );
        let mut valid_resolve_pin = base_pinned.to_vec();
        valid_resolve_pin.extend_from_slice(&["--pin", "deadbeef"]);
        let parsed_pin = parse_resolve_pinned_args(&to_args(&valid_resolve_pin))
            .expect("valid resolve-pinned --pin must parse");
        assert_eq!(parsed_pin.pin.as_deref(), Some("deadbeef"));

        // R11 P1 #3: --allow-unpinned-base-cache parses into LeanTrustOptions
        let trust_unpinned_cache =
            parse_lean_trust_options(&to_args(&["--allow-unpinned-base-cache"]))
                .expect("valid --allow-unpinned-base-cache must parse");
        assert!(trust_unpinned_cache.allow_unpinned_base_cache);

        // R13 #5: verify-leaf-pcc MUST use cli_arg_val_checked for --vaddr, --symbol, and all
        // remaining value-taking flags so a trailing valueless --vaddr alongside --symbol rejects
        // with E_USAGE instead of silently selecting symbol extraction!
        let err_trailing_vaddr = parse_verify_leaf_pcc_args(&to_args(&[
            "--leaf",
            "fnv1a_hash_u8",
            "--elf",
            "/tmp/kernel.elf",
            "--symbol",
            "fnv1a_hash_u8",
            "--vaddr",
        ]))
        .expect_err("trailing valueless --vaddr alongside --symbol MUST fail with E_USAGE");
        assert_eq!(err_trailing_vaddr.code, "E_USAGE");

        let err_vaddr_followed_by_flag = parse_verify_leaf_pcc_args(&to_args(&[
            "--leaf",
            "fnv1a_hash_u8",
            "--elf",
            "/tmp/kernel.elf",
            "--vaddr",
            "--symbol",
            "fnv1a_hash_u8",
        ]))
        .expect_err("--vaddr followed by --symbol MUST fail with E_USAGE");
        assert_eq!(err_vaddr_followed_by_flag.code, "E_USAGE");

        let err_both_modes = parse_verify_leaf_pcc_args(&to_args(&[
            "--leaf",
            "fnv1a_hash_u8",
            "--elf",
            "/tmp/kernel.elf",
            "--vaddr",
            "0x100000",
            "--symbol",
            "fnv1a_hash_u8",
        ]))
        .expect_err("both --vaddr and --symbol MUST fail with E_USAGE");
        assert_eq!(err_both_modes.code, "E_USAGE");

        let err_dup_vaddr = parse_verify_leaf_pcc_args(&to_args(&[
            "--leaf",
            "fnv1a_hash_u8",
            "--elf",
            "/tmp/kernel.elf",
            "--vaddr",
            "0x100000",
            "--vaddr",
            "0x200000",
        ]))
        .expect_err("duplicate --vaddr MUST fail with E_USAGE");
        assert_eq!(err_dup_vaddr.code, "E_USAGE");

        let err_trailing_olean = parse_verify_leaf_pcc_args(&to_args(&[
            "--leaf",
            "fnv1a_hash_u8",
            "--elf",
            "/tmp/kernel.elf",
            "--symbol",
            "fnv1a_hash_u8",
            "--olean-dir",
        ]))
        .expect_err("trailing valueless --olean-dir MUST fail with E_USAGE");
        assert_eq!(err_trailing_olean.code, "E_USAGE");

        let ok_vaddr = parse_verify_leaf_pcc_args(&to_args(&[
            "--leaf",
            "fnv1a_hash_u8",
            "--elf",
            "/tmp/kernel.elf",
            "--vaddr",
            "0x100000",
        ]))
        .expect("valid --vaddr mode must parse");
        assert_eq!(ok_vaddr.target, LeafElfTarget::Vaddr(0x100000));

        let ok_sym = parse_verify_leaf_pcc_args(&to_args(&[
            "--leaf",
            "fnv1a_hash_u8",
            "--elf",
            "/tmp/kernel.elf",
            "--symbol",
            "fnv1a_hash_u8",
        ]))
        .expect("valid --symbol mode must parse");
        assert_eq!(
            ok_sym.target,
            LeafElfTarget::Symbol("fnv1a_hash_u8".to_string())
        );
    }

    #[test]
    fn r16_p2_verify_elf_pcc_parses_cold_verify_flag() {
        let base = [
            "--elf",
            "/tmp/sum_ab.so",
            "--expected-ssa",
            "/tmp/sum_ab.nssa",
            "--fn",
            "sum_ab",
        ];

        // Default: cold_verify == false
        let parsed_default =
            parse_verify_elf_pcc_args(&to_args(&base)).expect("default verify-elf-pcc must parse");
        assert!(!parsed_default.cold_verify);
        assert_eq!(parsed_default.fn_name, "sum_ab");

        // Explicit --cold-verify -> cold_verify == true
        let mut with_cold = base.to_vec();
        with_cold.push("--cold-verify");
        let parsed_cold = parse_verify_elf_pcc_args(&to_args(&with_cold))
            .expect("--cold-verify on verify-elf-pcc must parse");
        assert!(parsed_cold.cold_verify);

        // Alias --no-olean-cache -> cold_verify == true
        let mut with_no_cache = base.to_vec();
        with_no_cache.push("--no-olean-cache");
        let parsed_no_cache = parse_verify_elf_pcc_args(&to_args(&with_no_cache))
            .expect("--no-olean-cache on verify-elf-pcc must parse");
        assert!(parsed_no_cache.cold_verify);
    }

    #[test]
    fn r34_p2_2_cli_bounds_rejects_explicit_empty_and_preserves_omitted_default() {
        let to_args = |items: &[&str]| -> Vec<String> {
            items.iter().map(|s| (*s).to_string()).collect()
        };
        assert_eq!(
            parse_bounds_cli_arg(&to_args(&["--elf", "a.elf"])).expect("omitted --bounds -> None"),
            None
        );
        assert_eq!(
            parse_bounds_cli_arg(&to_args(&["--bounds", "0,1,4"]))
                .expect("non-empty --bounds parses"),
            Some(vec![0, 1, 4])
        );
        for bad in ["", "   ", ",", " , "] {
            let err = parse_bounds_cli_arg(&to_args(&["--bounds", bad]))
                .expect_err("explicitly empty --bounds MUST fail closed");
            assert_eq!(
                err.code, "E_PCC_MEM_BOUNDED_LENGTHS_INVALID",
                "unexpected error for --bounds `{bad}`: {err:?}"
            );
        }
    }

    #[test]
    fn r41_cli_checked_numeric_parsing_explicit_stack_bytes_and_target_caps() {
        // 1. Omitted `--stack-bytes` on `resolve-and-check-call` MUST fail closed with `E_USAGE`
        //    (no silent 4096 fallback!).
        let missing_stack = to_args(&[
            "--store",
            "/tmp/store.json",
            "--target-hash",
            &"11".repeat(32),
            "--fn-name",
            "scan_sigil_u8",
            "--rdi",
            "0x1000",
            "--rsi",
            "0x2000",
            "--rdx-len",
            "64",
            "--out-bytes",
            "64",
            "--rsp",
            "0x700008",
        ]);
        assert_eq!(
            parse_resolve_and_check_call_args(&missing_stack)
                .expect_err("omitting --stack-bytes MUST fail closed with E_USAGE")
                .code,
            "E_USAGE"
        );

        // 2. Explicit `--stack-bytes` + target CPU capability flags parse cleanly (default false).
        let with_caps = to_args(&[
            "--store",
            "/tmp/store.json",
            "--target-hash",
            &"11".repeat(32),
            "--fn-name",
            "scan_sigil_u8",
            "--rdi",
            "0x1000",
            "--rsi",
            "0x2000",
            "--rdx-len",
            "64",
            "--out-bytes",
            "64",
            "--rsp",
            "0x700008",
            "--stack-bytes",
            "128",
            "--target-has-avx2-popcnt",
            "--target-has-avx512bw",
            "--target-xcr0-ymm",
            "--target-xcr0-zmm",
            "--target-xcr0-opmask",
        ]);
        let parsed = parse_resolve_and_check_call_args(&with_caps)
            .expect("valid resolve-and-check-call with explicit --stack-bytes and target caps");
        assert_eq!(parsed.stack_bytes, 128);
        assert_eq!(
            parsed.target_caps,
            TargetCpuCapabilities {
                has_avx2: true,
                has_popcnt: true,
                has_avx512bw: true,
                xcr0_ymm_enabled: true,
                xcr0_zmm_enabled: true,
                xcr0_opmask_enabled: true,
            }
        );

        // 2b. Separate `--target-has-avx2` and `--target-has-popcnt` flags set ONLY their own bit (`R41-P1-2`).
        let popcnt_only = to_args(&[
            "--store",
            "/tmp/store.json",
            "--target-hash",
            &"11".repeat(32),
            "--fn-name",
            "scan_sigil_u8",
            "--rdi",
            "0x1000",
            "--rsi",
            "0x2000",
            "--rdx-len",
            "64",
            "--out-bytes",
            "64",
            "--rsp",
            "0x700008",
            "--stack-bytes",
            "128",
            "--target-has-popcnt",
            "--target-has-avx512bw",
            "--target-xcr0-ymm",
            "--target-xcr0-zmm",
            "--target-xcr0-opmask",
        ]);
        let parsed_popcnt = parse_resolve_and_check_call_args(&popcnt_only)
            .expect("separate --target-has-popcnt + --target-has-avx512bw must parse");
        assert_eq!(
            parsed_popcnt.target_caps,
            TargetCpuCapabilities {
                has_avx2: false,
                has_popcnt: true,
                has_avx512bw: true,
                xcr0_ymm_enabled: true,
                xcr0_zmm_enabled: true,
                xcr0_opmask_enabled: true,
            }
        );

        let avx2_only = to_args(&[
            "--store",
            "/tmp/store.json",
            "--target-hash",
            &"11".repeat(32),
            "--fn-name",
            "scan_sigil_u8",
            "--rdi",
            "0x1000",
            "--rsi",
            "0x2000",
            "--rdx-len",
            "64",
            "--out-bytes",
            "64",
            "--rsp",
            "0x700008",
            "--stack-bytes",
            "128",
            "--target-has-avx2",
        ]);
        let parsed_avx2 = parse_resolve_and_check_call_args(&avx2_only)
            .expect("--target-has-avx2 alone must parse without setting has_popcnt");
        assert!(parsed_avx2.target_caps.has_avx2);
        assert!(!parsed_avx2.target_caps.has_popcnt);

        // 2c. Unified `parse_register_refinement_args` (`R41-P2-3`, `R41-P2-4`) strictly validates
        //     EVERY flag via `cli_arg_val_checked` and requires `--expected-prior-store-blake3`.
        let reg_base = [
            "--store",
            "store.json",
            "--ref",
            "ref.nssa",
            "--impl",
            "fast.nssa",
            "--fn",
            "scan_sigil_u8",
            "--expected-prior-store-blake3",
            "absent",
        ];
        let (reg_ok, reg_opts) =
            parse_register_refinement_args(&to_args(&reg_base)).expect("valid register args");
        assert_eq!(reg_ok.fn_name, "scan_sigil_u8");
        assert_eq!(
            reg_ok.expected_prior_store_blake3,
            noble_pcc::pcc_leaf::ExpectedManifestPin::Absent
        );
        assert!(!reg_opts.allow_unpinned_prover);

        // Missing `--expected-prior-store-blake3` MUST fail closed with E_USAGE.
        let reg_missing_pin = to_args(&reg_base[..8]);
        assert_eq!(
            parse_register_refinement_args(&reg_missing_pin)
                .expect_err("missing --expected-prior-store-blake3 MUST fail with E_USAGE")
                .code,
            "E_USAGE"
        );
        // Duplicate or malformed `--required-out-bytes`, `--unroll`, `--expected-prior-store-blake3` MUST fail with E_USAGE.
        for bad_extra in [
            vec!["--required-out-bytes"],
            vec!["--required-out-bytes", "8", "--required-out-bytes", "16"],
            vec!["--unroll", "not_a_u32"],
            vec!["--unroll", "4", "--unroll", "8"],
            vec!["--expected-prior-store-blake3", "absent"],
            vec!["--stmt-blake3"],
        ] {
            let mut full = reg_base.to_vec();
            full.extend_from_slice(&bad_extra);
            assert_eq!(
                parse_register_refinement_args(&to_args(&full))
                    .expect_err("malformed/duplicate register-refinement flag MUST fail with E_USAGE")
                    .code,
                "E_USAGE",
                "expected E_USAGE for register-refinement extra args {bad_extra:?}"
            );
        }

        // 3. Malformed or duplicate `--max-unroll` / `--fuel` MUST fail closed with `E_USAGE`
        //    on BOTH `prove-mem-btv` AND `verify-mem-pcc`!
        let prove_base = [
            "--elf", "a.so", "--ssa", "a.nssa", "--fn", "scan_sigil_u8",
        ];
        for bad_args in [
            vec!["--max-unroll", "abc"],
            vec!["--max-unroll", "4", "--max-unroll", "8"],
            vec!["--fuel", "xyz"],
            vec!["--fuel", "100", "--fuel", "200"],
            vec!["--timeout-ms", "notanint"],
        ] {
            let mut full = prove_base.to_vec();
            full.extend_from_slice(&bad_args);
            assert_eq!(
                parse_prove_mem_btv_args(&to_args(&full))
                    .expect_err("malformed/duplicate prove-mem-btv numeric flag MUST fail with E_USAGE")
                    .code,
                "E_USAGE",
                "expected E_USAGE for prove-mem-btv args {bad_args:?}"
            );
        }

        let verify_base = [
            "--elf",
            "a.so",
            "--expected-ssa",
            "a.nssa",
            "--fn",
            "scan_sigil_u8",
        ];
        for bad_args in [
            vec!["--max-unroll", "abc"],
            vec!["--max-unroll", "4", "--max-unroll", "8"],
            vec!["--fuel", "xyz"],
            vec!["--fuel", "100", "--fuel", "200"],
            vec!["--timeout-ms", "notanint"],
        ] {
            let mut full = verify_base.to_vec();
            full.extend_from_slice(&bad_args);
            assert_eq!(
                parse_verify_mem_pcc_args(&to_args(&full))
                    .expect_err("malformed/duplicate verify-mem-pcc numeric flag MUST fail with E_USAGE")
                    .code,
                "E_USAGE",
                "expected E_USAGE for verify-mem-pcc args {bad_args:?}"
            );
        }

        let mut verify_ok = verify_base.to_vec();
        verify_ok.extend_from_slice(&["--max-unroll", "8", "--fuel", "5000"]);
        let parsed_verify = parse_verify_mem_pcc_args(&to_args(&verify_ok))
            .expect("valid verify-mem-pcc numeric flags must parse");
        assert_eq!(parsed_verify.max_unroll, Some(8));
        assert_eq!(parsed_verify.fuel, Some(5000));
    }
}
