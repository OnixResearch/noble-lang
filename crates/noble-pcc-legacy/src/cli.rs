//! Legacy CLI argument parsers and subcommand dispatcher extracted out of core `noble-pcc`.
//!
//! Handles pre-StoreWorld scalar/mem BTV, Alive2 refinement store, FFI ELF cert verification,
//! and standalone `verify-nanoda-export`.

use std::path::PathBuf;

use noble_ssa::ir::X86_64_TRIPLE;

use noble_pcc::cli::{
    check_flag_allowlist, cli_arg_val_checked, cli_arg_vals, cli_has_flag,
    parse_lean_trust_options, parse_opt_u64_checked,
};

pub fn cli_arg_val(args: &[String], flag: &str) -> Option<String> {
    args.windows(2).find(|w| w[0] == flag).map(|w| w[1].clone())
}

pub fn parse_verify_release_profile_args(
    rest: &[String],
) -> Result<crate::r5_release_profile::VerifyReleaseProfileArgs, PccElfError> {
    use crate::r5_release_profile::{
        ReleaseProfile, VerifyReleaseProfileArgs, E_PROFILE_MISSING_CANDIDATE_SSA,
    };
    const VALUE_FLAGS: &[&str] = &[
        "--profile", "--elf", "--ssa", "--candidate-nvme-ssa", "--proof-dir", "--lean-bin", "--olean-dir",
        "--timeout-ms", "--generation", "--expected-lean-sha256", "--expected-libleanshared-sha256",
        "--expected-source-closure", "--expected-olean-blake3",
    ];
    const BOOL_FLAGS: &[&str] = &[
        "--require-live-replay", "--allow-unpinned-lean", "--allow-unpinned-semantics",
        "--require-pinned-oleans", "--allow-unpinned-base-cache",
    ];
    check_flag_allowlist(rest, "verify-release-profile", VALUE_FLAGS, BOOL_FLAGS, "E_USAGE")?;
    let profile_raw = cli_arg_val_checked(rest, "--profile")?.ok_or_else(|| {
        PccElfError::new(
            "E_USAGE",
            "verify-release-profile requires --profile <r5-hw-nvme-connected|r5-hw-full|r5-hw-composed-authorized-nvme|r5-hw-authorized-nvme-submit> --elf <PATH> [--require-live-replay] [--ssa <PATH>] [--candidate-nvme-ssa <PATH>] [--proof-dir <DIR>] [--lean-bin <PATH>] [--olean-dir <DIR>] [--timeout-ms <MS>] [--generation <U64>]",
        )
    })?;
    let profile = ReleaseProfile::parse_cli(&profile_raw)?;
    let elf_path = PathBuf::from(
        cli_arg_val_checked(rest, "--elf")?
            .ok_or_else(|| PccElfError::new("E_USAGE", "verify-release-profile requires --elf <PATH>"))?,
    );
    let candidate_nvme_ssa_path = cli_arg_val_checked(rest, "--candidate-nvme-ssa")?.map(PathBuf::from);
    if profile == ReleaseProfile::R5HwAuthorizedNvmeSubmit && candidate_nvme_ssa_path.is_none() {
        return Err(PccElfError::new(
            E_PROFILE_MISSING_CANDIDATE_SSA,
            "verify-release-profile --profile r5-hw-authorized-nvme-submit requires --candidate-nvme-ssa <PATH>",
        ));
    }
    if profile != ReleaseProfile::R5HwAuthorizedNvmeSubmit && candidate_nvme_ssa_path.is_some() {
        return Err(PccElfError::new(
            "E_USAGE",
            format!(
                "verify-release-profile: --candidate-nvme-ssa is only valid with --profile r5-hw-authorized-nvme-submit (got --profile {})",
                profile.as_str()
            ),
        ));
    }
    Ok(VerifyReleaseProfileArgs {
        profile,
        elf_path,
        require_live_replay: cli_has_flag(rest, "--require-live-replay"),
        ssa_path: cli_arg_val_checked(rest, "--ssa")?.map(PathBuf::from),
        candidate_nvme_ssa_path,
        proof_dir: PathBuf::from(
            cli_arg_val_checked(rest, "--proof-dir")?.unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
        ),
        lean_bin: PathBuf::from(
            cli_arg_val_checked(rest, "--lean-bin")?.unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
        ),
        olean_dir: cli_arg_val_checked(rest, "--olean-dir")?.map(PathBuf::from),
        timeout_ms: parse_opt_u64_checked(rest, "--timeout-ms")?
            .unwrap_or(crate::pcc_store_world::DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS),
        generation: parse_opt_u64_checked(rest, "--generation")?.unwrap_or(0),
        trust: parse_lean_trust_options(rest)?,
    })
}
use crate::pcc_report::{
    run_check_coverage_gate_with_options, run_coverage_report, CoverageGateOptions,
    CoverageReportArgs, StoreWorldCoveragePolicy,
};
use crate::pcc_leaf::parse_expected_manifest_pin;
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
    parse_proof_scope_cli, parse_u64_dec_or_hex, resolve_and_check_call,
    run_register_refinement_with_options, run_resolve_pinned, RegisterRefinementArgs,
    RegisterRefinementOptions, ResolveAndCheckCallArgs, ResolvePinnedArgs, TargetCpuCapabilities,
    DEFAULT_TARGET_CPU,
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
            Some(parse_proof_scope_cli(&raw).map_err(|e| PccElfError::new(e.code, e.message))?)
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
/// Strictly parse `verify-leaf-pcc` arguments.
pub fn parse_verify_leaf_pcc_args(
    rest: &[String],
) -> Result<crate::pcc_leaf::VerifyLeafPccArgs, PccElfError> {
    let leaf = crate::pcc_leaf::LeafKernel::parse_cli(
        &cli_arg_val_checked(rest, "--leaf")?.ok_or_else(|| {
            PccElfError::new(
                "E_USAGE",
                "verify-leaf-pcc requires --leaf <...> --elf <PATH> (--vaddr <HEX_OR_DEC> | --symbol <SYM>)",
            )
        })?,
    )?;
    let elf_path = PathBuf::from(cli_arg_val_checked(rest, "--elf")?.ok_or_else(|| {
        PccElfError::new("E_USAGE", "verify-leaf-pcc requires --elf <PATH>")
    })?);
    let vaddr_arg = cli_arg_val_checked(rest, "--vaddr")?;
    let sym_arg = cli_arg_val_checked(rest, "--symbol")?;
    let target = match (vaddr_arg, sym_arg) {
        (Some(raw_v), None) => {
            crate::pcc_leaf::LeafElfTarget::Vaddr(crate::pcc_leaf::parse_vaddr_dec_or_hex(&raw_v)?)
        }
        (None, Some(sym)) => crate::pcc_leaf::LeafElfTarget::Symbol(sym),
        (Some(_), Some(_)) => {
            return Err(PccElfError::new(
                "E_USAGE",
                "verify-leaf-pcc accepts either --vaddr or --symbol, not both",
            ));
        }
        (None, None) => {
            return Err(PccElfError::new(
                "E_USAGE",
                "verify-leaf-pcc requires either --vaddr <HEX_OR_DEC> or --symbol <SYM>",
            ));
        }
    };
    let proof_dir = PathBuf::from(
        cli_arg_val_checked(rest, "--proof-dir")?.unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
    );
    let lean_bin = PathBuf::from(
        cli_arg_val_checked(rest, "--lean-bin")?.unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
    );
    let olean_dir = cli_arg_val_checked(rest, "--olean-dir")?.map(PathBuf::from);
    let out_path = cli_arg_val_checked(rest, "--out")?.map(PathBuf::from);
    let write_leaf_manifest =
        cli_arg_val_checked(rest, "--write-leaf-manifest")?.map(PathBuf::from);
    let expected_leaf_manifest_blake3 =
        cli_arg_val_checked(rest, "--expected-leaf-manifest-blake3")?;
    let _ = crate::pcc_leaf::validate_leaf_manifest_write_gate(
        write_leaf_manifest.as_deref(),
        expected_leaf_manifest_blake3.as_deref(),
    )?;
    let independent_kernel = cli_has_flag(rest, "--independent-kernel");
    let timeout_ms = match cli_arg_val_checked(rest, "--timeout-ms")? {
        Some(raw) => raw.parse::<u64>().map_err(|_| {
            PccElfError::new(
                "E_USAGE",
                format!("verify-leaf-pcc --timeout-ms requires an unsigned integer, got `{raw}`"),
            )
        })?,
        None => crate::pcc_leaf::DEFAULT_LEAF_LEAN_TIMEOUT_MS,
    };
    let trust = parse_lean_trust_options(rest)?;
    Ok(crate::pcc_leaf::VerifyLeafPccArgs {
        leaf,
        elf_path,
        target,
        proof_dir,
        lean_bin,
        olean_dir,
        out_path,
        write_leaf_manifest,
        expected_leaf_manifest_blake3,
        independent_kernel,
        timeout_ms,
        trust,
    })
}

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


fn legacy_req_cli_arg(rest: &[String], flag: &str, usage: &str) -> Result<String, PccElfError> {
    cli_arg_val_checked(rest, flag)?.ok_or_else(|| PccElfError::new("E_USAGE", usage))
}

fn parse_paired_store_pin(
    rest: &[String],
    path_flag: &str,
    hash_flag: &str,
) -> Result<(Option<PathBuf>, Option<String>), PccElfError> {
    let path = cli_arg_val_checked(rest, path_flag)?.map(PathBuf::from);
    let hash = cli_arg_val_checked(rest, hash_flag)?;
    if path.is_some() != hash.is_some() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_STORE",
            format!("coverage-report requires {path_flag} and {hash_flag} to be supplied together"),
        ));
    }
    Ok((path, hash))
}


/// Parse `noble-pcc coverage-report` CLI flags into a validated `CoverageReportArgs`.
pub fn parse_coverage_report_args(rest: &[String]) -> Result<CoverageReportArgs, PccElfError> {
    let elf_path = PathBuf::from(legacy_req_cli_arg(
        rest,
        "--elf",
        "coverage-report requires --elf <PATH.elf> [--receipt <RECEIPT.json>]... [--out <REPORT.json>] [--require-independent-kernel] [--require-extraction-policy <strict-match-elf|static-pvh|dynamic-symbol>] [--callee-store <PATH> --expected-callee-store-blake3 <64-HEX>] [--store-world-callee-store <PATH> --expected-store-world-callee-store-blake3 <64-HEX>] [--builtin-sw-manifest <PATH> --expected-builtin-sw-manifest-blake3 <64-HEX>] [--mem-manifest <PATH> --expected-mem-manifest-blake3 <64-HEX>] [--scalar-manifest <PATH> --expected-scalar-manifest-blake3 <64-HEX>] [--leaf-manifest <PATH> --expected-leaf-manifest-blake3 <64-HEX>]",
    )?);
    let receipt_paths = cli_arg_vals(rest, "--receipt")
        .map(|v| v.into_iter().map(PathBuf::from).collect())
        .map_err(|msg| PccElfError::new("E_USAGE", msg))?;
    let out_path = cli_arg_val_checked(rest, "--out")?.map(PathBuf::from);
    let require_independent_kernel = cli_has_flag(rest, "--require-independent-kernel");
    let extraction_policy = match cli_arg_val_checked(rest, "--require-extraction-policy")? {
        Some(raw) => StoreWorldCoveragePolicy::parse_cli(&raw)?,
        None => StoreWorldCoveragePolicy::StrictMatchElf,
    };
    let (callee_store, expected_callee_store_blake3) =
        parse_paired_store_pin(rest, "--callee-store", "--expected-callee-store-blake3")?;
    let (store_world_callee_store, expected_store_world_callee_store_blake3) =
        parse_paired_store_pin(
            rest,
            "--store-world-callee-store",
            "--expected-store-world-callee-store-blake3",
        )?;
    let (builtin_sw_manifest, expected_builtin_sw_manifest_blake3) = parse_paired_store_pin(
        rest,
        "--builtin-sw-manifest",
        "--expected-builtin-sw-manifest-blake3",
    )?;
    let (mem_manifest, expected_mem_manifest_blake3) =
        parse_paired_store_pin(rest, "--mem-manifest", "--expected-mem-manifest-blake3")?;
    let (scalar_manifest, expected_scalar_manifest_blake3) =
        parse_paired_store_pin(rest, "--scalar-manifest", "--expected-scalar-manifest-blake3")?;
    let (leaf_manifest, expected_leaf_manifest_blake3) =
        parse_paired_store_pin(rest, "--leaf-manifest", "--expected-leaf-manifest-blake3")?;

    Ok(CoverageReportArgs {
        elf_path,
        receipt_paths,
        out_path,
        require_independent_kernel,
        extraction_policy,
        callee_store,
        expected_callee_store_blake3,
        store_world_callee_store,
        expected_store_world_callee_store_blake3,
        builtin_sw_manifest,
        expected_builtin_sw_manifest_blake3,
        mem_manifest,
        expected_mem_manifest_blake3,
        scalar_manifest,
        expected_scalar_manifest_blake3,
        leaf_manifest,
        expected_leaf_manifest_blake3,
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
        "list-contracts" => {
            println!(
                "{}",
                serde_json::to_string_pretty(&crate::pcc_linked::list_contracts_json())
                    .unwrap_or_default()
            );
            true
        }
        "verify-linked-pcc" => {
            let ssa_path = match (
                cli_arg_val_checked(rest, "--ssa").unwrap_or_else(|err| {
                    println!("{}", serde_json::json!({"status":"error","verified":false,"error_code":err.code,"error":err.message}));
                    std::process::exit(2);
                }),
                cli_arg_val_checked(rest, "--nssa").unwrap_or_else(|err| {
                    println!("{}", serde_json::json!({"status":"error","verified":false,"error_code":err.code,"error":err.message}));
                    std::process::exit(2);
                }),
            ) {
                (Some(_), Some(_)) => {
                    println!("{}", serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-linked-pcc: --ssa and --nssa are mutually exclusive"}));
                    std::process::exit(2);
                }
                (Some(p), None) | (None, Some(p)) => PathBuf::from(p),
                (None, None) => {
                    println!("{}", serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-linked-pcc requires --ssa <FILE.nssa> --elf <LINKED.so> --witness <WITNESS.json>"}));
                    std::process::exit(2);
                }
            };
            let elf_path = PathBuf::from(cli_arg_val_checked(rest, "--elf").ok().flatten().unwrap_or_else(|| {
                println!("{}", serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-linked-pcc requires --elf <LINKED.so>"}));
                std::process::exit(2);
            }));
            let witness_path = PathBuf::from(cli_arg_val_checked(rest, "--witness").ok().flatten().unwrap_or_else(|| {
                println!("{}", serde_json::json!({"status":"error","verified":false,"error_code":"E_USAGE","error":"verify-linked-pcc requires --witness <WITNESS.json>"}));
                std::process::exit(2);
            }));
            let target_profile = match cli_arg_val_checked(rest, "--target-profile").ok().flatten() {
                Some(s) => noble_ssa::nssa_call_ir::TargetIsaProfile::parse_cli(&s).unwrap_or_else(|err| {
                    println!("{}", serde_json::json!({"status":"rejected","verified":false,"error_code":err.code,"error":err.message}));
                    std::process::exit(2);
                }),
                None => noble_ssa::nssa_call_ir::TargetIsaProfile::X86_64Avx512,
            };
            let timeout_ms = match cli_arg_val_checked(rest, "--timeout-ms").ok().flatten() {
                Some(raw) => raw.parse::<u64>().unwrap_or(crate::pcc_linked::DEFAULT_LINKED_LEAN_TIMEOUT_MS),
                None => crate::pcc_linked::DEFAULT_LINKED_LEAN_TIMEOUT_MS,
            };
            let trust = parse_lean_trust_options(rest).unwrap_or_else(|err| {
                println!("{}", serde_json::json!({"status":"error","verified":false,"error_code":err.code,"error":err.message}));
                std::process::exit(2);
            });
            let largs = crate::pcc_linked::VerifyLinkedPccArgs {
                ssa_path,
                elf_path,
                witness_path,
                elf_symbol: cli_arg_val_checked(rest, "--elf-symbol").ok().flatten(),
                proof_dir: PathBuf::from(cli_arg_val_checked(rest, "--proof-dir").ok().flatten().unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string())),
                lean_bin: PathBuf::from(cli_arg_val_checked(rest, "--lean-bin").ok().flatten().unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string())),
                olean_dir: cli_arg_val_checked(rest, "--olean-dir").ok().flatten().map(PathBuf::from),
                callee_store: cli_arg_val_checked(rest, "--callee-store").ok().flatten().map(PathBuf::from),
                expected_callee_store_blake3: cli_arg_val_checked(rest, "--expected-callee-store-blake3").ok().flatten(),
                require_pinned_store: cli_has_flag(rest, "--require-pinned-store"),
                allow_unpinned_callee_store: cli_has_flag(rest, "--allow-unpinned-callee-store"),
                register_store: cli_arg_val_checked(rest, "--register-store").ok().flatten().map(PathBuf::from),
                expected_dest_store_blake3: cli_arg_val_checked(rest, "--expected-dest-store-blake3").ok().flatten(),
                independent_kernel: cli_has_flag(rest, "--independent-kernel"),
                timeout_ms,
                trust,
            };
            match crate::pcc_linked::run_verify_linked_pcc_with_profile(&largs, target_profile) {
                Ok(receipt) => {
                    let mut val = serde_json::to_value(&receipt).unwrap_or_default();
                    if let Some(obj) = val.as_object_mut() {
                        obj.insert("target_profile".to_string(), serde_json::Value::String(target_profile.as_str().to_string()));
                        obj.insert("binding_model".to_string(), serde_json::Value::String("verified-late-binding".to_string()));
                    }
                    println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default());
                }
                Err(err) => {
                    println!("{}", serde_json::to_string_pretty(&serde_json::json!({"status":"rejected","verified":false,"error_code":err.code,"error":err.message,"lean_ms":err.lean_ms.unwrap_or(0),"axioms":err.axioms,"lean_output":err.lean_output})).unwrap_or_default());
                    std::process::exit(1);
                }
            }
            true
        }
        "certify-sw-base" => {
            let cargs = match parse_certify_sw_base_args(rest) {
                Ok(a) => a,
                Err(err) => {
                    let st = if err.code == "E_USAGE" { "error" } else { "rejected" };
                    println!("{}", serde_json::json!({"status":st,"certified":false,"error_code":err.code,"error":err.message}));
                    std::process::exit(2);
                }
            };
            match crate::pcc_store_world_cli::run_certify_sw_base(&cargs) {
                Ok(cert) => println!("{}", serde_json::to_string_pretty(&cert).unwrap_or_default()),
                Err(err) => {
                    println!("{}", serde_json::to_string_pretty(&serde_json::json!({"status":"rejected","certified":false,"error_code":err.code,"error":err.message,"lean_ms":err.lean_ms.unwrap_or(0),"axioms":err.axioms,"lean_output":err.lean_output})).unwrap_or_default());
                    std::process::exit(1);
                }
            }
            true
        }
        "verify-store-world-pcc" => {
            dispatch_verify_store_world_pcc(rest);
            true
        }
        "verify-store-world-regalloc-pcc" => {
            dispatch_verify_store_world_regalloc_pcc(rest);
            true
        }
        "verify-leaf-pcc" => {
            let largs = match parse_verify_leaf_pcc_args(rest) {
                Ok(a) => a,
                Err(err) => {
                    let status = if err.code == "E_USAGE" { "error" } else { "rejected" };
                    println!(
                        "{}",
                        serde_json::json!({"status":status,"verified":false,"error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            };
            match crate::pcc_leaf::run_verify_leaf_pcc(&largs) {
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
                        serde_json::to_string_pretty(&noble_ssa::pcc_ssa::pcc_elf_error_to_verify_json(
                            &fail.error,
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
                        serde_json::to_string_pretty(&noble_ssa::pcc_ssa::pcc_elf_error_to_verify_json(
                            &fail.error,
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
        "coverage-report" => {
            let cargs = match parse_coverage_report_args(rest) {
                Ok(a) => a,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({"status":"error","error_code":err.code,"error":err.message})
                    );
                    std::process::exit(2);
                }
            };
            match run_coverage_report(&cargs) {
                Ok(report) => println!("{}", serde_json::to_string_pretty(&report).unwrap_or_default()),
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&serde_json::json!({"status":"rejected","error_code":err.code,"error":err.message})).unwrap_or_default()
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
                    println!("{}", serde_json::json!({"status":"error","passed":false,"error_code":"E_USAGE","error":"check-coverage-gate requires --current <REPORT.json> --baseline <BASELINE.json>"}));
                    std::process::exit(2);
                }
            };
            let baseline_path = match cli_arg_val(rest, "--baseline") {
                Some(p) if !p.trim().is_empty() && !p.starts_with("--") => PathBuf::from(p),
                _ => {
                    println!("{}", serde_json::json!({"status":"error","passed":false,"error_code":"E_USAGE","error":"check-coverage-gate requires --baseline <BASELINE.json>"}));
                    std::process::exit(2);
                }
            };
            let require_verified_slots = match parse_opt_usize_checked(rest, "--require-verified-slots") {
                Ok(v) => v,
                Err(err) => {
                    println!("{}", serde_json::json!({"status":"error","passed":false,"error_code":err.code,"error":err.message}));
                    std::process::exit(2);
                }
            };
            let min_verified_exec_bytes = match parse_opt_u64_checked(rest, "--min-verified-exec-bytes") {
                Ok(v) => v,
                Err(err) => {
                    println!("{}", serde_json::json!({"status":"error","passed":false,"error_code":err.code,"error":err.message}));
                    std::process::exit(2);
                }
            };
            let gate_opts = CoverageGateOptions {
                require_verified_slots,
                min_verified_exec_bytes,
                require_provenance: cli_has_flag(rest, "--require-provenance"),
            };
            match run_check_coverage_gate_with_options(&current_path, &baseline_path, &gate_opts) {
                Ok(report) => println!("{}", serde_json::to_string_pretty(&report).unwrap_or_default()),
                Err(fail) => {
                    if let Some(ref gate_report) = fail.report {
                        println!("{}", serde_json::to_string_pretty(gate_report).unwrap_or_default());
                        std::process::exit(1);
                    }
                    println!("{}", serde_json::to_string_pretty(&serde_json::json!({"status":"rejected","passed":false,"error_code":fail.error.code,"error":fail.error.message})).unwrap_or_default());
                    std::process::exit(1);
                }
            }
            true
        }
        _ => false,
    }
}


// === Extracted in Phase 3 TCB slimming ===
pub fn parse_opt_usize_checked(args: &[String], flag: &str) -> Result<Option<usize>, PccElfError> {
    match cli_arg_val_checked(args, flag)? {
        Some(raw) => raw.trim().parse::<usize>().map(Some).map_err(|_| {
            PccElfError::new(
                "E_USAGE",
                format!("invalid {flag} `{raw}` (expected non-negative usize)"),
            )
        }),
        None => Ok(None),
    }
}

pub fn parse_opt_u32_checked(args: &[String], flag: &str) -> Result<Option<u32>, PccElfError> {
    match cli_arg_val_checked(args, flag)? {
        Some(raw) => raw.trim().parse::<u32>().map(Some).map_err(|_| {
            PccElfError::new(
                "E_USAGE",
                format!("invalid {flag} `{raw}` (expected non-negative u32)"),
            )
        }),
        None => Ok(None),
    }
}

/// Strictly parse `certify-sw-base` arguments (`--cache-dir <DIR>` required).
pub fn parse_certify_sw_base_args(
    rest: &[String],
) -> Result<crate::pcc_store_world_cli::CertifySwBaseArgs, PccElfError> {
    let cache_dir = PathBuf::from(cli_arg_val_checked(rest, "--cache-dir")?.ok_or_else(|| {
        PccElfError::new(
            "E_USAGE",
            "certify-sw-base requires --cache-dir <DIR> [--proof-dir <DIR>] [--lean-bin <PATH>] [--timeout-ms <MS>]",
        )
    })?);
    let proof_dir = PathBuf::from(
        cli_arg_val_checked(rest, "--proof-dir")?.unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
    );
    let lean_bin = PathBuf::from(
        cli_arg_val_checked(rest, "--lean-bin")?.unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
    );
    let timeout_ms = parse_opt_u64_checked(rest, "--timeout-ms")?
        .unwrap_or(crate::pcc_store_world::DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS);
    let trust = parse_lean_trust_options(rest)?;
    Ok(crate::pcc_store_world_cli::CertifySwBaseArgs {
        cache_dir,
        proof_dir,
        lean_bin,
        timeout_ms,
        trust,
    })
}

/// Strictly parse paired `--write-builtin-manifest <PATH>` and
/// `--expected-builtin-sw-manifest-blake3 <HEX|absent>` flags for `verify-store-world-pcc`.
pub fn parse_builtin_sw_manifest_write_flags(
    rest: &[String],
) -> Result<(Option<PathBuf>, Option<String>), PccElfError> {
    let write_builtin_manifest =
        cli_arg_val_checked(rest, "--write-builtin-manifest")?.map(PathBuf::from);
    let expected_builtin_sw_manifest_blake3 =
        cli_arg_val_checked(rest, "--expected-builtin-sw-manifest-blake3")?;
    let _ = crate::pcc_store_world_cli::validate_builtin_sw_manifest_write_gate(
        write_builtin_manifest.as_deref(),
        expected_builtin_sw_manifest_blake3.as_deref(),
    )?;
    Ok((write_builtin_manifest, expected_builtin_sw_manifest_blake3))
}

fn parse_store_world_ssa_arg(rest: &[String]) -> Result<Option<PathBuf>, PccElfError> {
    let ssa = cli_arg_val_checked(rest, "--ssa")?;
    let nssa = cli_arg_val_checked(rest, "--nssa")?;
    match (ssa, nssa) {
        (Some(_), Some(_)) => Err(PccElfError::new(
            "E_USAGE",
            "verify-store-world-pcc: --ssa and --nssa are mutually exclusive",
        )),
        (Some(p), None) | (None, Some(p)) => Ok(Some(PathBuf::from(p))),
        (None, None) => Ok(None),
    }
}

fn exit_sw_json_err(status: &str, code: &str, msg: &str, exit_code: i32) -> ! {
    println!(
        "{}",
        serde_json::json!({"status":status,"verified":false,"error_code":code,"error":msg})
    );
    std::process::exit(exit_code);
}

fn dispatch_verify_store_world_pcc(rest: &[String]) {
    let ssa_path = parse_store_world_ssa_arg(rest)
        .unwrap_or_else(|err| exit_sw_json_err("error", &err.code, &err.message, 2));
    let program_raw = cli_arg_val_checked(rest, "--program")
        .unwrap_or_else(|err| exit_sw_json_err("error", &err.code, &err.message, 2));
    if ssa_path.is_some() == program_raw.is_some() {
        exit_sw_json_err(
            "error",
            "E_USAGE",
            "verify-store-world-pcc requires exactly one of --ssa <FILE.nssa> or --program <wire_echo_be|kv_wire_tx>, plus --elf <LINKED.so> --witness <WITNESS.json>",
            2,
        );
    }
    let spec = if let Some(sp) = ssa_path {
        crate::pcc_store_world_cli::StoreWorldVerifySpec::SsaFile(sp)
    } else {
        crate::pcc_store_world::StoreWorldProgram::parse_cli(
            program_raw.as_deref().unwrap_or(""),
        )
        .map(crate::pcc_store_world_cli::StoreWorldVerifySpec::Builtin)
        .unwrap_or_else(|err| exit_sw_json_err("rejected", &err.code, &err.message, 2))
    };
    let checked = |flag: &str| {
        cli_arg_val_checked(rest, flag)
            .unwrap_or_else(|err| exit_sw_json_err("error", &err.code, &err.message, 2))
    };
    let elf_path = PathBuf::from(checked("--elf").unwrap_or_else(|| {
        exit_sw_json_err("error", "E_USAGE", "verify-store-world-pcc requires --elf <LINKED.so>", 2)
    }));
    let witness_path = PathBuf::from(checked("--witness").unwrap_or_else(|| {
        exit_sw_json_err(
            "error",
            "E_USAGE",
            "verify-store-world-pcc requires --witness <WITNESS.json>",
            2,
        )
    }));
    let elf_symbol = checked("--elf-symbol");
    let vaddr = checked("--vaddr").map(|raw| {
        crate::pcc_leaf_core::parse_vaddr_dec_or_hex(&raw)
            .unwrap_or_else(|err| exit_sw_json_err("error", &err.code, &err.message, 2))
    });
    if elf_symbol.is_some() && vaddr.is_some() {
        exit_sw_json_err(
            "error",
            "E_USAGE",
            "verify-store-world-pcc: --elf-symbol and --vaddr are mutually exclusive",
            2,
        );
    }
    let (write_builtin_manifest, expected_builtin_sw_manifest_blake3) =
        parse_builtin_sw_manifest_write_flags(rest)
            .unwrap_or_else(|err| exit_sw_json_err("rejected", &err.code, &err.message, 2));
    let timeout_ms = parse_opt_u64_checked(rest, "--timeout-ms")
        .unwrap_or_else(|err| exit_sw_json_err("error", &err.code, &err.message, 2))
        .unwrap_or(crate::pcc_store_world_cli::DEFAULT_STORE_WORLD_LEAN_TIMEOUT_MS);
    let trust = parse_lean_trust_options(rest)
        .unwrap_or_else(|err| exit_sw_json_err("error", &err.code, &err.message, 2));
    let sw_args = crate::pcc_store_world_cli::VerifyStoreWorldPccArgs {
        spec,
        elf_path,
        witness_path,
        elf_symbol,
        vaddr,
        proof_dir: PathBuf::from(
            checked("--proof-dir").unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
        ),
        lean_bin: PathBuf::from(
            checked("--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
        ),
        olean_dir: checked("--olean-dir").map(PathBuf::from),
        certified_base_cache: checked("--certified-base-cache").map(PathBuf::from),
        callee_store: checked("--callee-store").map(PathBuf::from),
        expected_callee_store_blake3: checked("--expected-callee-store-blake3"),
        require_pinned_store: cli_has_flag(rest, "--require-pinned-store"),
        allow_unpinned_callee_store: cli_has_flag(rest, "--allow-unpinned-callee-store"),
        register_store: checked("--register-store").map(PathBuf::from),
        expected_dest_store_blake3: checked("--expected-dest-store-blake3"),
        write_builtin_manifest,
        expected_builtin_sw_manifest_blake3,
        independent_kernel: cli_has_flag(rest, "--independent-kernel"),
        timeout_ms,
        trust,
    };
    match crate::pcc_store_world_cli::run_verify_store_world_pcc_with_registration(&sw_args) {
        Ok((receipt, registered)) => {
            let mut val = serde_json::to_value(&receipt).unwrap_or_default();
            if let (Some(obj), Some(reg)) = (val.as_object_mut(), registered) {
                obj.insert("registered_callee_module".to_string(), serde_json::Value::String(reg.lean_module));
                obj.insert("registered_callee_olean_blake3".to_string(), serde_json::Value::String(reg.olean_blake3));
                obj.insert("registered_callee_contract_digest".to_string(), serde_json::Value::String(reg.contract_digest));
                obj.insert("store_index_blake3".to_string(), serde_json::Value::String(reg.store_index_blake3));
            }
            if let (Some(obj), Some(ref b3)) = (val.as_object_mut(), &receipt.builtin_manifest_blake3) {
                obj.insert("builtin_manifest_blake3".to_string(), serde_json::Value::String(b3.clone()));
            }
            println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default());
        }
        Err(err) => {
            println!("{}", serde_json::to_string_pretty(&serde_json::json!({"status":"rejected","verified":false,"error_code":err.code,"error":err.message,"lean_ms":err.lean_ms.unwrap_or(0),"axioms":err.axioms,"lean_output":err.lean_output})).unwrap_or_default());
            std::process::exit(1);
        }
    }
}

fn dispatch_verify_store_world_regalloc_pcc(rest: &[String]) {
    let ssa_path = match parse_store_world_ssa_arg(rest) {
        Ok(Some(p)) => p,
        Ok(None) => exit_sw_json_err(
            "error",
            "E_USAGE",
            "verify-store-world-regalloc-pcc requires --ssa <FILE.nssa> --elf <FILE.elf> --alloc-map <FILE.json>",
            2,
        ),
        Err(err) => exit_sw_json_err("error", &err.code, &err.message, 2),
    };
    let checked = |flag: &str| {
        cli_arg_val_checked(rest, flag)
            .unwrap_or_else(|err| exit_sw_json_err("error", &err.code, &err.message, 2))
    };
    let timeout_ms = parse_opt_u64_checked(rest, "--timeout-ms")
        .unwrap_or_else(|err| exit_sw_json_err("error", &err.code, &err.message, 2))
        .unwrap_or(crate::pcc_regalloc_cli::DEFAULT_REGALLOC_LEAN_TIMEOUT_MS);
    let trust = parse_lean_trust_options(rest)
        .unwrap_or_else(|err| exit_sw_json_err("error", &err.code, &err.message, 2));
    let rargs = crate::pcc_regalloc_cli::VerifyStoreWorldRegallocPccArgs {
        ssa_path,
        elf_path: PathBuf::from(checked("--elf").unwrap_or_else(|| {
            exit_sw_json_err("error", "E_USAGE", "verify-store-world-regalloc-pcc requires --elf <FILE.elf>", 2)
        })),
        alloc_map_path: PathBuf::from(checked("--alloc-map").unwrap_or_else(|| {
            exit_sw_json_err("error", "E_USAGE", "verify-store-world-regalloc-pcc requires --alloc-map <FILE.json>", 2)
        })),
        out_lean: checked("--out-lean").map(PathBuf::from),
        elf_symbol: checked("--elf-symbol"),
        callee_store: checked("--callee-store").map(PathBuf::from),
        expected_callee_store_blake3: checked("--expected-callee-store-blake3"),
        require_pinned_store: cli_has_flag(rest, "--require-pinned-store"),
        proof_dir: PathBuf::from(
            checked("--proof-dir").unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
        ),
        lean_bin: PathBuf::from(
            checked("--lean-bin").unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
        ),
        olean_dir: checked("--olean-dir").map(PathBuf::from),
        independent_kernel: cli_has_flag(rest, "--independent-kernel"),
        timeout_ms,
        trust,
    };
    match crate::pcc_regalloc_cli::run_verify_store_world_regalloc_pcc(&rargs) {
        Ok(receipt) => println!("{}", serde_json::to_string_pretty(&receipt).unwrap_or_default()),
        Err(err) => {
            println!("{}", serde_json::to_string_pretty(&serde_json::json!({"status":"rejected","verified":false,"error_code":err.code,"error":err.message,"lean_ms":err.lean_ms.unwrap_or(0),"axioms":err.axioms,"lean_output":err.lean_output})).unwrap_or_default());
            std::process::exit(1);
        }
    }
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcc_leaf::LeafElfTarget;

    fn to_args(slice: &[&str]) -> Vec<String> {
        slice.iter().map(|s| (*s).to_string()).collect()
    }

    #[test]
    fn r35_p1_1_and_p1_2_cli_manifest_flags_fail_closed_when_unpaired() {
        assert_eq!(
            parse_builtin_sw_manifest_write_flags(&to_args(&[
                "--write-builtin-manifest",
                "/tmp/bsw.json",
            ]))
            .expect_err("unpaired --write-builtin-manifest must fail")
            .code,
            "E_PCC_BUILTIN_MANIFEST_PIN_REQUIRED"
        );
        assert_eq!(
            parse_builtin_sw_manifest_write_flags(&to_args(&[
                "--expected-builtin-sw-manifest-blake3",
                "absent",
            ]))
            .expect_err("unpaired --expected-builtin-sw-manifest-blake3 must fail")
            .code,
            "E_PCC_BUILTIN_MANIFEST_PIN_REQUIRED"
        );
        let (p_bsw, pin_bsw) = parse_builtin_sw_manifest_write_flags(&to_args(&[
            "--write-builtin-manifest",
            "/tmp/bsw.json",
            "--expected-builtin-sw-manifest-blake3",
            "absent",
        ]))
        .expect("paired builtin manifest write flags parse");
        assert_eq!(p_bsw, Some(PathBuf::from("/tmp/bsw.json")));
        assert_eq!(pin_bsw.as_deref(), Some("absent"));
    }

    #[test]
    fn r3_certify_sw_base_cli_parses_and_fails_closed() {
        assert_eq!(
            parse_certify_sw_base_args(&to_args(&[]))
                .expect_err("certify-sw-base without --cache-dir must fail closed")
                .code,
            "E_USAGE"
        );
        assert_eq!(
            parse_certify_sw_base_args(&to_args(&["--cache-dir", "/tmp/a", "--cache-dir", "/tmp/b"]))
                .expect_err("duplicate --cache-dir must fail closed")
                .code,
            "E_USAGE"
        );
        assert_eq!(
            parse_certify_sw_base_args(&to_args(&["--cache-dir", "/tmp/a", "--timeout-ms", "nope"]))
                .expect_err("non-numeric --timeout-ms must fail closed")
                .code,
            "E_USAGE"
        );
        let ok = parse_certify_sw_base_args(&to_args(&[
            "--cache-dir",
            "/tmp/sw-base-cache",
            "--timeout-ms",
            "450000",
        ]))
        .expect("valid certify-sw-base args must parse");
        assert_eq!(ok.cache_dir, PathBuf::from("/tmp/sw-base-cache"));
        assert_eq!(ok.timeout_ms, 450_000);
    }

    #[test]
    fn store_world_ssa_and_nssa_validated_without_short_circuit() {
        assert_eq!(
            parse_store_world_ssa_arg(&to_args(&["--ssa", "a.nssa"])).expect("valid --ssa"),
            Some(PathBuf::from("a.nssa"))
        );
        assert_eq!(
            parse_store_world_ssa_arg(&to_args(&["--nssa", "b.nssa"])).expect("valid --nssa"),
            Some(PathBuf::from("b.nssa"))
        );
        assert_eq!(
            parse_store_world_ssa_arg(&to_args(&["--program", "wire_echo_be"]))
                .expect("neither --ssa nor --nssa"),
            None
        );
        assert_eq!(
            parse_store_world_ssa_arg(&to_args(&["--ssa", "a.nssa", "--nssa", "b.nssa"]))
                .expect_err("both --ssa and --nssa MUST fail")
                .code,
            "E_USAGE"
        );
        assert_eq!(
            parse_store_world_ssa_arg(&to_args(&["--ssa", "a.nssa", "--nssa"]))
                .expect_err("trailing --nssa MUST fail")
                .code,
            "E_USAGE"
        );
        assert_eq!(
            parse_store_world_ssa_arg(&to_args(&[
                "--ssa", "a.nssa", "--nssa", "b.nssa", "--nssa", "c.nssa",
            ]))
            .expect_err("duplicate --nssa MUST fail")
            .code,
            "E_USAGE"
        );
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
            crate::pcc_leaf::ExpectedManifestPin::Absent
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

#[cfg(test)]
mod coverage_cli_tests {
    use super::*;
    use noble_pcc::pcc_elf::{PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_SHA256, PINNED_LEAN_435_BINARY_SHA256, PINNED_NANODA_435_SHA256};
    use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes};
    use crate::pcc_store_world::{StoreWorldExtractionMode, PCC_STORE_WORLD_RECEIPT_SCHEMA, PINNED_STORE_WORLD_SEMANTICS_BLAKE3};
    use crate::pcc_store_world_cli::{StoreWorldIndependentKernelReport, VerifyStoreWorldPccReceipt};

    fn to_args(slice: &[&str]) -> Vec<String> {
        slice.iter().map(|s| (*s).to_string()).collect()
    }
    #[test]
    fn coverage_report_cli_parses_extraction_policy_and_rejects_invalid() {
        let def = parse_coverage_report_args(&to_args(&["--elf", "a.elf"])).unwrap();
        assert_eq!(def.extraction_policy, StoreWorldCoveragePolicy::StrictMatchElf);
        assert_eq!(def.extraction_policy.as_str(), "strict-match-elf");

        let p_strict = parse_coverage_report_args(&to_args(&[
            "--elf",
            "a.elf",
            "--require-extraction-policy",
            "strict-match-elf",
        ]))
        .unwrap();
        assert_eq!(
            p_strict.extraction_policy,
            StoreWorldCoveragePolicy::StrictMatchElf
        );

        let p_static = parse_coverage_report_args(&to_args(&[
            "--elf",
            "a.elf",
            "--require-extraction-policy",
            "static-pvh",
        ]))
        .unwrap();
        assert_eq!(
            p_static.extraction_policy,
            StoreWorldCoveragePolicy::RequireStaticPvhVaddr
        );
        assert_eq!(p_static.extraction_policy.as_str(), "static-pvh");

        let p_dyn = parse_coverage_report_args(&to_args(&[
            "--elf",
            "a.elf",
            "--require-extraction-policy",
            "dynamic-symbol",
        ]))
        .unwrap();
        assert_eq!(
            p_dyn.extraction_policy,
            StoreWorldCoveragePolicy::RequireDynamicSymbol
        );
        assert_eq!(p_dyn.extraction_policy.as_str(), "dynamic-symbol");

        let err_bad = parse_coverage_report_args(&to_args(&[
            "--elf",
            "a.elf",
            "--require-extraction-policy",
            "bogus-policy",
        ]))
        .expect_err("invalid extraction policy must fail closed with E_USAGE");
        assert_eq!(err_bad.code, "E_USAGE");

        let err_missing = parse_coverage_report_args(&to_args(&[
            "--elf",
            "a.elf",
            "--require-extraction-policy",
        ]))
        .expect_err("missing extraction policy value must fail closed with E_USAGE");
        assert_eq!(err_missing.code, "E_USAGE");

        let err_flag_val = parse_coverage_report_args(&to_args(&[
            "--elf",
            "a.elf",
            "--require-extraction-policy",
            "--require-independent-kernel",
        ]))
        .expect_err("flag-like extraction policy value must fail closed with E_USAGE");
        assert_eq!(err_flag_val.code, "E_USAGE");
    }

    #[test]
    fn coverage_report_cli_static_pvh_policy_rejects_dynamic_symbol_receipt() {
        // Minimal valid ET_DYN ELF64 with one RX PT_LOAD segment at vaddr 0x1000.
        let fn_bytes = [
            0x53u8, 0x48, 0x83, 0xec, 0x60, 0x48, 0x83, 0xc4, 0x60, 0x5b, 0xc3, 0x90,
        ];
        let text_off: usize = 0x1000;
        let text_vaddr: u64 = 0x1000;
        let mut elf = vec![0u8; text_off + fn_bytes.len()];
        elf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
        elf[4] = 2; // ELFCLASS64
        elf[5] = 1; // ELFDATA2LSB
        elf[6] = 1; // EV_CURRENT
        elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
        elf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
        elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
        elf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum
        // Single PT_LOAD PF_R|PF_X
        let b = 64usize;
        elf[b..b + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        elf[b + 4..b + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
        elf[b + 8..b + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
        elf[b + 16..b + 24].copy_from_slice(&text_vaddr.to_le_bytes());
        elf[b + 24..b + 32].copy_from_slice(&text_vaddr.to_le_bytes());
        elf[b + 32..b + 40].copy_from_slice(&(fn_bytes.len() as u64).to_le_bytes());
        elf[b + 40..b + 48].copy_from_slice(&(fn_bytes.len() as u64).to_le_bytes());
        elf[b + 48..b + 56].copy_from_slice(&0x1000u64.to_le_bytes());
        elf[text_off..text_off + fn_bytes.len()].copy_from_slice(&fn_bytes);

        let receipt = VerifyStoreWorldPccReceipt {
            schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            program: "ssa:cli_policy_test".to_string(),
            fn_name: "cli_policy_test".to_string(),
            ssa_blake3: Some(blake3::hash(b"ssa:cli_policy_test").to_hex().to_string()),
            stmt_blake3: blake3::hash(b"cli_policy_test:stmt").to_hex().to_string(),
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            elf_blake3: blake3::hash(&elf).to_hex().to_string(),
            extraction_mode: Some(StoreWorldExtractionMode::DynamicSymbol),
            caller_len: fn_bytes.len(),
            linked_text_len: fn_bytes.len(),
            frame_bytes: 96,
            static_stack_bound_bytes: 104,
            linked_text_blake3: hash_pcc_text_bytes(&fn_bytes),
            raw_linked_text_blake3: blake3::hash(&fn_bytes).to_hex().to_string(),
            verified_linked_text_hex: bytes_to_hex(&fn_bytes),
            vaddr_start: text_vaddr,
            vaddr_end: text_vaddr + fn_bytes.len() as u64,
            callees: Vec::new(),
            call_sites: Vec::new(),
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 42,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(StoreWorldIndependentKernelReport {
                nanoda_passed: true,
                nanoda_ms: 120,
                nanoda_declarations_checked: 4100,
                nanoda_stack_size_bytes: 8_388_608,
                leanexport_ms: 30,
                exported_bytes: 131072,
                export_blake3: blake3::hash(b"cli-policy-export").to_hex().to_string(),
                export_format_version: "3.1.0".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 210,
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                exported_theorem_roots: Vec::new(),
            }),
            builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };

        let tmp_dir = std::env::temp_dir().join(format!(
            "noble-pcc-cli-policy-test-{}",
            std::process::id()
        ));
        std::fs::create_dir_all(&tmp_dir).unwrap();
        let elf_path = tmp_dir.join("dyn.elf");
        let receipt_path = tmp_dir.join("dyn_receipt.json");
        std::fs::write(&elf_path, &elf).unwrap();
        std::fs::write(&receipt_path, serde_json::to_string(&receipt).unwrap()).unwrap();

        let args = parse_coverage_report_args(&to_args(&[
            "--elf",
            elf_path.to_str().unwrap(),
            "--receipt",
            receipt_path.to_str().unwrap(),
            "--require-extraction-policy",
            "static-pvh",
        ]))
        .expect("parse coverage-report CLI args");
        assert_eq!(
            args.extraction_policy,
            StoreWorldCoveragePolicy::RequireStaticPvhVaddr
        );

        let err = run_coverage_report(&args)
            .expect_err("--require-extraction-policy static-pvh must reject DynamicSymbol receipt");
        assert_eq!(err.code, "E_PCC_REPORT_POLICY_MISMATCH");

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }



    #[test]
    fn r30_p1_f_coverage_report_cli_requires_paired_store_pins_and_rejects_mismatched_pin() {
        let valid_pin = blake3::hash(b"r30-cli-pin").to_hex().to_string();

        // 1. Scalar `--callee-store` without `--expected-callee-store-blake3` -> E_PCC_REPORT_UNPINNED_STORE
        let err_scalar_no_pin = parse_coverage_report_args(&to_args(&[
            "--elf",
            "/tmp/test.elf",
            "--callee-store",
            "/tmp/scalar_store",
        ]))
        .expect_err("unpinned --callee-store MUST fail closed");
        assert_eq!(err_scalar_no_pin.code, "E_PCC_REPORT_UNPINNED_STORE");

        // 2. `--expected-callee-store-blake3` without `--callee-store` -> E_PCC_REPORT_UNPINNED_STORE
        let err_scalar_pin_only = parse_coverage_report_args(&to_args(&[
            "--elf",
            "/tmp/test.elf",
            "--expected-callee-store-blake3",
            &valid_pin,
        ]))
        .expect_err("orphan --expected-callee-store-blake3 MUST fail closed");
        assert_eq!(err_scalar_pin_only.code, "E_PCC_REPORT_UNPINNED_STORE");

        // 3. `--store-world-callee-store` without `--expected-store-world-callee-store-blake3`
        let err_sw_no_pin = parse_coverage_report_args(&to_args(&[
            "--elf",
            "/tmp/test.elf",
            "--store-world-callee-store",
            "/tmp/sw_store",
        ]))
        .expect_err("unpinned --store-world-callee-store MUST fail closed");
        assert_eq!(err_sw_no_pin.code, "E_PCC_REPORT_UNPINNED_STORE");

        // 4. `--expected-store-world-callee-store-blake3` without `--store-world-callee-store`
        let err_sw_pin_only = parse_coverage_report_args(&to_args(&[
            "--elf",
            "/tmp/test.elf",
            "--expected-store-world-callee-store-blake3",
            &valid_pin,
        ]))
        .expect_err("orphan --expected-store-world-callee-store-blake3 MUST fail closed");
        assert_eq!(err_sw_pin_only.code, "E_PCC_REPORT_UNPINNED_STORE");

        // 5. Paired flags parse cleanly and mismatched store BLAKE3 fails closed in `run_coverage_report`!
        let tmp_dir = std::env::temp_dir().join(format!(
            "noble-pcc-cli-r30-pin-test-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        std::fs::create_dir_all(&tmp_dir).unwrap();
        let sw_store_dir = tmp_dir.join("sw_store");
        std::fs::create_dir_all(&sw_store_dir).unwrap();
        let sw_store = noble_ssa::nssa_store_world_ir::StoreWorldCalleeStore::new();
        let actual_pin = sw_store
            .commit_atomic_cas(
                &sw_store_dir,
                &noble_ssa::nssa_store_world_ir::StoreWorldPriorPin::Absent,
            )
            .expect("commit empty sw store");
        let wrong_pin = blake3::hash(b"wrong-sw-store-pin").to_hex().to_string();
        assert_ne!(actual_pin, wrong_pin);

        let args_bad_pin = parse_coverage_report_args(&to_args(&[
            "--elf",
            tmp_dir.join("nonexistent.elf").to_str().unwrap(),
            "--store-world-callee-store",
            sw_store_dir.to_str().unwrap(),
            "--expected-store-world-callee-store-blake3",
            &wrong_pin,
        ]))
        .expect("paired store + pin flags must parse");
        assert_eq!(args_bad_pin.store_world_callee_store, Some(sw_store_dir.clone()));
        assert_eq!(
            args_bad_pin.expected_store_world_callee_store_blake3.as_deref(),
            Some(wrong_pin.as_str())
        );

        let err_mismatch = run_coverage_report(&args_bad_pin)
            .expect_err("mismatched --expected-store-world-callee-store-blake3 MUST fail closed");
        assert_eq!(err_mismatch.code, "E_PCC_REPORT_STORE_PIN_MISMATCH");

        // 6. R32 P1-B: `--mem-manifest` and `--expected-mem-manifest-blake3` MUST be paired,
        //    and mismatched manifest BLAKE3 MUST fail closed with `E_PCC_REPORT_STORE_PIN_MISMATCH`!
        let err_mem_no_pin = parse_coverage_report_args(&to_args(&[
            "--elf",
            "/tmp/test.elf",
            "--mem-manifest",
            "/tmp/mem_manifest.json",
        ]))
        .expect_err("unpinned --mem-manifest MUST fail closed");
        assert_eq!(err_mem_no_pin.code, "E_PCC_REPORT_UNPINNED_STORE");

        let err_mem_pin_only = parse_coverage_report_args(&to_args(&[
            "--elf",
            "/tmp/test.elf",
            "--expected-mem-manifest-blake3",
            &valid_pin,
        ]))
        .expect_err("orphan --expected-mem-manifest-blake3 MUST fail closed");
        assert_eq!(err_mem_pin_only.code, "E_PCC_REPORT_UNPINNED_STORE");

        let manifest_path = tmp_dir.join("mem-manifest.json");
        std::fs::write(
            &manifest_path,
            serde_json::json!({
                "schema": crate::pcc_report::PCC_MEM_MANIFEST_SCHEMA,
                "entries": [],
            })
            .to_string(),
        )
        .unwrap();
        let args_bad_mem_pin = parse_coverage_report_args(&to_args(&[
            "--elf",
            tmp_dir.join("nonexistent.elf").to_str().unwrap(),
            "--mem-manifest",
            manifest_path.to_str().unwrap(),
            "--expected-mem-manifest-blake3",
            &wrong_pin,
        ]))
        .expect("paired --mem-manifest + pin flags must parse");
        let err_mem_mismatch = run_coverage_report(&args_bad_mem_pin)
            .expect_err("mismatched --expected-mem-manifest-blake3 MUST fail closed");
        assert_eq!(err_mem_mismatch.code, "E_PCC_REPORT_STORE_PIN_MISMATCH");

        // 7. R33 P1-1: `--scalar-manifest` and `--expected-scalar-manifest-blake3` MUST be paired,
        //    and mismatched manifest BLAKE3 MUST fail closed with `E_PCC_REPORT_STORE_PIN_MISMATCH`!
        let err_scalar_manifest_no_pin = parse_coverage_report_args(&to_args(&[
            "--elf",
            "/tmp/test.elf",
            "--scalar-manifest",
            "/tmp/scalar_manifest.json",
        ]))
        .expect_err("unpinned --scalar-manifest MUST fail closed");
        assert_eq!(
            err_scalar_manifest_no_pin.code,
            "E_PCC_REPORT_UNPINNED_STORE"
        );

        let err_scalar_manifest_pin_only = parse_coverage_report_args(&to_args(&[
            "--elf",
            "/tmp/test.elf",
            "--expected-scalar-manifest-blake3",
            &valid_pin,
        ]))
        .expect_err("orphan --expected-scalar-manifest-blake3 MUST fail closed");
        assert_eq!(
            err_scalar_manifest_pin_only.code,
            "E_PCC_REPORT_UNPINNED_STORE"
        );

        let scalar_manifest_path = tmp_dir.join("scalar-manifest.json");
        std::fs::write(
            &scalar_manifest_path,
            serde_json::json!({
                "schema": crate::pcc_report::PCC_SCALAR_ELF_MANIFEST_SCHEMA,
                "entries": [],
            })
            .to_string(),
        )
        .unwrap();
        let args_bad_scalar_pin = parse_coverage_report_args(&to_args(&[
            "--elf",
            tmp_dir.join("nonexistent.elf").to_str().unwrap(),
            "--scalar-manifest",
            scalar_manifest_path.to_str().unwrap(),
            "--expected-scalar-manifest-blake3",
            &wrong_pin,
        ]))
        .expect("paired --scalar-manifest + pin flags must parse");
        assert_eq!(
            args_bad_scalar_pin.scalar_manifest,
            Some(scalar_manifest_path)
        );
        assert_eq!(
            args_bad_scalar_pin.expected_scalar_manifest_blake3.as_deref(),
            Some(wrong_pin.as_str())
        );
        let err_scalar_mismatch = run_coverage_report(&args_bad_scalar_pin)
            .expect_err("mismatched --expected-scalar-manifest-blake3 MUST fail closed");
        assert_eq!(err_scalar_mismatch.code, "E_PCC_REPORT_STORE_PIN_MISMATCH");

        // 8. R34 P1-A: `--builtin-sw-manifest` and `--expected-builtin-sw-manifest-blake3` MUST
        //    be paired, and mismatched manifest BLAKE3 MUST fail closed!
        let err_bsw_no_pin = parse_coverage_report_args(&to_args(&[
            "--elf",
            "/tmp/test.elf",
            "--builtin-sw-manifest",
            "/tmp/builtin_sw_manifest.json",
        ]))
        .expect_err("unpinned --builtin-sw-manifest MUST fail closed");
        assert_eq!(err_bsw_no_pin.code, "E_PCC_REPORT_UNPINNED_STORE");

        let err_bsw_pin_only = parse_coverage_report_args(&to_args(&[
            "--elf",
            "/tmp/test.elf",
            "--expected-builtin-sw-manifest-blake3",
            &valid_pin,
        ]))
        .expect_err("orphan --expected-builtin-sw-manifest-blake3 MUST fail closed");
        assert_eq!(err_bsw_pin_only.code, "E_PCC_REPORT_UNPINNED_STORE");

        let bsw_manifest_path = tmp_dir.join("builtin-sw-manifest.json");
        std::fs::write(
            &bsw_manifest_path,
            serde_json::json!({
                "schema": crate::pcc_report::PCC_BUILTIN_SW_MANIFEST_SCHEMA,
                "entries": [],
            })
            .to_string(),
        )
        .unwrap();
        let args_bad_bsw_pin = parse_coverage_report_args(&to_args(&[
            "--elf",
            tmp_dir.join("nonexistent.elf").to_str().unwrap(),
            "--builtin-sw-manifest",
            bsw_manifest_path.to_str().unwrap(),
            "--expected-builtin-sw-manifest-blake3",
            &wrong_pin,
        ]))
        .expect("paired --builtin-sw-manifest + pin flags must parse");
        assert_eq!(
            args_bad_bsw_pin.builtin_sw_manifest,
            Some(bsw_manifest_path)
        );
        assert_eq!(
            args_bad_bsw_pin.expected_builtin_sw_manifest_blake3.as_deref(),
            Some(wrong_pin.as_str())
        );
        let err_bsw_mismatch = run_coverage_report(&args_bad_bsw_pin)
            .expect_err("mismatched --expected-builtin-sw-manifest-blake3 MUST fail closed");
        assert_eq!(err_bsw_mismatch.code, "E_PCC_REPORT_STORE_PIN_MISMATCH");

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }


    #[test]
    fn r35_p1_2_coverage_report_cli_leaf_manifest_flags_fail_closed_when_unpaired() {
        let to_args = |items: &[&str]| -> Vec<String> { items.iter().map(|s| (*s).to_string()).collect() };
        let pin_hex = blake3::hash(b"r35:cli:pin").to_hex().to_string();
        // P1-2: coverage-report `--leaf-manifest` + `--expected-leaf-manifest-blake3`
        assert_eq!(
            parse_coverage_report_args(&to_args(&[
                "--elf",
                "/tmp/a.elf",
                "--leaf-manifest",
                "/tmp/leaf.json",
            ]))
            .expect_err("unpaired --leaf-manifest must fail")
            .code,
            "E_PCC_REPORT_UNPINNED_STORE"
        );
        assert_eq!(
            parse_coverage_report_args(&to_args(&[
                "--elf",
                "/tmp/a.elf",
                "--expected-leaf-manifest-blake3",
                &pin_hex,
            ]))
            .expect_err("unpaired --expected-leaf-manifest-blake3 must fail")
            .code,
            "E_PCC_REPORT_UNPINNED_STORE"
        );
        let cov_args = parse_coverage_report_args(&to_args(&[
            "--elf",
            "/tmp/a.elf",
            "--leaf-manifest",
            "/tmp/leaf.json",
            "--expected-leaf-manifest-blake3",
            &pin_hex,
        ]))
        .expect("paired --leaf-manifest flags parse");
        assert_eq!(cov_args.leaf_manifest, Some(PathBuf::from("/tmp/leaf.json")));
        assert_eq!(
            cov_args.expected_leaf_manifest_blake3.as_deref(),
            Some(pin_hex.as_str())
        );
    }

    #[test]
    fn verify_release_profile_cli_parser_enforces_strict_allowlist_and_parametric_flags() {
        use crate::r5_release_profile::{ReleaseProfile, E_PROFILE_MISSING_CANDIDATE_SSA};

        let prof_ok = parse_verify_release_profile_args(&to_args(&[
            "--profile", "r5-hw-nvme-connected", "--elf", "r5-hw.elf",
            "--require-live-replay", "--generation", "5",
        ]))
        .expect("valid verify-release-profile args");
        assert_eq!(prof_ok.profile, ReleaseProfile::R5HwNvmeConnected);
        assert_eq!(prof_ok.elf_path, PathBuf::from("r5-hw.elf"));
        assert!(prof_ok.require_live_replay);
        assert_eq!(prof_ok.generation, 5);

        let prof_full = parse_verify_release_profile_args(&to_args(&[
            "--profile", "r5-hw-full", "--elf", "r5-hw.elf",
        ]))
        .expect("r5-hw-full profile must parse");
        assert_eq!(prof_full.profile, ReleaseProfile::R5HwFull);
        assert!(!prof_full.require_live_replay);

        let prof_composed = parse_verify_release_profile_args(&to_args(&[
            "--profile", "r5-hw-composed-authorized-nvme", "--elf", "r5-hw-composed.elf",
            "--require-live-replay", "--generation", "9",
        ]))
        .expect("r5-hw-composed-authorized-nvme profile must parse");
        assert_eq!(prof_composed.profile, ReleaseProfile::R5HwComposedAuthorizedNvme);
        assert!(prof_composed.require_live_replay);
        assert_eq!(prof_composed.generation, 9);

        assert_eq!(
            parse_verify_release_profile_args(&to_args(&["--profile", "unknown-profile", "--elf", "r5-hw.elf"]))
                .expect_err("unknown profile must fail closed").code,
            "E_USAGE"
        );
        assert_eq!(
            parse_verify_release_profile_args(&to_args(&["--profile", "r5-hw-nvme-connected"]))
                .expect_err("missing --elf must fail closed").code,
            "E_USAGE"
        );
        let prof_param = parse_verify_release_profile_args(&to_args(&[
            "--profile", "r5-hw-authorized-nvme-submit", "--elf", "r5-hw-param.elf",
            "--candidate-nvme-ssa", "kernels/os/os_nvme_queue_v2.nssa",
            "--require-live-replay", "--generation", "11",
        ]))
        .expect("r5-hw-authorized-nvme-submit with --candidate-nvme-ssa must parse");
        assert_eq!(prof_param.profile, ReleaseProfile::R5HwAuthorizedNvmeSubmit);
        assert_eq!(prof_param.candidate_nvme_ssa_path, Some(PathBuf::from("kernels/os/os_nvme_queue_v2.nssa")));
        assert_eq!(
            parse_verify_release_profile_args(&to_args(&["--profile", "r5-hw-authorized-nvme-submit", "--elf", "r5-hw-param.elf"]))
                .expect_err("missing --candidate-nvme-ssa MUST fail closed").code,
            E_PROFILE_MISSING_CANDIDATE_SSA
        );
        assert_eq!(
            parse_verify_release_profile_args(&to_args(&[
                "--profile", "r5-hw-authorized-nvme-submit", "--elf", "r5-hw-param.elf",
                "--candidate-nvme-ssa", "a.nssa", "--candidate-nvme-ssa", "b.nssa",
            ])).expect_err("duplicate --candidate-nvme-ssa MUST fail closed").code,
            "E_USAGE"
        );
        assert_eq!(
            parse_verify_release_profile_args(&to_args(&[
                "--profile", "r5-hw-authorized-nvme-submit", "--elf", "r5-hw-param.elf",
                "--candidate-nvme-ssa", "a.nssa", "--require-live-reply",
            ])).expect_err("unknown typo flag MUST fail closed").code,
            "E_USAGE"
        );
        assert_eq!(
            parse_verify_release_profile_args(&to_args(&[
                "--profile", "r5-hw-composed-authorized-nvme", "--elf", "r5-hw-composed.elf",
                "--require-live-replay", "--require-live-replay",
            ])).expect_err("duplicate bool flag MUST fail closed").code,
            "E_USAGE"
        );
        assert_eq!(
            parse_verify_release_profile_args(&to_args(&[
                "--profile", "r5-hw-composed-authorized-nvme", "--elf", "r5-hw-composed.elf",
                "unexpected-positional",
            ])).expect_err("unexpected positional MUST fail closed").code,
            "E_USAGE"
        );
        assert_eq!(
            parse_verify_release_profile_args(&to_args(&[
                "--profile", "r5-hw-composed-authorized-nvme", "--elf", "r5-hw-composed.elf",
                "--candidate-nvme-ssa", "a.nssa",
            ])).expect_err("--candidate-nvme-ssa on non-parametric profile MUST fail closed").code,
            "E_USAGE"
        );
    }
}
