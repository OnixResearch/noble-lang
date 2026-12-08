//! Shared CLI dispatcher for all trusted `noble-pcc` verification and refinement-store commands.
//!
//! Invoked directly by the `noble-pcc` binary and delegated to by `noble-lower` for backward-
//! compatible invocation of PCC verification subcommands.

use std::path::PathBuf;

use noble_ssa::ir::X86_64_TRIPLE;

use crate::loader_image::{
    verify_lms_signed_dossier_approval, UntrustedLmsDossierApproval,
};
use crate::pcc_elf::{
    parse_expected_olean_blake3_csv, run_prove_elf_btv, run_verify_elf_pcc, LeanTrustOptions,
    PccElfError, ProveElfBtvArgs, VerifyElfPccArgs, DEFAULT_LEAN_BIN, DEFAULT_PROOF_DIR,
};
use crate::pqc_lms::{
    decode_hex, verify_lms_signature, LmsPublicKey, LmsSignature,
};
use crate::release::check::decode_hex_32;
use crate::release::receipt::{
    verify_lms_signed_release_receipt, ReleasePolicy, UntrustedLmsSignedReceiptEnvelope,
};
use crate::pcc_leaf::{
    parse_expected_manifest_pin, parse_vaddr_dec_or_hex, run_verify_leaf_pcc,
    validate_leaf_manifest_write_gate, LeafElfTarget, LeafKernel, VerifyLeafPccArgs,
    DEFAULT_LEAF_LEAN_TIMEOUT_MS,
};
use crate::pcc_store_world::{
    run_certify_sw_base, validate_builtin_sw_manifest_write_gate, CertifySwBaseArgs,
    DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS,
};
use crate::pcc_mem::{
    parse_bounds_csv, run_prove_mem_btv, run_verify_mem_pcc, run_verify_nanoda_export, ProofMode,
    ProveMemBtvArgs, VerifyMemPccArgs, DEFAULT_INDEPENDENT_KERNEL_TIMEOUT_MS, DEFAULT_MEM_FUEL,
    DEFAULT_MEM_LEAN_TIMEOUT_MS, DEFAULT_MEM_UNROLL,
};
use crate::pcc_report::{
    parse_require_kernel_spec, run_check_claim_registry, run_check_coverage_gate_with_options,
    run_coverage_report, run_verify_release_profile, run_verify_static_pvh_entry,
    CheckClaimRegistryArgs, CoverageGateOptions, CoverageReportArgs, ReleaseProfile,
    StoreWorldCoveragePolicy, VerifyReleaseProfileArgs, VerifyStaticPvhEntryArgs,
    E_PROFILE_MISSING_CANDIDATE_SSA,
};
use crate::refinement_store::{
    parse_u64_dec_or_hex, resolve_and_check_call, run_register_refinement_with_options,
    run_resolve_pinned, ProofScope, RegisterRefinementArgs, RegisterRefinementOptions,
    ResolveAndCheckCallArgs, ResolvePinnedArgs, TargetCpuCapabilities, DEFAULT_TARGET_CPU,
};
use crate::verify_elf::{verify_elf_file_with_expectations, VerifyElfExpectations};

pub fn cli_arg_val(args: &[String], flag: &str) -> Option<String> {
    args.windows(2).find(|w| w[0] == flag).map(|w| w[1].clone())
}

/// Strictly extract the value for a singleton value-taking CLI flag, scanning ALL `args` entries
/// and failing closed with `E_USAGE` if:
/// - any occurrence appears at the end of `args`, has an empty value, or is immediately followed
///   by another `--flag` (R9 P2), OR
/// - the flag appears more than once (duplicate singleton flag or valid first + malformed second
///   occurrence, R10 P2).
pub fn cli_arg_val_checked(args: &[String], flag: &str) -> Result<Option<String>, PccElfError> {
    let mut found: Option<String> = None;
    let mut i = 0usize;
    while i < args.len() {
        if args[i] == flag {
            let Some(val) = args.get(i + 1) else {
                return Err(PccElfError::new(
                    "E_USAGE",
                    format!("{flag} requires a value"),
                ));
            };
            if val.trim().is_empty() || val.starts_with("--") {
                return Err(PccElfError::new(
                    "E_USAGE",
                    format!("{flag} requires a non-flag value, got `{val}`"),
                ));
            }
            if found.is_some() {
                return Err(PccElfError::new(
                    "E_USAGE",
                    format!("duplicate singleton flag {flag}"),
                ));
            }
            found = Some(val.clone());
            i += 2;
        } else {
            i += 1;
        }
    }
    Ok(found)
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

fn parse_opt_usize_checked(args: &[String], flag: &str) -> Result<Option<usize>, PccElfError> {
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

fn parse_opt_u64_checked(args: &[String], flag: &str) -> Result<Option<u64>, PccElfError> {
    match cli_arg_val_checked(args, flag)? {
        Some(raw) => raw.trim().parse::<u64>().map(Some).map_err(|_| {
            PccElfError::new(
                "E_USAGE",
                format!("invalid {flag} `{raw}` (expected non-negative u64)"),
            )
        }),
        None => Ok(None),
    }
}

fn parse_opt_u32_checked(args: &[String], flag: &str) -> Result<Option<u32>, PccElfError> {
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

pub fn parse_lean_trust_options(args: &[String]) -> Result<LeanTrustOptions, PccElfError> {
    let expected_lean_sha256 = cli_arg_val_checked(args, "--expected-lean-sha256")?;
    let expected_libleanshared_sha256 =
        cli_arg_val_checked(args, "--expected-libleanshared-sha256")?;
    let allow_unpinned_lean = cli_has_flag(args, "--allow-unpinned-lean");
    let allow_unpinned_semantics = cli_has_flag(args, "--allow-unpinned-semantics");
    let expected_source_closure = cli_arg_val_checked(args, "--expected-source-closure")?;
    let expected_olean_blake3 = match cli_arg_val_checked(args, "--expected-olean-blake3")? {
        Some(raw) => parse_expected_olean_blake3_csv(&raw)?,
        None => std::collections::BTreeMap::new(),
    };
    let require_pinned_oleans = cli_has_flag(args, "--require-pinned-oleans");
    let allow_unpinned_base_cache = cli_has_flag(args, "--allow-unpinned-base-cache");
    Ok(LeanTrustOptions {
        expected_lean_sha256,
        expected_libleanshared_sha256,
        allow_unpinned_lean,
        allow_unpinned_semantics,
        expected_source_closure,
        expected_olean_blake3,
        require_pinned_oleans,
        allow_unpinned_base_cache,
    })
}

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

/// Parse `noble-pcc coverage-report` CLI flags into a validated `CoverageReportArgs`.
pub fn parse_coverage_report_args(rest: &[String]) -> Result<CoverageReportArgs, PccElfError> {
    let elf_path = match cli_arg_val_checked(rest, "--elf")? {
        Some(p) => PathBuf::from(p),
        None => {
            return Err(PccElfError::new(
                "E_USAGE",
                "coverage-report requires --elf <PATH.elf> [--receipt <RECEIPT.json>]... [--out <REPORT.json>] [--require-independent-kernel] [--require-extraction-policy <strict-match-elf|static-pvh|dynamic-symbol>] [--callee-store <PATH> --expected-callee-store-blake3 <64-HEX>] [--store-world-callee-store <PATH> --expected-store-world-callee-store-blake3 <64-HEX>] [--builtin-sw-manifest <PATH> --expected-builtin-sw-manifest-blake3 <64-HEX>] [--mem-manifest <PATH> --expected-mem-manifest-blake3 <64-HEX>] [--scalar-manifest <PATH> --expected-scalar-manifest-blake3 <64-HEX>] [--leaf-manifest <PATH> --expected-leaf-manifest-blake3 <64-HEX>]",
            ));
        }
    };
    let receipt_paths = cli_arg_vals(rest, "--receipt")
        .map(|v| v.into_iter().map(PathBuf::from).collect())
        .map_err(|msg| PccElfError::new("E_USAGE", msg))?;
    let out_path = cli_arg_val_checked(rest, "--out")?.map(PathBuf::from);
    let require_independent_kernel = cli_has_flag(rest, "--require-independent-kernel");
    let extraction_policy = match cli_arg_val_checked(rest, "--require-extraction-policy")? {
        Some(raw) => StoreWorldCoveragePolicy::parse_cli(&raw)?,
        None => StoreWorldCoveragePolicy::StrictMatchElf,
    };
    let callee_store = cli_arg_val_checked(rest, "--callee-store")?.map(PathBuf::from);
    let expected_callee_store_blake3 =
        cli_arg_val_checked(rest, "--expected-callee-store-blake3")?;
    let store_world_callee_store =
        cli_arg_val_checked(rest, "--store-world-callee-store")?.map(PathBuf::from);
    let expected_store_world_callee_store_blake3 =
        cli_arg_val_checked(rest, "--expected-store-world-callee-store-blake3")?;
    let builtin_sw_manifest =
        cli_arg_val_checked(rest, "--builtin-sw-manifest")?.map(PathBuf::from);
    let expected_builtin_sw_manifest_blake3 =
        cli_arg_val_checked(rest, "--expected-builtin-sw-manifest-blake3")?;
    let mem_manifest = cli_arg_val_checked(rest, "--mem-manifest")?.map(PathBuf::from);
    let expected_mem_manifest_blake3 =
        cli_arg_val_checked(rest, "--expected-mem-manifest-blake3")?;
    let scalar_manifest = cli_arg_val_checked(rest, "--scalar-manifest")?.map(PathBuf::from);
    let expected_scalar_manifest_blake3 =
        cli_arg_val_checked(rest, "--expected-scalar-manifest-blake3")?;
    let leaf_manifest = cli_arg_val_checked(rest, "--leaf-manifest")?.map(PathBuf::from);
    let expected_leaf_manifest_blake3 =
        cli_arg_val_checked(rest, "--expected-leaf-manifest-blake3")?;

    if callee_store.is_some() != expected_callee_store_blake3.is_some() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_STORE",
            "coverage-report requires --callee-store and --expected-callee-store-blake3 to be supplied together",
        ));
    }
    if store_world_callee_store.is_some() != expected_store_world_callee_store_blake3.is_some() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_STORE",
            "coverage-report requires --store-world-callee-store and --expected-store-world-callee-store-blake3 to be supplied together",
        ));
    }
    if builtin_sw_manifest.is_some() != expected_builtin_sw_manifest_blake3.is_some() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_STORE",
            "coverage-report requires --builtin-sw-manifest and --expected-builtin-sw-manifest-blake3 to be supplied together",
        ));
    }
    if mem_manifest.is_some() != expected_mem_manifest_blake3.is_some() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_STORE",
            "coverage-report requires --mem-manifest and --expected-mem-manifest-blake3 to be supplied together",
        ));
    }
    if scalar_manifest.is_some() != expected_scalar_manifest_blake3.is_some() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_STORE",
            "coverage-report requires --scalar-manifest and --expected-scalar-manifest-blake3 to be supplied together",
        ));
    }
    if leaf_manifest.is_some() != expected_leaf_manifest_blake3.is_some() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_UNPINNED_STORE",
            "coverage-report requires --leaf-manifest and --expected-leaf-manifest-blake3 to be supplied together",
        ));
    }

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

/// Strictly parse `noble-pcc verify-static-pvh-entry` CLI flags.
pub fn parse_verify_static_pvh_entry_args(
    rest: &[String],
) -> Result<VerifyStaticPvhEntryArgs, PccElfError> {
    let elf_path = PathBuf::from(cli_arg_val_checked(rest, "--elf")?.ok_or_else(|| {
        PccElfError::new(
            "E_USAGE",
            "verify-static-pvh-entry requires --elf <PATH> --vaddr <HEX_OR_DEC> --len <U64> [--expected-blake3 <64-HEX>] [--generation <U64>]",
        )
    })?);
    let vaddr_raw = cli_arg_val_checked(rest, "--vaddr")?.ok_or_else(|| {
        PccElfError::new(
            "E_USAGE",
            "verify-static-pvh-entry requires --vaddr <HEX_OR_DEC>",
        )
    })?;
    let vaddr = parse_vaddr_dec_or_hex(&vaddr_raw)?;
    let len_raw = cli_arg_val_checked(rest, "--len")?.ok_or_else(|| {
        PccElfError::new("E_USAGE", "verify-static-pvh-entry requires --len <U64>")
    })?;
    let len = parse_u64_dec_or_hex(&len_raw, "--len")
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    let expected_blake3 = cli_arg_val_checked(rest, "--expected-blake3")?;
    let generation = parse_opt_u64_checked(rest, "--generation")?.unwrap_or(0);
    Ok(VerifyStaticPvhEntryArgs {
        elf_path,
        vaddr,
        len,
        expected_blake3,
        generation,
    })
}

/// Strictly parse `noble-pcc check-claim-registry` CLI flags.
pub fn parse_check_claim_registry_args(
    rest: &[String],
) -> Result<CheckClaimRegistryArgs, PccElfError> {
    let registry_path = PathBuf::from(cli_arg_val_checked(rest, "--registry")?.ok_or_else(|| {
        PccElfError::new(
            "E_USAGE",
            "check-claim-registry requires --registry <JSON_PATH> [--require-kernel <spec_id:contract_id:ssa_b3:artifact_b3>]... [--out-adoc <PATH>]",
        )
    })?);
    let raw_kernels = cli_arg_vals(rest, "--require-kernel")
        .map_err(|msg| PccElfError::new("E_USAGE", msg))?;
    let mut required_kernels = Vec::with_capacity(raw_kernels.len());
    for raw in &raw_kernels {
        required_kernels.push(parse_require_kernel_spec(raw)?);
    }
    let out_adoc_path = cli_arg_val_checked(rest, "--out-adoc")?.map(PathBuf::from);
    Ok(CheckClaimRegistryArgs {
        registry_path,
        required_kernels,
        out_adoc_path,
    })
}

/// Strictly parse `noble-pcc verify-release-profile` CLI flags.
///
/// Fails closed with `E_USAGE` on any unknown flag (preventing typos like
/// `--require-live-reply` from silently falling back to static unreplayed mode),
/// duplicate boolean flags, unexpected positional arguments, or `--candidate-nvme-ssa`
/// passed for non-parametric profiles.
pub fn parse_verify_release_profile_args(
    rest: &[String],
) -> Result<VerifyReleaseProfileArgs, PccElfError> {
    const VALUE_FLAGS: &[&str] = &[
        "--profile",
        "--elf",
        "--ssa",
        "--candidate-nvme-ssa",
        "--proof-dir",
        "--lean-bin",
        "--olean-dir",
        "--timeout-ms",
        "--generation",
        "--expected-lean-sha256",
        "--expected-libleanshared-sha256",
        "--expected-source-closure",
        "--expected-olean-blake3",
    ];
    const BOOL_FLAGS: &[&str] = &[
        "--require-live-replay",
        "--allow-unpinned-lean",
        "--allow-unpinned-semantics",
        "--require-pinned-oleans",
        "--allow-unpinned-base-cache",
    ];
    let mut seen_bools: std::collections::BTreeSet<&str> = std::collections::BTreeSet::new();
    let mut idx = 0usize;
    while idx < rest.len() {
        let tok = rest[idx].as_str();
        if VALUE_FLAGS.contains(&tok) {
            if idx + 1 >= rest.len() {
                return Err(PccElfError::new(
                    "E_USAGE",
                    format!("verify-release-profile: flag `{tok}` requires a value"),
                ));
            }
            idx += 2;
        } else if BOOL_FLAGS.contains(&tok) {
            if !seen_bools.insert(tok) {
                return Err(PccElfError::new(
                    "E_USAGE",
                    format!("verify-release-profile: duplicate flag `{tok}`"),
                ));
            }
            idx += 1;
        } else {
            return Err(PccElfError::new(
                "E_USAGE",
                format!("verify-release-profile: unknown or unexpected argument `{tok}`"),
            ));
        }
    }

    let profile_raw = cli_arg_val_checked(rest, "--profile")?.ok_or_else(|| {
        PccElfError::new(
            "E_USAGE",
            "verify-release-profile requires --profile <r5-hw-nvme-connected|r5-hw-full|r5-hw-composed-authorized-nvme|r5-hw-authorized-nvme-submit> --elf <PATH> [--require-live-replay] [--ssa <PATH>] [--candidate-nvme-ssa <PATH>] [--proof-dir <DIR>] [--lean-bin <PATH>] [--olean-dir <DIR>] [--timeout-ms <MS>] [--generation <U64>]",
        )
    })?;
    let profile = ReleaseProfile::parse_cli(&profile_raw)?;
    let elf_path = PathBuf::from(cli_arg_val_checked(rest, "--elf")?.ok_or_else(|| {
        PccElfError::new("E_USAGE", "verify-release-profile requires --elf <PATH>")
    })?);
    let require_live_replay = cli_has_flag(rest, "--require-live-replay");
    let ssa_path = cli_arg_val_checked(rest, "--ssa")?.map(PathBuf::from);
    let candidate_nvme_ssa_path =
        cli_arg_val_checked(rest, "--candidate-nvme-ssa")?.map(PathBuf::from);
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
    let proof_dir = PathBuf::from(
        cli_arg_val_checked(rest, "--proof-dir")?.unwrap_or_else(|| DEFAULT_PROOF_DIR.to_string()),
    );
    let lean_bin = PathBuf::from(
        cli_arg_val_checked(rest, "--lean-bin")?.unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string()),
    );
    let olean_dir = cli_arg_val_checked(rest, "--olean-dir")?.map(PathBuf::from);
    let timeout_ms = parse_opt_u64_checked(rest, "--timeout-ms")?
        .unwrap_or(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS);
    let generation = parse_opt_u64_checked(rest, "--generation")?.unwrap_or(0);
    let trust = parse_lean_trust_options(rest)?;
    Ok(VerifyReleaseProfileArgs {
        profile,
        elf_path,
        require_live_replay,
        ssa_path,
        candidate_nvme_ssa_path,
        proof_dir,
        lean_bin,
        olean_dir,
        timeout_ms,
        generation,
        trust,
    })
}

/// Fail-closed CLI error code for unknown or unexpected flags on strict-allowlist commands.
pub const E_CLI_UNKNOWN_FLAG: &str = "E_CLI_UNKNOWN_FLAG";

/// Supported envelope kinds for `noble-pcc verify-lms-envelope`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyLmsEnvelopeKind {
    Approval,
    Receipt,
    Raw,
}

impl VerifyLmsEnvelopeKind {
    pub fn parse_cli(raw: &str) -> Result<Self, PccElfError> {
        match raw.trim() {
            "approval" => Ok(Self::Approval),
            "receipt" => Ok(Self::Receipt),
            "raw" => Ok(Self::Raw),
            other => Err(PccElfError::new(
                "E_USAGE",
                format!(
                    "verify-lms-envelope: invalid --kind `{other}` (expected `approval`, `receipt`, or `raw`)"
                ),
            )),
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Approval => "approval",
            Self::Receipt => "receipt",
            Self::Raw => "raw",
        }
    }
}

/// Validated arguments for `noble-pcc verify-lms-envelope`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyLmsEnvelopeArgs {
    pub kind: VerifyLmsEnvelopeKind,
    pub input_path: PathBuf,
    pub pubkey_hex: String,
    pub expected_dossier_blake3: Option<String>,
    pub expected_spec_id: Option<String>,
    pub expected_contract_id: Option<String>,
    pub expected_abi_id: Option<String>,
    pub expected_artifact_blake3: Option<String>,
    pub expected_claim_id: Option<String>,
}

/// Strictly parse `noble-pcc verify-lms-envelope` CLI flags with a closed allowlist.
///
/// Any unknown flag or unexpected positional argument fails closed with [`E_CLI_UNKNOWN_FLAG`].
pub fn parse_verify_lms_envelope_args(rest: &[String]) -> Result<VerifyLmsEnvelopeArgs, PccElfError> {
    const VALUE_FLAGS: &[&str] = &[
        "--kind",
        "--input",
        "--pubkey-hex",
        "--expected-dossier-blake3",
        "--expected-spec-id",
        "--expected-contract-id",
        "--expected-abi-id",
        "--expected-artifact-blake3",
        "--expected-claim-id",
    ];

    let mut idx = 0usize;
    while idx < rest.len() {
        let tok = rest[idx].as_str();
        if VALUE_FLAGS.contains(&tok) {
            if idx + 1 >= rest.len() {
                return Err(PccElfError::new(
                    "E_USAGE",
                    format!("verify-lms-envelope: flag `{tok}` requires a value"),
                ));
            }
            idx += 2;
        } else {
            return Err(PccElfError::new(
                E_CLI_UNKNOWN_FLAG,
                format!("verify-lms-envelope: unknown or unexpected argument `{tok}`"),
            ));
        }
    }

    let kind_raw = cli_arg_val_checked(rest, "--kind")?.ok_or_else(|| {
        PccElfError::new(
            "E_USAGE",
            "verify-lms-envelope requires --kind <approval|receipt|raw> --input <JSON> --pubkey-hex <112_HEX>",
        )
    })?;
    let kind = VerifyLmsEnvelopeKind::parse_cli(&kind_raw)?;
    let input_path = PathBuf::from(cli_arg_val_checked(rest, "--input")?.ok_or_else(|| {
        PccElfError::new(
            "E_USAGE",
            "verify-lms-envelope requires --input <JSON>",
        )
    })?);
    let pubkey_hex = cli_arg_val_checked(rest, "--pubkey-hex")?.ok_or_else(|| {
        PccElfError::new(
            "E_USAGE",
            "verify-lms-envelope requires --pubkey-hex <112_HEX>",
        )
    })?;
    let expected_dossier_blake3 = cli_arg_val_checked(rest, "--expected-dossier-blake3")?;
    let expected_spec_id = cli_arg_val_checked(rest, "--expected-spec-id")?;
    let expected_contract_id = cli_arg_val_checked(rest, "--expected-contract-id")?;
    let expected_abi_id = cli_arg_val_checked(rest, "--expected-abi-id")?;
    let expected_artifact_blake3 = cli_arg_val_checked(rest, "--expected-artifact-blake3")?;
    let expected_claim_id = cli_arg_val_checked(rest, "--expected-claim-id")?;

    // Strict per-kind flag allowlist: fail closed with `E_CLI_UNKNOWN_FLAG` on any
    // `--expected-*` flag that does not belong to the chosen `--kind`.
    match kind {
        VerifyLmsEnvelopeKind::Raw => {
            for (flag, present) in [
                ("--expected-dossier-blake3", expected_dossier_blake3.is_some()),
                ("--expected-spec-id", expected_spec_id.is_some()),
                ("--expected-contract-id", expected_contract_id.is_some()),
                ("--expected-abi-id", expected_abi_id.is_some()),
                ("--expected-artifact-blake3", expected_artifact_blake3.is_some()),
                ("--expected-claim-id", expected_claim_id.is_some()),
            ] {
                if present {
                    return Err(PccElfError::new(
                        E_CLI_UNKNOWN_FLAG,
                        format!("verify-lms-envelope: flag `{flag}` is not allowed with --kind raw"),
                    ));
                }
            }
        }
        VerifyLmsEnvelopeKind::Approval => {
            for (flag, present) in [
                ("--expected-artifact-blake3", expected_artifact_blake3.is_some()),
                ("--expected-claim-id", expected_claim_id.is_some()),
            ] {
                if present {
                    return Err(PccElfError::new(
                        E_CLI_UNKNOWN_FLAG,
                        format!(
                            "verify-lms-envelope: flag `{flag}` is not allowed with --kind approval"
                        ),
                    ));
                }
            }
        }
        VerifyLmsEnvelopeKind::Receipt => {
            for (flag, present) in [
                ("--expected-dossier-blake3", expected_dossier_blake3.is_some()),
                ("--expected-spec-id", expected_spec_id.is_some()),
                ("--expected-contract-id", expected_contract_id.is_some()),
                ("--expected-abi-id", expected_abi_id.is_some()),
            ] {
                if present {
                    return Err(PccElfError::new(
                        E_CLI_UNKNOWN_FLAG,
                        format!(
                            "verify-lms-envelope: flag `{flag}` is not allowed with --kind receipt"
                        ),
                    ));
                }
            }
        }
    }

    Ok(VerifyLmsEnvelopeArgs {
        kind,
        input_path,
        pubkey_hex,
        expected_dossier_blake3,
        expected_spec_id,
        expected_contract_id,
        expected_abi_id,
        expected_artifact_blake3,
        expected_claim_id,
    })
}

#[derive(Clone, Debug, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedRawLmsEnvelope {
    msg_hex: String,
    sig_hex: String,
}

/// Execute `noble-pcc verify-lms-envelope` fail-closed.
pub fn run_verify_lms_envelope(
    args: &VerifyLmsEnvelopeArgs,
) -> Result<serde_json::Value, PccElfError> {
    let VerifyLmsEnvelopeArgs {
        kind,
        ref input_path,
        ref pubkey_hex,
        ref expected_dossier_blake3,
        ref expected_spec_id,
        ref expected_contract_id,
        ref expected_abi_id,
        ref expected_artifact_blake3,
        ref expected_claim_id,
    } = *args;

    let pubkey = LmsPublicKey::from_hex(pubkey_hex)
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    let raw_json = std::fs::read_to_string(input_path).map_err(|e| {
        PccElfError::new(
            "E_LMS_IO",
            format!("failed reading LMS envelope `{}`: {e}", input_path.display()),
        )
    })?;

    match kind {
        VerifyLmsEnvelopeKind::Raw => {
            let env: UntrustedRawLmsEnvelope = serde_json::from_str(&raw_json).map_err(|e| {
                PccElfError::new(
                    "E_LMS_JSON_PARSE",
                    format!("invalid raw LMS envelope JSON: {e}"),
                )
            })?;
            let msg = decode_hex(&env.msg_hex)
                .map_err(|e| PccElfError::new(e.code, e.message))?;
            let sig = LmsSignature::from_hex(&env.sig_hex)
                .map_err(|e| PccElfError::new(e.code, e.message))?;
            let verified = verify_lms_signature(&pubkey, &sig, &msg)
                .map_err(|e| PccElfError::new(e.code, e.message))?;
            Ok(serde_json::json!({
                "status": "verified",
                "verified": true,
                "kind": kind.as_str(),
                "lms_signature": verified,
            }))
        }
        VerifyLmsEnvelopeKind::Approval => {
            let approval: UntrustedLmsDossierApproval =
                serde_json::from_str(&raw_json).map_err(|e| {
                    PccElfError::new(
                        "E_LMS_JSON_PARSE",
                        format!("invalid LMS dossier approval JSON: {e}"),
                    )
                })?;
            let mut pinned_fields: Vec<&'static str> = Vec::new();
            if expected_dossier_blake3.is_some() {
                pinned_fields.push("dossier_blake3");
            }
            if expected_spec_id.is_some() {
                pinned_fields.push("spec_id");
            }
            if expected_contract_id.is_some() {
                pinned_fields.push("contract_id");
            }
            if expected_abi_id.is_some() {
                pinned_fields.push("abi_id");
            }
            let all_expected_pins_supplied = expected_dossier_blake3.is_some()
                && expected_spec_id.is_some()
                && expected_contract_id.is_some()
                && expected_abi_id.is_some();
            let exp_dossier = decode_hex_32(
                expected_dossier_blake3
                    .as_deref()
                    .unwrap_or(&approval.dossier_blake3),
                "dossier_blake3",
            )
            .map_err(|e| PccElfError::new("E_LMS_BAD_HEX", e.message))?;
            let exp_spec = decode_hex_32(
                expected_spec_id.as_deref().unwrap_or(&approval.spec_id),
                "spec_id",
            )
            .map_err(|e| PccElfError::new("E_LMS_BAD_HEX", e.message))?;
            let exp_contract = decode_hex_32(
                expected_contract_id
                    .as_deref()
                    .unwrap_or(&approval.contract_id),
                "contract_id",
            )
            .map_err(|e| PccElfError::new("E_LMS_BAD_HEX", e.message))?;
            let exp_abi = decode_hex_32(
                expected_abi_id.as_deref().unwrap_or(&approval.abi_id),
                "abi_id",
            )
            .map_err(|e| PccElfError::new("E_LMS_BAD_HEX", e.message))?;

            let verified = verify_lms_signed_dossier_approval(
                &approval,
                &pubkey,
                exp_dossier,
                exp_spec,
                exp_contract,
                exp_abi,
            )
            .map_err(|e| PccElfError::new(e.code, e.message))?;
            Ok(serde_json::json!({
                "status": "verified",
                "verified": true,
                "kind": kind.as_str(),
                "all_expected_pins_supplied": all_expected_pins_supplied,
                "pinned_fields": pinned_fields,
                "approval": verified,
            }))
        }
        VerifyLmsEnvelopeKind::Receipt => {
            let envelope: UntrustedLmsSignedReceiptEnvelope = serde_json::from_str(&raw_json)
                .map_err(|e| {
                    PccElfError::new(
                        "E_LMS_JSON_PARSE",
                        format!("invalid LMS receipt envelope JSON: {e}"),
                    )
                })?;
            let mut pinned_fields: Vec<&'static str> = Vec::new();
            if expected_artifact_blake3.is_some() {
                pinned_fields.push("artifact_blake3");
            }
            if expected_claim_id.is_some() {
                pinned_fields.push("claim_id");
            }
            let all_expected_pins_supplied =
                expected_artifact_blake3.is_some() && expected_claim_id.is_some();
            let exp_artifact = decode_hex_32(
                expected_artifact_blake3
                    .as_deref()
                    .unwrap_or(&envelope.receipt.artifact_blake3),
                "artifact_blake3",
            )
            .map_err(|e| PccElfError::new("E_LMS_BAD_HEX", e.message))?;
            let exp_claim = decode_hex_32(
                expected_claim_id
                    .as_deref()
                    .unwrap_or(&envelope.receipt.claim_id),
                "claim_id",
            )
            .map_err(|e| PccElfError::new("E_LMS_BAD_HEX", e.message))?;
            let policy = ReleasePolicy::pinned_435();
            let verified = verify_lms_signed_release_receipt(
                &envelope,
                &pubkey,
                &policy,
                exp_artifact,
                exp_claim,
            )
            .map_err(|e| PccElfError::new(e.code, e.message))?;
            Ok(serde_json::json!({
                "status": "verified",
                "verified": true,
                "kind": kind.as_str(),
                "live_replayed": verified.is_live_replayed(),
                "offline_non_live_authentication": verified.is_offline_non_live_authentication(),
                "all_expected_pins_supplied": all_expected_pins_supplied,
                "pinned_fields": pinned_fields,
                "receipt_signature": verified,
            }))
        }
    }
}

/// Strictly parse `certify-sw-base` arguments (`--cache-dir <DIR>` required).
pub fn parse_certify_sw_base_args(rest: &[String]) -> Result<CertifySwBaseArgs, PccElfError> {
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
        .unwrap_or(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS);
    let trust = parse_lean_trust_options(rest)?;
    Ok(CertifySwBaseArgs {
        cache_dir,
        proof_dir,
        lean_bin,
        timeout_ms,
        trust,
    })
}

/// Strictly parse paired `--write-builtin-manifest <PATH>` and
/// `--expected-builtin-sw-manifest-blake3 <HEX|absent>` flags for `verify-store-world-pcc`
/// (`R35 P1-1`), failing closed with `E_PCC_BUILTIN_MANIFEST_PIN_REQUIRED` if unpaired or
/// `E_PCC_BUILTIN_MANIFEST_PIN_MISMATCH` if malformed.
pub fn parse_builtin_sw_manifest_write_flags(
    rest: &[String],
) -> Result<(Option<PathBuf>, Option<String>), PccElfError> {
    let write_builtin_manifest =
        cli_arg_val_checked(rest, "--write-builtin-manifest")?.map(PathBuf::from);
    let expected_builtin_sw_manifest_blake3 =
        cli_arg_val_checked(rest, "--expected-builtin-sw-manifest-blake3")?;
    let _ = validate_builtin_sw_manifest_write_gate(
        write_builtin_manifest.as_deref(),
        expected_builtin_sw_manifest_blake3.as_deref(),
    )?;
    Ok((write_builtin_manifest, expected_builtin_sw_manifest_blake3))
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

/// Strictly parse `verify-leaf-pcc` arguments using `cli_arg_val_checked` on every value-taking
/// flag so trailing valueless flags (e.g. `--symbol foo --vaddr`) or duplicate singleton flags
/// ALWAYS fail closed with `E_USAGE` instead of silently selecting an alternate extraction policy
/// (R13 #5).
pub fn parse_verify_leaf_pcc_args(rest: &[String]) -> Result<VerifyLeafPccArgs, PccElfError> {
    let leaf_raw = cli_arg_val_checked(rest, "--leaf")?.ok_or_else(|| {
        PccElfError::new(
            "E_USAGE",
            "verify-leaf-pcc requires --leaf <resp_index_lf_avx512|fnv1a_hash_u8|bytes_eq_avx512|rfc1071_cksum_u8|virtio_rx_consume_validate|virtio_rx_recycle_avail|virtio_tx_reclaim_used|virtio_tx_submit_avail> --elf <PATH> (--vaddr <HEX_OR_DEC> | --symbol <SYM>) [--out <RECEIPT.json>] [--proof-dir <DIR>] [--olean-dir <DIR>] [--independent-kernel]",
        )
    })?;
    let leaf = LeafKernel::parse_cli(&leaf_raw)?;
    let elf_path = PathBuf::from(cli_arg_val_checked(rest, "--elf")?.ok_or_else(|| {
        PccElfError::new("E_USAGE", "verify-leaf-pcc requires --elf <PATH>")
    })?);
    let vaddr_arg = cli_arg_val_checked(rest, "--vaddr")?;
    let sym_arg = cli_arg_val_checked(rest, "--symbol")?;
    let target = match (vaddr_arg, sym_arg) {
        (Some(raw_v), None) => LeafElfTarget::Vaddr(parse_vaddr_dec_or_hex(&raw_v)?),
        (None, Some(sym)) => LeafElfTarget::Symbol(sym),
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
    let _ = validate_leaf_manifest_write_gate(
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
        None => DEFAULT_LEAF_LEAN_TIMEOUT_MS,
    };
    let trust = parse_lean_trust_options(rest)?;
    Ok(VerifyLeafPccArgs {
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

pub fn try_dispatch_pcc_cli(args: &[String]) -> bool {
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
        "certify-sw-base" => {
            let cargs = match parse_certify_sw_base_args(rest) {
                Ok(a) => a,
                Err(err) => {
                    let status = if err.code == "E_USAGE" {
                        "error"
                    } else {
                        "rejected"
                    };
                    println!(
                        "{}",
                        serde_json::json!({
                            "status": status,
                            "certified": false,
                            "error_code": err.code,
                            "error": err.message,
                        })
                    );
                    std::process::exit(2);
                }
            };
            match run_certify_sw_base(&cargs) {
                Ok(cert) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&cert).unwrap_or_default()
                    );
                }
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&serde_json::json!({
                            "status": "rejected",
                            "certified": false,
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
            let largs = match parse_verify_leaf_pcc_args(rest) {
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
                Ok(c) => c,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({
                            "status": "error",
                            "error_code": err.code,
                            "error": err.message,
                        })
                    );
                    std::process::exit(2);
                }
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
            let require_verified_slots =
                match parse_opt_usize_checked(rest, "--require-verified-slots") {
                    Ok(v) => v,
                    Err(err) => {
                        println!(
                            "{}",
                            serde_json::json!({"status":"error","passed":false,"error_code":err.code,"error":err.message})
                        );
                        std::process::exit(2);
                    }
                };
            let min_verified_exec_bytes =
                match parse_opt_u64_checked(rest, "--min-verified-exec-bytes") {
                    Ok(v) => v,
                    Err(err) => {
                        println!(
                            "{}",
                            serde_json::json!({"status":"error","passed":false,"error_code":err.code,"error":err.message})
                        );
                        std::process::exit(2);
                    }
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
        "verify-static-pvh-entry" => {
            let vargs = match parse_verify_static_pvh_entry_args(rest) {
                Ok(a) => a,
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
            match run_verify_static_pvh_entry(&vargs) {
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
                            "verified": false,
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
        "check-claim-registry" => {
            let cargs = match parse_check_claim_registry_args(rest) {
                Ok(a) => a,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({
                            "status": "error",
                            "passed": false,
                            "error_code": err.code,
                            "error": err.message,
                        })
                    );
                    std::process::exit(2);
                }
            };
            match run_check_claim_registry(&cargs) {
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
                            "passed": false,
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
        "verify-release-profile" => {
            let pargs = match parse_verify_release_profile_args(rest) {
                Ok(a) => a,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::json!({
                            "status": "error",
                            "passed": false,
                            "admitted": false,
                            "error_code": err.code,
                            "error": err.message,
                        })
                    );
                    std::process::exit(2);
                }
            };
            match run_verify_release_profile(&pargs) {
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
                            "passed": false,
                            "admitted": false,
                            "profile": pargs.profile.as_str(),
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
        "verify-lms-envelope" => {
            let largs = match parse_verify_lms_envelope_args(rest) {
                Ok(a) => a,
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&serde_json::json!({
                            "status": "error",
                            "verified": false,
                            "error_code": err.code,
                            "error": err.message,
                        }))
                        .unwrap_or_default()
                    );
                    std::process::exit(2);
                }
            };
            match run_verify_lms_envelope(&largs) {
                Ok(summary) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&summary).unwrap_or_default()
                    );
                }
                Err(err) => {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&serde_json::json!({
                            "status": "rejected",
                            "verified": false,
                            "kind": largs.kind.as_str(),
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
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcc_elf::{
        PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_SHA256,
        PINNED_LEAN_435_BINARY_SHA256, PINNED_NANODA_435_SHA256,
    };
    use crate::pcc_store_world::{
        StoreWorldExtractionMode, StoreWorldIndependentKernelReport, VerifyStoreWorldPccReceipt,
        PCC_STORE_WORLD_RECEIPT_SCHEMA, PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
    };
    use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes};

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
    fn r35_p1_1_and_p1_2_cli_manifest_flags_fail_closed_when_unpaired() {
        let to_args = |items: &[&str]| -> Vec<String> {
            items.iter().map(|s| (*s).to_string()).collect()
        };
        let pin_hex = blake3::hash(b"r35:cli:pin").to_hex().to_string();

        // P1-1: verify-store-world-pcc `--write-builtin-manifest` + `--expected-builtin-sw-manifest-blake3`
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

        // P1-2: verify-leaf-pcc `--write-leaf-manifest` + `--expected-leaf-manifest-blake3`
        assert_eq!(
            parse_verify_leaf_pcc_args(&to_args(&[
                "--leaf",
                "fnv1a_hash_u8",
                "--elf",
                "/tmp/a.elf",
                "--vaddr",
                "0x1000",
                "--write-leaf-manifest",
                "/tmp/leaf.json",
            ]))
            .expect_err("unpaired --write-leaf-manifest must fail")
            .code,
            "E_PCC_LEAF_MANIFEST_PIN_REQUIRED"
        );
        assert_eq!(
            parse_verify_leaf_pcc_args(&to_args(&[
                "--leaf",
                "fnv1a_hash_u8",
                "--elf",
                "/tmp/a.elf",
                "--vaddr",
                "0x1000",
                "--expected-leaf-manifest-blake3",
                "absent",
            ]))
            .expect_err("unpaired --expected-leaf-manifest-blake3 must fail")
            .code,
            "E_PCC_LEAF_MANIFEST_PIN_REQUIRED"
        );
        let leaf_args = parse_verify_leaf_pcc_args(&to_args(&[
            "--leaf",
            "fnv1a_hash_u8",
            "--elf",
            "/tmp/a.elf",
            "--vaddr",
            "0x1000",
            "--write-leaf-manifest",
            "/tmp/leaf.json",
            "--expected-leaf-manifest-blake3",
            &pin_hex,
        ]))
        .expect("paired --write-leaf-manifest flags parse");
        assert_eq!(leaf_args.write_leaf_manifest, Some(PathBuf::from("/tmp/leaf.json")));
        assert_eq!(leaf_args.expected_leaf_manifest_blake3.as_deref(), Some(pin_hex.as_str()));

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

    #[test]
    fn r3_certify_sw_base_cli_parses_and_fails_closed() {
        let missing = parse_certify_sw_base_args(&to_args(&[]))
            .expect_err("certify-sw-base without --cache-dir must fail closed");
        assert_eq!(missing.code, "E_USAGE");

        let dup = parse_certify_sw_base_args(&to_args(&[
            "--cache-dir",
            "/tmp/a",
            "--cache-dir",
            "/tmp/b",
        ]))
        .expect_err("duplicate --cache-dir must fail closed");
        assert_eq!(dup.code, "E_USAGE");

        let bad_timeout = parse_certify_sw_base_args(&to_args(&[
            "--cache-dir",
            "/tmp/a",
            "--timeout-ms",
            "nope",
        ]))
        .expect_err("non-numeric --timeout-ms must fail closed");
        assert_eq!(bad_timeout.code, "E_USAGE");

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
    fn p3_verify_static_pvh_entry_and_check_claim_registry_cli_parsers() {
        let parsed = parse_verify_static_pvh_entry_args(&to_args(&[
            "--elf",
            "unikernel.elf",
            "--vaddr",
            "0x100000",
            "--len",
            "64",
            "--generation",
            "3",
        ]))
        .expect("valid verify-static-pvh-entry args");
        assert_eq!(parsed.elf_path, PathBuf::from("unikernel.elf"));
        assert_eq!(parsed.vaddr, 0x10_0000);
        assert_eq!(parsed.len, 64);
        assert_eq!(parsed.generation, 3);
        assert_eq!(parsed.expected_blake3, None);

        let missing_len = parse_verify_static_pvh_entry_args(&to_args(&[
            "--elf",
            "unikernel.elf",
            "--vaddr",
            "0x100000",
        ]))
        .expect_err("missing --len must fail closed");
        assert_eq!(missing_len.code, "E_USAGE");

        let spec = format!(
            "{}:{}:{}:{}",
            "11".repeat(32),
            "22".repeat(32),
            "33".repeat(32),
            "44".repeat(32)
        );
        let parsed_reg = parse_check_claim_registry_args(&to_args(&[
            "--registry",
            "claims.json",
            "--require-kernel",
            &spec,
            "--out-adoc",
            "vault.adoc",
        ]))
        .expect("valid check-claim-registry args");
        assert_eq!(parsed_reg.registry_path, PathBuf::from("claims.json"));
        assert_eq!(parsed_reg.required_kernels.len(), 1);
        assert_eq!(parsed_reg.required_kernels[0].spec_id, [0x11u8; 32]);
        assert_eq!(parsed_reg.out_adoc_path, Some(PathBuf::from("vault.adoc")));

        let bad_kernel = parse_check_claim_registry_args(&to_args(&[
            "--registry",
            "claims.json",
            "--require-kernel",
            "not-4-parts",
        ]))
        .expect_err("malformed --require-kernel must fail closed");
        assert_eq!(bad_kernel.code, "E_USAGE");

        let prof_ok = parse_verify_release_profile_args(&to_args(&[
            "--profile",
            "r5-hw-nvme-connected",
            "--elf",
            "r5-hw.elf",
            "--require-live-replay",
            "--generation",
            "5",
        ]))
        .expect("valid verify-release-profile args");
        assert_eq!(prof_ok.profile, ReleaseProfile::R5HwNvmeConnected);
        assert_eq!(prof_ok.elf_path, PathBuf::from("r5-hw.elf"));
        assert!(prof_ok.require_live_replay);
        assert_eq!(prof_ok.generation, 5);

        let prof_full = parse_verify_release_profile_args(&to_args(&[
            "--profile",
            "r5-hw-full",
            "--elf",
            "r5-hw.elf",
        ]))
        .expect("r5-hw-full profile must parse");
        assert_eq!(prof_full.profile, ReleaseProfile::R5HwFull);
        assert!(!prof_full.require_live_replay);

        let prof_composed = parse_verify_release_profile_args(&to_args(&[
            "--profile",
            "r5-hw-composed-authorized-nvme",
            "--elf",
            "r5-hw-composed.elf",
            "--require-live-replay",
            "--generation",
            "9",
        ]))
        .expect("r5-hw-composed-authorized-nvme profile must parse");
        assert_eq!(
            prof_composed.profile,
            ReleaseProfile::R5HwComposedAuthorizedNvme
        );
        assert!(prof_composed.require_live_replay);
        assert_eq!(prof_composed.generation, 9);

        let prof_bad = parse_verify_release_profile_args(&to_args(&[
            "--profile",
            "unknown-profile",
            "--elf",
            "r5-hw.elf",
        ]))
        .expect_err("unknown profile must fail closed");
        assert_eq!(prof_bad.code, "E_USAGE");

        let prof_no_elf = parse_verify_release_profile_args(&to_args(&[
            "--profile",
            "r5-hw-nvme-connected",
        ]))
        .expect_err("missing --elf must fail closed");
        assert_eq!(prof_no_elf.code, "E_USAGE");

        let prof_param = parse_verify_release_profile_args(&to_args(&[
            "--profile",
            "r5-hw-authorized-nvme-submit",
            "--elf",
            "r5-hw-param.elf",
            "--candidate-nvme-ssa",
            "kernels/os/os_nvme_queue_v2.nssa",
            "--require-live-replay",
            "--generation",
            "11",
        ]))
        .expect("r5-hw-authorized-nvme-submit with --candidate-nvme-ssa must parse");
        assert_eq!(
            prof_param.profile,
            ReleaseProfile::R5HwAuthorizedNvmeSubmit
        );
        assert_eq!(
            prof_param.candidate_nvme_ssa_path,
            Some(PathBuf::from("kernels/os/os_nvme_queue_v2.nssa"))
        );
        assert!(prof_param.require_live_replay);
        assert_eq!(prof_param.generation, 11);

        let prof_param_missing_cand = parse_verify_release_profile_args(&to_args(&[
            "--profile",
            "r5-hw-authorized-nvme-submit",
            "--elf",
            "r5-hw-param.elf",
        ]))
        .expect_err("r5-hw-authorized-nvme-submit without --candidate-nvme-ssa MUST fail closed");
        assert_eq!(
            prof_param_missing_cand.code,
            crate::pcc_report::E_PROFILE_MISSING_CANDIDATE_SSA
        );

        let prof_param_dup_cand = parse_verify_release_profile_args(&to_args(&[
            "--profile",
            "r5-hw-authorized-nvme-submit",
            "--elf",
            "r5-hw-param.elf",
            "--candidate-nvme-ssa",
            "a.nssa",
            "--candidate-nvme-ssa",
            "b.nssa",
        ]))
        .expect_err("duplicate --candidate-nvme-ssa MUST fail closed");
        assert_eq!(prof_param_dup_cand.code, "E_USAGE");

        let prof_typo_flag = parse_verify_release_profile_args(&to_args(&[
            "--profile",
            "r5-hw-authorized-nvme-submit",
            "--elf",
            "r5-hw-param.elf",
            "--candidate-nvme-ssa",
            "a.nssa",
            "--require-live-reply",
        ]))
        .expect_err("unknown typo flag --require-live-reply MUST fail closed");
        assert_eq!(prof_typo_flag.code, "E_USAGE");

        let prof_dup_bool = parse_verify_release_profile_args(&to_args(&[
            "--profile",
            "r5-hw-composed-authorized-nvme",
            "--elf",
            "r5-hw-composed.elf",
            "--require-live-replay",
            "--require-live-replay",
        ]))
        .expect_err("duplicate --require-live-replay MUST fail closed");
        assert_eq!(prof_dup_bool.code, "E_USAGE");

        let prof_extra_pos = parse_verify_release_profile_args(&to_args(&[
            "--profile",
            "r5-hw-composed-authorized-nvme",
            "--elf",
            "r5-hw-composed.elf",
            "unexpected-positional",
        ]))
        .expect_err("unexpected positional argument MUST fail closed");
        assert_eq!(prof_extra_pos.code, "E_USAGE");

        let prof_cand_on_legacy = parse_verify_release_profile_args(&to_args(&[
            "--profile",
            "r5-hw-composed-authorized-nvme",
            "--elf",
            "r5-hw-composed.elf",
            "--candidate-nvme-ssa",
            "a.nssa",
        ]))
        .expect_err("--candidate-nvme-ssa on non-parametric profile MUST fail closed");
        assert_eq!(prof_cand_on_legacy.code, "E_USAGE");
    }

    #[test]
    fn verify_lms_envelope_cli_strict_allowlist_and_end_to_end_verification() {
        use crate::loader_image::{
            LMS_DOSSIER_APPROVAL_SCHEMA, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
        };
        use crate::pqc_lms::{
            canonical_approval_signing_message, encode_hex, LmsKeypair, E_LMS_ROOT_MISMATCH,
        };

        let mut kp = LmsKeypair::from_seed_deterministic(
            [0x11u8; 16],
            *blake3::hash(b"cli-verify-lms-envelope-seed").as_bytes(),
        );
        let pk_hex = kp.public_key().to_hex();
        assert_eq!(pk_hex.len(), 112);

        // 1. Unknown flag -> E_CLI_UNKNOWN_FLAG
        let unknown_err = parse_verify_lms_envelope_args(&to_args(&[
            "--kind",
            "raw",
            "--input",
            "env.json",
            "--pubkey-hex",
            &pk_hex,
            "--bogus-flag",
        ]))
        .expect_err("unknown flag MUST fail closed with E_CLI_UNKNOWN_FLAG");
        assert_eq!(unknown_err.code, E_CLI_UNKNOWN_FLAG);

        // 2. Missing required flag -> E_USAGE
        let missing_err = parse_verify_lms_envelope_args(&to_args(&[
            "--kind",
            "raw",
            "--input",
            "env.json",
        ]))
        .expect_err("missing --pubkey-hex MUST fail closed with E_USAGE");
        assert_eq!(missing_err.code, "E_USAGE");

        // 3. Invalid --kind -> E_USAGE
        let bad_kind = parse_verify_lms_envelope_args(&to_args(&[
            "--kind",
            "bogus",
            "--input",
            "env.json",
            "--pubkey-hex",
            &pk_hex,
        ]))
        .expect_err("invalid --kind MUST fail closed with E_USAGE");
        assert_eq!(bad_kind.code, "E_USAGE");

        // 4. End-to-end --kind raw (valid + 1-bit tamper)
        let tmp_dir = std::env::temp_dir().join(format!(
            "noble-pcc-lms-cli-test-{}",
            std::process::id()
        ));
        let _ = std::fs::create_dir_all(&tmp_dir);

        let raw_msg = b"CNSA 2.0 CLI Raw LMS Payload";
        let raw_sig = kp
            .sign_lms_message_for_key(2, [0x22u8; 32], raw_msg)
            .expect("sign raw");
        let raw_path = tmp_dir.join("raw.json");
        std::fs::write(
            &raw_path,
            serde_json::json!({
                "msg_hex": encode_hex(raw_msg),
                "sig_hex": raw_sig.to_hex(),
            })
            .to_string(),
        )
        .expect("write raw.json");

        let parsed_raw = parse_verify_lms_envelope_args(&to_args(&[
            "--kind",
            "raw",
            "--input",
            raw_path.to_str().unwrap(),
            "--pubkey-hex",
            &pk_hex,
        ]))
        .expect("parse raw args");
        let ok_raw = run_verify_lms_envelope(&parsed_raw).expect("valid raw MUST pass");
        assert_eq!(ok_raw["verified"], serde_json::json!(true));
        assert_eq!(ok_raw["kind"], serde_json::json!("raw"));

        // Tamper 1 bit in raw msg -> E_LMS_ROOT_MISMATCH
        let mut tampered_msg = raw_msg.to_vec();
        tampered_msg[0] ^= 0x01;
        let bad_raw_path = tmp_dir.join("raw_bad.json");
        std::fs::write(
            &bad_raw_path,
            serde_json::json!({
                "msg_hex": encode_hex(&tampered_msg),
                "sig_hex": raw_sig.to_hex(),
            })
            .to_string(),
        )
        .expect("write raw_bad.json");
        let mut bad_raw_args = parsed_raw.clone();
        bad_raw_args.input_path = bad_raw_path.clone();
        assert_eq!(
            run_verify_lms_envelope(&bad_raw_args).unwrap_err().code,
            E_LMS_ROOT_MISMATCH
        );

        // 5. End-to-end --kind approval (valid, partial-pin honesty, full-pin honesty, cross-kind reject)
        let dossier_b3 = *blake3::hash(b"cli-approval-dossier").as_bytes();
        let spec_id = *blake3::hash(b"cli-approval-spec").as_bytes();
        let contract_id = *blake3::hash(b"cli-approval-contract").as_bytes();
        let abi_id = *blake3::hash(b"cli-approval-abi").as_bytes();
        let dossier_b3_hex = blake3::Hash::from_bytes(dossier_b3).to_hex().to_string();
        let spec_id_hex = blake3::Hash::from_bytes(spec_id).to_hex().to_string();
        let contract_id_hex = blake3::Hash::from_bytes(contract_id).to_hex().to_string();
        let abi_id_hex = blake3::Hash::from_bytes(abi_id).to_hex().to_string();
        let app_msg = canonical_approval_signing_message(
            &dossier_b3,
            &spec_id,
            &contract_id,
            &abi_id,
            "Britton",
            "2026-12-08T02:26:00Z",
        )
        .expect("canonical approval signing message");
        let app_sig = kp
            .sign_lms_message_for_key(9, [0x44u8; 32], &app_msg)
            .expect("sign approval");
        let app_path = tmp_dir.join("approval.json");
        std::fs::write(
            &app_path,
            serde_json::json!({
                "schema": LMS_DOSSIER_APPROVAL_SCHEMA,
                "dossier_blake3": dossier_b3_hex,
                "spec_id": spec_id_hex,
                "contract_id": contract_id_hex,
                "abi_id": abi_id_hex,
                "approved_by": "Britton",
                "approved_at_utc": "2026-12-08T02:26:00Z",
                "signature_kind": LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
                "lms_signature_hex": app_sig.to_hex(),
            })
            .to_string(),
        )
        .expect("write approval.json");

        // Zero pins -> all_expected_pins_supplied == false, pinned_fields == []
        let app_args = parse_verify_lms_envelope_args(&to_args(&[
            "--kind",
            "approval",
            "--input",
            app_path.to_str().unwrap(),
            "--pubkey-hex",
            &pk_hex,
        ]))
        .expect("parse approval args");
        let ok_app = run_verify_lms_envelope(&app_args).expect("valid approval MUST pass");
        assert_eq!(ok_app["verified"], serde_json::json!(true));
        assert_eq!(ok_app["kind"], serde_json::json!("approval"));
        assert_eq!(ok_app["all_expected_pins_supplied"], serde_json::json!(false));
        assert_eq!(ok_app["pinned_fields"], serde_json::json!([]));

        // Partial pins (2 of 4) -> all_expected_pins_supplied == false, exact pinned_fields
        let app_partial_args = parse_verify_lms_envelope_args(&to_args(&[
            "--kind",
            "approval",
            "--input",
            app_path.to_str().unwrap(),
            "--pubkey-hex",
            &pk_hex,
            "--expected-dossier-blake3",
            &dossier_b3_hex,
            "--expected-abi-id",
            &abi_id_hex,
        ]))
        .expect("parse partial approval args");
        let ok_app_partial =
            run_verify_lms_envelope(&app_partial_args).expect("partial-pin approval MUST pass");
        assert_eq!(
            ok_app_partial["all_expected_pins_supplied"],
            serde_json::json!(false)
        );
        assert_eq!(
            ok_app_partial["pinned_fields"],
            serde_json::json!(["dossier_blake3", "abi_id"])
        );

        // Full pins (4 of 4) -> all_expected_pins_supplied == true
        let app_full_args = parse_verify_lms_envelope_args(&to_args(&[
            "--kind",
            "approval",
            "--input",
            app_path.to_str().unwrap(),
            "--pubkey-hex",
            &pk_hex,
            "--expected-dossier-blake3",
            &dossier_b3_hex,
            "--expected-spec-id",
            &spec_id_hex,
            "--expected-contract-id",
            &contract_id_hex,
            "--expected-abi-id",
            &abi_id_hex,
        ]))
        .expect("parse full approval args");
        let ok_app_full =
            run_verify_lms_envelope(&app_full_args).expect("full-pin approval MUST pass");
        assert_eq!(
            ok_app_full["all_expected_pins_supplied"],
            serde_json::json!(true)
        );
        assert_eq!(
            ok_app_full["pinned_fields"],
            serde_json::json!(["dossier_blake3", "spec_id", "contract_id", "abi_id"])
        );

        // 6. Strict per-kind cross-flag rejection -> E_CLI_UNKNOWN_FLAG
        let zero64 = "00".repeat(32);
        for (kind_str, forbidden_flag) in [
            ("raw", "--expected-dossier-blake3"),
            ("raw", "--expected-spec-id"),
            ("raw", "--expected-contract-id"),
            ("raw", "--expected-abi-id"),
            ("raw", "--expected-artifact-blake3"),
            ("raw", "--expected-claim-id"),
            ("approval", "--expected-artifact-blake3"),
            ("approval", "--expected-claim-id"),
            ("receipt", "--expected-dossier-blake3"),
            ("receipt", "--expected-spec-id"),
            ("receipt", "--expected-contract-id"),
            ("receipt", "--expected-abi-id"),
        ] {
            let err = parse_verify_lms_envelope_args(&to_args(&[
                "--kind",
                kind_str,
                "--input",
                "env.json",
                "--pubkey-hex",
                &pk_hex,
                forbidden_flag,
                &zero64,
            ]))
            .expect_err("cross-kind expected flag MUST fail closed with E_CLI_UNKNOWN_FLAG");
            assert_eq!(
                err.code, E_CLI_UNKNOWN_FLAG,
                "kind={kind_str} flag={forbidden_flag} err={err}"
            );
        }

        // 7. End-to-end --kind receipt (valid, partial/full pin honesty, tampered receipt, tampered sig, pin mismatch)
        use crate::pqc_lms::canonical_receipt_signing_message;
        use crate::release::receipt::{
            LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA, RELEASE_RECEIPT_DIGEST_DOMAIN,
            RELEASE_RECEIPT_SCHEMA,
        };
        let policy = ReleasePolicy::pinned_435();
        let artifact = *blake3::hash(b"cli-receipt-artifact-v1").as_bytes();
        let claim = *blake3::hash(b"cli-receipt-claim-v1").as_bytes();
        let artifact_hex = blake3::Hash::from_bytes(artifact).to_hex().to_string();
        let claim_hex = blake3::Hash::from_bytes(claim).to_hex().to_string();
        let source_hex = blake3::hash(b"cli-receipt-source").to_hex().to_string();
        let base_hex = blake3::hash(b"cli-receipt-base").to_hex().to_string();
        let export_hex = blake3::hash(b"cli-receipt-export").to_hex().to_string();
        let axioms = vec!["propext".to_string(), "Quot.sound".to_string()];

        let mut h = blake3::Hasher::new();
        h.update(RELEASE_RECEIPT_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        for field in [
            RELEASE_RECEIPT_SCHEMA,
            "store_world",
            policy.expected_trust_model.as_str(),
            artifact_hex.as_str(),
            claim_hex.as_str(),
            source_hex.as_str(),
            base_hex.as_str(),
            export_hex.as_str(),
            policy.expected_lean_binary_sha256.as_str(),
            policy.expected_libleanshared_sha256.as_str(),
            policy.expected_leanexport_sha256.as_str(),
            policy.expected_nanoda_sha256.as_str(),
            policy.expected_con_ron_sha256.as_str(),
            policy.expected_leanchecker_paranoid_sha256.as_str(),
        ] {
            h.update(&(field.len() as u64).to_le_bytes());
            h.update(field.as_bytes());
            h.update(&[0u8]);
        }
        h.update(&policy.required_nanoda_stack_size_bytes.to_le_bytes());
        h.update(&(42u64).to_le_bytes());
        h.update(&(axioms.len() as u64).to_le_bytes());
        for ax in &axioms {
            h.update(&(ax.len() as u64).to_le_bytes());
            h.update(ax.as_bytes());
            h.update(&[0u8]);
        }
        let receipt_b3_bytes = *h.finalize().as_bytes();
        let receipt_b3_hex = blake3::Hash::from_bytes(receipt_b3_bytes)
            .to_hex()
            .to_string();

        let make_receipt_envelope_json = |con_ron_decls: usize, sig_hex: &str| {
            serde_json::json!({
                "schema": LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA,
                "signature_kind": LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
                "receipt": {
                    "schema": RELEASE_RECEIPT_SCHEMA,
                    "subject_kind": "store_world",
                    "trust_model": policy.expected_trust_model,
                    "artifact_blake3": artifact_hex,
                    "claim_id": claim_hex,
                    "source_closure_blake3": source_hex,
                    "base_closure_blake3": base_hex,
                    "export_blake3": export_hex,
                    "lean_binary_sha256": policy.expected_lean_binary_sha256,
                    "libleanshared_sha256": policy.expected_libleanshared_sha256,
                    "leanexport_sha256": policy.expected_leanexport_sha256,
                    "nanoda_sha256": policy.expected_nanoda_sha256,
                    "nanoda_stack_size_bytes": policy.required_nanoda_stack_size_bytes,
                    "con_ron_sha256": policy.expected_con_ron_sha256,
                    "con_ron_declarations_checked": con_ron_decls,
                    "leanchecker_paranoid_sha256": policy.expected_leanchecker_paranoid_sha256,
                    "axioms": axioms,
                    "receipt_blake3": receipt_b3_hex,
                },
                "lms_signature_hex": sig_hex,
            })
            .to_string()
        };

        let rec_msg = canonical_receipt_signing_message(&receipt_b3_bytes, &artifact, &claim);
        let rec_sig = kp
            .sign_lms_message_for_key(12, [0x55u8; 32], &rec_msg)
            .expect("sign receipt");
        let rec_sig_hex = rec_sig.to_hex();
        let rec_path = tmp_dir.join("receipt.json");
        std::fs::write(&rec_path, make_receipt_envelope_json(42, &rec_sig_hex))
            .expect("write receipt.json");

        // Zero pins -> all_expected_pins_supplied == false, pinned_fields == []
        let rec_zero_args = parse_verify_lms_envelope_args(&to_args(&[
            "--kind",
            "receipt",
            "--input",
            rec_path.to_str().unwrap(),
            "--pubkey-hex",
            &pk_hex,
        ]))
        .expect("parse zero-pin receipt args");
        let ok_rec_zero =
            run_verify_lms_envelope(&rec_zero_args).expect("zero-pin receipt MUST pass");
        assert_eq!(ok_rec_zero["verified"], serde_json::json!(true));
        assert_eq!(
            ok_rec_zero["all_expected_pins_supplied"],
            serde_json::json!(false)
        );
        assert_eq!(ok_rec_zero["pinned_fields"], serde_json::json!([]));

        // Partial pin (1 of 2) -> all_expected_pins_supplied == false, pinned_fields == ["artifact_blake3"]
        let rec_partial_args = parse_verify_lms_envelope_args(&to_args(&[
            "--kind",
            "receipt",
            "--input",
            rec_path.to_str().unwrap(),
            "--pubkey-hex",
            &pk_hex,
            "--expected-artifact-blake3",
            &artifact_hex,
        ]))
        .expect("parse partial receipt args");
        let ok_rec_partial =
            run_verify_lms_envelope(&rec_partial_args).expect("partial-pin receipt MUST pass");
        assert_eq!(ok_rec_partial["verified"], serde_json::json!(true));
        assert_eq!(ok_rec_partial["kind"], serde_json::json!("receipt"));
        assert_eq!(ok_rec_partial["live_replayed"], serde_json::json!(false));
        assert_eq!(
            ok_rec_partial["offline_non_live_authentication"],
            serde_json::json!(true)
        );
        assert_eq!(
            ok_rec_partial["all_expected_pins_supplied"],
            serde_json::json!(false)
        );
        assert_eq!(
            ok_rec_partial["pinned_fields"],
            serde_json::json!(["artifact_blake3"])
        );

        // Full pin (2 of 2) -> all_expected_pins_supplied == true
        let rec_full_args = parse_verify_lms_envelope_args(&to_args(&[
            "--kind",
            "receipt",
            "--input",
            rec_path.to_str().unwrap(),
            "--pubkey-hex",
            &pk_hex,
            "--expected-artifact-blake3",
            &artifact_hex,
            "--expected-claim-id",
            &claim_hex,
        ]))
        .expect("parse full receipt args");
        let ok_rec_full =
            run_verify_lms_envelope(&rec_full_args).expect("full-pin receipt MUST pass");
        assert_eq!(
            ok_rec_full["all_expected_pins_supplied"],
            serde_json::json!(true)
        );
        assert_eq!(
            ok_rec_full["pinned_fields"],
            serde_json::json!(["artifact_blake3", "claim_id"])
        );

        // Pin mismatch rejection (wrong --expected-claim-id and wrong --expected-artifact-blake3)
        let rec_claim_mismatch = parse_verify_lms_envelope_args(&to_args(&[
            "--kind",
            "receipt",
            "--input",
            rec_path.to_str().unwrap(),
            "--pubkey-hex",
            &pk_hex,
            "--expected-artifact-blake3",
            &artifact_hex,
            "--expected-claim-id",
            &zero64,
        ]))
        .expect("parse claim-mismatch receipt args");
        assert_eq!(
            run_verify_lms_envelope(&rec_claim_mismatch)
                .expect_err("mismatched --expected-claim-id MUST fail closed")
                .code,
            "E_RELEASE_RECEIPT_CLAIM_MISMATCH"
        );
        let rec_artifact_mismatch = parse_verify_lms_envelope_args(&to_args(&[
            "--kind",
            "receipt",
            "--input",
            rec_path.to_str().unwrap(),
            "--pubkey-hex",
            &pk_hex,
            "--expected-artifact-blake3",
            &zero64,
            "--expected-claim-id",
            &claim_hex,
        ]))
        .expect("parse artifact-mismatch receipt args");
        assert_eq!(
            run_verify_lms_envelope(&rec_artifact_mismatch)
                .expect_err("mismatched --expected-artifact-blake3 MUST fail closed")
                .code,
            "E_RELEASE_RECEIPT_ARTIFACT_MISMATCH"
        );

        // Tampered receipt digest rejection
        let bad_rec_path = tmp_dir.join("receipt_tampered.json");
        std::fs::write(&bad_rec_path, make_receipt_envelope_json(999, &rec_sig_hex))
            .expect("write receipt_tampered.json");
        let mut bad_rec_args = rec_full_args.clone();
        bad_rec_args.input_path = bad_rec_path;
        assert_eq!(
            run_verify_lms_envelope(&bad_rec_args).unwrap_err().code,
            "E_RELEASE_RECEIPT_TAMPERED"
        );

        // Tampered signature rejection (flip 1 bit in lms_signature_hex)
        let mut tampered_sig_bytes = rec_sig.to_bytes();
        tampered_sig_bytes[1132] ^= 0x01;
        let bad_sig_path = tmp_dir.join("receipt_bad_sig.json");
        std::fs::write(
            &bad_sig_path,
            make_receipt_envelope_json(42, &encode_hex(&tampered_sig_bytes)),
        )
        .expect("write receipt_bad_sig.json");
        let mut bad_sig_args = rec_full_args;
        bad_sig_args.input_path = bad_sig_path;
        assert_eq!(
            run_verify_lms_envelope(&bad_sig_args).unwrap_err().code,
            E_LMS_ROOT_MISMATCH
        );

        let _ = std::fs::remove_dir_all(&tmp_dir);
    }
}
