//! Shared CLI dispatcher for all trusted `noble-pcc` verification and refinement-store commands.
//!
//! Invoked directly by the `noble-pcc` binary and delegated to by `noble-lower` for backward-
//! compatible invocation of PCC verification subcommands.

use std::path::PathBuf;

use crate::loader_image::{
    verify_lms_signed_dossier_approval, UntrustedLmsDossierApproval,
};
use crate::pcc_elf::{
    parse_expected_olean_blake3_csv, LeanTrustOptions, PccElfError, DEFAULT_LEAN_BIN,
    DEFAULT_PROOF_DIR,
};
use crate::pqc_lms::{
    decode_hex, verify_lms_signature, LmsPublicKey, LmsSignature,
};
use crate::release::check::decode_hex_32;
use crate::release::receipt::{
    verify_lms_signed_release_receipt, ReleasePolicy, UntrustedLmsSignedReceiptEnvelope,
};
use crate::pcc_leaf::parse_vaddr_dec_or_hex;
use crate::refinement_store::parse_u64_dec_or_hex;
use crate::pcc_store_world::{
    run_certify_sw_base, validate_builtin_sw_manifest_write_gate, CertifySwBaseArgs,
    DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS,
};
use crate::pcc_report::{
    parse_require_kernel_spec, run_check_claim_registry, run_verify_release_profile,
    run_verify_static_pvh_entry, CheckClaimRegistryArgs, ReleaseProfile, VerifyReleaseProfileArgs,
    VerifyStaticPvhEntryArgs, E_PROFILE_MISSING_CANDIDATE_SSA,
};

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

pub fn parse_opt_u64_checked(args: &[String], flag: &str) -> Result<Option<u64>, PccElfError> {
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


fn req_cli_arg(rest: &[String], flag: &str, usage: &str) -> Result<String, PccElfError> {
    cli_arg_val_checked(rest, flag)?
        .ok_or_else(|| PccElfError::new("E_USAGE", usage))
}

fn check_flag_allowlist(
    rest: &[String],
    cmd: &str,
    value_flags: &[&str],
    bool_flags: &[&str],
    unknown_code: &str,
) -> Result<(), PccElfError> {
    let mut seen_bools: std::collections::BTreeSet<&str> = std::collections::BTreeSet::new();
    let mut idx = 0usize;
    while idx < rest.len() {
        let tok = rest[idx].as_str();
        if value_flags.contains(&tok) {
            if idx + 1 >= rest.len() {
                return Err(PccElfError::new(
                    "E_USAGE",
                    format!("{cmd}: flag `{tok}` requires a value"),
                ));
            }
            idx += 2;
        } else if bool_flags.contains(&tok) {
            if !seen_bools.insert(tok) {
                return Err(PccElfError::new(
                    "E_USAGE",
                    format!("{cmd}: duplicate flag `{tok}`"),
                ));
            }
            idx += 1;
        } else {
            return Err(PccElfError::new(
                unknown_code,
                format!("{cmd}: unknown or unexpected argument `{tok}`"),
            ));
        }
    }
    Ok(())
}

/// Strictly parse `noble-pcc verify-static-pvh-entry` CLI flags.
pub fn parse_verify_static_pvh_entry_args(
    rest: &[String],
) -> Result<VerifyStaticPvhEntryArgs, PccElfError> {
    let elf_path = PathBuf::from(req_cli_arg(
        rest,
        "--elf",
        "verify-static-pvh-entry requires --elf <PATH> --vaddr <HEX_OR_DEC> --len <U64> [--expected-blake3 <64-HEX>] [--generation <U64>]",
    )?);
    let vaddr = parse_vaddr_dec_or_hex(&req_cli_arg(
        rest,
        "--vaddr",
        "verify-static-pvh-entry requires --vaddr <HEX_OR_DEC>",
    )?)?;
    let len_raw = req_cli_arg(rest, "--len", "verify-static-pvh-entry requires --len <U64>")?;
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
    let registry_path = PathBuf::from(req_cli_arg(
        rest,
        "--registry",
        "check-claim-registry requires --registry <JSON_PATH> [--require-kernel <spec_id:contract_id:ssa_b3:artifact_b3>]... [--out-adoc <PATH>]",
    )?);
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
    check_flag_allowlist(rest, "verify-release-profile", VALUE_FLAGS, BOOL_FLAGS, "E_USAGE")?;

    let profile = ReleaseProfile::parse_cli(&req_cli_arg(
        rest,
        "--profile",
        "verify-release-profile requires --profile <r5-hw-nvme-connected|r5-hw-full|r5-hw-composed-authorized-nvme|r5-hw-authorized-nvme-submit> --elf <PATH> [--require-live-replay] [--ssa <PATH>] [--candidate-nvme-ssa <PATH>] [--proof-dir <DIR>] [--lean-bin <PATH>] [--olean-dir <DIR>] [--timeout-ms <MS>] [--generation <U64>]",
    )?)?;
    let elf_path = PathBuf::from(req_cli_arg(
        rest,
        "--elf",
        "verify-release-profile requires --elf <PATH>",
    )?);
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

    check_flag_allowlist(
        rest,
        "verify-lms-envelope",
        VALUE_FLAGS,
        &[],
        E_CLI_UNKNOWN_FLAG,
    )?;

    let kind = VerifyLmsEnvelopeKind::parse_cli(&req_cli_arg(
        rest,
        "--kind",
        "verify-lms-envelope requires --kind <approval|receipt|raw> --input <JSON> --pubkey-hex <112_HEX>",
    )?)?;
    let input_path = PathBuf::from(req_cli_arg(
        rest,
        "--input",
        "verify-lms-envelope requires --input <JSON>",
    )?);
    let pubkey_hex = req_cli_arg(
        rest,
        "--pubkey-hex",
        "verify-lms-envelope requires --pubkey-hex <112_HEX>",
    )?;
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


fn cli_exit_json(
    status: &str,
    bool_keys: &[&str],
    extra: &[(&str, &str)],
    err: &PccElfError,
    include_lean_details: bool,
    pretty: bool,
    exit_code: i32,
) -> ! {
    let mut obj = serde_json::Map::new();
    obj.insert("status".to_string(), serde_json::json!(status));
    for &k in bool_keys {
        obj.insert(k.to_string(), serde_json::json!(false));
    }
    for &(k, v) in extra {
        obj.insert(k.to_string(), serde_json::json!(v));
    }
    obj.insert("error_code".to_string(), serde_json::json!(err.code));
    obj.insert("error".to_string(), serde_json::json!(err.message));
    if include_lean_details {
        obj.insert("lean_ms".to_string(), serde_json::json!(err.lean_ms.unwrap_or(0)));
        obj.insert("axioms".to_string(), serde_json::json!(err.axioms));
        obj.insert("lean_output".to_string(), serde_json::json!(err.lean_output));
    }
    let val = serde_json::Value::Object(obj);
    if pretty {
        println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default());
    } else {
        println!("{val}");
    }
    std::process::exit(exit_code);
}

fn cli_print_ok<T: serde::Serialize>(val: &T) {
    println!("{}", serde_json::to_string_pretty(val).unwrap_or_default());
}

pub fn try_dispatch_pcc_cli(args: &[String]) -> bool {
    let Some(sub) = args.get(1).map(String::as_str) else {
        return false;
    };
    let rest = &args[2..];

    match sub {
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
        "certify-sw-base" => {
            let cargs = parse_certify_sw_base_args(rest).unwrap_or_else(|err| {
                let st = if err.code == "E_USAGE" { "error" } else { "rejected" };
                cli_exit_json(st, &["certified"], &[], &err, false, false, 2)
            });
            match run_certify_sw_base(&cargs) {
                Ok(cert) => cli_print_ok(&cert),
                Err(err) => cli_exit_json("rejected", &["certified"], &[], &err, true, true, 1),
            }
            true
        }
        "verify-leaf-pcc" => {
            cli_exit_json(
                "error",
                &["verified"],
                &[],
                &PccElfError::new(
                    "E_USAGE",
                    "legacy `verify-leaf-pcc` CLI lives in `noble-pcc-legacy verify-leaf-pcc` (use `ReleaseChecker::certify_leaf` for library calls)",
                ),
                false,
                false,
                2,
            );
        }
        "verify-static-pvh-entry" => {
            let vargs = parse_verify_static_pvh_entry_args(rest)
                .unwrap_or_else(|err| cli_exit_json("error", &["verified"], &[], &err, false, false, 2));
            match run_verify_static_pvh_entry(&vargs) {
                Ok(report) => cli_print_ok(&report),
                Err(err) => cli_exit_json("rejected", &["verified"], &[], &err, false, true, 1),
            }
            true
        }
        "check-claim-registry" => {
            let cargs = parse_check_claim_registry_args(rest)
                .unwrap_or_else(|err| cli_exit_json("error", &["passed"], &[], &err, false, false, 2));
            match run_check_claim_registry(&cargs) {
                Ok(report) => cli_print_ok(&report),
                Err(err) => cli_exit_json("rejected", &["passed"], &[], &err, false, true, 1),
            }
            true
        }
        "verify-release-profile" => {
            let pargs = parse_verify_release_profile_args(rest).unwrap_or_else(|err| {
                cli_exit_json("error", &["passed", "admitted"], &[], &err, false, false, 2)
            });
            match run_verify_release_profile(&pargs) {
                Ok(report) => cli_print_ok(&report),
                Err(err) => cli_exit_json(
                    "rejected",
                    &["passed", "admitted"],
                    &[("profile", pargs.profile.as_str())],
                    &err,
                    false,
                    true,
                    1,
                ),
            }
            true
        }
        "verify-lms-envelope" => {
            let largs = parse_verify_lms_envelope_args(rest)
                .unwrap_or_else(|err| cli_exit_json("error", &["verified"], &[], &err, false, true, 2));
            match run_verify_lms_envelope(&largs) {
                Ok(summary) => cli_print_ok(&summary),
                Err(err) => cli_exit_json(
                    "rejected",
                    &["verified"],
                    &[("kind", largs.kind.as_str())],
                    &err,
                    false,
                    true,
                    1,
                ),
            }
            true
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;


    fn to_args(slice: &[&str]) -> Vec<String> {
        slice.iter().map(|s| (*s).to_string()).collect()
    }


    #[test]
    fn r35_p1_1_and_p1_2_cli_manifest_flags_fail_closed_when_unpaired() {
        let to_args = |items: &[&str]| -> Vec<String> {
            items.iter().map(|s| (*s).to_string()).collect()
        };
        let _pin_hex = blake3::hash(b"r35:cli:pin").to_hex().to_string();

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
