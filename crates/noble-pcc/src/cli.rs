//! Shared CLI dispatcher for trusted `noble-pcc` verification commands.

use std::path::PathBuf;

use crate::strict_json::{parse_strict_json_object, StrictJsonError};

use crate::loader_image::{verify_lms_signed_dossier_approval, UntrustedLmsDossierApproval};
use crate::pcc_elf::{
    parse_expected_olean_blake3_csv, LeanTrustOptions, PccElfError,
};
use crate::pcc_report::{
    parse_require_kernel_spec, run_check_claim_registry, run_verify_static_pvh_entry,
    CheckClaimRegistryArgs, VerifyStaticPvhEntryArgs,
};
use crate::pqc_lms::{decode_hex, verify_lms_signature, LmsPublicKey, LmsSignature};
use crate::release::boundary_ledger::{
    audit_untrusted_receipt_offline, OfflineBoundaryAuditReport, VermilionCoreBoundarySummary,
    E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY, E_BOUNDARY_LEDGER_INVALID_JSON,
    E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD,
};
use crate::release::check::decode_hex_32;
use crate::release::receipt::{
    verify_lms_signed_release_receipt, ReleasePolicy, UntrustedLmsSignedReceiptEnvelope, UntrustedReceipt,
};

fn collect_flag_vals(args: &[String], flag: &str, singleton: bool) -> Result<Vec<String>, PccElfError> {
    let mut vals = Vec::with_capacity(args.len() / 2);
    let mut i = 0usize;
    while i < args.len() {
        if args[i] == flag {
            let Some(val) = args.get(i.saturating_add(1)) else {
                return Err(PccElfError::new("E_USAGE", format!("{flag} requires a value")));
            };
            if val.trim().is_empty() || val.starts_with("--") {
                return Err(PccElfError::new("E_USAGE", format!("{flag} requires a non-flag value, got `{val}`")));
            }
            if singleton && !vals.is_empty() {
                return Err(PccElfError::new("E_USAGE", format!("duplicate singleton flag {flag}")));
            }
            vals.push(val.clone());
            i = i.saturating_add(2);
        } else {
            i = i.saturating_add(1);
        }
    }
    Ok(vals)
}

pub fn cli_arg_val_checked(args: &[String], flag: &str) -> Result<Option<String>, PccElfError> {
    Ok(collect_flag_vals(args, flag, true)?.into_iter().next())
}

pub fn cli_arg_vals(args: &[String], flag: &str) -> Result<Vec<String>, String> {
    collect_flag_vals(args, flag, false).map_err(|e| e.message)
}

pub fn cli_has_flag(args: &[String], flag: &str) -> bool {
    args.iter().any(|a| a == flag)
}

pub fn parse_opt_u64_checked(args: &[String], flag: &str) -> Result<Option<u64>, PccElfError> {
    cli_arg_val_checked(args, flag)?.map(|raw| {
        raw.trim().parse::<u64>()
            .map_err(|_| PccElfError::new("E_USAGE", format!("invalid {flag} `{raw}` (expected non-negative u64)")))
    }).transpose()
}

pub fn parse_lean_trust_options(args: &[String]) -> Result<LeanTrustOptions, PccElfError> {
    let expected_olean_blake3 = match cli_arg_val_checked(args, "--expected-olean-blake3")? {
        Some(raw) => parse_expected_olean_blake3_csv(&raw)?,
        None => std::collections::BTreeMap::new(),
    };
    Ok(LeanTrustOptions {
        expected_lean_blake3: cli_arg_val_checked(args, "--expected-lean-blake3")?,
        expected_libleanshared_blake3: cli_arg_val_checked(args, "--expected-libleanshared-blake3")?,
        expected_lean_sha256: cli_arg_val_checked(args, "--expected-lean-sha256")?,
        expected_libleanshared_sha256: cli_arg_val_checked(args, "--expected-libleanshared-sha256")?,
        allow_unpinned_lean: cli_has_flag(args, "--allow-unpinned-lean"),
        allow_unpinned_semantics: cli_has_flag(args, "--allow-unpinned-semantics"),
        expected_source_closure: cli_arg_val_checked(args, "--expected-source-closure")?,
        expected_olean_blake3,
        require_pinned_oleans: cli_has_flag(args, "--require-pinned-oleans"),
        allow_unpinned_base_cache: cli_has_flag(args, "--allow-unpinned-base-cache"),
    })
}

fn req_cli_arg(rest: &[String], flag: &str, usage: &str) -> Result<String, PccElfError> {
    cli_arg_val_checked(rest, flag)?.ok_or_else(|| PccElfError::new("E_USAGE", usage))
}

pub fn check_flag_allowlist(
    rest: &[String], cmd: &str, value_flags: &[&str], bool_flags: &[&str], unknown_code: &str,
) -> Result<(), PccElfError> {
    let mut seen_bools = std::collections::BTreeSet::new();
    let mut idx = 0usize;
    while idx < rest.len() {
        let tok = rest[idx].as_str();
        if value_flags.contains(&tok) {
            if idx.saturating_add(1) >= rest.len() {
                return Err(PccElfError::new("E_USAGE", format!("{cmd}: flag `{tok}` requires a value")));
            }
            idx = idx.saturating_add(2);
        } else if bool_flags.contains(&tok) {
            if !seen_bools.insert(tok) {
                return Err(PccElfError::new("E_USAGE", format!("{cmd}: duplicate flag `{tok}`")));
            }
            idx = idx.saturating_add(1);
        } else {
            return Err(PccElfError::new(unknown_code, format!("{cmd}: unknown or unexpected argument `{tok}`")));
        }
    }
    Ok(())
}

pub fn parse_vaddr_dec_or_hex(raw: &str) -> Result<u64, PccElfError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(PccElfError::new("E_USAGE", "--vaddr must be non-empty"));
    }
    let parsed = match trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
        Some(hex) => u64::from_str_radix(hex, 16),
        None => trimmed.parse::<u64>(),
    };
    parsed.map_err(|_| {
        PccElfError::new("E_USAGE", format!("invalid --vaddr `{raw}` (expected decimal or 0x... hexadecimal u64)"))
    })
}

pub fn parse_verify_static_pvh_entry_args(rest: &[String]) -> Result<VerifyStaticPvhEntryArgs, PccElfError> {
    check_flag_allowlist(rest, "verify-static-pvh-entry", &["--elf", "--vaddr", "--len", "--expected-blake3", "--generation"], &[], E_CLI_UNKNOWN_FLAG)?;
    let elf_path = PathBuf::from(req_cli_arg(
        rest, "--elf",
        "verify-static-pvh-entry requires --elf <PATH> --vaddr <HEX_OR_DEC> --len <U64> [--expected-blake3 <64-HEX>] [--generation <U64>]",
    )?);
    let vaddr = parse_vaddr_dec_or_hex(&req_cli_arg(rest, "--vaddr", "verify-static-pvh-entry requires --vaddr <HEX_OR_DEC>")?)?;
    let len_raw = req_cli_arg(rest, "--len", "verify-static-pvh-entry requires --len <U64>")?;
    let len_trimmed = len_raw.trim();
    let len = match len_trimmed.strip_prefix("0x").or_else(|| len_trimmed.strip_prefix("0X")) {
        Some(hex) => u64::from_str_radix(hex, 16)
            .map_err(|_| PccElfError::new("E_USAGE", format!("invalid hex u64 `{len_raw}` for --len")))?,
        None => len_trimmed.parse::<u64>()
            .map_err(|_| PccElfError::new("E_USAGE", format!("invalid u64 `{len_raw}` for --len")))?,
    };
    Ok(VerifyStaticPvhEntryArgs {
        elf_path, vaddr, len,
        expected_blake3: cli_arg_val_checked(rest, "--expected-blake3")?,
        generation: parse_opt_u64_checked(rest, "--generation")?.unwrap_or(0),
    })
}

pub fn parse_check_claim_registry_args(rest: &[String]) -> Result<CheckClaimRegistryArgs, PccElfError> {
    check_flag_allowlist(rest, "check-claim-registry", &["--registry", "--require-kernel", "--out-adoc"], &[], E_CLI_UNKNOWN_FLAG)?;
    let registry_path = PathBuf::from(req_cli_arg(
        rest, "--registry",
        "check-claim-registry requires --registry <JSON_PATH> [--require-kernel <spec_id:contract_id:ssa_b3:artifact_b3>]... [--out-adoc <PATH>]",
    )?);
    let raw_kernels = cli_arg_vals(rest, "--require-kernel").map_err(|m| PccElfError::new("E_USAGE", m))?;
    let required_kernels = raw_kernels.iter().map(|r| parse_require_kernel_spec(r)).collect::<Result<Vec<_>, _>>()?;
    Ok(CheckClaimRegistryArgs {
        registry_path, required_kernels,
        out_adoc_path: cli_arg_val_checked(rest, "--out-adoc")?.map(PathBuf::from),
    })
}

pub const E_CLI_UNKNOWN_FLAG: &str = "E_CLI_UNKNOWN_FLAG";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyLmsEnvelopeKind { Approval, Receipt, Raw }

impl VerifyLmsEnvelopeKind {
    pub fn parse_cli(raw: &str) -> Result<Self, PccElfError> {
        match raw.trim() {
            "approval" => Ok(Self::Approval),
            "receipt" => Ok(Self::Receipt),
            "raw" => Ok(Self::Raw),
            other => Err(PccElfError::new("E_USAGE", format!("verify-lms-envelope: invalid --kind `{other}` (expected `approval`, `receipt`, or `raw`)"))),
        }
    }
    pub fn as_str(self) -> &'static str {
        match self { Self::Approval => "approval", Self::Receipt => "receipt", Self::Raw => "raw" }
    }
}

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

pub fn parse_verify_lms_envelope_args(rest: &[String]) -> Result<VerifyLmsEnvelopeArgs, PccElfError> {
    const VALUE_FLAGS: &[&str] = &[
        "--kind", "--input", "--pubkey-hex", "--expected-dossier-blake3", "--expected-spec-id",
        "--expected-contract-id", "--expected-abi-id", "--expected-artifact-blake3", "--expected-claim-id",
    ];
    check_flag_allowlist(rest, "verify-lms-envelope", VALUE_FLAGS, &[], E_CLI_UNKNOWN_FLAG)?;
    let kind = VerifyLmsEnvelopeKind::parse_cli(&req_cli_arg(
        rest, "--kind", "verify-lms-envelope requires --kind <approval|receipt|raw> --input <JSON> --pubkey-hex <112_HEX>",
    )?)?;
    let input_path = PathBuf::from(req_cli_arg(rest, "--input", "verify-lms-envelope requires --input <JSON>")?);
    let pubkey_hex = req_cli_arg(rest, "--pubkey-hex", "verify-lms-envelope requires --pubkey-hex <112_HEX>")?;
    let expected_dossier_blake3 = cli_arg_val_checked(rest, "--expected-dossier-blake3")?;
    let expected_spec_id = cli_arg_val_checked(rest, "--expected-spec-id")?;
    let expected_contract_id = cli_arg_val_checked(rest, "--expected-contract-id")?;
    let expected_abi_id = cli_arg_val_checked(rest, "--expected-abi-id")?;
    let expected_artifact_blake3 = cli_arg_val_checked(rest, "--expected-artifact-blake3")?;
    let expected_claim_id = cli_arg_val_checked(rest, "--expected-claim-id")?;

    let opt_flags = [
        ("--expected-dossier-blake3", expected_dossier_blake3.is_some(), VerifyLmsEnvelopeKind::Approval),
        ("--expected-spec-id", expected_spec_id.is_some(), VerifyLmsEnvelopeKind::Approval),
        ("--expected-contract-id", expected_contract_id.is_some(), VerifyLmsEnvelopeKind::Approval),
        ("--expected-abi-id", expected_abi_id.is_some(), VerifyLmsEnvelopeKind::Approval),
        ("--expected-artifact-blake3", expected_artifact_blake3.is_some(), VerifyLmsEnvelopeKind::Receipt),
        ("--expected-claim-id", expected_claim_id.is_some(), VerifyLmsEnvelopeKind::Receipt),
    ];
    for (flag, present, owner) in opt_flags {
        if present && owner != kind {
            return Err(PccElfError::new(
                E_CLI_UNKNOWN_FLAG,
                format!("verify-lms-envelope: flag `{flag}` is not allowed with --kind {}", kind.as_str()),
            ));
        }
    }
    Ok(VerifyLmsEnvelopeArgs {
        kind, input_path, pubkey_hex, expected_dossier_blake3, expected_spec_id,
        expected_contract_id, expected_abi_id, expected_artifact_blake3, expected_claim_id,
    })
}

#[derive(Clone, Debug, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedRawLmsEnvelope { msg_hex: String, sig_hex: String }

fn decode_pin32(opt: &Option<String>, fallback: &str, field: &'static str) -> Result<[u8; 32], PccElfError> {
    decode_hex_32(opt.as_deref().unwrap_or(fallback), field)
        .map_err(|e| PccElfError::new("E_LMS_BAD_HEX", e.message))
}

pub fn run_verify_lms_envelope(args: &VerifyLmsEnvelopeArgs) -> Result<serde_json::Value, PccElfError> {
    let VerifyLmsEnvelopeArgs {
        kind, ref input_path, ref pubkey_hex, ref expected_dossier_blake3, ref expected_spec_id,
        ref expected_contract_id, ref expected_abi_id, ref expected_artifact_blake3, ref expected_claim_id,
    } = *args;
    let pubkey = LmsPublicKey::from_hex(pubkey_hex).map_err(|e| PccElfError::new(e.code, e.message))?;
    let raw_json = std::fs::read_to_string(input_path)
        .map_err(|e| PccElfError::new("E_LMS_IO", format!("failed reading LMS envelope `{}`: {e}", input_path.display())))?;
    let json_val = parse_strict_json_object(&raw_json).map_err(|err| match err {
        StrictJsonError::DuplicateKey(k) => PccElfError::new("E_LMS_JSON_PARSE", format!("duplicate JSON key `{k}` in LMS envelope")),
        StrictJsonError::NonObjectRoot => PccElfError::new("E_LMS_JSON_PARSE", "LMS envelope JSON root must be an object"),
        StrictJsonError::Syntax(m) => PccElfError::new("E_LMS_JSON_PARSE", format!("invalid LMS envelope JSON: {m}")),
    })?;

    match kind {
        VerifyLmsEnvelopeKind::Raw => {
            let env: UntrustedRawLmsEnvelope = serde_json::from_value(json_val)
                .map_err(|e| PccElfError::new("E_LMS_JSON_PARSE", format!("invalid raw LMS envelope JSON: {e}")))?;
            let msg = decode_hex(&env.msg_hex).map_err(|e| PccElfError::new(e.code, e.message))?;
            let sig = LmsSignature::from_hex(&env.sig_hex).map_err(|e| PccElfError::new(e.code, e.message))?;
            let verified = verify_lms_signature(&pubkey, &sig, &msg).map_err(|e| PccElfError::new(e.code, e.message))?;
            Ok(serde_json::json!({"status": "verified", "verified": true, "kind": kind.as_str(), "lms_signature": verified}))
        }
        VerifyLmsEnvelopeKind::Approval => {
            let approval: UntrustedLmsDossierApproval = serde_json::from_value(json_val)
                .map_err(|e| PccElfError::new("E_LMS_JSON_PARSE", format!("invalid LMS dossier approval JSON: {e}")))?;
            let pins = [
                ("dossier_blake3", expected_dossier_blake3), ("spec_id", expected_spec_id),
                ("contract_id", expected_contract_id), ("abi_id", expected_abi_id),
            ];
            let pinned_fields: Vec<&'static str> = pins.iter().filter(|(_, v)| v.is_some()).map(|(k, _)| *k).collect();
            let verified = verify_lms_signed_dossier_approval(
                &approval, &pubkey,
                decode_pin32(expected_dossier_blake3, &approval.dossier_blake3, "dossier_blake3")?,
                decode_pin32(expected_spec_id, &approval.spec_id, "spec_id")?,
                decode_pin32(expected_contract_id, &approval.contract_id, "contract_id")?,
                decode_pin32(expected_abi_id, &approval.abi_id, "abi_id")?,
            ).map_err(|e| PccElfError::new(e.code, e.message))?;
            Ok(serde_json::json!({
                "status": "verified", "verified": true, "kind": kind.as_str(),
                "all_expected_pins_supplied": pinned_fields.len() == pins.len(),
                "pinned_fields": pinned_fields, "approval": verified,
            }))
        }
        VerifyLmsEnvelopeKind::Receipt => {
            let envelope: UntrustedLmsSignedReceiptEnvelope = serde_json::from_value(json_val)
                .map_err(|e| PccElfError::new("E_LMS_JSON_PARSE", format!("invalid LMS receipt envelope JSON: {e}")))?;
            let pins = [("artifact_blake3", expected_artifact_blake3), ("claim_id", expected_claim_id)];
            let pinned_fields: Vec<&'static str> = pins.iter().filter(|(_, v)| v.is_some()).map(|(k, _)| *k).collect();
            let verified = verify_lms_signed_release_receipt(
                &envelope, &pubkey, &ReleasePolicy::pinned_435(),
                decode_pin32(expected_artifact_blake3, &envelope.receipt.artifact_blake3, "artifact_blake3")?,
                decode_pin32(expected_claim_id, &envelope.receipt.claim_id, "claim_id")?,
            ).map_err(|e| PccElfError::new(e.code, e.message))?;
            Ok(serde_json::json!({
                "status": "verified", "verified": true, "kind": kind.as_str(),
                "live_replayed": verified.is_live_replayed(),
                "offline_non_live_authentication": verified.is_offline_non_live_authentication(),
                "verification_depth": verified.verification_depth().as_str(),
                "statement_authority": verified.statement_authority().map(|a| a.as_str()),
                "all_expected_pins_supplied": pinned_fields.len() == pins.len(),
                "pinned_fields": pinned_fields, "receipt_signature": verified,
            }))
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryAuditArgs {
    pub receipt_path: PathBuf,
    pub vermilion_report_path: Option<PathBuf>,
    pub out_path: Option<PathBuf>,
    pub expected_artifact_blake3: Option<String>,
    pub expected_claim_id: Option<String>,
}

pub fn parse_boundary_audit_args(rest: &[String]) -> Result<BoundaryAuditArgs, PccElfError> {
    const VALUE_FLAGS: &[&str] = &["--receipt", "--vermilion-report", "--out", "--expected-artifact-blake3", "--expected-claim-id"];
    check_flag_allowlist(rest, "boundary-audit", VALUE_FLAGS, &[], E_CLI_UNKNOWN_FLAG)?;
    Ok(BoundaryAuditArgs {
        receipt_path: PathBuf::from(req_cli_arg(
            rest, "--receipt",
            "boundary-audit requires --receipt <RECEIPT.json> [--vermilion-report <PROBE.json>] [--out <PATH>]",
        )?),
        vermilion_report_path: cli_arg_val_checked(rest, "--vermilion-report")?.map(PathBuf::from),
        out_path: cli_arg_val_checked(rest, "--out")?.map(PathBuf::from),
        expected_artifact_blake3: cli_arg_val_checked(rest, "--expected-artifact-blake3")?,
        expected_claim_id: cli_arg_val_checked(rest, "--expected-claim-id")?,
    })
}

pub fn run_boundary_audit(args: &BoundaryAuditArgs) -> Result<OfflineBoundaryAuditReport, PccElfError> {
    let BoundaryAuditArgs {
        ref receipt_path, ref vermilion_report_path, ref out_path,
        ref expected_artifact_blake3, ref expected_claim_id,
    } = *args;
    let raw_receipt = std::fs::read_to_string(receipt_path)
        .map_err(|e| PccElfError::new("E_IO", format!("failed reading receipt `{}`: {e}", receipt_path.display())))?;
    let val = parse_strict_json_object(&raw_receipt).map_err(|err| match err {
        StrictJsonError::DuplicateKey(k) => PccElfError::new(E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY, format!("receipt JSON duplicate key `{k}`")),
        StrictJsonError::NonObjectRoot => PccElfError::new(E_BOUNDARY_LEDGER_INVALID_JSON, "receipt JSON root must be an object"),
        StrictJsonError::Syntax(m) => PccElfError::new(E_BOUNDARY_LEDGER_INVALID_JSON, format!("receipt JSON syntax error: {m}")),
    })?;
    let untrusted: UntrustedReceipt = serde_json::from_value(val).map_err(|e| {
        let msg = e.to_string();
        let code = if msg.contains("unknown field") { E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD } else { E_BOUNDARY_LEDGER_INVALID_JSON };
        PccElfError::new(code, format!("invalid UntrustedReceipt JSON: {msg}"))
    })?;
    let exp_artifact = expected_artifact_blake3.as_deref()
        .map(|h| decode_hex_32(h, "--expected-artifact-blake3").map_err(PccElfError::from)).transpose()?;
    let exp_claim = expected_claim_id.as_deref()
        .map(|h| decode_hex_32(h, "--expected-claim-id").map_err(PccElfError::from)).transpose()?;
    let vermilion = vermilion_report_path.as_ref().map(|p| {
        let raw_v = std::fs::read_to_string(p)
            .map_err(|e| PccElfError::new("E_IO", format!("failed reading vermilion report `{}`: {e}", p.display())))?;
        VermilionCoreBoundarySummary::from_vermilion_probe_json(&raw_v).map_err(PccElfError::from)
    }).transpose()?;
    let report = audit_untrusted_receipt_offline(&untrusted, &ReleasePolicy::pinned_435(), exp_artifact, exp_claim, vermilion)
        .map_err(PccElfError::from)?;
    if let Some(out) = out_path {
        let rendered = serde_json::to_string_pretty(&report)
            .map_err(|e| PccElfError::new("E_IO", format!("failed serializing boundary audit report: {e}")))?;
        std::fs::write(out, format!("{rendered}\n"))
            .map_err(|e| PccElfError::new("E_IO", format!("failed writing `{}`: {e}", out.display())))?;
    }
    Ok(report)
}

fn cli_exit_json(
    status: &str, bool_keys: &[&str], extra: &[(&str, &str)], err: &PccElfError, pretty: bool, exit_code: i32,
) -> ! {
    let mut obj = serde_json::Map::new();
    obj.insert("status".into(), serde_json::json!(status));
    for &k in bool_keys { obj.insert(k.into(), serde_json::json!(false)); }
    for &(k, v) in extra { obj.insert(k.into(), serde_json::json!(v)); }
    obj.insert("error_code".into(), serde_json::json!(err.code));
    obj.insert("error".into(), serde_json::json!(err.message));
    let val = serde_json::Value::Object(obj);
    if pretty { println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default()); } else { println!("{val}"); }
    std::process::exit(exit_code);
}

fn cli_run<A, R: serde::Serialize>(
    parsed: Result<A, PccElfError>,
    bool_keys: &[&str],
    parse_pretty: bool,
    extra: impl FnOnce(&A) -> Vec<(&'static str, String)>,
    run: impl FnOnce(&A) -> Result<R, PccElfError>,
) -> bool {
    let a = parsed.unwrap_or_else(|e| cli_exit_json("error", bool_keys, &[], &e, parse_pretty, 2));
    match run(&a) {
        Ok(report) => println!("{}", serde_json::to_string_pretty(&report).unwrap_or_default()),
        Err(err) => {
            let ex = extra(&a);
            let refs: Vec<(&str, &str)> = ex.iter().map(|(k, v)| (*k, v.as_str())).collect();
            cli_exit_json("rejected", bool_keys, &refs, &err, true, 1);
        }
    }
    true
}

pub fn try_dispatch_pcc_cli(args: &[String]) -> bool {
    let Some(sub) = args.get(1).map(String::as_str) else { return false; };
    let rest = &args[2..];
    match sub {
        "propagate-hash" => {
            println!("{}", serde_json::json!({
                "status": "error", "verified": false, "code": "E_USAGE",
                "error": "workspace-mutating `propagate-hash` is not part of trusted `noble-pcc` (read-only verification TCB); invoke untrusted `noble-lower propagate-hash` instead",
            }));
            std::process::exit(2);
        }
        "certify-sw-base" => cli_exit_json("error", &["certified"], &[], &PccElfError::new("E_USAGE", "legacy Option A `certify-sw-base` CLI was archived on the `legacy` branch"), false, 2),
        "verify-leaf-pcc" => cli_exit_json("error", &["verified"], &[], &PccElfError::new("E_USAGE", "legacy Option A `verify-leaf-pcc` CLI was archived on the `legacy` branch"), false, 2),
        "verify-static-pvh-entry" => cli_run(parse_verify_static_pvh_entry_args(rest), &["verified"], false, |_| vec![], run_verify_static_pvh_entry),
        "check-claim-registry" => cli_run(parse_check_claim_registry_args(rest), &["passed"], false, |_| vec![], run_check_claim_registry),
        "verify-release-profile" => cli_exit_json("error", &["passed", "admitted"], &[], &PccElfError::new("E_USAGE", "legacy Option A `verify-release-profile` CLI was archived on the `legacy` branch"), false, 2),
        "verify-lms-envelope" => cli_run(parse_verify_lms_envelope_args(rest), &["verified"], true, |a| vec![("kind", a.kind.as_str().into())], run_verify_lms_envelope),
        "boundary-audit" => cli_run(parse_boundary_audit_args(rest), &["admitted", "live_replayed"], true, |_| vec![], run_boundary_audit),
        _ => false,
    }
}

