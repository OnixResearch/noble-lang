use crate::{
    loader_image::{verify_lms_signed_dossier_approval, UntrustedLmsDossierApproval},
    pcc_elf::PccElfError,
    pcc_report::{
        parse_require_kernel_spec, run_check_claim_registry, run_verify_static_pvh_entry,
        CheckClaimRegistryArgs, VerifyStaticPvhEntryArgs,
    },
    pqc_lms::{decode_hex, verify_lms_signature, LmsError, LmsPublicKey, LmsSignature},
    release::{
        boundary_ledger::{
            audit_untrusted_receipt_offline, OfflineBoundaryAuditReport,
            VermilionCoreBoundarySummary, E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY,
            E_BOUNDARY_LEDGER_INVALID_JSON, E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD,
        },
        check::decode_hex_32,
        receipt::{
            verify_lms_signed_release_receipt, ReleasePolicy, UntrustedLmsSignedReceiptEnvelope,
            UntrustedReceipt,
        },
    },
    strict_json::{parse_strict_json_as, parse_strict_json_mapped},
};
use std::path::PathBuf;
pub const E_CLI_UNKNOWN_FLAG: &str = "E_CLI_UNKNOWN_FLAG";
fn cli_err(code: &'static str, msg: impl Into<String>) -> PccElfError {
    PccElfError::new(code, msg.into())
}
fn lms_e(e: LmsError) -> PccElfError {
    PccElfError::new(e.code, e.message)
}
fn collect_flag_vals(
    args: &[String],
    flag: &str,
    singleton: bool,
) -> Result<Vec<String>, PccElfError> {
    let (mut vals, mut i) = (Vec::new(), 0usize);
    while i < args.len() {
        if args[i] != flag {
            i += 1;
            continue;
        }
        let val = args
            .get(i + 1)
            .ok_or_else(|| cli_err("E_USAGE", format!("{flag} requires a value")))?;
        ensure_err!(
            !val.trim().is_empty() && !val.starts_with("--") && (!singleton || vals.is_empty()),
            cli_err("E_USAGE", format!("bad/duplicate {flag} value `{val}`"))
        );
        vals.push(val.clone());
        i += 2;
    }
    Ok(vals)
}
pub fn cli_arg_val_checked(args: &[String], flag: &str) -> Result<Option<String>, PccElfError> {
    Ok(collect_flag_vals(args, flag, true)?.into_iter().next())
}
pub fn cli_has_flag(args: &[String], flag: &str) -> bool {
    args.iter().any(|a| a == flag)
}
pub fn parse_opt_u64_checked(args: &[String], flag: &str) -> Result<Option<u64>, PccElfError> {
    cli_arg_val_checked(args, flag)?
        .map(|r| {
            r.trim()
                .parse::<u64>()
                .map_err(|_| cli_err("E_USAGE", format!("invalid {flag} `{r}`")))
        })
        .transpose()
}
fn req_cli_arg(rest: &[String], flag: &str, usage: &str) -> Result<String, PccElfError> {
    cli_arg_val_checked(rest, flag)?.ok_or_else(|| cli_err("E_USAGE", usage))
}
fn parse_u64_dec_or_hex(raw: &str, flag: &str) -> Result<u64, PccElfError> {
    let t = raw.trim();
    match t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        Some(h) => u64::from_str_radix(h, 16),
        None => t.parse::<u64>(),
    }
    .map_err(|_| cli_err("E_USAGE", format!("invalid {flag} `{raw}`")))
}
pub fn check_flag_allowlist(
    rest: &[String],
    cmd: &str,
    vf: &[&str],
    bf: &[&str],
    unknown_code: &str,
) -> Result<(), PccElfError> {
    let (mut seen, mut i) = (std::collections::BTreeSet::new(), 0usize);
    while i < rest.len() {
        let t = rest[i].as_str();
        if vf.contains(&t) {
            ensure_err!(
                i + 1 < rest.len(),
                cli_err("E_USAGE", format!("{cmd}: `{t}` requires a value"))
            );
            i += 2;
        } else if bf.contains(&t) {
            ensure_err!(
                seen.insert(t),
                cli_err("E_USAGE", format!("{cmd}: duplicate flag `{t}`"))
            );
            i += 1;
        } else {
            return Err(PccElfError::new(
                unknown_code,
                format!("{cmd}: unknown argument `{t}`"),
            ));
        }
    }
    Ok(())
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyLmsEnvelopeKind {
    Approval,
    Receipt,
    Raw,
}
impl VerifyLmsEnvelopeKind {
    fn as_str(self) -> &'static str {
        match self {
            Self::Approval => "approval",
            Self::Receipt => "receipt",
            Self::Raw => "raw",
        }
    }
}
struct VerifyLmsEnvelopeArgs {
    kind: VerifyLmsEnvelopeKind,
    input_path: PathBuf,
    pubkey_hex: String,
    pins: [Option<String>; 6],
}
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedRawLmsEnvelope {
    msg_hex: String,
    sig_hex: String,
}
const LMS_PIN_FLAGS: [(&str, VerifyLmsEnvelopeKind); 6] = [
    ("--expected-dossier-blake3", VerifyLmsEnvelopeKind::Approval),
    ("--expected-spec-id", VerifyLmsEnvelopeKind::Approval),
    ("--expected-contract-id", VerifyLmsEnvelopeKind::Approval),
    ("--expected-abi-id", VerifyLmsEnvelopeKind::Approval),
    ("--expected-artifact-blake3", VerifyLmsEnvelopeKind::Receipt),
    ("--expected-claim-id", VerifyLmsEnvelopeKind::Receipt),
];
fn parse_verify_lms_envelope_args(rest: &[String]) -> Result<VerifyLmsEnvelopeArgs, PccElfError> {
    check_flag_allowlist(
        rest,
        "verify-lms-envelope",
        &[
            "--kind",
            "--input",
            "--pubkey-hex",
            "--expected-dossier-blake3",
            "--expected-spec-id",
            "--expected-contract-id",
            "--expected-abi-id",
            "--expected-artifact-blake3",
            "--expected-claim-id",
        ],
        &[],
        E_CLI_UNKNOWN_FLAG,
    )?;
    let (kind, mut pins): (_, [Option<String>; 6]) = (
        match req_cli_arg(rest, "--kind", "requires --kind <approval|receipt|raw>")?.trim() {
            "approval" => VerifyLmsEnvelopeKind::Approval,
            "receipt" => VerifyLmsEnvelopeKind::Receipt,
            "raw" => VerifyLmsEnvelopeKind::Raw,
            o => return Err(cli_err("E_USAGE", format!("invalid --kind `{o}`"))),
        },
        Default::default(),
    );
    for (i, &(fl, own)) in LMS_PIN_FLAGS.iter().enumerate() {
        pins[i] = cli_arg_val_checked(rest, fl)?;
        ensure_err!(
            pins[i].is_none() || own == kind,
            cli_err(
                E_CLI_UNKNOWN_FLAG,
                format!("flag `{fl}` not allowed with --kind {}", kind.as_str())
            )
        );
    }
    Ok(VerifyLmsEnvelopeArgs {
        kind,
        input_path: req_cli_arg(rest, "--input", "requires --input <JSON>")?.into(),
        pubkey_hex: req_cli_arg(rest, "--pubkey-hex", "requires --pubkey-hex <112_HEX>")?,
        pins,
    })
}
fn run_verify_lms_envelope(args: &VerifyLmsEnvelopeArgs) -> Result<serde_json::Value, PccElfError> {
    let VerifyLmsEnvelopeArgs {
        kind,
        ref input_path,
        ref pubkey_hex,
        pins: [ref d, ref s, ref c, ref a, ref art, ref cl],
    } = *args;
    let (pk, jv) = (
        LmsPublicKey::from_hex(pubkey_hex).map_err(lms_e)?,
        parse_strict_json_mapped(
            &std::fs::read_to_string(input_path).map_err(|e| {
                cli_err("E_LMS_IO", format!("read `{}`: {e}", input_path.display()))
            })?,
            "E_LMS_JSON_PARSE",
            "E_LMS_JSON_PARSE",
            "LMS envelope",
            cli_err,
        )?,
    );
    let (dec, de, pnames) = (
        |opt: &Option<String>, fb: &str, f: &'static str| {
            decode_hex_32(opt.as_deref().unwrap_or(fb), f)
                .map_err(|e| cli_err("E_LMS_BAD_HEX", e.message))
        },
        |lbl: &'static str| {
            move |e: serde_json::Error| cli_err("E_LMS_JSON_PARSE", format!("{lbl} JSON: {e}"))
        },
        |ps: &[(&'static str, &Option<String>)]| -> (bool, Vec<&'static str>) {
            let pf: Vec<_> = ps
                .iter()
                .filter(|(_, v)| v.is_some())
                .map(|(k, _)| *k)
                .collect();
            (pf.len() == ps.len(), pf)
        },
    );
    match kind {
        VerifyLmsEnvelopeKind::Raw => {
            let env: UntrustedRawLmsEnvelope = serde_json::from_value(jv).map_err(de("raw LMS"))?;
            let sig = LmsSignature::from_hex(&env.sig_hex).map_err(lms_e)?;
            let msg = decode_hex(&env.msg_hex).map_err(lms_e)?;
            let verified_sig = verify_lms_signature(&pk, &sig, &msg).map_err(lms_e)?;
            Ok(serde_json::json!({
                "status": "verified",
                "verified": true,
                "kind": kind.as_str(),
                "lms_signature": verified_sig,
            }))
        }
        VerifyLmsEnvelopeKind::Approval => {
            let ap: UntrustedLmsDossierApproval =
                serde_json::from_value(jv).map_err(de("approval"))?;
            let (all, pf) = pnames(&[
                ("dossier_blake3", d),
                ("spec_id", s),
                ("contract_id", c),
                ("abi_id", a),
            ]);
            let v = verify_lms_signed_dossier_approval(
                &ap,
                &pk,
                dec(d, &ap.dossier_blake3, "dossier_blake3")?,
                dec(s, &ap.spec_id, "spec_id")?,
                dec(c, &ap.contract_id, "contract_id")?,
                dec(a, &ap.abi_id, "abi_id")?,
            )
            .map_err(|e| PccElfError::new(e.code, e.message))?;
            Ok(serde_json::json!({
                "status": "verified",
                "verified": true,
                "kind": kind.as_str(),
                "all_expected_pins_supplied": all,
                "pinned_fields": pf,
                "approval": v,
            }))
        }
        VerifyLmsEnvelopeKind::Receipt => {
            let env: UntrustedLmsSignedReceiptEnvelope =
                serde_json::from_value(jv).map_err(de("receipt envelope"))?;
            let (all, pf) = pnames(&[("artifact_blake3", art), ("claim_id", cl)]);
            let v = verify_lms_signed_release_receipt(
                &env,
                &pk,
                &ReleasePolicy::pinned_435(),
                dec(art, &env.receipt.artifact_blake3, "artifact_blake3")?,
                dec(cl, &env.receipt.claim_id, "claim_id")?,
            )
            .map_err(PccElfError::from)?;
            Ok(serde_json::json!({
                "status": "verified",
                "verified": true,
                "kind": kind.as_str(),
                "live_replayed": v.is_live_replayed(),
                "offline_non_live_authentication": v.offline_non_live_authentication(),
                "verification_depth": v.verification_depth().as_str(),
                "statement_authority": v.statement_authority().map(|a| a.as_str()),
                "all_expected_pins_supplied": all,
                "pinned_fields": pf,
                "receipt_signature": v,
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
    check_flag_allowlist(
        rest,
        "boundary-audit",
        &[
            "--receipt",
            "--vermilion-report",
            "--out",
            "--expected-artifact-blake3",
            "--expected-claim-id",
        ],
        &[],
        E_CLI_UNKNOWN_FLAG,
    )?;
    Ok(BoundaryAuditArgs {
        receipt_path: req_cli_arg(rest, "--receipt", "requires --receipt <RECEIPT.json>")?.into(),
        vermilion_report_path: cli_arg_val_checked(rest, "--vermilion-report")?.map(PathBuf::from),
        out_path: cli_arg_val_checked(rest, "--out")?.map(PathBuf::from),
        expected_artifact_blake3: cli_arg_val_checked(rest, "--expected-artifact-blake3")?,
        expected_claim_id: cli_arg_val_checked(rest, "--expected-claim-id")?,
    })
}
pub fn run_boundary_audit(
    args: &BoundaryAuditArgs,
) -> Result<OfflineBoundaryAuditReport, PccElfError> {
    let BoundaryAuditArgs {
        ref receipt_path,
        ref vermilion_report_path,
        ref out_path,
        ref expected_artifact_blake3,
        ref expected_claim_id,
    } = *args;
    let (rd, opt32) = (
        |p: &PathBuf| {
            std::fs::read_to_string(p)
                .map_err(|e| cli_err("E_IO", format!("read `{}`: {e}", p.display())))
        },
        |o: &Option<String>, fl| {
            o.as_deref()
                .map(|h| decode_hex_32(h, fl).map_err(PccElfError::from))
                .transpose()
        },
    );
    let untrusted: UntrustedReceipt = parse_strict_json_as(
        &rd(receipt_path)?,
        E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY,
        E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD,
        E_BOUNDARY_LEDGER_INVALID_JSON,
        "receipt",
        cli_err,
    )?;
    let report = audit_untrusted_receipt_offline(
        &untrusted,
        &ReleasePolicy::pinned_435(),
        opt32(expected_artifact_blake3, "--expected-artifact-blake3")?,
        opt32(expected_claim_id, "--expected-claim-id")?,
        vermilion_report_path
            .as_ref()
            .map(|p| {
                VermilionCoreBoundarySummary::from_vermilion_probe_json(&rd(p)?)
                    .map_err(PccElfError::from)
            })
            .transpose()?,
    )
    .map_err(PccElfError::from)?;
    if let Some(out) = out_path {
        std::fs::write(
            out,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&report)
                    .map_err(|e| cli_err("E_IO", format!("serialize: {e}")))?
            ),
        )
        .map_err(|e| cli_err("E_IO", format!("write `{}`: {e}", out.display())))?;
    }
    Ok(report)
}
fn cli_exit_json(
    status: &str,
    bool_keys: &[&str],
    extra: &[(&str, &str)],
    err: &PccElfError,
    pretty: bool,
    ec: i32,
) -> ! {
    let mut obj = serde_json::Map::from_iter([
        ("status".into(), serde_json::json!(status)),
        ("error_code".into(), serde_json::json!(err.code)),
        ("error".into(), serde_json::json!(err.message)),
    ]);
    for &k in bool_keys {
        obj.insert(k.into(), serde_json::json!(false));
    }
    for &(k, v) in extra {
        obj.insert(k.into(), serde_json::json!(v));
    }
    let val = serde_json::Value::Object(obj);
    if pretty {
        println!("{}", serde_json::to_string_pretty(&val).unwrap_or_default());
    } else {
        println!("{val}");
    }
    std::process::exit(ec);
}
fn cli_run<A, R: serde::Serialize>(
    parsed: Result<A, PccElfError>,
    bk: &[&str],
    pp: bool,
    extra: impl FnOnce(&A) -> Vec<(&'static str, String)>,
    run: impl FnOnce(&A) -> Result<R, PccElfError>,
) -> bool {
    let a = parsed.unwrap_or_else(|e| cli_exit_json("error", bk, &[], &e, pp, 2));
    match run(&a) {
        Ok(r) => println!("{}", serde_json::to_string_pretty(&r).unwrap_or_default()),
        Err(err) => {
            let ex = extra(&a);
            let refs: Vec<_> = ex.iter().map(|(k, v)| (*k, v.as_str())).collect();
            cli_exit_json("rejected", bk, &refs, &err, true, 1);
        }
    }
    true
}
pub fn try_dispatch_pcc_cli(args: &[String]) -> bool {
    let Some(sub) = args.get(1).map(String::as_str) else {
        return false;
    };
    let rest = &args[2..];
    match sub {
        "propagate-hash" => {
            let payload = serde_json::json!({
                "status": "error",
                "verified": false,
                "code": "E_USAGE",
                "error": "workspace-mutating `propagate-hash` is not part of trusted `noble-pcc`; \
                          invoke `noble-lower propagate-hash` instead",
            });
            println!("{payload}");
            std::process::exit(2);
        }
        "certify-sw-base" | "verify-leaf-pcc" | "verify-release-profile" => cli_exit_json(
            "error",
            match sub {
                "certify-sw-base" => &["certified"],
                "verify-leaf-pcc" => &["verified"],
                _ => &["passed", "admitted"],
            },
            &[],
            &cli_err("E_USAGE", format!("legacy Option A `{sub}` CLI archived")),
            false,
            2,
        ),
        "verify-static-pvh-entry" => cli_run(
            (|| {
                check_flag_allowlist(
                    rest,
                    sub,
                    &[
                        "--elf",
                        "--vaddr",
                        "--len",
                        "--expected-blake3",
                        "--generation",
                    ],
                    &[],
                    E_CLI_UNKNOWN_FLAG,
                )?;
                Ok(VerifyStaticPvhEntryArgs {
                    elf_path: req_cli_arg(rest, "--elf", "requires --elf --vaddr --len")?.into(),
                    vaddr: parse_u64_dec_or_hex(
                        &req_cli_arg(rest, "--vaddr", "requires --vaddr")?,
                        "--vaddr",
                    )?,
                    len: parse_u64_dec_or_hex(
                        &req_cli_arg(rest, "--len", "requires --len")?,
                        "--len",
                    )?,
                    expected_blake3: cli_arg_val_checked(rest, "--expected-blake3")?,
                    generation: parse_opt_u64_checked(rest, "--generation")?.unwrap_or(0),
                })
            })(),
            &["verified"],
            false,
            |_| vec![],
            run_verify_static_pvh_entry,
        ),
        "check-claim-registry" => cli_run(
            (|| {
                check_flag_allowlist(
                    rest,
                    sub,
                    &["--registry", "--require-kernel", "--out-adoc"],
                    &[],
                    E_CLI_UNKNOWN_FLAG,
                )?;
                Ok(CheckClaimRegistryArgs {
                    registry_path: req_cli_arg(rest, "--registry", "requires --registry <JSON>")?
                        .into(),
                    required_kernels: collect_flag_vals(rest, "--require-kernel", false)?
                        .iter()
                        .map(|r| parse_require_kernel_spec(r))
                        .collect::<Result<Vec<_>, _>>()?,
                    out_adoc_path: cli_arg_val_checked(rest, "--out-adoc")?.map(PathBuf::from),
                })
            })(),
            &["passed"],
            false,
            |_| vec![],
            run_check_claim_registry,
        ),
        "verify-lms-envelope" => cli_run(
            parse_verify_lms_envelope_args(rest),
            &["verified"],
            true,
            |a| vec![("kind", a.kind.as_str().into())],
            run_verify_lms_envelope,
        ),
        "boundary-audit" => cli_run(
            parse_boundary_audit_args(rest),
            &["admitted", "live_replayed"],
            true,
            |_| vec![],
            run_boundary_audit,
        ),
        _ => false,
    }
}
