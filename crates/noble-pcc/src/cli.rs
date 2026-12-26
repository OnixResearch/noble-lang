use crate::{
    loader_image::*,
    pcc_elf::*,
    pcc_err as cerr,
    pcc_report::*,
    pqc_lms::*,
    release::{boundary_ledger::*, check::decode_hex_32, receipt::*},
    strict_json::*,
};
use serde_json::{from_value, json, to_string_pretty as to_pj, Map, Value as Jv};
use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf as Pb},
};
pub const E_CLI_UNKNOWN_FLAG: &str = "E_CLI_UNKNOWN_FLAG";
const E_UF: SS = E_CLI_UNKNOWN_FLAG;
const E_U: SS = "E_USAGE";
const E_JP: SS = "E_LMS_JSON_PARSE";
const F_ART: SS = "--expected-artifact-blake3";
const F_CLM: SS = "--expected-claim-id";
const V_OK: SS = "verified";
const LEG: &[SS] = &[
    "certify-sw-base",
    "verify-release-profile",
    "check-linkset",
    "admit-linkset",
    "list-contracts",
    "verify-linked-pcc",
    "verify-store-world-pcc",
    "verify-store-world-regalloc-pcc",
    "verify-leaf-pcc",
];
type S = String;
type SS = &'static str;
type O<T> = Option<T>;
type Pe = PccElfError;
type Er<T = ()> = ElfRes<T>;
type Baa = BoundaryAuditArgs;
macro_rules! jput {
    ($m:expr, $($k:literal => $v:expr),+ $(,)?) => { $($m.insert($k.into(), json!($v));)+ };
}
fn fe(c: SS, e: impl std::fmt::Display) -> Pe {
    cerr(c, e.to_string())
}
fn rd(p: &Path, c: SS) -> Er<S> {
    fs::read_to_string(p).map_err(|e| fe(c, e))
}
fn jas<T: serde::de::DeserializeOwned>(v: Jv) -> Er<T> {
    from_value(v).map_err(|e| fe(E_JP, e))
}
fn pj(v: &impl serde::Serialize) -> S {
    to_pj(v).unwrap_or_default()
}
fn fvals(args: &[S], flag: &str, single: bool) -> Er<Vec<S>> {
    let (mut vals, mut i) = (Vec::new(), 0);
    while i < args.len() {
        if args[i] != flag {
            i += 1;
            continue;
        }
        let v = args.get(i + 1).ok_or_else(|| cerr(E_U, flag))?;
        ensure_err!(
            !v.trim().is_empty() && !v.starts_with("--") && (!single || vals.is_empty()),
            cerr(E_U, flag)
        );
        vals.push(v.clone());
        i += 2;
    }
    Ok(vals)
}
pub fn cli_arg_val_checked(args: &[S], flag: &str) -> Er<O<S>> {
    Ok(fvals(args, flag, true)?.into_iter().next())
}
pub fn cli_has_flag(args: &[S], flag: &str) -> bool {
    args.iter().any(|a| a == flag)
}
pub fn parse_opt_u64_checked(args: &[S], flag: &str) -> Er<O<u64>> {
    val(args, flag)?
        .map(|r| r.trim().parse().map_err(|_| cerr(E_U, flag)))
        .transpose()
}
fn val(r: &[S], f: &str) -> Er<O<S>> {
    cli_arg_val_checked(r, f)
}
fn req(r: &[S], f: &str) -> Er<S> {
    val(r, f)?.ok_or_else(|| cerr(E_U, f))
}
fn opb(r: &[S], f: &str) -> Er<O<Pb>> {
    Ok(val(r, f)?.map(Pb::from))
}
fn alw(r: &[S], cmd: &str, vf: &[&str]) -> Er {
    check_flag_allowlist(r, cmd, vf, &[], E_UF)
}
pub fn check_flag_allowlist(r: &[S], cmd: &str, vf: &[&str], bf: &[&str], unk: &str) -> Er {
    let (mut seen, mut i) = (BTreeSet::new(), 0);
    while i < r.len() {
        let t = r[i].as_str();
        let e = |c| Pe::new(c, format!("{cmd}: {t}"));
        if vf.contains(&t) {
            ensure_err!(i + 1 < r.len(), e(E_U));
            i += 2;
        } else if bf.contains(&t) {
            ensure_err!(seen.insert(t), e(E_U));
            i += 1;
        } else {
            return Err(e(unk));
        }
    }
    Ok(())
}
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyLmsEnvelopeKind {
    Approval,
    Receipt,
    Raw,
}
type K = VerifyLmsEnvelopeKind;
const KS: [(SS, K); 3] = [
    ("approval", K::Approval),
    ("receipt", K::Receipt),
    ("raw", K::Raw),
];
impl K {
    fn as_str(self) -> SS {
        KS[self as usize].0
    }
}
struct LmsEnv(K, Pb, S, [O<S>; 6]);
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct RawLmsEnv {
    msg_hex: S,
    sig_hex: S,
}
const PINS: [(SS, K); 6] = [
    ("--expected-dossier-blake3", K::Approval),
    ("--expected-spec-id", K::Approval),
    ("--expected-contract-id", K::Approval),
    ("--expected-abi-id", K::Approval),
    (F_ART, K::Receipt),
    (F_CLM, K::Receipt),
];
fn plms(rest: &[S], sub: &str) -> Er<LmsEnv> {
    let base = ["--kind", "--input", "--pubkey-hex"];
    let mut vf = base.to_vec();
    vf.extend(PINS.map(|(f, _)| f));
    alw(rest, sub, &vf)?;
    let raw = req(rest, base[0])?;
    let kind = KS
        .iter()
        .find(|&&(s, _)| s == raw.trim())
        .map(|&(_, k)| k)
        .ok_or_else(|| cerr(E_U, &raw))?;
    let mut pins: [O<S>; 6] = Default::default();
    for (i, &(fl, own)) in PINS.iter().enumerate() {
        pins[i] = val(rest, fl)?;
        ensure_err!(pins[i].is_none() || own == kind, cerr(E_UF, fl));
    }
    Ok(LmsEnv(
        kind,
        req(rest, base[1])?.into(),
        req(rest, base[2])?,
        pins,
    ))
}
fn rlms(LmsEnv(k, inp, pkh, [d, s, c, a, art, cl]): &LmsEnv) -> Er<Jv> {
    let le = |e: LmsError| cerr(e.code, e.message);
    let pk = LmsPublicKey::from_hex(pkh).map_err(le)?;
    let jv = parse_strict_json_mapped(&rd(inp, "E_LMS_IO")?, E_JP, E_JP, "LMS", cerr)?;
    let mut o = Map::new();
    jput!(o, "status" => V_OK, "verified" => true, "kind" => k.as_str());
    let mut res = |ps: &[(&str, &O<S>, &str)]| -> Er<Vec<[u8; 32]>> {
        let pf: Vec<_> = ps.iter().filter(|x| x.1.is_some()).map(|x| x.0).collect();
        jput!(o, "all_expected_pins_supplied" => pf.len() == ps.len(), "pinned_fields" => pf);
        ps.iter()
            .map(|&(f, x, fb)| {
                decode_hex_32(x.as_deref().unwrap_or(fb), f)
                    .map_err(|e| cerr("E_LMS_BAD_HEX", e.message))
            })
            .collect()
    };
    match k {
        K::Raw => {
            let e: RawLmsEnv = jas(jv)?;
            let v = verify_lms_signature(
                &pk,
                &LmsSignature::from_hex(&e.sig_hex).map_err(le)?,
                &decode_hex(&e.msg_hex).map_err(le)?,
            )
            .map_err(le)?;
            jput!(o, "lms_signature" => v);
        }
        K::Approval => {
            let ap: UntrustedLmsDossierApproval = jas(jv)?;
            let h = res(&[
                ("dossier_blake3", d, &ap.dossier_blake3),
                ("spec_id", s, &ap.spec_id),
                ("contract_id", c, &ap.contract_id),
                ("abi_id", a, &ap.abi_id),
            ])?;
            let v = verify_lms_signed_dossier_approval(&ap, &pk, h[0], h[1], h[2], h[3])
                .map_err(|e| Pe::new(e.code, e.message))?;
            jput!(o, "approval" => v);
        }
        K::Receipt => {
            let e: UntrustedLmsSignedReceiptEnvelope = jas(jv)?;
            let h = res(&[
                ("artifact_blake3", art, &e.receipt.artifact_blake3),
                ("claim_id", cl, &e.receipt.claim_id),
            ])?;
            let rp = ReleasePolicy::pinned_435();
            let v =
                verify_lms_signed_release_receipt(&e, &pk, &rp, h[0], h[1]).map_err(Pe::from)?;
            jput!(
                o,
                "live_replayed" => v.live_replayed(),
                "offline_non_live_authentication" => v.offline_non_live_authentication(),
                "verification_depth" => v.verification_depth().as_str(),
                "statement_authority" => v.statement_authority().map(|x| x.as_str()),
                "receipt_signature" => v
            );
        }
    }
    Ok(Jv::Object(o))
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryAuditArgs {
    pub receipt_path: Pb,
    pub vermilion_report_path: O<Pb>,
    pub out_path: O<Pb>,
    pub expected_artifact_blake3: O<S>,
    pub expected_claim_id: O<S>,
}
pub fn parse_boundary_audit_args(rest: &[S]) -> Er<Baa> {
    let fs = ["--receipt", "--vermilion-report", "--out", F_ART, F_CLM];
    alw(rest, "boundary-audit", &fs)?;
    Ok(Baa {
        receipt_path: req(rest, fs[0])?.into(),
        vermilion_report_path: opb(rest, fs[1])?,
        out_path: opb(rest, fs[2])?,
        expected_artifact_blake3: val(rest, fs[3])?,
        expected_claim_id: val(rest, fs[4])?,
    })
}
pub fn run_boundary_audit(a: &Baa) -> Er<OfflineBoundaryAuditReport> {
    let opt32 = |o: &O<S>, fl| {
        o.as_deref()
            .map(|h| decode_hex_32(h, fl).map_err(Pe::from))
            .transpose()
    };
    let u: UntrustedReceipt = parse_strict_json_as(
        &rd(&a.receipt_path, "E_IO")?,
        E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY,
        E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD,
        E_BOUNDARY_LEDGER_INVALID_JSON,
        "receipt",
        cerr,
    )?;
    let r = audit_untrusted_receipt_offline(
        &u,
        &ReleasePolicy::pinned_435(),
        opt32(&a.expected_artifact_blake3, F_ART)?,
        opt32(&a.expected_claim_id, F_CLM)?,
        a.vermilion_report_path
            .as_ref()
            .map(|p| {
                VermilionCoreBoundarySummary::from_vermilion_probe_json(&rd(p, "E_IO")?)
                    .map_err(Pe::from)
            })
            .transpose()?,
    )
    .map_err(Pe::from)?;
    if let Some(o) = &a.out_path {
        let t = to_pj(&r).map_err(|e| fe("E_IO", e))?;
        fs::write(o, format!("{t}\n")).map_err(|e| fe("E_IO", e))?;
    }
    Ok(r)
}
fn xjson(st: &str, bks: &[&str], ex: O<(&str, &str)>, e: &Pe, pp: bool, ec: i32) -> ! {
    let mut o = Map::new();
    jput!(o, "status" => st, "error_code" => e.code, "error" => e.message);
    for &k in bks {
        o.insert(k.into(), json!(false));
    }
    if let Some((k, v)) = ex {
        o.insert(k.into(), json!(v));
    }
    let v = Jv::Object(o);
    println!("{}", if pp { pj(&v) } else { v.to_string() });
    std::process::exit(ec);
}
fn run<A, R: serde::Serialize>(
    p: Er<A>,
    bk: &[&str],
    pp: bool,
    ex: impl FnOnce(&A) -> O<(SS, SS)>,
    f: impl FnOnce(&A) -> Er<R>,
) -> bool {
    let a = p.unwrap_or_else(|e| xjson("error", bk, None, &e, pp, 2));
    match f(&a) {
        Ok(r) => println!("{}", pj(&r)),
        Err(e) => xjson("rejected", bk, ex(&a), &e, true, 1),
    }
    true
}
pub fn try_dispatch_pcc_cli(args: &[S]) -> bool {
    let Some(sub) = args.get(1).map(S::as_str) else {
        return false;
    };
    let rest = &args[2..];
    match sub {
        "propagate-hash" => {
            println!(
                "{}",
                json!({"status": "error", "verified": false, "code": E_U, "error": "use `noble-lower propagate-hash`"})
            );
            std::process::exit(2);
        }
        "verify-static-pvh-entry" => run(
            (|| {
                let fs = [
                    "--elf",
                    "--vaddr",
                    "--len",
                    "--expected-blake3",
                    "--generation",
                ];
                alw(rest, sub, &fs)?;
                let u64r = |f| {
                    let r = req(rest, f)?;
                    let t = r.trim();
                    t.strip_prefix("0x")
                        .or_else(|| t.strip_prefix("0X"))
                        .map_or_else(|| t.parse(), |h| u64::from_str_radix(h, 16))
                        .map_err(|_| cerr(E_U, f))
                };
                Ok(VerifyStaticPvhEntryArgs {
                    elf_path: req(rest, fs[0])?.into(),
                    vaddr: u64r(fs[1])?,
                    len: u64r(fs[2])?,
                    expected_blake3: val(rest, fs[3])?,
                    generation: parse_opt_u64_checked(rest, fs[4])?.unwrap_or(0),
                })
            })(),
            &[V_OK],
            false,
            |_| None,
            run_verify_static_pvh_entry,
        ),
        "check-claim-registry" => run(
            (|| {
                let fs = ["--registry", "--require-kernel", "--out-adoc"];
                alw(rest, sub, &fs)?;
                Ok(CheckClaimRegistryArgs {
                    registry_path: req(rest, fs[0])?.into(),
                    required_kernels: fvals(rest, fs[1], false)?
                        .iter()
                        .map(|r| parse_require_kernel_spec(r))
                        .collect::<Er<Vec<_>>>()?,
                    out_adoc_path: opb(rest, fs[2])?,
                })
            })(),
            &["passed"],
            false,
            |_| None,
            run_check_claim_registry,
        ),
        "verify-lms-envelope" => run(
            plms(rest, sub),
            &[V_OK],
            true,
            |a| Some(("kind", a.0.as_str())),
            rlms,
        ),
        "boundary-audit" => run(
            parse_boundary_audit_args(rest),
            &["admitted", "live_replayed"],
            true,
            |_| None,
            run_boundary_audit,
        ),
        _ => {
            let Some(i) = LEG.iter().position(|&x| x == sub) else {
                return false;
            };
            xjson(
                "error",
                match i {
                    0 => &["certified"],
                    1 => &["passed", "admitted"],
                    _ => &[V_OK],
                },
                None,
                &cerr(E_U, format!("legacy `{sub}` archived")),
                false,
                2,
            );
        }
    }
}
