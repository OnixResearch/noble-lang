use crate::{
    loader_image::*,
    pcc_elf::*,
    pcc_err as cerr,
    pcc_report::*,
    pqc_lms::*,
    release::{boundary_ledger::*, check::decode_hex_32, receipt::*},
    strict_json::*,
};
use noble_pcc_elf_core::tcb_parsers::pcc_elf_cli_core::cli_api::*;
pub use noble_pcc_elf_core::tcb_parsers::pcc_elf_cli_core::{
    PccLmsEnvelopeKind as VerifyLmsEnvelopeKind, E_PCC_CLI_UNKNOWN_FLAG as E_CLI_UNKNOWN_FLAG,
};
use serde_json::{from_value, json, to_string_pretty as to_pj, Map, Value as Jv};
use std::{
    fs,
    path::{Path, PathBuf as Pb},
};
ta!(
    S = String, SS = &'static str, Pe = PccElfError, Baa = BoundaryAuditArgs,
    K = VerifyLmsEnvelopeKind, Uda = UntrustedLmsDossierApproval,
    Usre = UntrustedLmsSignedReceiptEnvelope, Obar = OfflineBoundaryAuditReport,
    Vbs = VermilionCoreBoundarySummary, Pvh = VerifyStaticPvhEntryArgs,
    Reg = CheckClaimRegistryArgs
);
type O<T> = Option<T>;
type Er<T = ()> = ElfRes<T>;
const UK: SS = E_CLI_UNKNOWN_FLAG;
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
fn av(a: &[S]) -> Vec<&[u8]> {
    a.iter().map(S::as_bytes).collect()
}
fn co(r: &[S], o: O<usize>) -> O<S> {
    o.map(|i| r[i].clone())
}
fn cp(r: &[S], o: O<usize>) -> O<Pb> {
    o.map(|i| r[i].clone().into())
}
fn rp() -> ReleasePolicy {
    ReleasePolicy::pinned_435()
}
fn mce(e: Ce, r: &[S], cmd: &str, unk: &str) -> Pe {
    match e {
        Ce::UnknownFlag(i) => Pe::new(unk, format!("{cmd}: {}", r[i])),
        Ce::MissingFlagValue(i) | Ce::DuplicateBoolFlag(i) => {
            Pe::new(E_U, format!("{cmd}: {}", r[i]))
        }
        Ce::MismatchedLmsPinFlag(i) => cerr(UK, LMS_FL[i]),
        _ => cerr(e.error_code(), cmd),
    }
}
pub fn cli_arg_val_checked(a: &[S], f: &str) -> Er<O<S>> {
    Ok(co(
        a,
        f_val(&av(a), f.as_bytes()).map_err(|_| cerr(E_U, f))?,
    ))
}
pub fn cli_has_flag(a: &[S], f: &str) -> bool {
    has_fl(&av(a), f.as_bytes())
}
pub fn parse_opt_u64_checked(a: &[S], f: &str) -> Er<O<u64>> {
    let v = av(a);
    f_val(&v, f.as_bytes())
        .map_err(|_| cerr(E_U, f))?
        .map(|i| p_u64(v[i]).map_err(|_| cerr(E_U, f)))
        .transpose()
}
pub fn check_flag_allowlist(r: &[S], cmd: &str, vf: &[&str], bf: &[&str], unk: &str) -> Er {
    let w = v_allow(&av(r), vf, bf).map_err(|e| mce(e, r, cmd, unk))?;
    ensure_err!(w.arg_count() == r.len(), cerr(E_U, cmd));
    Ok(())
}
struct LmsEnv(K, Pb, S, [O<S>; 6], Cw);
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct RawLmsEnv {
    msg_hex: S,
    sig_hex: S,
}
fn plms(r: &[S], sub: &str) -> Er<LmsEnv> {
    let (p, w) = v_lms(&av(r)).map_err(|e| mce(e, r, sub, UK))?;
    Ok(LmsEnv(
        p.kind,
        r[p.input_idx].clone().into(),
        r[p.pubkey_idx].clone(),
        p.pin_indices.map(|o| co(r, o)),
        w,
    ))
}
fn rlms(LmsEnv(k, inp, pkh, [d, s, c, a, art, cl], w): &LmsEnv) -> Er<Jv> {
    ensure_err!(
        w.subcommand_tag() == 3 && w.lms_kind_tag() == k.tag(),
        cerr(E_U, k.as_str())
    );
    let le = |e: LmsError| cerr(e.code, e.message);
    let (pk, jv, mut o) = (
        LmsPublicKey::from_hex(pkh).map_err(le)?,
        parse_strict_json_mapped(&rd(inp, E_LIO)?, E_JP, E_JP, "LMS", cerr)?,
        Map::new(),
    );
    jput!(o, "status" => V_OK, "verified" => true, "kind" => k.as_str());
    let mut res = |ns: &[SS], xs: &[&O<S>], fbs: &[&str]| -> Er<Vec<[u8; 32]>> {
        let pf: Vec<_> = ns
            .iter()
            .zip(xs)
            .filter(|(_, x)| x.is_some())
            .map(|(&n, _)| n)
            .collect();
        jput!(o, "all_expected_pins_supplied" => all_pins(pf.len(), ns.len()), "pinned_fields" => pf);
        ns.iter()
            .zip(xs)
            .zip(fbs)
            .map(|((&f, x), &fb)| {
                decode_hex_32(x.as_deref().unwrap_or(fb), f).map_err(|e| cerr(E_BH, e.message))
            })
            .collect()
    };
    match k {
        K::Raw => {
            let e: RawLmsEnv = jas(jv)?;
            let sig = LmsSignature::from_hex(&e.sig_hex).map_err(le)?;
            jput!(o, "lms_signature" => verify_lms_signature(&pk, &sig, &decode_hex(&e.msg_hex).map_err(le)?).map_err(le)?);
        }
        K::Approval => {
            let ap: Uda = jas(jv)?;
            let h = res(
                &AP_PINS,
                &[d, s, c, a],
                &[&ap.dossier_blake3, &ap.spec_id, &ap.contract_id, &ap.abi_id],
            )?;
            jput!(o, "approval" => verify_lms_signed_dossier_approval(&ap, &pk, h[0], h[1], h[2], h[3]).map_err(|e| Pe::new(e.code, e.message))?);
        }
        K::Receipt => {
            let e: Usre = jas(jv)?;
            let h = res(
                &RC_PINS,
                &[art, cl],
                &[&e.receipt.artifact_blake3, &e.receipt.claim_id],
            )?;
            let v =
                verify_lms_signed_release_receipt(&e, &pk, &rp(), h[0], h[1]).map_err(Pe::from)?;
            jput!(o, "live_replayed" => v.live_replayed(), "offline_non_live_authentication" => v.offline_non_live_authentication(),
                "verification_depth" => v.verification_depth().as_str(), "statement_authority" => v.statement_authority().map(|x| x.as_str()), "receipt_signature" => v);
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
pub fn parse_boundary_audit_args(r: &[S]) -> Er<Baa> {
    let (p, w) = v_ba(&av(r)).map_err(|e| mce(e, r, "boundary-audit", UK))?;
    ensure_err!(
        w.subcommand_tag() == 4 && w.flag_pairs_checked() * 2 == r.len(),
        cerr(E_U, "boundary-audit")
    );
    Ok(Baa {
        receipt_path: r[p.receipt_idx].clone().into(),
        vermilion_report_path: cp(r, p.vermilion_idx),
        out_path: cp(r, p.out_idx),
        expected_artifact_blake3: co(r, p.artifact_idx),
        expected_claim_id: co(r, p.claim_idx),
    })
}
pub fn run_boundary_audit(a: &Baa) -> Er<Obar> {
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
    let vm = a
        .vermilion_report_path
        .as_ref()
        .map(|p| Vbs::from_vermilion_probe_json(&rd(p, "E_IO")?).map_err(Pe::from))
        .transpose()?;
    let r = audit_untrusted_receipt_offline(
        &u,
        &rp(),
        opt32(&a.expected_artifact_blake3, F_ART)?,
        opt32(&a.expected_claim_id, F_CLM)?,
        vm,
    )
    .map_err(Pe::from)?;
    if let Some(o) = &a.out_path {
        fs::write(o, format!("{}\n", to_pj(&r).map_err(|e| fe("E_IO", e))?))
            .map_err(|e| fe("E_IO", e))?;
    }
    Ok(r)
}
fn ppvh(r: &[S], sub: &str) -> Er<Pvh> {
    let (p, w) = v_pvh(&av(r)).map_err(|e| mce(e, r, sub, UK))?;
    ensure_err!(
        w.subcommand_tag() == 1 && w.bool_flags_checked() == 0,
        cerr(E_U, sub)
    );
    Ok(Pvh {
        elf_path: r[p.elf_idx].clone().into(),
        vaddr: p.vaddr,
        len: p.len,
        expected_blake3: co(r, p.expected_b3_idx),
        generation: p.generation,
    })
}
fn preg(r: &[S], sub: &str) -> Er<Reg> {
    let mut ix = vec![0; r.len()];
    let (p, w) = v_reg(&av(r), &mut ix).map_err(|e| mce(e, r, sub, UK))?;
    ensure_err!(w.subcommand_tag() == 2, cerr(E_U, sub));
    Ok(Reg {
        registry_path: r[p.registry_idx].clone().into(),
        required_kernels: ix[..p.require_kernel_count]
            .iter()
            .map(|&i| parse_require_kernel_spec(&r[i]))
            .collect::<Er<Vec<_>>>()?,
        out_adoc_path: cp(r, p.out_adoc_idx),
    })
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
    let r = &args[2..];
    match cls_sub(sub.as_bytes()) {
        Sub::PropagateHash => {
            println!(
                "{}",
                json!({"status": "error", "verified": false, "code": E_U, "error": "use `noble-lower propagate-hash`"})
            );
            std::process::exit(2);
        }
        Sub::VerifyStaticPvhEntry => run(
            ppvh(r, sub),
            &[V_OK],
            false,
            |_| None,
            run_verify_static_pvh_entry,
        ),
        Sub::CheckClaimRegistry => run(
            preg(r, sub),
            &["passed"],
            false,
            |_| None,
            run_check_claim_registry,
        ),
        Sub::VerifyLmsEnvelope => run(
            plms(r, sub),
            &[V_OK],
            true,
            |a| Some(("kind", a.0.as_str())),
            rlms,
        ),
        Sub::BoundaryAudit => run(
            parse_boundary_audit_args(r),
            &["admitted", "live_replayed"],
            true,
            |_| None,
            run_boundary_audit,
        ),
        Sub::LegacyArchived(i) => xjson(
            "error",
            LEG_BK[leg_tag(i) as usize],
            None,
            &cerr(E_U, format!("legacy `{sub}` archived")),
            false,
            2,
        ),
        Sub::Unknown => false,
    }
}
