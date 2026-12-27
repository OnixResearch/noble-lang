use crate::{
    loader_image::*,
    pcc_elf::*,
    pcc_err as cerr,
    pcc_report::*,
    pqc_lms::*,
    release::{boundary_ledger::*, check::decode_hex_32, receipt::*},
    strict_json::*,
};
use alloc::{borrow::ToOwned, string::String, vec, vec::Vec};
use noble_pcc_elf_core::tcb_parsers::pcc_elf_cli_core::cli_api::*;
pub use noble_pcc_elf_core::tcb_parsers::pcc_elf_cli_core::{
    PccLmsEnvelopeKind as VerifyLmsEnvelopeKind, E_PCC_CLI_UNKNOWN_FLAG as E_CLI_UNKNOWN_FLAG,
};
use noble_verify_core::{
    option_b_dag::decode_utf8_string,
    ports::{concat_strs, HostIoPort, JsonWriter},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type Pe = PccElfError;
type Er<T = ()> = ElfRes<T>;

#[cfg_attr(verus_keep_ghost, verus_verify)]
const UK: &'static str = E_CLI_UNKNOWN_FLAG;

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn rd<P: HostIoPort>(io: &P, p: &str, c: &'static str) -> Er<String> {
    let bytes = match io.read_file(p, None) {
        Ok(v) => v,
        Err(e) => return Err(cerr(c, e.message)),
    };
    match decode_utf8_string(bytes.as_slice()) {
        Some(s) => Ok(s),
        None => Err(cerr(c, "invalid utf8".to_owned())),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn av<'a>(a: &'a [String]) -> Vec<&'a [u8]> {
    let mut out: Vec<&'a [u8]> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= a@.len(), decreases a@.len() - i))]
    while i < a.len() {
        out.push(a[i].as_str().as_bytes());
        i = i + 1;
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn co(r: &[String], o: Option<usize>) -> Option<String> {
    match o {
        Some(i) if i < r.len() => Some(r[i].clone()),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn mce(e: Ce, r: &[String], cmd: &str, unk: &str) -> Pe {
    match e {
        Ce::UnknownFlag(i) => {
            let arg = if i < r.len() { r[i].as_str() } else { "" };
            Pe::new(unk, concat_strs(&[cmd, ": ", arg]))
        }
        Ce::MissingFlagValue(i) | Ce::DuplicateBoolFlag(i) => {
            let arg = if i < r.len() { r[i].as_str() } else { "" };
            Pe::new(E_U, concat_strs(&[cmd, ": ", arg]))
        }
        Ce::MismatchedLmsPinFlag(i) => {
            let fl = if i < LMS_FL.len() { LMS_FL[i] } else { "" };
            cerr(UK, fl.to_owned())
        }
        _ => cerr(e.error_code(), cmd.to_owned()),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cli_arg_val_checked(a: &[String], f: &str) -> Er<Option<String>> {
    let v = av(a);
    let idx = match f_val(v.as_slice(), f.as_bytes()) {
        Ok(o) => o,
        Err(_) => return Err(cerr(E_U, f.to_owned())),
    };
    Ok(co(a, idx))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn cli_has_flag(a: &[String], f: &str) -> bool {
    let v = av(a);
    has_fl(v.as_slice(), f.as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_opt_u64_checked(a: &[String], f: &str) -> Er<Option<u64>> {
    let v = av(a);
    let idx = match f_val(v.as_slice(), f.as_bytes()) {
        Ok(o) => o,
        Err(_) => return Err(cerr(E_U, f.to_owned())),
    };
    match idx {
        Some(i) if i < v.len() => match p_u64(v[i]) {
            Ok(n) => Ok(Some(n)),
            Err(_) => Err(cerr(E_U, f.to_owned())),
        },
        _ => Ok(None),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn check_flag_allowlist(r: &[String], cmd: &str, vf: &[&str], bf: &[&str], unk: &str) -> Er {
    let v = av(r);
    let w = match v_allow(v.as_slice(), vf, bf) {
        Ok(val) => val,
        Err(e) => return Err(mce(e, r, cmd, unk)),
    };
    if w.arg_count() != r.len() {
        return Err(cerr(E_U, cmd.to_owned()));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
struct LmsEnv(
    VerifyLmsEnvelopeKind,
    String,
    String,
    [Option<String>; 6],
    Cw,
);

#[cfg_attr(verus_keep_ghost, verus_verify)]
struct RawLmsEnv {
    msg_hex: String,
    sig_hex: String,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl RawLmsEnv {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from_json_obj(obj: DecodeObj<'_>) -> Result<Self, DecodeObjError> {
        let allowed: [&str; 2] = ["msg_hex", "sig_hex"];
        obj.check_keys(&allowed)?;
        Ok(Self {
            msg_hex: obj.string("msg_hex")?,
            sig_hex: obj.string("sig_hex")?,
        })
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn plms(r: &[String], sub: &str) -> Er<LmsEnv> {
    let v = av(r);
    let (p, w) = match v_lms(v.as_slice()) {
        Ok(val) => val,
        Err(e) => return Err(mce(e, r, sub, UK)),
    };
    if p.input_idx >= r.len() || p.pubkey_idx >= r.len() {
        return Err(cerr(E_U, sub.to_owned()));
    }
    let pins: [Option<String>; 6] = [
        co(r, p.pin_indices[0]),
        co(r, p.pin_indices[1]),
        co(r, p.pin_indices[2]),
        co(r, p.pin_indices[3]),
        co(r, p.pin_indices[4]),
        co(r, p.pin_indices[5]),
    ];
    Ok(LmsEnv(
        p.kind,
        r[p.input_idx].clone(),
        r[p.pubkey_idx].clone(),
        pins,
        w,
    ))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn resolve_pins(
    ns: &[&'static str],
    xs: &[&Option<String>],
    fbs: &[&str],
    w: &mut JsonWriter,
) -> Er<Vec<[u8; 32]>> {
    if ns.len() != xs.len() || ns.len() != fbs.len() {
        return Err(cerr(E_U, "pin length mismatch".to_owned()));
    }
    let mut pf: Vec<&'static str> = Vec::new();
    let mut out: Vec<[u8; 32]> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= ns@.len(), ns@.len() == xs@.len(), ns@.len() == fbs@.len(), decreases ns@.len() - i))]
    while i < ns.len() {
        let raw_h = match xs[i] {
            Some(s) => {
                pf.push(ns[i]);
                s.as_str()
            }
            None => fbs[i],
        };
        let d = match decode_hex_32(raw_h, ns[i]) {
            Ok(val) => val,
            Err(e) => return Err(cerr(E_BH, e.message)),
        };
        out.push(d);
        i = i + 1;
    }
    w.field_bool("all_expected_pins_supplied", all_pins(pf.len(), ns.len()));
    w.field_static_str_slice("pinned_fields", pf.as_slice());
    Ok(out)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn rlms<P: HostIoPort>(io: &P, env: &LmsEnv) -> Er<String> {
    let LmsEnv(k, inp, pkh, pins, w) = env;
    if w.subcommand_tag() != 3 || w.lms_kind_tag() != k.tag() {
        return Err(cerr(E_U, k.as_str().to_owned()));
    }
    let pk = match LmsPublicKey::from_hex(pkh.as_str()) {
        Ok(v) => v,
        Err(e) => return Err(cerr(e.code, e.message)),
    };
    let raw = rd(io, inp.as_str(), E_LIO)?;
    let map = match parse_strict_json_mapped(raw.as_str(), E_JP, E_JP, "LMS") {
        Ok(m) => m,
        Err((c, m)) => return Err(cerr(c, m)),
    };
    let obj = DecodeObj::new(&map);
    let mut jw = JsonWriter::new(true);
    jw.begin_obj();
    jw.field_str("status", V_OK);
    jw.field_bool("verified", true);
    jw.field_str("kind", k.as_str());
    match k {
        VerifyLmsEnvelopeKind::Raw => {
            let e = match RawLmsEnv::from_json_obj(obj) {
                Ok(v) => v,
                Err(err) => {
                    let (c, m) = map_decode_err(err, E_JP, E_JP, E_JP, "LMS");
                    return Err(cerr(c, m));
                }
            };
            let sig = match LmsSignature::from_hex(e.sig_hex.as_str()) {
                Ok(v) => v,
                Err(err) => return Err(cerr(err.code, err.message)),
            };
            let msg = match decode_hex(e.msg_hex.as_str()) {
                Ok(v) => v,
                Err(err) => return Err(cerr(err.code, err.message)),
            };
            let vs = match verify_lms_signature(&pk, &sig, msg.as_slice()) {
                Ok(v) => v,
                Err(err) => return Err(cerr(err.code, err.message)),
            };
            vs.write_json_field("lms_signature", &mut jw);
        }
        VerifyLmsEnvelopeKind::Approval => {
            let ap = match UntrustedLmsDossierApproval::from_json_obj(obj) {
                Ok(v) => v,
                Err(err) => {
                    let (c, m) = map_decode_err(err, E_JP, E_JP, E_JP, "LMS");
                    return Err(cerr(c, m));
                }
            };
            let h = resolve_pins(
                &AP_PINS,
                &[&pins[0], &pins[1], &pins[2], &pins[3]],
                &[
                    ap.dossier_blake3.as_str(),
                    ap.spec_id.as_str(),
                    ap.contract_id.as_str(),
                    ap.abi_id.as_str(),
                ],
                &mut jw,
            )?;
            if h.len() != 4 {
                return Err(cerr(E_U, "pins".to_owned()));
            }
            let va = match verify_lms_signed_dossier_approval(&ap, &pk, h[0], h[1], h[2], h[3]) {
                Ok(v) => v,
                Err(err) => return Err(Pe::new(err.code, err.message)),
            };
            va.write_json_field("approval", &mut jw);
        }
        VerifyLmsEnvelopeKind::Receipt => {
            let e = match UntrustedLmsSignedReceiptEnvelope::from_json_obj(obj) {
                Ok(v) => v,
                Err(err) => {
                    let (c, m) = map_decode_err(err, E_JP, E_JP, E_JP, "LMS");
                    return Err(cerr(c, m));
                }
            };
            let h = resolve_pins(
                &RC_PINS,
                &[&pins[4], &pins[5]],
                &[
                    e.receipt.artifact_blake3.as_str(),
                    e.receipt.claim_id.as_str(),
                ],
                &mut jw,
            )?;
            if h.len() != 2 {
                return Err(cerr(E_U, "pins".to_owned()));
            }
            let pol = ReleasePolicy::pinned_435();
            let v = match verify_lms_signed_release_receipt(&e, &pk, &pol, h[0], h[1]) {
                Ok(val) => val,
                Err(err) => return Err(Pe::from(err)),
            };
            jw.field_bool("live_replayed", v.live_replayed());
            jw.field_bool(
                "offline_non_live_authentication",
                v.offline_non_live_authentication(),
            );
            jw.field_str("verification_depth", v.verification_depth().as_str());
            let sa_opt = match v.statement_authority() {
                Some(x) => Some(x.as_str()),
                None => None,
            };
            jw.field_opt_str("statement_authority", sa_opt, false);
            v.write_json_field("receipt_signature", &mut jw);
        }
    }
    jw.end_obj();
    Ok(jw.finish())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryAuditArgs {
    pub receipt_path: String,
    pub vermilion_report_path: Option<String>,
    pub out_path: Option<String>,
    pub expected_artifact_blake3: Option<String>,
    pub expected_claim_id: Option<String>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_boundary_audit_args(r: &[String]) -> Er<BoundaryAuditArgs> {
    let v = av(r);
    let (p, w) = match v_ba(v.as_slice()) {
        Ok(val) => val,
        Err(e) => return Err(mce(e, r, "boundary-audit", UK)),
    };
    if w.subcommand_tag() != 4
        || w.flag_pairs_checked()
            .saturating_add(w.flag_pairs_checked())
            != r.len()
        || p.receipt_idx >= r.len()
    {
        return Err(cerr(E_U, "boundary-audit".to_owned()));
    }
    Ok(BoundaryAuditArgs {
        receipt_path: r[p.receipt_idx].clone(),
        vermilion_report_path: co(r, p.vermilion_idx),
        out_path: co(r, p.out_idx),
        expected_artifact_blake3: co(r, p.artifact_idx),
        expected_claim_id: co(r, p.claim_idx),
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn run_boundary_audit<P: HostIoPort>(
    io: &P,
    a: &BoundaryAuditArgs,
) -> Er<OfflineBoundaryAuditReport> {
    let raw = rd(io, a.receipt_path.as_str(), "E_IO")?;
    let u = match UntrustedReceipt::from_json_str(raw.as_str()) {
        Ok(v) => v,
        Err(e) => return Err(Pe::from(e)),
    };
    let vm = match &a.vermilion_report_path {
        Some(p) => {
            let vraw = rd(io, p.as_str(), "E_IO")?;
            match VermilionCoreBoundarySummary::from_vermilion_probe_json(vraw.as_str()) {
                Ok(v) => Some(v),
                Err(e) => return Err(Pe::from(e)),
            }
        }
        None => None,
    };
    let ea = match &a.expected_artifact_blake3 {
        Some(h) => match decode_hex_32(h.as_str(), F_ART) {
            Ok(v) => Some(v),
            Err(e) => return Err(Pe::from(e)),
        },
        None => None,
    };
    let ec = match &a.expected_claim_id {
        Some(h) => match decode_hex_32(h.as_str(), F_CLM) {
            Ok(v) => Some(v),
            Err(e) => return Err(Pe::from(e)),
        },
        None => None,
    };
    let pol = ReleasePolicy::pinned_435();
    let r = match audit_untrusted_receipt_offline(&u, &pol, ea, ec, vm) {
        Ok(v) => v,
        Err(e) => return Err(Pe::from(e)),
    };
    if let Some(o) = &a.out_path {
        let mut s = r.to_json_string_pretty();
        let out_s = concat_strs(&[s.as_str(), "\n"]);
        s = out_s;
        if let Err(e) = io.write_file(o.as_str(), s.as_str().as_bytes(), false, None) {
            return Err(cerr("E_IO", e.message));
        }
    }
    Ok(r)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ppvh(r: &[String], sub: &str) -> Er<VerifyStaticPvhEntryArgs> {
    let v = av(r);
    let (p, w) = match v_pvh(v.as_slice()) {
        Ok(val) => val,
        Err(e) => return Err(mce(e, r, sub, UK)),
    };
    if w.subcommand_tag() != 1 || w.bool_flags_checked() != 0 || p.elf_idx >= r.len() {
        return Err(cerr(E_U, sub.to_owned()));
    }
    Ok(VerifyStaticPvhEntryArgs {
        elf_path: r[p.elf_idx].clone(),
        vaddr: p.vaddr,
        len: p.len,
        expected_blake3: co(r, p.expected_b3_idx),
        generation: p.generation,
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn preg(r: &[String], sub: &str) -> Er<CheckClaimRegistryArgs> {
    let v = av(r);
    let mut ix = vec![0usize; r.len()];
    let (p, w) = match v_reg(v.as_slice(), ix.as_mut_slice()) {
        Ok(val) => val,
        Err(e) => return Err(mce(e, r, sub, UK)),
    };
    if w.subcommand_tag() != 2 || p.registry_idx >= r.len() {
        return Err(cerr(E_U, sub.to_owned()));
    }
    let cnt = if p.require_kernel_count <= ix.len() {
        p.require_kernel_count
    } else {
        ix.len()
    };
    let mut reqs: Vec<ReleaseKernelQuery> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= cnt <= ix@.len(), decreases cnt - i))]
    while i < cnt {
        let idx = ix[i];
        if idx >= r.len() {
            return Err(cerr(E_U, sub.to_owned()));
        }
        reqs.push(parse_require_kernel_spec(r[idx].as_str())?);
        i = i + 1;
    }
    Ok(CheckClaimRegistryArgs {
        registry_path: r[p.registry_idx].clone(),
        required_kernels: reqs,
        out_adoc_path: co(r, p.out_adoc_idx),
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn emit_err_json<P: HostIoPort>(
    io: &P,
    st: &str,
    bks: &[&str],
    ex: Option<(&str, &str)>,
    e: &Pe,
    pp: bool,
    ec: i32,
) -> Option<i32> {
    let mut w = JsonWriter::new(pp);
    w.begin_obj();
    w.field_str("status", st);
    w.field_str("error_code", e.code.as_str());
    w.field_str("error", e.message.as_str());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= bks@.len(), decreases bks@.len() - i))]
    while i < bks.len() {
        w.field_bool(bks[i], false);
        i = i + 1;
    }
    if let Some((k, v)) = ex {
        w.field_str(k, v);
    }
    w.end_obj();
    let line = concat_strs(&[w.finish().as_str(), "\n"]);
    io.write_stdout(line.as_str());
    Some(ec)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn try_dispatch_pcc_cli<P: HostIoPort>(io: &P, args: &[String]) -> Option<i32> {
    if args.len() < 2 {
        return None;
    }
    let sub = args[1].as_str();
    let r = &args[2..args.len()];
    match cls_sub(sub.as_bytes()) {
        Sub::PropagateHash => {
            let mut w = JsonWriter::new(false);
            w.begin_obj();
            w.field_str("status", "error");
            w.field_bool("verified", false);
            w.field_str("code", E_U);
            w.field_str("error", "use `noble-lower propagate-hash`");
            w.end_obj();
            let line = concat_strs(&[w.finish().as_str(), "\n"]);
            io.write_stdout(line.as_str());
            Some(2)
        }
        Sub::VerifyStaticPvhEntry => {
            let a = match ppvh(r, sub) {
                Ok(v) => v,
                Err(e) => return emit_err_json(io, "error", &[V_OK], None, &e, false, 2),
            };
            match run_verify_static_pvh_entry(io, &a) {
                Ok(rep) => {
                    let line = concat_strs(&[rep.to_json_string_pretty().as_str(), "\n"]);
                    io.write_stdout(line.as_str());
                    Some(0)
                }
                Err(e) => emit_err_json(io, "rejected", &[V_OK], None, &e, true, 1),
            }
        }
        Sub::CheckClaimRegistry => {
            let a = match preg(r, sub) {
                Ok(v) => v,
                Err(e) => return emit_err_json(io, "error", &["passed"], None, &e, false, 2),
            };
            match run_check_claim_registry(io, &a) {
                Ok(rep) => {
                    let line = concat_strs(&[rep.to_json_string_pretty().as_str(), "\n"]);
                    io.write_stdout(line.as_str());
                    Some(0)
                }
                Err(e) => emit_err_json(io, "rejected", &["passed"], None, &e, true, 1),
            }
        }
        Sub::VerifyLmsEnvelope => {
            let a = match plms(r, sub) {
                Ok(v) => v,
                Err(e) => return emit_err_json(io, "error", &[V_OK], None, &e, true, 2),
            };
            match rlms(io, &a) {
                Ok(js) => {
                    let line = concat_strs(&[js.as_str(), "\n"]);
                    io.write_stdout(line.as_str());
                    Some(0)
                }
                Err(e) => emit_err_json(
                    io,
                    "rejected",
                    &[V_OK],
                    Some(("kind", a.0.as_str())),
                    &e,
                    true,
                    1,
                ),
            }
        }
        Sub::BoundaryAudit => {
            let a = match parse_boundary_audit_args(r) {
                Ok(v) => v,
                Err(e) => {
                    return emit_err_json(
                        io,
                        "error",
                        &["admitted", "live_replayed"],
                        None,
                        &e,
                        true,
                        2,
                    )
                }
            };
            match run_boundary_audit(io, &a) {
                Ok(rep) => {
                    let line = concat_strs(&[rep.to_json_string_pretty().as_str(), "\n"]);
                    io.write_stdout(line.as_str());
                    Some(0)
                }
                Err(e) => emit_err_json(
                    io,
                    "rejected",
                    &["admitted", "live_replayed"],
                    None,
                    &e,
                    true,
                    1,
                ),
            }
        }
        Sub::LegacyArchived(i) => {
            let tag = leg_tag(i) as usize;
            let bks: &[&str] = match tag {
                0 => &["certified"],
                1 => &["passed", "admitted"],
                2 => &[V_OK],
                _ => &[],
            };
            let err = cerr(E_U, concat_strs(&["legacy `", sub, "` archived"]));
            emit_err_json(io, "error", bks, None, &err, false, 2)
        }
        Sub::Unknown => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn dispatch_pcc_cli<P: HostIoPort>(io: &P, args: &[String]) -> i32 {
    let usage = "noble-pcc 0.1.0 — Trusted Noble SSA Proof-Carrying Code Consumer\n\n\
Subcommands:\n  verify-static-pvh-entry  verify-lms-envelope  \
boundary-audit  check-claim-registry\n";
    if args.len() == 2 {
        let sub = args[1].as_str();
        if sub == "--version" {
            io.write_stdout("noble-pcc 0.1.0\n");
            return 0;
        }
        if sub == "--help" || sub == "-h" {
            io.write_stderr(usage);
            return 0;
        }
    }
    match try_dispatch_pcc_cli(io, args) {
        Some(code) => code,
        None => {
            io.write_stderr(usage);
            2
        }
    }
}
