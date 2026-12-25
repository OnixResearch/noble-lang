use crate::{
    b3_bytes, chk, cli_opt, cli_read_bytes, cli_req, def_fixed, from_json, h32, hex32, need,
    parse_json, parse_lms_pubkey_hex, read_text, req_all, req_wc, wc_getters, werr, WRes,
    OFFLINE_STRUCTURAL_MODE,
};
use noble_pcc::{
    loader_image::{DynamicCarrier, LoaderImage},
    pqc_lms::LmsPublicKey,
    release::{
        ReleasePolicy, UntrustedReceipt, RELEASE_NANODA_STACK_BYTES, RELEASE_RECEIPT_SCHEMA,
        RELEASE_TRUST_MODEL,
    },
};
use noble_pcc_elf_core::{
    elf64_loader::*,
    tcb_parsers::elf_so_audit_core::{
        verify_elf_so_envelope_custody, verify_elf_so_segment_wx_policy,
        verify_elf_so_symbol_gap_policy,
    },
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
pub const BOUNDARY_PACKAGE_SCHEMA: &str = "boundary-package/v1";
pub const UNVERIFIED_BUILD_ARTIFACT_STATUS: &str = "unverified-build-artifact";
pub const TRIPLE_KERNEL_ADMITTED_STATUS: &str = "triple-kernel-admitted";
pub const IMPL_CERT_DOMAIN: &str = "noble-impl-cert/v1";
pub const BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN: &str = "noble-lms-boundary-package/v1";
pub const BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA: &str = "noble-lms-boundary-package-envelope/v1";
pub const BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN_V2: &str = "noble-lms-boundary-package/v2";
pub const BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA: &str = "noble-lms-boundary-package-envelope/v2";
pub const AUTHENTICATED_UNREPLAYED_STATUS: &str = "authenticated_unreplayed";
mod envelope;
pub use envelope::{
    canonical_boundary_package_signing_message, canonical_boundary_package_signing_message_v2,
    BoundaryPackageSigningInputs, BoundaryPackageSigningInputsV2,
    UntrustedBoundaryPackageLmsEnvelope, UntrustedBoundaryPackageLmsEnvelopeV2,
};
use envelope::{verify_lms_boundary_envelope, verify_lms_boundary_envelope_any};
type S = String;
type B3 = [u8; 32];
macro_rules! we {
    ($s:literal) => {
        concat!("E_WITNESS_", $s)
    };
}
macro_rules! ef {
    ($s:literal) => {
        concat!("E_WITNESS_ELF_", $s)
    };
}
pub(crate) fn hash_len_prefixed_strs(h: &mut blake3::Hasher, parts: &[&str]) {
    for &p in parts {
        h.update(&(p.len() as u64).to_le_bytes());
        h.update(p.as_bytes());
        h.update(&[0]);
    }
}
pub fn compute_impl_cert_blake3(
    abi_id: &str,
    so_b3: &str,
    sym_b3: &str,
    ssa_b3: &str,
    merkle_v2: &str,
    rcpt_b3: &str,
) -> S {
    let mut h = blake3::Hasher::new();
    h.update(IMPL_CERT_DOMAIN.as_bytes());
    h.update(&[0]);
    hash_len_prefixed_strs(&mut h, &[abi_id, so_b3, sym_b3, ssa_b3, merkle_v2, rcpt_b3]);
    h.finalize().to_hex().to_string()
}
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedElfSecuritySummary {
    elf_type: S,
    wx_clean: bool,
    pt_load_count: usize,
    dt_needed_count: usize,
    dt_init_present: bool,
    dt_fini_present: bool,
    dt_textrel_present: bool,
    dt_reloc_present: bool,
}
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedBoundaryPccAdmission {
    receipt_schema: S,
    subject_kind: S,
    trust_model: S,
    nanoda_stack_size_bytes: u64,
    stmt_blake3: S,
    semantics_blake3: S,
    pcc_receipt_filename: S,
    pcc_receipt_blake3: S,
    release_receipt_blake3: S,
    release_receipt: serde_json::Value,
    lms_envelope_filename: S,
    lms_envelope_blake3: S,
    lms_pubkey_hex: S,
    lms_leaf_index_q: u32,
    lms_envelope: UntrustedBoundaryPackageLmsEnvelope,
}
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedBoundaryManifest {
    schema: S,
    admission_status: S,
    trust_role: S,
    fn_name: S,
    so_filename: S,
    header_filename: S,
    alloc_map_filename: S,
    spec_id: S,
    contract_id: S,
    abi_id: S,
    dossier_blake3: S,
    ssa_blake3: S,
    merkle_v2_blake3: S,
    so_blake3: S,
    so_size_bytes: usize,
    symbol_vaddr: u64,
    symbol_text_len: usize,
    symbol_text_blake3: S,
    alloc_map_blake3: S,
    header_blake3: S,
    static_stack_bound_bytes: usize,
    frame_bytes: usize,
    saved_callee_regs: Vec<S>,
    elf_security: UntrustedElfSecuritySummary,
    impl_cert_blake3: Option<S>,
    pcc_admission: Option<UntrustedBoundaryPccAdmission>,
    payload_blake3: S,
    keyed_mac_blake3: S,
    export_aliases: BTreeMap<S, S>,
}
def_fixed!(SoFixed, SO_FIXED, {
    status: &'static str = AUTHENTICATED_UNREPLAYED_STATUS,
    authenticated: bool = true,
    verified: bool = false,
    verification_mode: &'static str = OFFLINE_STRUCTURAL_MODE,
    live_replayed: bool = false,
    static_only_no_dlopen: bool = true,
    replayed_symbol_count: usize = 0,
    verified_symbol_count: usize = 0,
    exec_pt_load_count: usize = 1,
    wx_clean: bool = true,
    dt_needed_count: usize = 0,
});
#[doc = "```compile_fail,E0451\nuse noble_witness_check::VerifiedPackageSoWitness as W; fn f() -> W { W { fx: todo!(), admitted: todo!(), independent_kernel_verified: todo!(), manifest_schema: todo!(), spec_id: todo!(), contract_id: todo!(), abi_id: todo!(), so_blake3: todo!(), artifact_blake3: todo!(), unverified_text_bytes: todo!(), verified_text_bytes: todo!(), trailing_padding_bytes: todo!(), exported_symbol_count: todo!(), authenticated_symbol_count: todo!(), lms_leaf_index_q: todo!(), lms_pubkey_blake3: todo!() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedPackageSoWitness {
    #[serde(flatten)]
    fx: SoFixed,
    admitted: bool,
    independent_kernel_verified: bool,
    manifest_schema: S,
    spec_id: S,
    contract_id: S,
    abi_id: S,
    so_blake3: String,
    artifact_blake3: S,
    unverified_text_bytes: u64,
    verified_text_bytes: usize,
    trailing_padding_bytes: usize,
    exported_symbol_count: usize,
    authenticated_symbol_count: usize,
    lms_leaf_index_q: u32,
    lms_pubkey_blake3: S,
}
impl VerifiedPackageSoWitness {
    wc_getters!(
        sub fx [status]: &'static str;
        sub fx [authenticated, verified, live_replayed]: bool;
        sub fx [replayed_symbol_count, verified_symbol_count]: usize;
        copy [admitted, independent_kernel_verified]: bool;
        str [artifact_blake3];
        copy [unverified_text_bytes]: u64;
        copy [verified_text_bytes, exported_symbol_count, authenticated_symbol_count]: usize;
        copy [lms_leaf_index_q]: u32;
    );
}
pub(crate) struct Audited(
    usize,
    usize,
    usize,
    u64,
    usize,
    BTreeMap<S, (B3, usize, u64)>,
);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct VerifiedPackageIdentity {
    pub(crate) spec_id: B3,
    pub(crate) contract_id: B3,
    pub(crate) abi_id: B3,
    pub(crate) so_blake3: B3,
    pub(crate) symbol_text_blake3: B3,
}
fn r32(b: &[u8], o: usize, c: &'static str) -> WRes<u32> {
    need(read_u32_le(b, o), c)
}
fn r64(b: &[u8], o: usize, c: &'static str) -> WRes<u64> {
    need(read_u64_le(b, o), c)
}
fn usz(v: u64, c: &'static str) -> WRes<usize> {
    usize::try_from(v).map_err(|_| werr(c, "ovf"))
}
fn slice_at<'a>(so: &'a [u8], off: u64, sz: u64, c: &'static str) -> WRes<&'a [u8]> {
    let o = usz(off, c)?;
    let end = need(o.checked_add(usz(sz, c)?), c)?;
    need(so.get(o..end), c)
}
fn map_vaddr<'a>(so: &'a [u8], loads: &[PtLoadEntry], va: u64, sz: u64) -> WRes<&'a [u8]> {
    let dm = ef!("DYNAMIC_VIEW_MISMATCH");
    let seg =
        loads[find_containing_pt_load(loads, va, sz, PF_R, PF_X).map_err(|_| werr(dm, "map"))?];
    let d = va - seg.p_vaddr;
    chk(d.checked_add(sz).is_some_and(|e| e <= seg.p_filesz), dm)?;
    slice_at(so, need(seg.p_offset.checked_add(d), dm)?, sz, dm)
}
pub(crate) fn extract_single_wx_clean_pf_x<'a>(
    so: &'a [u8],
    oob: &'static str,
) -> WRes<(
    Elf64HeaderInfo,
    LoaderImage<DynamicCarrier>,
    PtLoadEntry,
    &'a [u8],
)> {
    let ehdr = parse_elf64_header(so).map_err(|e| werr(ef!("HEADER"), format!("{e:?}")))?;
    chk(ehdr.e_type == ET_DYN, ef!("TYPE"))?;
    let img = LoaderImage::<DynamicCarrier>::from_bytes(so.to_vec(), 0)
        .map_err(|e| werr(we!("LOADER_IMAGE"), format!("{e}")))?;
    let mut ex = img
        .pt_loads()
        .iter()
        .copied()
        .filter(|s| (s.p_flags & PF_X) != 0);
    let (Some(seg), None) = (ex.next(), ex.next()) else {
        return Err(werr(oob, "1 PF_X"));
    };
    req_all(&[
        ((seg.p_flags & PF_W) == 0, ef!("WX_VIOLATION")),
        (seg.p_memsz == seg.p_filesz, we!("UNVERIFIED_EXEC_BYTES")),
    ])?;
    Ok((
        ehdr,
        img,
        seg,
        slice_at(so, seg.p_offset, seg.p_filesz, oob)?,
    ))
}
fn read_dynstr(dynstr: &[u8], off: u32) -> WRes<&str> {
    let se = ef!("DYNSYM");
    let t = need(dynstr.get(off as usize..), se)?;
    let end = need(t.iter().position(|&b| b == 0), se)?;
    std::str::from_utf8(&t[..end]).map_err(|_| werr(se, "UTF8"))
}
fn audit_pt_dynamic(
    so: &[u8],
    po: usize,
    pn: usize,
    loads: &[PtLoadEntry],
) -> WRes<(u64, u64, u64, u64)> {
    let (mut pd, mut gs, mut t, pe, de, dm) = (
        0u8,
        0u8,
        [None::<u64>; 7],
        ef!("PHDR"),
        ef!("DYNAMIC"),
        ef!("DYNAMIC_VIEW_MISMATCH"),
    );
    for i in 0..pn {
        let b = need(
            i.checked_mul(ELF64_PHENTSIZE as usize)
                .and_then(|o| po.checked_add(o)),
            pe,
        )?;
        match r32(so, b, pe)? {
            3 => return Err(werr(ef!("INTERP_FORBIDDEN"), "PT_INTERP")),
            7 => return Err(werr(ef!("TLS_FORBIDDEN"), "PT_TLS")),
            0x6474_e551 => {
                req_wc!(
                    (r32(so, b + 4, pe)? & PF_X) == 0,
                    ef!("EXEC_STACK_FORBIDDEN"),
                    "PT_GNU_STACK"
                );
                gs += 1;
            }
            2 => {
                pd += 1;
                chk(pd == 1, pe)?;
                let (o, v, f, m) = (
                    r64(so, b + 8, pe)?,
                    r64(so, b + 16, pe)?,
                    r64(so, b + 32, pe)?,
                    r64(so, b + 40, pe)?,
                );
                chk(m == f && f >= 16 && f.is_multiple_of(16), dm)?;
                let (raw, mut nul) = (slice_at(so, o, f, pe)?, false);
                chk(map_vaddr(so, loads, v, f)? == raw, dm)?;
                for ch in raw.chunks_exact(16) {
                    let (tag, val) = (r64(ch, 0, de)? as i64, r64(ch, 8, de)?);
                    if tag == 0 {
                        nul = true;
                        break;
                    }
                    let s = match tag {
                        30 if (val & 4) == 0 => 6,
                        _ => [4, 5, 6, 10, 11, 14]
                            .iter()
                            .position(|&k| k == tag)
                            .ok_or_else(|| werr(ef!("DYNAMIC_FORBIDDEN"), format!("0x{tag:x}")))?,
                    };
                    chk(t[s].replace(val).is_none(), de)?;
                }
                chk(nul, de)?;
            }
            _ => {}
        }
    }
    chk(pd == 1, pe)?;
    req_wc!(gs == 1, ef!("EXEC_STACK_FORBIDDEN"), "PT_GNU_STACK");
    let [Some(h), Some(st), Some(sy), Some(ssz), Some(24), _, _] = t else {
        return Err(werr(de, "tags"));
    };
    chk(ssz > 0, de)?;
    Ok((h, st, sy, ssz))
}
pub(crate) fn audit_so_exported_symbols(so: &[u8]) -> WRes<BTreeMap<S, (B3, usize, u64)>> {
    Ok(audit_so_exec_zero_unverified(so, None, None)?.5)
}
fn audit_so_exec_zero_unverified(so: &[u8], sym: Option<&str>, exp: Option<&B3>) -> WRes<Audited> {
    let (ue, he, se, be, tm) = (
        we!("UNVERIFIED_EXEC_BYTES"),
        ef!("DYNSYM_HASH"),
        ef!("DYNSYM"),
        ef!("SYMBOL_BOUNDS"),
        we!("SO_TEXT_MISMATCH"),
    );
    let (ehdr, img, seg, ex) = extract_single_wx_clean_pf_x(so, ue)?;
    let (loads, va) = (img.pt_loads(), seg.p_vaddr);
    let (exec_end, mv) = (need(va.checked_add(seg.p_filesz), ue)?, |a, l| {
        map_vaddr(so, loads, a, l)
    });
    let (dh, ds, dy, dsz) = audit_pt_dynamic(
        so,
        usz(ehdr.e_phoff, ef!("PHDR"))?,
        ehdr.e_phnum as usize,
        loads,
    )?;
    let (dynstr, hh) = (mv(ds, dsz)?, mv(dh, 8)?);
    chk(dynstr.first() == Some(&0u8), se)?;
    let (nb, nc) = (r32(hh, 0, he)?, r32(hh, 4, he)?);
    chk(nb != 0 && (2..=65_536).contains(&nc), he)?;
    let words = nb as u64 + nc as u64;
    let htbl = mv(dh, (words + 2) * 4)?;
    for i in 0..words as usize {
        chk(r32(htbl, i * 4 + 8, he)? < nc, he)?;
    }
    let dynsym = mv(dy, nc as u64 * 24)?;
    chk(dynsym[..24].iter().all(|&b| b == 0), se)?;
    let (mut ranges, mut exported, mut seen, mut sel, chains) = (
        Vec::with_capacity(nc as usize),
        BTreeMap::new(),
        BTreeSet::new(),
        None,
        nb as usize * 4 + 8,
    );
    for idx in 1..nc {
        let b = idx as usize * 24;
        let (nm, info, shndx, val, sz) = (
            r32(dynsym, b, se)?,
            dynsym[b + 4],
            need(read_u16_le(dynsym, b + 6), se)?,
            r64(dynsym, b + 8, se)?,
            r64(dynsym, b + 16, se)?,
        );
        chk((info & 0xf) != 10, ef!("IFUNC_FORBIDDEN"))?;
        let sname = read_dynstr(dynstr, nm)?;
        chk(shndx != 0 && shndx < 0xff00, be)?;
        if (info & 0xf) != 2 {
            chk(!(val >= va && val < exec_end), be)?;
            continue;
        }
        let end = need(val.checked_add(sz), be)?;
        chk(
            (info >> 4) == 1
                && !sname.is_empty()
                && sz != 0
                && sz <= 262_144
                && val >= va
                && end <= exec_end,
            be,
        )?;
        chk(seen.insert(sname), se)?;
        let (mut cur, mut steps, mut hit) = (
            r32(
                htbl,
                (elf_sysv_hash(sname.as_bytes()) % nb) as usize * 4 + 8,
                he,
            )?,
            0u32,
            None,
        );
        while cur != 0 {
            chk(steps < nc && cur < nc, he)?;
            if read_dynstr(dynstr, r32(dynsym, cur as usize * 24, se)?)? == sname {
                hit = Some(cur);
                break;
            }
            cur = r32(htbl, cur as usize * 4 + chains, he)?;
            steps += 1;
        }
        chk(hit == Some(idx), he)?;
        let (rs, re) = ((val - va) as usize, (end - va) as usize);
        ranges.push((rs, re));
        exported.insert(sname.into(), (b3_bytes(&ex[rs..re]), re - rs, val));
        if sym == Some(sname) {
            sel = Some((val, rs, re));
        }
    }
    chk(!ranges.is_empty(), se)?;
    ranges.sort_unstable();
    let (mut cur, mut pad, cp) = (0usize, 0usize, |sl: &[u8]| {
        chk(
            sl.len() <= 63 && sl.iter().all(|&b| matches!(b, 0xCC | 0x90)),
            ue,
        )
    });
    for (s, e) in ranges {
        if s > cur {
            cp(&ex[cur..s])?;
            pad += s - cur;
        }
        cur = cur.max(e);
    }
    let tr = ex.len() - cur;
    cp(&ex[cur..])?;
    let (vtb, tpb, eva) = match (sym, exp) {
        (Some(_), Some(e)) => {
            let (sv, rs, re) = need(sel, we!("SYMBOL_EXTRACT"))?;
            chk(b3_bytes(&ex[rs..re]) == *e, tm)?;
            (re - rs, pad + tr, sv)
        }
        (None, Some(e)) if b3_bytes(&ex[..cur]) == *e => (cur, tr, va),
        (None, Some(e)) if tr > 0 && b3_bytes(ex) == *e => (ex.len(), 0, va),
        (None, Some(_)) => return Err(werr(tm, "PF_X")),
        (_, None) => (cur, tr, va),
    };
    Ok(Audited(ex.len(), vtb, tpb, eva, loads.len(), exported))
}
pub fn verify_package_so_bytes(
    so: &[u8],
    manifest_json: &str,
    pk: &LmsPublicKey,
    sym_ov: Option<&str>,
) -> WRes<VerifiedPackageSoWitness> {
    let (ms, id, a, q, pkb) = verify_package_so_base(so, manifest_json, pk, sym_ov)?;
    let n = a.5.len();
    let wx_w = verify_elf_so_segment_wx_policy(
        SO_FIXED.exec_pt_load_count as u64,
        SO_FIXED.wx_clean,
        false,
        false,
        SO_FIXED.dt_needed_count as u64,
        true,
    )
    .map_err(|e| werr(ef!("WX"), format!("{e:?}")))?;
    let cov_w = verify_elf_so_symbol_gap_policy(n as u64, n as u64, false, a.2 as u64, 0)
        .map_err(|e| werr(ef!("UNVERIFIED_TEXT"), format!("{e:?}")))?;
    let cust_w = verify_elf_so_envelope_custody(
        id.so_blake3 != [0u8; 32],
        id.symbol_text_blake3 != [0u8; 32],
        id.spec_id != [0u8; 32],
        !pkb.is_empty(),
        true,
        true,
        true,
    )
    .map_err(|e| werr(we!("PACKAGE_UNADMITTED"), format!("{e:?}")))?;
    let _ = (wx_w.wx_clean(), cust_w.static_only_no_dlopen());
    let [sp, ct, ab, sb, ar] = [
        &id.spec_id,
        &id.contract_id,
        &id.abi_id,
        &id.so_blake3,
        &id.symbol_text_blake3,
    ]
    .map(hex32);
    Ok(VerifiedPackageSoWitness {
        fx: SO_FIXED,
        admitted: false,
        independent_kernel_verified: false,
        manifest_schema: ms,
        spec_id: sp,
        contract_id: ct,
        abi_id: ab,
        so_blake3: sb,
        artifact_blake3: ar,
        unverified_text_bytes: a.0 as u64,
        verified_text_bytes: a.1,
        trailing_padding_bytes: cov_w.trailing_padding_bytes() as usize,
        exported_symbol_count: cov_w.exported_symbol_count() as usize,
        authenticated_symbol_count: cov_w.verified_symbol_count() as usize,
        lms_leaf_index_q: q,
        lms_pubkey_blake3: pkb,
    })
}
pub(crate) fn verify_package_so_base(
    so: &[u8],
    mjson: &str,
    pk: &LmsPublicKey,
    sym_ov: Option<&str>,
) -> WRes<(S, VerifiedPackageIdentity, Audited, u32, S)> {
    let pv = parse_json(mjson, we!("INVALID_JSON"), "manifest")?;
    let (sc, aso, pp, pu) = (
        need(pv["schema"].as_str(), we!("PACKAGE_SCHEMA"))?.to_string(),
        b3_bytes(so),
        we!("PACKAGE_PARSE"),
        we!("PACKAGE_UNADMITTED"),
    );
    if matches!(
        sc.as_str(),
        BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA | BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA
    ) {
        let (id, q, pkb) = verify_lms_boundary_envelope_any(&sc, pv, pk)?;
        chk(aso == id.so_blake3, we!("SO_DIGEST_MISMATCH"))?;
        return Ok((
            sc,
            id,
            audit_so_exec_zero_unverified(so, sym_ov, Some(&id.symbol_text_blake3))?,
            q,
            pkb,
        ));
    }
    chk(sc == BOUNDARY_PACKAGE_SCHEMA, we!("PACKAGE_SCHEMA"))?;
    let m: UntrustedBoundaryManifest = from_json(pv, pp, "bp")?;
    let es = &m.elf_security;
    req_all(&[
        (
            m.schema == BOUNDARY_PACKAGE_SCHEMA
                && m.admission_status == TRIPLE_KERNEL_ADMITTED_STATUS,
            pu,
        ),
        (m.so_size_bytes == so.len(), we!("SO_SIZE_MISMATCH")),
        (aso == h32(&m.so_blake3)?, we!("SO_DIGEST_MISMATCH")),
    ])?;
    let mstb = h32(&m.symbol_text_blake3)?;
    let a = audit_so_exec_zero_unverified(so, Some(&m.fn_name), Some(&mstb))?;
    req_all(&[
        (
            sym_ov.is_none_or(|s| s == m.fn_name)
                && a.3 == m.symbol_vaddr
                && a.1 == m.symbol_text_len,
            we!("SYMBOL_MISMATCH"),
        ),
        (
            es.elf_type == "ET_DYN"
                && es.wx_clean
                && es.pt_load_count == a.4
                && es.dt_needed_count == 0
                && !(es.dt_init_present
                    || es.dt_fini_present
                    || es.dt_textrel_present
                    || es.dt_reloc_present),
            ef!("SECURITY_MISMATCH"),
        ),
    ])?;
    let (ich, pa) = need(m.impl_cert_blake3.zip(m.pcc_admission), pu)?;
    for h in [
        &m.ssa_blake3,
        &m.alloc_map_blake3,
        &m.header_blake3,
        &m.payload_blake3,
        &m.keyed_mac_blake3,
        &pa.stmt_blake3,
        &pa.semantics_blake3,
        &pa.pcc_receipt_blake3,
        &pa.lms_envelope_blake3,
    ] {
        h32(h)?;
    }
    req_all(&[
        (
            !m.trust_role.trim().is_empty()
                && !pa.subject_kind.trim().is_empty()
                && m.frame_bytes <= m.static_stack_bound_bytes
                && m.saved_callee_regs.iter().all(|r| !r.trim().is_empty())
                && [
                    &m.so_filename,
                    &m.header_filename,
                    &m.alloc_map_filename,
                    &pa.pcc_receipt_filename,
                    &pa.lms_envelope_filename,
                ]
                .iter()
                .all(|n| !n.is_empty() && ["/", "\\", "..", "\0"].iter().all(|b| !n.contains(b))),
            pp,
        ),
        (
            pa.receipt_schema == RELEASE_RECEIPT_SCHEMA,
            "E_RELEASE_RECEIPT_SCHEMA",
        ),
        (pa.lms_pubkey_hex == pk.to_hex(), we!("LMS_PUBKEY_MISMATCH")),
        (
            pa.trust_model == RELEASE_TRUST_MODEL
                && pa.nanoda_stack_size_bytes == RELEASE_NANODA_STACK_BYTES,
            we!("PACKAGE_TRUST_MODEL"),
        ),
        (
            compute_impl_cert_blake3(
                &m.abi_id,
                &m.so_blake3,
                &m.symbol_text_blake3,
                &m.ssa_blake3,
                &m.merkle_v2_blake3,
                &pa.release_receipt_blake3,
            ) == ich
                && m.export_aliases
                    .iter()
                    .all(|(k, v)| !k.trim().is_empty() && v == &ich),
            we!("IMPL_CERT_MISMATCH"),
        ),
    ])?;
    let (inp, leaf_q, pkb) = verify_lms_boundary_envelope(&pa.lms_envelope, pk)?;
    req_all(&[
        (leaf_q == pa.lms_leaf_index_q, we!("LMS_LEAF_MISMATCH")),
        (
            inp == BoundaryPackageSigningInputs {
                spec_id: h32(&m.spec_id)?,
                contract_id: h32(&m.contract_id)?,
                abi_id: h32(&m.abi_id)?,
                dossier_blake3: h32(&m.dossier_blake3)?,
                so_blake3: aso,
                impl_cert_blake3: h32(&ich)?,
                merkle_v2_blake3: h32(&m.merkle_v2_blake3)?,
                static_stack_bound_bytes: m.static_stack_bound_bytes as u64,
                receipt_blake3: h32(&pa.release_receipt_blake3)?,
                symbol_text_blake3: mstb,
                claim_id: inp.claim_id,
            },
            we!("LMS_BINDING_MISMATCH"),
        ),
    ])?;
    let v = from_json::<UntrustedReceipt>(pa.release_receipt, we!("RECEIPT_PARSE"), "rr")?
        .revalidate_against(&ReleasePolicy::pinned_435(), mstb, inp.claim_id)?;
    chk(
        v.receipt_blake3() == pa.release_receipt_blake3 && v.subject_kind() == pa.subject_kind,
        we!("RECEIPT_MISMATCH"),
    )?;
    Ok((sc, inp.identity(), a, leaf_q, pkb))
}
pub fn run_verify_package_so_cli(rest: &[S]) -> WRes<VerifiedPackageSoWitness> {
    let (cmd, fs) = (
        "verify-package-so",
        ["--so", "--manifest", "--lms-pubkey-hex", "--symbol"],
    );
    crate::check_flag_allowlist(rest, cmd, &fs, &[])?;
    let req = |i| cli_req(rest, cmd, fs[i]);
    verify_package_so_bytes(
        &cli_read_bytes(rest, cmd, fs[0], ".so")?,
        &read_text(&req(1)?, "manifest")?,
        &parse_lms_pubkey_hex(&req(2)?)?,
        cli_opt(rest, fs[3])?.as_deref(),
    )
}
