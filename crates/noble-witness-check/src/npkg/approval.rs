use crate::{
    b3_bytes, chk, dec32, decode_opt_hex_32, decode_strict_hex_32, from_json, need, parse_json,
    req_all, req_wc, wc_getters, werr, WRes,
};
use noble_pcc::{
    loader_image::{DynamicCarrier, LoaderImage},
    pqc_lms::{
        verify_lms_signature, LmsError, LmsPublicKey, LmsSignature,
        LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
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
pub const BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA: &str = "noble-lms-boundary-package-envelope/v1";
const DOM_V1: SS = "noble-lms-boundary-package/v1";
const DOM_V2: SS = "noble-lms-boundary-package/v2";
const SCH_V2: SS = "noble-lms-boundary-package-envelope/v2";
const E_SCH: SS = "E_WITNESS_PACKAGE_SCHEMA";
pub(crate) const AUTHENTICATED_UNREPLAYED_STATUS: SS = "authenticated_unreplayed";
type S = String;
type SS = &'static str;
type B3 = [u8; 32];
type O<T> = Option<T>;
type U = usize;
type Bpsi = BoundaryPackageSigningInputs;
type Vnaw = VerifiedNpkgApprovalWitness;
macro_rules! ef {
    ($s:literal) => {
        concat!("E_WITNESS_ELF_", $s)
    };
}
macro_rules! gstruct {
    ($(#[$m:meta])* $v:vis $n:ident, $fv:vis, { $($($f:ident),+ : $t:ty;)+ }) => {
        $(#[$m])* $v struct $n { $($($fv $f: $t,)+)+ }
    };
}
gstruct!(#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub BoundaryPackageSigningInputs, pub, {
    spec_id, contract_id, abi_id, dossier_blake3, so_blake3, impl_cert_blake3, merkle_v2_blake3,
    receipt_blake3, symbol_text_blake3, claim_id: B3;
    static_stack_bound_bytes: u64;
});
macro_rules! env_struct {
    ($(#[$m:meta])* $v:vis $n:ident, $fv:vis, $opt:ty) => {
        gstruct!($(#[$m])* #[serde(deny_unknown_fields)] $v $n, $fv, {
            schema, signature_kind, spec_id, contract_id, abi_id, so_blake3, symbol_text_blake3, lms_signature_hex: S;
            dossier_blake3, impl_cert_blake3, merkle_v2_blake3, receipt_blake3, claim_id: $opt;
            static_stack_bound_bytes: u64;
        });
    };
}
env_struct!(#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)] pub UntrustedBoundaryPackageLmsEnvelope, pub, S);
env_struct!(#[derive(Deserialize)] RawLmsEnv, , O<S>);
#[derive(Clone, Copy)]
struct Vid(B3, B3, B3, B3, B3);
#[doc = "```compile_fail,E0451\nuse noble_witness_check::VerifiedNpkgApprovalWitness as W; fn forge() -> W { W { spec_id: [0; 32], contract_id: [0; 32], abi_id: [0; 32], so_blake3: [0; 32], symbol_text_blake3: [0; 32], lms_leaf_index_q: 0, lms_pubkey_blake3: String::new(), exported_symbol_count: 1, trailing_padding_bytes: 0, wx_clean: true } }\n```"]
#[doc = "```compile_fail,E0451\nuse noble_witness_check::VerifiedNpkgApprovalWitness as W; fn destructure(w: W) -> bool { let W { spec_id: _, contract_id: _, abi_id: _, so_blake3: _, symbol_text_blake3: _, lms_leaf_index_q: _, lms_pubkey_blake3: _, exported_symbol_count: _, trailing_padding_bytes: _, wx_clean } = w; wx_clean }\n```"]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedNpkgApprovalWitness {
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    so_blake3: [u8; 32],
    symbol_text_blake3: [u8; 32],
    lms_leaf_index_q: u32,
    lms_pubkey_blake3: String,
    exported_symbol_count: U,
    trailing_padding_bytes: U,
    wx_clean: bool,
}
impl Vnaw {
    wc_getters!(
        cref [spec_id, contract_id, abi_id, so_blake3, symbol_text_blake3]: B3;
        copy [lms_leaf_index_q]: u32;
        str [lms_pubkey_blake3];
        copy [exported_symbol_count, trailing_padding_bytes]: U;
        copy [wx_clean]: bool;
    );
}
pub(crate) fn hash_len_prefixed_strs(h: &mut blake3::Hasher, parts: &[&str]) {
    for &p in parts {
        h.update(&(p.len() as u64).to_le_bytes());
        h.update(p.as_bytes());
        h.update(&[0]);
    }
}
fn encode_msg(dom: &str, head: [O<B3>; 7], stack: u64, tail: [O<B3>; 3], tag: u8) -> Vec<u8> {
    let mut m = dom.as_bytes().to_vec();
    let push = |m: &mut Vec<u8>, xs: &[O<B3>]| {
        for p in xs {
            match p {
                Some(b) => {
                    m.push(tag);
                    m.extend_from_slice(b);
                }
                None => m.push(0),
            }
        }
    };
    push(&mut m, &head);
    m.push(0);
    m.extend_from_slice(&stack.to_le_bytes());
    push(&mut m, &tail);
    m
}
pub fn canonical_boundary_package_signing_message(i: &Bpsi) -> Vec<u8> {
    let Bpsi {
        spec_id: s,
        contract_id: c,
        abi_id: a,
        dossier_blake3: d,
        so_blake3: so,
        impl_cert_blake3: ic,
        merkle_v2_blake3: mv,
        static_stack_bound_bytes: st,
        receipt_blake3: r,
        symbol_text_blake3: sy,
        claim_id: cl,
    } = *i;
    encode_msg(
        DOM_V1,
        [s, c, a, d, so, ic, mv].map(Some),
        st,
        [r, sy, cl].map(Some),
        0,
    )
}
fn verify_env(schema: &str, val: serde_json::Value, pk: &LmsPublicKey) -> WRes<(Vid, u32, S)> {
    let v1 = schema == BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA;
    chk(v1 || schema == SCH_V2, E_SCH)?;
    let RawLmsEnv {
        schema: sc,
        signature_kind,
        spec_id,
        contract_id,
        abi_id,
        dossier_blake3,
        so_blake3,
        impl_cert_blake3,
        merkle_v2_blake3,
        static_stack_bound_bytes,
        receipt_blake3,
        symbol_text_blake3,
        claim_id,
        lms_signature_hex,
    } = from_json(val, "E_WITNESS_PACKAGE_PARSE", "LMS")?;
    let [s, c, a, so, sy] = [
        dec32!(spec_id),
        dec32!(contract_id),
        dec32!(abi_id),
        dec32!(so_blake3),
        dec32!(symbol_text_blake3),
    ];
    let opt = |o: O<S>, f: &str| -> WRes<O<B3>> {
        if v1 {
            Ok(Some(decode_strict_hex_32(
                &need(o, "E_WITNESS_PACKAGE_PARSE")?,
                f,
            )?))
        } else {
            decode_opt_hex_32(o.as_deref(), f)
        }
    };
    let msg = encode_msg(
        if v1 { DOM_V1 } else { DOM_V2 },
        [
            Some(s),
            Some(c),
            Some(a),
            opt(dossier_blake3, "d")?,
            Some(so),
            opt(impl_cert_blake3, "ic")?,
            opt(merkle_v2_blake3, "mv")?,
        ],
        static_stack_bound_bytes,
        [opt(receipt_blake3, "r")?, Some(sy), opt(claim_id, "cl")?],
        u8::from(!v1),
    );
    chk(sc == schema, E_SCH)?;
    chk(
        signature_kind == LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
        "E_WITNESS_LMS_SIGNATURE_KIND",
    )?;
    let me = |e: LmsError| werr(e.code, e.message);
    let v = verify_lms_signature(
        pk,
        &LmsSignature::from_hex(&lms_signature_hex).map_err(me)?,
        &msg,
    )
    .map_err(me)?;
    Ok((
        Vid(s, c, a, so, sy),
        v.leaf_index_q(),
        v.pubkey_blake3().into(),
    ))
}
fn r32(b: &[u8], o: U, c: SS) -> WRes<u32> {
    need(read_u32_le(b, o), c)
}
fn r64(b: &[u8], o: U, c: SS) -> WRes<u64> {
    need(read_u64_le(b, o), c)
}
fn usz(v: u64, c: SS) -> WRes<U> {
    U::try_from(v).map_err(|_| werr(c, "ovf"))
}
fn slice_at<'a>(so: &'a [u8], off: u64, sz: u64, c: SS) -> WRes<&'a [u8]> {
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
    oob: SS,
) -> WRes<(
    Elf64HeaderInfo,
    LoaderImage<DynamicCarrier>,
    PtLoadEntry,
    &'a [u8],
)> {
    let ehdr = parse_elf64_header(so).map_err(|_| werr(ef!("HEADER"), "hdr"))?;
    chk(ehdr.e_type == ET_DYN, ef!("TYPE"))?;
    let img = LoaderImage::<DynamicCarrier>::from_bytes(so.to_vec(), 0)
        .map_err(|e| werr("E_WITNESS_LOADER_IMAGE", format!("{e}")))?;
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
        (
            seg.p_memsz == seg.p_filesz,
            "E_WITNESS_UNVERIFIED_EXEC_BYTES",
        ),
    ])?;
    Ok((
        ehdr,
        img,
        seg,
        slice_at(so, seg.p_offset, seg.p_filesz, oob)?,
    ))
}
fn dynstr_at(dynstr: &[u8], off: u32) -> WRes<&str> {
    let se = ef!("DYNSYM");
    let t = need(dynstr.get(off as U..), se)?;
    let end = need(t.iter().position(|&b| b == 0), se)?;
    std::str::from_utf8(&t[..end]).map_err(|_| werr(se, "UTF8"))
}
fn audit_dyn(so: &[u8], po: U, pn: U, loads: &[PtLoadEntry]) -> WRes<(u64, u64, u64, u64)> {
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
            i.checked_mul(ELF64_PHENTSIZE as U)
                .and_then(|o| po.checked_add(o)),
            pe,
        )?;
        match r32(so, b, pe)? {
            3 => return Err(werr(ef!("INTERP_FORBIDDEN"), "PT_INTERP")),
            7 => return Err(werr(ef!("TLS_FORBIDDEN"), "PT_TLS")),
            0x6474_e551 => {
                chk(
                    (r32(so, b + 4, pe)? & PF_X) == 0,
                    ef!("EXEC_STACK_FORBIDDEN"),
                )?;
                gs += 1;
            }
            2 => {
                pd += 1;
                chk(pd == 1, pe)?;
                let rf = |d| r64(so, b + d, pe);
                let (o, v, f, m) = (rf(8)?, rf(16)?, rf(32)?, rf(40)?);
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
    chk(gs == 1, ef!("EXEC_STACK_FORBIDDEN"))?;
    let [Some(h), Some(st), Some(sy), Some(ssz), Some(24), _, _] = t else {
        return Err(werr(de, "tags"));
    };
    chk(ssz > 0, de)?;
    Ok((h, st, sy, ssz))
}
pub(crate) fn audit_so_exported_symbols(so: &[u8]) -> WRes<BTreeMap<S, (B3, U, u64)>> {
    Ok(audit_so(so, None)?.1)
}
fn audit_so(so: &[u8], exp: O<&B3>) -> WRes<(U, BTreeMap<S, (B3, U, u64)>)> {
    let (ue, he, se, be, tm) = (
        "E_WITNESS_UNVERIFIED_EXEC_BYTES",
        ef!("DYNSYM_HASH"),
        ef!("DYNSYM"),
        ef!("SYMBOL_BOUNDS"),
        "E_WITNESS_SO_TEXT_MISMATCH",
    );
    let (ehdr, img, seg, ex) = extract_single_wx_clean_pf_x(so, ue)?;
    let (loads, va) = (img.pt_loads(), seg.p_vaddr);
    let (exec_end, mv) = (need(va.checked_add(seg.p_filesz), ue)?, |a, l| {
        map_vaddr(so, loads, a, l)
    });
    let (dh, ds, dy, dsz) = audit_dyn(
        so,
        usz(ehdr.e_phoff, ef!("PHDR"))?,
        ehdr.e_phnum as U,
        loads,
    )?;
    let (dynstr, hh) = (mv(ds, dsz)?, mv(dh, 8)?);
    chk(dynstr.first() == Some(&0), se)?;
    let (nb, nc) = (r32(hh, 0, he)?, r32(hh, 4, he)?);
    chk(nb != 0 && (2..=65_536).contains(&nc), he)?;
    let words = nb as u64 + nc as u64;
    let htbl = mv(dh, (words + 2) * 4)?;
    let rd = |o: U| r32(htbl, o, he);
    for i in 0..words as U {
        chk(rd(i * 4 + 8)? < nc, he)?;
    }
    let dynsym = mv(dy, nc as u64 * 24)?;
    chk(dynsym[..24].iter().all(|&b| b == 0), se)?;
    let (mut ranges, mut exported, mut seen, chains) = (
        Vec::with_capacity(nc as U),
        BTreeMap::new(),
        BTreeSet::new(),
        nb as U * 4 + 8,
    );
    let dstr = |o| dynstr_at(dynstr, o);
    for idx in 1..nc {
        let b = idx as U * 24;
        let (nm, info, shndx, val, sz) = (
            r32(dynsym, b, se)?,
            dynsym[b + 4],
            need(read_u16_le(dynsym, b + 6), se)?,
            r64(dynsym, b + 8, se)?,
            r64(dynsym, b + 16, se)?,
        );
        chk((info & 0xf) != 10, ef!("IFUNC_FORBIDDEN"))?;
        let sname = dstr(nm)?;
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
            rd((elf_sysv_hash(sname.as_bytes()) % nb) as U * 4 + 8)?,
            0u32,
            None,
        );
        while cur != 0 {
            chk(steps < nc && cur < nc, he)?;
            if dstr(r32(dynsym, cur as U * 24, se)?)? == sname {
                hit = Some(cur);
                break;
            }
            cur = rd(cur as U * 4 + chains)?;
            steps += 1;
        }
        chk(hit == Some(idx), he)?;
        let (rs, re) = ((val - va) as U, (end - va) as U);
        ranges.push((rs, re));
        exported.insert(sname.into(), (b3_bytes(&ex[rs..re]), re - rs, val));
    }
    chk(!ranges.is_empty(), se)?;
    ranges.sort_unstable();
    let (mut cur, cp) = (0, |sl: &[u8]| {
        chk(
            sl.len() <= 63 && sl.iter().all(|&b| matches!(b, 0xCC | 0x90)),
            ue,
        )
    });
    for (s, e) in ranges {
        if s > cur {
            cp(&ex[cur..s])?;
        }
        cur = cur.max(e);
    }
    let tr = ex.len() - cur;
    cp(&ex[cur..])?;
    let tpb = match exp {
        Some(e) if b3_bytes(&ex[..cur]) == *e => tr,
        Some(e) if tr > 0 && b3_bytes(ex) == *e => 0,
        Some(_) => return Err(werr(tm, "PF_X")),
        None => tr,
    };
    Ok((tpb, exported))
}
pub(crate) fn verify_npkg_approval_and_payload(
    so: &[u8],
    approval_json: &str,
    pk: &LmsPublicKey,
) -> WRes<Vnaw> {
    let pv = parse_json(approval_json, "E_WITNESS_INVALID_JSON", "approval")?;
    let sc = need(pv["schema"].as_str(), E_SCH)?.to_string();
    let (Vid(sp, ct, ab, so_h, sy_h), q, pkb) = verify_env(&sc, pv, pk)?;
    chk(b3_bytes(so) == so_h, "E_WITNESS_SO_DIGEST_MISMATCH")?;
    let (tpb, exported) = audit_so(so, Some(&sy_h))?;
    let n = exported.len() as u64;
    let wx_w = verify_elf_so_segment_wx_policy(1, true, false, false, 0, true)
        .map_err(|_| werr("E_WITNESS_ELF_WX", "wx"))?;
    let cov_w = verify_elf_so_symbol_gap_policy(n, n, false, tpb as u64, 0)
        .map_err(|_| werr("E_WITNESS_ELF_UNVERIFIED_TEXT", "gap"))?;
    let nz = |b: B3| b != [0; 32];
    let cust_w = verify_elf_so_envelope_custody(
        nz(so_h),
        nz(sy_h),
        nz(sp),
        !pkb.is_empty(),
        true,
        true,
        true,
    )
    .map_err(|_| werr("E_WITNESS_PACKAGE_UNADMITTED", "cust"))?;
    req_wc!(
        wx_w.wx_clean() && cust_w.static_only_no_dlopen(),
        "E_WITNESS_ELF_WX",
        "verus"
    );
    Ok(Vnaw {
        spec_id: sp,
        contract_id: ct,
        abi_id: ab,
        so_blake3: so_h,
        symbol_text_blake3: sy_h,
        lms_leaf_index_q: q,
        lms_pubkey_blake3: pkb,
        exported_symbol_count: cov_w.exported_symbol_count() as U,
        trailing_padding_bytes: cov_w.trailing_padding_bytes() as U,
        wx_clean: wx_w.wx_clean(),
    })
}
