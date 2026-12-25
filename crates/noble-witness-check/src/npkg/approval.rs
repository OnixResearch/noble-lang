use crate::{
    b3_bytes, chk, dec32, dec_opt32, from_json, need, parse_json, req_all, req_wc, werr, WRes,
};
use noble_pcc::{
    loader_image::{DynamicCarrier, LoaderImage},
    pqc_lms::{
        verify_lms_signature, LmsPublicKey, LmsSignature, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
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
const BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN: &str = "noble-lms-boundary-package/v1";
const BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN_V2: &str = "noble-lms-boundary-package/v2";
const BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA: &str = "noble-lms-boundary-package-envelope/v2";
pub(crate) const AUTHENTICATED_UNREPLAYED_STATUS: &str = "authenticated_unreplayed";

type S = String;
type B3 = [u8; 32];

macro_rules! ef {
    ($s:literal) => {
        concat!("E_WITNESS_ELF_", $s)
    };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundaryPackageSigningInputs {
    pub spec_id: B3,
    pub contract_id: B3,
    pub abi_id: B3,
    pub dossier_blake3: B3,
    pub so_blake3: B3,
    pub impl_cert_blake3: B3,
    pub merkle_v2_blake3: B3,
    pub static_stack_bound_bytes: u64,
    pub receipt_blake3: B3,
    pub symbol_text_blake3: B3,
    pub claim_id: B3,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedBoundaryPackageLmsEnvelope {
    pub schema: S,
    pub signature_kind: S,
    pub spec_id: S,
    pub contract_id: S,
    pub abi_id: S,
    pub dossier_blake3: S,
    pub so_blake3: S,
    pub impl_cert_blake3: S,
    pub merkle_v2_blake3: S,
    pub static_stack_bound_bytes: u64,
    pub receipt_blake3: S,
    pub symbol_text_blake3: S,
    pub claim_id: S,
    pub lms_signature_hex: S,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedBoundaryPackageLmsEnvelopeV2 {
    schema: S,
    signature_kind: S,
    spec_id: S,
    contract_id: S,
    abi_id: S,
    dossier_blake3: Option<S>,
    so_blake3: S,
    impl_cert_blake3: Option<S>,
    merkle_v2_blake3: Option<S>,
    static_stack_bound_bytes: u64,
    receipt_blake3: Option<S>,
    symbol_text_blake3: S,
    claim_id: Option<S>,
    lms_signature_hex: S,
}

#[derive(Clone, Copy)]
struct VerifiedIdentity {
    spec_id: B3,
    contract_id: B3,
    abi_id: B3,
    so_blake3: B3,
    symbol_text_blake3: B3,
}

/// Non-forgeable `.npkg` approval-envelope + embedded ELF64 payload audit witness.
///
/// ```compile_fail,E0451
/// use noble_witness_check::VerifiedNpkgApprovalWitness as W;
/// fn forge() -> W {
///     W {
///         spec_id: [0; 32],
///         contract_id: [0; 32],
///         abi_id: [0; 32],
///         so_blake3: [0; 32],
///         symbol_text_blake3: [0; 32],
///         lms_leaf_index_q: 0,
///         lms_pubkey_blake3: String::new(),
///         exported_symbol_count: 1,
///         trailing_padding_bytes: 0,
///         wx_clean: true,
///     }
/// }
/// ```
///
/// ```compile_fail,E0451
/// use noble_witness_check::VerifiedNpkgApprovalWitness as W;
/// fn destructure(w: W) -> bool {
///     let W {
///         spec_id: _,
///         contract_id: _,
///         abi_id: _,
///         so_blake3: _,
///         symbol_text_blake3: _,
///         lms_leaf_index_q: _,
///         lms_pubkey_blake3: _,
///         exported_symbol_count: _,
///         trailing_padding_bytes: _,
///         wx_clean,
///     } = w;
///     wx_clean
/// }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedNpkgApprovalWitness {
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    so_blake3: [u8; 32],
    symbol_text_blake3: [u8; 32],
    lms_leaf_index_q: u32,
    lms_pubkey_blake3: String,
    exported_symbol_count: usize,
    trailing_padding_bytes: usize,
    wx_clean: bool,
}

impl VerifiedNpkgApprovalWitness {
    pub const fn spec_id(&self) -> &[u8; 32] {
        &self.spec_id
    }
    pub const fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }
    pub const fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id
    }
    pub const fn so_blake3(&self) -> &[u8; 32] {
        &self.so_blake3
    }
    pub const fn symbol_text_blake3(&self) -> &[u8; 32] {
        &self.symbol_text_blake3
    }
    pub const fn lms_leaf_index_q(&self) -> u32 {
        self.lms_leaf_index_q
    }
    pub fn lms_pubkey_blake3(&self) -> &str {
        &self.lms_pubkey_blake3
    }
    pub const fn exported_symbol_count(&self) -> usize {
        self.exported_symbol_count
    }
    pub const fn trailing_padding_bytes(&self) -> usize {
        self.trailing_padding_bytes
    }
    pub const fn wx_clean(&self) -> bool {
        self.wx_clean
    }
}

pub(crate) fn hash_len_prefixed_strs(h: &mut blake3::Hasher, parts: &[&str]) {
    for &p in parts {
        h.update(&(p.len() as u64).to_le_bytes());
        h.update(p.as_bytes());
        h.update(&[0]);
    }
}

fn push_opt_hashes(m: &mut Vec<u8>, tag: u8, xs: &[Option<B3>]) {
    for p in xs {
        match p {
            Some(b) => {
                m.push(tag);
                m.extend_from_slice(b);
            }
            None => m.push(0),
        }
    }
}

fn encode_msg(
    dom: &str,
    head: [Option<B3>; 7],
    stack: u64,
    tail: [Option<B3>; 3],
    tag: u8,
) -> Vec<u8> {
    let mut m = dom.as_bytes().to_vec();
    push_opt_hashes(&mut m, tag, &head);
    m.push(0);
    m.extend_from_slice(&stack.to_le_bytes());
    push_opt_hashes(&mut m, tag, &tail);
    m
}

pub fn canonical_boundary_package_signing_message(i: &BoundaryPackageSigningInputs) -> Vec<u8> {
    let BoundaryPackageSigningInputs {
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
        BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN,
        [s, c, a, d, so, ic, mv].map(Some),
        st,
        [r, sy, cl].map(Some),
        0,
    )
}

fn check_env(
    schema: &str,
    exp: &str,
    kind: &str,
    sig_hex: &str,
    pk: &LmsPublicKey,
    msg: &[u8],
) -> WRes<(u32, S)> {
    req_wc!(
        schema == exp,
        "E_WITNESS_PACKAGE_SCHEMA",
        format!("unexpected LMS schema `{schema}`")
    );
    req_wc!(
        kind == LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
        "E_WITNESS_LMS_SIGNATURE_KIND",
        format!("unexpected signature_kind `{kind}`")
    );
    let v = verify_lms_signature(
        pk,
        &LmsSignature::from_hex(sig_hex).map_err(|e| werr(e.code, e.message))?,
        msg,
    )
    .map_err(|e| werr(e.code, e.message))?;
    Ok((v.leaf_index_q(), v.pubkey_blake3().into()))
}

fn verify_lms_envelope_any(
    schema: &str,
    val: serde_json::Value,
    pk: &LmsPublicKey,
) -> WRes<(VerifiedIdentity, u32, S)> {
    if schema == BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA {
        let UntrustedBoundaryPackageLmsEnvelope {
            schema,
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
        } = from_json(val, "E_WITNESS_PACKAGE_PARSE", "LMS envelope")?;
        let i = BoundaryPackageSigningInputs {
            spec_id: dec32!(spec_id),
            contract_id: dec32!(contract_id),
            abi_id: dec32!(abi_id),
            dossier_blake3: dec32!(dossier_blake3),
            so_blake3: dec32!(so_blake3),
            impl_cert_blake3: dec32!(impl_cert_blake3),
            merkle_v2_blake3: dec32!(merkle_v2_blake3),
            static_stack_bound_bytes,
            receipt_blake3: dec32!(receipt_blake3),
            symbol_text_blake3: dec32!(symbol_text_blake3),
            claim_id: dec32!(claim_id),
        };
        let (q, pkb) = check_env(
            &schema,
            BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA,
            &signature_kind,
            &lms_signature_hex,
            pk,
            &canonical_boundary_package_signing_message(&i),
        )?;
        return Ok((
            VerifiedIdentity {
                spec_id: i.spec_id,
                contract_id: i.contract_id,
                abi_id: i.abi_id,
                so_blake3: i.so_blake3,
                symbol_text_blake3: i.symbol_text_blake3,
            },
            q,
            pkb,
        ));
    }
    chk(
        schema == BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA,
        "E_WITNESS_PACKAGE_SCHEMA",
    )?;
    let UntrustedBoundaryPackageLmsEnvelopeV2 {
        schema,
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
    } = from_json(val, "E_WITNESS_PACKAGE_PARSE", "LMS v2")?;
    let (s, c, a, so, sy) = (
        dec32!(spec_id),
        dec32!(contract_id),
        dec32!(abi_id),
        dec32!(so_blake3),
        dec32!(symbol_text_blake3),
    );
    let msg = encode_msg(
        BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN_V2,
        [
            Some(s),
            Some(c),
            Some(a),
            dec_opt32!(dossier_blake3),
            Some(so),
            dec_opt32!(impl_cert_blake3),
            dec_opt32!(merkle_v2_blake3),
        ],
        static_stack_bound_bytes,
        [dec_opt32!(receipt_blake3), Some(sy), dec_opt32!(claim_id)],
        1,
    );
    let (q, pkb) = check_env(
        &schema,
        BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA,
        &signature_kind,
        &lms_signature_hex,
        pk,
        &msg,
    )?;
    Ok((
        VerifiedIdentity {
            spec_id: s,
            contract_id: c,
            abi_id: a,
            so_blake3: so,
            symbol_text_blake3: sy,
        },
        q,
        pkb,
    ))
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
    Ok(audit_so_exec_zero_unverified(so, None)?.1)
}

fn audit_so_exec_zero_unverified(
    so: &[u8],
    exp: Option<&B3>,
) -> WRes<(usize, BTreeMap<S, (B3, usize, u64)>)> {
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
    let (mut ranges, mut exported, mut seen, chains) = (
        Vec::with_capacity(nc as usize),
        BTreeMap::new(),
        BTreeSet::new(),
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
    }
    chk(!ranges.is_empty(), se)?;
    ranges.sort_unstable();
    let (mut cur, cp) = (0usize, |sl: &[u8]| {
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
) -> WRes<VerifiedNpkgApprovalWitness> {
    let pv = parse_json(approval_json, "E_WITNESS_INVALID_JSON", "approval")?;
    let sc = need(pv["schema"].as_str(), "E_WITNESS_PACKAGE_SCHEMA")?.to_string();
    let (id, q, pkb) = verify_lms_envelope_any(&sc, pv, pk)?;
    chk(b3_bytes(so) == id.so_blake3, "E_WITNESS_SO_DIGEST_MISMATCH")?;
    let (tpb, exported) = audit_so_exec_zero_unverified(so, Some(&id.symbol_text_blake3))?;
    let n = exported.len();
    let wx_w = verify_elf_so_segment_wx_policy(1, true, false, false, 0, true)
        .map_err(|e| werr("E_WITNESS_ELF_WX", format!("{e:?}")))?;
    let cov_w = verify_elf_so_symbol_gap_policy(n as u64, n as u64, false, tpb as u64, 0)
        .map_err(|e| werr("E_WITNESS_ELF_UNVERIFIED_TEXT", format!("{e:?}")))?;
    let cust_w = verify_elf_so_envelope_custody(
        id.so_blake3 != [0u8; 32],
        id.symbol_text_blake3 != [0u8; 32],
        id.spec_id != [0u8; 32],
        !pkb.is_empty(),
        true,
        true,
        true,
    )
    .map_err(|e| werr("E_WITNESS_PACKAGE_UNADMITTED", format!("{e:?}")))?;
    if !wx_w.wx_clean() || !cust_w.static_only_no_dlopen() {
        return Err(werr("E_WITNESS_ELF_WX", "verus elf policy"));
    }
    Ok(VerifiedNpkgApprovalWitness {
        spec_id: id.spec_id,
        contract_id: id.contract_id,
        abi_id: id.abi_id,
        so_blake3: id.so_blake3,
        symbol_text_blake3: id.symbol_text_blake3,
        lms_leaf_index_q: q,
        lms_pubkey_blake3: pkb,
        exported_symbol_count: cov_w.exported_symbol_count() as usize,
        trailing_padding_bytes: cov_w.trailing_padding_bytes() as usize,
        wx_clean: wx_w.wx_clean(),
    })
}
