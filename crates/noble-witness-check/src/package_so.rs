use crate::{
    cli_opt, cli_req, decode_strict_hex_32, from_json, parse_lms_pubkey_hex, parse_strict_json,
    read_text, req_wc, wc_getters, werr, WitnessCheckError, OFFLINE_STRUCTURAL_MODE,
};
use noble_pcc::{
    loader_image::{DynamicCarrier, LoaderImage},
    pqc_lms::{encode_hex, LmsPublicKey},
    release::{
        ReleasePolicy, UntrustedReceipt, RELEASE_NANODA_STACK_BYTES, RELEASE_RECEIPT_SCHEMA,
        RELEASE_TRUST_MODEL,
    },
};
use noble_pcc_elf_core::elf64_loader::{
    elf_sysv_hash, find_containing_pt_load, parse_elf64_header, read_u16_le, read_u32_le,
    read_u64_le, Elf64HeaderInfo, PtLoadEntry, ELF64_PHENTSIZE, ET_DYN, PF_R, PF_W, PF_X,
};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
};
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
pub(crate) fn hash_len_prefixed_strs(h: &mut blake3::Hasher, parts: &[&str]) {
    for &p in parts {
        h.update(&(p.len() as u64).to_le_bytes());
        h.update(p.as_bytes());
        h.update(&[0u8]);
    }
}
pub fn compute_impl_cert_blake3(
    abi_id: &str,
    so_b3: &str,
    sym_b3: &str,
    ssa_b3: &str,
    merkle_v2: &str,
    rcpt_b3: &str,
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(IMPL_CERT_DOMAIN.as_bytes());
    h.update(&[0u8]);
    hash_len_prefixed_strs(&mut h, &[abi_id, so_b3, sym_b3, ssa_b3, merkle_v2, rcpt_b3]);
    h.finalize().to_hex().to_string()
}
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedElfSecuritySummary {
    elf_type: String,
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
    receipt_schema: String,
    subject_kind: String,
    trust_model: String,
    nanoda_stack_size_bytes: u64,
    stmt_blake3: String,
    semantics_blake3: String,
    pcc_receipt_filename: String,
    pcc_receipt_blake3: String,
    release_receipt_blake3: String,
    release_receipt: serde_json::Value,
    lms_envelope_filename: String,
    lms_envelope_blake3: String,
    lms_pubkey_hex: String,
    lms_leaf_index_q: u32,
    lms_envelope: UntrustedBoundaryPackageLmsEnvelope,
}
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedBoundaryManifest {
    schema: String,
    admission_status: String,
    trust_role: String,
    fn_name: String,
    so_filename: String,
    header_filename: String,
    alloc_map_filename: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    dossier_blake3: String,
    ssa_blake3: String,
    merkle_v2_blake3: String,
    so_blake3: String,
    so_size_bytes: usize,
    symbol_vaddr: u64,
    symbol_text_len: usize,
    symbol_text_blake3: String,
    alloc_map_blake3: String,
    header_blake3: String,
    static_stack_bound_bytes: usize,
    frame_bytes: usize,
    saved_callee_regs: Vec<String>,
    elf_security: UntrustedElfSecuritySummary,
    impl_cert_blake3: Option<String>,
    pcc_admission: Option<UntrustedBoundaryPccAdmission>,
    payload_blake3: String,
    keyed_mac_blake3: String,
    export_aliases: BTreeMap<String, String>,
}
#[doc = "```compile_fail,E0451\nuse noble_witness_check::VerifiedPackageSoWitness; fn forge() -> VerifiedPackageSoWitness { VerifiedPackageSoWitness { status: \"\", authenticated: false, admitted: false, verified: false, verification_mode: \"\", live_replayed: false, independent_kernel_verified: false, static_only_no_dlopen: false, manifest_schema: String::new(), spec_id: String::new(), contract_id: String::new(), abi_id: String::new(), so_blake3: String::new(), artifact_blake3: String::new(), unverified_text_bytes: 0, verified_text_bytes: 0, trailing_padding_bytes: 0, exported_symbol_count: 0, authenticated_symbol_count: 0, replayed_symbol_count: 0, verified_symbol_count: 0, exec_pt_load_count: 0, wx_clean: false, dt_needed_count: 0, lms_leaf_index_q: 0, lms_pubkey_blake3: String::new() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedPackageSoWitness {
    status: &'static str,
    authenticated: bool,
    admitted: bool,
    verified: bool,
    verification_mode: &'static str,
    live_replayed: bool,
    independent_kernel_verified: bool,
    static_only_no_dlopen: bool,
    manifest_schema: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    so_blake3: String,
    artifact_blake3: String,
    unverified_text_bytes: u64,
    verified_text_bytes: usize,
    trailing_padding_bytes: usize,
    exported_symbol_count: usize,
    authenticated_symbol_count: usize,
    replayed_symbol_count: usize,
    verified_symbol_count: usize,
    exec_pt_load_count: usize,
    wx_clean: bool,
    dt_needed_count: usize,
    lms_leaf_index_q: u32,
    lms_pubkey_blake3: String,
}
impl VerifiedPackageSoWitness {
    wc_getters!(
        copy status: &'static str;
        copy authenticated: bool;
        copy admitted: bool;
        copy verified: bool;
        copy live_replayed: bool;
        copy independent_kernel_verified: bool;
        copy verification_mode: &'static str;
        str so_blake3: &str;
        str artifact_blake3: &str;
        copy unverified_text_bytes: u64;
        copy verified_text_bytes: usize;
        copy exported_symbol_count: usize;
        copy authenticated_symbol_count: usize;
        copy replayed_symbol_count: usize;
        copy verified_symbol_count: usize;
        copy lms_leaf_index_q: u32;
    );
}
pub(crate) struct AuditedSoExec {
    pub(crate) pf_x_len: usize,
    pub(crate) verified_text_bytes: usize,
    pub(crate) trailing_padding_bytes: usize,
    pub(crate) exec_vaddr: u64,
    pub(crate) pt_load_count: usize,
    pub(crate) dt_needed_count: usize,
    pub(crate) exported_symbols: BTreeMap<String, ([u8; 32], usize, u64)>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct VerifiedPackageIdentity {
    pub(crate) spec_id: [u8; 32],
    pub(crate) contract_id: [u8; 32],
    pub(crate) abi_id: [u8; 32],
    pub(crate) so_blake3: [u8; 32],
    pub(crate) symbol_text_blake3: [u8; 32],
}
macro_rules! rd_le {
    ($f:ident, $b:expr, $o:expr, $c:expr) => {
        $f($b, $o).ok_or_else(|| werr($c, "trunc ELF"))?
    };
}
fn u_sz(v: u64, c: &'static str) -> Result<usize, WitnessCheckError> {
    usize::try_from(v).map_err(|_| werr(c, "usize ovf"))
}
fn slice_at<'a>(
    so: &'a [u8],
    off: u64,
    sz: u64,
    c: &'static str,
) -> Result<&'a [u8], WitnessCheckError> {
    let (o, l) = (u_sz(off, c)?, u_sz(sz, c)?);
    so.get(o..o.checked_add(l).ok_or_else(|| werr(c, "ovf"))?)
        .ok_or_else(|| werr(c, "OOB"))
}
fn map_vaddr<'a>(
    so: &'a [u8],
    loads: &[PtLoadEntry],
    va: u64,
    sz: u64,
) -> Result<&'a [u8], WitnessCheckError> {
    let dm = "E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH";
    let seg = loads
        [find_containing_pt_load(loads, va, sz, PF_R, PF_X).map_err(|_| werr(dm, "unmapped"))?];
    let d = va - seg.p_vaddr;
    req_wc!(
        d.checked_add(sz).is_some_and(|e| e <= seg.p_filesz),
        dm,
        "> filesz"
    );
    slice_at(
        so,
        seg.p_offset.checked_add(d).ok_or_else(|| werr(dm, "off"))?,
        sz,
        dm,
    )
}
pub(crate) fn extract_single_wx_clean_pf_x<'a>(
    so: &'a [u8],
    oob: &'static str,
) -> Result<
    (
        Elf64HeaderInfo,
        LoaderImage<DynamicCarrier>,
        PtLoadEntry,
        &'a [u8],
    ),
    WitnessCheckError,
> {
    let ehdr = parse_elf64_header(so)
        .map_err(|e| werr("E_WITNESS_ELF_HEADER", format!("ELF64: {e:?}")))?;
    req_wc!(
        ehdr.e_type == ET_DYN,
        "E_WITNESS_ELF_TYPE",
        format!("expected ET_DYN, got {}", ehdr.e_type)
    );
    let img = LoaderImage::<DynamicCarrier>::from_bytes(so.to_vec(), 0)
        .map_err(|e| werr("E_WITNESS_LOADER_IMAGE", format!("LoaderImage: {e}")))?;
    let execs: Vec<_> = img
        .pt_loads()
        .iter()
        .copied()
        .filter(|s| (s.p_flags & PF_X) != 0)
        .collect();
    req_wc!(
        execs.len() == 1,
        oob,
        format!("expected 1 PF_X, got {}", execs.len())
    );
    let seg = execs[0];
    req_wc!(
        (seg.p_flags & PF_W) == 0,
        "E_WITNESS_ELF_WX_VIOLATION",
        "W^X"
    );
    req_wc!(
        seg.p_memsz == seg.p_filesz,
        "E_WITNESS_UNVERIFIED_EXEC_BYTES",
        "non-file-backed PF_X"
    );
    Ok((
        ehdr,
        img,
        seg,
        slice_at(so, seg.p_offset, seg.p_filesz, oob)?,
    ))
}
fn read_dynstr(dynstr: &[u8], off: u32) -> Result<&str, WitnessCheckError> {
    let t = dynstr
        .get(off as usize..)
        .ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "st_name OOB"))?;
    std::str::from_utf8(
        &t[..t
            .iter()
            .position(|&b| b == 0)
            .ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "unterminated DT_STRTAB"))?],
    )
    .map_err(|_| werr("E_WITNESS_ELF_DYNSYM", "non-UTF8 DT_STRTAB"))
}
fn audit_pt_dynamic(
    so: &[u8],
    phoff: usize,
    phnum: usize,
    loads: &[PtLoadEntry],
) -> Result<(u64, u64, u64, u64), WitnessCheckError> {
    let (mut pt_dyn, mut gnu_stack, mut tags, pe) =
        (0usize, 0usize, [None::<u64>; 7], "E_WITNESS_ELF_PHDR");
    for idx in 0..phnum {
        let b = idx
            .checked_mul(usize::from(ELF64_PHENTSIZE))
            .and_then(|o| phoff.checked_add(o))
            .ok_or_else(|| werr(pe, "phdr ovf"))?;
        match rd_le!(read_u32_le, so, b, pe) {
            3 => return Err(werr("E_WITNESS_ELF_INTERP_FORBIDDEN", "PT_INTERP")),
            7 => return Err(werr("E_WITNESS_ELF_TLS_FORBIDDEN", "PT_TLS")),
            0x6474_e551 => {
                req_wc!(
                    (rd_le!(read_u32_le, so, b + 4, pe) & PF_X) == 0,
                    "E_WITNESS_ELF_EXEC_STACK_FORBIDDEN",
                    "exec stack"
                );
                gnu_stack += 1;
            }
            2 => {
                pt_dyn += 1;
                req_wc!(pt_dyn == 1, pe, "multiple PT_DYNAMIC");
                let (po_u, pv, pfs, pms) = (
                    rd_le!(read_u64_le, so, b + 8, pe),
                    rd_le!(read_u64_le, so, b + 16, pe),
                    rd_le!(read_u64_le, so, b + 32, pe),
                    rd_le!(read_u64_le, so, b + 40, pe),
                );
                req_wc!(
                    pms == pfs && pfs >= 16 && pfs.is_multiple_of(16),
                    "E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH",
                    "PT_DYNAMIC size"
                );
                let (raw, mut saw_null) = (slice_at(so, po_u, pfs, pe)?, false);
                req_wc!(
                    map_vaddr(so, loads, pv, pfs)? == raw,
                    "E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH",
                    "PT_DYNAMIC split-view"
                );
                for ch in raw.chunks_exact(16) {
                    let (tag, val) = (
                        rd_le!(read_u64_le, ch, 0, "E_WITNESS_ELF_DYNAMIC") as i64,
                        rd_le!(read_u64_le, ch, 8, "E_WITNESS_ELF_DYNAMIC"),
                    );
                    if tag == 0 {
                        saw_null = true;
                        break;
                    }
                    let slot = match tag {
                        4 => 0,
                        5 => 1,
                        6 => 2,
                        10 => 3,
                        11 => 4,
                        14 => 5,
                        30 if (val & 4) == 0 => 6,
                        o => {
                            return Err(werr(
                                "E_WITNESS_ELF_DYNAMIC_FORBIDDEN",
                                format!("tag 0x{o:x}"),
                            ))
                        }
                    };
                    req_wc!(
                        tags[slot].replace(val).is_none(),
                        "E_WITNESS_ELF_DYNAMIC",
                        format!("dup tag {tag}")
                    );
                }
                req_wc!(saw_null, "E_WITNESS_ELF_DYNAMIC", "missing DT_NULL");
            }
            _ => {}
        }
    }
    req_wc!(pt_dyn == 1, pe, "expected 1 PT_DYNAMIC");
    req_wc!(
        gnu_stack == 1,
        "E_WITNESS_ELF_EXEC_STACK_FORBIDDEN",
        "expected 1 non-exec PT_GNU_STACK"
    );
    let [Some(h), Some(st), Some(sy), Some(ssz), Some(24), _, _] = tags else {
        return Err(werr("E_WITNESS_ELF_DYNAMIC", "missing/bad required tags"));
    };
    req_wc!(ssz > 0, "E_WITNESS_ELF_DYNAMIC", "DT_STRSZ == 0");
    Ok((h, st, sy, ssz))
}
pub(crate) fn audit_so_exported_symbols(
    so: &[u8],
) -> Result<BTreeMap<String, ([u8; 32], usize, u64)>, WitnessCheckError> {
    Ok(audit_so_exec_zero_unverified(so, None, None)?.exported_symbols)
}
fn audit_so_exec_zero_unverified(
    so: &[u8],
    sym_name: Option<&str>,
    exp_b3: Option<&[u8; 32]>,
) -> Result<AuditedSoExec, WitnessCheckError> {
    let ((ehdr, img, seg, exec_slice), he, se) = (
        extract_single_wx_clean_pf_x(so, "E_WITNESS_UNVERIFIED_EXEC_BYTES")?,
        "E_WITNESS_ELF_DYNSYM_HASH",
        "E_WITNESS_ELF_DYNSYM",
    );
    let (loads, exec_end) = (
        img.pt_loads(),
        seg.p_vaddr
            .checked_add(seg.p_filesz)
            .ok_or_else(|| werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "PF_X ovf"))?,
    );
    let (dt_hash, dt_strtab, dt_symtab, dt_strsz) = audit_pt_dynamic(
        so,
        u_sz(ehdr.e_phoff, "E_WITNESS_ELF_PHDR")?,
        usize::from(ehdr.e_phnum),
        loads,
    )?;
    let (dynstr, hh) = (
        map_vaddr(so, loads, dt_strtab, dt_strsz)?,
        map_vaddr(so, loads, dt_hash, 8)?,
    );
    req_wc!(dynstr.first() == Some(&0u8), se, "DT_STRTAB[0] != 0");
    let (nb, nc) = (
        rd_le!(read_u32_le, hh, 0, he),
        rd_le!(read_u32_le, hh, 4, he),
    );
    req_wc!(nb != 0 && (2..=65_536).contains(&nc), he, "bad DT_HASH hdr");
    let words = u64::from(nb) + u64::from(nc);
    let hash_tbl = map_vaddr(so, loads, dt_hash, (words + 2) * 4)?;
    for i in 0..words as usize {
        req_wc!(
            rd_le!(read_u32_le, hash_tbl, i * 4 + 8, he) < nc,
            he,
            "DT_HASH OOB"
        );
    }
    let dynsym = map_vaddr(so, loads, dt_symtab, u64::from(nc) * 24)?;
    req_wc!(dynsym[..24].iter().all(|&b| b == 0), se, "dynsym[0] != 0");
    let (mut ranges, mut exported, mut seen, mut selected, chains) = (
        Vec::with_capacity(nc as usize),
        BTreeMap::new(),
        BTreeSet::new(),
        None,
        nb as usize * 4 + 8,
    );
    for idx in 1..nc {
        let b = idx as usize * 24;
        let (st_name, st_info, st_shndx, st_val, st_sz) = (
            rd_le!(read_u32_le, dynsym, b, se),
            dynsym[b + 4],
            rd_le!(read_u16_le, dynsym, b + 6, se),
            rd_le!(read_u64_le, dynsym, b + 8, se),
            rd_le!(read_u64_le, dynsym, b + 16, se),
        );
        req_wc!(
            (st_info & 0xf) != 10,
            "E_WITNESS_ELF_IFUNC_FORBIDDEN",
            "IFUNC"
        );
        let sname = read_dynstr(dynstr, st_name)?;
        req_wc!(
            st_shndx != 0 && st_shndx < 0xff00,
            "E_WITNESS_ELF_SYMBOL_BOUNDS",
            "bad st_shndx"
        );
        if (st_info & 0xf) != 2 {
            req_wc!(
                !(st_val >= seg.p_vaddr && st_val < exec_end),
                "E_WITNESS_ELF_SYMBOL_BOUNDS",
                "non-func in PF_X"
            );
            continue;
        }
        let sym_end = st_val
            .checked_add(st_sz)
            .ok_or_else(|| werr("E_WITNESS_ELF_SYMBOL_BOUNDS", "ovf"))?;
        req_wc!(
            (st_info >> 4) == 1
                && !sname.is_empty()
                && st_sz != 0
                && st_sz <= 262_144
                && st_val >= seg.p_vaddr
                && sym_end <= exec_end,
            "E_WITNESS_ELF_SYMBOL_BOUNDS",
            "bad STT_FUNC"
        );
        req_wc!(seen.insert(sname), se, format!("dup `{sname}`"));
        let (mut cur, mut steps, mut hit) = (
            rd_le!(
                read_u32_le,
                hash_tbl,
                (elf_sysv_hash(sname.as_bytes()) % nb) as usize * 4 + 8,
                he
            ),
            0u32,
            None,
        );
        while cur != 0 {
            req_wc!(steps < nc && cur < nc, he, "DT_HASH cycle/OOB");
            if read_dynstr(dynstr, rd_le!(read_u32_le, dynsym, cur as usize * 24, se))? == sname {
                hit = Some(cur);
                break;
            }
            cur = rd_le!(read_u32_le, hash_tbl, cur as usize * 4 + chains, he);
            steps += 1;
        }
        req_wc!(hit == Some(idx), he, "DT_HASH mismatch");
        let (rs, re) = (
            (st_val - seg.p_vaddr) as usize,
            (sym_end - seg.p_vaddr) as usize,
        );
        ranges.push((rs, re));
        exported.insert(
            sname.into(),
            (
                *blake3::hash(&exec_slice[rs..re]).as_bytes(),
                re - rs,
                st_val,
            ),
        );
        if sym_name == Some(sname) {
            selected = Some((st_val, rs, re));
        }
    }
    req_wc!(!ranges.is_empty(), se, "no STT_FUNC");
    ranges.sort_unstable();
    let (mut cursor, mut total_pad, chk_pad) = (
        0usize,
        0usize,
        |sl: &[u8]| -> Result<(), WitnessCheckError> {
            req_wc!(
                sl.len() <= 63 && sl.iter().all(|&b| matches!(b, 0xCC | 0x90)),
                "E_WITNESS_UNVERIFIED_EXEC_BYTES",
                "unverified PF_X bytes"
            );
            Ok(())
        },
    );
    for (s, e) in ranges {
        if s > cursor {
            chk_pad(&exec_slice[cursor..s])?;
            total_pad += s - cursor;
        }
        cursor = cursor.max(e);
    }
    let trailing = exec_slice.len() - cursor;
    chk_pad(&exec_slice[cursor..])?;
    let (verified_text_bytes, trailing_padding_bytes, exec_vaddr) = match (sym_name, exp_b3) {
        (Some(sym), Some(exp)) => {
            let (sv, rs, re) = selected
                .ok_or_else(|| werr("E_WITNESS_SYMBOL_EXTRACT", format!("`{sym}` not found")))?;
            req_wc!(
                *blake3::hash(&exec_slice[rs..re]).as_bytes() == *exp,
                "E_WITNESS_SO_TEXT_MISMATCH",
                "symbol BLAKE3 mismatch"
            );
            (re - rs, total_pad + trailing, sv)
        }
        (None, Some(exp)) if *blake3::hash(&exec_slice[..cursor]).as_bytes() == *exp => {
            (cursor, trailing, seg.p_vaddr)
        }
        (None, Some(exp)) if trailing > 0 && *blake3::hash(exec_slice).as_bytes() == *exp => {
            (exec_slice.len(), 0, seg.p_vaddr)
        }
        (None, Some(_)) => {
            return Err(werr(
                "E_WITNESS_SO_TEXT_MISMATCH",
                "PF_X != artifact_blake3",
            ))
        }
        (_, None) => (cursor, trailing, seg.p_vaddr),
    };
    Ok(AuditedSoExec {
        pf_x_len: exec_slice.len(),
        verified_text_bytes,
        trailing_padding_bytes,
        exec_vaddr,
        pt_load_count: loads.len(),
        dt_needed_count: 0,
        exported_symbols: exported,
    })
}
pub fn verify_package_so_bytes(
    so: &[u8],
    manifest_json: &str,
    pk: &LmsPublicKey,
    sym_ov: Option<&str>,
) -> Result<VerifiedPackageSoWitness, WitnessCheckError> {
    let (manifest_schema, id, audited, lms_leaf_index_q, lms_pubkey_blake3) =
        verify_package_so_base(so, manifest_json, pk, sym_ov)?;
    let n = audited.exported_symbols.len();
    Ok(VerifiedPackageSoWitness {
        status: AUTHENTICATED_UNREPLAYED_STATUS,
        authenticated: true,
        admitted: false,
        verified: false,
        verification_mode: OFFLINE_STRUCTURAL_MODE,
        live_replayed: false,
        independent_kernel_verified: false,
        static_only_no_dlopen: true,
        manifest_schema,
        spec_id: encode_hex(&id.spec_id),
        contract_id: encode_hex(&id.contract_id),
        abi_id: encode_hex(&id.abi_id),
        so_blake3: encode_hex(&id.so_blake3),
        artifact_blake3: encode_hex(&id.symbol_text_blake3),
        unverified_text_bytes: u64::try_from(audited.pf_x_len).unwrap_or(u64::MAX),
        verified_text_bytes: audited.verified_text_bytes,
        trailing_padding_bytes: audited.trailing_padding_bytes,
        exported_symbol_count: n,
        authenticated_symbol_count: n,
        replayed_symbol_count: 0,
        verified_symbol_count: 0,
        exec_pt_load_count: 1,
        wx_clean: true,
        dt_needed_count: audited.dt_needed_count,
        lms_leaf_index_q,
        lms_pubkey_blake3,
    })
}
pub(crate) fn verify_package_so_base(
    so_bytes: &[u8],
    manifest_json: &str,
    pubkey: &LmsPublicKey,
    symbol_override: Option<&str>,
) -> Result<(String, VerifiedPackageIdentity, AuditedSoExec, u32, String), WitnessCheckError> {
    let parsed_val = parse_strict_json(
        manifest_json,
        "E_WITNESS_DUPLICATE_JSON_KEY",
        "E_WITNESS_INVALID_JSON",
        "package manifest",
    )?;
    let (schema_str, actual_so_b3) = (
        parsed_val["schema"]
            .as_str()
            .ok_or_else(|| werr("E_WITNESS_PACKAGE_SCHEMA", "missing `schema`"))?
            .to_string(),
        *blake3::hash(so_bytes).as_bytes(),
    );
    if matches!(
        schema_str.as_str(),
        BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA | BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA
    ) {
        let (id, q, pk) = verify_lms_boundary_envelope_any(&schema_str, parsed_val, pubkey)?;
        req_wc!(
            actual_so_b3 == id.so_blake3,
            "E_WITNESS_SO_DIGEST_MISMATCH",
            ".so BLAKE3 != LMS-signed"
        );
        return Ok((
            schema_str,
            id,
            audit_so_exec_zero_unverified(so_bytes, symbol_override, Some(&id.symbol_text_blake3))?,
            q,
            pk,
        ));
    }
    req_wc!(
        schema_str == BOUNDARY_PACKAGE_SCHEMA,
        "E_WITNESS_PACKAGE_SCHEMA",
        format!("unsupported schema `{schema_str}`")
    );
    let UntrustedBoundaryManifest {
        schema,
        admission_status,
        trust_role,
        fn_name,
        so_filename,
        header_filename,
        alloc_map_filename,
        spec_id,
        contract_id,
        abi_id,
        dossier_blake3,
        ssa_blake3,
        merkle_v2_blake3,
        so_blake3,
        so_size_bytes,
        symbol_vaddr,
        symbol_text_len,
        symbol_text_blake3,
        alloc_map_blake3,
        header_blake3,
        static_stack_bound_bytes,
        frame_bytes,
        saved_callee_regs,
        elf_security:
            UntrustedElfSecuritySummary {
                elf_type,
                wx_clean,
                pt_load_count,
                dt_needed_count,
                dt_init_present,
                dt_fini_present,
                dt_textrel_present,
                dt_reloc_present,
            },
        impl_cert_blake3,
        pcc_admission,
        payload_blake3,
        keyed_mac_blake3,
        export_aliases,
    } = from_json(parsed_val, "E_WITNESS_PACKAGE_PARSE", "boundary-package/v1")?;
    let d = decode_strict_hex_32;
    for (ok, c, m) in [
        (
            schema == BOUNDARY_PACKAGE_SCHEMA && admission_status == TRIPLE_KERNEL_ADMITTED_STATUS,
            "E_WITNESS_PACKAGE_UNADMITTED",
            "unadmitted",
        ),
        (
            so_size_bytes == so_bytes.len(),
            "E_WITNESS_SO_SIZE_MISMATCH",
            "size",
        ),
        (
            actual_so_b3 == d(&so_blake3, "so_blake3")?,
            "E_WITNESS_SO_DIGEST_MISMATCH",
            ".so BLAKE3",
        ),
    ] {
        req_wc!(ok, c, m);
    }
    let manifest_sym_b3 = d(&symbol_text_blake3, "symbol_text_blake3")?;
    let audited = audit_so_exec_zero_unverified(so_bytes, Some(&fn_name), Some(&manifest_sym_b3))?;
    req_wc!(
        symbol_override.is_none_or(|s| s == fn_name)
            && audited.exec_vaddr == symbol_vaddr
            && audited.verified_text_bytes == symbol_text_len,
        "E_WITNESS_SYMBOL_MISMATCH",
        "symbol mismatch"
    );
    req_wc!(
        elf_type == "ET_DYN"
            && wx_clean
            && pt_load_count == audited.pt_load_count
            && dt_needed_count == 0
            && !dt_init_present
            && !dt_fini_present
            && !dt_textrel_present
            && !dt_reloc_present,
        "E_WITNESS_ELF_SECURITY_MISMATCH",
        "elf_security mismatch"
    );
    let (
        Some(impl_cert_hex),
        Some(UntrustedBoundaryPccAdmission {
            receipt_schema,
            subject_kind,
            trust_model,
            nanoda_stack_size_bytes,
            stmt_blake3,
            semantics_blake3,
            pcc_receipt_filename,
            pcc_receipt_blake3,
            release_receipt_blake3,
            release_receipt,
            lms_envelope_filename,
            lms_envelope_blake3,
            lms_pubkey_hex,
            lms_leaf_index_q,
            lms_envelope,
        }),
    ) = (impl_cert_blake3, pcc_admission)
    else {
        return Err(werr(
            "E_WITNESS_PACKAGE_UNADMITTED",
            "missing impl_cert/pcc_admission",
        ));
    };
    for (h, f) in [
        (&ssa_blake3, "ssa_blake3"),
        (&alloc_map_blake3, "alloc_map_blake3"),
        (&header_blake3, "header_blake3"),
        (&payload_blake3, "payload_blake3"),
        (&keyed_mac_blake3, "keyed_mac_blake3"),
        (&stmt_blake3, "stmt_blake3"),
        (&semantics_blake3, "semantics_blake3"),
        (&pcc_receipt_blake3, "pcc_receipt_blake3"),
        (&lms_envelope_blake3, "lms_envelope_blake3"),
    ] {
        let _ = d(h, f)?;
    }
    for (ok, c, m) in [
        (
            !trust_role.trim().is_empty()
                && !subject_kind.trim().is_empty()
                && frame_bytes <= static_stack_bound_bytes
                && saved_callee_regs.iter().all(|r| !r.trim().is_empty())
                && [
                    &so_filename,
                    &header_filename,
                    &alloc_map_filename,
                    &pcc_receipt_filename,
                    &lms_envelope_filename,
                ]
                .iter()
                .all(|n| {
                    !(n.is_empty()
                        || n.contains('/')
                        || n.contains('\\')
                        || n.contains("..")
                        || n.contains('\0'))
                }),
            "E_WITNESS_PACKAGE_PARSE",
            "metadata/filename",
        ),
        (
            receipt_schema == RELEASE_RECEIPT_SCHEMA,
            "E_RELEASE_RECEIPT_SCHEMA",
            "receipt_schema",
        ),
        (
            lms_pubkey_hex == pubkey.to_hex(),
            "E_WITNESS_LMS_PUBKEY_MISMATCH",
            "pubkey",
        ),
        (
            trust_model == RELEASE_TRUST_MODEL
                && nanoda_stack_size_bytes == RELEASE_NANODA_STACK_BYTES,
            "E_WITNESS_PACKAGE_TRUST_MODEL",
            "policy",
        ),
        (
            compute_impl_cert_blake3(
                &abi_id,
                &so_blake3,
                &symbol_text_blake3,
                &ssa_blake3,
                &merkle_v2_blake3,
                &release_receipt_blake3,
            ) == impl_cert_hex
                && export_aliases
                    .iter()
                    .all(|(k, v)| !k.trim().is_empty() && v == &impl_cert_hex),
            "E_WITNESS_IMPL_CERT_MISMATCH",
            "impl_cert",
        ),
    ] {
        req_wc!(ok, c, m);
    }
    let (inputs, leaf_q, pubkey_b3) = verify_lms_boundary_envelope(&lms_envelope, pubkey)?;
    req_wc!(
        leaf_q == lms_leaf_index_q,
        "E_WITNESS_LMS_LEAF_MISMATCH",
        "leaf"
    );
    req_wc!(
        inputs
            == BoundaryPackageSigningInputs {
                spec_id: d(&spec_id, "spec_id")?,
                contract_id: d(&contract_id, "contract_id")?,
                abi_id: d(&abi_id, "abi_id")?,
                dossier_blake3: d(&dossier_blake3, "dossier_blake3")?,
                so_blake3: actual_so_b3,
                impl_cert_blake3: d(&impl_cert_hex, "impl_cert_blake3")?,
                merkle_v2_blake3: d(&merkle_v2_blake3, "merkle_v2_blake3")?,
                static_stack_bound_bytes: u64::try_from(static_stack_bound_bytes)
                    .map_err(|_| werr("E_WITNESS_PACKAGE_PARSE", "stack"))?,
                receipt_blake3: d(&release_receipt_blake3, "release_receipt_blake3")?,
                symbol_text_blake3: manifest_sym_b3,
                claim_id: inputs.claim_id
            },
        "E_WITNESS_LMS_BINDING_MISMATCH",
        "LMS envelope mismatch"
    );
    let validated = from_json::<UntrustedReceipt>(
        release_receipt,
        "E_WITNESS_RECEIPT_PARSE",
        "release_receipt",
    )?
    .revalidate_against(
        &ReleasePolicy::pinned_435(),
        manifest_sym_b3,
        inputs.claim_id,
    )?;
    req_wc!(
        validated.receipt_blake3() == release_receipt_blake3
            && validated.subject_kind() == subject_kind,
        "E_WITNESS_RECEIPT_MISMATCH",
        "receipt mismatch"
    );
    Ok((
        schema_str,
        VerifiedPackageIdentity {
            spec_id: inputs.spec_id,
            contract_id: inputs.contract_id,
            abi_id: inputs.abi_id,
            so_blake3: inputs.so_blake3,
            symbol_text_blake3: inputs.symbol_text_blake3,
        },
        audited,
        leaf_q,
        pubkey_b3,
    ))
}
pub fn run_verify_package_so_cli(
    rest: &[String],
) -> Result<VerifiedPackageSoWitness, WitnessCheckError> {
    crate::check_flag_allowlist(
        rest,
        "verify-package-so",
        &["--so", "--manifest", "--lms-pubkey-hex", "--symbol"],
        &[],
    )?;
    verify_package_so_bytes(
        &fs::read(cli_req(rest, "verify-package-so", "--so")?)
            .map_err(|e| werr("E_IO", format!("read .so: {e}")))?,
        &read_text(
            &cli_req(rest, "verify-package-so", "--manifest")?,
            "manifest",
        )?,
        &parse_lms_pubkey_hex(&cli_req(rest, "verify-package-so", "--lms-pubkey-hex")?)?,
        cli_opt(rest, "--symbol")?.as_deref(),
    )
}
