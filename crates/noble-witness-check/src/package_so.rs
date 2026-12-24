#![forbid(unsafe_code)]
//! Pure zero-`unsafe` static `.so` + SP 800-208 LMS boundary-package verifier (never `dlopen`/`mmap`).

use std::{collections::{BTreeMap, BTreeSet}, fs};
use noble_pcc::{
    cli::cli_arg_val_checked, loader_image::{DynamicCarrier, LoaderImage}, pqc_lms::{encode_hex, LmsPublicKey},
    release::{ReleasePolicy, UntrustedReceipt, RELEASE_NANODA_STACK_BYTES, RELEASE_RECEIPT_SCHEMA, RELEASE_TRUST_MODEL},
};
use noble_pcc_elf_core::elf64_loader::{elf_sysv_hash, parse_elf64_header, read_u16_le, read_u32_le, read_u64_le, Elf64HeaderInfo, PtLoadEntry, ELF64_PHENTSIZE, ET_DYN, PF_R, PF_W, PF_X};
use serde::{Deserialize, Serialize};
use crate::{decode_strict_hex_32, parse_lms_pubkey_hex, parse_strict_json, werr, WitnessCheckError, OFFLINE_STRUCTURAL_MODE};

pub const BOUNDARY_PACKAGE_SCHEMA: &str = "boundary-package/v1";
pub const UNVERIFIED_BUILD_ARTIFACT_STATUS: &str = "unverified-build-artifact";
pub const TRIPLE_KERNEL_ADMITTED_STATUS: &str = "triple-kernel-admitted";
pub const IMPL_CERT_DOMAIN: &str = "noble-impl-cert/v1";
pub const BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN: &str = "noble-lms-boundary-package/v1";
pub const BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA: &str = "noble-lms-boundary-package-envelope/v1";
pub const BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN_V2: &str = "noble-lms-boundary-package/v2";
pub const BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA: &str = "noble-lms-boundary-package-envelope/v2";
pub const AUTHENTICATED_UNREPLAYED_STATUS: &str = "authenticated_unreplayed";

const MAX_BOUNDARY_TEXT_BYTES: usize = 262_144;
const MAX_BOUNDARY_EXEC_PADDING_BYTES: usize = 63;
const MAX_DYNSYM_ENTRIES: u32 = 65_536;
const ELF64_SYM_SIZE: u64 = 24;
const STB_GLOBAL: u8 = 1; const STT_FUNC: u8 = 2; const STT_GNU_IFUNC: u8 = 10; const SHN_LORESERVE: u16 = 0xff00;
const PT_DYNAMIC: u32 = 2; const PT_INTERP: u32 = 3; const PT_TLS: u32 = 7; const PT_GNU_STACK: u32 = 0x6474_e551;
const DT_NULL: i64 = 0; const DT_HASH: i64 = 4; const DT_STRTAB: i64 = 5; const DT_SYMTAB: i64 = 6;
const DT_STRSZ: i64 = 10; const DT_SYMENT: i64 = 11; const DT_SONAME: i64 = 14; const DT_FLAGS: i64 = 30; const DF_TEXTREL: u64 = 0x4;

mod envelope;
use envelope::{verify_lms_boundary_envelope, verify_lms_boundary_envelope_v2};
pub use envelope::{
    canonical_boundary_package_signing_message, canonical_boundary_package_signing_message_v2,
    BoundaryPackageSigningInputs, BoundaryPackageSigningInputsV2,
    UntrustedBoundaryPackageLmsEnvelope, UntrustedBoundaryPackageLmsEnvelopeV2,
};

macro_rules! req_so { ($c:expr, $code:expr, $msg:expr) => { if !$c { return Err(werr($code, $msg)); } }; }
macro_rules! so_getters {
    ($($k:ident $n:ident : $t:ty);* $(;)?) => { $( so_getters!(@1 $k $n : $t); )* };
    (@1 copy $n:ident : $t:ty) => { pub const fn $n(&self) -> $t { self.$n } };
    (@1 str $n:ident : $t:ty) => { pub fn $n(&self) -> &str { &self.$n } };
}

pub(crate) fn hash_len_prefixed_strs(h: &mut blake3::Hasher, parts: &[&str]) {
    for &p in parts { h.update(&(p.len() as u64).to_le_bytes()); h.update(p.as_bytes()); h.update(&[0u8]); }
}

pub fn compute_impl_cert_blake3(abi_id: &str, so_blake3: &str, symbol_text_blake3: &str, ssa_blake3: &str, merkle_v2_blake3: &str, release_receipt_blake3: &str) -> String {
    let mut h = blake3::Hasher::new();
    h.update(IMPL_CERT_DOMAIN.as_bytes());
    h.update(&[0u8]);
    hash_len_prefixed_strs(&mut h, &[abi_id, so_blake3, symbol_text_blake3, ssa_blake3, merkle_v2_blake3, release_receipt_blake3]);
    h.finalize().to_hex().to_string()
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedElfSecuritySummary { elf_type: String, wx_clean: bool, pt_load_count: usize, dt_needed_count: usize, dt_init_present: bool, dt_fini_present: bool, dt_textrel_present: bool, dt_reloc_present: bool }
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedBoundaryPccAdmission {
    receipt_schema: String, subject_kind: String, trust_model: String, nanoda_stack_size_bytes: u64, stmt_blake3: String, semantics_blake3: String,
    pcc_receipt_filename: String, pcc_receipt_blake3: String, release_receipt_blake3: String, release_receipt: serde_json::Value,
    lms_envelope_filename: String, lms_envelope_blake3: String, lms_pubkey_hex: String, lms_leaf_index_q: u32, lms_envelope: UntrustedBoundaryPackageLmsEnvelope,
}
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedBoundaryManifest {
    schema: String, admission_status: String, trust_role: String, fn_name: String, so_filename: String, header_filename: String, alloc_map_filename: String,
    spec_id: String, contract_id: String, abi_id: String, dossier_blake3: String, ssa_blake3: String, merkle_v2_blake3: String, so_blake3: String, so_size_bytes: usize,
    symbol_vaddr: u64, symbol_text_len: usize, symbol_text_blake3: String, alloc_map_blake3: String, header_blake3: String, static_stack_bound_bytes: usize,
    frame_bytes: usize, saved_callee_regs: Vec<String>, elf_security: UntrustedElfSecuritySummary, impl_cert_blake3: Option<String>,
    pcc_admission: Option<UntrustedBoundaryPccAdmission>, payload_blake3: String, keyed_mac_blake3: String, export_aliases: BTreeMap<String, String>,
}

/// Sealed static `.so` verification verdict (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedPackageSoWitness {
    status: &'static str, authenticated: bool, admitted: bool, verified: bool, verification_mode: &'static str, live_replayed: bool,
    independent_kernel_verified: bool, static_only_no_dlopen: bool, manifest_schema: String, spec_id: String, contract_id: String, abi_id: String,
    so_blake3: String, artifact_blake3: String, unverified_text_bytes: u64, verified_text_bytes: usize, trailing_padding_bytes: usize,
    exported_symbol_count: usize, authenticated_symbol_count: usize, replayed_symbol_count: usize, verified_symbol_count: usize,
    exec_pt_load_count: usize, wx_clean: bool, dt_needed_count: usize, lms_leaf_index_q: u32, lms_pubkey_blake3: String,
}
impl VerifiedPackageSoWitness {
    so_getters!(
        copy status: &'static str; copy authenticated: bool; copy admitted: bool; copy verified: bool; copy live_replayed: bool;
        copy independent_kernel_verified: bool; copy verification_mode: &'static str; str so_blake3: &str; str artifact_blake3: &str;
        copy unverified_text_bytes: u64; copy verified_text_bytes: usize; copy exported_symbol_count: usize;
        copy authenticated_symbol_count: usize; copy replayed_symbol_count: usize; copy verified_symbol_count: usize; copy lms_leaf_index_q: u32;
    );
}

pub(crate) struct AuditedSoExec {
    pub(crate) pf_x_len: usize, pub(crate) verified_text_bytes: usize, pub(crate) trailing_padding_bytes: usize,
    pub(crate) exec_vaddr: u64, pub(crate) pt_load_count: usize, pub(crate) dt_needed_count: usize,
    pub(crate) exported_symbols: BTreeMap<String, ([u8; 32], usize, u64)>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct VerifiedPackageIdentity {
    pub(crate) spec_id: [u8; 32], pub(crate) contract_id: [u8; 32], pub(crate) abi_id: [u8; 32],
    pub(crate) so_blake3: [u8; 32], pub(crate) symbol_text_blake3: [u8; 32],
}
struct DynSymMeta { dt_needed: usize, dt_hash: u64, dt_strtab: u64, dt_symtab: u64, dt_strsz: u64 }

pub(crate) fn extract_single_wx_clean_pf_x<'a>(so_bytes: &'a [u8], oob_code: &'static str) -> Result<(Elf64HeaderInfo, LoaderImage<DynamicCarrier>, PtLoadEntry, &'a [u8]), WitnessCheckError> {
    let ehdr = parse_elf64_header(so_bytes).map_err(|e| werr("E_WITNESS_ELF_HEADER", format!("ELF64 header invalid: {e:?}")))?;
    req_so!(ehdr.e_type == ET_DYN, "E_WITNESS_ELF_TYPE", format!("expected ET_DYN, got {}", ehdr.e_type));
    let loader_img = LoaderImage::<DynamicCarrier>::from_bytes(so_bytes.to_vec(), 0).map_err(|e| werr("E_WITNESS_LOADER_IMAGE", format!("LoaderImage rejected .so: {e}")))?;
    let exec_segs: Vec<_> = loader_img.pt_loads().iter().copied().filter(|s| (s.p_flags & PF_X) != 0).collect();
    req_so!(exec_segs.len() == 1, oob_code, format!("expected 1 PF_X PT_LOAD, found {}", exec_segs.len()));
    let seg = exec_segs[0];
    req_so!((seg.p_flags & PF_W) == 0, "E_WITNESS_ELF_WX_VIOLATION", "PF_X PT_LOAD violates W^X");
    req_so!(seg.p_memsz == seg.p_filesz, "E_WITNESS_UNVERIFIED_EXEC_BYTES", "PF_X non-file-backed bytes");
    let (off, sz) = (usize::try_from(seg.p_offset).map_err(|_| werr(oob_code, "p_offset"))?, usize::try_from(seg.p_filesz).map_err(|_| werr(oob_code, "p_filesz"))?);
    let end = off.checked_add(sz).filter(|&e| e <= so_bytes.len()).ok_or_else(|| werr(oob_code, "PF_X OOB"))?;
    Ok((ehdr, loader_img, seg, &so_bytes[off..end]))
}

fn map_vaddr_range_in_pt_loads<'a>(so_bytes: &'a [u8], pt_loads: &[PtLoadEntry], vaddr: u64, size: u64, label: &str) -> Result<&'a [u8], WitnessCheckError> {
    let vaddr_end = vaddr.checked_add(size).ok_or_else(|| werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", format!("{label} overflow")))?;
    for seg in pt_loads {
        let seg_end = seg.p_vaddr.checked_add(seg.p_filesz).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PT_LOAD overflow"))?;
        if vaddr >= seg.p_vaddr && vaddr_end <= seg_end {
            req_so!((seg.p_flags & PF_R) != 0 && (seg.p_flags & PF_X) == 0, "E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", format!("{label} covering PT_LOAD flags invalid"));
            let off = seg.p_offset.checked_add(vaddr.saturating_sub(seg.p_vaddr)).and_then(|v| usize::try_from(v).ok()).ok_or_else(|| werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", format!("{label} offset overflow")))?;
            let end = usize::try_from(size).ok().and_then(|l| off.checked_add(l)).filter(|&e| e <= so_bytes.len()).ok_or_else(|| werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", format!("{label} mapped slice OOB")))?;
            return Ok(&so_bytes[off..end]);
        }
    }
    Err(werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", format!("{label} not file-backed by PT_LOAD")))
}

fn set_unique_dt(slot: &mut Option<u64>, val: u64, name: &str) -> Result<(), WitnessCheckError> {
    req_so!(slot.replace(val).is_none(), "E_WITNESS_ELF_DYNAMIC", format!("duplicate {name} in PT_DYNAMIC"));
    Ok(())
}

fn audit_pt_dynamic(so_bytes: &[u8], phoff: usize, phnum: usize, pt_loads: &[PtLoadEntry]) -> Result<DynSymMeta, WitnessCheckError> {
    let (mut pt_dynamic_count, mut gnu_stack_count) = (0usize, 0usize);
    let (mut dt_hash, mut dt_strtab, mut dt_symtab, mut dt_strsz, mut dt_syment, mut dt_soname, mut dt_flags) = (None, None, None, None, None, None, None);
    for idx in 0..phnum {
        let base = idx.checked_mul(usize::from(ELF64_PHENTSIZE)).and_then(|o| phoff.checked_add(o)).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PHDR overflow"))?;
        let (p_type, p_flags) = (read_u32_le(so_bytes, base).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PHDR"))?, read_u32_le(so_bytes, base.saturating_add(4)).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PHDR flags"))?);
        match p_type {
            PT_INTERP => return Err(werr("E_WITNESS_ELF_INTERP_FORBIDDEN", "forbidden PT_INTERP")),
            PT_TLS => return Err(werr("E_WITNESS_ELF_TLS_FORBIDDEN", "forbidden PT_TLS")),
            PT_GNU_STACK => { req_so!((p_flags & PF_X) == 0, "E_WITNESS_ELF_EXEC_STACK_FORBIDDEN", "PT_GNU_STACK has PF_X"); gnu_stack_count = gnu_stack_count.saturating_add(1); }
            PT_DYNAMIC => {
                pt_dynamic_count = pt_dynamic_count.saturating_add(1);
                req_so!(pt_dynamic_count == 1, "E_WITNESS_ELF_PHDR", "multiple PT_DYNAMIC headers");
                let (p_off_u64, p_vaddr, p_filesz, p_memsz) = (
                    read_u64_le(so_bytes, base.saturating_add(8)).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "off"))?, read_u64_le(so_bytes, base.saturating_add(16)).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "vaddr"))?,
                    read_u64_le(so_bytes, base.saturating_add(32)).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "filesz"))?, read_u64_le(so_bytes, base.saturating_add(40)).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "memsz"))?,
                );
                req_so!(p_memsz == p_filesz && p_filesz >= 16 && p_filesz.is_multiple_of(16), "E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", "PT_DYNAMIC size invalid");
                let (p_off, p_sz) = (usize::try_from(p_off_u64).map_err(|_| werr("E_WITNESS_ELF_PHDR", "off"))?, usize::try_from(p_filesz).map_err(|_| werr("E_WITNESS_ELF_PHDR", "sz"))?);
                let end = p_off.checked_add(p_sz).filter(|&e| e <= so_bytes.len()).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PT_DYNAMIC OOB"))?;
                let raw_dyn = &so_bytes[p_off..end];
                req_so!(map_vaddr_range_in_pt_loads(so_bytes, pt_loads, p_vaddr, p_filesz, "PT_DYNAMIC")? == raw_dyn, "E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", "PT_DYNAMIC split-view");
                let (mut cur, mut saw_null) = (0usize, false);
                while cur.saturating_add(16) <= raw_dyn.len() {
                    let tag = i64::from_le_bytes(read_u64_le(raw_dyn, cur).ok_or_else(|| werr("E_WITNESS_ELF_DYNAMIC", "DT"))?.to_le_bytes());
                    let d_val = read_u64_le(raw_dyn, cur.saturating_add(8)).ok_or_else(|| werr("E_WITNESS_ELF_DYNAMIC", "DT val"))?;
                    cur = cur.saturating_add(16);
                    if tag == DT_NULL { saw_null = true; break; }
                    match tag {
                        DT_HASH => set_unique_dt(&mut dt_hash, d_val, "DT_HASH")?, DT_STRTAB => set_unique_dt(&mut dt_strtab, d_val, "DT_STRTAB")?,
                        DT_SYMTAB => set_unique_dt(&mut dt_symtab, d_val, "DT_SYMTAB")?, DT_STRSZ => set_unique_dt(&mut dt_strsz, d_val, "DT_STRSZ")?,
                        DT_SYMENT => set_unique_dt(&mut dt_syment, d_val, "DT_SYMENT")?, DT_SONAME => set_unique_dt(&mut dt_soname, d_val, "DT_SONAME")?,
                        DT_FLAGS if (d_val & DF_TEXTREL) == 0 => set_unique_dt(&mut dt_flags, d_val, "DT_FLAGS")?,
                        other => return Err(werr("E_WITNESS_ELF_DYNAMIC_FORBIDDEN", format!("forbidden dynamic tag {other} (0x{other:x})"))),
                    }
                }
                req_so!(saw_null, "E_WITNESS_ELF_DYNAMIC", "PT_DYNAMIC missing DT_NULL");
            }
            _ => {}
        }
    }
    req_so!(pt_dynamic_count == 1, "E_WITNESS_ELF_PHDR", format!("expected 1 PT_DYNAMIC, found {pt_dynamic_count}"));
    req_so!(gnu_stack_count == 1, "E_WITNESS_ELF_EXEC_STACK_FORBIDDEN", format!("expected 1 non-exec PT_GNU_STACK, found {gnu_stack_count}"));
    req_so!(dt_syment == Some(ELF64_SYM_SIZE), "E_WITNESS_ELF_DYNAMIC", "bad DT_SYMENT");
    let (Some(dt_hash), Some(dt_strtab), Some(dt_symtab), Some(dt_strsz)) = (dt_hash, dt_strtab, dt_symtab, dt_strsz) else { return Err(werr("E_WITNESS_ELF_DYNAMIC", "PT_DYNAMIC missing required tags")); };
    req_so!(dt_strsz > 0, "E_WITNESS_ELF_DYNAMIC", "DT_STRSZ must be > 0");
    Ok(DynSymMeta { dt_needed: 0, dt_hash, dt_strtab, dt_symtab, dt_strsz })
}

fn read_dynstr_cstr(dynstr: &[u8], off: u32) -> Result<&str, WitnessCheckError> {
    let tail = dynstr.get(usize::try_from(off).map_err(|_| werr("E_WITNESS_ELF_DYNSYM", "st_name"))?..).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "st_name OOB"))?;
    let nul = tail.iter().position(|&b| b == 0).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "unterminated DT_STRTAB"))?;
    std::str::from_utf8(&tail[..nul]).map_err(|_| werr("E_WITNESS_ELF_DYNSYM", "non-UTF8 DT_STRTAB"))
}

fn lookup_sysv_hash(hash_tbl: &[u8], nbucket: u32, nchain: u32, dynsym: &[u8], dynstr: &[u8], target: &str) -> Result<Option<u32>, WitnessCheckError> {
    let bucket_idx = usize::try_from(elf_sysv_hash(target.as_bytes()).checked_rem(nbucket).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "nbucket == 0"))?).map_err(|_| werr("E_WITNESS_ELF_DYNSYM_HASH", "bucket"))?;
    let chains_base = usize::try_from(nbucket).ok().and_then(|n| n.checked_mul(4)).and_then(|n| n.checked_add(8)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "nbucket"))?;
    let (mut cur, mut steps) = (read_u32_le(hash_tbl, bucket_idx.saturating_mul(4).saturating_add(8)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "bucket"))?, 0u32);
    while cur != 0 {
        req_so!(steps < nchain && cur < nchain, "E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH cycle or OOB");
        let sym_i = usize::try_from(cur).map_err(|_| werr("E_WITNESS_ELF_DYNSYM_HASH", "sym idx"))?;
        let st_name = read_u32_le(dynsym, sym_i.saturating_mul(24)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "dynsym truncated"))?;
        if read_dynstr_cstr(dynstr, st_name)? == target { return Ok(Some(cur)); }
        cur = read_u32_le(hash_tbl, sym_i.saturating_mul(4).saturating_add(chains_base)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "chain"))?;
        steps = steps.saturating_add(1);
    }
    Ok(None)
}

pub(crate) fn audit_so_exported_symbols(so_bytes: &[u8]) -> Result<BTreeMap<String, ([u8; 32], usize, u64)>, WitnessCheckError> {
    Ok(audit_so_exec_zero_unverified(so_bytes, None, None)?.exported_symbols)
}

fn audit_so_exec_zero_unverified(so_bytes: &[u8], symbol_name: Option<&str>, expected_text_blake3: Option<&[u8; 32]>) -> Result<AuditedSoExec, WitnessCheckError> {
    let (ehdr, loader_img, seg, exec_slice) = extract_single_wx_clean_pf_x(so_bytes, "E_WITNESS_UNVERIFIED_EXEC_BYTES")?;
    let pt_loads = loader_img.pt_loads();
    let dyn_meta = audit_pt_dynamic(so_bytes, usize::try_from(ehdr.e_phoff).map_err(|_| werr("E_WITNESS_ELF_PHDR", "e_phoff"))?, usize::from(ehdr.e_phnum), pt_loads)?;
    let exec_end_vaddr = seg.p_vaddr.checked_add(seg.p_filesz).ok_or_else(|| werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "PF_X overflow"))?;
    let dynstr = map_vaddr_range_in_pt_loads(so_bytes, pt_loads, dyn_meta.dt_strtab, dyn_meta.dt_strsz, "DT_STRTAB")?;
    req_so!(dynstr.first() == Some(&0u8), "E_WITNESS_ELF_DYNSYM", "DT_STRTAB must begin with NUL");
    let hash_hdr = map_vaddr_range_in_pt_loads(so_bytes, pt_loads, dyn_meta.dt_hash, 8, "DT_HASH")?;
    let (nbucket, nchain) = (read_u32_le(hash_hdr, 0).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "nbucket"))?, read_u32_le(hash_hdr, 4).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "nchain"))?);
    req_so!(nbucket != 0 && (2..=MAX_DYNSYM_ENTRIES).contains(&nchain), "E_WITNESS_ELF_DYNSYM_HASH", "invalid DT_HASH header");
    let hash_bytes = u64::from(nbucket).checked_add(u64::from(nchain)).and_then(|n| n.checked_add(2)).and_then(|n| n.checked_mul(4)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH overflow"))?;
    let hash_tbl = map_vaddr_range_in_pt_loads(so_bytes, pt_loads, dyn_meta.dt_hash, hash_bytes, "DT_HASH")?;
    for i in 0..u64::from(nbucket).checked_add(u64::from(nchain)).and_then(|v| usize::try_from(v).ok()).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "len"))? {
        req_so!(read_u32_le(hash_tbl, i.saturating_mul(4).saturating_add(8)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "trunc"))? < nchain, "E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH entry OOB");
    }
    let dynsym = map_vaddr_range_in_pt_loads(so_bytes, pt_loads, dyn_meta.dt_symtab, u64::from(nchain).checked_mul(ELF64_SYM_SIZE).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "overflow"))?, "DT_SYMTAB")?;
    req_so!(dynsym[..24].iter().all(|&b| b == 0), "E_WITNESS_ELF_DYNSYM", "dynsym[0] must be zero");

    let (nchain_cap, max_dynsym) = (usize::try_from(nchain).map_err(|_| werr("E_WITNESS_ELF_DYNSYM", "nchain"))?, usize::try_from(MAX_DYNSYM_ENTRIES).map_err(|_| werr("E_WITNESS_ELF_DYNSYM", "cap"))?);
    let (mut func_ranges, mut exported_symbols, mut seen_names, mut selected_sym) = (Vec::with_capacity(nchain_cap), BTreeMap::new(), BTreeSet::new(), None);
    for idx in 1..nchain {
        let base = usize::try_from(idx).map_err(|_| werr("E_WITNESS_ELF_DYNSYM", "idx"))?.saturating_mul(24);
        let (st_name, st_info, st_shndx, st_value, st_size) = (
            read_u32_le(dynsym, base).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "st_name"))?, dynsym[base.saturating_add(4)],
            read_u16_le(dynsym, base.saturating_add(6)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "st_shndx"))?,
            read_u64_le(dynsym, base.saturating_add(8)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "st_value"))?,
            read_u64_le(dynsym, base.saturating_add(16)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "st_size"))?,
        );
        let (st_bind, st_type) = (st_info >> 4, st_info & 0xf);
        req_so!(st_type != STT_GNU_IFUNC, "E_WITNESS_ELF_IFUNC_FORBIDDEN", "STT_GNU_IFUNC forbidden");
        let sym_str = read_dynstr_cstr(dynstr, st_name)?;
        req_so!(st_shndx != 0 && st_shndx < SHN_LORESERVE, "E_WITNESS_ELF_SYMBOL_BOUNDS", "forbidden st_shndx");
        if st_type == STT_FUNC {
            req_so!(st_bind == STB_GLOBAL && !sym_str.is_empty() && st_size != 0 && st_size <= MAX_BOUNDARY_TEXT_BYTES as u64, "E_WITNESS_ELF_SYMBOL_BOUNDS", "invalid STT_FUNC");
            let sym_end = st_value.checked_add(st_size).ok_or_else(|| werr("E_WITNESS_ELF_SYMBOL_BOUNDS", "overflow"))?;
            req_so!(st_value >= seg.p_vaddr && sym_end <= exec_end_vaddr, "E_WITNESS_ELF_SYMBOL_BOUNDS", "STT_FUNC outside PF_X");
            req_so!(seen_names.insert(sym_str), "E_WITNESS_ELF_DYNSYM", format!("duplicate STT_FUNC `{sym_str}`"));
            req_so!(lookup_sysv_hash(hash_tbl, nbucket, nchain, dynsym, dynstr, sym_str)? == Some(idx), "E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH lookup mismatch");
            let (rs, re) = (usize::try_from(st_value.saturating_sub(seg.p_vaddr)).map_err(|_| werr("E_WITNESS_ELF_SYMBOL_BOUNDS", "rs"))?, usize::try_from(sym_end.saturating_sub(seg.p_vaddr)).map_err(|_| werr("E_WITNESS_ELF_SYMBOL_BOUNDS", "re"))?);
            if func_ranges.len() < max_dynsym && exported_symbols.len() < max_dynsym {
                func_ranges.push((rs, re));
                exported_symbols.insert(sym_str.to_string(), (*blake3::hash(&exec_slice[rs..re]).as_bytes(), re.saturating_sub(rs), st_value));
            }
            if symbol_name == Some(sym_str) { selected_sym = Some((st_value, rs, re)); }
        } else { req_so!(!(st_value >= seg.p_vaddr && st_value < exec_end_vaddr), "E_WITNESS_ELF_SYMBOL_BOUNDS", "non-STT_FUNC inside PF_X"); }
    }
    req_so!(!func_ranges.is_empty(), "E_WITNESS_ELF_DYNSYM", "no exported STT_FUNC symbols");
    func_ranges.sort_unstable();
    let mut merged: Vec<(usize, usize)> = Vec::with_capacity(func_ranges.len());
    for (s, e) in func_ranges { if let Some(last) = merged.last_mut().filter(|l| s <= l.1) { last.1 = last.1.max(e); } else { merged.push((s, e)); } }
    let (mut cursor, mut total_pad) = (0usize, 0usize);
    for &(s, e) in &merged {
        let gap = s.saturating_sub(cursor);
        req_so!(gap <= MAX_BOUNDARY_EXEC_PADDING_BYTES && exec_slice[cursor..s].iter().all(|&b| matches!(b, 0xCC | 0x90)), "E_WITNESS_UNVERIFIED_EXEC_BYTES", "PF_X unverified gap");
        total_pad = total_pad.saturating_add(gap); cursor = e;
    }
    let trailing = exec_slice.len().saturating_sub(cursor);
    req_so!(trailing <= MAX_BOUNDARY_EXEC_PADDING_BYTES && exec_slice[cursor..].iter().all(|&b| matches!(b, 0xCC | 0x90)), "E_WITNESS_UNVERIFIED_EXEC_BYTES", "PF_X trailing unverified bytes");
    let (verified_text_bytes, trailing_padding_bytes, exec_vaddr) = match (symbol_name, expected_text_blake3) {
        (Some(sym), Some(exp)) => {
            let (sv, rs, re) = selected_sym.ok_or_else(|| werr("E_WITNESS_SYMBOL_EXTRACT", format!("dynamic symbol `{sym}` not found")))?;
            req_so!(*blake3::hash(&exec_slice[rs..re]).as_bytes() == *exp, "E_WITNESS_SO_TEXT_MISMATCH", "symbol text BLAKE3 mismatch");
            (re.saturating_sub(rs), total_pad.saturating_add(trailing), sv)
        }
        (None, Some(exp)) if *blake3::hash(&exec_slice[..cursor]).as_bytes() == *exp => (cursor, trailing, seg.p_vaddr),
        (None, Some(exp)) if trailing > 0 && *blake3::hash(exec_slice).as_bytes() == *exp => (exec_slice.len(), 0, seg.p_vaddr),
        (None, Some(_)) => return Err(werr("E_WITNESS_SO_TEXT_MISMATCH", "PF_X bytes != LMS-signed artifact_blake3")),
        (_, None) => (cursor, trailing, seg.p_vaddr),
    };
    Ok(AuditedSoExec { pf_x_len: exec_slice.len(), verified_text_bytes, trailing_padding_bytes, exec_vaddr, pt_load_count: pt_loads.len(), dt_needed_count: dyn_meta.dt_needed, exported_symbols })
}

pub fn verify_package_so_bytes(so_bytes: &[u8], manifest_json: &str, pubkey: &LmsPublicKey, symbol_override: Option<&str>) -> Result<VerifiedPackageSoWitness, WitnessCheckError> {
    let (manifest_schema, inputs, audited, lms_leaf_index_q, lms_pubkey_blake3) = verify_package_so_base(so_bytes, manifest_json, pubkey, symbol_override)?;
    let n = audited.exported_symbols.len();
    Ok(VerifiedPackageSoWitness {
        status: AUTHENTICATED_UNREPLAYED_STATUS, authenticated: true, admitted: false, verified: false, verification_mode: OFFLINE_STRUCTURAL_MODE,
        live_replayed: false, independent_kernel_verified: false, static_only_no_dlopen: true, manifest_schema,
        spec_id: encode_hex(&inputs.spec_id), contract_id: encode_hex(&inputs.contract_id), abi_id: encode_hex(&inputs.abi_id),
        so_blake3: encode_hex(&inputs.so_blake3), artifact_blake3: encode_hex(&inputs.symbol_text_blake3),
        unverified_text_bytes: u64::try_from(audited.pf_x_len).unwrap_or(u64::MAX), verified_text_bytes: audited.verified_text_bytes,
        trailing_padding_bytes: audited.trailing_padding_bytes, exported_symbol_count: n, authenticated_symbol_count: n,
        replayed_symbol_count: 0, verified_symbol_count: 0, exec_pt_load_count: 1, wx_clean: true, dt_needed_count: audited.dt_needed_count,
        lms_leaf_index_q, lms_pubkey_blake3,
    })
}

pub(crate) fn verify_package_so_base(so_bytes: &[u8], manifest_json: &str, pubkey: &LmsPublicKey, symbol_override: Option<&str>) -> Result<(String, VerifiedPackageIdentity, AuditedSoExec, u32, String), WitnessCheckError> {
    let parsed_val = parse_strict_json(manifest_json, "E_WITNESS_DUPLICATE_JSON_KEY", "E_WITNESS_INVALID_JSON", "package manifest")?;
    let schema_str = parsed_val.get("schema").and_then(serde_json::Value::as_str).ok_or_else(|| werr("E_WITNESS_PACKAGE_SCHEMA", "missing `schema`"))?.to_string();
    let actual_so_b3 = *blake3::hash(so_bytes).as_bytes();

    if schema_str == BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA || schema_str == BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA {
        let (id, leaf_q, pubkey_b3) = if schema_str == BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA {
            let env: UntrustedBoundaryPackageLmsEnvelope = serde_json::from_value(parsed_val).map_err(|e| werr("E_WITNESS_PACKAGE_PARSE", format!("LMS envelope decode: {e}")))?;
            let (i, q, pk) = verify_lms_boundary_envelope(&env, pubkey)?;
            (VerifiedPackageIdentity { spec_id: i.spec_id, contract_id: i.contract_id, abi_id: i.abi_id, so_blake3: i.so_blake3, symbol_text_blake3: i.symbol_text_blake3 }, q, pk)
        } else {
            let env: UntrustedBoundaryPackageLmsEnvelopeV2 = serde_json::from_value(parsed_val).map_err(|e| werr("E_WITNESS_PACKAGE_PARSE", format!("LMS v2 decode: {e}")))?;
            let (i, q, pk) = verify_lms_boundary_envelope_v2(&env, pubkey)?;
            (VerifiedPackageIdentity { spec_id: i.spec_id, contract_id: i.contract_id, abi_id: i.abi_id, so_blake3: i.so_blake3, symbol_text_blake3: i.symbol_text_blake3 }, q, pk)
        };
        req_so!(actual_so_b3 == id.so_blake3, "E_WITNESS_SO_DIGEST_MISMATCH", ".so BLAKE3 != LMS-signed");
        let audited = audit_so_exec_zero_unverified(so_bytes, symbol_override, Some(&id.symbol_text_blake3))?;
        return Ok((schema_str, id, audited, leaf_q, pubkey_b3));
    }

    req_so!(schema_str == BOUNDARY_PACKAGE_SCHEMA, "E_WITNESS_PACKAGE_SCHEMA", format!("unsupported schema `{schema_str}`"));
    let UntrustedBoundaryManifest {
        schema, admission_status, trust_role, fn_name, so_filename, header_filename, alloc_map_filename, spec_id, contract_id, abi_id,
        dossier_blake3, ssa_blake3, merkle_v2_blake3, so_blake3, so_size_bytes, symbol_vaddr, symbol_text_len, symbol_text_blake3,
        alloc_map_blake3, header_blake3, static_stack_bound_bytes, frame_bytes, saved_callee_regs, elf_security, impl_cert_blake3,
        pcc_admission, payload_blake3, keyed_mac_blake3, export_aliases,
    } = serde_json::from_value(parsed_val).map_err(|e| werr("E_WITNESS_PACKAGE_PARSE", format!("boundary-package/v1 decode: {e}")))?;
    req_so!(schema == BOUNDARY_PACKAGE_SCHEMA && admission_status == TRIPLE_KERNEL_ADMITTED_STATUS, "E_WITNESS_PACKAGE_UNADMITTED", "manifest unadmitted");
    req_so!(!trust_role.trim().is_empty() && frame_bytes <= static_stack_bound_bytes && saved_callee_regs.iter().all(|r| !r.trim().is_empty()), "E_WITNESS_PACKAGE_PARSE", "invalid manifest metadata/bounds");
    req_so!(symbol_override.is_none_or(|s| s == fn_name), "E_WITNESS_SYMBOL_MISMATCH", "--symbol != fn_name");
    req_so!(so_size_bytes == so_bytes.len(), "E_WITNESS_SO_SIZE_MISMATCH", "so_size_bytes mismatch");
    req_so!(actual_so_b3 == decode_strict_hex_32(&so_blake3, "so_blake3")?, "E_WITNESS_SO_DIGEST_MISMATCH", ".so BLAKE3 mismatch");
    let manifest_sym_b3 = decode_strict_hex_32(&symbol_text_blake3, "symbol_text_blake3")?;
    let audited = audit_so_exec_zero_unverified(so_bytes, Some(&fn_name), Some(&manifest_sym_b3))?;
    req_so!(audited.exec_vaddr == symbol_vaddr && audited.verified_text_bytes == symbol_text_len, "E_WITNESS_SYMBOL_MISMATCH", "symbol vaddr/len mismatch");
    let UntrustedElfSecuritySummary { elf_type, wx_clean, pt_load_count, dt_needed_count, dt_init_present, dt_fini_present, dt_textrel_present, dt_reloc_present } = elf_security;
    req_so!(elf_type == "ET_DYN" && wx_clean && pt_load_count == audited.pt_load_count && dt_needed_count == 0 && !dt_init_present && !dt_fini_present && !dt_textrel_present && !dt_reloc_present, "E_WITNESS_ELF_SECURITY_MISMATCH", "manifest elf_security mismatch");
    let impl_cert_hex = impl_cert_blake3.ok_or_else(|| werr("E_WITNESS_PACKAGE_UNADMITTED", "missing `impl_cert_blake3`"))?;
    let UntrustedBoundaryPccAdmission {
        receipt_schema, subject_kind, trust_model, nanoda_stack_size_bytes, stmt_blake3, semantics_blake3, pcc_receipt_filename, pcc_receipt_blake3,
        release_receipt_blake3, release_receipt, lms_envelope_filename, lms_envelope_blake3, lms_pubkey_hex, lms_leaf_index_q, lms_envelope,
    } = pcc_admission.ok_or_else(|| werr("E_WITNESS_PACKAGE_UNADMITTED", "missing `pcc_admission`"))?;
    for (n, f) in [(&so_filename, "so_filename"), (&header_filename, "header_filename"), (&alloc_map_filename, "alloc_map_filename"), (&pcc_receipt_filename, "pcc_receipt_filename"), (&lms_envelope_filename, "lms_envelope_filename")] {
        req_so!(!(n.is_empty() || n.contains('/') || n.contains('\\') || n.contains("..") || n.contains('\0')), "E_WITNESS_PACKAGE_PARSE", format!("unsafe filename `{n}` in `{f}`"));
    }
    for (h, f) in [(&ssa_blake3, "ssa_blake3"), (&alloc_map_blake3, "alloc_map_blake3"), (&header_blake3, "header_blake3"), (&payload_blake3, "payload_blake3"), (&keyed_mac_blake3, "keyed_mac_blake3"), (&stmt_blake3, "stmt_blake3"), (&semantics_blake3, "semantics_blake3"), (&pcc_receipt_blake3, "pcc_receipt_blake3"), (&lms_envelope_blake3, "lms_envelope_blake3")] { let _ = decode_strict_hex_32(h, f)?; }
    req_so!(receipt_schema == RELEASE_RECEIPT_SCHEMA, "E_RELEASE_RECEIPT_SCHEMA", "receipt_schema mismatch");
    req_so!(!subject_kind.trim().is_empty(), "E_WITNESS_PACKAGE_PARSE", "subject_kind empty");
    req_so!(lms_pubkey_hex == pubkey.to_hex(), "E_WITNESS_LMS_PUBKEY_MISMATCH", "lms_pubkey_hex mismatch");
    req_so!(trust_model == RELEASE_TRUST_MODEL && nanoda_stack_size_bytes == RELEASE_NANODA_STACK_BYTES, "E_WITNESS_PACKAGE_TRUST_MODEL", "pcc_admission policy mismatch");
    let recomputed_cert = compute_impl_cert_blake3(&abi_id, &so_blake3, &symbol_text_blake3, &ssa_blake3, &merkle_v2_blake3, &release_receipt_blake3);
    req_so!(recomputed_cert == impl_cert_hex && export_aliases.iter().all(|(k, v)| !k.trim().is_empty() && v == &impl_cert_hex), "E_WITNESS_IMPL_CERT_MISMATCH", "impl_cert_blake3/export_aliases mismatch");
    let (inputs, leaf_q, pubkey_b3) = verify_lms_boundary_envelope(&lms_envelope, pubkey)?;
    req_so!(leaf_q == lms_leaf_index_q, "E_WITNESS_LMS_LEAF_MISMATCH", "lms_leaf_index_q mismatch");
    let expected_inputs = BoundaryPackageSigningInputs {
        spec_id: decode_strict_hex_32(&spec_id, "spec_id")?, contract_id: decode_strict_hex_32(&contract_id, "contract_id")?, abi_id: decode_strict_hex_32(&abi_id, "abi_id")?,
        dossier_blake3: decode_strict_hex_32(&dossier_blake3, "dossier_blake3")?, so_blake3: actual_so_b3, impl_cert_blake3: decode_strict_hex_32(&impl_cert_hex, "impl_cert_blake3")?,
        merkle_v2_blake3: decode_strict_hex_32(&merkle_v2_blake3, "merkle_v2_blake3")?, static_stack_bound_bytes: u64::try_from(static_stack_bound_bytes).map_err(|_| werr("E_WITNESS_PACKAGE_PARSE", "stack bound"))?,
        receipt_blake3: decode_strict_hex_32(&release_receipt_blake3, "release_receipt_blake3")?, symbol_text_blake3: manifest_sym_b3, claim_id: inputs.claim_id,
    };
    req_so!(inputs == expected_inputs, "E_WITNESS_LMS_BINDING_MISMATCH", "LMS envelope disagrees with manifest/.so");
    let untrusted_rcpt: UntrustedReceipt = serde_json::from_value(release_receipt).map_err(|e| werr("E_WITNESS_RECEIPT_PARSE", format!("release_receipt decode: {e}")))?;
    let validated_rcpt = untrusted_rcpt.revalidate_against(&ReleasePolicy::pinned_435(), manifest_sym_b3, inputs.claim_id).map_err(WitnessCheckError::from_denial)?;
    req_so!(validated_rcpt.receipt_blake3() == release_receipt_blake3 && validated_rcpt.subject_kind() == subject_kind, "E_WITNESS_RECEIPT_MISMATCH", "validated receipt mismatch");
    Ok((schema_str, VerifiedPackageIdentity { spec_id: inputs.spec_id, contract_id: inputs.contract_id, abi_id: inputs.abi_id, so_blake3: inputs.so_blake3, symbol_text_blake3: inputs.symbol_text_blake3 }, audited, leaf_q, pubkey_b3))
}

pub fn run_verify_package_so_cli(rest: &[String]) -> Result<VerifiedPackageSoWitness, WitnessCheckError> {
    crate::check_flag_allowlist(rest, "verify-package-so", &["--so", "--manifest", "--lms-pubkey-hex", "--symbol"], &[])?;
    let opt = |f: &str| cli_arg_val_checked(rest, f).map_err(|e| werr("E_USAGE", e.message));
    let req = |f: &str| opt(f)?.ok_or_else(|| werr("E_USAGE", format!("verify-package-so requires {f} <VALUE>")));
    let so_bytes = fs::read(req("--so")?).map_err(|e| werr("E_IO", format!("failed reading .so: {e}")))?;
    let raw_manifest = fs::read_to_string(req("--manifest")?).map_err(|e| werr("E_IO", format!("failed reading manifest: {e}")))?;
    verify_package_so_bytes(&so_bytes, &raw_manifest, &parse_lms_pubkey_hex(&req("--lms-pubkey-hex")?)?, opt("--symbol")?.as_deref())
}
