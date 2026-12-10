#![forbid(unsafe_code)]
//! Pure zero-`unsafe` static `.so` + SP 800-208 LMS boundary-package verifier.
//! Never calls `dlopen`, `mmap`, or executes the shared object.

use std::collections::{BTreeMap, BTreeSet};

use noble_pcc::loader_image::{DynamicCarrier, LoaderImage};
use noble_pcc::pqc_lms::{
    encode_hex, verify_lms_signature, LmsPublicKey, LmsSignature,
    LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
};
use noble_pcc::release::{
    ReleasePolicy, UntrustedReceipt, RELEASE_NANODA_STACK_BYTES, RELEASE_RECEIPT_SCHEMA,
    RELEASE_TRUST_MODEL,
};
use noble_pcc_core::elf64_loader::{
    parse_elf64_header, read_u16_le, read_u32_le, read_u64_le, PtLoadEntry, ELF64_PHENTSIZE,
    ET_DYN, PF_R, PF_W, PF_X,
};
use serde::{Deserialize, Serialize};

use crate::live_replay_so::{LIVE_OPTION_B_DUAL_KERNEL_MODE, LIVE_REPLAYED_VERIFIED_STATUS};
use crate::multisym_so::{VerifiedSymbolReceiptsSummary, OFFLINE_SYMBOL_RECEIPTS_MODE, SYMBOL_RECEIPTS_ADMITTED_STATUS};
use crate::{decode_strict_hex_32, parse_strict_json, werr, WitnessCheckError, OFFLINE_FORMAT_VALIDATED_STATUS, OFFLINE_STRUCTURAL_MODE};

pub const BOUNDARY_PACKAGE_SCHEMA: &str = "boundary-package/v1";
pub const UNVERIFIED_BUILD_ARTIFACT_STATUS: &str = "unverified-build-artifact";
pub const TRIPLE_KERNEL_ADMITTED_STATUS: &str = "triple-kernel-admitted";
pub const IMPL_CERT_DOMAIN: &str = "noble-impl-cert/v1";
pub const BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN: &str = "noble-lms-boundary-package/v1";
pub const BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA: &str = "noble-lms-boundary-package-envelope/v1";

const MAX_BOUNDARY_TEXT_BYTES: usize = 262_144; const MAX_BOUNDARY_EXEC_PADDING_BYTES: usize = 63;
const MAX_DYNSYM_ENTRIES: u32 = 65_536; const ELF64_SYM_SIZE: u64 = 24;
const STB_GLOBAL: u8 = 1; const STT_FUNC: u8 = 2; const STT_GNU_IFUNC: u8 = 10;
const PT_DYNAMIC: u32 = 2; const PT_INTERP: u32 = 3; const PT_TLS: u32 = 7; const PT_GNU_STACK: u32 = 0x6474_e551;

const DT_NULL: i64 = 0; const DT_NEEDED: i64 = 1; const DT_PLTRELSZ: i64 = 2; const DT_PLTGOT: i64 = 3;
const DT_HASH: i64 = 4; const DT_STRTAB: i64 = 5; const DT_SYMTAB: i64 = 6; const DT_RELA: i64 = 7;
const DT_STRSZ: i64 = 10; const DT_SYMENT: i64 = 11; const DT_INIT: i64 = 12; const DT_FINI: i64 = 13;
const DT_REL: i64 = 17; const DT_PLTREL: i64 = 20; const DT_TEXTREL: i64 = 22; const DT_JMPREL: i64 = 23;
const DT_BIND_NOW: i64 = 24; const DT_INIT_ARRAY: i64 = 25; const DT_FINI_ARRAY: i64 = 26;
const DT_INIT_ARRAYSZ: i64 = 27; const DT_FINI_ARRAYSZ: i64 = 28; const DT_FLAGS: i64 = 30;
const DT_PREINIT_ARRAY: i64 = 32; const DT_PREINIT_ARRAYSZ: i64 = 33; const DT_RELRSZ: i64 = 35;
const DT_RELR: i64 = 36; const DT_RELRENT: i64 = 37; const DT_GNU_CONFLICT: i64 = 0x6fff_fef8;
const DT_GNU_LIBLIST: i64 = 0x6fff_fef9; const DT_DEPAUDIT: i64 = 0x6fff_fefb; const DT_AUDIT: i64 = 0x6fff_fefc;
const DT_AUXILIARY: i64 = 0x7fff_fffd; const DT_FILTER: i64 = 0x7fff_ffff; const DF_TEXTREL: u64 = 0x4;

fn validate_safe_filename(name: &str, field: &str) -> Result<(), WitnessCheckError> {
    if name.is_empty() || name.contains('/') || name.contains('\\') || name.contains("..") || name.contains('\0') {
        return Err(werr("E_WITNESS_PACKAGE_PARSE", format!("unsafe filename `{name}` in `{field}`")));
    }
    Ok(())
}

/// Compute canonical `"noble-impl-cert/v1"` digest binding Layer 3 `abi_id`, `.so`, symbol text,
/// canonical SSA, Merkle v2 node hash, and triple-kernel `ReleaseReceipt` digest.
pub fn compute_impl_cert_blake3(abi_id: &str, so_blake3: &str, symbol_text_blake3: &str, ssa_blake3: &str, merkle_v2_blake3: &str, release_receipt_blake3: &str) -> String {
    let mut h = blake3::Hasher::new();
    h.update(IMPL_CERT_DOMAIN.as_bytes());
    h.update(&[0u8]);
    for part in [abi_id, so_blake3, symbol_text_blake3, ssa_blake3, merkle_v2_blake3, release_receipt_blake3] {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part.as_bytes());
        h.update(&[0u8]);
    }
    h.finalize().to_hex().to_string()
}

/// All 11 fields cryptographically bound by `"noble-lms-boundary-package/v1"`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundaryPackageSigningInputs {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub dossier_blake3: [u8; 32],
    pub so_blake3: [u8; 32],
    pub impl_cert_blake3: [u8; 32],
    pub merkle_v2_blake3: [u8; 32],
    pub static_stack_bound_bytes: u64,
    pub receipt_blake3: [u8; 32],
    pub symbol_text_blake3: [u8; 32],
    pub claim_id: [u8; 32],
}

/// Canonical 368-byte `"noble-lms-boundary-package/v1"` signing message (ZERO `..` wildcards).
pub fn canonical_boundary_package_signing_message(inputs: &BoundaryPackageSigningInputs) -> Vec<u8> {
    let BoundaryPackageSigningInputs {
        spec_id, contract_id, abi_id, dossier_blake3, so_blake3, impl_cert_blake3,
        merkle_v2_blake3, static_stack_bound_bytes, receipt_blake3, symbol_text_blake3, claim_id,
    } = *inputs;
    let mut msg = Vec::with_capacity(BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN.len().saturating_add(339));
    msg.extend_from_slice(BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN.as_bytes());
    for part in [&spec_id, &contract_id, &abi_id, &dossier_blake3, &so_blake3, &impl_cert_blake3, &merkle_v2_blake3] {
        msg.push(0u8);
        msg.extend_from_slice(part);
    }
    msg.push(0u8);
    msg.extend_from_slice(&static_stack_bound_bytes.to_le_bytes());
    for part in [&receipt_blake3, &symbol_text_blake3, &claim_id] {
        msg.push(0u8);
        msg.extend_from_slice(part);
    }
    msg
}

/// Untrusted JSON wire representation of a `"noble-lms-boundary-package/v1"` LMS envelope.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedBoundaryPackageLmsEnvelope {
    pub schema: String,
    pub signature_kind: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub dossier_blake3: String,
    pub so_blake3: String,
    pub impl_cert_blake3: String,
    pub merkle_v2_blake3: String,
    pub static_stack_bound_bytes: u64,
    pub receipt_blake3: String,
    pub symbol_text_blake3: String,
    pub claim_id: String,
    pub lms_signature_hex: String,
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

/// Sealed static `.so` verification verdict (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedPackageSoWitness {
    status: &'static str,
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
    exec_pt_load_count: usize,
    wx_clean: bool,
    dt_needed_count: usize,
    lms_leaf_index_q: u32,
    lms_pubkey_blake3: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    symbol_receipts: Option<VerifiedSymbolReceiptsSummary>,
}

impl VerifiedPackageSoWitness {
    pub const fn status(&self) -> &'static str { self.status }
    pub const fn admitted(&self) -> bool { self.admitted }
    pub const fn verified(&self) -> bool { self.verified }
    pub const fn live_replayed(&self) -> bool { self.live_replayed }
    pub const fn independent_kernel_verified(&self) -> bool { self.independent_kernel_verified }
    pub const fn verification_mode(&self) -> &'static str { self.verification_mode }
    pub fn so_blake3(&self) -> &str { &self.so_blake3 }
    pub fn artifact_blake3(&self) -> &str { &self.artifact_blake3 }
    pub const fn unverified_text_bytes(&self) -> u64 { self.unverified_text_bytes }
    pub const fn verified_text_bytes(&self) -> usize { self.verified_text_bytes }
    pub const fn lms_leaf_index_q(&self) -> u32 { self.lms_leaf_index_q }
    pub fn symbol_receipts(&self) -> Option<&VerifiedSymbolReceiptsSummary> { self.symbol_receipts.as_ref() }
}

pub(crate) struct AuditedSoExec {
    pub(crate) verified_text_bytes: usize,
    pub(crate) trailing_padding_bytes: usize,
    pub(crate) exec_vaddr: u64,
    pub(crate) pt_load_count: usize,
    pub(crate) dt_needed_count: usize,
    pub(crate) exported_symbols: BTreeMap<String, ([u8; 32], usize, u64)>,
}

struct DynSymMeta {
    dt_needed: usize,
    dt_hash: u64,
    dt_strtab: u64,
    dt_symtab: u64,
    dt_strsz: u64,
}

fn map_vaddr_range_in_pt_loads<'a>(
    so_bytes: &'a [u8],
    pt_loads: &[PtLoadEntry],
    vaddr: u64,
    size: u64,
    label: &str,
) -> Result<&'a [u8], WitnessCheckError> {
    let vaddr_end = vaddr.checked_add(size).ok_or_else(|| werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", format!("{label} vaddr+size overflow")))?;
    for seg in pt_loads {
        let seg_file_end = seg.p_vaddr.checked_add(seg.p_filesz).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PT_LOAD vaddr+filesz overflow"))?;
        if vaddr >= seg.p_vaddr && vaddr_end <= seg_file_end {
            if (seg.p_flags & PF_R) == 0 || (seg.p_flags & PF_X) != 0 {
                return Err(werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", format!("covering PT_LOAD for {label} has invalid flags 0x{:x}", seg.p_flags)));
            }
            let mapped_off = seg.p_offset.checked_add(vaddr.saturating_sub(seg.p_vaddr)).and_then(|v| usize::try_from(v).ok())
                .ok_or_else(|| werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", format!("{label} mapped offset overflow")))?;
            let len = usize::try_from(size).map_err(|_| werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", format!("{label} size overflow")))?;
            let mapped_end = mapped_off.checked_add(len).filter(|&e| e <= so_bytes.len())
                .ok_or_else(|| werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", format!("{label} mapped slice OOB")))?;
            return Ok(&so_bytes[mapped_off..mapped_end]);
        }
    }
    Err(werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", format!("{label} range [0x{vaddr:x}, 0x{vaddr_end:x}) is not file-backed by any PT_LOAD")))
}

fn set_unique_dt(slot: &mut Option<u64>, val: u64, name: &str) -> Result<(), WitnessCheckError> {
    if slot.replace(val).is_some() {
        return Err(werr("E_WITNESS_ELF_DYNAMIC", format!("duplicate {name} entry in PT_DYNAMIC")));
    }
    Ok(())
}

fn audit_pt_dynamic(so_bytes: &[u8], phoff: usize, phnum: usize, pt_loads: &[PtLoadEntry]) -> Result<DynSymMeta, WitnessCheckError> {
    let (mut pt_dynamic_count, mut gnu_stack_count, mut dt_needed) = (0usize, 0usize, 0usize);
    let (mut dt_hash, mut dt_strtab, mut dt_symtab, mut dt_strsz, mut dt_syment) = (None, None, None, None, None);
    for idx in 0..phnum {
        let base = idx.checked_mul(usize::from(ELF64_PHENTSIZE)).and_then(|o| phoff.checked_add(o))
            .ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PHDR overflow"))?;
        let p_type = read_u32_le(so_bytes, base).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PHDR truncated"))?;
        let p_flags = read_u32_le(so_bytes, base.saturating_add(4)).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PHDR flags truncated"))?;
        if p_type == PT_INTERP { return Err(werr("E_WITNESS_ELF_INTERP_FORBIDDEN", "ELF contains forbidden PT_INTERP program header")); }
        if p_type == PT_TLS { return Err(werr("E_WITNESS_ELF_TLS_FORBIDDEN", "ELF contains forbidden PT_TLS program header")); }
        if p_type == PT_GNU_STACK {
            if (p_flags & PF_X) != 0 { return Err(werr("E_WITNESS_ELF_EXEC_STACK_FORBIDDEN", format!("PT_GNU_STACK has forbidden PF_X (0x{p_flags:x})"))); }
            gnu_stack_count = gnu_stack_count.saturating_add(1);
            continue;
        }
        if p_type != PT_DYNAMIC { continue; }
        pt_dynamic_count = pt_dynamic_count.saturating_add(1);
        if pt_dynamic_count > 1 { return Err(werr("E_WITNESS_ELF_PHDR", "ELF contains multiple PT_DYNAMIC program headers")); }
        let p_off_u64 = read_u64_le(so_bytes, base.saturating_add(8)).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PT_DYNAMIC offset"))?;
        let p_vaddr = read_u64_le(so_bytes, base.saturating_add(16)).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PT_DYNAMIC vaddr"))?;
        let p_filesz = read_u64_le(so_bytes, base.saturating_add(32)).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PT_DYNAMIC filesz"))?;
        let p_memsz = read_u64_le(so_bytes, base.saturating_add(40)).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PT_DYNAMIC memsz"))?;
        if p_memsz != p_filesz { return Err(werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", format!("PT_DYNAMIC p_memsz ({p_memsz}) != p_filesz ({p_filesz})"))); }
        if p_filesz < 16 || !p_filesz.is_multiple_of(16) { return Err(werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", format!("PT_DYNAMIC p_filesz ({p_filesz}) invalid"))); }
        let p_off = usize::try_from(p_off_u64).map_err(|_| werr("E_WITNESS_ELF_PHDR", "PT_DYNAMIC offset overflow"))?;
        let p_sz = usize::try_from(p_filesz).map_err(|_| werr("E_WITNESS_ELF_PHDR", "PT_DYNAMIC filesz overflow"))?;
        let end = p_off.checked_add(p_sz).filter(|&e| e <= so_bytes.len()).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PT_DYNAMIC OOB"))?;
        let raw_dyn_slice = &so_bytes[p_off..end];
        // Invariant #9: PT_DYNAMIC raw file slice MUST equal PT_LOAD-mapped bytes at p_vaddr.
        if map_vaddr_range_in_pt_loads(so_bytes, pt_loads, p_vaddr, p_filesz, "PT_DYNAMIC")? != raw_dyn_slice {
            return Err(werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", "PT_DYNAMIC file slice disagrees with PT_LOAD-mapped bytes at p_vaddr"));
        }
        let (mut cur, mut saw_dt_null) = (0usize, false);
        while cur.saturating_add(16) <= raw_dyn_slice.len() {
            let tag = i64::from_le_bytes(read_u64_le(raw_dyn_slice, cur).ok_or_else(|| werr("E_WITNESS_ELF_DYNAMIC", "truncated DT"))?.to_le_bytes());
            let d_val = read_u64_le(raw_dyn_slice, cur.saturating_add(8)).ok_or_else(|| werr("E_WITNESS_ELF_DYNAMIC", "truncated DT val"))?;
            cur = cur.saturating_add(16);
            if tag == DT_NULL { saw_dt_null = true; break; }
            match tag {
                DT_NEEDED => dt_needed = dt_needed.saturating_add(1),
                DT_HASH => set_unique_dt(&mut dt_hash, d_val, "DT_HASH")?,
                DT_STRTAB => set_unique_dt(&mut dt_strtab, d_val, "DT_STRTAB")?,
                DT_SYMTAB => set_unique_dt(&mut dt_symtab, d_val, "DT_SYMTAB")?,
                DT_STRSZ => set_unique_dt(&mut dt_strsz, d_val, "DT_STRSZ")?,
                DT_SYMENT => set_unique_dt(&mut dt_syment, d_val, "DT_SYMENT")?,
                DT_FLAGS if (d_val & DF_TEXTREL) != 0 => return Err(werr("E_WITNESS_ELF_DYNAMIC_FORBIDDEN", format!("forbidden DT_FLAGS DF_TEXTREL (0x{d_val:x})"))),
                DT_PLTRELSZ | DT_PLTGOT | DT_RELA | DT_INIT | DT_FINI | DT_REL | DT_PLTREL | DT_TEXTREL | DT_JMPREL | DT_BIND_NOW
                | DT_INIT_ARRAY | DT_FINI_ARRAY | DT_INIT_ARRAYSZ | DT_FINI_ARRAYSZ | DT_PREINIT_ARRAY | DT_PREINIT_ARRAYSZ
                | DT_RELRSZ | DT_RELR | DT_RELRENT | DT_GNU_CONFLICT | DT_GNU_LIBLIST | DT_DEPAUDIT | DT_AUDIT | DT_AUXILIARY | DT_FILTER => {
                    return Err(werr("E_WITNESS_ELF_DYNAMIC_FORBIDDEN", format!("forbidden dynamic tag {tag} (0x{tag:x})")));
                }
                _ => {}
            }
        }
        if !saw_dt_null { return Err(werr("E_WITNESS_ELF_DYNAMIC", "PT_DYNAMIC exhausted without DT_NULL")); }
    }
    if pt_dynamic_count != 1 { return Err(werr("E_WITNESS_ELF_PHDR", format!("expected 1 PT_DYNAMIC, found {pt_dynamic_count}"))); }
    if gnu_stack_count != 1 { return Err(werr("E_WITNESS_ELF_EXEC_STACK_FORBIDDEN", format!("expected 1 non-exec PT_GNU_STACK, found {gnu_stack_count}"))); }
    if dt_needed != 0 { return Err(werr("E_WITNESS_ELF_DYNAMIC_FORBIDDEN", format!("DT_NEEDED count {dt_needed} != 0"))); }
    if dt_syment != Some(ELF64_SYM_SIZE) { return Err(werr("E_WITNESS_ELF_DYNAMIC", format!("DT_SYMENT {:?} != {ELF64_SYM_SIZE}", dt_syment))); }
    let (Some(dt_hash), Some(dt_strtab), Some(dt_symtab), Some(dt_strsz)) = (dt_hash, dt_strtab, dt_symtab, dt_strsz) else {
        return Err(werr("E_WITNESS_ELF_DYNAMIC", "PT_DYNAMIC missing required DT_HASH/DT_STRTAB/DT_SYMTAB/DT_STRSZ"));
    };
    if dt_strsz == 0 { return Err(werr("E_WITNESS_ELF_DYNAMIC", "DT_STRSZ must be > 0")); }
    Ok(DynSymMeta { dt_needed, dt_hash, dt_strtab, dt_symtab, dt_strsz })
}

fn elf_sysv_hash(name: &[u8]) -> u32 {
    let mut h = 0u32;
    for &b in name {
        h = h.wrapping_shl(4).wrapping_add(u32::from(b));
        let g = h & 0xf000_0000;
        if g != 0 { h ^= g >> 24; }
        h &= !g;
    }
    h
}

fn read_dynstr_cstr(dynstr: &[u8], off: u32) -> Result<&str, WitnessCheckError> {
    let start = usize::try_from(off).map_err(|_| werr("E_WITNESS_ELF_DYNSYM", "st_name overflow"))?;
    let tail = dynstr.get(start..).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", format!("st_name 0x{off:x} OOB in DT_STRTAB")))?;
    let nul = tail.iter().position(|&b| b == 0).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "unterminated string in DT_STRTAB"))?;
    std::str::from_utf8(&tail[..nul]).map_err(|_| werr("E_WITNESS_ELF_DYNSYM", "non-UTF8 symbol name in DT_STRTAB"))
}

fn lookup_sysv_hash(
    hash_tbl: &[u8],
    nbucket: u32,
    nchain: u32,
    dynsym: &[u8],
    dynstr: &[u8],
    target: &str,
) -> Result<Option<u32>, WitnessCheckError> {
    let bucket_rem = elf_sysv_hash(target.as_bytes()).checked_rem(nbucket)
        .ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH nbucket == 0"))?;
    let bucket_idx = usize::try_from(bucket_rem).map_err(|_| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH bucket overflow"))?;
    let chains_base = usize::try_from(nbucket).ok().and_then(|n| n.checked_mul(4)).and_then(|n| n.checked_add(8))
        .ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "nbucket overflow"))?;
    let mut cur = read_u32_le(hash_tbl, bucket_idx.saturating_mul(4).saturating_add(8)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH bucket truncated"))?;
    let mut steps = 0u32;
    while cur != 0 {
        if steps >= nchain || cur >= nchain {
            return Err(werr("E_WITNESS_ELF_DYNSYM_HASH", format!("DT_HASH chain cycle or OOB index {cur} >= {nchain}")));
        }
        let sym_off = usize::try_from(cur).map_err(|_| werr("E_WITNESS_ELF_DYNSYM_HASH", "sym idx overflow"))?.saturating_mul(24);
        let st_name = read_u32_le(dynsym, sym_off).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "dynsym truncated"))?;
        if read_dynstr_cstr(dynstr, st_name)? == target { return Ok(Some(cur)); }
        let ch_off = usize::try_from(cur).map_err(|_| werr("E_WITNESS_ELF_DYNSYM_HASH", "chain idx overflow"))?.saturating_mul(4).saturating_add(chains_base);
        cur = read_u32_le(hash_tbl, ch_off).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH chain truncated"))?;
        steps = steps.saturating_add(1);
    }
    Ok(None)
}

fn audit_so_exec_zero_unverified(
    so_bytes: &[u8],
    symbol_name: Option<&str>,
    expected_text_blake3: &[u8; 32],
) -> Result<AuditedSoExec, WitnessCheckError> {
    let ehdr = parse_elf64_header(so_bytes).map_err(|e| werr("E_WITNESS_ELF_HEADER", format!("ELF64 header invalid: {e:?}")))?;
    if ehdr.e_type != ET_DYN { return Err(werr("E_WITNESS_ELF_TYPE", format!("expected ET_DYN, got {}", ehdr.e_type))); }
    let loader_img = LoaderImage::<DynamicCarrier>::from_bytes(so_bytes.to_vec(), 0)
        .map_err(|e| werr("E_WITNESS_LOADER_IMAGE", format!("LoaderImage<DynamicCarrier> rejected .so: {e}")))?;
    let phoff = usize::try_from(ehdr.e_phoff).map_err(|_| werr("E_WITNESS_ELF_PHDR", "e_phoff overflow"))?;
    let pt_loads = loader_img.pt_loads();
    let dyn_meta = audit_pt_dynamic(so_bytes, phoff, usize::from(ehdr.e_phnum), pt_loads)?;

    let exec_segs: Vec<_> = pt_loads.iter().filter(|s| (s.p_flags & PF_X) != 0).collect();
    if exec_segs.len() != 1 { return Err(werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", format!("expected 1 PF_X PT_LOAD, found {}", exec_segs.len()))); }
    let seg = exec_segs[0];
    if (seg.p_flags & PF_W) != 0 { return Err(werr("E_WITNESS_ELF_WX_VIOLATION", "PF_X PT_LOAD violates W^X")); }
    if seg.p_memsz != seg.p_filesz { return Err(werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "PF_X non-file-backed bytes")); }
    let filesz = usize::try_from(seg.p_filesz).map_err(|_| werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "p_filesz overflow"))?;
    let off = usize::try_from(seg.p_offset).map_err(|_| werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "p_offset overflow"))?;
    let end = off.checked_add(filesz).filter(|&e| e <= so_bytes.len()).ok_or_else(|| werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "PF_X OOB"))?;
    let exec_slice = &so_bytes[off..end];
    let exec_end_vaddr = seg.p_vaddr.checked_add(seg.p_filesz).ok_or_else(|| werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "PF_X vaddr overflow"))?;

    // Map and audit DT_STRTAB, DT_HASH, and DT_SYMTAB strictly from PT_LOAD-mapped bytes (Invariants #9 & #10).
    let dynstr = map_vaddr_range_in_pt_loads(so_bytes, pt_loads, dyn_meta.dt_strtab, dyn_meta.dt_strsz, "DT_STRTAB")?;
    if dynstr.first() != Some(&0u8) { return Err(werr("E_WITNESS_ELF_DYNSYM", "DT_STRTAB must begin with NUL byte")); }
    let hash_hdr = map_vaddr_range_in_pt_loads(so_bytes, pt_loads, dyn_meta.dt_hash, 8, "DT_HASH")?;
    let nbucket = read_u32_le(hash_hdr, 0).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH nbucket"))?;
    let nchain = read_u32_le(hash_hdr, 4).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH nchain"))?;
    if nbucket == 0 || nchain < 2 || nchain > MAX_DYNSYM_ENTRIES {
        return Err(werr("E_WITNESS_ELF_DYNSYM_HASH", format!("invalid DT_HASH nbucket={nbucket} nchain={nchain}")));
    }
    let hash_bytes = u64::from(nbucket).checked_add(u64::from(nchain)).and_then(|n| n.checked_add(2)).and_then(|n| n.checked_mul(4))
        .ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH size overflow"))?;
    let hash_tbl = map_vaddr_range_in_pt_loads(so_bytes, pt_loads, dyn_meta.dt_hash, hash_bytes, "DT_HASH")?;
    let hash_entries = u64::from(nbucket).checked_add(u64::from(nchain)).and_then(|v| usize::try_from(v).ok())
        .ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH len overflow"))?;
    for i in 0..hash_entries {
        let v = read_u32_le(hash_tbl, i.saturating_mul(4).saturating_add(8)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH truncated"))?;
        if v >= nchain { return Err(werr("E_WITNESS_ELF_DYNSYM_HASH", format!("DT_HASH entry {i} index {v} >= nchain {nchain}"))); }
    }
    let symtab_bytes = u64::from(nchain).checked_mul(ELF64_SYM_SIZE).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "DT_SYMTAB size overflow"))?;
    let dynsym = map_vaddr_range_in_pt_loads(so_bytes, pt_loads, dyn_meta.dt_symtab, symtab_bytes, "DT_SYMTAB")?;
    if !dynsym[..24].iter().all(|&b| b == 0) { return Err(werr("E_WITNESS_ELF_DYNSYM", "STN_UNDEF dynsym[0] must be all zero")); }

    let mut func_ranges: Vec<(usize, usize)> = Vec::with_capacity(usize::try_from(nchain).unwrap_or(0));
    let mut exported_symbols: BTreeMap<String, ([u8; 32], usize, u64)> = BTreeMap::new();
    let mut seen_names: BTreeSet<&str> = BTreeSet::new();
    let mut selected_sym: Option<(u64, usize, usize)> = None;
    for idx in 1..nchain {
        let base = usize::try_from(idx).map_err(|_| werr("E_WITNESS_ELF_DYNSYM", "sym idx overflow"))?.saturating_mul(24);
        let st_name = read_u32_le(dynsym, base).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "st_name"))?;
        let st_info = dynsym[base.saturating_add(4)];
        let st_shndx = read_u16_le(dynsym, base.saturating_add(6)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "st_shndx"))?;
        let st_value = read_u64_le(dynsym, base.saturating_add(8)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "st_value"))?;
        let st_size = read_u64_le(dynsym, base.saturating_add(16)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "st_size"))?;
        let (st_bind, st_type) = (st_info >> 4, st_info & 0xf);
        if st_type == STT_GNU_IFUNC {
            return Err(werr("E_WITNESS_ELF_IFUNC_FORBIDDEN", format!("dynsym[{idx}] uses forbidden STT_GNU_IFUNC (10)")));
        }
        let sym_str = read_dynstr_cstr(dynstr, st_name)?;
        if st_shndx == 0 {
            return Err(werr("E_WITNESS_ELF_SYMBOL_BOUNDS", format!("dynsym[{idx}] (`{sym_str}`) is undefined (SHN_UNDEF)")));
        }
        if st_type == STT_FUNC {
            if st_bind != STB_GLOBAL || sym_str.is_empty() {
                return Err(werr("E_WITNESS_ELF_SYMBOL_BOUNDS", format!("dynsym[{idx}] (`{sym_str}`) must be named STB_GLOBAL STT_FUNC")));
            }
            if st_size == 0 || st_size > MAX_BOUNDARY_TEXT_BYTES as u64 {
                return Err(werr("E_WITNESS_ELF_SYMBOL_BOUNDS", format!("STT_FUNC `{sym_str}` has invalid st_size={st_size}")));
            }
            let sym_end = st_value.checked_add(st_size).ok_or_else(|| werr("E_WITNESS_ELF_SYMBOL_BOUNDS", format!("STT_FUNC `{sym_str}` st_value+st_size overflow")))?;
            if st_value < seg.p_vaddr || sym_end > exec_end_vaddr {
                return Err(werr("E_WITNESS_ELF_SYMBOL_BOUNDS", format!("STT_FUNC `{sym_str}` [0x{st_value:x}, 0x{sym_end:x}) outside PF_X [0x{:x}, 0x{exec_end_vaddr:x})", seg.p_vaddr)));
            }
            if !seen_names.insert(sym_str) {
                return Err(werr("E_WITNESS_ELF_DYNSYM", format!("duplicate exported STT_FUNC symbol `{sym_str}`")));
            }
            if lookup_sysv_hash(hash_tbl, nbucket, nchain, dynsym, dynstr, sym_str)? != Some(idx) {
                return Err(werr("E_WITNESS_ELF_DYNSYM_HASH", format!("DT_HASH lookup mismatch for `{sym_str}` (expected dynsym[{idx}])")));
            }
            let rel_s = usize::try_from(st_value.saturating_sub(seg.p_vaddr)).map_err(|_| werr("E_WITNESS_ELF_SYMBOL_BOUNDS", "rel_start overflow"))?;
            let rel_e = usize::try_from(sym_end.saturating_sub(seg.p_vaddr)).map_err(|_| werr("E_WITNESS_ELF_SYMBOL_BOUNDS", "rel_end overflow"))?;
            if func_ranges.len() < usize::try_from(MAX_DYNSYM_ENTRIES).unwrap_or(0) {
                func_ranges.push((rel_s, rel_e));
                exported_symbols.insert(sym_str.to_string(), (*blake3::hash(&exec_slice[rel_s..rel_e]).as_bytes(), rel_e.saturating_sub(rel_s), st_value));
            }
            if symbol_name == Some(sym_str) { selected_sym = Some((st_value, rel_s, rel_e)); }
        } else if st_value >= seg.p_vaddr && st_value < exec_end_vaddr {
            return Err(werr("E_WITNESS_ELF_SYMBOL_BOUNDS", format!("non-STT_FUNC dynsym[{idx}] (`{sym_str}`, type={st_type}) points inside PF_X")));
        }
    }
    if func_ranges.is_empty() { return Err(werr("E_WITNESS_ELF_DYNSYM", "no exported STT_FUNC symbols in DT_SYMTAB")); }
    func_ranges.sort_unstable();
    let mut merged: Vec<(usize, usize)> = Vec::with_capacity(func_ranges.len());
    for (s, e) in func_ranges {
        if let Some(last) = merged.last_mut() { if s <= last.1 { last.1 = last.1.max(e); continue; } }
        merged.push((s, e));
    }
    let (mut cursor, mut total_pad) = (0usize, 0usize);
    for &(s, e) in &merged {
        let gap = s.saturating_sub(cursor);
        if gap > MAX_BOUNDARY_EXEC_PADDING_BYTES || !exec_slice[cursor..s].iter().all(|&b| matches!(b, 0xCC | 0x90)) {
            return Err(werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", format!("PF_X unverified gap [0x{cursor:x}, 0x{s:x}) ({gap} B)")));
        }
        total_pad = total_pad.saturating_add(gap);
        cursor = e;
    }
    let trailing = exec_slice.len().saturating_sub(cursor);
    if trailing > MAX_BOUNDARY_EXEC_PADDING_BYTES || !exec_slice[cursor..].iter().all(|&b| matches!(b, 0xCC | 0x90)) {
        return Err(werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", format!("PF_X trailing unverified bytes ({trailing} B)")));
    }

    let (verified_text_bytes, trailing_padding_bytes, exec_vaddr) = match symbol_name {
        Some(sym) => {
            let (sym_vaddr, rel_s, rel_e) = selected_sym.ok_or_else(|| werr("E_WITNESS_SYMBOL_EXTRACT", format!("dynamic symbol `{sym}` not found in DT_SYMTAB")))?;
            let sym_slice = &exec_slice[rel_s..rel_e];
            if *blake3::hash(sym_slice).as_bytes() != *expected_text_blake3 {
                return Err(werr("E_WITNESS_SO_TEXT_MISMATCH", "symbol text BLAKE3 != LMS-signed artifact_blake3"));
            }
            (sym_slice.len(), total_pad.saturating_add(trailing), sym_vaddr)
        }
        None => {
            if *blake3::hash(&exec_slice[..cursor]).as_bytes() == *expected_text_blake3 {
                (cursor, trailing, seg.p_vaddr)
            } else if trailing > 0 && *blake3::hash(exec_slice).as_bytes() == *expected_text_blake3 {
                (exec_slice.len(), 0, seg.p_vaddr)
            } else {
                return Err(werr("E_WITNESS_SO_TEXT_MISMATCH", "PF_X bytes do not match LMS-signed artifact_blake3"));
            }
        }
    };
    Ok(AuditedSoExec { verified_text_bytes, trailing_padding_bytes, exec_vaddr, pt_load_count: pt_loads.len(), dt_needed_count: dyn_meta.dt_needed, exported_symbols })
}

fn verify_lms_boundary_envelope(
    envelope: &UntrustedBoundaryPackageLmsEnvelope,
    pubkey: &LmsPublicKey,
) -> Result<(BoundaryPackageSigningInputs, u32, String), WitnessCheckError> {
    let UntrustedBoundaryPackageLmsEnvelope {
        ref schema, ref signature_kind, ref spec_id, ref contract_id, ref abi_id,
        ref dossier_blake3, ref so_blake3, ref impl_cert_blake3, ref merkle_v2_blake3,
        static_stack_bound_bytes, ref receipt_blake3, ref symbol_text_blake3, ref claim_id,
        ref lms_signature_hex,
    } = *envelope;
    if schema != BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA {
        return Err(werr("E_WITNESS_PACKAGE_SCHEMA", format!("unexpected LMS envelope schema `{schema}`")));
    }
    if signature_kind != LMS_DOSSIER_APPROVAL_SIGNATURE_KIND {
        return Err(werr("E_WITNESS_LMS_SIGNATURE_KIND", format!("unexpected LMS signature_kind `{signature_kind}`")));
    }
    let inputs = BoundaryPackageSigningInputs {
        spec_id: decode_strict_hex_32(spec_id, "spec_id")?,
        contract_id: decode_strict_hex_32(contract_id, "contract_id")?,
        abi_id: decode_strict_hex_32(abi_id, "abi_id")?,
        dossier_blake3: decode_strict_hex_32(dossier_blake3, "dossier_blake3")?,
        so_blake3: decode_strict_hex_32(so_blake3, "so_blake3")?,
        impl_cert_blake3: decode_strict_hex_32(impl_cert_blake3, "impl_cert_blake3")?,
        merkle_v2_blake3: decode_strict_hex_32(merkle_v2_blake3, "merkle_v2_blake3")?,
        static_stack_bound_bytes,
        receipt_blake3: decode_strict_hex_32(receipt_blake3, "receipt_blake3")?,
        symbol_text_blake3: decode_strict_hex_32(symbol_text_blake3, "symbol_text_blake3")?,
        claim_id: decode_strict_hex_32(claim_id, "claim_id")?,
    };
    let sig = LmsSignature::from_hex(lms_signature_hex).map_err(|e| werr(e.code, e.message))?;
    let verified = verify_lms_signature(pubkey, &sig, &canonical_boundary_package_signing_message(&inputs))
        .map_err(|e| werr(e.code, e.message))?;
    Ok((inputs, verified.leaf_index_q(), verified.pubkey_blake3().to_string()))
}

pub(crate) fn build_package_verdict(manifest_schema: String, inputs: &BoundaryPackageSigningInputs, audited: AuditedSoExec, lms_leaf_index_q: u32, lms_pubkey_blake3: String, symbol_receipts: Option<VerifiedSymbolReceiptsSummary>) -> VerifiedPackageSoWitness {
    let (status, admitted, verified, verification_mode, live_replayed, independent_kernel_verified) = match symbol_receipts.as_ref() {
        Some(s) if s.live_replayed() => (LIVE_REPLAYED_VERIFIED_STATUS, true, true, LIVE_OPTION_B_DUAL_KERNEL_MODE, true, true),
        Some(_) => (SYMBOL_RECEIPTS_ADMITTED_STATUS, true, true, OFFLINE_SYMBOL_RECEIPTS_MODE, false, false),
        None => (OFFLINE_FORMAT_VALIDATED_STATUS, false, false, OFFLINE_STRUCTURAL_MODE, false, false),
    };
    VerifiedPackageSoWitness {
        status, admitted, verified, verification_mode, live_replayed,
        independent_kernel_verified, static_only_no_dlopen: true,
        manifest_schema, spec_id: encode_hex(&inputs.spec_id), contract_id: encode_hex(&inputs.contract_id),
        abi_id: encode_hex(&inputs.abi_id), so_blake3: encode_hex(&inputs.so_blake3),
        artifact_blake3: encode_hex(&inputs.symbol_text_blake3), unverified_text_bytes: 0,
        verified_text_bytes: audited.verified_text_bytes, trailing_padding_bytes: audited.trailing_padding_bytes,
        exec_pt_load_count: 1, wx_clean: true, dt_needed_count: audited.dt_needed_count,
        lms_leaf_index_q, lms_pubkey_blake3, symbol_receipts,
    }
}

/// Pure static zero-`unsafe` verification of a `noble-package` `.so` against either a full
/// `boundary-package/v1` manifest or a detached `noble-lms-boundary-package-envelope/v1`.
pub fn verify_package_so_bytes(so_bytes: &[u8], manifest_json: &str, pubkey: &LmsPublicKey, symbol_override: Option<&str>) -> Result<VerifiedPackageSoWitness, WitnessCheckError> {
    let (schema_str, inputs, audited, leaf_q, pubkey_b3) = verify_package_so_base(so_bytes, manifest_json, pubkey, symbol_override)?;
    Ok(build_package_verdict(schema_str, &inputs, audited, leaf_q, pubkey_b3, None))
}

pub(crate) fn verify_package_so_base(so_bytes: &[u8], manifest_json: &str, pubkey: &LmsPublicKey, symbol_override: Option<&str>) -> Result<(String, BoundaryPackageSigningInputs, AuditedSoExec, u32, String), WitnessCheckError> {
    let parsed_val = parse_strict_json(manifest_json, "E_WITNESS_DUPLICATE_JSON_KEY", "E_WITNESS_INVALID_JSON", "package manifest")?;
    let schema_str = parsed_val.get("schema").and_then(serde_json::Value::as_str)
        .ok_or_else(|| werr("E_WITNESS_PACKAGE_SCHEMA", "manifest JSON missing string `schema`"))?
        .to_string();
    let actual_so_b3 = *blake3::hash(so_bytes).as_bytes();

    if schema_str == BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA {
        let envelope: UntrustedBoundaryPackageLmsEnvelope = serde_json::from_value(parsed_val)
            .map_err(|e| werr("E_WITNESS_PACKAGE_PARSE", format!("LMS boundary envelope decoding failed: {e}")))?;
        let (inputs, leaf_q, pubkey_b3) = verify_lms_boundary_envelope(&envelope, pubkey)?;
        if actual_so_b3 != inputs.so_blake3 {
            return Err(werr("E_WITNESS_SO_DIGEST_MISMATCH", format!(".so BLAKE3 `{}` != LMS-signed `{}`", encode_hex(&actual_so_b3), encode_hex(&inputs.so_blake3))));
        }
        let audited = audit_so_exec_zero_unverified(so_bytes, symbol_override, &inputs.symbol_text_blake3)?;
        return Ok((schema_str, inputs, audited, leaf_q, pubkey_b3));
    }

    if schema_str != BOUNDARY_PACKAGE_SCHEMA {
        return Err(werr("E_WITNESS_PACKAGE_SCHEMA", format!("unsupported package manifest schema `{schema_str}`")));
    }

    let manifest: UntrustedBoundaryManifest = serde_json::from_value(parsed_val)
        .map_err(|e| werr("E_WITNESS_PACKAGE_PARSE", format!("boundary-package/v1 decoding failed: {e}")))?;
    let UntrustedBoundaryManifest {
        schema, admission_status, trust_role, fn_name, so_filename, header_filename,
        alloc_map_filename, spec_id, contract_id, abi_id, dossier_blake3, ssa_blake3,
        merkle_v2_blake3, so_blake3, so_size_bytes, symbol_vaddr, symbol_text_len,
        symbol_text_blake3, alloc_map_blake3, header_blake3, static_stack_bound_bytes,
        frame_bytes, saved_callee_regs, elf_security, impl_cert_blake3, pcc_admission,
        payload_blake3, keyed_mac_blake3, export_aliases,
    } = manifest;

    if schema != BOUNDARY_PACKAGE_SCHEMA || admission_status != TRIPLE_KERNEL_ADMITTED_STATUS { return Err(werr("E_WITNESS_PACKAGE_UNADMITTED", format!("boundary manifest status `{admission_status}` != `{TRIPLE_KERNEL_ADMITTED_STATUS}`"))); }
    if trust_role.trim().is_empty() || frame_bytes > static_stack_bound_bytes || saved_callee_regs.iter().any(|r| r.trim().is_empty()) { return Err(werr("E_WITNESS_PACKAGE_PARSE", "invalid boundary manifest metadata or stack bounds")); }
    for (name, field) in [(&so_filename, "so_filename"), (&header_filename, "header_filename"), (&alloc_map_filename, "alloc_map_filename")] { validate_safe_filename(name, field)?; }
    for (hex, field) in [(&ssa_blake3, "ssa_blake3"), (&alloc_map_blake3, "alloc_map_blake3"), (&header_blake3, "header_blake3"), (&payload_blake3, "payload_blake3"), (&keyed_mac_blake3, "keyed_mac_blake3")] { let _ = decode_strict_hex_32(hex, field)?; }
    if let Some(sym_ov) = symbol_override { if sym_ov != fn_name { return Err(werr("E_WITNESS_SYMBOL_MISMATCH", format!("--symbol `{sym_ov}` != manifest fn_name `{fn_name}`"))); } }
    if so_size_bytes != so_bytes.len() { return Err(werr("E_WITNESS_SO_SIZE_MISMATCH", format!("so_size_bytes ({so_size_bytes}) != actual ({})", so_bytes.len()))); }
    if actual_so_b3 != decode_strict_hex_32(&so_blake3, "so_blake3")? { return Err(werr("E_WITNESS_SO_DIGEST_MISMATCH", format!(".so BLAKE3 `{}` != manifest `{so_blake3}`", encode_hex(&actual_so_b3)))); }
    let manifest_sym_b3 = decode_strict_hex_32(&symbol_text_blake3, "symbol_text_blake3")?;
    let audited = audit_so_exec_zero_unverified(so_bytes, Some(&fn_name), &manifest_sym_b3)?;
    if audited.exec_vaddr != symbol_vaddr || audited.verified_text_bytes != symbol_text_len { return Err(werr("E_WITNESS_SYMBOL_MISMATCH", "manifest symbol vaddr/len disagrees with loader-view")); }
    let UntrustedElfSecuritySummary { elf_type, wx_clean, pt_load_count, dt_needed_count, dt_init_present, dt_fini_present, dt_textrel_present, dt_reloc_present } = elf_security;
    if elf_type != "ET_DYN" || !wx_clean || pt_load_count != audited.pt_load_count || dt_needed_count != 0 || dt_init_present || dt_fini_present || dt_textrel_present || dt_reloc_present {
        return Err(werr("E_WITNESS_ELF_SECURITY_MISMATCH", "manifest elf_security violates clean ET_DYN W^X invariants"));
    }

    let impl_cert_hex = impl_cert_blake3.ok_or_else(|| werr("E_WITNESS_PACKAGE_UNADMITTED", "missing `impl_cert_blake3`"))?;
    let pcc = pcc_admission.ok_or_else(|| werr("E_WITNESS_PACKAGE_UNADMITTED", "missing `pcc_admission`"))?;
    let UntrustedBoundaryPccAdmission {
        receipt_schema, subject_kind, trust_model, nanoda_stack_size_bytes, stmt_blake3,
        semantics_blake3, pcc_receipt_filename, pcc_receipt_blake3, release_receipt_blake3,
        release_receipt, lms_envelope_filename, lms_envelope_blake3, lms_pubkey_hex,
        lms_leaf_index_q, lms_envelope,
    } = pcc;
    if receipt_schema != RELEASE_RECEIPT_SCHEMA {
        return Err(werr("E_RELEASE_RECEIPT_SCHEMA", format!("pcc_admission.receipt_schema `{receipt_schema}` != `{RELEASE_RECEIPT_SCHEMA}`")));
    }
    if subject_kind.trim().is_empty() { return Err(werr("E_WITNESS_PACKAGE_PARSE", "pcc_admission.subject_kind empty")); }
    validate_safe_filename(&pcc_receipt_filename, "pcc_receipt_filename")?;
    validate_safe_filename(&lms_envelope_filename, "lms_envelope_filename")?;
    for (hex, field) in [(&stmt_blake3, "stmt_blake3"), (&semantics_blake3, "semantics_blake3"), (&pcc_receipt_blake3, "pcc_receipt_blake3"), (&lms_envelope_blake3, "lms_envelope_blake3")] { let _ = decode_strict_hex_32(hex, field)?; }
    if lms_pubkey_hex != pubkey.to_hex() { return Err(werr("E_WITNESS_LMS_PUBKEY_MISMATCH", "manifest lms_pubkey_hex != caller-pinned pubkey")); }
    if trust_model != RELEASE_TRUST_MODEL || nanoda_stack_size_bytes != RELEASE_NANODA_STACK_BYTES { return Err(werr("E_WITNESS_PACKAGE_TRUST_MODEL", "pcc_admission violates pinned triple-kernel policy")); }
    let recomputed_cert = compute_impl_cert_blake3(&abi_id, &so_blake3, &symbol_text_blake3, &ssa_blake3, &merkle_v2_blake3, &release_receipt_blake3);
    if recomputed_cert != impl_cert_hex || export_aliases.iter().any(|(k, v)| k.trim().is_empty() || v != &impl_cert_hex) { return Err(werr("E_WITNESS_IMPL_CERT_MISMATCH", "impl_cert_blake3 or export_aliases mismatch")); }

    let (inputs, leaf_q, pubkey_b3) = verify_lms_boundary_envelope(&lms_envelope, pubkey)?;
    if leaf_q != lms_leaf_index_q { return Err(werr("E_WITNESS_LMS_LEAF_MISMATCH", "manifest lms_leaf_index_q != verified leaf")); }
    let expected_inputs = BoundaryPackageSigningInputs {
        spec_id: decode_strict_hex_32(&spec_id, "spec_id")?,
        contract_id: decode_strict_hex_32(&contract_id, "contract_id")?,
        abi_id: decode_strict_hex_32(&abi_id, "abi_id")?,
        dossier_blake3: decode_strict_hex_32(&dossier_blake3, "dossier_blake3")?,
        so_blake3: actual_so_b3,
        impl_cert_blake3: decode_strict_hex_32(&impl_cert_hex, "impl_cert_blake3")?,
        merkle_v2_blake3: decode_strict_hex_32(&merkle_v2_blake3, "merkle_v2_blake3")?,
        static_stack_bound_bytes: u64::try_from(static_stack_bound_bytes).map_err(|_| werr("E_WITNESS_PACKAGE_PARSE", "stack bound overflow"))?,
        receipt_blake3: decode_strict_hex_32(&release_receipt_blake3, "release_receipt_blake3")?,
        symbol_text_blake3: manifest_sym_b3,
        claim_id: inputs.claim_id,
    };
    if inputs != expected_inputs { return Err(werr("E_WITNESS_LMS_BINDING_MISMATCH", "LMS envelope disagrees with manifest and .so")); }
    let untrusted_rcpt: UntrustedReceipt = serde_json::from_value(release_receipt).map_err(|e| werr("E_WITNESS_RECEIPT_PARSE", format!("pcc_admission.release_receipt invalid: {e}")))?;
    let validated_rcpt = untrusted_rcpt.revalidate_against(&ReleasePolicy::pinned_435(), manifest_sym_b3, inputs.claim_id).map_err(WitnessCheckError::from_denial)?;
    if validated_rcpt.receipt_blake3() != release_receipt_blake3 || validated_rcpt.subject_kind() != subject_kind { return Err(werr("E_WITNESS_RECEIPT_MISMATCH", "validated release_receipt disagrees with pcc_admission")); }

    Ok((schema_str, inputs, audited, leaf_q, pubkey_b3))
}
