#![forbid(unsafe_code)]
//! Pure zero-`unsafe` static `.so` + SP 800-208 LMS boundary-package verifier.
//! Never calls `dlopen`, `mmap`, or executes the shared object.

use std::collections::{BTreeMap, BTreeSet};

use noble_pcc::loader_image::{DynamicCarrier, LoaderImage};
use noble_pcc::pqc_lms::{encode_hex, LmsPublicKey};
use noble_pcc::release::{
    ReleasePolicy, UntrustedReceipt, RELEASE_NANODA_STACK_BYTES, RELEASE_RECEIPT_SCHEMA,
    RELEASE_TRUST_MODEL,
};
use noble_pcc_elf_core::elf64_loader::{
    parse_elf64_header, read_u16_le, read_u32_le, read_u64_le, PtLoadEntry, ELF64_PHENTSIZE,
    ET_DYN, PF_R, PF_W, PF_X,
};
use serde::{Deserialize, Serialize};

use crate::bound::CertifiedExecutionBound;
use crate::live_replay_so::{STATEMENT_CHECKED_UNADMITTED_STATUS, LIVE_OPTION_B_DUAL_KERNEL_MODE};
use crate::multisym_so::{VerifiedSymbolReceiptsSummary, OFFLINE_SYMBOL_RECEIPTS_MODE};
use crate::{decode_strict_hex_32, parse_strict_json, werr, WitnessCheckError, OFFLINE_STRUCTURAL_MODE};

pub const BOUNDARY_PACKAGE_SCHEMA: &str = "boundary-package/v1";
pub const UNVERIFIED_BUILD_ARTIFACT_STATUS: &str = "unverified-build-artifact";
pub const TRIPLE_KERNEL_ADMITTED_STATUS: &str = "triple-kernel-admitted";
pub const IMPL_CERT_DOMAIN: &str = "noble-impl-cert/v1";
pub const BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN: &str = "noble-lms-boundary-package/v1";
pub const BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA: &str = "noble-lms-boundary-package-envelope/v1";
pub const BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN_V2: &str = "noble-lms-boundary-package/v2";
pub const BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA: &str = "noble-lms-boundary-package-envelope/v2";

/// Static package verification authenticates exact bytes (LMS signature or consumer pins) and
/// complete executable-span coverage. It does not admit a proof: no consumer-owned obligation
/// was discharged, so `admitted`, `verified`, `live_replayed` and
/// `independent_kernel_verified` MUST remain `false`.
pub const AUTHENTICATED_UNREPLAYED_STATUS: &str = "authenticated_unreplayed";

const MAX_BOUNDARY_TEXT_BYTES: usize = 262_144; const MAX_BOUNDARY_EXEC_PADDING_BYTES: usize = 63;
const MAX_DYNSYM_ENTRIES: u32 = 65_536; const ELF64_SYM_SIZE: u64 = 24;
const STB_GLOBAL: u8 = 1; const STT_FUNC: u8 = 2; const STT_GNU_IFUNC: u8 = 10; const SHN_LORESERVE: u16 = 0xff00;
const PT_DYNAMIC: u32 = 2; const PT_INTERP: u32 = 3; const PT_TLS: u32 = 7; const PT_GNU_STACK: u32 = 0x6474_e551;

const DT_NULL: i64 = 0; const DT_HASH: i64 = 4; const DT_STRTAB: i64 = 5; const DT_SYMTAB: i64 = 6;
const DT_STRSZ: i64 = 10; const DT_SYMENT: i64 = 11; const DT_SONAME: i64 = 14; const DT_FLAGS: i64 = 30;
const DF_TEXTREL: u64 = 0x4;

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

mod envelope;
use envelope::{verify_lms_boundary_envelope, verify_lms_boundary_envelope_v2};
pub use envelope::{
    canonical_boundary_package_signing_message, canonical_boundary_package_signing_message_v2,
    BoundaryPackageSigningInputs, BoundaryPackageSigningInputsV2,
    UntrustedBoundaryPackageLmsEnvelope, UntrustedBoundaryPackageLmsEnvelopeV2,
};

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
    execution_model: Option<String>,
    exec_fn: Option<String>,
    peak_stack_fn: Option<String>,
    proven_execution_bound: Option<CertifiedExecutionBound>,
    #[serde(skip_serializing_if = "Option::is_none")]
    symbol_receipts: Option<VerifiedSymbolReceiptsSummary>,
}

impl VerifiedPackageSoWitness {
    pub const fn status(&self) -> &'static str { self.status }
    /// Exact bytes and executables span were authenticated (LMS signature or consumer pins).
    pub const fn authenticated(&self) -> bool { self.authenticated }
    /// A consumer-owned proof obligation was discharged. Package inspection never sets this.
    pub const fn admitted(&self) -> bool { self.admitted }
    /// A certified proof claim was verified. Package inspection never sets this.
    pub const fn verified(&self) -> bool { self.verified }
    /// Every exported symbol's statement export was replayed through the pinned kernels.
    /// Replay is diagnostics, never consumer proof authority.
    pub const fn live_replayed(&self) -> bool { self.live_replayed }
    pub const fn independent_kernel_verified(&self) -> bool { self.independent_kernel_verified }
    pub const fn verification_mode(&self) -> &'static str { self.verification_mode }
    pub fn so_blake3(&self) -> &str { &self.so_blake3 }
    pub fn artifact_blake3(&self) -> &str { &self.artifact_blake3 }
    pub const fn unverified_text_bytes(&self) -> u64 { self.unverified_text_bytes }
    pub const fn verified_text_bytes(&self) -> usize { self.verified_text_bytes }
    pub const fn exported_symbol_count(&self) -> usize { self.exported_symbol_count }
    pub const fn authenticated_symbol_count(&self) -> usize { self.authenticated_symbol_count }
    pub const fn replayed_symbol_count(&self) -> usize { self.replayed_symbol_count }
    /// Symbol-level proof admissions. Always `0`: this checker has no consumer obligation.
    pub const fn verified_symbol_count(&self) -> usize { self.verified_symbol_count }
    pub const fn lms_leaf_index_q(&self) -> u32 { self.lms_leaf_index_q }
    pub fn execution_model(&self) -> Option<&str> { self.execution_model.as_deref() }
    pub fn exec_fn(&self) -> Option<&str> { self.exec_fn.as_deref() }
    pub fn peak_stack_fn(&self) -> Option<&str> { self.peak_stack_fn.as_deref() }
    pub fn proven_execution_bound(&self) -> Option<&CertifiedExecutionBound> { self.proven_execution_bound.as_ref() }
    pub fn symbol_receipts(&self) -> Option<&VerifiedSymbolReceiptsSummary> { self.symbol_receipts.as_ref() }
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

/// Compute honest F7 `unverified_text_bytes` for an audited `.so` `PF_X` segment.
///
/// - When `verified == false` (structural/authentication/replay-only verdict with no
///   consumer-owned proof obligation discharged), EVERY byte in `PF_X` is unverified
///   (`pf_x_len as u64`) — never hardcoded to `0`.
/// - When `verified == true`, returns `pf_x_len.saturating_sub(verified_text_bytes) as u64`.
#[must_use]
pub(crate) fn compute_so_unverified_text_bytes(
    pf_x_len: usize,
    verified_text_bytes: usize,
    verified: bool,
) -> u64 {
    let raw = if verified {
        pf_x_len.saturating_sub(verified_text_bytes)
    } else {
        pf_x_len
    };
    u64::try_from(raw).unwrap_or(u64::MAX)
}

/// Authenticated package identity needed by every downstream check. Optional Layer-3 fields are
/// deliberately absent: only a full package admission binds them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct VerifiedPackageIdentity {
    pub(crate) spec_id: [u8; 32], pub(crate) contract_id: [u8; 32], pub(crate) abi_id: [u8; 32],
    pub(crate) so_blake3: [u8; 32], pub(crate) symbol_text_blake3: [u8; 32],
    pub(crate) static_stack_bound_bytes: u64,
}

impl From<&BoundaryPackageSigningInputs> for VerifiedPackageIdentity {
    fn from(i: &BoundaryPackageSigningInputs) -> Self {
        Self { spec_id: i.spec_id, contract_id: i.contract_id, abi_id: i.abi_id, so_blake3: i.so_blake3, symbol_text_blake3: i.symbol_text_blake3, static_stack_bound_bytes: i.static_stack_bound_bytes }
    }
}

impl From<&BoundaryPackageSigningInputsV2> for VerifiedPackageIdentity {
    fn from(i: &BoundaryPackageSigningInputsV2) -> Self {
        Self { spec_id: i.spec_id, contract_id: i.contract_id, abi_id: i.abi_id, so_blake3: i.so_blake3, symbol_text_blake3: i.symbol_text_blake3, static_stack_bound_bytes: i.static_stack_bound_bytes }
    }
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
    let (mut pt_dynamic_count, mut gnu_stack_count) = (0usize, 0usize);
    let (mut dt_hash, mut dt_strtab, mut dt_symtab, mut dt_strsz, mut dt_syment, mut dt_soname, mut dt_flags) = (None, None, None, None, None, None, None);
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
                DT_HASH => set_unique_dt(&mut dt_hash, d_val, "DT_HASH")?,
                DT_STRTAB => set_unique_dt(&mut dt_strtab, d_val, "DT_STRTAB")?,
                DT_SYMTAB => set_unique_dt(&mut dt_symtab, d_val, "DT_SYMTAB")?,
                DT_STRSZ => set_unique_dt(&mut dt_strsz, d_val, "DT_STRSZ")?,
                DT_SYMENT => set_unique_dt(&mut dt_syment, d_val, "DT_SYMENT")?,
                DT_SONAME => set_unique_dt(&mut dt_soname, d_val, "DT_SONAME")?,
                DT_FLAGS if (d_val & DF_TEXTREL) == 0 => set_unique_dt(&mut dt_flags, d_val, "DT_FLAGS")?,
                other => return Err(werr("E_WITNESS_ELF_DYNAMIC_FORBIDDEN", format!("forbidden dynamic tag {other} (0x{other:x})"))),
            }
        }
        if !saw_dt_null { return Err(werr("E_WITNESS_ELF_DYNAMIC", "PT_DYNAMIC exhausted without DT_NULL")); }
    }
    if pt_dynamic_count != 1 { return Err(werr("E_WITNESS_ELF_PHDR", format!("expected 1 PT_DYNAMIC, found {pt_dynamic_count}"))); }
    if gnu_stack_count != 1 { return Err(werr("E_WITNESS_ELF_EXEC_STACK_FORBIDDEN", format!("expected 1 non-exec PT_GNU_STACK, found {gnu_stack_count}"))); }
    if dt_syment != Some(ELF64_SYM_SIZE) { return Err(werr("E_WITNESS_ELF_DYNAMIC", format!("DT_SYMENT {:?} != {ELF64_SYM_SIZE}", dt_syment))); }
    let (Some(dt_hash), Some(dt_strtab), Some(dt_symtab), Some(dt_strsz)) = (dt_hash, dt_strtab, dt_symtab, dt_strsz) else {
        return Err(werr("E_WITNESS_ELF_DYNAMIC", "PT_DYNAMIC missing required DT_HASH/DT_STRTAB/DT_SYMTAB/DT_STRSZ"));
    };
    if dt_strsz == 0 { return Err(werr("E_WITNESS_ELF_DYNAMIC", "DT_STRSZ must be > 0")); }
    Ok(DynSymMeta { dt_needed: 0, dt_hash, dt_strtab, dt_symtab, dt_strsz })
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
    if nbucket == 0 || !(2..=MAX_DYNSYM_ENTRIES).contains(&nchain) {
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

    let nchain_cap = usize::try_from(nchain).map_err(|_| werr("E_WITNESS_ELF_DYNSYM", "nchain overflow"))?;
    let max_dynsym = usize::try_from(MAX_DYNSYM_ENTRIES).map_err(|_| werr("E_WITNESS_ELF_DYNSYM", "cap overflow"))?;
    let mut func_ranges: Vec<(usize, usize)> = Vec::with_capacity(nchain_cap);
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
        if st_shndx == 0 || st_shndx >= SHN_LORESERVE {
            return Err(werr("E_WITNESS_ELF_SYMBOL_BOUNDS", format!("dynsym[{idx}] (`{sym_str}`) has forbidden st_shndx=0x{st_shndx:x}")));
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
            if func_ranges.len() < max_dynsym && exported_symbols.len() < max_dynsym {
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
    Ok(AuditedSoExec {
        pf_x_len: exec_slice.len(),
        verified_text_bytes,
        trailing_padding_bytes,
        exec_vaddr,
        pt_load_count: pt_loads.len(),
        dt_needed_count: dyn_meta.dt_needed,
        exported_symbols,
    })
}

/// Derive receipt-backed execution metadata ONLY from a bound-committed `ReleaseReceipt`
/// or live-replayed bound-committed symbol receipts. Fails closed on tamper/mismatch.
fn derive_certified_bound_metadata(symbol_receipts: Option<&VerifiedSymbolReceiptsSummary>, certified: Option<(&noble_pcc::release::ReleaseReceipt, crate::bound::CertifiedBoundSpec)>) -> Result<crate::bound::PackageBoundMetadata, WitnessCheckError> {
    crate::bound::derive_package_bound_metadata(symbol_receipts, certified)
}

pub(crate) fn build_package_verdict(manifest_schema: String, inputs: &VerifiedPackageIdentity, audited: AuditedSoExec, lms_leaf_index_q: u32, lms_pubkey_blake3: String, symbol_receipts: Option<VerifiedSymbolReceiptsSummary>, certified_bound: Option<(&noble_pcc::release::ReleaseReceipt, crate::bound::CertifiedBoundSpec)>) -> Result<VerifiedPackageSoWitness, WitnessCheckError> {
    let live_replayed = symbol_receipts.as_ref().is_some_and(VerifiedSymbolReceiptsSummary::live_replayed);
    let replayed_symbol_count = symbol_receipts.as_ref().map_or(0, VerifiedSymbolReceiptsSummary::replayed_symbol_count);
    let (execution_model, exec_fn, peak_stack_fn, proven_execution_bound) = derive_certified_bound_metadata(symbol_receipts.as_ref(), certified_bound)?;
    let (status, verification_mode) = match (symbol_receipts.as_ref(), live_replayed) {
        (Some(_), true) => (STATEMENT_CHECKED_UNADMITTED_STATUS, LIVE_OPTION_B_DUAL_KERNEL_MODE),
        (Some(_), false) => (AUTHENTICATED_UNREPLAYED_STATUS, OFFLINE_SYMBOL_RECEIPTS_MODE),
        (None, _) => (AUTHENTICATED_UNREPLAYED_STATUS, OFFLINE_STRUCTURAL_MODE),
    };
    let exported_symbol_count = audited.exported_symbols.len();
    // Replay checks an export; it is not a consumer-owned proof obligation (`verified == false`),
    // so every byte in `PF_X` is honestly accounted as `unverified_text_bytes` (Audit F7).
    let verified = false;
    let unverified_text_bytes =
        compute_so_unverified_text_bytes(audited.pf_x_len, audited.verified_text_bytes, verified);
    Ok(VerifiedPackageSoWitness {
        status, authenticated: true,
        // Replay checks an export; it is not a consumer-owned proof obligation.
        admitted: false, verified,
        verification_mode, live_replayed,
        independent_kernel_verified: live_replayed, static_only_no_dlopen: true,
        manifest_schema, spec_id: encode_hex(&inputs.spec_id), contract_id: encode_hex(&inputs.contract_id),
        abi_id: encode_hex(&inputs.abi_id), so_blake3: encode_hex(&inputs.so_blake3),
        artifact_blake3: encode_hex(&inputs.symbol_text_blake3), unverified_text_bytes,
        verified_text_bytes: audited.verified_text_bytes, trailing_padding_bytes: audited.trailing_padding_bytes,
        exported_symbol_count, authenticated_symbol_count: exported_symbol_count,
        replayed_symbol_count, verified_symbol_count: 0,
        exec_pt_load_count: 1, wx_clean: true, dt_needed_count: audited.dt_needed_count,
        lms_leaf_index_q, lms_pubkey_blake3, execution_model, exec_fn, peak_stack_fn,
        proven_execution_bound, symbol_receipts,
    })
}

/// Pure static zero-`unsafe` verification of a `noble-package` `.so` against either a full
/// `boundary-package/v1` manifest or a detached `noble-lms-boundary-package-envelope/v1`.
pub fn verify_package_so_bytes(so_bytes: &[u8], manifest_json: &str, pubkey: &LmsPublicKey, symbol_override: Option<&str>) -> Result<VerifiedPackageSoWitness, WitnessCheckError> {
    let (schema_str, inputs, audited, leaf_q, pubkey_b3) = verify_package_so_base(so_bytes, manifest_json, pubkey, symbol_override)?;
    build_package_verdict(schema_str, &inputs, audited, leaf_q, pubkey_b3, None, None)
}

pub(crate) fn verify_package_so_base(so_bytes: &[u8], manifest_json: &str, pubkey: &LmsPublicKey, symbol_override: Option<&str>) -> Result<(String, VerifiedPackageIdentity, AuditedSoExec, u32, String), WitnessCheckError> {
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
        return Ok((schema_str, VerifiedPackageIdentity::from(&inputs), audited, leaf_q, pubkey_b3));
    }

    if schema_str == BOUNDARY_PACKAGE_LMS_ENVELOPE_V2_SCHEMA {
        let envelope: UntrustedBoundaryPackageLmsEnvelopeV2 = serde_json::from_value(parsed_val)
            .map_err(|e| werr("E_WITNESS_PACKAGE_PARSE", format!("LMS boundary envelope v2 decoding failed: {e}")))?;
        let (inputs, leaf_q, pubkey_b3) = verify_lms_boundary_envelope_v2(&envelope, pubkey)?;
        if actual_so_b3 != inputs.so_blake3 {
            return Err(werr("E_WITNESS_SO_DIGEST_MISMATCH", format!(".so BLAKE3 `{}` != LMS-signed `{}`", encode_hex(&actual_so_b3), encode_hex(&inputs.so_blake3))));
        }
        let audited = audit_so_exec_zero_unverified(so_bytes, symbol_override, &inputs.symbol_text_blake3)?;
        return Ok((schema_str, VerifiedPackageIdentity::from(&inputs), audited, leaf_q, pubkey_b3));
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

    Ok((schema_str, VerifiedPackageIdentity::from(&inputs), audited, leaf_q, pubkey_b3))
}

#[cfg(test)]
mod bound_metadata_tests {
    use super::*;

    #[test]
    fn derive_certified_bound_metadata_returns_none_without_bound_committed_receipt() {
        assert_eq!(
            derive_certified_bound_metadata(None, None).expect("no bound returns Ok(None)"),
            (None, None, None, None)
        );
    }

    #[test]
    fn f7_honest_so_unverified_text_bytes_counts_full_pf_x_when_unverified() {
        // When `verified == false`, every PF_X byte is honestly accounted as unverified (never 0).
        assert_eq!(compute_so_unverified_text_bytes(4096, 3840, false), 4096);
        assert_eq!(compute_so_unverified_text_bytes(64, 64, false), 64);
        assert_eq!(compute_so_unverified_text_bytes(0, 0, false), 0);

        // When `verified == true`, unverified bytes = pf_x_len.saturating_sub(verified_text_bytes).
        assert_eq!(compute_so_unverified_text_bytes(4096, 3840, true), 256);
        assert_eq!(compute_so_unverified_text_bytes(64, 64, true), 0);
        assert_eq!(compute_so_unverified_text_bytes(64, 128, true), 0);
    }

    #[test]
    fn build_package_verdict_never_hardcodes_zero_unverified_text_bytes_for_unverified_so() {
        let mut exported_symbols = BTreeMap::new();
        exported_symbols.insert("demo_fn".to_string(), ([0x11u8; 32], 32usize, 0x1000u64));
        let audited = AuditedSoExec {
            pf_x_len: 48,
            verified_text_bytes: 32,
            trailing_padding_bytes: 16,
            exec_vaddr: 0x1000,
            pt_load_count: 2,
            dt_needed_count: 0,
            exported_symbols,
        };
        let inputs = VerifiedPackageIdentity {
            spec_id: [0x22u8; 32],
            contract_id: [0x33u8; 32],
            abi_id: [0x44u8; 32],
            so_blake3: [0x55u8; 32],
            symbol_text_blake3: [0x66u8; 32],
            static_stack_bound_bytes: 64,
        };
        let verdict = build_package_verdict(
            BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA.to_string(),
            &inputs,
            audited,
            0,
            "aa".repeat(32),
            None,
            None,
        )
        .expect("build_package_verdict succeeds");
        assert!(!verdict.verified());
        assert!(!verdict.admitted());
        assert_eq!(verdict.unverified_text_bytes(), 48);
        assert_eq!(verdict.verified_text_bytes(), 32);
    }
}
