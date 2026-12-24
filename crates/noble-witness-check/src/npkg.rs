#![forbid(unsafe_code)]
//! Trusted zero-`unsafe` `.npkg` container integrity, ELF64 `PF_X` / `.dynsym` equivalence,
//! SP 800-208 LMS approval, and keyless consumer-pinned artifact verification.

use std::collections::{BTreeMap, BTreeSet};

use noble_pcc::loader_image::{DynamicCarrier, LoaderImage};
use noble_pcc::pqc_lms::{encode_hex, LmsPublicKey};
use noble_pcc::release::{ReleasePolicy, UntrustedReceipt, RELEASE_PERMITTED_AXIOMS};
use noble_pcc_elf_core::elf64_loader::{parse_elf64_header, ET_DYN, PF_W, PF_X};
use noble_verify_core::npkg_core::{
    verify_npkg_structural_bytes, NpkgCoreError, NpkgCoreErrorKind, NpkgCoreIsaProfile,
    NpkgFatSliceRecord, NPKG_FLAG_FAT_MULTI_ISA, NPKG_KNOWN_FLAGS_MASK, NPKG_MAGIC_V2,
    NPKG_VERSION_V2,
};
use serde::{Deserialize, Serialize};

mod cli;
pub use cli::{run_verify_npkg_cli, run_verify_npkg_cli_with_env};
mod pinned;
use pinned::{verify_pinned_artifacts, verify_pinned_spec_coverage};
pub use pinned::{
    parse_pinned_spec_manifest_json, PinnedSpecPolicy, NPKG_PINNED_SPEC_MANIFEST_SCHEMA,
    NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1,
};
mod v3_helpers;
pub(crate) use v3_helpers::{
    mint_v3_replayed_witness, mint_v3_symbol_entry, verify_v3_pinned_spec_policy,
    V3ReplayedWitnessArgs,
};

use crate::bound::CertifiedExecutionBound;
use crate::package_so::{audit_so_exported_symbols, verify_package_so_base, AUTHENTICATED_UNREPLAYED_STATUS};
use crate::{decode_strict_hex_32, parse_lms_pubkey_hex, parse_strict_json, werr, WitnessCheckError};

pub const NPKG_MAGIC: [u8; 8] = *b"NPKG\x01\x00\x00\x00";
pub const NPKG_MAGIC_FAT_V2: [u8; 8] = NPKG_MAGIC_V2;
pub const NPKG_VERSION: u32 = 1;
pub const NPKG_VERSION_FAT_V2: u32 = NPKG_VERSION_V2;
pub const NPKG_HEADER_SIZE: usize = 512;
pub const NPKG_HEADER_HASH_COVERED: usize = 480;
pub const NPKG_PAGE_SIZE: u64 = 4096;
pub const NPKG_SECTION_ALIGN: u64 = 8;
pub const NPKG_SYMTAB_ENTRY_SIZE: usize = 128;
pub const NPKG_SYM_NAME_MAX: usize = 64;
pub const NPKG_MAX_SYMBOLS: u32 = 4096;
pub const NPKG_MAX_METADATA_BYTES: u64 = 16 * 1024 * 1024;
pub const NPKG_MAX_FILE_BYTES: u64 = 256 * 1024 * 1024;

pub const FLAG_HAS_EXEC_TEXT: u32 = 1 << 0;
pub const FLAG_HAS_WITNESS: u32 = 1 << 1;
pub const FLAG_HAS_APPROVAL: u32 = 1 << 2;
pub const FLAG_ELF_EXEC: u32 = 1 << 3;
pub const FLAG_ELF_DYN: u32 = 1 << 4;
pub const FLAG_FAT_MULTI_ISA: u32 = NPKG_FLAG_FAT_MULTI_ISA;
pub const KNOWN_FLAGS_MASK: u32 = NPKG_KNOWN_FLAGS_MASK;

pub const NPKG_WITNESS_SCHEMA: &str = "noble-witness-check-npkg/v1";
pub const NPKG_STATIC_UNREPLAYED_STATUS: &str = AUTHENTICATED_UNREPLAYED_STATUS;
pub const NPKG_AUTH_MODE_LMS_PUBKEY: &str = "lms_pubkey";
pub const NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY: &str = "pinned_spec_id_zero_key";
pub const NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC: &str = "lms_pubkey+pinned_spec_id";
pub const SYMBOL_RECEIPT_BUNDLE_SCHEMA: &str = "noble-symbol-receipt-bundle/v1";
pub const SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN: &str = "noble-symbol-receipt-bundle-digest/v1";

const MAX_PUBKEY_JSON_BYTES: u64 = 64 * 1024;
const MAX_PINNED_SPEC_MANIFEST_BYTES: u64 = 1024 * 1024;

/// Caller configuration for live per-symbol replay (accepted by `noble-execd` / `NpkgReplayPolicy`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageSoLiveReplayConfig {
    pub symbol_exports_dir: Option<std::path::PathBuf>,
    pub lean_bin: std::path::PathBuf,
    pub nanoda_bin: Option<std::path::PathBuf>,
    pub con_ron_bin: Option<std::path::PathBuf>,
    pub leanchecker_paranoid_bin: Option<std::path::PathBuf>,
    pub timeout_ms: u64,
}

/// Replay policy for `.npkg` verification (closed enum — zero raw `bool` parameters).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgReplayPolicy<'a> {
    StaticUnreplayed,
    RequireLiveReplay(&'a PackageSoLiveReplayConfig),
}

/// Closed authentication policy for `.npkg` verification (never permits unauthenticated mode).
#[derive(Clone, Debug)]
pub enum NpkgAuthPolicy<'a> {
    LmsPubkey(&'a LmsPublicKey),
    PinnedSpecZeroKey(&'a PinnedSpecPolicy),
    LmsPubkeyAndPinnedSpec { pubkey: &'a LmsPublicKey, pinned_specs: &'a PinnedSpecPolicy },
}

#[derive(Clone, Debug)]
pub struct NpkgVerifyRequest<'a> {
    pub npkg_bytes: &'a [u8],
    pub pubkey: &'a LmsPublicKey,
    pub manifest_override_json: Option<&'a str>,
    pub symbol_receipts_override_json: Option<&'a str>,
    pub replay_policy: NpkgReplayPolicy<'a>,
}

#[derive(Clone, Debug)]
pub struct NpkgVerifyPolicyRequest<'a> {
    pub npkg_bytes: &'a [u8],
    pub auth: NpkgAuthPolicy<'a>,
    pub manifest_override_json: Option<&'a str>,
    pub symbol_receipts_override_json: Option<&'a str>,
    pub replay_policy: NpkgReplayPolicy<'a>,
}

/// Borrowed per-symbol fields hashed into `bundle_blake3` (ZERO `..` wildcards).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymbolReceiptDigestInput<'a> {
    pub symbol_name: &'a str,
    pub spec_id: &'a str,
    pub abi_id: &'a str,
    pub artifact_blake3: &'a str,
    pub stmt_blake3: &'a str,
    pub claim_id: &'a str,
    pub independent_kernel_verified: bool,
    pub release_receipt_blake3: &'a str,
    pub lms_receipt_signature_hex: Option<&'a str>,
}

pub fn compute_symbol_receipt_bundle_blake3(
    schema: &str, spec_id: &str, contract_id: &str, abi_id: &str, so_blake3: &str,
    entries: &[SymbolReceiptDigestInput<'_>],
) -> String {
    let mut sorted = entries.to_vec();
    sorted.sort_by(|a, b| a.symbol_name.cmp(b.symbol_name));
    let mut h = blake3::Hasher::new();
    h.update(SYMBOL_RECEIPT_BUNDLE_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    for field in [schema, spec_id, contract_id, abi_id, so_blake3] {
        h.update(&(field.len() as u64).to_le_bytes());
        h.update(field.as_bytes());
        h.update(&[0u8]);
    }
    h.update(&(sorted.len() as u64).to_le_bytes());
    for item in sorted {
        let SymbolReceiptDigestInput {
            symbol_name, spec_id: es, abi_id: ea, artifact_blake3, stmt_blake3, claim_id,
            independent_kernel_verified, release_receipt_blake3, lms_receipt_signature_hex,
        } = item;
        for field in [symbol_name, es, ea, artifact_blake3, stmt_blake3, claim_id, release_receipt_blake3, lms_receipt_signature_hex.unwrap_or("")] {
            h.update(&(field.len() as u64).to_le_bytes());
            h.update(field.as_bytes());
            h.update(&[0u8]);
        }
        h.update(&[u8::from(independent_kernel_verified)]);
    }
    h.finalize().to_hex().to_string()
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedWitnessSymbolEntry {
    symbol_name: String, spec_id: String, abi_id: String, artifact_blake3: String,
    stmt_blake3: String, claim_id: String, independent_kernel_verified: bool,
    release_receipt_blake3: String, release_receipt: UntrustedReceipt,
    lms_receipt_signature_hex: Option<String>,
    option_b_export_path: Option<String>,
    option_b_export: Option<serde_json::Value>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedWitnessBundle {
    schema: String, spec_id: String, contract_id: String, abi_id: String,
    so_blake3: String, bundle_blake3: String, signature_kind: String,
    lms_signature_hex: String, symbols: Vec<UntrustedWitnessSymbolEntry>,
}

/// Sealed verified `.npkg` flat symbol table entry (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgSymbol {
    name: String, offset: u32, size: u32, stack_bound: u32, isa: String, vaddr: u64, slice_blake3: String,
}

impl VerifiedNpkgSymbol {
    pub fn name(&self) -> &str { &self.name }
    pub const fn offset(&self) -> u32 { self.offset }
    pub const fn size(&self) -> u32 { self.size }
    pub const fn stack_bound(&self) -> u32 { self.stack_bound }
    pub fn isa(&self) -> &str { &self.isa }
    pub const fn vaddr(&self) -> u64 { self.vaddr }
    pub fn slice_blake3(&self) -> &str { &self.slice_blake3 }
}

/// Sealed `.npkg` verification verdict (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgWitness {
    schema: &'static str, status: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")] verification_depth: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")] code_bound: Option<bool>,
    auth_mode: &'static str, authenticated: bool, admitted: bool, verified: bool,
    live_replayed: bool, independent_kernel_verified: bool,
    unverified_text_bytes: u64, uncovered_text_bytes: u64, wx_clean: bool,
    npkg_blake3: String, header_blake3: String, spec_id: String, contract_id: String, abi_id: String,
    artifact_blake3: String, so_blake3: String, exec_text_blake3: String,
    exec_text_off: u64, exec_text_len: u64, exported_symbol_count: usize,
    authenticated_symbol_count: usize, replayed_symbol_count: usize, verified_symbol_count: usize,
    symbols: Vec<VerifiedNpkgSymbol>, execution_model: Option<String>, exec_fn: Option<String>,
    peak_stack_fn: Option<String>, proven_execution_bound: Option<CertifiedExecutionBound>,
    pinned_spec_ids: Option<BTreeMap<String, String>>,
    #[serde(skip_serializing_if = "Option::is_none")] target_isa: Option<String>,
}

impl VerifiedNpkgWitness {
    pub const fn schema(&self) -> &'static str { self.schema }
    pub const fn status(&self) -> &'static str { self.status }
    pub const fn verification_depth(&self) -> Option<&'static str> { self.verification_depth }
    pub const fn code_bound(&self) -> Option<bool> { self.code_bound }
    pub const fn auth_mode(&self) -> &'static str { self.auth_mode }
    pub const fn authenticated(&self) -> bool { self.authenticated }
    pub const fn admitted(&self) -> bool { self.admitted }
    pub const fn verified(&self) -> bool { self.verified }
    pub const fn live_replayed(&self) -> bool { self.live_replayed }
    pub const fn independent_kernel_verified(&self) -> bool { self.independent_kernel_verified }
    pub const fn unverified_text_bytes(&self) -> u64 { self.unverified_text_bytes }
    pub const fn uncovered_text_bytes(&self) -> u64 { self.uncovered_text_bytes }
    pub const fn unverified_symbol_bytes(&self) -> u64 { self.unverified_text_bytes.saturating_sub(self.uncovered_text_bytes) }
    pub const fn wx_clean(&self) -> bool { self.wx_clean }
    pub fn npkg_blake3(&self) -> &str { &self.npkg_blake3 }
    pub fn header_blake3(&self) -> &str { &self.header_blake3 }
    pub fn spec_id(&self) -> &str { &self.spec_id }
    pub fn contract_id(&self) -> &str { &self.contract_id }
    pub fn abi_id(&self) -> &str { &self.abi_id }
    pub fn artifact_blake3(&self) -> &str { &self.artifact_blake3 }
    pub fn so_blake3(&self) -> &str { &self.so_blake3 }
    pub fn exec_text_blake3(&self) -> &str { &self.exec_text_blake3 }
    pub const fn exec_text_off(&self) -> u64 { self.exec_text_off }
    pub const fn exec_text_len(&self) -> u64 { self.exec_text_len }
    pub const fn exported_symbol_count(&self) -> usize { self.exported_symbol_count }
    pub const fn authenticated_symbol_count(&self) -> usize { self.authenticated_symbol_count }
    pub const fn replayed_symbol_count(&self) -> usize { self.replayed_symbol_count }
    pub const fn verified_symbol_count(&self) -> usize { self.verified_symbol_count }
    pub fn symbols(&self) -> &[VerifiedNpkgSymbol] { &self.symbols }
    pub fn execution_model(&self) -> Option<&str> { self.execution_model.as_deref() }
    pub fn exec_fn(&self) -> Option<&str> { self.exec_fn.as_deref() }
    pub fn peak_stack_fn(&self) -> Option<&str> { self.peak_stack_fn.as_deref() }
    pub fn proven_execution_bound(&self) -> Option<&CertifiedExecutionBound> { self.proven_execution_bound.as_ref() }
    pub fn pinned_spec_ids(&self) -> Option<&BTreeMap<String, String>> { self.pinned_spec_ids.as_ref() }
    pub fn target_isa(&self) -> Option<&str> { self.target_isa.as_deref() }
}

struct ParsedFlatSymbol { name: String, offset: u32, size: u32, stack_bound: u32, isa: String }

pub(crate) fn uncovered_span_bytes(exec_text_len: u64, spans: impl Iterator<Item = (u32, u32)>) -> u64 {
    let mut ranges: Vec<(u64, u64)> = spans
        .map(|(off, sz)| { let s = u64::from(off).min(exec_text_len); (s, s.saturating_add(u64::from(sz)).min(exec_text_len)) })
        .collect();
    ranges.sort_unstable();
    let (mut covered, mut reached) = (0u64, 0u64);
    for (start, end) in ranges {
        let s = start.max(reached);
        if end > s { covered = covered.saturating_add(end - s); }
        reached = reached.max(end);
    }
    exec_text_len.saturating_sub(covered)
}

struct VerifiedNpkgContainer<'a> {
    is_fat_multi_isa: bool, flags: u32, spec_id: [u8; 32], contract_id: [u8; 32], abi_id: [u8; 32],
    artifact_blake3: [u8; 32], exec_text_off: u64, exec_text_len: u64, exec_text_blake3: [u8; 32],
    header_blake3: [u8; 32], metadata_text_vaddr: Option<u64>, symbols: Vec<ParsedFlatSymbol>,
    fat_slices: Vec<NpkgFatSliceRecord<'a>>, exec_text: &'a [u8], payload: &'a [u8],
    witness: &'a [u8], approval: &'a [u8],
}

fn map_core_npkg_err(err: NpkgCoreError) -> WitnessCheckError {
    let NpkgCoreError { kind, code: _, message } = err;
    let mapped = match kind {
        NpkgCoreErrorKind::TooShort => "E_NPKG_TOO_SHORT", NpkgCoreErrorKind::TooLarge => "E_NPKG_TOO_LARGE",
        NpkgCoreErrorKind::BadMagic => "E_NPKG_BAD_MAGIC", NpkgCoreErrorKind::BadVersion => "E_NPKG_BAD_VERSION",
        NpkgCoreErrorKind::UnknownFlags => "E_NPKG_UNKNOWN_FLAGS", NpkgCoreErrorKind::NonZeroReserved => "E_NPKG_NONZERO_RESERVED",
        NpkgCoreErrorKind::FlagMismatch => "E_NPKG_FLAG_MISMATCH", NpkgCoreErrorKind::LengthMismatch => "E_NPKG_LENGTH_MISMATCH",
        NpkgCoreErrorKind::HeaderHashMismatch => "E_NPKG_HEADER_HASH_MISMATCH", NpkgCoreErrorKind::BadSymtab => "E_NPKG_BAD_SYMTAB_ENTRY_SIZE",
        NpkgCoreErrorKind::SectionOob => "E_NPKG_SECTION_OOB", NpkgCoreErrorKind::Unaligned => "E_NPKG_UNALIGNED_SECTION",
        NpkgCoreErrorKind::Overlap => "E_NPKG_OVERLAP", NpkgCoreErrorKind::PaddingTamper => "E_NPKG_NONZERO_PADDING",
        NpkgCoreErrorKind::SectionHashMismatch => "E_NPKG_SECTION_HASH_MISMATCH", NpkgCoreErrorKind::ArtifactHashMismatch => "E_NPKG_ARTIFACT_HASH_MISMATCH",
        NpkgCoreErrorKind::BadSymbol | NpkgCoreErrorKind::SymbolForged => "E_NPKG_BAD_SYMBOL",
        NpkgCoreErrorKind::DuplicateSymbol => "E_NPKG_DUPLICATE_SYMBOL", NpkgCoreErrorKind::UnknownIsa => "E_NPKG_UNKNOWN_ISA",
        NpkgCoreErrorKind::InvalidFat => "E_NPKG_INVALID_FAT", NpkgCoreErrorKind::DuplicateIsaProfile => "E_NPKG_DUPLICATE_ISA",
        NpkgCoreErrorKind::SliceHashMismatch => "E_NPKG_SLICE_HASH_MISMATCH", NpkgCoreErrorKind::SpecIdMismatch => "E_NPKG_IDENTITY_MISMATCH",
        NpkgCoreErrorKind::ExecTextHashMismatch => "E_NPKG_EXEC_TEXT_MISMATCH", NpkgCoreErrorKind::LmsSignatureInvalid => "E_NPKG_APPROVAL_INVALID",
    };
    werr(mapped, message)
}

fn verify_npkg_container(bytes: &[u8]) -> Result<VerifiedNpkgContainer<'_>, WitnessCheckError> {
    let cv = verify_npkg_structural_bytes(bytes).map_err(map_core_npkg_err)?;
    let hdr_u64 = u64::try_from(NPKG_HEADER_SIZE).map_err(|_| werr("E_NPKG_SECTION_OOB", "header size overflow"))?;
    if cv.symtab_count() > 0 && cv.symtab_off() != hdr_u64 {
        return Err(werr("E_NPKG_UNALIGNED_SECTION", format!("symtab must start at {hdr_u64}, got {}", cv.symtab_off())));
    }
    if !cv.metadata_off().is_multiple_of(NPKG_SECTION_ALIGN)
        || (cv.witness_len() > 0 && !cv.witness_off().is_multiple_of(NPKG_SECTION_ALIGN))
        || (cv.approval_len() > 0 && !cv.approval_off().is_multiple_of(NPKG_SECTION_ALIGN))
    {
        return Err(werr("E_NPKG_UNALIGNED_SECTION", "metadata/witness/approval section not 8-byte aligned"));
    }
    let (spec_id, contract_id, abi_id) = (*cv.spec_id(), *cv.contract_id(), *cv.abi_id());
    let metadata_str = std::str::from_utf8(cv.metadata_slice())
        .map_err(|e| werr("E_NPKG_INVALID_METADATA", format!("metadata invalid UTF-8: {e}")))?;
    let meta_val = parse_strict_json(metadata_str, "E_WITNESS_DUPLICATE_JSON_KEY", "E_NPKG_INVALID_METADATA", "npkg metadata")?;
    for (field, expected_b3) in [("spec_id", &spec_id), ("contract_id", &contract_id), ("abi_id", &abi_id)] {
        let hex = meta_val.get(field).and_then(serde_json::Value::as_str)
            .ok_or_else(|| werr("E_NPKG_INVALID_METADATA", format!("metadata missing `{field}`")))?;
        if decode_strict_hex_32(hex, field).map_err(|e| werr("E_NPKG_METADATA_ID_MISMATCH", e.message))? != *expected_b3 {
            return Err(werr("E_NPKG_METADATA_ID_MISMATCH", format!("metadata `{field}` disagrees with .npkg header")));
        }
    }
    let metadata_text_vaddr = match meta_val.get("text_vaddr") {
        None | Some(serde_json::Value::Null) => None,
        Some(v) => Some(v.as_u64().ok_or_else(|| werr("E_NPKG_INVALID_METADATA", "metadata `text_vaddr` must be u64"))?),
    };
    let symbols = cv.symbols().iter().map(|s| ParsedFlatSymbol {
        name: s.name().to_string(), offset: s.exec_offset(), size: s.size_bytes(),
        stack_bound: s.stack_bound_bytes(), isa: s.isa().to_string(),
    }).collect();
    Ok(VerifiedNpkgContainer {
        is_fat_multi_isa: cv.is_fat_multi_isa(), flags: cv.flags(), spec_id, contract_id, abi_id,
        artifact_blake3: *cv.artifact_blake3(), exec_text_off: cv.exec_text_off(), exec_text_len: cv.exec_text_len(),
        exec_text_blake3: *cv.exec_text_blake3(), header_blake3: *cv.header_blake3(), metadata_text_vaddr,
        symbols, fat_slices: cv.fat_slices().to_vec(), exec_text: cv.exec_text_slice(),
        payload: cv.payload_slice(), witness: cv.witness_slice(), approval: cv.approval_slice(),
    })
}

fn verify_exec_text_matches_elf_pf_x(payload: &[u8], exec_text: &[u8], flags: u32, meta_vaddr: Option<u64>) -> Result<u64, WitnessCheckError> {
    if (flags & FLAG_ELF_DYN) == 0 { return Err(werr("E_NPKG_UNSUPPORTED_ELF_KIND", "verify-npkg requires FLAG_ELF_DYN")); }
    if (flags & FLAG_HAS_EXEC_TEXT) == 0 || exec_text.is_empty() { return Err(werr("E_NPKG_EXEC_TEXT_MISMATCH", "requires non-empty exec_text")); }
    let ehdr = parse_elf64_header(payload).map_err(|e| werr("E_WITNESS_ELF_HEADER", format!("ELF64 header invalid: {e:?}")))?;
    if ehdr.e_type != ET_DYN { return Err(werr("E_WITNESS_ELF_TYPE", format!("payload e_type {} != ET_DYN", ehdr.e_type))); }
    let loader_img = LoaderImage::<DynamicCarrier>::from_bytes(payload.to_vec(), 0)
        .map_err(|e| werr("E_WITNESS_LOADER_IMAGE", format!("LoaderImage rejected payload: {e}")))?;
    let exec_segs: Vec<_> = loader_img.pt_loads().iter().filter(|s| (s.p_flags & PF_X) != 0).collect();
    if exec_segs.len() != 1 { return Err(werr("E_NPKG_EXEC_TEXT_MISMATCH", format!("expected 1 PF_X PT_LOAD, found {}", exec_segs.len()))); }
    let seg = exec_segs[0];
    if (seg.p_flags & PF_W) != 0 { return Err(werr("E_WITNESS_ELF_WX_VIOLATION", "payload PF_X violates W^X")); }
    if seg.p_memsz != seg.p_filesz { return Err(werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "payload PF_X non-file-backed")); }
    let off = usize::try_from(seg.p_offset).map_err(|_| werr("E_NPKG_EXEC_TEXT_MISMATCH", "p_offset overflow"))?;
    let sz = usize::try_from(seg.p_filesz).map_err(|_| werr("E_NPKG_EXEC_TEXT_MISMATCH", "p_filesz overflow"))?;
    let end = off.checked_add(sz).filter(|&e| e <= payload.len()).ok_or_else(|| werr("E_NPKG_EXEC_TEXT_MISMATCH", "PF_X OOB"))?;
    if exec_text != &payload[off..end] { return Err(werr("E_NPKG_EXEC_TEXT_MISMATCH", ".npkg exec_text diverges from ELF64 PF_X")); }
    if meta_vaddr.is_some_and(|tv| tv != seg.p_vaddr) { return Err(werr("E_NPKG_METADATA_ID_MISMATCH", "metadata text_vaddr != ELF64 PF_X p_vaddr")); }
    Ok(seg.p_vaddr)
}

fn verify_symtab_matches_dynsym(
    flat_symbols: &[ParsedFlatSymbol], exec_text: &[u8], text_vaddr: u64, exported: &BTreeMap<String, ([u8; 32], usize, u64)>,
) -> Result<Vec<VerifiedNpkgSymbol>, WitnessCheckError> {
    if flat_symbols.is_empty() || flat_symbols.len() != exported.len() {
        return Err(werr("E_NPKG_SYMTAB_MISMATCH", format!(".npkg symtab count ({}) != ELF64 .dynsym ({})", flat_symbols.len(), exported.len())));
    }
    let (mut out, mut seen) = (Vec::with_capacity(flat_symbols.len()), BTreeSet::new());
    for sym in flat_symbols {
        let Some(&(elf_b3, elf_sz, elf_vaddr)) = exported.get(&sym.name) else {
            return Err(werr("E_NPKG_SYMTAB_MISMATCH", format!("symtab `{}` not exported in .dynsym", sym.name)));
        };
        let exp_rel = elf_vaddr.checked_sub(text_vaddr).ok_or_else(|| werr("E_NPKG_SYMTAB_MISMATCH", "ELF vaddr < text_vaddr"))?;
        let sym_sz = usize::try_from(sym.size).map_err(|_| werr("E_NPKG_SYMTAB_MISMATCH", "size overflow"))?;
        if u64::from(sym.offset) != exp_rel || sym_sz != elf_sz {
            return Err(werr("E_NPKG_SYMTAB_MISMATCH", format!("symtab `{}` offset/size disagrees with .dynsym", sym.name)));
        }
        let s = usize::try_from(sym.offset).map_err(|_| werr("E_NPKG_SYMTAB_MISMATCH", "offset overflow"))?;
        let e = s.checked_add(sym_sz).filter(|&end| end <= exec_text.len()).ok_or_else(|| werr("E_NPKG_SYMTAB_MISMATCH", "slice OOB"))?;
        let slice_b3 = *blake3::hash(&exec_text[s..e]).as_bytes();
        if slice_b3 != elf_b3 { return Err(werr("E_NPKG_EXEC_TEXT_MISMATCH", format!("exec_text slice for `{}` != ELF64 PF_X", sym.name))); }
        seen.insert(sym.name.as_str());
        out.push(VerifiedNpkgSymbol {
            name: sym.name.clone(), offset: sym.offset, size: sym.size, stack_bound: sym.stack_bound,
            isa: sym.isa.clone(), vaddr: elf_vaddr, slice_blake3: encode_hex(&slice_b3),
        });
    }
    if seen.len() != exported.len() { return Err(werr("E_NPKG_SYMTAB_MISMATCH", "ELF64 .dynsym symbol missing from .npkg symtab")); }
    out.sort_by_key(|s| s.offset);
    Ok(out)
}

fn resolve_embedded_or_override_json<'a>(
    embedded: &'a [u8], override_json: Option<&'a str>, label: &'static str, mismatch_code: &'static str, invalid_code: &'static str,
) -> Result<Option<&'a str>, WitnessCheckError> {
    let emb = if embedded.is_empty() { None } else {
        let s = std::str::from_utf8(embedded).map_err(|e| werr(invalid_code, format!("embedded {label} UTF-8: {e}")))?;
        Some((s, parse_strict_json(s, "E_WITNESS_DUPLICATE_JSON_KEY", invalid_code, label)?))
    };
    match (emb, override_json) {
        (Some((_, ev)), Some(ov)) => {
            if ev != parse_strict_json(ov, "E_WITNESS_DUPLICATE_JSON_KEY", invalid_code, label)? {
                return Err(werr(mismatch_code, format!("CLI override {label} disagrees with embedded section")));
            }
            Ok(Some(ov))
        }
        (Some((es, _)), None) => Ok(Some(es)),
        (None, Some(ov)) => { let _ = parse_strict_json(ov, "E_WITNESS_DUPLICATE_JSON_KEY", invalid_code, label)?; Ok(Some(ov)) }
        (None, None) => Ok(None),
    }
}

/// Parse a caller-pinned SP 800-208 `LMS_SHAKE_M32_H5` public key from strict JSON.
pub fn parse_lms_pubkey_json(raw_json: &str) -> Result<LmsPublicKey, WitnessCheckError> {
    let val = parse_strict_json(raw_json, "E_WITNESS_DUPLICATE_JSON_KEY", "E_WITNESS_INVALID_PUBKEY_JSON", "pubkey")?;
    let obj = val.as_object().ok_or_else(|| werr("E_WITNESS_INVALID_PUBKEY_JSON", "pubkey JSON root must be an object"))?;
    let mut found: Option<&str> = None;
    for key in ["lms_pubkey_hex", "pubkey_hex", "public_key_hex"] {
        if let Some(fv) = obj.get(key) {
            let trimmed = fv.as_str().ok_or_else(|| werr("E_WITNESS_INVALID_PUBKEY_JSON", format!("`{key}` must be string")))?.trim();
            if found.is_some_and(|prev| prev != trimmed) {
                return Err(werr("E_WITNESS_INVALID_PUBKEY_JSON", format!("pubkey JSON aliases disagree on `{key}`")));
            }
            found = Some(trimmed);
        }
    }
    parse_lms_pubkey_hex(found.ok_or_else(|| werr("E_WITNESS_INVALID_PUBKEY_JSON", "missing lms_pubkey_hex/pubkey_hex/public_key_hex"))?)
}

fn verify_keyless_witness_bundle(
    raw_json: &str, container: &VerifiedNpkgContainer<'_>, actual_so_b3: [u8; 32],
    exported: &BTreeMap<String, ([u8; 32], usize, u64)>, pinned: &PinnedSpecPolicy, replay_policy: &NpkgReplayPolicy<'_>,
) -> Result<BTreeMap<String, String>, WitnessCheckError> {
    let val = parse_strict_json(raw_json, "E_WITNESS_DUPLICATE_JSON_KEY", "E_NPKG_WITNESS_INVALID", "witness symbol receipts")?;
    let bundle: UntrustedWitnessBundle = serde_json::from_value(val)
        .map_err(|e| werr("E_WITNESS_SYMBOL_RECEIPT_PARSE", format!("witness bundle decode failed: {e}")))?;
    let UntrustedWitnessBundle { schema, spec_id, contract_id, abi_id, so_blake3, bundle_blake3, signature_kind, lms_signature_hex, symbols } = bundle;
    if schema != SYMBOL_RECEIPT_BUNDLE_SCHEMA { return Err(werr("E_WITNESS_SYMBOL_RECEIPT_SCHEMA", format!("unexpected bundle schema `{schema}`"))); }
    if symbols.is_empty() { return Err(werr("E_WITNESS_SYMBOL_RECEIPT_MISSING", "witness bundle has 0 entries")); }
    if signature_kind != "none" || !lms_signature_hex.is_empty() {
        return Err(werr("E_WITNESS_SYMBOL_RECEIPT_SIGNATURE_UNSUPPORTED", "keyless witness bundle must not carry LMS signature fields"));
    }
    let (b_spec, b_contract, b_abi, b_so) = (
        decode_strict_hex_32(&spec_id, "spec_id")?, decode_strict_hex_32(&contract_id, "contract_id")?,
        decode_strict_hex_32(&abi_id, "abi_id")?, decode_strict_hex_32(&so_blake3, "so_blake3")?,
    );
    let _ = decode_strict_hex_32(&bundle_blake3, "bundle_blake3")?;
    if b_spec != container.spec_id || b_contract != container.contract_id || b_abi != container.abi_id
        || b_so != actual_so_b3 || (!container.is_fat_multi_isa && container.artifact_blake3 != actual_so_b3)
    {
        return Err(werr("E_NPKG_IDENTITY_MISMATCH", "witness bundle identity disagrees with .npkg container"));
    }
    let digest_inputs: Vec<SymbolReceiptDigestInput<'_>> = symbols.iter().map(|s| {
        let UntrustedWitnessSymbolEntry {
            ref symbol_name, ref spec_id, ref abi_id, ref artifact_blake3, ref stmt_blake3,
            ref claim_id, independent_kernel_verified, ref release_receipt_blake3,
            release_receipt: _, ref lms_receipt_signature_hex, option_b_export_path: _, option_b_export: _,
        } = *s;
        SymbolReceiptDigestInput {
            symbol_name, spec_id, abi_id, artifact_blake3, stmt_blake3, claim_id,
            independent_kernel_verified, release_receipt_blake3,
            lms_receipt_signature_hex: lms_receipt_signature_hex.as_deref(),
        }
    }).collect();
    let recomputed = compute_symbol_receipt_bundle_blake3(&schema, &spec_id, &contract_id, &abi_id, &so_blake3, &digest_inputs);
    if recomputed != bundle_blake3 { return Err(werr("E_WITNESS_SYMBOL_RECEIPT_TAMPERED", "bundle_blake3 mismatch")); }
    pinned.check_bundle(&recomputed)?;

    let (max_syms, policy) = (NPKG_MAX_SYMBOLS as usize, ReleasePolicy::pinned_435());
    let (mut sym_specs, mut seen) = (BTreeMap::new(), BTreeSet::new());
    for entry in &symbols {
        if sym_specs.len() >= max_syms { return Err(werr("E_NPKG_TOO_MANY_SYMBOLS", "witness bundle exceeds symbol cap")); }
        if sym_specs.insert(entry.symbol_name.clone(), decode_strict_hex_32(&entry.spec_id, "symbol.spec_id")?).is_some() {
            return Err(werr("E_WITNESS_SYMBOL_RECEIPT_DUPLICATE", format!("duplicate symbol `{}`", entry.symbol_name)));
        }
    }
    let verified_pinned_map = verify_pinned_spec_coverage(exported, &sym_specs, pinned)?;
    let require_replay = matches!(replay_policy, NpkgReplayPolicy::RequireLiveReplay(_));
    if require_replay {
        if let Some(s) = symbols.iter().find(|s| pinned.stmt_pin(&s.symbol_name).is_none()) {
            return Err(werr("E_NPKG_PINNED_STMT_MISSING", format!("pinned-spec manifest must bind `stmt_blake3` for `{}`", s.symbol_name)));
        }
    }
    for entry in symbols {
        let UntrustedWitnessSymbolEntry {
            symbol_name, spec_id: _, abi_id: sym_abi, artifact_blake3, stmt_blake3, claim_id,
            independent_kernel_verified, release_receipt_blake3, release_receipt,
            lms_receipt_signature_hex, option_b_export_path, option_b_export,
        } = entry;
        let _ = (option_b_export_path.as_deref(), option_b_export.as_ref());
        if symbol_name.trim().is_empty() || !seen.insert(symbol_name.clone()) {
            return Err(werr("E_WITNESS_SYMBOL_RECEIPT_PARSE", format!("invalid or duplicate symbol `{symbol_name}`")));
        }
        let Some(&(actual_slice_b3, _, _)) = exported.get(&symbol_name) else {
            return Err(werr("E_WITNESS_SYMBOL_RECEIPT_EXTRA", format!("symbol `{symbol_name}` not exported")));
        };
        if !independent_kernel_verified { return Err(werr("E_WITNESS_SYMBOL_RECEIPT_UNVERIFIED", format!("symbol `{symbol_name}` unverified"))); }
        if decode_strict_hex_32(&sym_abi, "symbol.abi_id")? != container.abi_id { return Err(werr("E_WITNESS_SYMBOL_RECEIPT_MISMATCH", "symbol abi_id mismatch")); }
        let sym_stmt_b3 = decode_strict_hex_32(&stmt_blake3, "symbol.stmt_blake3")?;
        if lms_receipt_signature_hex.as_deref().is_some_and(|s| !s.is_empty()) {
            return Err(werr("E_WITNESS_SYMBOL_RECEIPT_SIGNATURE_UNSUPPORTED", "per-symbol LMS signature unsupported in keyless mode"));
        }
        if let Some(pin) = pinned.stmt_pin(&symbol_name) {
            if pin != sym_stmt_b3 { return Err(werr("E_NPKG_PINNED_STMT_MISMATCH", format!("symbol `{symbol_name}` stmt_blake3 differs from pin"))); }
        }
        if decode_strict_hex_32(&artifact_blake3, "symbol.artifact_blake3")? != actual_slice_b3 {
            return Err(werr("E_WITNESS_SYMBOL_RECEIPT_MISMATCH", format!("symbol `{symbol_name}` PF_X slice BLAKE3 mismatch")));
        }
        let claim_b3 = decode_strict_hex_32(&claim_id, "symbol.claim_id")?;
        let _ = decode_strict_hex_32(&release_receipt_blake3, "symbol.release_receipt_blake3")?;
        for ax in &release_receipt.axioms {
            if ax == "sorryAx" || !RELEASE_PERMITTED_AXIOMS.contains(&ax.as_str()) {
                return Err(werr("E_RELEASE_RECEIPT_FORBIDDEN_AXIOM", format!("forbidden axiom `{ax}`")));
            }
        }
        let validated = release_receipt.revalidate_against(&policy, actual_slice_b3, claim_b3).map_err(WitnessCheckError::from_denial)?;
        if validated.receipt_blake3() != release_receipt_blake3 {
            return Err(werr("E_WITNESS_SYMBOL_RECEIPT_MISMATCH", format!("symbol `{symbol_name}` receipt_blake3 mismatch")));
        }
    }
    if seen.len() != exported.len() { return Err(werr("E_WITNESS_SYMBOL_RECEIPT_MISSING", "exported symbol missing from witness bundle")); }
    if require_replay {
        return Err(werr("E_WITNESS_LIVE_REPLAY_REQUIRED", "legacy .npkg v1/v2 live replay is retired; repackage as .npkg v3 with embedded NLD1 proofs"));
    }
    Ok(verified_pinned_map)
}

fn build_fat_slice_symbols(
    flat_symbols: &[ParsedFlatSymbol], exec_text: &[u8], target_isa: &str, slice_payload: &[u8], require_elf: bool,
) -> Result<(Vec<VerifiedNpkgSymbol>, BTreeMap<String, ([u8; 32], usize, u64)>), WitnessCheckError> {
    let elf_exported = if require_elf || slice_payload.starts_with(b"\x7fELF") { Some(audit_so_exported_symbols(slice_payload)?) } else { None };
    let (mut syms, mut exported, mut seen, mut raw_spans) = (Vec::new(), BTreeMap::new(), BTreeSet::new(), Vec::new());
    for sym in flat_symbols.iter().filter(|s| s.isa == target_isa) {
        if syms.len() >= NPKG_MAX_SYMBOLS as usize { return Err(werr("E_NPKG_TOO_MANY_SYMBOLS", "fat slice exceeds symbol cap")); }
        if !seen.insert(sym.name.as_str()) { return Err(werr("E_NPKG_DUPLICATE_SYMBOL", format!("duplicate symbol `{}`", sym.name))); }
        let s = usize::try_from(sym.offset).map_err(|_| werr("E_NPKG_BAD_SYMBOL", "offset overflow"))?;
        let sz = usize::try_from(sym.size).map_err(|_| werr("E_NPKG_BAD_SYMBOL", "size overflow"))?;
        let e = s.checked_add(sz).filter(|&end| end <= exec_text.len()).ok_or_else(|| werr("E_NPKG_BAD_SYMBOL", "slice OOB"))?;
        let slice_b3 = *blake3::hash(&exec_text[s..e]).as_bytes();
        let vaddr = if let Some(ref em) = elf_exported {
            let Some(&(eb3, esz, ev)) = em.get(&sym.name) else { return Err(werr("E_NPKG_SYMTAB_MISMATCH", "fat symtab missing from slice ELF")); };
            if sz != esz || slice_b3 != eb3 { return Err(werr("E_NPKG_EXEC_TEXT_MISMATCH", "fat exec_text disagrees with slice ELF")); }
            ev
        } else { raw_spans.push((s, e)); u64::from(sym.offset) };
        exported.insert(sym.name.clone(), (slice_b3, sz, vaddr));
        syms.push(VerifiedNpkgSymbol { name: sym.name.clone(), offset: sym.offset, size: sym.size, stack_bound: sym.stack_bound, isa: sym.isa.clone(), vaddr, slice_blake3: encode_hex(&slice_b3) });
    }
    if syms.is_empty() { return Err(werr("E_NPKG_ISA_SLICE_NOT_FOUND", format!("fat .npkg has 0 symbols for `{target_isa}`"))); }
    if let Some(ref em) = elf_exported {
        if seen.len() != em.len() { return Err(werr("E_NPKG_SYMTAB_MISMATCH", "fat slice ELF .dynsym count mismatch")); }
    } else {
        raw_spans.sort_unstable();
        let (base_off, max_end) = (raw_spans[0].0, raw_spans.iter().map(|&(_, e)| e).max().unwrap_or(0));
        if &exec_text[base_off..max_end] != slice_payload { return Err(werr("E_NPKG_EXEC_TEXT_MISMATCH", "fat raw exec_text != NFAT slice")); }
        let mut cursor = base_off;
        for (s, e) in raw_spans { if s > cursor { return Err(werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "uncovered gap in fat raw slice")); } cursor = cursor.max(e); }
        if cursor != max_end { return Err(werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "uncovered tail in fat raw slice")); }
    }
    syms.sort_by_key(|s| s.offset);
    Ok((syms, exported))
}

pub fn verify_npkg_bytes(request: &NpkgVerifyRequest<'_>) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    let NpkgVerifyRequest { npkg_bytes, pubkey, manifest_override_json, symbol_receipts_override_json, ref replay_policy } = *request;
    verify_npkg_bytes_with_policy_for_isa(&NpkgVerifyPolicyRequest {
        npkg_bytes, auth: NpkgAuthPolicy::LmsPubkey(pubkey), manifest_override_json, symbol_receipts_override_json, replay_policy: replay_policy.clone(),
    }, None)
}

pub fn verify_npkg_bytes_with_policy(request: &NpkgVerifyPolicyRequest<'_>) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    verify_npkg_bytes_with_policy_for_isa(request, None)
}

pub fn verify_npkg_bytes_with_policy_for_isa(
    request: &NpkgVerifyPolicyRequest<'_>, target_isa: Option<&str>,
) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    let NpkgVerifyPolicyRequest { npkg_bytes, ref auth, manifest_override_json, symbol_receipts_override_json, ref replay_policy } = *request;
    let container = verify_npkg_container(npkg_bytes)?;
    let npkg_blake3 = encode_hex(blake3::hash(npkg_bytes).as_bytes());
    let witness_json = resolve_embedded_or_override_json(container.witness, symbol_receipts_override_json, "witness symbol receipts", "E_NPKG_WITNESS_MISMATCH", "E_NPKG_WITNESS_INVALID")?;

    let (slice_payload, actual_so_b3, verified_symbols, exported_symbols, out_isa) = if container.is_fat_multi_isa {
        let req_isa = target_isa.ok_or_else(|| werr("E_NPKG_TARGET_ISA_REQUIRED", "fat multi-ISA .npkg requires explicit target_isa"))?;
        let prof = NpkgCoreIsaProfile::parse_strict(req_isa).ok_or_else(|| werr("E_NPKG_ISA_SLICE_NOT_FOUND", format!("unsupported target_isa `{req_isa}`")))?;
        let slice = container.fat_slices.iter().find(|s| s.isa_profile() == prof).ok_or_else(|| werr("E_NPKG_ISA_SLICE_NOT_FOUND", format!("missing NFAT slice for `{req_isa}`")))?;
        let require_elf = !matches!(*auth, NpkgAuthPolicy::PinnedSpecZeroKey(_));
        let (syms, exp) = build_fat_slice_symbols(&container.symbols, container.exec_text, req_isa, slice.payload_slice(), require_elf)?;
        (slice.payload_slice(), *slice.artifact_blake3(), syms, exp, Some(req_isa.to_string()))
    } else {
        if let Some(req_isa) = target_isa {
            if container.symbols.is_empty() || !container.symbols.iter().all(|s| s.isa == req_isa) {
                return Err(werr("E_NPKG_ISA_SLICE_NOT_FOUND", format!("single-ISA .npkg does not match `{req_isa}`")));
            }
        }
        let text_vaddr = verify_exec_text_matches_elf_pf_x(container.payload, container.exec_text, container.flags, container.metadata_text_vaddr)?;
        let exp = audit_so_exported_symbols(container.payload)?;
        let syms = verify_symtab_matches_dynsym(&container.symbols, container.exec_text, text_vaddr, &exp)?;
        (container.payload, *blake3::hash(container.payload).as_bytes(), syms, exp, target_isa.map(ToOwned::to_owned))
    };

    let (auth_mode, pinned_spec_ids) = match *auth {
        NpkgAuthPolicy::PinnedSpecZeroKey(pinned) => {
            if manifest_override_json.is_some() {
                let _ = resolve_embedded_or_override_json(container.approval, manifest_override_json, "approval manifest", "E_NPKG_APPROVAL_MISMATCH", "E_NPKG_APPROVAL_INVALID")?;
            }
            verify_pinned_artifacts(&verified_symbols, pinned)?;
            pinned.check_policy(&container.abi_id, &container.contract_id, witness_json.is_some())?;
            let pinned_map = match witness_json {
                Some(raw) => Some(verify_keyless_witness_bundle(raw, &container, actual_so_b3, &exported_symbols, pinned, replay_policy)?),
                None => {
                    if matches!(replay_policy, NpkgReplayPolicy::RequireLiveReplay(_)) {
                        return Err(werr("E_WITNESS_LIVE_REPLAY_REQUIRED", "live replay requires embedded witness or .npkg v3"));
                    }
                    None
                }
            };
            (NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY, pinned_map)
        }
        NpkgAuthPolicy::LmsPubkey(pubkey) | NpkgAuthPolicy::LmsPubkeyAndPinnedSpec { pubkey, pinned_specs: _ } => {
            if matches!(replay_policy, NpkgReplayPolicy::RequireLiveReplay(_)) {
                return Err(werr("E_WITNESS_LIVE_REPLAY_REQUIRED", "legacy .npkg v1/v2 live replay is retired; repackage as .npkg v3"));
            }
            let opt_pinned = match *auth {
                NpkgAuthPolicy::LmsPubkeyAndPinnedSpec { pubkey: _, pinned_specs } => Some(pinned_specs),
                NpkgAuthPolicy::LmsPubkey(_) | NpkgAuthPolicy::PinnedSpecZeroKey(_) => None,
            };
            let manifest_json = resolve_embedded_or_override_json(container.approval, manifest_override_json, "approval manifest", "E_NPKG_APPROVAL_MISMATCH", "E_NPKG_APPROVAL_INVALID")?
                .ok_or_else(|| werr("E_NPKG_MISSING_APPROVAL", "missing approval manifest"))?;
            let (_, inputs, _, _, _) = verify_package_so_base(slice_payload, manifest_json, pubkey, None)?;
            if container.spec_id != inputs.spec_id || container.contract_id != inputs.contract_id || container.abi_id != inputs.abi_id {
                return Err(werr("E_NPKG_IDENTITY_MISMATCH", ".npkg header identity disagrees with verified LMS approval"));
            }
            if actual_so_b3 != inputs.so_blake3 || (!container.is_fat_multi_isa && container.artifact_blake3 != inputs.so_blake3) {
                return Err(werr("E_NPKG_ARTIFACT_HASH_MISMATCH", ".npkg artifact_blake3 disagrees with verified LMS approval"));
            }
            if let Some(pinned) = opt_pinned {
                verify_pinned_artifacts(&verified_symbols, pinned)?;
                pinned.check_policy(&container.abi_id, &container.contract_id, witness_json.is_some())?;
            }
            let mode = if opt_pinned.is_some() { NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC } else { NPKG_AUTH_MODE_LMS_PUBKEY };
            (mode, None)
        }
    };

    let exported_symbol_count = verified_symbols.len();
    Ok(VerifiedNpkgWitness {
        schema: NPKG_WITNESS_SCHEMA, status: NPKG_STATIC_UNREPLAYED_STATUS,
        verification_depth: None, code_bound: None, auth_mode,
        authenticated: true, admitted: false, verified: false, live_replayed: false,
        independent_kernel_verified: false, unverified_text_bytes: container.exec_text_len,
        uncovered_text_bytes: uncovered_span_bytes(container.exec_text_len, container.symbols.iter().map(|s| (s.offset, s.size))),
        wx_clean: true, npkg_blake3, header_blake3: encode_hex(&container.header_blake3),
        spec_id: encode_hex(&container.spec_id), contract_id: encode_hex(&container.contract_id),
        abi_id: encode_hex(&container.abi_id), artifact_blake3: encode_hex(&container.artifact_blake3),
        so_blake3: encode_hex(&actual_so_b3), exec_text_blake3: encode_hex(&container.exec_text_blake3),
        exec_text_off: container.exec_text_off, exec_text_len: container.exec_text_len,
        exported_symbol_count, authenticated_symbol_count: exported_symbol_count,
        replayed_symbol_count: 0, verified_symbol_count: 0, symbols: verified_symbols,
        execution_model: None, exec_fn: None, peak_stack_fn: None, proven_execution_bound: None,
        pinned_spec_ids, target_isa: out_isa,
    })
}
