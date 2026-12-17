#![forbid(unsafe_code)]
//! Trusted zero-`unsafe` `.npkg` container integrity, ELF64 `PF_X` / `.dynsym` equivalence,
//! SP 800-208 LMS approval, and live triple-kernel Option B replay verifier.
//!
//! Enforces strict single-read bounded buffering (`<= 256 MiB`), exhaustive zero-wildcard
//! header/alignment/zero-padding/BLAKE3 checks, cryptographic byte-for-byte equivalence
//! between `.npkg` `exec_text` and ELF64 `LoaderImage` `PF_X`, exact 1-to-1 bijection
//! between the `.npkg` flat symtab and ELF64 `.dynsym` exported `STT_FUNC`s, and delegates
//! proof admission directly into `verify_package_so_base` + `verify_package_so_with_live_replay`.

use std::collections::{BTreeMap, BTreeSet};
use noble_pcc::loader_image::{DynamicCarrier, LoaderImage};
use noble_pcc::pqc_lms::{encode_hex, LmsPublicKey};
use noble_pcc::release::{ReleasePolicy, RELEASE_PERMITTED_AXIOMS};
use noble_pcc_elf_core::elf64_loader::{
    parse_elf64_header, read_u16_le, read_u32_le, read_u64_le, PtLoadEntry, ELF64_PHENTSIZE,
    ET_DYN, PF_R, PF_W, PF_X,
};
use noble_verify_core::npkg_core::{
    verify_npkg_structural_bytes, NpkgCoreError, NpkgCoreErrorKind, NpkgCoreIsaProfile,
    NpkgFatSliceRecord, NPKG_FLAG_FAT_MULTI_ISA, NPKG_KNOWN_FLAGS_MASK, NPKG_MAGIC_V2,
    NPKG_VERSION_V2,
};
use serde::Serialize;

mod cli;
pub use cli::{run_verify_npkg_cli, run_verify_npkg_cli_with_env};
mod pinned;
pub mod store_linked;
use pinned::{verify_pinned_artifacts, verify_pinned_spec_coverage};
pub use pinned::{
    parse_pinned_spec_manifest_json, PinnedSpecPolicy, NPKG_PINNED_SPEC_MANIFEST_SCHEMA,
    NPKG_PINNED_SPEC_MANIFEST_SCHEMA_V1,
};

use crate::bound::CertifiedExecutionBound;
use crate::live_replay_so::{
    replay_symbol_option_b_export, verify_pinned_replay_kernels, PackageSoLiveReplayConfig,
    SymbolReplayTarget, VerifiedReplayKernelPins, STATEMENT_CHECKED_UNADMITTED_STATUS,
};
use crate::multisym_so::{
    compute_symbol_receipt_bundle_blake3, verify_package_so_with_live_replay_and_bounds,
    PackageSoBoundsOptions, SymbolReceiptDigestInput, UntrustedSymbolReceiptBundle,
    UntrustedSymbolReceiptEntry, VerifiedSymbolReceiptsSummary, SYMBOL_RECEIPT_BUNDLE_SCHEMA,
};
use crate::package_so::{verify_package_so_base, AUTHENTICATED_UNREPLAYED_STATUS};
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
pub const NPKG_SYM_ISA_MAX: usize = 48;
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
/// Static verification authenticated exact bytes, consumer pins and complete executable-span
/// coverage. No proof obligation was discharged, so `admitted`/`verified` stay false.
pub const NPKG_STATIC_UNREPLAYED_STATUS: &str = AUTHENTICATED_UNREPLAYED_STATUS;
/// Live replay checked the submitted statement through the pinned kernels. Diagnostics only:
/// generic export replay never carries consumer proof authority.
pub const NPKG_LIVE_REPLAYED_STATUS: &str = STATEMENT_CHECKED_UNADMITTED_STATUS;
pub const NPKG_AUTH_MODE_LMS_PUBKEY: &str = "lms_pubkey";
pub const NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY: &str = "pinned_spec_id_zero_key";
pub const NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC: &str = "lms_pubkey+pinned_spec_id";

const MAX_PUBKEY_JSON_BYTES: u64 = 64 * 1024;
const MAX_PINNED_SPEC_MANIFEST_BYTES: u64 = 1024 * 1024;
const MAX_NPKG_TEXT_BYTES: usize = 262_144;
const MAX_NPKG_EXEC_PADDING_BYTES: usize = 63;
const MAX_NPKG_DYNSYM_ENTRIES: u32 = 65_536;
const ELF64_SYM_SIZE: u64 = 24;
const STB_GLOBAL: u8 = 1;
const STT_FUNC: u8 = 2;
const STT_GNU_IFUNC: u8 = 10;
const SHN_LORESERVE: u16 = 0xff00;
const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;
const PT_TLS: u32 = 7;
const PT_GNU_STACK: u32 = 0x6474_e551;
const DT_NULL: i64 = 0;
const DT_HASH: i64 = 4;
const DT_STRTAB: i64 = 5;
const DT_SYMTAB: i64 = 6;
const DT_STRSZ: i64 = 10;
const DT_SYMENT: i64 = 11;
const DT_SONAME: i64 = 14;
const DT_FLAGS: i64 = 30;
const DF_TEXTREL: u64 = 0x4;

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
    LmsPubkeyAndPinnedSpec {
        pubkey: &'a LmsPublicKey,
        pinned_specs: &'a PinnedSpecPolicy,
    },
}

/// Request inputs for [`verify_npkg_bytes`] (SP 800-208 LMS pubkey mode).
#[derive(Clone, Debug)]
pub struct NpkgVerifyRequest<'a> {
    pub npkg_bytes: &'a [u8],
    pub pubkey: &'a LmsPublicKey,
    pub manifest_override_json: Option<&'a str>,
    pub symbol_receipts_override_json: Option<&'a str>,
    pub replay_policy: NpkgReplayPolicy<'a>,
}

/// Request inputs for [`verify_npkg_bytes_with_policy`] (LMS pubkey and/or keyless pinned-artifact mode).
#[derive(Clone, Debug)]
pub struct NpkgVerifyPolicyRequest<'a> {
    pub npkg_bytes: &'a [u8],
    pub auth: NpkgAuthPolicy<'a>,
    pub manifest_override_json: Option<&'a str>,
    pub symbol_receipts_override_json: Option<&'a str>,
    pub replay_policy: NpkgReplayPolicy<'a>,
}

/// Sealed verified `.npkg` flat symbol table entry bound 1-to-1 to ELF64 `.dynsym`
/// (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgSymbol {
    name: String,
    offset: u32,
    size: u32,
    stack_bound: u32,
    isa: String,
    vaddr: u64,
    slice_blake3: String,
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

/// Sealed `.npkg` verification verdict minted SOLELY by [`verify_npkg_bytes`] /
/// [`verify_npkg_bytes_with_policy`] (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgWitness {
    schema: &'static str,
    status: &'static str,
    auth_mode: &'static str,
    authenticated: bool,
    admitted: bool,
    verified: bool,
    live_replayed: bool,
    independent_kernel_verified: bool,
    unverified_text_bytes: u64,
    wx_clean: bool,
    npkg_blake3: String,
    header_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    so_blake3: String,
    exec_text_blake3: String,
    exec_text_off: u64,
    exec_text_len: u64,
    exported_symbol_count: usize,
    authenticated_symbol_count: usize,
    replayed_symbol_count: usize,
    verified_symbol_count: usize,
    symbols: Vec<VerifiedNpkgSymbol>,
    execution_model: Option<String>,
    exec_fn: Option<String>,
    peak_stack_fn: Option<String>,
    proven_execution_bound: Option<CertifiedExecutionBound>,
    symbol_receipts: Option<VerifiedSymbolReceiptsSummary>,
    /// `null` when no validated witness supplied independently authenticated `spec_id` bindings.
    pinned_spec_ids: Option<BTreeMap<String, String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    replayed_kernel_pins: Option<VerifiedReplayKernelPins>,
    #[serde(skip_serializing_if = "Option::is_none")]
    target_isa: Option<String>,
}

impl VerifiedNpkgWitness {
    pub const fn schema(&self) -> &'static str { self.schema }
    pub const fn status(&self) -> &'static str { self.status }
    pub const fn auth_mode(&self) -> &'static str { self.auth_mode }
    pub const fn authenticated(&self) -> bool { self.authenticated }
    pub const fn admitted(&self) -> bool { self.admitted }
    pub const fn verified(&self) -> bool { self.verified }
    pub const fn live_replayed(&self) -> bool { self.live_replayed }
    pub const fn independent_kernel_verified(&self) -> bool { self.independent_kernel_verified }
    pub const fn unverified_text_bytes(&self) -> u64 { self.unverified_text_bytes }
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
    pub fn symbol_receipts(&self) -> Option<&VerifiedSymbolReceiptsSummary> { self.symbol_receipts.as_ref() }
    pub fn pinned_spec_ids(&self) -> Option<&BTreeMap<String, String>> { self.pinned_spec_ids.as_ref() }
    pub fn replayed_kernel_pins(&self) -> Option<&VerifiedReplayKernelPins> { self.replayed_kernel_pins.as_ref() }
    pub fn target_isa(&self) -> Option<&str> { self.target_isa.as_deref() }
}

struct ParsedFlatSymbol {
    name: String,
    offset: u32,
    size: u32,
    stack_bound: u32,
    isa: String,
}

struct VerifiedNpkgContainer<'a> {
    is_fat_multi_isa: bool,
    flags: u32,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    exec_text_off: u64,
    exec_text_len: u64,
    exec_text_blake3: [u8; 32],
    header_blake3: [u8; 32],
    metadata_text_vaddr: Option<u64>,
    symbols: Vec<ParsedFlatSymbol>,
    fat_slices: Vec<NpkgFatSliceRecord<'a>>,
    exec_text: &'a [u8],
    payload: &'a [u8],
    witness: &'a [u8],
    approval: &'a [u8],
}

fn map_core_npkg_err(err: NpkgCoreError) -> WitnessCheckError {
    let NpkgCoreError { kind, code: _, message } = err;
    let mapped_code = match kind {
        NpkgCoreErrorKind::TooShort => "E_NPKG_TOO_SHORT",
        NpkgCoreErrorKind::TooLarge => "E_NPKG_TOO_LARGE",
        NpkgCoreErrorKind::BadMagic => "E_NPKG_BAD_MAGIC",
        NpkgCoreErrorKind::BadVersion => "E_NPKG_BAD_VERSION",
        NpkgCoreErrorKind::UnknownFlags => "E_NPKG_UNKNOWN_FLAGS",
        NpkgCoreErrorKind::NonZeroReserved => "E_NPKG_NONZERO_RESERVED",
        NpkgCoreErrorKind::FlagMismatch => "E_NPKG_FLAG_MISMATCH",
        NpkgCoreErrorKind::LengthMismatch => "E_NPKG_LENGTH_MISMATCH",
        NpkgCoreErrorKind::HeaderHashMismatch => "E_NPKG_HEADER_HASH_MISMATCH",
        NpkgCoreErrorKind::BadSymtab => "E_NPKG_BAD_SYMTAB_ENTRY_SIZE",
        NpkgCoreErrorKind::SectionOob => "E_NPKG_SECTION_OOB",
        NpkgCoreErrorKind::Unaligned => "E_NPKG_UNALIGNED_SECTION",
        NpkgCoreErrorKind::Overlap => "E_NPKG_OVERLAP",
        NpkgCoreErrorKind::PaddingTamper => "E_NPKG_NONZERO_PADDING",
        NpkgCoreErrorKind::SectionHashMismatch => "E_NPKG_SECTION_HASH_MISMATCH",
        NpkgCoreErrorKind::ArtifactHashMismatch => "E_NPKG_ARTIFACT_HASH_MISMATCH",
        NpkgCoreErrorKind::BadSymbol | NpkgCoreErrorKind::SymbolForged => "E_NPKG_BAD_SYMBOL",
        NpkgCoreErrorKind::DuplicateSymbol => "E_NPKG_DUPLICATE_SYMBOL",
        NpkgCoreErrorKind::UnknownIsa => "E_NPKG_UNKNOWN_ISA",
        NpkgCoreErrorKind::InvalidFat => "E_NPKG_INVALID_FAT",
        NpkgCoreErrorKind::DuplicateIsaProfile => "E_NPKG_DUPLICATE_ISA",
        NpkgCoreErrorKind::SliceHashMismatch => "E_NPKG_SLICE_HASH_MISMATCH",
        NpkgCoreErrorKind::SpecIdMismatch => "E_NPKG_IDENTITY_MISMATCH",
        NpkgCoreErrorKind::ExecTextHashMismatch => "E_NPKG_EXEC_TEXT_MISMATCH",
        NpkgCoreErrorKind::LmsSignatureInvalid => "E_NPKG_APPROVAL_INVALID",
    };
    werr(mapped_code, message)
}

fn verify_npkg_container(bytes: &[u8]) -> Result<VerifiedNpkgContainer<'_>, WitnessCheckError> {
    // Delegate 100% of binary header, section-bounds, zero-gap, BLAKE3, flat symtab, and
    // NFAT fat-directory verification to `#![no_std]` `noble_verify_core::npkg_core`.
    let core_view = verify_npkg_structural_bytes(bytes).map_err(map_core_npkg_err)?;

    let header_sz_u64 = u64::try_from(NPKG_HEADER_SIZE)
        .map_err(|_| werr("E_NPKG_SECTION_OOB", "header size overflow"))?;
    if core_view.symtab_count() > 0 && core_view.symtab_off() != header_sz_u64 {
        return Err(werr(
            "E_NPKG_UNALIGNED_SECTION",
            format!("non-empty symtab must start at offset {header_sz_u64}, got {}", core_view.symtab_off()),
        ));
    }
    if !core_view.metadata_off().is_multiple_of(NPKG_SECTION_ALIGN) {
        return Err(werr(
            "E_NPKG_UNALIGNED_SECTION",
            format!("metadata_off 0x{:x} not 8-byte aligned", core_view.metadata_off()),
        ));
    }
    if core_view.witness_len() > 0 && !core_view.witness_off().is_multiple_of(NPKG_SECTION_ALIGN) {
        return Err(werr(
            "E_NPKG_UNALIGNED_SECTION",
            format!("witness_off 0x{:x} not 8-byte aligned", core_view.witness_off()),
        ));
    }
    if core_view.approval_len() > 0 && !core_view.approval_off().is_multiple_of(NPKG_SECTION_ALIGN) {
        return Err(werr(
            "E_NPKG_UNALIGNED_SECTION",
            format!("approval_off 0x{:x} not 8-byte aligned", core_view.approval_off()),
        ));
    }

    let spec_id = *core_view.spec_id();
    let contract_id = *core_view.contract_id();
    let abi_id = *core_view.abi_id();

    let metadata_str = std::str::from_utf8(core_view.metadata_slice())
        .map_err(|e| werr("E_NPKG_INVALID_METADATA", format!("metadata section is not valid UTF-8: {e}")))?;
    let meta_val = parse_strict_json(
        metadata_str,
        "E_WITNESS_DUPLICATE_JSON_KEY",
        "E_NPKG_INVALID_METADATA",
        "npkg metadata",
    )?;
    for (field, expected_b3) in [
        ("spec_id", &spec_id),
        ("contract_id", &contract_id),
        ("abi_id", &abi_id),
    ] {
        let field_hex = meta_val
            .get(field)
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| werr("E_NPKG_INVALID_METADATA", format!("metadata missing string `{field}`")))?;
        let parsed_b3 = decode_strict_hex_32(field_hex, field)
            .map_err(|e| werr("E_NPKG_METADATA_ID_MISMATCH", e.message))?;
        if parsed_b3 != *expected_b3 {
            return Err(werr(
                "E_NPKG_METADATA_ID_MISMATCH",
                format!("metadata `{field}` disagrees with .npkg header"),
            ));
        }
    }
    let metadata_text_vaddr = match meta_val.get("text_vaddr") {
        None | Some(serde_json::Value::Null) => None,
        Some(v) => Some(v.as_u64().ok_or_else(|| {
            werr("E_NPKG_INVALID_METADATA", "metadata `text_vaddr` must be an unsigned integer")
        })?),
    };

    let symbols: Vec<ParsedFlatSymbol> = core_view
        .symbols()
        .iter()
        .map(|s| ParsedFlatSymbol {
            name: s.name().to_string(),
            offset: s.exec_offset(),
            size: s.size_bytes(),
            stack_bound: s.stack_bound_bytes(),
            isa: s.isa().to_string(),
        })
        .collect();

    Ok(VerifiedNpkgContainer {
        is_fat_multi_isa: core_view.is_fat_multi_isa(),
        flags: core_view.flags(),
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3: *core_view.artifact_blake3(),
        exec_text_off: core_view.exec_text_off(),
        exec_text_len: core_view.exec_text_len(),
        exec_text_blake3: *core_view.exec_text_blake3(),
        header_blake3: *core_view.header_blake3(),
        metadata_text_vaddr,
        symbols,
        fat_slices: core_view.fat_slices().to_vec(),
        exec_text: core_view.exec_text_slice(),
        payload: core_view.payload_slice(),
        witness: core_view.witness_slice(),
        approval: core_view.approval_slice(),
    })
}

fn verify_exec_text_matches_elf_pf_x(
    payload: &[u8],
    exec_text: &[u8],
    flags: u32,
    metadata_text_vaddr: Option<u64>,
) -> Result<u64, WitnessCheckError> {
    if (flags & FLAG_ELF_DYN) == 0 {
        return Err(werr(
            "E_NPKG_UNSUPPORTED_ELF_KIND",
            "verify-npkg requires FLAG_ELF_DYN shared library payload",
        ));
    }
    if (flags & FLAG_HAS_EXEC_TEXT) == 0 || exec_text.is_empty() {
        return Err(werr(
            "E_NPKG_EXEC_TEXT_MISMATCH",
            "verify-npkg requires non-empty FLAG_HAS_EXEC_TEXT section matching ELF64 PF_X",
        ));
    }
    let ehdr = parse_elf64_header(payload)
        .map_err(|e| werr("E_WITNESS_ELF_HEADER", format!("ELF64 payload header invalid: {e:?}")))?;
    if ehdr.e_type != ET_DYN {
        return Err(werr(
            "E_WITNESS_ELF_TYPE",
            format!("payload ELF64 e_type ({}) != ET_DYN ({ET_DYN})", ehdr.e_type),
        ));
    }
    let loader_img = LoaderImage::<DynamicCarrier>::from_bytes(payload.to_vec(), 0)
        .map_err(|e| werr("E_WITNESS_LOADER_IMAGE", format!("LoaderImage<DynamicCarrier> rejected payload: {e}")))?;
    let exec_segs: Vec<_> = loader_img
        .pt_loads()
        .iter()
        .filter(|s| (s.p_flags & PF_X) != 0)
        .collect();
    if exec_segs.len() != 1 {
        return Err(werr(
            "E_NPKG_EXEC_TEXT_MISMATCH",
            format!("expected exactly 1 PF_X PT_LOAD in payload, found {}", exec_segs.len()),
        ));
    }
    let seg = exec_segs[0];
    if (seg.p_flags & PF_W) != 0 {
        return Err(werr("E_WITNESS_ELF_WX_VIOLATION", "payload PF_X PT_LOAD violates W^X"));
    }
    if seg.p_memsz != seg.p_filesz {
        return Err(werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "payload PF_X has non-file-backed bytes"));
    }
    let off = usize::try_from(seg.p_offset)
        .map_err(|_| werr("E_NPKG_EXEC_TEXT_MISMATCH", "PF_X p_offset overflow"))?;
    let sz = usize::try_from(seg.p_filesz)
        .map_err(|_| werr("E_NPKG_EXEC_TEXT_MISMATCH", "PF_X p_filesz overflow"))?;
    let end = off
        .checked_add(sz)
        .filter(|&e| e <= payload.len())
        .ok_or_else(|| werr("E_NPKG_EXEC_TEXT_MISMATCH", "PF_X slice exceeds payload bounds"))?;
    let loader_pf_x = &payload[off..end];
    if exec_text != loader_pf_x {
        return Err(werr(
            "E_NPKG_EXEC_TEXT_MISMATCH",
            format!(
                ".npkg exec_text ({} B, blake3 `{}`) diverges from ELF64 loader-view PF_X ({} B, blake3 `{}`)",
                exec_text.len(),
                encode_hex(blake3::hash(exec_text).as_bytes()),
                loader_pf_x.len(),
                encode_hex(blake3::hash(loader_pf_x).as_bytes()),
            ),
        ));
    }
    if let Some(meta_tv) = metadata_text_vaddr {
        if meta_tv != seg.p_vaddr {
            return Err(werr(
                "E_NPKG_METADATA_ID_MISMATCH",
                format!("metadata text_vaddr (0x{meta_tv:x}) != ELF64 PF_X p_vaddr (0x{:x})", seg.p_vaddr),
            ));
        }
    }
    Ok(seg.p_vaddr)
}

fn verify_symtab_matches_dynsym(
    flat_symbols: &[ParsedFlatSymbol],
    exec_text: &[u8],
    text_vaddr: u64,
    exported_symbols: &BTreeMap<String, ([u8; 32], usize, u64)>,
) -> Result<Vec<VerifiedNpkgSymbol>, WitnessCheckError> {
    if flat_symbols.is_empty() || flat_symbols.len() != exported_symbols.len() {
        return Err(werr(
            "E_NPKG_SYMTAB_MISMATCH",
            format!(
                ".npkg symtab count ({}) != ELF64 .dynsym exported STT_FUNC count ({})",
                flat_symbols.len(),
                exported_symbols.len()
            ),
        ));
    }
    let mut verified_syms = Vec::with_capacity(flat_symbols.len());
    let mut seen_elf = BTreeSet::new();
    for sym in flat_symbols {
        let Some(&(elf_slice_b3, elf_size, elf_vaddr)) = exported_symbols.get(&sym.name) else {
            return Err(werr(
                "E_NPKG_SYMTAB_MISMATCH",
                format!(".npkg symtab symbol `{}` not exported in ELF64 .dynsym", sym.name),
            ));
        };
        let expected_rel_u64 = elf_vaddr.checked_sub(text_vaddr).ok_or_else(|| {
            werr(
                "E_NPKG_SYMTAB_MISMATCH",
                format!("ELF64 symbol `{}` vaddr 0x{elf_vaddr:x} < text_vaddr 0x{text_vaddr:x}", sym.name),
            )
        })?;
        let sym_off_u64 = u64::from(sym.offset);
        let sym_size_usize = usize::try_from(sym.size)
            .map_err(|_| werr("E_NPKG_SYMTAB_MISMATCH", format!("symbol `{}` size overflow", sym.name)))?;
        if sym_off_u64 != expected_rel_u64 || sym_size_usize != elf_size {
            return Err(werr(
                "E_NPKG_SYMTAB_MISMATCH",
                format!(
                    ".npkg symtab `{}` (offset={sym_off_u64}, size={sym_size_usize}) != ELF64 .dynsym (rel_offset={expected_rel_u64}, st_size={elf_size})",
                    sym.name
                ),
            ));
        }
        let rel_start = usize::try_from(sym.offset)
            .map_err(|_| werr("E_NPKG_SYMTAB_MISMATCH", "symbol offset overflow"))?;
        let rel_end = rel_start
            .checked_add(sym_size_usize)
            .filter(|&e| e <= exec_text.len())
            .ok_or_else(|| werr("E_NPKG_SYMTAB_MISMATCH", "symbol slice exceeds exec_text"))?;
        let actual_slice_b3 = *blake3::hash(&exec_text[rel_start..rel_end]).as_bytes();
        if actual_slice_b3 != elf_slice_b3 {
            return Err(werr(
                "E_NPKG_EXEC_TEXT_MISMATCH",
                format!(".npkg exec_text slice for `{}` disagrees with ELF64 PF_X slice", sym.name),
            ));
        }
        seen_elf.insert(sym.name.as_str());
        verified_syms.push(VerifiedNpkgSymbol {
            name: sym.name.clone(),
            offset: sym.offset,
            size: sym.size,
            stack_bound: sym.stack_bound,
            isa: sym.isa.clone(),
            vaddr: elf_vaddr,
            slice_blake3: encode_hex(&actual_slice_b3),
        });
    }
    for elf_name in exported_symbols.keys() {
        if !seen_elf.contains(elf_name.as_str()) {
            return Err(werr(
                "E_NPKG_SYMTAB_MISMATCH",
                format!("ELF64 .dynsym exported symbol `{elf_name}` missing from .npkg symtab"),
            ));
        }
    }
    verified_syms.sort_by_key(|s| s.offset);
    Ok(verified_syms)
}

fn resolve_embedded_or_override_json<'a>(
    embedded_bytes: &'a [u8],
    override_json: Option<&'a str>,
    label: &'static str,
    mismatch_code: &'static str,
    invalid_code: &'static str,
) -> Result<Option<&'a str>, WitnessCheckError> {
    let embedded = if embedded_bytes.is_empty() {
        None
    } else {
        let s = std::str::from_utf8(embedded_bytes)
            .map_err(|e| werr(invalid_code, format!("embedded {label} is not valid UTF-8: {e}")))?;
        let v = parse_strict_json(s, "E_WITNESS_DUPLICATE_JSON_KEY", invalid_code, label)?;
        Some((s, v))
    };
    match (embedded, override_json) {
        (Some((_, emb_val)), Some(ov_str)) => {
            let ov_val = parse_strict_json(ov_str, "E_WITNESS_DUPLICATE_JSON_KEY", invalid_code, label)?;
            if emb_val != ov_val {
                return Err(werr(
                    mismatch_code,
                    format!("CLI override {label} disagrees with embedded .npkg {label} section"),
                ));
            }
            Ok(Some(ov_str))
        }
        (Some((emb_str, _)), None) => Ok(Some(emb_str)),
        (None, Some(ov_str)) => {
            let _ = parse_strict_json(ov_str, "E_WITNESS_DUPLICATE_JSON_KEY", invalid_code, label)?;
            Ok(Some(ov_str))
        }
        (None, None) => Ok(None),
    }
}

/// Parse a caller-pinned SP 800-208 `LMS_SHAKE_M32_H5` public key from strict JSON.
/// Accepts `"lms_pubkey_hex"` (preferred), `"pubkey_hex"`, or `"public_key_hex"`.
pub fn parse_lms_pubkey_json(raw_json: &str) -> Result<LmsPublicKey, WitnessCheckError> {
    let val = parse_strict_json(
        raw_json,
        "E_WITNESS_DUPLICATE_JSON_KEY",
        "E_WITNESS_INVALID_PUBKEY_JSON",
        "pubkey",
    )?;
    let Some(obj) = val.as_object() else {
        return Err(werr("E_WITNESS_INVALID_PUBKEY_JSON", "pubkey JSON root must be an object"));
    };
    let mut found: Option<&str> = None;
    for key in ["lms_pubkey_hex", "pubkey_hex", "public_key_hex"] {
        if let Some(field_val) = obj.get(key) {
            let hex = field_val.as_str().ok_or_else(|| {
                werr(
                    "E_WITNESS_INVALID_PUBKEY_JSON",
                    format!("pubkey JSON field `{key}` must be a string"),
                )
            })?;
            let trimmed = hex.trim();
            if let Some(prev) = found {
                if prev != trimmed {
                    return Err(werr(
                        "E_WITNESS_INVALID_PUBKEY_JSON",
                        format!("pubkey JSON aliases disagree on `{key}`"),
                    ));
                }
            } else {
                found = Some(trimmed);
            }
        }
    }
    let hex = found.ok_or_else(|| {
        werr(
            "E_WITNESS_INVALID_PUBKEY_JSON",
            "pubkey JSON missing required `lms_pubkey_hex` / `pubkey_hex` / `public_key_hex` field",
        )
    })?;
    parse_lms_pubkey_hex(hex)
}

fn map_npkg_vaddr_in_pt_loads<'a>(
    so_bytes: &'a [u8],
    pt_loads: &[PtLoadEntry],
    vaddr: u64,
    size: u64,
    label: &str,
) -> Result<&'a [u8], WitnessCheckError> {
    let vaddr_end = vaddr.checked_add(size).ok_or_else(|| {
        werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", format!("{label} vaddr+size overflow"))
    })?;
    for seg in pt_loads {
        let seg_file_end = seg
            .p_vaddr
            .checked_add(seg.p_filesz)
            .ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PT_LOAD vaddr+filesz overflow"))?;
        if vaddr >= seg.p_vaddr && vaddr_end <= seg_file_end {
            if (seg.p_flags & PF_R) == 0 || (seg.p_flags & PF_X) != 0 {
                return Err(werr(
                    "E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH",
                    format!("covering PT_LOAD for {label} has invalid flags 0x{:x}", seg.p_flags),
                ));
            }
            let mapped_off = seg
                .p_offset
                .checked_add(vaddr.saturating_sub(seg.p_vaddr))
                .and_then(|v| usize::try_from(v).ok())
                .ok_or_else(|| {
                    werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", format!("{label} offset overflow"))
                })?;
            let len = usize::try_from(size).map_err(|_| {
                werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", format!("{label} size overflow"))
            })?;
            let mapped_end = mapped_off
                .checked_add(len)
                .filter(|&e| e <= so_bytes.len())
                .ok_or_else(|| {
                    werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", format!("{label} mapped slice OOB"))
                })?;
            return Ok(&so_bytes[mapped_off..mapped_end]);
        }
    }
    Err(werr(
        "E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH",
        format!("{label} range [0x{vaddr:x}, 0x{vaddr_end:x}) not file-backed by any PT_LOAD"),
    ))
}

fn set_unique_dt_entry(slot: &mut Option<u64>, val: u64, name: &str) -> Result<(), WitnessCheckError> {
    if slot.replace(val).is_some() {
        return Err(werr("E_WITNESS_ELF_DYNAMIC", format!("duplicate {name} entry in PT_DYNAMIC")));
    }
    Ok(())
}

fn npkg_elf_sysv_hash(name: &[u8]) -> u32 {
    let mut h = 0u32;
    for &b in name {
        h = h.wrapping_shl(4).wrapping_add(u32::from(b));
        let g = h & 0xf000_0000;
        if g != 0 {
            h ^= g >> 24;
        }
        h &= !g;
    }
    h
}

fn npkg_read_dynstr_cstr(dynstr: &[u8], off: u32) -> Result<&str, WitnessCheckError> {
    let start = usize::try_from(off).map_err(|_| werr("E_WITNESS_ELF_DYNSYM", "st_name overflow"))?;
    let tail = dynstr
        .get(start..)
        .ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", format!("st_name 0x{off:x} OOB in DT_STRTAB")))?;
    let nul = tail
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "unterminated string in DT_STRTAB"))?;
    std::str::from_utf8(&tail[..nul])
        .map_err(|_| werr("E_WITNESS_ELF_DYNSYM", "non-UTF8 symbol name in DT_STRTAB"))
}

fn npkg_lookup_sysv_hash(
    hash_tbl: &[u8],
    nbucket: u32,
    nchain: u32,
    dynsym: &[u8],
    dynstr: &[u8],
    target: &str,
) -> Result<Option<u32>, WitnessCheckError> {
    let bucket_rem = npkg_elf_sysv_hash(target.as_bytes())
        .checked_rem(nbucket)
        .ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH nbucket == 0"))?;
    let bucket_idx = usize::try_from(bucket_rem)
        .map_err(|_| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH bucket overflow"))?;
    let chains_base = usize::try_from(nbucket)
        .ok()
        .and_then(|n| n.checked_mul(4))
        .and_then(|n| n.checked_add(8))
        .ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "nbucket overflow"))?;
    let mut cur = read_u32_le(hash_tbl, bucket_idx.saturating_mul(4).saturating_add(8))
        .ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH bucket truncated"))?;
    let mut steps = 0u32;
    while cur != 0 {
        if steps >= nchain || cur >= nchain {
            return Err(werr(
                "E_WITNESS_ELF_DYNSYM_HASH",
                format!("DT_HASH chain cycle or OOB index {cur} >= {nchain}"),
            ));
        }
        let sym_off = usize::try_from(cur)
            .map_err(|_| werr("E_WITNESS_ELF_DYNSYM_HASH", "sym idx overflow"))?
            .saturating_mul(24);
        let st_name = read_u32_le(dynsym, sym_off)
            .ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "dynsym truncated"))?;
        if npkg_read_dynstr_cstr(dynstr, st_name)? == target {
            return Ok(Some(cur));
        }
        let ch_off = usize::try_from(cur)
            .map_err(|_| werr("E_WITNESS_ELF_DYNSYM_HASH", "chain idx overflow"))?
            .saturating_mul(4)
            .saturating_add(chains_base);
        cur = read_u32_le(hash_tbl, ch_off)
            .ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH chain truncated"))?;
        steps = steps.saturating_add(1);
    }
    Ok(None)
}

type ExportedElfSymbols = BTreeMap<String, ([u8; 32], usize, u64)>;

/// Pure loader-view ELF64 `.dynsym` + `PT_DYNAMIC` + zero-unverified-RX audit for keyless `.npkg` mode.
fn audit_npkg_elf_dynsym_zero_unverified(
    so_bytes: &[u8],
) -> Result<ExportedElfSymbols, WitnessCheckError> {
    let ehdr = parse_elf64_header(so_bytes)
        .map_err(|e| werr("E_WITNESS_ELF_HEADER", format!("ELF64 header invalid: {e:?}")))?;
    if ehdr.e_type != ET_DYN {
        return Err(werr("E_WITNESS_ELF_TYPE", format!("expected ET_DYN, got {}", ehdr.e_type)));
    }
    let loader_img = LoaderImage::<DynamicCarrier>::from_bytes(so_bytes.to_vec(), 0)
        .map_err(|e| werr("E_WITNESS_LOADER_IMAGE", format!("LoaderImage<DynamicCarrier> rejected .so: {e}")))?;
    let phoff = usize::try_from(ehdr.e_phoff).map_err(|_| werr("E_WITNESS_ELF_PHDR", "e_phoff overflow"))?;
    let pt_loads = loader_img.pt_loads();

    let (mut pt_dynamic_count, mut gnu_stack_count) = (0usize, 0usize);
    let (mut dt_hash, mut dt_strtab, mut dt_symtab, mut dt_strsz, mut dt_syment, mut dt_soname, mut dt_flags) =
        (None, None, None, None, None, None, None);
    for idx in 0..usize::from(ehdr.e_phnum) {
        let base = idx
            .checked_mul(usize::from(ELF64_PHENTSIZE))
            .and_then(|o| phoff.checked_add(o))
            .ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PHDR overflow"))?;
        let p_type = read_u32_le(so_bytes, base).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PHDR truncated"))?;
        let p_flags = read_u32_le(so_bytes, base.saturating_add(4)).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PHDR flags"))?;
        if p_type == PT_INTERP { return Err(werr("E_WITNESS_ELF_INTERP_FORBIDDEN", "forbidden PT_INTERP")); }
        if p_type == PT_TLS { return Err(werr("E_WITNESS_ELF_TLS_FORBIDDEN", "forbidden PT_TLS")); }
        if p_type == PT_GNU_STACK {
            if (p_flags & PF_X) != 0 {
                return Err(werr("E_WITNESS_ELF_EXEC_STACK_FORBIDDEN", format!("PT_GNU_STACK PF_X (0x{p_flags:x})")));
            }
            gnu_stack_count = gnu_stack_count.saturating_add(1);
            continue;
        }
        if p_type != PT_DYNAMIC { continue; }
        pt_dynamic_count = pt_dynamic_count.saturating_add(1);
        if pt_dynamic_count > 1 { return Err(werr("E_WITNESS_ELF_PHDR", "multiple PT_DYNAMIC headers")); }
        let p_off_u64 = read_u64_le(so_bytes, base.saturating_add(8)).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PT_DYNAMIC offset"))?;
        let p_vaddr = read_u64_le(so_bytes, base.saturating_add(16)).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PT_DYNAMIC vaddr"))?;
        let p_filesz = read_u64_le(so_bytes, base.saturating_add(32)).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PT_DYNAMIC filesz"))?;
        let p_memsz = read_u64_le(so_bytes, base.saturating_add(40)).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PT_DYNAMIC memsz"))?;
        if p_memsz != p_filesz || p_filesz < 16 || !p_filesz.is_multiple_of(16) {
            return Err(werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", "PT_DYNAMIC size/memsz invalid"));
        }
        let p_off = usize::try_from(p_off_u64).map_err(|_| werr("E_WITNESS_ELF_PHDR", "PT_DYNAMIC offset overflow"))?;
        let p_sz = usize::try_from(p_filesz).map_err(|_| werr("E_WITNESS_ELF_PHDR", "PT_DYNAMIC filesz overflow"))?;
        let end = p_off.checked_add(p_sz).filter(|&e| e <= so_bytes.len()).ok_or_else(|| werr("E_WITNESS_ELF_PHDR", "PT_DYNAMIC OOB"))?;
        let raw_dyn_slice = &so_bytes[p_off..end];
        if map_npkg_vaddr_in_pt_loads(so_bytes, pt_loads, p_vaddr, p_filesz, "PT_DYNAMIC")? != raw_dyn_slice {
            return Err(werr("E_WITNESS_ELF_DYNAMIC_VIEW_MISMATCH", "PT_DYNAMIC file slice disagrees with PT_LOAD-mapped bytes"));
        }
        let (mut cur, mut saw_dt_null) = (0usize, false);
        while cur.saturating_add(16) <= raw_dyn_slice.len() {
            let tag = i64::from_le_bytes(read_u64_le(raw_dyn_slice, cur).ok_or_else(|| werr("E_WITNESS_ELF_DYNAMIC", "truncated DT"))?.to_le_bytes());
            let d_val = read_u64_le(raw_dyn_slice, cur.saturating_add(8)).ok_or_else(|| werr("E_WITNESS_ELF_DYNAMIC", "truncated DT val"))?;
            cur = cur.saturating_add(16);
            if tag == DT_NULL { saw_dt_null = true; break; }
            match tag {
                DT_HASH => set_unique_dt_entry(&mut dt_hash, d_val, "DT_HASH")?,
                DT_STRTAB => set_unique_dt_entry(&mut dt_strtab, d_val, "DT_STRTAB")?,
                DT_SYMTAB => set_unique_dt_entry(&mut dt_symtab, d_val, "DT_SYMTAB")?,
                DT_STRSZ => set_unique_dt_entry(&mut dt_strsz, d_val, "DT_STRSZ")?,
                DT_SYMENT => set_unique_dt_entry(&mut dt_syment, d_val, "DT_SYMENT")?,
                DT_SONAME => set_unique_dt_entry(&mut dt_soname, d_val, "DT_SONAME")?,
                DT_FLAGS if (d_val & DF_TEXTREL) == 0 => set_unique_dt_entry(&mut dt_flags, d_val, "DT_FLAGS")?,
                other => return Err(werr("E_WITNESS_ELF_DYNAMIC_FORBIDDEN", format!("forbidden dynamic tag {other}"))),
            }
        }
        if !saw_dt_null { return Err(werr("E_WITNESS_ELF_DYNAMIC", "PT_DYNAMIC missing DT_NULL")); }
    }
    if pt_dynamic_count != 1 { return Err(werr("E_WITNESS_ELF_PHDR", "expected exactly 1 PT_DYNAMIC")); }
    if gnu_stack_count != 1 { return Err(werr("E_WITNESS_ELF_EXEC_STACK_FORBIDDEN", "expected 1 non-exec PT_GNU_STACK")); }
    if dt_syment != Some(ELF64_SYM_SIZE) { return Err(werr("E_WITNESS_ELF_DYNAMIC", "DT_SYMENT != 24")); }
    let (Some(dt_hash), Some(dt_strtab), Some(dt_symtab), Some(dt_strsz)) = (dt_hash, dt_strtab, dt_symtab, dt_strsz) else {
        return Err(werr("E_WITNESS_ELF_DYNAMIC", "PT_DYNAMIC missing DT_HASH/DT_STRTAB/DT_SYMTAB/DT_STRSZ"));
    };
    if dt_strsz == 0 { return Err(werr("E_WITNESS_ELF_DYNAMIC", "DT_STRSZ must be > 0")); }

    let exec_segs: Vec<_> = pt_loads.iter().filter(|s| (s.p_flags & PF_X) != 0).collect();
    if exec_segs.len() != 1 { return Err(werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "expected 1 PF_X PT_LOAD")); }
    let seg = exec_segs[0];
    if (seg.p_flags & PF_W) != 0 { return Err(werr("E_WITNESS_ELF_WX_VIOLATION", "PF_X PT_LOAD violates W^X")); }
    if seg.p_memsz != seg.p_filesz { return Err(werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "PF_X non-file-backed bytes")); }
    let filesz = usize::try_from(seg.p_filesz).map_err(|_| werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "p_filesz overflow"))?;
    let off = usize::try_from(seg.p_offset).map_err(|_| werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "p_offset overflow"))?;
    let end = off.checked_add(filesz).filter(|&e| e <= so_bytes.len()).ok_or_else(|| werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "PF_X OOB"))?;
    let exec_slice = &so_bytes[off..end];
    let exec_end_vaddr = seg.p_vaddr.checked_add(seg.p_filesz).ok_or_else(|| werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "PF_X vaddr overflow"))?;

    let dynstr = map_npkg_vaddr_in_pt_loads(so_bytes, pt_loads, dt_strtab, dt_strsz, "DT_STRTAB")?;
    if dynstr.first() != Some(&0u8) { return Err(werr("E_WITNESS_ELF_DYNSYM", "DT_STRTAB must begin with NUL")); }
    let hash_hdr = map_npkg_vaddr_in_pt_loads(so_bytes, pt_loads, dt_hash, 8, "DT_HASH")?;
    let nbucket = read_u32_le(hash_hdr, 0).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH nbucket"))?;
    let nchain = read_u32_le(hash_hdr, 4).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH nchain"))?;
    if nbucket == 0 || !(2..=MAX_NPKG_DYNSYM_ENTRIES).contains(&nchain) {
        return Err(werr("E_WITNESS_ELF_DYNSYM_HASH", format!("invalid DT_HASH nbucket={nbucket} nchain={nchain}")));
    }
    let hash_bytes = u64::from(nbucket).checked_add(u64::from(nchain)).and_then(|n| n.checked_add(2)).and_then(|n| n.checked_mul(4))
        .ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH size overflow"))?;
    let hash_tbl = map_npkg_vaddr_in_pt_loads(so_bytes, pt_loads, dt_hash, hash_bytes, "DT_HASH")?;
    let hash_entries = u64::from(nbucket).checked_add(u64::from(nchain)).and_then(|v| usize::try_from(v).ok())
        .ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH len overflow"))?;
    for i in 0..hash_entries {
        let v = read_u32_le(hash_tbl, i.saturating_mul(4).saturating_add(8)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM_HASH", "DT_HASH truncated"))?;
        if v >= nchain { return Err(werr("E_WITNESS_ELF_DYNSYM_HASH", format!("DT_HASH entry {i} index {v} >= {nchain}"))); }
    }
    let symtab_bytes = u64::from(nchain).checked_mul(ELF64_SYM_SIZE).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "DT_SYMTAB size overflow"))?;
    let dynsym = map_npkg_vaddr_in_pt_loads(so_bytes, pt_loads, dt_symtab, symtab_bytes, "DT_SYMTAB")?;
    if !dynsym[..24].iter().all(|&b| b == 0) { return Err(werr("E_WITNESS_ELF_DYNSYM", "STN_UNDEF dynsym[0] must be zero")); }

    let nchain_cap = usize::try_from(nchain).map_err(|_| werr("E_WITNESS_ELF_DYNSYM", "nchain overflow"))?;
    let max_dynsym = usize::try_from(MAX_NPKG_DYNSYM_ENTRIES).map_err(|_| werr("E_WITNESS_ELF_DYNSYM", "cap overflow"))?;
    let mut func_ranges: Vec<(usize, usize)> = Vec::with_capacity(nchain_cap);
    let mut exported_symbols: BTreeMap<String, ([u8; 32], usize, u64)> = BTreeMap::new();
    let mut seen_names: BTreeSet<&str> = BTreeSet::new();
    for idx in 1..nchain {
        let base = usize::try_from(idx).map_err(|_| werr("E_WITNESS_ELF_DYNSYM", "sym idx overflow"))?.saturating_mul(24);
        let st_name = read_u32_le(dynsym, base).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "st_name"))?;
        let st_info = dynsym[base.saturating_add(4)];
        let st_shndx = read_u16_le(dynsym, base.saturating_add(6)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "st_shndx"))?;
        let st_value = read_u64_le(dynsym, base.saturating_add(8)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "st_value"))?;
        let st_size = read_u64_le(dynsym, base.saturating_add(16)).ok_or_else(|| werr("E_WITNESS_ELF_DYNSYM", "st_size"))?;
        let (st_bind, st_type) = (st_info >> 4, st_info & 0xf);
        if st_type == STT_GNU_IFUNC { return Err(werr("E_WITNESS_ELF_IFUNC_FORBIDDEN", "forbidden STT_GNU_IFUNC")); }
        let sym_str = npkg_read_dynstr_cstr(dynstr, st_name)?;
        if st_shndx == 0 || st_shndx >= SHN_LORESERVE { return Err(werr("E_WITNESS_ELF_SYMBOL_BOUNDS", format!("forbidden st_shndx=0x{st_shndx:x}"))); }
        if st_type == STT_FUNC {
            if st_bind != STB_GLOBAL || sym_str.is_empty() { return Err(werr("E_WITNESS_ELF_SYMBOL_BOUNDS", "STT_FUNC must be named STB_GLOBAL")); }
            if st_size == 0 || st_size > MAX_NPKG_TEXT_BYTES as u64 { return Err(werr("E_WITNESS_ELF_SYMBOL_BOUNDS", "invalid STT_FUNC st_size")); }
            let sym_end = st_value.checked_add(st_size).ok_or_else(|| werr("E_WITNESS_ELF_SYMBOL_BOUNDS", "sym_end overflow"))?;
            if st_value < seg.p_vaddr || sym_end > exec_end_vaddr { return Err(werr("E_WITNESS_ELF_SYMBOL_BOUNDS", "STT_FUNC outside PF_X")); }
            if !seen_names.insert(sym_str) { return Err(werr("E_WITNESS_ELF_DYNSYM", format!("duplicate STT_FUNC `{sym_str}`"))); }
            if npkg_lookup_sysv_hash(hash_tbl, nbucket, nchain, dynsym, dynstr, sym_str)? != Some(idx) {
                return Err(werr("E_WITNESS_ELF_DYNSYM_HASH", format!("DT_HASH mismatch for `{sym_str}`")));
            }
            let rel_s = usize::try_from(st_value.saturating_sub(seg.p_vaddr)).map_err(|_| werr("E_WITNESS_ELF_SYMBOL_BOUNDS", "rel_s overflow"))?;
            let rel_e = usize::try_from(sym_end.saturating_sub(seg.p_vaddr)).map_err(|_| werr("E_WITNESS_ELF_SYMBOL_BOUNDS", "rel_e overflow"))?;
            if func_ranges.len() < max_dynsym && exported_symbols.len() < max_dynsym {
                func_ranges.push((rel_s, rel_e));
                exported_symbols.insert(sym_str.to_string(), (*blake3::hash(&exec_slice[rel_s..rel_e]).as_bytes(), rel_e.saturating_sub(rel_s), st_value));
            }
        } else if st_value >= seg.p_vaddr && st_value < exec_end_vaddr {
            return Err(werr("E_WITNESS_ELF_SYMBOL_BOUNDS", "non-STT_FUNC symbol inside PF_X"));
        }
    }
    if func_ranges.is_empty() { return Err(werr("E_WITNESS_ELF_DYNSYM", "no exported STT_FUNC symbols")); }
    func_ranges.sort_unstable();
    let mut merged: Vec<(usize, usize)> = Vec::with_capacity(func_ranges.len());
    for (s, e) in func_ranges {
        if let Some(last) = merged.last_mut() { if s <= last.1 { last.1 = last.1.max(e); continue; } }
        merged.push((s, e));
    }
    let mut cursor = 0usize;
    for &(s, e) in &merged {
        let gap = s.saturating_sub(cursor);
        if gap > MAX_NPKG_EXEC_PADDING_BYTES || !exec_slice[cursor..s].iter().all(|&b| matches!(b, 0xCC | 0x90)) {
            return Err(werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", format!("PF_X unverified gap ({gap} B)")));
        }
        cursor = e;
    }
    let trailing = exec_slice.len().saturating_sub(cursor);
    if trailing > MAX_NPKG_EXEC_PADDING_BYTES || !exec_slice[cursor..].iter().all(|&b| matches!(b, 0xCC | 0x90)) {
        return Err(werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", format!("PF_X trailing unverified bytes ({trailing} B)")));
    }
    Ok(exported_symbols)
}

/// Keyless zero-trust verification of the embedded `noble-symbol-receipt-bundle/v1` witness section
/// against the ELF64 `PF_X` slices, consumer-pinned `spec_id` map, pinned Lean 4.35 `ReleasePolicy`,
/// and (when `--require-replayed` is set) live triple-kernel Option B replay.
fn verify_keyless_symbol_receipts(
    raw_json: &str,
    container: &VerifiedNpkgContainer<'_>,
    actual_so_b3: [u8; 32],
    exported_symbols: &BTreeMap<String, ([u8; 32], usize, u64)>,
    pinned: &PinnedSpecPolicy,
    replay_policy: &NpkgReplayPolicy<'_>,
) -> Result<(BTreeMap<String, String>, Option<VerifiedReplayKernelPins>), WitnessCheckError> {
    let parsed_val = parse_strict_json(
        raw_json,
        "E_WITNESS_DUPLICATE_JSON_KEY",
        "E_NPKG_WITNESS_INVALID",
        "witness symbol receipts",
    )?;
    let bundle: UntrustedSymbolReceiptBundle = serde_json::from_value(parsed_val).map_err(|e| {
        werr("E_WITNESS_SYMBOL_RECEIPT_PARSE", format!("symbol receipt bundle decoding failed: {e}"))
    })?;
    let UntrustedSymbolReceiptBundle {
        schema,
        spec_id,
        contract_id,
        abi_id,
        so_blake3,
        bundle_blake3,
        signature_kind,
        lms_signature_hex,
        symbols,
    } = bundle;

    if schema != SYMBOL_RECEIPT_BUNDLE_SCHEMA {
        return Err(werr(
            "E_WITNESS_SYMBOL_RECEIPT_SCHEMA",
            format!("unexpected symbol receipt bundle schema `{schema}`"),
        ));
    }
    if symbols.is_empty() {
        return Err(werr("E_WITNESS_SYMBOL_RECEIPT_MISSING", "symbol receipt bundle has 0 entries"));
    }
    if signature_kind != "none" || !lms_signature_hex.is_empty() {
        return Err(werr(
            "E_WITNESS_SYMBOL_RECEIPT_SIGNATURE_UNSUPPORTED",
            "keyless witness bundle must not carry ignored LMS signature fields (signature_kind must be `none` and lms_signature_hex empty)",
        ));
    }

    let b_spec = decode_strict_hex_32(&spec_id, "spec_id")?;
    let b_contract = decode_strict_hex_32(&contract_id, "contract_id")?;
    let b_abi = decode_strict_hex_32(&abi_id, "abi_id")?;
    let b_so = decode_strict_hex_32(&so_blake3, "so_blake3")?;
    let _ = decode_strict_hex_32(&bundle_blake3, "bundle_blake3")?;

    if b_spec != container.spec_id
        || b_contract != container.contract_id
        || b_abi != container.abi_id
        || b_so != actual_so_b3
        || (!container.is_fat_multi_isa && container.artifact_blake3 != actual_so_b3)
    {
        return Err(werr(
            "E_NPKG_IDENTITY_MISMATCH",
            "witness bundle identity (spec_id/contract_id/abi_id/so_blake3) disagrees with .npkg container and ELF64 payload",
        ));
    }

    let digest_inputs: Vec<SymbolReceiptDigestInput<'_>> = symbols
        .iter()
        .map(|s| {
            let UntrustedSymbolReceiptEntry {
                ref symbol_name,
                ref spec_id,
                ref abi_id,
                ref artifact_blake3,
                ref stmt_blake3,
                ref claim_id,
                independent_kernel_verified,
                ref release_receipt_blake3,
                release_receipt: _,
                ref lms_receipt_signature_hex,
                option_b_export_path: _,
                option_b_export: _,
            } = *s;
            SymbolReceiptDigestInput {
                symbol_name,
                spec_id,
                abi_id,
                artifact_blake3,
                stmt_blake3,
                claim_id,
                independent_kernel_verified,
                release_receipt_blake3,
                lms_receipt_signature_hex: lms_receipt_signature_hex.as_deref(),
            }
        })
        .collect();
    let recomputed_b3 = compute_symbol_receipt_bundle_blake3(
        &schema,
        &spec_id,
        &contract_id,
        &abi_id,
        &so_blake3,
        &digest_inputs,
    );
    if recomputed_b3 != bundle_blake3 {
        return Err(werr(
            "E_WITNESS_SYMBOL_RECEIPT_TAMPERED",
            format!("bundle_blake3 `{bundle_blake3}` != recomputed `{recomputed_b3}`"),
        ));
    }

    // Fast fail-closed pinned spec_id pre-check BEFORE spawning any live triple-kernel replay!
    let max_syms = usize::try_from(NPKG_MAX_SYMBOLS)
        .map_err(|_| werr("E_NPKG_TOO_MANY_SYMBOLS", "symbol cap overflow"))?;
    let mut symbol_specs_pre = BTreeMap::new();
    for s in &symbols {
        if symbol_specs_pre.len() >= max_syms {
            return Err(werr("E_NPKG_TOO_MANY_SYMBOLS", format!("witness bundle exceeds {NPKG_MAX_SYMBOLS} symbols")));
        }
        if symbol_specs_pre.contains_key(&s.symbol_name) {
            return Err(werr(
                "E_WITNESS_SYMBOL_RECEIPT_DUPLICATE",
                format!("duplicate symbol receipt for `{}`", s.symbol_name),
            ));
        }
        let spec_b3 = decode_strict_hex_32(&s.spec_id, "symbol.spec_id")?;
        symbol_specs_pre.insert(s.symbol_name.clone(), spec_b3);
    }
    pinned.check_bundle(&recomputed_b3)?;
    let verified_pinned_map = verify_pinned_spec_coverage(
        exported_symbols,
        &symbol_specs_pre,
        pinned,
    )?;

    let mut live_kernels = match replay_policy {
        NpkgReplayPolicy::StaticUnreplayed => None,
        NpkgReplayPolicy::RequireLiveReplay(cfg) => {
            if let Some(s) = symbols.iter().find(|s| pinned.stmt_pin(&s.symbol_name).is_none()) {
                return Err(werr("E_NPKG_PINNED_STMT_MISSING", format!("consumer pinned-spec manifest must bind `stmt_blake3` for live-replayed symbol `{}`", s.symbol_name)));
            }
            Some((*cfg, verify_pinned_replay_kernels(cfg)?))
        }
    };

    let policy = ReleasePolicy::pinned_435();
    let mut seen_symbols: BTreeSet<String> = BTreeSet::new();
    for entry in symbols {
        let UntrustedSymbolReceiptEntry {
            symbol_name,
            spec_id: sym_spec_id,
            abi_id: sym_abi_id,
            artifact_blake3,
            stmt_blake3,
            claim_id,
            independent_kernel_verified,
            release_receipt_blake3,
            release_receipt,
            lms_receipt_signature_hex,
            option_b_export_path,
            option_b_export,
        } = entry;

        if symbol_name.trim().is_empty() {
            return Err(werr("E_WITNESS_SYMBOL_RECEIPT_PARSE", "empty symbol_name in witness bundle"));
        }
        if !seen_symbols.insert(symbol_name.clone()) {
            return Err(werr(
                "E_WITNESS_SYMBOL_RECEIPT_DUPLICATE",
                format!("duplicate symbol receipt for `{symbol_name}`"),
            ));
        }
        let Some(&(actual_slice_b3, slice_len, _sym_vaddr)) = exported_symbols.get(&symbol_name) else {
            return Err(werr(
                "E_WITNESS_SYMBOL_RECEIPT_EXTRA",
                format!("symbol receipt `{symbol_name}` not exported in ELF64 .dynsym"),
            ));
        };
        if !independent_kernel_verified {
            return Err(werr(
                "E_WITNESS_SYMBOL_RECEIPT_UNVERIFIED",
                format!("symbol `{symbol_name}` declares independent_kernel_verified=false"),
            ));
        }
        let sym_spec_b3 = decode_strict_hex_32(&sym_spec_id, "symbol.spec_id")?;
        let sym_abi_b3 = decode_strict_hex_32(&sym_abi_id, "symbol.abi_id")?;
        if sym_abi_b3 != container.abi_id {
            return Err(werr(
                "E_WITNESS_SYMBOL_RECEIPT_MISMATCH",
                format!("symbol `{symbol_name}` abi_id `{sym_abi_id}` != .npkg abi_id"),
            ));
        }
        let sym_stmt_b3 = decode_strict_hex_32(&stmt_blake3, "symbol.stmt_blake3")?;
        if lms_receipt_signature_hex.as_deref().is_some_and(|s| !s.is_empty()) {
            return Err(werr(
                "E_WITNESS_SYMBOL_RECEIPT_SIGNATURE_UNSUPPORTED",
                format!("symbol `{symbol_name}` carries ignored per-symbol LMS signature in keyless mode"),
            ));
        }
        match (pinned.stmt_pin(&symbol_name), live_kernels.is_some()) {
            (Some(p), _) if p != sym_stmt_b3 => return Err(werr("E_NPKG_PINNED_STMT_MISMATCH", format!("symbol `{symbol_name}` stmt_blake3 `{stmt_blake3}` differs from consumer pin `{}`", encode_hex(&p)))),
            (None, true) => return Err(werr("E_NPKG_PINNED_STMT_MISSING", format!("consumer pinned-spec manifest must bind `stmt_blake3` for live-replayed symbol `{symbol_name}`"))),
            (Some(_), _) | (None, false) => {}
        }
        let entry_art_b3 = decode_strict_hex_32(&artifact_blake3, "symbol.artifact_blake3")?;
        let claim_b3 = decode_strict_hex_32(&claim_id, "symbol.claim_id")?;
        let _ = decode_strict_hex_32(&release_receipt_blake3, "symbol.release_receipt_blake3")?;
        let rcpt_export_b3 = decode_strict_hex_32(&release_receipt.export_blake3, "release_receipt.export_blake3")?;
        if entry_art_b3 != actual_slice_b3 {
            return Err(werr(
                "E_WITNESS_SYMBOL_RECEIPT_MISMATCH",
                format!("symbol `{symbol_name}` PF_X slice BLAKE3 disagrees with receipt"),
            ));
        }
        for ax in &release_receipt.axioms {
            if ax == "sorryAx" || !RELEASE_PERMITTED_AXIOMS.contains(&ax.as_str()) {
                return Err(werr(
                    "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM",
                    format!("symbol `{symbol_name}` receipt declares unpermitted axiom `{ax}`"),
                ));
            }
        }
        let validated = release_receipt
            .revalidate_against(&policy, actual_slice_b3, claim_b3)
            .map_err(WitnessCheckError::from_denial)?;
        if validated.receipt_blake3() != release_receipt_blake3 {
            return Err(werr(
                "E_WITNESS_SYMBOL_RECEIPT_MISMATCH",
                format!("symbol `{symbol_name}` validated receipt_blake3 disagrees with bundle"),
            ));
        }
        if let Some((cfg, kernels)) = live_kernels.as_mut() {
            let _verdict = replay_symbol_option_b_export(
                &SymbolReplayTarget {
                    symbol_name: &symbol_name,
                    spec_id: sym_spec_b3,
                    contract_id: b_contract,
                    abi_id: sym_abi_b3,
                    actual_slice_b3,
                    actual_slice_len: slice_len,
                    expected_stmt_b3: sym_stmt_b3,
                    expected_export_b3: rcpt_export_b3,
                },
                option_b_export.as_ref(),
                option_b_export_path.as_deref(),
                cfg.symbol_exports_dir.as_deref(),
                kernels,
                cfg.timeout_ms,
            )?;
        }
    }
    for exported_name in exported_symbols.keys() {
        if !seen_symbols.contains(exported_name) {
            return Err(werr(
                "E_WITNESS_SYMBOL_RECEIPT_MISSING",
                format!("exported .dynsym symbol `{exported_name}` missing from witness bundle"),
            ));
        }
    }
    let kernel_pins = live_kernels.map(|(_, k)| k.pins());
    Ok((verified_pinned_map, kernel_pins))
}

fn build_verified_fat_slice_symbols(
    flat_symbols: &[ParsedFlatSymbol],
    exec_text: &[u8],
    target_isa: &str,
    slice_payload: &[u8],
    require_elf: bool,
) -> Result<(Vec<VerifiedNpkgSymbol>, ExportedElfSymbols), WitnessCheckError> {
    let max_syms = usize::try_from(NPKG_MAX_SYMBOLS).map_err(|_| werr("E_NPKG_TOO_MANY_SYMBOLS", "symbol cap overflow"))?;
    let elf_exported = if require_elf || slice_payload.starts_with(b"\x7fELF") {
        Some(audit_npkg_elf_dynsym_zero_unverified(slice_payload)?)
    } else {
        None
    };
    let (mut verified_syms, mut exported_map, mut seen_names, mut raw_spans) =
        (Vec::new(), BTreeMap::new(), BTreeSet::new(), Vec::new());
    for sym in flat_symbols.iter().filter(|s| s.isa == target_isa) {
        if verified_syms.len() >= max_syms {
            return Err(werr("E_NPKG_TOO_MANY_SYMBOLS", format!("fat slice `{target_isa}` exceeds {NPKG_MAX_SYMBOLS} symbols")));
        }
        if !seen_names.insert(sym.name.as_str()) {
            return Err(werr("E_NPKG_DUPLICATE_SYMBOL", format!("duplicate symbol `{}` for target_isa `{target_isa}`", sym.name)));
        }
        let start = usize::try_from(sym.offset).map_err(|_| werr("E_NPKG_BAD_SYMBOL", "symbol offset overflow"))?;
        let size_usize = usize::try_from(sym.size).map_err(|_| werr("E_NPKG_BAD_SYMBOL", "symbol size overflow"))?;
        let end = start.checked_add(size_usize).filter(|&e| e <= exec_text.len())
            .ok_or_else(|| werr("E_NPKG_BAD_SYMBOL", "symbol slice exceeds exec_text"))?;
        let slice_b3 = *blake3::hash(&exec_text[start..end]).as_bytes();
        let vaddr = if let Some(ref elf_map) = elf_exported {
            let Some(&(elf_b3, elf_sz, elf_vaddr)) = elf_map.get(&sym.name) else {
                return Err(werr("E_NPKG_SYMTAB_MISMATCH", format!("fat symtab `{}` missing from slice ELF .dynsym", sym.name)));
            };
            if size_usize != elf_sz || slice_b3 != elf_b3 {
                return Err(werr("E_NPKG_EXEC_TEXT_MISMATCH", format!("fat exec_text `{}` disagrees with slice ELF PF_X", sym.name)));
            }
            elf_vaddr
        } else {
            raw_spans.push((start, end));
            u64::from(sym.offset)
        };
        exported_map.insert(sym.name.clone(), (slice_b3, size_usize, vaddr));
        verified_syms.push(VerifiedNpkgSymbol {
            name: sym.name.clone(), offset: sym.offset, size: sym.size,
            stack_bound: sym.stack_bound, isa: sym.isa.clone(), vaddr, slice_blake3: encode_hex(&slice_b3),
        });
    }
    if verified_syms.is_empty() {
        return Err(werr("E_NPKG_ISA_SLICE_NOT_FOUND", format!("fat multi-ISA .npkg has 0 symbols for target_isa `{target_isa}`")));
    }
    if let Some(ref elf_map) = elf_exported {
        if seen_names.len() != elf_map.len() {
            return Err(werr("E_NPKG_SYMTAB_MISMATCH", "fat slice ELF .dynsym count disagrees with target_isa symtab"));
        }
    } else {
        raw_spans.sort_unstable();
        let (base_off, max_end) = (raw_spans[0].0, raw_spans.iter().map(|&(_, e)| e).max().unwrap_or(0));
        if &exec_text[base_off..max_end] != slice_payload {
            return Err(werr("E_NPKG_EXEC_TEXT_MISMATCH", "fat raw ISA exec_text disagrees with NFAT slice payload"));
        }
        let mut cursor = base_off;
        for (s, e) in raw_spans {
            if s > cursor { return Err(werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "uncovered gap inside fat raw ISA slice")); }
            cursor = cursor.max(e);
        }
        if cursor != max_end { return Err(werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", "uncovered tail inside fat raw ISA slice")); }
    }
    verified_syms.sort_by_key(|s| s.offset);
    Ok((verified_syms, exported_map))
}

fn select_fat_isa_slice<'a>(
    container: &'a VerifiedNpkgContainer<'a>,
    target_isa: Option<&'a str>,
) -> Result<(&'a str, &'a NpkgFatSliceRecord<'a>), WitnessCheckError> {
    let req_isa = target_isa.ok_or_else(|| werr("E_NPKG_TARGET_ISA_REQUIRED", "fat multi-ISA .npkg requires explicit target_isa"))?;
    let selected_profile = NpkgCoreIsaProfile::parse_strict(req_isa)
        .ok_or_else(|| werr("E_NPKG_ISA_SLICE_NOT_FOUND", format!("unsupported target_isa `{req_isa}`")))?;
    let selected_slice = container.fat_slices.iter().find(|s| s.isa_profile() == selected_profile)
        .ok_or_else(|| werr("E_NPKG_ISA_SLICE_NOT_FOUND", format!("fat multi-ISA .npkg does not contain NFAT slice for `{req_isa}`")))?;
    Ok((req_isa, selected_slice))
}

/// Fail-closed trusted verification of a single-file `.npkg` container (SP 800-208 LMS pubkey mode).
pub fn verify_npkg_bytes(
    request: &NpkgVerifyRequest<'_>,
) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    let NpkgVerifyRequest {
        npkg_bytes,
        pubkey,
        manifest_override_json,
        symbol_receipts_override_json,
        ref replay_policy,
    } = *request;
    verify_npkg_bytes_with_policy_for_isa(
        &NpkgVerifyPolicyRequest {
            npkg_bytes,
            auth: NpkgAuthPolicy::LmsPubkey(pubkey),
            manifest_override_json,
            symbol_receipts_override_json,
            replay_policy: replay_policy.clone(),
        },
        None,
    )
}

/// Fail-closed trusted verification of a single-file `.npkg` container supporting both
/// SP 800-208 LMS pubkey authentication and keyless consumer-pinned artifact mode (`--pinned-spec-manifest` v2).
pub fn verify_npkg_bytes_with_policy(
    request: &NpkgVerifyPolicyRequest<'_>,
) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    verify_npkg_bytes_with_policy_for_isa(request, None)
}

/// Fail-closed trusted verification of single-ISA (`NPKG\x01`) or fat multi-ISA (`NPKG\x02` + `NFAT`)
/// `.npkg` containers with explicit `target_isa` selection on fat multi-ISA bundles.
pub fn verify_npkg_bytes_with_policy_for_isa(
    request: &NpkgVerifyPolicyRequest<'_>,
    target_isa: Option<&str>,
) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    let NpkgVerifyPolicyRequest {
        npkg_bytes,
        ref auth,
        manifest_override_json,
        symbol_receipts_override_json,
        ref replay_policy,
    } = *request;

    let container = verify_npkg_container(npkg_bytes)?;
    let npkg_blake3 = encode_hex(blake3::hash(npkg_bytes).as_bytes());

    let symbol_receipts_json = resolve_embedded_or_override_json(
        container.witness,
        symbol_receipts_override_json,
        "witness symbol receipts",
        "E_NPKG_WITNESS_MISMATCH",
        "E_NPKG_WITNESS_INVALID",
    )?;

    if container.is_fat_multi_isa {
        let (req_isa, selected_slice) = select_fat_isa_slice(&container, target_isa)?;
        let require_elf = !matches!(*auth, NpkgAuthPolicy::PinnedSpecZeroKey(_));
        let (verified_symbols, exported_symbols) = build_verified_fat_slice_symbols(
            &container.symbols, container.exec_text, req_isa, selected_slice.payload_slice(), require_elf,
        )?;
        let actual_so_b3 = *selected_slice.artifact_blake3();

        match *auth {
            NpkgAuthPolicy::PinnedSpecZeroKey(pinned) => {
                if manifest_override_json.is_some() {
                    let _ = resolve_embedded_or_override_json(
                        container.approval,
                        manifest_override_json,
                        "approval manifest",
                        "E_NPKG_APPROVAL_MISMATCH",
                        "E_NPKG_APPROVAL_INVALID",
                    )?;
                }
                verify_pinned_artifacts(&verified_symbols, pinned)?;
                pinned.check_policy(&container.abi_id, &container.contract_id, symbol_receipts_json.is_some())?;
                let (verified_pinned_map, kernel_pins) = match symbol_receipts_json {
                    Some(witness_json) => {
                        let (pinned_map, kernels) = verify_keyless_symbol_receipts(
                            witness_json,
                            &container,
                            actual_so_b3,
                            &exported_symbols,
                            pinned,
                            replay_policy,
                        )?;
                        (Some(pinned_map), kernels)
                    }
                    None => {
                        if matches!(replay_policy, NpkgReplayPolicy::RequireLiveReplay(_)) {
                            return Err(werr(
                                "E_WITNESS_LIVE_REPLAY_REQUIRED",
                                "keyless live replay requires an embedded witness section or --symbol-receipts",
                            ));
                        }
                        (None, None)
                    }
                };
                let live_replayed = kernel_pins.is_some();
                let status = if live_replayed { NPKG_LIVE_REPLAYED_STATUS } else { NPKG_STATIC_UNREPLAYED_STATUS };
                let exported_symbol_count = verified_symbols.len();
                return Ok(VerifiedNpkgWitness {
                    schema: NPKG_WITNESS_SCHEMA,
                    status,
                    auth_mode: NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY,
                    authenticated: true,
                    admitted: false,
                    verified: false,
                    live_replayed,
                    independent_kernel_verified: live_replayed,
                    unverified_text_bytes: 0,
                    wx_clean: true,
                    npkg_blake3,
                    header_blake3: encode_hex(&container.header_blake3),
                    spec_id: encode_hex(&container.spec_id),
                    contract_id: encode_hex(&container.contract_id),
                    abi_id: encode_hex(&container.abi_id),
                    artifact_blake3: encode_hex(&container.artifact_blake3),
                    so_blake3: encode_hex(&actual_so_b3),
                    exec_text_blake3: encode_hex(&container.exec_text_blake3),
                    exec_text_off: container.exec_text_off,
                    exec_text_len: container.exec_text_len,
                    exported_symbol_count,
                    authenticated_symbol_count: exported_symbol_count,
                    replayed_symbol_count: if live_replayed { exported_symbol_count } else { 0 },
                    verified_symbol_count: 0,
                    symbols: verified_symbols,
                    execution_model: None, exec_fn: None, peak_stack_fn: None, proven_execution_bound: None,
                    symbol_receipts: None, pinned_spec_ids: verified_pinned_map, replayed_kernel_pins: kernel_pins,
                    target_isa: Some(req_isa.to_string()),
                });
            }
            NpkgAuthPolicy::LmsPubkey(pubkey)
            | NpkgAuthPolicy::LmsPubkeyAndPinnedSpec { pubkey, pinned_specs: _ } => {
                let opt_pinned = match *auth {
                    NpkgAuthPolicy::LmsPubkey(_) => None,
                    NpkgAuthPolicy::LmsPubkeyAndPinnedSpec { pubkey: _, pinned_specs } => Some(pinned_specs),
                    NpkgAuthPolicy::PinnedSpecZeroKey(_) => None,
                };
                let manifest_json = resolve_embedded_or_override_json(
                    container.approval,
                    manifest_override_json,
                    "approval manifest",
                    "E_NPKG_APPROVAL_MISMATCH",
                    "E_NPKG_APPROVAL_INVALID",
                )?
                .ok_or_else(|| {
                    werr(
                        "E_NPKG_MISSING_APPROVAL",
                        "missing approval manifest (embed `approval` section in .npkg or pass --manifest)",
                    )
                })?;
                let slice_payload = selected_slice.payload_slice();
                let (_manifest_schema, inputs, audited, _leaf_q, _pubkey_b3) =
                    verify_package_so_base(slice_payload, manifest_json, pubkey, None)?;
                if container.spec_id != inputs.spec_id
                    || container.contract_id != inputs.contract_id
                    || container.abi_id != inputs.abi_id
                {
                    return Err(werr(
                        "E_NPKG_IDENTITY_MISMATCH",
                        ".npkg header spec_id/contract_id/abi_id disagrees with verified LMS approval manifest",
                    ));
                }
                if actual_so_b3 != inputs.so_blake3 {
                    return Err(werr(
                        "E_NPKG_ARTIFACT_HASH_MISMATCH",
                        "selected NFAT slice BLAKE3 disagrees with verified LMS approval so_blake3",
                    ));
                }
                if let Some(pinned) = opt_pinned {
                    verify_pinned_artifacts(&verified_symbols, pinned)?;
                    pinned.check_policy(&container.abi_id, &container.contract_id, symbol_receipts_json.is_some())?;
                }
                let live_cfg = match replay_policy {
                    NpkgReplayPolicy::StaticUnreplayed => None,
                    NpkgReplayPolicy::RequireLiveReplay(cfg) => Some(*cfg),
                };
                let stack_bounds: BTreeMap<String, u64> = verified_symbols.iter().map(|s| (s.name().to_string(), u64::from(s.stack_bound()))).collect();
                let pkg_witness = verify_package_so_with_live_replay_and_bounds(
                    slice_payload,
                    manifest_json,
                    pubkey,
                    PackageSoBoundsOptions {
                        symbol_override: None,
                        symbol_receipts_json,
                        live_replay: live_cfg,
                        symbol_stack_bounds: Some(&stack_bounds),
                        certified_bound: None,
                    },
                )?;
                if !pkg_witness.authenticated() {
                    return Err(werr("E_NPKG_ADMISSION_INVARIANT", "package verifier did not authenticate the payload"));
                }
                if pkg_witness.admitted() || pkg_witness.verified() {
                    return Err(werr("E_WITNESS_VERDICT_ESCALATION", "package verifier cannot discharge a consumer-owned proof obligation"));
                }
                if pkg_witness.unverified_text_bytes() != 0 {
                    return Err(werr("E_WITNESS_UNVERIFIED_EXEC_BYTES", format!("payload has {} unverified RX bytes", pkg_witness.unverified_text_bytes())));
                }
                let live_replayed = pkg_witness.live_replayed();
                if matches!(replay_policy, NpkgReplayPolicy::RequireLiveReplay(_))
                    && (!live_replayed || !pkg_witness.independent_kernel_verified())
                {
                    return Err(werr("E_WITNESS_LIVE_REPLAY_REQUIRED", "live triple-kernel replay did not complete for all exported symbols"));
                }
                let status = if live_replayed { NPKG_LIVE_REPLAYED_STATUS } else { NPKG_STATIC_UNREPLAYED_STATUS };
                let exported_symbol_count = verified_symbols.len();
                let symbol_receipts = pkg_witness.symbol_receipts().cloned();
                let verified_pinned_map = match opt_pinned {
                    Some(_) if symbol_receipts_json.is_none() => None,
                    Some(pinned) => {
                        let sr = symbol_receipts.as_ref().ok_or_else(|| {
                            werr("E_NPKG_PINNED_SPEC_MISSING", "--pinned-spec-manifest requires embedded `witness` section or --symbol-receipts")
                        })?;
                        let raw_wit = symbol_receipts_json.ok_or_else(|| {
                            werr("E_NPKG_PINNED_SPEC_MISSING", "missing symbol receipts JSON for spec_id binding")
                        })?;
                        let val = parse_strict_json(raw_wit, "E_WITNESS_DUPLICATE_JSON_KEY", "E_NPKG_WITNESS_INVALID", "witness symbol receipts")?;
                        let bundle: UntrustedSymbolReceiptBundle = serde_json::from_value(val)
                            .map_err(|e| werr("E_WITNESS_SYMBOL_RECEIPT_PARSE", format!("bundle decode failed: {e}")))?;
                        let max_syms = usize::try_from(NPKG_MAX_SYMBOLS)
                            .map_err(|_| werr("E_NPKG_TOO_MANY_SYMBOLS", "symbol cap overflow"))?;
                        let mut sym_specs = BTreeMap::new();
                        for e in bundle.symbols {
                            if sym_specs.len() >= max_syms {
                                return Err(werr("E_NPKG_TOO_MANY_SYMBOLS", format!("witness bundle exceeds {NPKG_MAX_SYMBOLS} symbols")));
                            }
                            sym_specs.insert(e.symbol_name, decode_strict_hex_32(&e.spec_id, "symbol.spec_id")?);
                        }
                        if sr.receipt_bound_symbol_count() != audited.exported_symbols.len() {
                            return Err(werr("E_NPKG_PINNED_SPEC_MISSING", "not all exported symbols have verified receipts"));
                        }
                        pinned.check_bundle(sr.bundle_blake3())?;
                        Some(verify_pinned_spec_coverage(&audited.exported_symbols, &sym_specs, pinned)?)
                    }
                    None => None,
                };
                let replayed_symbol_count = pkg_witness.replayed_symbol_count();
                let replayed_kernel_pins = symbol_receipts.as_ref().and_then(|s| s.pinned_kernel_sha256s().cloned());
                let auth_mode = if opt_pinned.is_some() { NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC } else { NPKG_AUTH_MODE_LMS_PUBKEY };
                let proven_execution_bound = crate::bound::verify_optional_bound(pkg_witness.proven_execution_bound())?;
                return Ok(VerifiedNpkgWitness {
                    schema: NPKG_WITNESS_SCHEMA,
                    status,
                    auth_mode,
                    authenticated: true,
                    admitted: false,
                    verified: false,
                    live_replayed,
                    independent_kernel_verified: live_replayed,
                    unverified_text_bytes: 0,
                    wx_clean: true,
                    npkg_blake3,
                    header_blake3: encode_hex(&container.header_blake3),
                    spec_id: encode_hex(&container.spec_id),
                    contract_id: encode_hex(&container.contract_id),
                    abi_id: encode_hex(&container.abi_id),
                    artifact_blake3: encode_hex(&container.artifact_blake3),
                    so_blake3: encode_hex(&inputs.so_blake3),
                    exec_text_blake3: encode_hex(&container.exec_text_blake3),
                    exec_text_off: container.exec_text_off,
                    exec_text_len: container.exec_text_len,
                    exported_symbol_count, authenticated_symbol_count: exported_symbol_count,
                    replayed_symbol_count, verified_symbol_count: 0,
                    symbols: verified_symbols,
                    execution_model: pkg_witness.execution_model().map(ToOwned::to_owned),
                    exec_fn: pkg_witness.exec_fn().map(ToOwned::to_owned),
                    peak_stack_fn: pkg_witness.peak_stack_fn().map(ToOwned::to_owned),
                    proven_execution_bound,
                    symbol_receipts, pinned_spec_ids: verified_pinned_map, replayed_kernel_pins,
                    target_isa: Some(req_isa.to_string()),
                });
            }
        }
    }

    if let Some(req_isa) = target_isa {
        if container.symbols.is_empty() || !container.symbols.iter().all(|s| s.isa == req_isa) {
            return Err(werr(
                "E_NPKG_ISA_SLICE_NOT_FOUND",
                format!("single-ISA .npkg does not match requested target_isa `{req_isa}`"),
            ));
        }
    }

    let text_vaddr = verify_exec_text_matches_elf_pf_x(
        container.payload,
        container.exec_text,
        container.flags,
        container.metadata_text_vaddr,
    )?;

    match *auth {
        NpkgAuthPolicy::PinnedSpecZeroKey(pinned) => {
            if manifest_override_json.is_some() {
                let _ = resolve_embedded_or_override_json(
                    container.approval,
                    manifest_override_json,
                    "approval manifest",
                    "E_NPKG_APPROVAL_MISMATCH",
                    "E_NPKG_APPROVAL_INVALID",
                )?;
            }
            let actual_so_b3 = *blake3::hash(container.payload).as_bytes();
            let exported_symbols = audit_npkg_elf_dynsym_zero_unverified(container.payload)?;
            let verified_symbols = verify_symtab_matches_dynsym(
                &container.symbols,
                container.exec_text,
                text_vaddr,
                &exported_symbols,
            )?;
            // Keyless mode has no signer: the consumer's exact code pins are what authenticate.
            verify_pinned_artifacts(&verified_symbols, pinned)?;
            pinned.check_policy(&container.abi_id, &container.contract_id, symbol_receipts_json.is_some())?;
            let (verified_pinned_map, kernel_pins) = match symbol_receipts_json {
                Some(witness_json) => {
                    let (pinned_map, kernels) = verify_keyless_symbol_receipts(
                        witness_json,
                        &container,
                        actual_so_b3,
                        &exported_symbols,
                        pinned,
                        replay_policy,
                    )?;
                    (Some(pinned_map), kernels)
                }
                None => {
                    if matches!(replay_policy, NpkgReplayPolicy::RequireLiveReplay(_)) {
                        return Err(werr(
                            "E_WITNESS_LIVE_REPLAY_REQUIRED",
                            "keyless live replay requires an embedded witness section or --symbol-receipts",
                        ));
                    }
                    (None, None)
                }
            };
            let live_replayed = kernel_pins.is_some();
            let status = if live_replayed { NPKG_LIVE_REPLAYED_STATUS } else { NPKG_STATIC_UNREPLAYED_STATUS };
            let exported_symbol_count = verified_symbols.len();
            Ok(VerifiedNpkgWitness {
                schema: NPKG_WITNESS_SCHEMA,
                status,
                auth_mode: NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY,
                authenticated: true,
                // Consumer pins authenticate code; they do not discharge a proof obligation.
                admitted: false,
                verified: false,
                live_replayed,
                independent_kernel_verified: live_replayed,
                unverified_text_bytes: 0,
                wx_clean: true,
                npkg_blake3,
                header_blake3: encode_hex(&container.header_blake3),
                spec_id: encode_hex(&container.spec_id),
                contract_id: encode_hex(&container.contract_id),
                abi_id: encode_hex(&container.abi_id),
                artifact_blake3: encode_hex(&container.artifact_blake3),
                so_blake3: encode_hex(&actual_so_b3),
                exec_text_blake3: encode_hex(&container.exec_text_blake3),
                exec_text_off: container.exec_text_off,
                exec_text_len: container.exec_text_len,
                exported_symbol_count,
                authenticated_symbol_count: exported_symbol_count,
                replayed_symbol_count: if live_replayed { exported_symbol_count } else { 0 },
                verified_symbol_count: 0,
                symbols: verified_symbols,
                execution_model: None, exec_fn: None, peak_stack_fn: None, proven_execution_bound: None,
                symbol_receipts: None, pinned_spec_ids: verified_pinned_map, replayed_kernel_pins: kernel_pins,
                target_isa: target_isa.map(ToOwned::to_owned),
            })
        }
        NpkgAuthPolicy::LmsPubkey(pubkey)
        | NpkgAuthPolicy::LmsPubkeyAndPinnedSpec { pubkey, pinned_specs: _ } => {
            let opt_pinned = match *auth {
                NpkgAuthPolicy::LmsPubkey(_) => None,
                NpkgAuthPolicy::LmsPubkeyAndPinnedSpec { pubkey: _, pinned_specs } => Some(pinned_specs),
                NpkgAuthPolicy::PinnedSpecZeroKey(_) => None,
            };
            let manifest_json = resolve_embedded_or_override_json(
                container.approval,
                manifest_override_json,
                "approval manifest",
                "E_NPKG_APPROVAL_MISMATCH",
                "E_NPKG_APPROVAL_INVALID",
            )?
            .ok_or_else(|| {
                werr(
                    "E_NPKG_MISSING_APPROVAL",
                    "missing approval manifest (embed `approval` section in .npkg or pass --manifest)",
                )
            })?;

            // Audit ELF64 payload + LMS approval + exported .dynsym table before any live replay subprocesses.
            let (_manifest_schema, inputs, audited, _leaf_q, _pubkey_b3) =
                verify_package_so_base(container.payload, manifest_json, pubkey, None)?;

            if container.spec_id != inputs.spec_id
                || container.contract_id != inputs.contract_id
                || container.abi_id != inputs.abi_id
            {
                return Err(werr(
                    "E_NPKG_IDENTITY_MISMATCH",
                    ".npkg header spec_id/contract_id/abi_id disagrees with verified LMS approval manifest",
                ));
            }
            if container.artifact_blake3 != inputs.so_blake3 {
                return Err(werr(
                    "E_NPKG_ARTIFACT_HASH_MISMATCH",
                    ".npkg header artifact_blake3 disagrees with verified LMS approval so_blake3",
                ));
            }

            let verified_symbols = verify_symtab_matches_dynsym(
                &container.symbols,
                container.exec_text,
                text_vaddr,
                &audited.exported_symbols,
            )?;
            if let Some(pinned) = opt_pinned {
                verify_pinned_artifacts(&verified_symbols, pinned)?;
                pinned.check_policy(&container.abi_id, &container.contract_id, symbol_receipts_json.is_some())?;
            }

            let live_cfg = match replay_policy {
                NpkgReplayPolicy::StaticUnreplayed => None,
                NpkgReplayPolicy::RequireLiveReplay(cfg) => Some(*cfg),
            };
            let stack_bounds: BTreeMap<String, u64> = verified_symbols.iter().map(|s| (s.name().to_string(), u64::from(s.stack_bound()))).collect();
            let pkg_witness = verify_package_so_with_live_replay_and_bounds(container.payload, manifest_json, pubkey, PackageSoBoundsOptions { symbol_override: None, symbol_receipts_json, live_replay: live_cfg, symbol_stack_bounds: Some(&stack_bounds), certified_bound: None })?;

            if !pkg_witness.authenticated() {
                return Err(werr(
                    "E_NPKG_ADMISSION_INVARIANT",
                    "package verifier did not authenticate the payload",
                ));
            }
            if pkg_witness.admitted() || pkg_witness.verified() {
                return Err(werr(
                    "E_WITNESS_VERDICT_ESCALATION",
                    "package verifier cannot discharge a consumer-owned proof obligation",
                ));
            }
            if pkg_witness.unverified_text_bytes() != 0 {
                return Err(werr(
                    "E_WITNESS_UNVERIFIED_EXEC_BYTES",
                    format!("payload has {} unverified RX bytes", pkg_witness.unverified_text_bytes()),
                ));
            }

            let live_replayed = pkg_witness.live_replayed();
            if matches!(replay_policy, NpkgReplayPolicy::RequireLiveReplay(_))
                && (!live_replayed || !pkg_witness.independent_kernel_verified())
            {
                return Err(werr(
                    "E_WITNESS_LIVE_REPLAY_REQUIRED",
                    "live triple-kernel replay did not complete for all exported symbols",
                ));
            }
            let status = if live_replayed { NPKG_LIVE_REPLAYED_STATUS } else { NPKG_STATIC_UNREPLAYED_STATUS };

            let exported_symbol_count = verified_symbols.len();
            let symbol_receipts = pkg_witness.symbol_receipts().cloned();
            let verified_pinned_map = match opt_pinned {
                Some(_) if symbol_receipts_json.is_none() => None,
                Some(pinned) => {
                    let sr = symbol_receipts.as_ref().ok_or_else(|| {
                        werr(
                            "E_NPKG_PINNED_SPEC_MISSING",
                            "--pinned-spec-manifest requires embedded `witness` section or --symbol-receipts",
                        )
                    })?;
                    let raw_wit = symbol_receipts_json.ok_or_else(|| {
                        werr("E_NPKG_PINNED_SPEC_MISSING", "missing symbol receipts JSON for spec_id binding")
                    })?;
                    let val = parse_strict_json(
                        raw_wit,
                        "E_WITNESS_DUPLICATE_JSON_KEY",
                        "E_NPKG_WITNESS_INVALID",
                        "witness symbol receipts",
                    )?;
                    let bundle: UntrustedSymbolReceiptBundle = serde_json::from_value(val)
                        .map_err(|e| werr("E_WITNESS_SYMBOL_RECEIPT_PARSE", format!("bundle decode failed: {e}")))?;
                    let max_syms = usize::try_from(NPKG_MAX_SYMBOLS)
                        .map_err(|_| werr("E_NPKG_TOO_MANY_SYMBOLS", "symbol cap overflow"))?;
                    let mut sym_specs = BTreeMap::new();
                    for e in bundle.symbols {
                        if sym_specs.len() >= max_syms {
                            return Err(werr("E_NPKG_TOO_MANY_SYMBOLS", format!("witness bundle exceeds {NPKG_MAX_SYMBOLS} symbols")));
                        }
                        sym_specs.insert(e.symbol_name, decode_strict_hex_32(&e.spec_id, "symbol.spec_id")?);
                    }
                    if sr.receipt_bound_symbol_count() != audited.exported_symbols.len() {
                        return Err(werr("E_NPKG_PINNED_SPEC_MISSING", "not all exported symbols have verified receipts"));
                    }
                    pinned.check_bundle(sr.bundle_blake3())?;
                    Some(verify_pinned_spec_coverage(
                        &audited.exported_symbols,
                        &sym_specs,
                        pinned,
                    )?)
                }
                None => None,
            };

            let replayed_symbol_count = pkg_witness.replayed_symbol_count();
            let replayed_kernel_pins =
                symbol_receipts.as_ref().and_then(|s| s.pinned_kernel_sha256s().cloned());
            let auth_mode = if opt_pinned.is_some() {
                NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC
            } else {
                NPKG_AUTH_MODE_LMS_PUBKEY
            };

            let proven_execution_bound = crate::bound::verify_optional_bound(pkg_witness.proven_execution_bound())?;
            Ok(VerifiedNpkgWitness {
                schema: NPKG_WITNESS_SCHEMA,
                status,
                auth_mode,
                authenticated: true,
                // An LMS signature authenticates assertions; it does not discharge a proof.
                admitted: false,
                verified: false,
                live_replayed,
                independent_kernel_verified: live_replayed,
                unverified_text_bytes: 0,
                wx_clean: true,
                npkg_blake3,
                header_blake3: encode_hex(&container.header_blake3),
                spec_id: encode_hex(&container.spec_id),
                contract_id: encode_hex(&container.contract_id),
                abi_id: encode_hex(&container.abi_id),
                artifact_blake3: encode_hex(&container.artifact_blake3),
                so_blake3: encode_hex(&inputs.so_blake3),
                exec_text_blake3: encode_hex(&container.exec_text_blake3),
                exec_text_off: container.exec_text_off,
                exec_text_len: container.exec_text_len,
                exported_symbol_count, authenticated_symbol_count: exported_symbol_count,
                replayed_symbol_count, verified_symbol_count: 0,
                symbols: verified_symbols,
                execution_model: pkg_witness.execution_model().map(ToOwned::to_owned),
                exec_fn: pkg_witness.exec_fn().map(ToOwned::to_owned),
                peak_stack_fn: pkg_witness.peak_stack_fn().map(ToOwned::to_owned),
                proven_execution_bound,
                symbol_receipts, pinned_spec_ids: verified_pinned_map, replayed_kernel_pins,
                target_isa: target_isa.map(ToOwned::to_owned),
            })
        }
    }
}

pub(crate) fn mint_v3_symbol_entry(
    name: String,
    offset: u32,
    size: u32,
    stack_bound: u32,
    isa: String,
    vaddr: u64,
    slice_blake3: String,
) -> VerifiedNpkgSymbol {
    VerifiedNpkgSymbol {
        name,
        offset,
        size,
        stack_bound,
        isa,
        vaddr,
        slice_blake3,
    }
}

/// Verify a consumer's `noble-pinned-spec-manifest/v2` policy against `.npkg` v3 identities,
/// symbol offsets/artifact BLAKE3 digests, and per-symbol `spec_id` pins.
pub(crate) fn verify_v3_pinned_spec_policy(
    pinned: &PinnedSpecPolicy,
    abi_id: &[u8; 32],
    contract_id: &[u8; 32],
    witness_slice_nonempty: bool,
    proof_table_blake3_hex: &str,
    symbols: &[VerifiedNpkgSymbol],
    symbol_specs: &BTreeMap<String, [u8; 32]>,
) -> Result<Option<BTreeMap<String, String>>, WitnessCheckError> {
    // First check exact per-symbol code bytes and exec_text offsets (always required in v2 pins).
    verify_pinned_artifacts(symbols, pinned)?;

    // Enforce abi_id, contract_id, and witness policy. In v3, the embedded NPTB proof table
    // supplies verified per-symbol spec_ids; BytesOnly manifests are honored when witness is empty.
    if !witness_slice_nonempty && pinned.check_policy(abi_id, contract_id, false).is_ok() {
        return Ok(None);
    }
    pinned.check_policy(abi_id, contract_id, true)?;
    pinned.check_bundle(proof_table_blake3_hex)?;

    let mut exported_map: BTreeMap<String, ([u8; 32], usize, u64)> = BTreeMap::new();
    for sym in symbols {
        let slice_b3 = decode_strict_hex_32(sym.slice_blake3(), "v3.symbol.slice_blake3")?;
        let sz = usize::try_from(sym.size())
            .map_err(|_| werr("E_NPKG_BAD_SYMBOL", "symbol size exceeds usize"))?;
        exported_map.insert(sym.name().to_owned(), (slice_b3, sz, sym.vaddr()));
    }
    let verified_map = verify_pinned_spec_coverage(&exported_map, symbol_specs, pinned)?;
    Ok(Some(verified_map))
}

pub(crate) struct V3ReplayedWitnessArgs {
    pub(crate) auth_mode: &'static str,
    pub(crate) statement_bound: bool,
    pub(crate) independent_kernel_verified: bool,
    pub(crate) npkg_blake3: String,
    pub(crate) header_blake3: String,
    pub(crate) spec_id: String,
    pub(crate) contract_id: String,
    pub(crate) abi_id: String,
    pub(crate) artifact_blake3: String,
    pub(crate) exec_text_blake3: String,
    pub(crate) exec_text_off: u64,
    pub(crate) exec_text_len: u64,
    pub(crate) symbols: Vec<VerifiedNpkgSymbol>,
    pub(crate) pinned_spec_ids: Option<BTreeMap<String, String>>,
    pub(crate) target_isa: Option<String>,
}

pub(crate) fn mint_v3_replayed_witness(args: V3ReplayedWitnessArgs) -> VerifiedNpkgWitness {
    let V3ReplayedWitnessArgs {
        auth_mode,
        statement_bound,
        independent_kernel_verified,
        npkg_blake3,
        header_blake3,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_blake3,
        exec_text_off,
        exec_text_len,
        symbols,
        pinned_spec_ids,
        target_isa,
    } = args;
    let n = symbols.len();
    let status = if statement_bound {
        crate::npkg_v3::NPKG_SPEC_VERIFIED_STATUS
    } else {
        crate::npkg_v3::NPKG_REPLAYED_UNBOUND_STATUS
    };
    VerifiedNpkgWitness {
        schema: NPKG_WITNESS_SCHEMA,
        status,
        auth_mode,
        authenticated: true,
        admitted: statement_bound,
        verified: statement_bound,
        live_replayed: true,
        independent_kernel_verified,
        unverified_text_bytes: 0,
        wx_clean: true,
        npkg_blake3,
        header_blake3,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3: artifact_blake3.clone(),
        so_blake3: artifact_blake3,
        exec_text_blake3,
        exec_text_off,
        exec_text_len,
        exported_symbol_count: n,
        authenticated_symbol_count: n,
        replayed_symbol_count: n,
        verified_symbol_count: if statement_bound { n } else { 0 },
        symbols,
        execution_model: None,
        exec_fn: None,
        peak_stack_fn: None,
        proven_execution_bound: None,
        symbol_receipts: None,
        pinned_spec_ids,
        replayed_kernel_pins: None,
        target_isa,
    }
}
#[cfg(test)]
mod npkg_bound_commitment_tests {
    #[test]
    fn static_npkg_never_fabricates_uncommitted_execution_bound() {
        // Without a live consumer-certified ReleaseReceipt carrying `certified_bound_blake3`,
        // `CertifiedExecutionBound` cannot be forged and `.npkg` witnesses emit `None` (`ResearchOnly`).
        let err = crate::bound::CertifiedExecutionBound::const_expr_json(u64::MAX)
            .expect_err("placeholder u64::MAX forbidden");
        assert_eq!(err.code, "E_BOUND_PLACEHOLDER_FORBIDDEN");
    }
}
