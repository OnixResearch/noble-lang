#![forbid(unsafe_code)]
//! Unverified `.unpkg` Container Format (`UNPK\x01\x00\x00\x00`, `version = 1`).
//!
//! Makes unverified containers unrepresentable as `.npkg` at BOTH the wire-format and
//! Rust-type levels:
//! - Distinct wire magic [`UNPKG_MAGIC`] (`b"UNPK\x01\x00\x00\x00"`), distinct extension `.unpkg`.
//! - Distinct Rust types [`UnpkgContainer`], [`VerifiedUnpkgIntegrity`], and [`UnpkgError`] with
//!   **ZERO** `From`/`Into` conversion into [`crate::format::VerifiedNpkg`] or `.npkg` v3.
//! - Real W^X ELF64 / `NFAT` multi-ISA BLAKE3 structural integrity verification while explicitly
//!   stamping `admitted = false`, `proof_present = false`, and
//!   `evidence_depth = "UNVERIFIED_UNPKG_INTEGRITY_ONLY"`.

use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use core::fmt;

use crate::elf::ElfKind;
use crate::format::{
    hex_encode, pack_container_raw, pack_fat_container_raw, parse_and_verify_container_raw,
    ContainerWireMagic, FatPackInputs, NpkgError, NpkgHeader, NpkgMetadata, NpkgSymbolEntry,
    PackInputs, ParsedContainerParts, VerifiedIsaSlice, FLAG_ELF_DYN, FLAG_FAT_MULTI_ISA,
};
use crate::isa::{HostIsaCaps, TargetArch};

/// Distinct 8-byte wire magic for unverified `.unpkg` containers (`version = 1`).
pub const UNPKG_MAGIC: [u8; 8] = *b"UNPK\x01\x00\x00\x00";
/// Canonical wire version for `.unpkg` containers.
pub const UNPKG_VERSION: u32 = 1;
/// Explicit honesty label for `.unpkg` structural integrity checks: never proof, never admission.
pub const UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE: &str = "UNVERIFIED_UNPKG_INTEGRITY_ONLY";

/// Typed error code when packing or running `.npkg` without mandatory embedded `NLD1` proofs.
pub const E_NPKG_PROOF_REQUIRED: &str = "E_NPKG_PROOF_REQUIRED";
/// Typed error code when `.unpkg` magic (`UNPK\x01\x00\x00\x00`) is presented to an `.npkg` tool.
pub const E_UNPKG_NOT_NPKG: &str = "E_UNPKG_NOT_NPKG";
/// Typed error code when attempting to execute an `.unpkg` container (always forbidden).
pub const E_UNPKG_EXECUTION_FORBIDDEN: &str = "E_UNPKG_EXECUTION_FORBIDDEN";
/// Typed error code when `.unpkg` magic, geometry, zero-padding, ELF W^X, or BLAKE3 integrity fails.
pub const E_UNPKG_CORRUPT: &str = "E_UNPKG_CORRUPT";

/// Returns `true` iff `bytes` begins with the canonical 8-byte [`UNPKG_MAGIC`].
pub fn is_unpkg_magic(bytes: &[u8]) -> bool {
    bytes.len() >= UNPKG_MAGIC.len() && bytes[0..UNPKG_MAGIC.len()] == UNPKG_MAGIC
}

/// Fail-closed error returned by `.unpkg` packing and integrity verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnpkgError {
    BadMagic,
    Corrupt(String),
    PackInvalid(String),
    NoCompatibleIsa {
        host_arch: TargetArch,
        available: Vec<String>,
    },
}

impl UnpkgError {
    pub const fn code(&self) -> &'static str {
        match self {
            Self::BadMagic
            | Self::Corrupt(_)
            | Self::PackInvalid(_)
            | Self::NoCompatibleIsa {
                host_arch: _,
                available: _,
            } => E_UNPKG_CORRUPT,
        }
    }

    fn from_internal_error(err: NpkgError) -> Self {
        match err {
            NpkgError::BadMagic | NpkgError::UnpkgNotNpkg => Self::BadMagic,
            NpkgError::PackValidation(msg) => Self::PackInvalid(msg),
            NpkgError::NoCompatibleIsa {
                host_arch,
                available,
            } => Self::NoCompatibleIsa {
                host_arch,
                available,
            },
            other => Self::Corrupt(other.to_string()),
        }
    }
}

impl fmt::Display for UnpkgError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BadMagic => write!(
                f,
                "{E_UNPKG_CORRUPT}: expected .unpkg magic UNPK\\x01\\x00\\x00\\x00"
            ),
            Self::Corrupt(detail) => write!(f, "{E_UNPKG_CORRUPT}: {detail}"),
            Self::PackInvalid(detail) => write!(f, "{E_UNPKG_CORRUPT}: pack invalid: {detail}"),
            Self::NoCompatibleIsa {
                host_arch,
                available,
            } => write!(
                f,
                "{E_UNPKG_CORRUPT}: no compatible ISA slice for host `{host_arch}` (available: [{}])",
                available.join(", ")
            ),
        }
    }
}

impl core::error::Error for UnpkgError {}

/// Private-constructor structural & BLAKE3 integrity view of an unverified `.unpkg` container.
///
/// Intentionally:
/// - Does NOT derive `Deserialize`.
/// - Implements **ZERO** `From`/`Into` conversion into [`crate::format::VerifiedNpkg`] or `.npkg` v3.
/// - Always stamps `admitted() == false`, `proof_present() == false`, and
///   `evidence_depth() == "UNVERIFIED_UNPKG_INTEGRITY_ONLY"`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedUnpkgIntegrity {
    header: NpkgHeader,
    symbols: Vec<NpkgSymbolEntry>,
    isa_slices: Vec<VerifiedIsaSlice>,
    metadata: NpkgMetadata,
    metadata_bytes: Vec<u8>,
    exec_text: Vec<u8>,
    payload: Vec<u8>,
    witness: Vec<u8>,
    approval: Vec<u8>,
}

impl VerifiedUnpkgIntegrity {
    fn from_parts(parts: ParsedContainerParts) -> Self {
        let ParsedContainerParts {
            header,
            symbols,
            isa_slices,
            metadata,
            metadata_bytes,
            exec_text,
            payload,
            witness,
            approval,
        } = parts;
        Self {
            header,
            symbols,
            isa_slices,
            metadata,
            metadata_bytes,
            exec_text,
            payload,
            witness,
            approval,
        }
    }

    /// Always `false`: `.unpkg` containers are unverified and NEVER admitted for execution.
    pub const fn admitted(&self) -> bool {
        false
    }

    /// Always `false`: `.unpkg` containers carry zero embedded Lean/NLD1 proof evidence.
    pub const fn proof_present(&self) -> bool {
        false
    }

    /// Always `"UNVERIFIED_UNPKG_INTEGRITY_ONLY"`.
    pub const fn evidence_depth(&self) -> &'static str {
        UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE
    }

    pub fn header(&self) -> &NpkgHeader {
        &self.header
    }

    pub fn symbols(&self) -> &[NpkgSymbolEntry] {
        &self.symbols
    }

    pub fn isa_slices(&self) -> &[VerifiedIsaSlice] {
        &self.isa_slices
    }

    pub const fn is_fat_multi_isa(&self) -> bool {
        (self.header.flags & FLAG_FAT_MULTI_ISA) != 0
    }

    pub fn select_best_isa_slice(
        &self,
        host_caps: HostIsaCaps,
    ) -> Result<&VerifiedIsaSlice, UnpkgError> {
        let mut best: Option<&VerifiedIsaSlice> = None;
        for slice in &self.isa_slices {
            if host_caps.supports(slice.isa_profile()) {
                let replace = match best {
                    None => true,
                    Some(cur) => {
                        slice.isa_profile().priority_rank() > cur.isa_profile().priority_rank()
                    }
                };
                if replace {
                    best = Some(slice);
                }
            }
        }
        best.ok_or_else(|| UnpkgError::NoCompatibleIsa {
            host_arch: host_caps.arch,
            available: self
                .isa_slices
                .iter()
                .map(|s| s.isa_profile().as_str().to_string())
                .collect(),
        })
    }

    pub fn metadata(&self) -> &NpkgMetadata {
        &self.metadata
    }

    pub fn metadata_bytes(&self) -> &[u8] {
        &self.metadata_bytes
    }

    pub fn exec_text(&self) -> &[u8] {
        &self.exec_text
    }

    pub fn payload(&self) -> &[u8] {
        &self.payload
    }

    pub fn witness(&self) -> &[u8] {
        &self.witness
    }

    pub fn approval(&self) -> &[u8] {
        &self.approval
    }

    pub fn elf_kind(&self) -> ElfKind {
        if (self.header.flags & FLAG_ELF_DYN) != 0 {
            ElfKind::Dyn
        } else {
            ElfKind::Exec
        }
    }

    pub fn declared_verification_tier(&self) -> &str {
        &self.metadata.verification_tier
    }
}

/// Owned, integrity-checked unverified `.unpkg` container (`UNPK\x01\x00\x00\x00`).
///
/// Intentionally implements **ZERO** `From`/`Into` conversion into [`crate::format::VerifiedNpkg`]
/// or `.npkg` v3, and does NOT derive `Deserialize`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnpkgContainer {
    bytes: Vec<u8>,
    integrity: VerifiedUnpkgIntegrity,
}

impl UnpkgContainer {
    /// Parses and verifies owned bytes as an `.unpkg` container.
    pub fn from_bytes(bytes: Vec<u8>) -> Result<Self, UnpkgError> {
        let integrity = parse_and_verify_unpkg_integrity(&bytes)?;
        Ok(Self { bytes, integrity })
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }

    pub fn integrity(&self) -> &VerifiedUnpkgIntegrity {
        &self.integrity
    }

    pub fn into_parts(self) -> (Vec<u8>, VerifiedUnpkgIntegrity) {
        (self.bytes, self.integrity)
    }

    pub fn blake3_hex(&self) -> String {
        hex_encode(blake3::hash(&self.bytes).as_bytes())
    }

    /// Always `false`: `.unpkg` containers are NEVER admitted for execution.
    pub const fn admitted(&self) -> bool {
        false
    }

    /// Always `false`: `.unpkg` containers contain zero proofs.
    pub const fn proof_present(&self) -> bool {
        false
    }

    /// Always `"UNVERIFIED_UNPKG_INTEGRITY_ONLY"`.
    pub const fn evidence_depth(&self) -> &'static str {
        UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE
    }
}

/// Packs an ELF64 artifact + metadata into a canonical, 4096-byte page-aligned unverified
/// `.unpkg` container (`UNPK\x01\x00\x00\x00`, `version = 1`) and immediately self-verifies its
/// structural BLAKE3 integrity.
pub fn pack_unpkg(inputs: PackInputs<'_>) -> Result<UnpkgContainer, UnpkgError> {
    let (bytes, parts) = pack_container_raw(inputs, ContainerWireMagic::UnpkgV1)
        .map_err(UnpkgError::from_internal_error)?;
    Ok(UnpkgContainer {
        bytes,
        integrity: VerifiedUnpkgIntegrity::from_parts(parts),
    })
}

/// Packs a multi-ISA fat artifact set into a canonical, 4096-byte page-aligned unverified
/// `.unpkg` container (`UNPK\x01\x00\x00\x00`, `version = 1`, `NFAT` payload) and immediately
/// self-verifies its structural BLAKE3 integrity.
pub fn pack_fat_unpkg(inputs: FatPackInputs<'_>) -> Result<UnpkgContainer, UnpkgError> {
    let (bytes, parts) = pack_fat_container_raw(inputs, ContainerWireMagic::UnpkgV1)
        .map_err(UnpkgError::from_internal_error)?;
    Ok(UnpkgContainer {
        bytes,
        integrity: VerifiedUnpkgIntegrity::from_parts(parts),
    })
}

/// Strict fail-closed parser & BLAKE3 structural integrity verifier for `.unpkg` containers.
///
/// Rejects non-`UNPK\x01\x00\x00\x00` magic (including `.npkg` v1/v2/v3), unknown flags,
/// unaligned sections, overlapping regions, non-zero padding bytes, W^X violations, or any
/// 1-bit tamper anywhere in header, symtab, metadata, exec_text, payload, witness, or approval.
pub fn parse_and_verify_unpkg_integrity(bytes: &[u8]) -> Result<VerifiedUnpkgIntegrity, UnpkgError> {
    if !is_unpkg_magic(bytes) {
        return Err(UnpkgError::BadMagic);
    }
    let parts = parse_and_verify_container_raw(bytes, ContainerWireMagic::UnpkgV1)
        .map_err(UnpkgError::from_internal_error)?;
    let integrity = VerifiedUnpkgIntegrity::from_parts(parts);
    if integrity.header().magic != UNPKG_MAGIC || integrity.header().version != UNPKG_VERSION {
        return Err(UnpkgError::Corrupt(format!(
            "unexpected .unpkg header magic/version (version={})",
            integrity.header().version
        )));
    }
    Ok(integrity)
}
