#![forbid(unsafe_code)]
//! Fail-Closed Content-Addressed Store Bridge for Fat Multi-Arch `.npkg v3` Fleet TCB Bundles
//! (`noble-store-core::fleet_ca_store`).
//!
//! Wraps [`MantleFsStore`] across BOTH [`MantleStoreBackend::Snix`] and
//! [`MantleStoreBackend::Casita`] so every Fleet Security TCB `.npkg v3` bundle and its chunked
//! `LeanExport` / `NLD1` proof artifacts live content-addressed in the Mantle CA store with
//! deterministic deduplication and hostile-store zero-trust re-verification on every read.
//!
//! Security & TCB Trust Boundary:
//! - Rejects [`DEV_CI_LMS_PUBKEY_BLAKE3`] and all-zero LMS public-key digests fail-closed
//!   (`E_RELEASE_DEV_KEY_FORBIDDEN` / `E_FLEET_DEV_KEY_FORBIDDEN`).
//! - Rejects unverified `.unpkg` (`UNPK\x01\x00\x00\x00`, `E_UNPKG_NOT_NPKG`), legacy v1/v2
//!   containers (`E_NPKG_LEGACY_UNREPLAYED_RETIRED`), single-ISA containers
//!   (`E_FLEET_SINGLE_ISA_FORBIDDEN`), containers missing `x86_64` or `aarch64` slices/proofs
//!   (`E_FLEET_MISSING_REQUIRED_ISA`), and containers missing embedded `NLD1` proof tables
//!   (`E_NPKG_V3_MISSING_EMBEDDED_NLD1`) BEFORE any byte enters the CA store.
//! - Treats on-disk CA store storage as hostile: [`FleetNpkgV3CaStore::fetch_and_verify_npkg_v3`]
//!   re-verifies Casita trust policy, exact castore envelope integrity, `BLAKE3(bytes) ==
//!   pin.artifact_blake3`, full `.npkg v3` structural + `NLD1` bijection invariants, and 4-layer
//!   identity (`spec_id`, `contract_id`, `abi_id`, `impl_cert`) on EVERY read.
//! - Storage in the CA store NEVER grants execution admission by itself — execution admission
//!   still requires unconditional `#![no_std]` `NoStdLeanKernel` replay with consumer-owned
//!   `expected_statements` AND `symbol_bindings` (theorems about the exact symbol bytes with
//!   consumer-pinned definitions) plus an authenticated publisher or byte pin
//!   (`verify_npkg_v3_and_admit`).

use std::collections::BTreeMap;
use std::path::Path;

use noble_verify_core::binary_delta_export::{
    decode_binary_delta_export_with_limit, MAX_DELTA_WIRE_BYTES,
};
use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, NpkgV3StructuralView, DEV_CI_LMS_PUBKEY_BLAKE3,
    E_NPKG_V3_MISSING_EMBEDDED_NLD1, E_NPKG_V3_SPEC_ID_MISMATCH, E_RELEASE_DEV_KEY_FORBIDDEN,
};
use noble_verify_core::pqc_lms::ct_root_eq;
use noble_verify_core::ProofCommitDerivationV1;
use serde::{Deserialize, Serialize};

use crate::core::{
    reject_duplicate_json_keys, AbiId, Blake3Hex32, ContractId, SpecId, MAX_BUNDLE_BYTES,
};
use crate::mantle_adapter::{MantleChunkedPublishReport, MantleFsStore, MantleStoreConfig};
use crate::mantle_compat::{
    parse_mantle_castore_root_name, MantleCastoreNode, MantleError, MantlePayloadKind,
    MantleStoreBackend, MANTLE_CASTORE_ROOT_PREFIX,
};
use crate::proof_commit_store::{LeanExportChunkManifest, ProofCommitStore};
use crate::storage_port::{SlotStoragePort, StoreError};

/// Canonical URI prefix carried in [`FleetNpkgV3Pin::mantle_castore_root`].
pub const FLEET_MANTLE_CASTORE_URI_PREFIX: &str = "mantle:castore:blake3:";
/// Required x86_64 ISA family token for fat Fleet Security TCB `.npkg v3` bundles.
pub const FLEET_REQUIRED_ISA_X86_64: &str = "x86_64";
/// Required aarch64 ISA family token for fat Fleet Security TCB `.npkg v3` bundles.
pub const FLEET_REQUIRED_ISA_AARCH64: &str = "aarch64";
/// Canonical schema tag for serialized [`FleetNpkgV3Pin`] records.
pub const FLEET_NPKG_V3_PIN_SCHEMA_V1: &str = "noble-fleet-npkg-v3-pin/v1";
/// Domain separator for [`compute_fleet_impl_cert`].
pub const FLEET_IMPL_CERT_DOMAIN_V1: &str = "noble-fleet-npkg-v3-impl-cert/v1";
/// Unverified development container magic rejected fail-closed by fleet CA store ingestion.
pub const UNPKG_MAGIC_V1: [u8; 8] = *b"UNPK\x01\x00\x00\x00";
/// Maximum byte length of a fleet bundle name.
pub const MAX_FLEET_BUNDLE_NAME_BYTES: usize = 128;
/// Maximum serialized byte size of a [`FleetNpkgV3Pin`] JSON document (16 KiB).
pub const MAX_FLEET_PIN_JSON_BYTES: usize = 16 * 1024;

/// Canonical bundle name for Fleet Security TCB Bundle 1 (PQ & CT Crypto).
pub const FLEET_BUNDLE_CRYPTO_TCB: &str = "fleet-crypto-tcb";
/// Canonical bundle name for Fleet Security TCB Bundle 2 (Agent/MCP Egress + Compositor Auth).
pub const FLEET_BUNDLE_GATEKEEPER_COMPOSITOR_TCB: &str = "fleet-gatekeeper-compositor-tcb";
/// Canonical bundle name for Fleet Security TCB Bundle 3 (Bao/Merkle CAFS + Pure-`.nssa` SQLite).
pub const FLEET_BUNDLE_STORAGE_SQLITE_TCB: &str = "fleet-storage-sqlite-tcb";
/// Canonical bundle name for Fleet Security TCB Bundle 4 (Lowered Decision Kernels + Anti-Lockout).
pub const FLEET_BUNDLE_DECISION_ANTILOCKOUT_TCB: &str = "fleet-decision-antilockout-tcb";

/// Denial code: unverified `.unpkg` container submitted instead of `.npkg v3`.
pub const E_UNPKG_NOT_NPKG: &str = "E_UNPKG_NOT_NPKG";
/// Denial code: CI dev LMS public key forbidden for fleet release bundles.
pub const E_FLEET_DEV_KEY_FORBIDDEN: &str = "E_FLEET_DEV_KEY_FORBIDDEN";
/// Denial code: all-zero or malformed LMS public-key digest.
pub const E_FLEET_INVALID_LMS_PUBKEY: &str = "E_FLEET_INVALID_LMS_PUBKEY";
/// Denial code: empty, oversized, or non-canonical bundle name.
pub const E_FLEET_INVALID_BUNDLE_NAME: &str = "E_FLEET_INVALID_BUNDLE_NAME";
/// Denial code: non-fat single-ISA `.npkg v3` rejected by fat fleet policy.
pub const E_FLEET_SINGLE_ISA_FORBIDDEN: &str = "E_FLEET_SINGLE_ISA_FORBIDDEN";
/// Denial code: fat `.npkg v3` missing required `x86_64` or `aarch64` slice or proof entry.
pub const E_FLEET_MISSING_REQUIRED_ISA: &str = "E_FLEET_MISSING_REQUIRED_ISA";
/// Denial code: fetched `.npkg v3` `contract_id` or `abi_id` disagrees with pin.
pub const E_FLEET_CONTRACT_OR_ABI_MISMATCH: &str = "E_FLEET_CONTRACT_OR_ABI_MISMATCH";
/// Denial code: recomputed Layer-4 `impl_cert` disagrees with pin.
pub const E_FLEET_IMPL_CERT_MISMATCH: &str = "E_FLEET_IMPL_CERT_MISMATCH";
/// Denial code: castore root URI or envelope binding disagrees with pin.
pub const E_FLEET_CASTORE_ROOT_MISMATCH: &str = "E_FLEET_CASTORE_ROOT_MISMATCH";

/// Format a 32-byte castore root digest as `mantle:castore:blake3:<64-hex>`.
#[must_use]
pub fn format_mantle_castore_uri(root_digest: &Blake3Hex32) -> String {
    format!("{FLEET_MANTLE_CASTORE_URI_PREFIX}{}", root_digest.to_hex())
}

/// Strictly parse `mantle:castore:blake3:<64-hex>` into its typed [`Blake3Hex32`] root digest.
pub fn parse_mantle_castore_uri(uri: &str) -> Result<Blake3Hex32, StoreError> {
    let hex = uri
        .strip_prefix(FLEET_MANTLE_CASTORE_URI_PREFIX)
        .ok_or_else(|| {
            MantleError::CasitaEnvelopeInvalid(format!(
                "{E_FLEET_CASTORE_ROOT_MISMATCH}: castore URI `{uri}` missing `{FLEET_MANTLE_CASTORE_URI_PREFIX}` prefix"
            ))
        })?;
    Blake3Hex32::parse_hex(hex).map_err(|err| {
        MantleError::CasitaEnvelopeInvalid(format!(
            "{E_FLEET_CASTORE_ROOT_MISMATCH}: invalid castore URI `{uri}`: {err}"
        ))
        .into()
    })
}

/// Convert `mantle:castore:blake3:<64-hex>` into the canonical `MantleFsStore` envelope root
/// (`mantle/castore/<64-hex>`) and its parsed [`Blake3Hex32`] digest.
pub fn mantle_castore_uri_to_envelope_root(uri: &str) -> Result<(String, Blake3Hex32), StoreError> {
    let digest = parse_mantle_castore_uri(uri)?;
    let envelope_root = format!("{MANTLE_CASTORE_ROOT_PREFIX}{}", digest.to_hex());
    Ok((envelope_root, digest))
}

/// Convert a `MantleFsStore` envelope root (`mantle/castore/<64-hex>`) into
/// `mantle:castore:blake3:<64-hex>` and its parsed [`Blake3Hex32`] digest.
pub fn envelope_root_to_mantle_castore_uri(
    envelope_root: &str,
) -> Result<(String, Blake3Hex32), StoreError> {
    let digest = parse_mantle_castore_root_name(envelope_root)?;
    Ok((format_mantle_castore_uri(&digest), digest))
}

/// Structured inputs for computing a deterministic Layer-4 [`compute_fleet_impl_cert`] digest.
#[derive(Debug, Clone, Copy)]
pub struct FleetImplCertInputs<'a> {
    pub spec_id: &'a SpecId,
    pub contract_id: &'a ContractId,
    pub abi_id: &'a AbiId,
    pub artifact_blake3: &'a Blake3Hex32,
    pub exec_text_blake3: &'a [u8; 32],
    pub proof_table_blake3: &'a [u8; 32],
    pub lms_pubkey_blake3: &'a Blake3Hex32,
    pub required_isas: &'a [String],
}

/// Compute the deterministic Layer-4 `impl_cert` binding all 4 Noble identity layers
/// (`spec_id`, `contract_id`, `abi_id`, `artifact_blake3`) together with the container's
/// `exec_text_blake3`, `proof_table_blake3`, `lms_pubkey_blake3`, and `required_isas`.
#[must_use]
pub fn compute_fleet_impl_cert(inputs: &FleetImplCertInputs<'_>) -> Blake3Hex32 {
    let FleetImplCertInputs {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_blake3,
        proof_table_blake3,
        lms_pubkey_blake3,
        required_isas,
    } = *inputs;

    let mut h = blake3::Hasher::new();
    h.update(FLEET_IMPL_CERT_DOMAIN_V1.as_bytes());
    h.update(&[0u8]);
    h.update(spec_id.as_digest().as_bytes());
    h.update(&[0u8]);
    h.update(contract_id.as_digest().as_bytes());
    h.update(&[0u8]);
    h.update(abi_id.as_digest().as_bytes());
    h.update(&[0u8]);
    h.update(artifact_blake3.as_bytes());
    h.update(&[0u8]);
    h.update(exec_text_blake3);
    h.update(&[0u8]);
    h.update(proof_table_blake3);
    h.update(&[0u8]);
    h.update(lms_pubkey_blake3.as_bytes());
    h.update(&[0u8]);
    let isa_count = u64::try_from(required_isas.len()).unwrap_or(u64::MAX);
    h.update(&isa_count.to_le_bytes());
    for isa in required_isas {
        let len = u64::try_from(isa.len()).unwrap_or(u64::MAX);
        h.update(&len.to_le_bytes());
        h.update(isa.as_bytes());
        h.update(&[0u8]);
    }
    Blake3Hex32::from_bytes(*h.finalize().as_bytes())
}

fn validate_bundle_name(bundle_name: &str) -> Result<(), StoreError> {
    if bundle_name.is_empty() || bundle_name.len() > MAX_FLEET_BUNDLE_NAME_BYTES {
        return Err(StoreError::Storage(format!(
            "{E_FLEET_INVALID_BUNDLE_NAME}: bundle_name length {} must be in 1..={MAX_FLEET_BUNDLE_NAME_BYTES}",
            bundle_name.len()
        )));
    }
    if !bundle_name
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
        || bundle_name == "."
        || bundle_name == ".."
    {
        return Err(StoreError::Storage(format!(
            "{E_FLEET_INVALID_BUNDLE_NAME}: bundle_name `{bundle_name}` contains invalid characters"
        )));
    }
    Ok(())
}

fn enforce_production_lms_pubkey_digest(digest: &[u8; 32]) -> Result<(), StoreError> {
    if ct_root_eq(digest, &DEV_CI_LMS_PUBKEY_BLAKE3) {
        return Err(StoreError::Storage(format!(
            "{E_RELEASE_DEV_KEY_FORBIDDEN} ({E_FLEET_DEV_KEY_FORBIDDEN}): CI dev LMS public key is forbidden for fleet CA store publication or retrieval"
        )));
    }
    if ct_root_eq(digest, &[0u8; 32]) {
        return Err(StoreError::Storage(format!(
            "{E_FLEET_INVALID_LMS_PUBKEY}: all-zero LMS public-key digest is forbidden"
        )));
    }
    Ok(())
}

fn validate_required_isas(required_isas: &[String]) -> Result<(), StoreError> {
    let has_x86 = required_isas
        .iter()
        .any(|isa| isa == FLEET_REQUIRED_ISA_X86_64);
    let has_arm = required_isas
        .iter()
        .any(|isa| isa == FLEET_REQUIRED_ISA_AARCH64);
    if !has_x86 || !has_arm {
        return Err(StoreError::Storage(format!(
            "{E_FLEET_MISSING_REQUIRED_ISA}: required_isas must include both `{FLEET_REQUIRED_ISA_X86_64}` and `{FLEET_REQUIRED_ISA_AARCH64}` (got {required_isas:?})"
        )));
    }
    Ok(())
}

fn isa_family(profile: NpkgCoreIsaProfile) -> &'static str {
    match profile {
        NpkgCoreIsaProfile::X86_64Avx512Vl
        | NpkgCoreIsaProfile::X86_64Avx2
        | NpkgCoreIsaProfile::X86_64Baseline => FLEET_REQUIRED_ISA_X86_64,
        NpkgCoreIsaProfile::Aarch64Neon => FLEET_REQUIRED_ISA_AARCH64,
        NpkgCoreIsaProfile::Riscv64 => "riscv64",
        NpkgCoreIsaProfile::Wasm32 => "wasm32",
    }
}

fn verify_fat_fleet_npkg_v3<'a>(
    npkg_bytes: &'a [u8],
) -> Result<NpkgV3StructuralView<'a>, StoreError> {
    if npkg_bytes.len() > MAX_BUNDLE_BYTES {
        return Err(StoreError::BlobTooLarge {
            actual: npkg_bytes.len(),
            max: MAX_BUNDLE_BYTES,
        });
    }
    if npkg_bytes.starts_with(&UNPKG_MAGIC_V1[0..4]) {
        return Err(StoreError::Storage(format!(
            "{E_UNPKG_NOT_NPKG}: unverified .unpkg container is forbidden in fleet CA store"
        )));
    }

    let view = verify_npkg_v3_structural_bytes(npkg_bytes)
        .map_err(|err| StoreError::Storage(err.to_string()))?;

    if !view.is_fat_multi_isa() {
        return Err(StoreError::Storage(format!(
            "{E_FLEET_SINGLE_ISA_FORBIDDEN}: fleet CA store requires fat multi-ISA (`x86_64` + `aarch64`) .npkg v3 containers"
        )));
    }

    if view.proof_entries().is_empty()
        || view.proof_entries().len() != view.symbols().len()
        || view
            .proof_entries()
            .iter()
            .any(|entry| entry.nld1_slice().is_empty())
    {
        return Err(StoreError::Storage(format!(
            "{E_NPKG_V3_MISSING_EMBEDDED_NLD1}: .npkg v3 must carry non-empty 1-to-1 embedded NLD1 proofs for every exported symbol"
        )));
    }

    let mut slice_has_x86_64 = false;
    let mut slice_has_aarch64 = false;
    for slice in view.fat_slices() {
        match isa_family(slice.isa_profile()) {
            FLEET_REQUIRED_ISA_X86_64 => slice_has_x86_64 = true,
            FLEET_REQUIRED_ISA_AARCH64 => slice_has_aarch64 = true,
            _ => {}
        }
    }
    if !slice_has_x86_64 || !slice_has_aarch64 {
        return Err(StoreError::Storage(format!(
            "{E_FLEET_MISSING_REQUIRED_ISA}: fat .npkg v3 payload slices must include both `{FLEET_REQUIRED_ISA_X86_64}` and `{FLEET_REQUIRED_ISA_AARCH64}`"
        )));
    }

    // Structural per-symbol dual-ISA presence check: EVERY exported symbol MUST have BOTH an
    // `x86_64` AND an `aarch64` embedded NLD1 proof entry (rejects asymmetric bundles such as
    // `sym_a@x86_64` + `sym_b@aarch64`). This is presence only (audit M2): the same delta may
    // sit under both entries. Per-ISA byte assurance comes from admission, where each
    // `(isa, symbol)` `DeltaCodeBinding` is checked against that ISA's own slice bytes.
    let mut symbol_isas: BTreeMap<&str, (bool, bool)> = BTreeMap::new();
    for entry in view.proof_entries() {
        let coverage = symbol_isas
            .entry(entry.symbol_name())
            .or_insert((false, false));
        match isa_family(entry.isa_profile()) {
            FLEET_REQUIRED_ISA_X86_64 => coverage.0 = true,
            FLEET_REQUIRED_ISA_AARCH64 => coverage.1 = true,
            _ => {}
        }
    }
    if symbol_isas.is_empty() {
        return Err(StoreError::Storage(format!(
            "{E_FLEET_MISSING_REQUIRED_ISA}: fat .npkg v3 embedded NLD1 proof table contains zero symbols"
        )));
    }
    for (sym_name, (has_x86_64, has_aarch64)) in symbol_isas {
        if !has_x86_64 || !has_aarch64 {
            return Err(StoreError::Storage(format!(
                "{E_FLEET_MISSING_REQUIRED_ISA}: symbol `{sym_name}` in fat .npkg v3 must have embedded NLD1 proof entries for both `{FLEET_REQUIRED_ISA_X86_64}` (present={has_x86_64}) and `{FLEET_REQUIRED_ISA_AARCH64}` (present={has_aarch64})"
            )));
        }
    }

    Ok(view)
}

/// Typed content-addressed pin for a fat multi-ISA (`x86_64` + `aarch64`) Fleet Security TCB
/// `.npkg v3` bundle stored in [`FleetNpkgV3CaStore`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FleetNpkgV3Pin {
    pub bundle_name: String,
    pub artifact_blake3: Blake3Hex32,
    pub spec_id: SpecId,
    pub contract_id: ContractId,
    pub abi_id: AbiId,
    pub impl_cert: Blake3Hex32,
    pub required_isas: Vec<String>,
    pub lms_pubkey_blake3: Blake3Hex32,
    pub mantle_castore_root: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct FleetNpkgV3PinWire {
    schema: String,
    bundle_name: String,
    artifact_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    impl_cert: String,
    required_isas: Vec<String>,
    lms_pubkey_blake3: String,
    mantle_castore_root: String,
}

impl FleetNpkgV3Pin {
    /// Validate all structural and key-custody invariants of this pin fail-closed.
    pub fn validate(&self) -> Result<(), StoreError> {
        let Self {
            bundle_name,
            artifact_blake3: _,
            spec_id: _,
            contract_id: _,
            abi_id: _,
            impl_cert: _,
            required_isas,
            lms_pubkey_blake3,
            mantle_castore_root,
        } = self;

        validate_bundle_name(bundle_name)?;
        enforce_production_lms_pubkey_digest(lms_pubkey_blake3.as_bytes())?;
        validate_required_isas(required_isas)?;
        let _ = parse_mantle_castore_uri(mantle_castore_root)?;
        Ok(())
    }

    /// Parse `mantle_castore_root` (`mantle:castore:blake3:<hex>`) into its [`Blake3Hex32`] root digest.
    pub fn mantle_castore_root_digest(&self) -> Result<Blake3Hex32, StoreError> {
        parse_mantle_castore_uri(&self.mantle_castore_root)
    }

    /// Return the corresponding `MantleFsStore` envelope root name (`mantle/castore/<hex>`).
    pub fn mantle_castore_envelope_root(&self) -> Result<String, StoreError> {
        let (envelope_root, _) = mantle_castore_uri_to_envelope_root(&self.mantle_castore_root)?;
        Ok(envelope_root)
    }

    /// Serialize this validated pin as canonical JSON bytes.
    pub fn to_canonical_json_bytes(&self) -> Result<Vec<u8>, StoreError> {
        self.validate()?;
        let Self {
            bundle_name,
            artifact_blake3,
            spec_id,
            contract_id,
            abi_id,
            impl_cert,
            required_isas,
            lms_pubkey_blake3,
            mantle_castore_root,
        } = self;
        let wire = FleetNpkgV3PinWire {
            schema: FLEET_NPKG_V3_PIN_SCHEMA_V1.to_string(),
            bundle_name: bundle_name.clone(),
            artifact_blake3: artifact_blake3.to_hex(),
            spec_id: spec_id.to_hex(),
            contract_id: contract_id.to_hex(),
            abi_id: abi_id.to_hex(),
            impl_cert: impl_cert.to_hex(),
            required_isas: required_isas.clone(),
            lms_pubkey_blake3: lms_pubkey_blake3.to_hex(),
            mantle_castore_root: mantle_castore_root.clone(),
        };
        let bytes = serde_json::to_vec(&wire).map_err(|err| {
            StoreError::Storage(format!("serialize FleetNpkgV3Pin failed: {err}"))
        })?;
        if bytes.len() > MAX_FLEET_PIN_JSON_BYTES {
            return Err(StoreError::BlobTooLarge {
                actual: bytes.len(),
                max: MAX_FLEET_PIN_JSON_BYTES,
            });
        }
        Ok(bytes)
    }

    /// Strictly parse and validate a [`FleetNpkgV3Pin`] from canonical JSON bytes.
    pub fn from_json_bytes(raw: &[u8]) -> Result<Self, StoreError> {
        if raw.len() > MAX_FLEET_PIN_JSON_BYTES {
            return Err(StoreError::BlobTooLarge {
                actual: raw.len(),
                max: MAX_FLEET_PIN_JSON_BYTES,
            });
        }
        reject_duplicate_json_keys(raw)?;
        let wire: FleetNpkgV3PinWire = serde_json::from_slice(raw)
            .map_err(|err| StoreError::Storage(format!("parse FleetNpkgV3Pin failed: {err}")))?;
        let FleetNpkgV3PinWire {
            schema,
            bundle_name,
            artifact_blake3,
            spec_id,
            contract_id,
            abi_id,
            impl_cert,
            required_isas,
            lms_pubkey_blake3,
            mantle_castore_root,
        } = wire;
        if schema != FLEET_NPKG_V3_PIN_SCHEMA_V1 {
            return Err(StoreError::Storage(format!(
                "unsupported FleetNpkgV3Pin schema `{schema}` (expected `{FLEET_NPKG_V3_PIN_SCHEMA_V1}`)"
            )));
        }
        let pin = Self {
            bundle_name,
            artifact_blake3: Blake3Hex32::parse_hex(&artifact_blake3)?,
            spec_id: SpecId::parse_hex(&spec_id)?,
            contract_id: ContractId::parse_hex(&contract_id)?,
            abi_id: AbiId::parse_hex(&abi_id)?,
            impl_cert: Blake3Hex32::parse_hex(&impl_cert)?,
            required_isas,
            lms_pubkey_blake3: Blake3Hex32::parse_hex(&lms_pubkey_blake3)?,
            mantle_castore_root,
        };
        pin.validate()?;
        Ok(pin)
    }
}

/// Detailed publication receipt returned by [`FleetNpkgV3CaStore::publish_verified_npkg_v3_with_report`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FleetNpkgV3PublishReport {
    pub pin: FleetNpkgV3Pin,
    pub envelope_root: String,
    pub deduplicated_reused: bool,
    pub byte_len: u64,
    pub symbol_count: usize,
    pub proof_entry_count: usize,
    pub backend: MantleStoreBackend,
}

/// Content-addressed proof-commit publication receipt linking [`ProofCommitStore`] verification
/// with newline-aligned chunked `LeanExport` storage in [`MantleFsStore`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FleetProofCommitCaReport {
    pub tree_id: String,
    pub drv_id: String,
    pub leanexport_blake3: Blake3Hex32,
    pub chunked_blob_manifest_uri: String,
    pub leanexport_manifest_uri: String,
    pub chunk_report: MantleChunkedPublishReport,
    pub proof_store_new_unique_chunks: usize,
    pub proof_store_dedup_reused_chunks: usize,
    pub backend: MantleStoreBackend,
}

/// Content-addressed pin for an embedded or sidecar `NLD1` proof delta stored in [`FleetNpkgV3CaStore`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FleetNld1ProofPin {
    pub nld1_blake3: Blake3Hex32,
    pub byte_len: u64,
    pub mantle_castore_root: String,
    pub deduplicated_reused: bool,
    pub backend: MantleStoreBackend,
}

/// Fail-closed Content-Addressed `.npkg v3` Fleet Store Bridge wrapping [`MantleFsStore`]
/// across BOTH [`MantleStoreBackend::Snix`] and [`MantleStoreBackend::Casita`].
#[derive(Debug, Clone)]
pub struct FleetNpkgV3CaStore {
    store: MantleFsStore,
}

impl FleetNpkgV3CaStore {
    /// Open or initialize a hardened Mantle CA store (`Snix` or `Casita`) for Fleet `.npkg v3`
    /// bundles and proof artifacts.
    pub fn open(config: MantleStoreConfig) -> Result<Self, StoreError> {
        let store = MantleFsStore::open(config)?;
        Ok(Self { store })
    }

    /// Wrap an already-opened [`MantleFsStore`].
    #[must_use]
    pub const fn from_mantle_store(store: MantleFsStore) -> Self {
        Self { store }
    }

    /// Borrow the underlying [`MantleFsStore`].
    #[must_use]
    pub const fn mantle_store(&self) -> &MantleFsStore {
        &self.store
    }

    /// Mutably borrow the underlying [`MantleFsStore`].
    pub fn mantle_store_mut(&mut self) -> &mut MantleFsStore {
        &mut self.store
    }

    /// Consume this bridge and return the underlying [`MantleFsStore`].
    #[must_use]
    pub fn into_mantle_store(self) -> MantleFsStore {
        self.store
    }

    /// Return the active Mantle backend (`Snix` or `Casita`).
    #[must_use]
    pub fn backend(&self) -> MantleStoreBackend {
        self.store.backend()
    }

    /// Return the hardened Mantle state directory path.
    #[must_use]
    pub fn state_dir(&self) -> &Path {
        self.store.state_dir()
    }

    /// Return the hardened `mantle/castore/` directory path.
    #[must_use]
    pub fn castore_dir(&self) -> &Path {
        self.store.castore_dir()
    }

    /// Verify and content-address a fat multi-ISA (`x86_64` + `aarch64`) `.npkg v3` fleet bundle
    /// in the backing [`MantleFsStore`], returning its deterministic [`FleetNpkgV3Pin`].
    ///
    /// Fails closed BEFORE writing any bytes into the CA store if:
    /// - `expected_lms_pubkey_blake3` equals [`DEV_CI_LMS_PUBKEY_BLAKE3`] or is all-zero,
    /// - `npkg_bytes` is an unverified `.unpkg`, legacy v1/v2 `.npkg`, single-ISA `.npkg v3`,
    ///   missing `x86_64` or `aarch64` slices/proofs, or missing embedded `NLD1` proof table, or
    /// - `Casita` trust policy revalidation fails.
    pub fn publish_verified_npkg_v3(
        &mut self,
        bundle_name: &str,
        npkg_bytes: &[u8],
        expected_lms_pubkey_blake3: &[u8; 32],
    ) -> Result<FleetNpkgV3Pin, StoreError> {
        let report = self.publish_verified_npkg_v3_with_report(
            bundle_name,
            npkg_bytes,
            expected_lms_pubkey_blake3,
        )?;
        Ok(report.pin)
    }

    /// Same as [`Self::publish_verified_npkg_v3`], also reporting castore deduplication reuse
    /// (`deduplicated_reused`) and structural counts.
    pub fn publish_verified_npkg_v3_with_report(
        &mut self,
        bundle_name: &str,
        npkg_bytes: &[u8],
        expected_lms_pubkey_blake3: &[u8; 32],
    ) -> Result<FleetNpkgV3PublishReport, StoreError> {
        validate_bundle_name(bundle_name)?;
        enforce_production_lms_pubkey_digest(expected_lms_pubkey_blake3)?;
        let _ = self.store.revalidate_casita_trust_policy()?;

        // Structural + Verus 1-to-1 NLD1 bijection + mandatory fat (x86_64 + aarch64) verification
        // BEFORE accepting any bytes into the CA store.
        let view = verify_fat_fleet_npkg_v3(npkg_bytes)?;

        let artifact_blake3 = Blake3Hex32::of_bytes(npkg_bytes);
        let byte_len = u64::try_from(npkg_bytes.len()).map_err(|_| {
            MantleError::CasitaEnvelopeInvalid(".npkg v3 byte length exceeds u64".to_string())
        })?;
        let node = MantleCastoreNode {
            payload_blake3: artifact_blake3.clone(),
            size: byte_len,
            executable: false,
            kind: MantlePayloadKind::ArtifactBytes,
        };

        // 1. Publish exact 2-entry Mantle castore envelope (`mantle/castore/<64-hex>/{content, node.postcard}`).
        let (envelope_root, root_digest, deduplicated_reused) =
            self.store.publish_castore_envelope(&node, npkg_bytes)?;
        // 2. Index content-addressed BLAKE3 key via `SlotStoragePort::put_blob_verified` (idempotent reuse of identical castore envelope).
        self.store.put_blob_verified(&artifact_blake3, npkg_bytes)?;

        let spec_id = SpecId::from_digest(Blake3Hex32::from_bytes(*view.spec_id()));
        let contract_id = ContractId::from_digest(Blake3Hex32::from_bytes(*view.contract_id()));
        let abi_id = AbiId::from_digest(Blake3Hex32::from_bytes(*view.abi_id()));
        let lms_pubkey_blake3 = Blake3Hex32::from_bytes(*expected_lms_pubkey_blake3);
        let required_isas = vec![
            FLEET_REQUIRED_ISA_X86_64.to_string(),
            FLEET_REQUIRED_ISA_AARCH64.to_string(),
        ];
        let impl_cert = compute_fleet_impl_cert(&FleetImplCertInputs {
            spec_id: &spec_id,
            contract_id: &contract_id,
            abi_id: &abi_id,
            artifact_blake3: &artifact_blake3,
            exec_text_blake3: view.exec_text_blake3(),
            proof_table_blake3: view.proof_table_blake3(),
            lms_pubkey_blake3: &lms_pubkey_blake3,
            required_isas: &required_isas,
        });
        let mantle_castore_root = format_mantle_castore_uri(&root_digest);

        let pin = FleetNpkgV3Pin {
            bundle_name: bundle_name.to_string(),
            artifact_blake3,
            spec_id,
            contract_id,
            abi_id,
            impl_cert,
            required_isas,
            lms_pubkey_blake3,
            mantle_castore_root,
        };
        pin.validate()?;

        Ok(FleetNpkgV3PublishReport {
            pin,
            envelope_root,
            deduplicated_reused,
            byte_len,
            symbol_count: view.symbols().len(),
            proof_entry_count: view.proof_entries().len(),
            backend: self.store.backend(),
        })
    }

    /// Fetch a pinned `.npkg v3` bundle from [`MantleFsStore`] and re-verify it end-to-end
    /// assuming hostile storage on disk.
    ///
    /// Re-verifies:
    /// 1. Pin invariants (including non-dev LMS key custody and required `x86_64` + `aarch64` ISAs);
    /// 2. Live `Casita` trust policy (when backend is `Casita`);
    /// 3. Content-addressed `SlotStoragePort::get_blob(&pin.artifact_blake3)` AND direct castore
    ///    envelope verification at `pin.mantle_castore_root` (`MANTLE_CASTORE_ROOT_PREFIX`);
    /// 4. Independent `Blake3Hex32::of_bytes(&bytes) == pin.artifact_blake3`;
    /// 5. Full `.npkg v3` structural + fat multi-ISA + non-empty 1-to-1 `NLD1` proof table checks;
    /// 6. Exact 4-layer identity parity (`spec_id`, `contract_id`, `abi_id`, `impl_cert`).
    pub fn fetch_and_verify_npkg_v3(&self, pin: &FleetNpkgV3Pin) -> Result<Vec<u8>, StoreError> {
        pin.validate()?;
        let (expected_envelope_root, expected_root_digest) =
            mantle_castore_uri_to_envelope_root(&pin.mantle_castore_root)?;
        let _ = self.store.revalidate_casita_trust_policy()?;

        // 1. Fetch by content-addressed BLAKE3 key via SlotStoragePort.
        let blob_bytes = self.store.get_blob(&pin.artifact_blake3)?.ok_or_else(|| {
            MantleError::CasitaRootMissing(format!(
                "fleet bundle `{}` artifact `{}` not found in CA store",
                pin.bundle_name,
                pin.artifact_blake3.to_hex()
            ))
        })?;

        // 2. Independently verify the pinned castore envelope (`mantle/castore/<64-hex>`) matches.
        let (node, envelope_bytes) = self.store.read_castore_envelope(&expected_root_digest)?;
        if node.kind != MantlePayloadKind::ArtifactBytes || node.executable {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "{E_FLEET_CASTORE_ROOT_MISMATCH}: castore envelope `{expected_envelope_root}` has unexpected kind {:?} / executable={}",
                node.kind, node.executable
            ))
            .into());
        }
        if node.payload_blake3 != pin.artifact_blake3 {
            return Err(StoreError::BlobDigestMismatch {
                expected: pin.artifact_blake3.clone(),
                actual: node.payload_blake3,
            });
        }
        if envelope_bytes != blob_bytes {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "{E_FLEET_CASTORE_ROOT_MISMATCH}: blob index bytes diverge from pinned castore envelope `{expected_envelope_root}`"
            ))
            .into());
        }

        // 3. Recompute exact BLAKE3 content digest over fetched bytes.
        let actual_blake3 = Blake3Hex32::of_bytes(&blob_bytes);
        if actual_blake3 != pin.artifact_blake3 {
            return Err(StoreError::BlobDigestMismatch {
                expected: pin.artifact_blake3.clone(),
                actual: actual_blake3,
            });
        }

        // 4. Re-verify .npkg v3 structure, fat multi-ISA coverage, and embedded NLD1 proof table.
        let view = verify_fat_fleet_npkg_v3(&blob_bytes)?;

        // 5. Re-verify exact 4-layer identity match against pin.
        let actual_spec_id = SpecId::from_digest(Blake3Hex32::from_bytes(*view.spec_id()));
        if actual_spec_id != pin.spec_id {
            return Err(StoreError::Storage(format!(
                "{E_NPKG_V3_SPEC_ID_MISMATCH}: bundle `{}` spec_id `{}` disagrees with pin `{}`",
                pin.bundle_name,
                actual_spec_id.to_hex(),
                pin.spec_id.to_hex()
            )));
        }
        let actual_contract_id =
            ContractId::from_digest(Blake3Hex32::from_bytes(*view.contract_id()));
        if actual_contract_id != pin.contract_id {
            return Err(StoreError::Storage(format!(
                "{E_FLEET_CONTRACT_OR_ABI_MISMATCH}: bundle `{}` contract_id `{}` disagrees with pin `{}`",
                pin.bundle_name,
                actual_contract_id.to_hex(),
                pin.contract_id.to_hex()
            )));
        }
        let actual_abi_id = AbiId::from_digest(Blake3Hex32::from_bytes(*view.abi_id()));
        if actual_abi_id != pin.abi_id {
            return Err(StoreError::Storage(format!(
                "{E_FLEET_CONTRACT_OR_ABI_MISMATCH}: bundle `{}` abi_id `{}` disagrees with pin `{}`",
                pin.bundle_name,
                actual_abi_id.to_hex(),
                pin.abi_id.to_hex()
            )));
        }

        let recomputed_impl_cert = compute_fleet_impl_cert(&FleetImplCertInputs {
            spec_id: &actual_spec_id,
            contract_id: &actual_contract_id,
            abi_id: &actual_abi_id,
            artifact_blake3: &actual_blake3,
            exec_text_blake3: view.exec_text_blake3(),
            proof_table_blake3: view.proof_table_blake3(),
            lms_pubkey_blake3: &pin.lms_pubkey_blake3,
            required_isas: &pin.required_isas,
        });
        if recomputed_impl_cert != pin.impl_cert {
            return Err(StoreError::Storage(format!(
                "{E_FLEET_IMPL_CERT_MISMATCH}: bundle `{}` recomputed impl_cert `{}` disagrees with pin `{}`",
                pin.bundle_name,
                recomputed_impl_cert.to_hex(),
                pin.impl_cert.to_hex()
            )));
        }

        Ok(blob_bytes)
    }

    /// Gate a `mantle.vcs.proof-commit.v1` derivation through [`ProofCommitStore`] (triple-kernel
    /// Verus-verified offline gate) and persist its newline-aligned chunked `LeanExport` artifact
    /// and [`LeanExportChunkManifest`] into the same [`MantleFsStore`] CA store.
    pub fn publish_proof_commit(
        &mut self,
        proof_store: &mut ProofCommitStore,
        derivation: &ProofCommitDerivationV1,
        leanexport_bytes: &[u8],
        chunk_target_bytes: usize,
    ) -> Result<FleetProofCommitCaReport, StoreError> {
        let _ = self.store.revalidate_casita_trust_policy()?;

        // Gate 1: Run triple-kernel offline verification & chunk provenance indexing FIRST
        // so broken/`sorry`/unpinned commits NEVER mutate the CA store.
        let published = proof_store
            .publish_commit(derivation, leanexport_bytes, chunk_target_bytes)
            .map_err(|err| StoreError::Storage(err.to_string()))?;

        let tree_id = published.tree_id().to_string();
        let drv_id = published.drv_id().to_string();
        let manifest_json = serde_json::to_vec(published.leanexport_manifest()).map_err(|err| {
            StoreError::Storage(format!("serialize LeanExportChunkManifest failed: {err}"))
        })?;
        let proof_store_new_unique_chunks = published.new_unique_chunks_stored();
        let proof_store_dedup_reused_chunks = published.dedup_reused_chunks();
        let leanexport_blake3 = Blake3Hex32::of_bytes(leanexport_bytes);

        // Gate 2: Store newline-aligned chunks in Mantle CA store with cross-commit deduplication.
        let chunk_report = self.store.put_chunked_blob_verified_with_target(
            &leanexport_blake3,
            leanexport_bytes,
            MantlePayloadKind::ProofBaseChunk,
            chunk_target_bytes,
        )?;
        let (chunked_blob_manifest_uri, _) =
            envelope_root_to_mantle_castore_uri(&chunk_report.manifest_root)?;

        // Gate 3: Store the drv_id-linked LeanExportChunkManifest in Mantle CA store as well.
        let manifest_len = u64::try_from(manifest_json.len()).map_err(|_| {
            MantleError::ChunkingInvalid("LeanExportChunkManifest length exceeds u64".to_string())
        })?;
        let manifest_node = MantleCastoreNode {
            payload_blake3: Blake3Hex32::of_bytes(&manifest_json),
            size: manifest_len,
            executable: false,
            kind: MantlePayloadKind::ProofManifest,
        };
        let (_, manifest_root_digest, _) = self
            .store
            .publish_castore_envelope(&manifest_node, &manifest_json)?;
        let leanexport_manifest_uri = format_mantle_castore_uri(&manifest_root_digest);

        Ok(FleetProofCommitCaReport {
            tree_id,
            drv_id,
            leanexport_blake3,
            chunked_blob_manifest_uri,
            leanexport_manifest_uri,
            chunk_report,
            proof_store_new_unique_chunks,
            proof_store_dedup_reused_chunks,
            backend: self.store.backend(),
        })
    }

    /// Reconstruct and cryptographically re-verify a chunked `LeanExport` proof artifact from
    /// [`MantleFsStore`] against a [`FleetProofCommitCaReport`], failing closed on any chunk or
    /// manifest tampering.
    pub fn fetch_and_verify_proof_commit_leanexport(
        &self,
        report: &FleetProofCommitCaReport,
    ) -> Result<Vec<u8>, StoreError> {
        let _ = self.store.revalidate_casita_trust_policy()?;
        let (_, manifest_digest) =
            mantle_castore_uri_to_envelope_root(&report.leanexport_manifest_uri)?;
        let (manifest_node, manifest_bytes) = self.store.read_castore_envelope(&manifest_digest)?;
        if manifest_node.kind != MantlePayloadKind::ProofManifest {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "expected ProofManifest for `{}`, got {:?}",
                report.leanexport_manifest_uri, manifest_node.kind
            ))
            .into());
        }
        reject_duplicate_json_keys(&manifest_bytes)?;
        let manifest: LeanExportChunkManifest = serde_json::from_slice(&manifest_bytes)
            .map_err(|err| StoreError::Storage(format!("parse LeanExportChunkManifest: {err}")))?;
        manifest
            .validate()
            .map_err(|err| StoreError::Storage(err.to_string()))?;
        if manifest.drv_id != report.drv_id
            || manifest.full_export_blake3 != report.leanexport_blake3.to_hex()
        {
            return Err(MantleError::CasitaEnvelopeInvalid(
                "stored LeanExportChunkManifest drv_id/full_export_blake3 disagrees with report"
                    .to_string(),
            )
            .into());
        }

        let reconstructed = self
            .store
            .get_chunked_blob(&report.leanexport_blake3)?
            .ok_or_else(|| {
                MantleError::CasitaRootMissing(format!(
                    "chunked leanexport `{}` not found in CA store",
                    report.leanexport_blake3.to_hex()
                ))
            })?;
        let actual = Blake3Hex32::of_bytes(&reconstructed);
        if actual != report.leanexport_blake3 {
            return Err(StoreError::BlobDigestMismatch {
                expected: report.leanexport_blake3.clone(),
                actual,
            });
        }
        Ok(reconstructed)
    }

    /// Structurally verify and store a single `NLD1` proof delta blob content-addressed inside
    /// [`MantleFsStore`] under `MantlePayloadKind::ProofDeltaChunk`.
    pub fn publish_nld1_proof_blob(
        &mut self,
        nld1_bytes: &[u8],
    ) -> Result<FleetNld1ProofPin, StoreError> {
        let _ = self.store.revalidate_casita_trust_policy()?;
        if nld1_bytes.is_empty() {
            return Err(StoreError::Storage(format!(
                "{E_NPKG_V3_MISSING_EMBEDDED_NLD1}: cannot publish empty NLD1 proof blob"
            )));
        }
        if nld1_bytes.len() > MAX_BUNDLE_BYTES {
            return Err(StoreError::BlobTooLarge {
                actual: nld1_bytes.len(),
                max: MAX_BUNDLE_BYTES,
            });
        }
        let _decoded = decode_binary_delta_export_with_limit(nld1_bytes, MAX_DELTA_WIRE_BYTES)
            .map_err(|err| StoreError::Storage(format!("invalid NLD1 wire payload: {err}")))?;

        let nld1_blake3 = Blake3Hex32::of_bytes(nld1_bytes);
        let byte_len = u64::try_from(nld1_bytes.len()).map_err(|_| {
            MantleError::CasitaEnvelopeInvalid("NLD1 byte length exceeds u64".to_string())
        })?;
        let node = MantleCastoreNode {
            payload_blake3: nld1_blake3.clone(),
            size: byte_len,
            executable: false,
            kind: MantlePayloadKind::ProofDeltaChunk,
        };
        let (_, root_digest, deduplicated_reused) =
            self.store.publish_castore_envelope(&node, nld1_bytes)?;
        Ok(FleetNld1ProofPin {
            nld1_blake3,
            byte_len,
            mantle_castore_root: format_mantle_castore_uri(&root_digest),
            deduplicated_reused,
            backend: self.store.backend(),
        })
    }

    /// Fetch and re-verify an `NLD1` proof delta blob from [`MantleFsStore`], failing closed on
    /// any on-disk tampering or invalid `NLD1` wire structure.
    pub fn fetch_and_verify_nld1_proof_blob(
        &self,
        pin: &FleetNld1ProofPin,
    ) -> Result<Vec<u8>, StoreError> {
        let _ = self.store.revalidate_casita_trust_policy()?;
        let (_, root_digest) = mantle_castore_uri_to_envelope_root(&pin.mantle_castore_root)?;
        let (node, bytes) = self.store.read_castore_envelope(&root_digest)?;
        if node.kind != MantlePayloadKind::ProofDeltaChunk || node.executable {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "{E_FLEET_CASTORE_ROOT_MISMATCH}: NLD1 castore root `{}` has unexpected kind {:?}",
                pin.mantle_castore_root, node.kind
            ))
            .into());
        }
        let actual_len = u64::try_from(bytes.len()).map_err(|_| {
            MantleError::CasitaEnvelopeInvalid("NLD1 byte length exceeds u64".to_string())
        })?;
        if actual_len != pin.byte_len {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "NLD1 byte length {actual_len} disagrees with pin {}",
                pin.byte_len
            ))
            .into());
        }
        let actual = Blake3Hex32::of_bytes(&bytes);
        if actual != pin.nld1_blake3 || node.payload_blake3 != pin.nld1_blake3 {
            return Err(StoreError::BlobDigestMismatch {
                expected: pin.nld1_blake3.clone(),
                actual,
            });
        }
        let _decoded = decode_binary_delta_export_with_limit(&bytes, MAX_DELTA_WIRE_BYTES)
            .map_err(|err| {
                StoreError::Storage(format!("fetched NLD1 failed verification: {err}"))
            })?;
        Ok(bytes)
    }
}
