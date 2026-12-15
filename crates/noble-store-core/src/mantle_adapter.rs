#![forbid(unsafe_code)]
//! `std` Mantle-Compatible Filesystem Backend Adapter (`snix` + `casita`) for `noble-store-core`.
//!
//! Zero `iroh`, zero `tokio`, zero networking dependencies, zero `#[allow(...)]`.
//! Implements [`SlotStoragePort`], [`MantleDiscoveryPort`], and [`MantleRetentionPort`]
//! over a hardened, symlink-free Mantle-compatible state directory supporting BOTH `Snix` and
//! `Casita`:
//! - Preflights `store-identity.json` BEFORE creating directories or mutating state, and publishes
//!   new `store-identity.json` with `create_new` + `O_NOFOLLOW` + `AlreadyExists` re-preflight.
//! - Re-reads and re-validates `casita-trusted-public-keys` (`symlink_metadata` regular file,
//!   `<= 65_536 B`, `1..=64` RFC 4648 base64 32-byte Ed25519 keys) on EVERY read and publish under
//!   `Casita` (validating policy structure and signer-name authorization; cryptographic Ed25519
//!   signature verification is performed by Mantle's `crunch-store` host daemon, and neither
//!   grants Noble execution admission).
//! - Enforces exact 2-entry regular-file envelopes for BOTH `mantle/castore/<64-hex>/{content,
//!   node.postcard}` and `mantle/outputs/<40-hex>/{content, pathinfo.json}` with full BLAKE3
//!   content + root-digest re-verification on every read (zero trust in memory cache).
//! - Persists newline-aligned chunked Option B proofs (`put_chunked_blob_verified` /
//!   `get_chunked_blob`) for cross-kernel castore deduplication.
//! - Maintains O(1) `(contract_id, abi_id, text_blake3)` castore index and pins active slot
//!   closures (including artifact, contract, bundle, chunked witness, and transitive callees)
//!   into `retention-interests/<abi_id>.json`.
//!
//! Honest On-Disk Framing Boundary:
//! - Uses symlink-hardened regular directories rather than `casita/casita.sqlite`, Noble's
//!   deterministic 59-byte `NOBLE-MANTLE-CN1` node framing (`node.postcard`) rather than
//!   `snix_castore::Node`, Noble's `MantleOutputPathInfo` (`noble-mantle-output-pathinfo/v1`)
//!   rather than Nix NAR `snix_store::PathInfo`, and Noble's `MantleRetentionInterest` records
//!   rather than `crunch-gc-core::InterestRecord`.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};

use noble_verify_core::npkg_core::{
    verify_npkg_container_bytes, verify_npkg_structural_bytes, NpkgContainerFormat,
    NpkgContainerView, NpkgCoreAuth, NPKG_MAX_ISA_SLICES,
};
use noble_verify_core::npkg_recipe::{
    NpkgCompactWitnessKind, NpkgCompactWitnessV1, NpkgRecipeProvenanceV1,
    NPKG_COMPACT_WITNESS_SCHEMA_V1,
};
use noble_verify_core::recipe::NobleRecipeV1;
use serde::{Deserialize, Serialize};

use crate::core::{
    reject_duplicate_json_keys, validate_and_bind_linked_layout, AbiId, Blake3Hex32, BundleHash,
    ContractEntry, ContractId, LinkedLayoutSpec, TextHash, VerifiedImplSlot, MAX_BUNDLE_BYTES,
    MAX_CONTRACT_ENTRY_BYTES,
};
use crate::fs_slot::{
    next_atomic_write_seq, persist_verified_slot_to_dir, read_regular_file_nofollow,
    reject_symlink_in_path, resolve_out_dir_path, verify_existing_dir_no_symlinks,
    write_new_nofollow_temp_mode, ReadRegularFileError,
};
use crate::local_disk::{ensure_hardened_dir, reject_symlink_dest, write_file_atomic_nofollow};
use crate::mantle_compat::{
    mantle_castore_root_name, mantle_output_root_name, parse_mantle_castore_root_name,
    parse_mantle_output_root_name, parse_mantle_trust_policy_bytes,
    plan_casita_publication_batches, reassemble_castore_chunks,
    split_into_castore_chunks_with_kind, validate_mantle_store_identity,
    validate_single_atomic_batch, MantleActiveSlotMetadata, MantleCastoreIndexEntry,
    MantleCastoreNode, MantleChunkedBlobManifest, MantleCrunchBridgeExport, MantleDiscoveryPort,
    MantleDiscoveryView, MantleError, MantleIdentityValidationDecision, MantleOutputLookup,
    MantleOutputPathInfo, MantlePayloadKind, MantleRecipeCachePointer, MantleRetentionInterest,
    MantleRetentionPort, MantleRootChange, MantleRootRegistry, MantleStoreBackend,
    MantleStoreIdentityRecord, MantleTrustPolicy, DEFAULT_CASTORE_CHUNK_BYTES,
    MANTLE_CASTORE_ROOT_PREFIX, MANTLE_INTEREST_SCHEMA_VERSION, MANTLE_MAX_TRUST_FILE_BYTES,
    MANTLE_OUTPUT_ROOT_PREFIX, MANTLE_RECIPE_CACHE_POINTER_SCHEMA, MANTLE_RETENTION_INTERESTS_DIR,
    MANTLE_STORE_IDENTITY_FILE_NAME, MANTLE_TRUST_FILE_NAME, MAX_ACTIVE_SLOT_META_BYTES,
    MAX_BRIDGE_EXPORT_ROOTS, MAX_BRIDGE_EXPORT_SLOTS, MAX_CASTORE_NODE_BYTES,
    MAX_MANTLE_IDENTITY_BYTES, MAX_RECIPE_CACHE_POINTER_BYTES, MAX_RETENTION_INTEREST_BYTES,
    MAX_RETENTION_OWNER_BYTES, MAX_RETENTION_PINNED_ROOTS,
};
use crate::storage_port::{ContractStoreEntry, SlotStoragePort, StoreError};

/// Maximum active slots tracked in memory by a single [`MantleFsStore`] instance.
pub const MAX_MANTLE_ACTIVE_SLOTS: usize = 4096;
/// Maximum discovery entries allowed in a single `(contract_id, abi_id, text_blake3)` bucket.
/// Bounded to 64 entries so serialized JSON (`<= ~34 KiB`) stays strictly below
/// `MAX_INDEX_POINTER_BYTES` (64 KiB) and can never wedge bucket reads.
pub const MAX_MANTLE_BUCKET_ENTRIES: usize = 64;
/// Maximum JSON pointer record size under `noble-index/` (64 KiB).
const MAX_INDEX_POINTER_BYTES: usize = 64 * 1024;
/// Maximum directory entries inspected inside a 2-entry envelope before failing closed.
const MAX_ENVELOPE_DIR_SCAN: usize = 16;
/// Maximum JSON bytes permitted for `pathinfo.json` inside `mantle/outputs/<40-hex>/`.
const MAX_OUTPUT_PATHINFO_BYTES: usize = 256 * 1024;
/// Schema tag for recipe-indexed `.npkg` thin per-ISA slice manifests (`mantle/npkg-slices/<recipe_blake3>.json`).
pub const MANTLE_NPKG_SLICE_MANIFEST_SCHEMA: &str = "noble-mantle-npkg-slices/v1";
/// Domain separator for `MantleNpkgSliceManifest::manifest_blake3`.
const MANTLE_NPKG_SLICE_MANIFEST_DOMAIN: &str = "noble-mantle-npkg-slices-digest/v1";
/// Hard bound on serialized `MantleNpkgSliceManifest` JSON bytes (64 KiB).
const MAX_NPKG_SLICE_MANIFEST_BYTES: usize = 64 * 1024;

/// Configuration for opening a [`MantleFsStore`] backed by `Snix` or `Casita`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MantleStoreConfig {
    pub state_dir: PathBuf,
    pub backend: MantleStoreBackend,
    pub logical_prefix: String,
    pub trust_policy_id: String,
    pub owner_scope: String,
}

/// Deterministic deduplication receipt returned by [`MantleFsStore::put_chunked_blob_verified`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MantleChunkedPublishReport {
    pub full_blob_blake3: Blake3Hex32,
    pub manifest_root: String,
    pub chunks_total: usize,
    pub chunks_reused: usize,
    pub chunks_written: usize,
    pub logical_bytes: u64,
    pub physical_bytes_written: u64,
}

/// Reproducible artifact cache report returned by [`MantleFsStore::put_recipe_realization`].
///
/// SECURITY BOUNDARY (Noble Never-Regress #1/#3/#16):
/// Strictly a **reproducible artifact cache record** — it NEVER constructs
/// `AdmissionReceipt`, `AdmissionCapability`, or `VerifiedImplSlot`!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MantleRecipeRealizationReport {
    pub recipe_blake3: Blake3Hex32,
    pub recipe_castore_root: String,
    pub output_blake3: Blake3Hex32,
    pub output_castore_root: String,
    pub output_is_chunked: bool,
    pub output_byte_len: u64,
    pub recipe_reused: bool,
    pub output_reused: bool,
}

/// Reproducible `.npkg` container realization summary returned by
/// [`MantleFsStore::put_npkg_recipe_realization`].
///
/// SECURITY BOUNDARY (Noble Never-Regress #1/#3/#16):
/// Strictly a reproducible artifact/slice cache summary — NEVER grants execution
/// admission or constructs `AdmissionReceipt`, `AdmissionCapability`, or `VerifiedImplSlot`!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MantleNpkgRealizationSummary {
    pub recipe_blake3: Blake3Hex32,
    pub npkg_blake3: Blake3Hex32,
    pub provenance_blake3: Blake3Hex32,
    pub slice_isa_profiles: Vec<String>,
    pub has_compact_witness: bool,
    pub total_npkg_bytes: u64,
    pub backend: MantleStoreBackend,
}

/// Thin per-ISA executable slice bundle returned by
/// [`MantleFsStore::fetch_thin_npkg_isa_slice`].
///
/// SECURITY BOUNDARY: Compact witnesses (`noble-npkg-compact-witness/v1`) are strictly
/// transport pointers or replayable proved rewrite traces (`TransportPointerOrTraceOnly`) —
/// NEVER standalone execution admission!
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MantleThinSliceBundle {
    pub recipe_blake3: Blake3Hex32,
    pub isa_profile: String,
    pub slice_blake3: Blake3Hex32,
    pub slice_bytes: Vec<u8>,
    pub compact_witness_bytes: Option<Vec<u8>>,
    pub provenance_blake3: Blake3Hex32,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct MantleNpkgSliceManifestEntry {
    isa_profile: String,
    slice_blake3: String,
    slice_len_bytes: u64,
    castore_root: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct MantleNpkgSliceManifest {
    schema: String,
    recipe_blake3: String,
    npkg_blake3: String,
    provenance_blake3: String,
    total_npkg_bytes: u64,
    backend: MantleStoreBackend,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    casita_signer_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    compact_witness_castore_root: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    compact_witness_blake3: Option<String>,
    slices: Vec<MantleNpkgSliceManifestEntry>,
    manifest_blake3: String,
}

fn hash_len_prefixed_field(h: &mut blake3::Hasher, value: &str) {
    let len = u64::try_from(value.len()).unwrap_or(u64::MAX);
    h.update(&len.to_le_bytes());
    h.update(value.as_bytes());
    h.update(&[0u8]);
}

fn hash_optional_field(h: &mut blake3::Hasher, value: Option<&str>) {
    match value {
        None => {
            h.update(&[0u8]);
        }
        Some(v) => {
            h.update(&[1u8]);
            hash_len_prefixed_field(h, v);
        }
    }
}

impl MantleNpkgSliceManifest {
    fn recompute_manifest_blake3(&self) -> String {
        let Self {
            schema,
            recipe_blake3,
            npkg_blake3,
            provenance_blake3,
            total_npkg_bytes,
            backend,
            casita_signer_name,
            compact_witness_castore_root,
            compact_witness_blake3,
            slices,
            manifest_blake3: _,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(MANTLE_NPKG_SLICE_MANIFEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        hash_len_prefixed_field(&mut h, schema);
        hash_len_prefixed_field(&mut h, recipe_blake3);
        hash_len_prefixed_field(&mut h, npkg_blake3);
        hash_len_prefixed_field(&mut h, provenance_blake3);
        h.update(&total_npkg_bytes.to_le_bytes());
        hash_len_prefixed_field(&mut h, backend.as_str());
        hash_optional_field(&mut h, casita_signer_name.as_deref());
        hash_optional_field(&mut h, compact_witness_castore_root.as_deref());
        hash_optional_field(&mut h, compact_witness_blake3.as_deref());
        let slice_count = u64::try_from(slices.len()).unwrap_or(u64::MAX);
        h.update(&slice_count.to_le_bytes());
        for entry in slices {
            let MantleNpkgSliceManifestEntry {
                isa_profile,
                slice_blake3,
                slice_len_bytes,
                castore_root,
            } = entry;
            hash_len_prefixed_field(&mut h, isa_profile);
            hash_len_prefixed_field(&mut h, slice_blake3);
            h.update(&slice_len_bytes.to_le_bytes());
            hash_len_prefixed_field(&mut h, castore_root);
        }
        h.finalize().to_hex().to_string()
    }

    fn validate(&self) -> Result<(), MantleError> {
        let Self {
            schema,
            recipe_blake3,
            npkg_blake3,
            provenance_blake3,
            total_npkg_bytes,
            backend: _,
            casita_signer_name,
            compact_witness_castore_root,
            compact_witness_blake3,
            slices,
            manifest_blake3,
        } = self;

        if schema != MANTLE_NPKG_SLICE_MANIFEST_SCHEMA {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "npkg slice manifest schema `{schema}` != `{MANTLE_NPKG_SLICE_MANIFEST_SCHEMA}`"
            )));
        }
        let _ = Blake3Hex32::parse_hex(recipe_blake3).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid manifest recipe_blake3: {err}"))
        })?;
        let _ = Blake3Hex32::parse_hex(npkg_blake3).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid manifest npkg_blake3: {err}"))
        })?;
        let _ = Blake3Hex32::parse_hex(provenance_blake3).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid manifest provenance_blake3: {err}"))
        })?;
        if *total_npkg_bytes == 0 {
            return Err(MantleError::CasitaEnvelopeInvalid(
                "npkg slice manifest total_npkg_bytes must be > 0".to_string(),
            ));
        }
        if let Some(signer) = casita_signer_name {
            if signer.is_empty() {
                return Err(MantleError::CasitaEnvelopeInvalid(
                    "npkg slice manifest casita_signer_name must be non-empty".to_string(),
                ));
            }
        }
        match (compact_witness_castore_root, compact_witness_blake3) {
            (Some(root), Some(digest)) => {
                let _ = parse_mantle_castore_root_name(root)?;
                let _ = Blake3Hex32::parse_hex(digest).map_err(|err| {
                    MantleError::CasitaEnvelopeInvalid(format!(
                        "invalid manifest compact_witness_blake3: {err}"
                    ))
                })?;
            }
            (None, None) => {}
            _ => {
                return Err(MantleError::CasitaEnvelopeInvalid(
                    "npkg slice manifest compact_witness_castore_root/blake3 mismatch".to_string(),
                ));
            }
        }
        if slices.is_empty() || slices.len() > NPKG_MAX_ISA_SLICES {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "npkg slice manifest slice count {} must be in 1..={NPKG_MAX_ISA_SLICES}",
                slices.len()
            )));
        }
        let mut seen_isa: BTreeSet<&str> = BTreeSet::new();
        for entry in slices {
            let MantleNpkgSliceManifestEntry {
                isa_profile,
                slice_blake3,
                slice_len_bytes,
                castore_root,
            } = entry;
            if isa_profile.is_empty() || !seen_isa.insert(isa_profile.as_str()) {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "npkg slice manifest invalid or duplicate isa_profile `{isa_profile}`"
                )));
            }
            let _ = Blake3Hex32::parse_hex(slice_blake3).map_err(|err| {
                MantleError::CasitaEnvelopeInvalid(format!(
                    "invalid manifest slice_blake3 for `{isa_profile}`: {err}"
                ))
            })?;
            if *slice_len_bytes == 0 {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "manifest slice_len_bytes for `{isa_profile}` must be > 0"
                )));
            }
            let _ = parse_mantle_castore_root_name(castore_root)?;
        }
        let _ = Blake3Hex32::parse_hex(manifest_blake3).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid manifest_blake3: {err}"))
        })?;
        let computed = self.recompute_manifest_blake3();
        if computed != *manifest_blake3 {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "npkg slice manifest_blake3 mismatch: declared `{manifest_blake3}`, recomputed `{computed}`"
            )));
        }
        Ok(())
    }

    fn to_canonical_json_bytes(&self) -> Result<Vec<u8>, MantleError> {
        self.validate()?;
        let bytes = serde_json::to_vec(self).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("serialize npkg slice manifest: {err}"))
        })?;
        if bytes.len() > MAX_NPKG_SLICE_MANIFEST_BYTES {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "npkg slice manifest size {} exceeds max {MAX_NPKG_SLICE_MANIFEST_BYTES}",
                bytes.len()
            )));
        }
        Ok(bytes)
    }

    fn from_json_bytes(raw: &[u8]) -> Result<Self, MantleError> {
        if raw.len() > MAX_NPKG_SLICE_MANIFEST_BYTES {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "npkg slice manifest size {} exceeds max {MAX_NPKG_SLICE_MANIFEST_BYTES}",
                raw.len()
            )));
        }
        reject_duplicate_json_keys(raw)
            .map_err(|err| MantleError::CasitaEnvelopeInvalid(err.to_string()))?;
        let parsed: Self = serde_json::from_slice(raw).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("parse npkg slice manifest: {err}"))
        })?;
        parsed.validate()?;
        Ok(parsed)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ContractIndexPointer {
    contract_id: String,
    castore_root: String,
    entry_blake3: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct BlobIndexPointer {
    payload_blake3: String,
    castore_root: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ChunkedIndexPointer {
    full_blob_blake3: String,
    manifest_root: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct DiscoveryBucketFile {
    bucket_key: String,
    entries: Vec<MantleCastoreIndexEntry>,
}

/// Hardened `std` Mantle filesystem adapter implementing [`SlotStoragePort`],
/// [`MantleDiscoveryPort`], and [`MantleRetentionPort`] across `Snix` and `Casita`.
#[derive(Debug, Clone)]
pub struct MantleFsStore {
    config: MantleStoreConfig,
    state_dir: PathBuf,
    castore_dir: PathBuf,
    outputs_dir: PathBuf,
    npkg_slices_dir: PathBuf,
    retention_dir: PathBuf,
    index_by_key_dir: PathBuf,
    index_contracts_dir: PathBuf,
    index_blobs_dir: PathBuf,
    index_chunked_dir: PathBuf,
    index_active_meta_dir: PathBuf,
    index_recipes_dir: PathBuf,
    slots_dir: PathBuf,
    slot_layout: LinkedLayoutSpec,
    active_slots: BTreeMap<AbiId, VerifiedImplSlot>,
    active_slot_roots: BTreeMap<AbiId, String>,
}

fn validate_owner_scope(owner_scope: &str) -> Result<(), MantleError> {
    if owner_scope.is_empty() || owner_scope.len() > MAX_RETENTION_OWNER_BYTES {
        return Err(MantleError::RetentionInterestInvalid(format!(
            "owner_scope length {} must be in 1..={MAX_RETENTION_OWNER_BYTES}",
            owner_scope.len()
        )));
    }
    if owner_scope
        .bytes()
        .any(|b| b == 0 || b < 0x20 || b == 0x7f)
    {
        return Err(MantleError::RetentionInterestInvalid(
            "owner_scope contains forbidden control characters".to_string(),
        ));
    }
    Ok(())
}

/// Load and strictly validate `<state_dir>/casita-trusted-public-keys` using `symlink_metadata`
/// and `O_NOFOLLOW` bounded reads.
pub fn load_and_validate_casita_trust_policy(
    state_dir: &Path,
) -> Result<MantleTrustPolicy, MantleError> {
    let policy_path = state_dir.join(MANTLE_TRUST_FILE_NAME);
    let meta = match fs::symlink_metadata(&policy_path) {
        Ok(m) => m,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            return Err(MantleError::CasitaTrustPolicyMissing(format!(
                "provision `{MANTLE_TRUST_FILE_NAME}` in `{}` before opening or accessing Casita store",
                state_dir.display()
            )));
        }
        Err(err) => {
            return Err(MantleError::CasitaTrustPolicyInvalid(format!(
                "stat `{}`: {err}",
                policy_path.display()
            )));
        }
    };
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(MantleError::CasitaTrustPolicyInvalid(format!(
            "`{}` must be a regular non-symlink file",
            policy_path.display()
        )));
    }
    if meta.len() > u64::try_from(MANTLE_MAX_TRUST_FILE_BYTES).unwrap_or(65_536) {
        return Err(MantleError::CasitaTrustPolicyInvalid(format!(
            "`{}` size {} exceeds maximum {MANTLE_MAX_TRUST_FILE_BYTES} bytes",
            policy_path.display(),
            meta.len()
        )));
    }
    let bytes = read_regular_file_nofollow(&policy_path, MANTLE_MAX_TRUST_FILE_BYTES).map_err(
        |err| match err {
            ReadRegularFileError::SymlinkAttack(msg) => {
                MantleError::CasitaTrustPolicyInvalid(format!("symlink attack: {msg}"))
            }
            ReadRegularFileError::Other => MantleError::CasitaTrustPolicyInvalid(format!(
                "failed reading regular trust policy file `{}`",
                policy_path.display()
            )),
        },
    )?;
    parse_mantle_trust_policy_bytes(&bytes)
}

fn preflight_state_dir_identity(
    state_dir: &Path,
    backend: MantleStoreBackend,
    logical_prefix: &str,
    trust_policy_id: &str,
) -> Result<MantleIdentityValidationDecision, MantleError> {
    let id_path = state_dir.join(MANTLE_STORE_IDENTITY_FILE_NAME);
    match fs::symlink_metadata(&id_path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.is_file() {
                return Err(MantleError::StoreIdentityMismatch(format!(
                    "`{}` must be a regular non-symlink file",
                    id_path.display()
                )));
            }
            let raw =
                read_regular_file_nofollow(&id_path, MAX_MANTLE_IDENTITY_BYTES).map_err(|err| {
                    match err {
                        ReadRegularFileError::SymlinkAttack(msg) => {
                            MantleError::StoreIdentityMismatch(format!("symlink attack: {msg}"))
                        }
                        ReadRegularFileError::Other => MantleError::StoreIdentityMismatch(format!(
                            "failed reading `{}`",
                            id_path.display()
                        )),
                    }
                })?;
            let observed = MantleStoreIdentityRecord::from_json_bytes(&raw)?;
            return validate_mantle_store_identity(
                Some(&observed),
                backend,
                logical_prefix,
                trust_policy_id,
            );
        }
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
        Err(err) => {
            return Err(MantleError::StoreIdentityMismatch(format!(
                "stat `{}`: {err}",
                id_path.display()
            )));
        }
    }

    // `store-identity.json` is absent: check if `state_dir` exists and is non-dir or has
    // identityless store content before allowing initialization.
    match fs::symlink_metadata(state_dir) {
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.is_dir() {
                return Err(MantleError::StoreIdentityMismatch(format!(
                    "state_dir `{}` exists but is not a non-symlink directory",
                    state_dir.display()
                )));
            }
            let read_dir = fs::read_dir(state_dir).map_err(|err| {
                MantleError::StoreIdentityMismatch(format!(
                    "reading state_dir `{}`: {err}",
                    state_dir.display()
                ))
            })?;
            for entry_res in read_dir {
                let entry = entry_res.map_err(|err| {
                    MantleError::StoreIdentityMismatch(format!(
                        "enumerating state_dir `{}`: {err}",
                        state_dir.display()
                    ))
                })?;
                let name = entry.file_name();
                let allowed_preprovisioned = matches!(
                    name.to_str(),
                    Some(
                        "store-mutation.lock"
                            | "signing-key"
                            | "casita-trusted-public-keys"
                            | "overlay-trusted-public-keys"
                    )
                );
                if !allowed_preprovisioned {
                    return Err(MantleError::StoreBackendMismatchDetail(format!(
                        "state directory `{}` has content (`{}`) but no `{MANTLE_STORE_IDENTITY_FILE_NAME}`",
                        state_dir.display(),
                        name.to_string_lossy()
                    )));
                }
            }
        }
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
        Err(err) => {
            return Err(MantleError::StoreIdentityMismatch(format!(
                "stat state_dir `{}`: {err}",
                state_dir.display()
            )));
        }
    }

    validate_mantle_store_identity(None, backend, logical_prefix, trust_policy_id)
}

fn read_exact_two_entry_envelope(
    root_dir: &Path,
    expected_entries: [&str; 2],
    max_file_bytes: [usize; 2],
    root_label: &str,
) -> Result<(Vec<u8>, Vec<u8>), MantleError> {
    let meta = match fs::symlink_metadata(root_dir) {
        Ok(m) => m,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            return Err(MantleError::CasitaRootMissing(format!(
                "root `{root_label}` does not exist"
            )));
        }
        Err(err) => {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "stat envelope `{root_label}`: {err}"
            )));
        }
    };
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return Err(MantleError::CasitaEnvelopeInvalid(format!(
            "envelope `{root_label}` must be a regular non-symlink directory"
        )));
    }

    let read_dir = fs::read_dir(root_dir).map_err(|err| {
        MantleError::CasitaEnvelopeInvalid(format!("read_dir `{root_label}`: {err}"))
    })?;
    let mut names: Vec<OsString> = Vec::new();
    for entry_res in read_dir {
        if names.len() >= MAX_ENVELOPE_DIR_SCAN {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "envelope `{root_label}` has too many directory entries"
            )));
        }
        let entry = entry_res.map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("readdir entry `{root_label}`: {err}"))
        })?;
        names.push(entry.file_name());
    }
    names.sort();

    let mut expected_sorted = [
        OsString::from(expected_entries[0]),
        OsString::from(expected_entries[1]),
    ];
    expected_sorted.sort();
    if names.as_slice() != expected_sorted.as_slice() {
        return Err(MantleError::CasitaEnvelopeInvalid(format!(
            "envelope `{root_label}` must contain ONLY {:?} (found {:?})",
            expected_entries, names
        )));
    }

    let mut out_pair: [Vec<u8>; 2] = [Vec::new(), Vec::new()];
    for (idx, file_name) in expected_entries.iter().enumerate() {
        let path = root_dir.join(file_name);
        let file_meta = fs::symlink_metadata(&path).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!(
                "stat `{root_label}/{file_name}`: {err}"
            ))
        })?;
        if file_meta.file_type().is_symlink() || !file_meta.is_file() {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "`{root_label}/{file_name}` must be a regular non-symlink file"
            )));
        }
        let bytes = read_regular_file_nofollow(&path, max_file_bytes[idx]).map_err(|err| {
            match err {
                ReadRegularFileError::SymlinkAttack(msg) => MantleError::CasitaEnvelopeInvalid(
                    format!("symlink attack on `{root_label}/{file_name}`: {msg}"),
                ),
                ReadRegularFileError::Other => MantleError::CasitaEnvelopeInvalid(format!(
                    "failed reading regular file `{root_label}/{file_name}` (missing, non-regular, or oversized)"
                )),
            }
        })?;
        out_pair[idx] = bytes;
    }

    let [first, second] = out_pair;
    Ok((first, second))
}

fn stage_and_publish_two_entry_envelope(
    parent_dir: &Path,
    target_dir: &Path,
    entries: [(&str, &[u8]); 2],
    max_file_bytes: [usize; 2],
    root_label: &str,
) -> Result<bool, MantleError> {
    verify_existing_dir_no_symlinks(parent_dir)
        .map_err(|err| MantleError::CasitaEnvelopeInvalid(err.to_string()))?;

    let expected_names = [entries[0].0, entries[1].0];
    if fs::symlink_metadata(target_dir).is_ok() {
        let (existing_a, existing_b) =
            read_exact_two_entry_envelope(target_dir, expected_names, max_file_bytes, root_label)
                .map_err(|err| {
                MantleError::CasitaRootConflict(format!(
                    "existing root `{root_label}` is corrupt or incompatible: {err}"
                ))
            })?;
        if existing_a.as_slice() == entries[0].1 && existing_b.as_slice() == entries[1].1 {
            return Ok(true);
        }
        return Err(MantleError::CasitaRootConflict(format!(
            "root `{root_label}` already exists with differing envelope bytes"
        )));
    }

    let seq = next_atomic_write_seq();
    let tmp_dir = parent_dir.join(format!(".tmp.env.{}.{seq}", std::process::id()));
    fs::create_dir(&tmp_dir).map_err(|err| {
        MantleError::CasitaEnvelopeInvalid(format!(
            "create staging dir `{}`: {err}",
            tmp_dir.display()
        ))
    })?;

    let write_res: Result<(), MantleError> = (|| {
        for (name, bytes) in entries {
            let file_path = tmp_dir.join(name);
            write_new_nofollow_temp_mode(&file_path, bytes, None).map_err(|err| {
                MantleError::CasitaEnvelopeInvalid(format!(
                    "stage `{root_label}/{name}`: {err}"
                ))
            })?;
        }
        Ok(())
    })();
    if let Err(err) = write_res {
        let _ = fs::remove_dir_all(&tmp_dir);
        return Err(err);
    }

    if let Err(rename_err) = fs::rename(&tmp_dir, target_dir) {
        let _ = fs::remove_dir_all(&tmp_dir);
        if fs::symlink_metadata(target_dir).is_ok() {
            let (existing_a, existing_b) = read_exact_two_entry_envelope(
                target_dir,
                expected_names,
                max_file_bytes,
                root_label,
            )
            .map_err(|err| {
                MantleError::CasitaRootConflict(format!(
                    "concurrent root `{root_label}` is corrupt: {err}"
                ))
            })?;
            if existing_a.as_slice() == entries[0].1 && existing_b.as_slice() == entries[1].1 {
                return Ok(true);
            }
            return Err(MantleError::CasitaRootConflict(format!(
                "concurrent root `{root_label}` published with differing bytes"
            )));
        }
        return Err(MantleError::CasitaEnvelopeInvalid(format!(
            "publish envelope `{root_label}`: {rename_err}"
        )));
    }

    Ok(false)
}

impl MantleFsStore {
    /// Open or initialize a hardened Mantle store on disk (`Snix` or `Casita`).
    ///
    /// Preflights `store-identity.json` AND (on `Casita`) `casita-trusted-public-keys` BEFORE
    /// creating any directories or mutating disk state!
    pub fn open(config: MantleStoreConfig) -> Result<Self, StoreError> {
        Self::open_with_slot_layout(config, LinkedLayoutSpec::default_for_offline_slot())
    }

    /// Open or initialize a hardened Mantle store with an explicit [`LinkedLayoutSpec`].
    pub fn open_with_slot_layout(
        config: MantleStoreConfig,
        slot_layout: LinkedLayoutSpec,
    ) -> Result<Self, StoreError> {
        let MantleStoreConfig {
            state_dir: raw_state_dir,
            backend,
            logical_prefix,
            trust_policy_id,
            owner_scope,
        } = config;
        validate_owner_scope(&owner_scope)?;
        let resolved_state_dir = resolve_out_dir_path(&raw_state_dir)?;
        reject_symlink_in_path(&resolved_state_dir, true)?;

        // 1. Preflight `store-identity.json` BEFORE mutating anything on disk.
        let decision = preflight_state_dir_identity(
            &resolved_state_dir,
            backend,
            &logical_prefix,
            &trust_policy_id,
        )?;

        // 2. Under Casita, validate `casita-trusted-public-keys` BEFORE creating directories.
        if backend == MantleStoreBackend::Casita {
            let _ = load_and_validate_casita_trust_policy(&resolved_state_dir)?;
        }

        // 3. Create hardened non-symlink subdirectories.
        let state_dir = ensure_hardened_dir(&resolved_state_dir)?;
        let mantle_dir = ensure_hardened_dir(&state_dir.join("mantle"))?;
        let castore_dir = ensure_hardened_dir(&mantle_dir.join("castore"))?;
        let outputs_dir = ensure_hardened_dir(&mantle_dir.join("outputs"))?;
        let npkg_slices_dir = ensure_hardened_dir(&mantle_dir.join("npkg-slices"))?;
        let retention_dir = ensure_hardened_dir(&state_dir.join(MANTLE_RETENTION_INTERESTS_DIR))?;
        let index_dir = ensure_hardened_dir(&state_dir.join("noble-index"))?;
        let index_by_key_dir = ensure_hardened_dir(&index_dir.join("by-key"))?;
        let index_contracts_dir = ensure_hardened_dir(&index_dir.join("contracts"))?;
        let index_blobs_dir = ensure_hardened_dir(&index_dir.join("blobs"))?;
        let index_chunked_dir = ensure_hardened_dir(&index_dir.join("chunked"))?;
        let index_active_meta_dir = ensure_hardened_dir(&index_dir.join("active-meta"))?;
        let index_recipes_dir = ensure_hardened_dir(&index_dir.join("recipes"))?;
        let slots_dir = ensure_hardened_dir(&index_dir.join("slots"))?;

        // 4. Initialize `store-identity.json` (v2) with no-clobber (`create_new`) ONLY when absent.
        //    If a concurrent writer raced us (`AlreadyExists`), re-preflight fail-closed (matching
        //    Mantle `overlay.rs:377`).
        if decision == MantleIdentityValidationDecision::BindNew {
            let record =
                MantleStoreIdentityRecord::new_v2(backend, &logical_prefix, &trust_policy_id)?;
            let bytes = record.to_json_bytes()?;
            let id_path = state_dir.join(MANTLE_STORE_IDENTITY_FILE_NAME);
            reject_symlink_dest(&id_path)?;
            let tmp_path = state_dir.join(format!(
                ".store-identity.tmp.{}.{}",
                std::process::id(),
                next_atomic_write_seq()
            ));
            write_new_nofollow_temp_mode(&tmp_path, &bytes, Some(0o600))
                .map_err(StoreError::Storage)?;
            match fs::hard_link(&tmp_path, &id_path) {
                Ok(()) => {
                    let _ = fs::remove_file(&tmp_path);
                }
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => {
                    let _ = fs::remove_file(&tmp_path);
                    let _ = preflight_state_dir_identity(
                        &state_dir,
                        backend,
                        &logical_prefix,
                        &trust_policy_id,
                    )?;
                }
                Err(err) => {
                    let _ = fs::remove_file(&tmp_path);
                    return Err(StoreError::Storage(format!(
                        "publishing `{}`: {err}",
                        id_path.display()
                    )));
                }
            }
        }

        Ok(Self {
            config: MantleStoreConfig {
                state_dir: state_dir.clone(),
                backend,
                logical_prefix,
                trust_policy_id,
                owner_scope,
            },
            state_dir,
            castore_dir,
            outputs_dir,
            npkg_slices_dir,
            retention_dir,
            index_by_key_dir,
            index_contracts_dir,
            index_blobs_dir,
            index_chunked_dir,
            index_active_meta_dir,
            index_recipes_dir,
            slots_dir,
            slot_layout,
            active_slots: BTreeMap::new(),
            active_slot_roots: BTreeMap::new(),
        })
    }

    #[must_use]
    pub fn config(&self) -> &MantleStoreConfig {
        &self.config
    }

    #[must_use]
    pub fn backend(&self) -> MantleStoreBackend {
        self.config.backend
    }

    #[must_use]
    pub fn state_dir(&self) -> &Path {
        &self.state_dir
    }

    #[must_use]
    pub fn castore_dir(&self) -> &Path {
        &self.castore_dir
    }

    #[must_use]
    pub fn outputs_dir(&self) -> &Path {
        &self.outputs_dir
    }

    #[must_use]
    pub fn npkg_slices_dir(&self) -> &Path {
        &self.npkg_slices_dir
    }

    #[must_use]
    pub fn retention_dir(&self) -> &Path {
        &self.retention_dir
    }

    #[must_use]
    pub fn slots_dir(&self) -> &Path {
        &self.slots_dir
    }

    #[must_use]
    pub fn active_meta_dir(&self) -> &Path {
        &self.index_active_meta_dir
    }

    #[must_use]
    pub fn recipes_dir(&self) -> &Path {
        &self.index_recipes_dir
    }

    /// Construct a read-only output lookup capability view.
    #[must_use]
    pub const fn output_lookup(&self) -> MantleOutputLookup<'_, Self> {
        MantleOutputLookup::new(self)
    }

    /// Construct an untrusted O(1) candidate discovery capability view.
    #[must_use]
    pub const fn discovery_view(&self) -> MantleDiscoveryView<'_, Self> {
        MantleDiscoveryView::new(self)
    }

    /// Construct a consumer-owned root/slot publication and retention-interest registry view.
    #[must_use]
    pub fn root_registry(&mut self) -> MantleRootRegistry<'_, Self> {
        MantleRootRegistry::new(self)
    }

    /// Re-read and re-validate `casita-trusted-public-keys` on EVERY read and publish under `Casita`.
    pub fn revalidate_casita_trust_policy(&self) -> Result<Option<MantleTrustPolicy>, MantleError> {
        match self.config.backend {
            MantleStoreBackend::Snix => Ok(None),
            MantleStoreBackend::Casita => {
                let policy = load_and_validate_casita_trust_policy(&self.state_dir)?;
                Ok(Some(policy))
            }
        }
    }

    /// Publish an exact 2-entry castore envelope at `mantle/castore/<64-hex>/{content, node.postcard}`.
    ///
    /// Returns `(root_name, root_digest, was_reused)`. Fails closed with `casita-root-conflict`
    /// if the target root already exists with differing bytes.
    pub fn publish_castore_envelope(
        &self,
        node: &MantleCastoreNode,
        content: &[u8],
    ) -> Result<(String, Blake3Hex32, bool), StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        let content_len = u64::try_from(content.len()).map_err(|_| {
            MantleError::CasitaEnvelopeInvalid("content length exceeds u64".to_string())
        })?;
        if content.len() > MAX_BUNDLE_BYTES {
            return Err(StoreError::BlobTooLarge {
                actual: content.len(),
                max: MAX_BUNDLE_BYTES,
            });
        }
        if content_len != node.size {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "node.size ({}) disagrees with content length ({content_len})",
                node.size
            ))
            .into());
        }
        let actual_payload = Blake3Hex32::of_bytes(content);
        if actual_payload != node.payload_blake3 {
            return Err(StoreError::BlobDigestMismatch {
                expected: node.payload_blake3.clone(),
                actual: actual_payload,
            });
        }

        let node_bytes = node.encode_canonical_bytes();
        let (root_name, root_digest) = mantle_castore_root_name(&node_bytes);
        let target_dir = self.castore_dir.join(root_digest.to_hex());

        let reused = stage_and_publish_two_entry_envelope(
            &self.castore_dir,
            &target_dir,
            [("content", content), ("node.postcard", &node_bytes)],
            [MAX_BUNDLE_BYTES, MAX_CASTORE_NODE_BYTES],
            &root_name,
        )?;
        Ok((root_name, root_digest, reused))
    }

    /// Read and fully verify an exact 2-entry castore envelope (`content` + `node.postcard`).
    ///
    /// Checks exact 2 regular non-symlink entries, recomputes `BLAKE3(node.postcard)` against the
    /// root digest, decodes `MantleCastoreNode`, and recomputes `BLAKE3(content) == node.payload_blake3`.
    pub fn read_castore_envelope(
        &self,
        root_digest: &Blake3Hex32,
    ) -> Result<(MantleCastoreNode, Vec<u8>), StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        self.read_castore_envelope_verified_inner(root_digest)
            .map_err(StoreError::from)
    }

    /// Read and verify a castore envelope by its full `mantle/castore/<64-hex>` root name.
    pub fn read_castore_envelope_by_name(
        &self,
        root_name: &str,
    ) -> Result<(MantleCastoreNode, Vec<u8>), StoreError> {
        let digest = parse_mantle_castore_root_name(root_name)?;
        self.read_castore_envelope(&digest)
    }

    fn read_castore_envelope_verified_inner(
        &self,
        root_digest: &Blake3Hex32,
    ) -> Result<(MantleCastoreNode, Vec<u8>), MantleError> {
        verify_existing_dir_no_symlinks(&self.castore_dir)
            .map_err(|err| MantleError::CasitaEnvelopeInvalid(err.to_string()))?;
        let root_name = format!("{MANTLE_CASTORE_ROOT_PREFIX}{}", root_digest.to_hex());
        let target_dir = self.castore_dir.join(root_digest.to_hex());
        let (content, node_bytes) = read_exact_two_entry_envelope(
            &target_dir,
            ["content", "node.postcard"],
            [MAX_BUNDLE_BYTES, MAX_CASTORE_NODE_BYTES],
            &root_name,
        )?;

        let (_, actual_root_digest) = mantle_castore_root_name(&node_bytes);
        if &actual_root_digest != root_digest {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "castore root `{root_name}` node.postcard BLAKE3 mismatch: actual {}",
                actual_root_digest.to_hex()
            )));
        }
        let node = MantleCastoreNode::decode_canonical_bytes(&node_bytes)?;
        let content_len = u64::try_from(content.len()).map_err(|_| {
            MantleError::CasitaEnvelopeInvalid("content length exceeds u64".to_string())
        })?;
        if content_len != node.size {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "castore root `{root_name}` content size {content_len} disagrees with node.size {}",
                node.size
            )));
        }
        let actual_payload = Blake3Hex32::of_bytes(&content);
        if actual_payload != node.payload_blake3 {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "castore root `{root_name}` content BLAKE3 mismatch: expected {}, actual {}",
                node.payload_blake3.to_hex(),
                actual_payload.to_hex()
            )));
        }
        Ok((node, content))
    }

    /// Publish an exact 2-entry output envelope at `mantle/outputs/<40-hex>/{content, pathinfo.json}`.
    ///
    /// Under `Casita`, `signer_name` MUST be `Some(name)` authorized by `casita-trusted-public-keys`
    /// (`None` fails closed with `casita-trust-unsigned-unsupported: ...`; unknown signer fails
    /// closed with `casita-signer-untrusted: ...`).
    pub fn publish_output_envelope(
        &self,
        digest20: &[u8; 20],
        content: &[u8],
        pathinfo_json: &[u8],
        signer_name: Option<&str>,
    ) -> Result<String, StoreError> {
        let trust_policy = self.revalidate_casita_trust_policy()?;
        if let Some(policy) = trust_policy {
            let Some(signer) = signer_name else {
                self.config.backend.require_unsigned_admission()?;
                return Err(MantleError::CasitaTrustUnsignedUnsupported(
                    "unsigned output admission is forbidden under Casita".to_string(),
                )
                .into());
            };
            let _ = policy.require_trusted_signer_name(signer)?;
        }

        if content.len() > MAX_BUNDLE_BYTES {
            return Err(StoreError::BlobTooLarge {
                actual: content.len(),
                max: MAX_BUNDLE_BYTES,
            });
        }
        if pathinfo_json.len() > MAX_OUTPUT_PATHINFO_BYTES {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "pathinfo.json size {} exceeds maximum {MAX_OUTPUT_PATHINFO_BYTES}",
                pathinfo_json.len()
            ))
            .into());
        }
        let parsed_pathinfo =
            MantleOutputPathInfo::parse_and_verify(pathinfo_json, digest20, content)?;
        if parsed_pathinfo.signer_name.as_deref() != signer_name {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "pathinfo.json signer_name {:?} does not match publish signer {:?}",
                parsed_pathinfo.signer_name, signer_name
            ))
            .into());
        }

        let root_name = mantle_output_root_name(digest20);
        let hex40 = crate::core::encode_hex_lower(digest20);
        let target_dir = self.outputs_dir.join(hex40);
        let _reused = stage_and_publish_two_entry_envelope(
            &self.outputs_dir,
            &target_dir,
            [("content", content), ("pathinfo.json", pathinfo_json)],
            [MAX_BUNDLE_BYTES, MAX_OUTPUT_PATHINFO_BYTES],
            &root_name,
        )?;
        Ok(root_name)
    }

    /// Read and cryptographically BLAKE3-verify an exact 2-entry output envelope
    /// (`mantle/outputs/<40-hex>/{content, pathinfo.json}`), binding `digest20_hex`,
    /// `content_size`, `content_blake3 == BLAKE3(content)`, and (under `Casita`) live
    /// `signer_name` authorization against `casita-trusted-public-keys`.
    pub fn read_output_envelope(
        &self,
        digest20: &[u8; 20],
    ) -> Result<(Vec<u8>, Vec<u8>), StoreError> {
        let trust_policy = self.revalidate_casita_trust_policy()?;
        verify_existing_dir_no_symlinks(&self.outputs_dir)
            .map_err(|err| MantleError::CasitaEnvelopeInvalid(err.to_string()))?;
        let root_name = mantle_output_root_name(digest20);
        let hex40 = crate::core::encode_hex_lower(digest20);
        let target_dir = self.outputs_dir.join(hex40);
        let (content, pathinfo_bytes) = read_exact_two_entry_envelope(
            &target_dir,
            ["content", "pathinfo.json"],
            [MAX_BUNDLE_BYTES, MAX_OUTPUT_PATHINFO_BYTES],
            &root_name,
        )?;
        let parsed = MantleOutputPathInfo::parse_and_verify(&pathinfo_bytes, digest20, &content)?;
        if let Some(policy) = trust_policy {
            let Some(signer) = parsed.signer_name.as_deref() else {
                return Err(MantleError::CasitaTrustUnsignedUnsupported(format!(
                    "{root_name} pathinfo.json is missing required signer_name under Casita"
                ))
                .into());
            };
            let _ = policy.require_trusted_signer_name(signer)?;
        }
        Ok((content, pathinfo_bytes))
    }

    /// Store a newline-aligned chunked blob (e.g. Option B `leanexport` NDJSON proof) in castore
    /// using the default 64 KiB chunk target, deduplicating identical chunks across kernels.
    pub fn put_chunked_blob_verified(
        &mut self,
        expected_digest: &Blake3Hex32,
        bytes: &[u8],
        kind: MantlePayloadKind,
    ) -> Result<MantleChunkedPublishReport, StoreError> {
        self.put_chunked_blob_verified_with_target(
            expected_digest,
            bytes,
            kind,
            DEFAULT_CASTORE_CHUNK_BYTES,
        )
    }

    /// Store a bundle/witness payload as a chunked castore blob verified by its raw `BLAKE3(bytes)`
    /// AND index its manifest under the domain-separated `bundle_hash` (`ImplBundle::bundle_blake3`)
    /// so `commit_slot_atomic` automatically pins the manifest and every chunk root into
    /// `retention-interests/<abi_id>.json`.
    pub fn put_chunked_bundle_payload(
        &mut self,
        bundle_hash: &BundleHash,
        payload_bytes: &[u8],
        kind: MantlePayloadKind,
    ) -> Result<MantleChunkedPublishReport, StoreError> {
        let raw_digest = Blake3Hex32::of_bytes(payload_bytes);
        let report = self.put_chunked_blob_verified(&raw_digest, payload_bytes, kind)?;
        let ptr = ChunkedIndexPointer {
            full_blob_blake3: raw_digest.to_hex(),
            manifest_root: report.manifest_root.clone(),
        };
        let ptr_bytes = serde_json::to_vec(&ptr).map_err(|err| {
            MantleError::ChunkingInvalid(format!("serialize bundle chunk ptr: {err}"))
        })?;
        let ptr_path = self
            .index_chunked_dir
            .join(format!("bundle-{}.json", bundle_hash.as_digest().to_hex()));
        write_file_atomic_nofollow(&ptr_path, &ptr_bytes)?;
        Ok(report)
    }

    /// Store a newline-aligned chunked blob with an explicit chunk target size.
    pub fn put_chunked_blob_verified_with_target(
        &mut self,
        expected_digest: &Blake3Hex32,
        bytes: &[u8],
        kind: MantlePayloadKind,
        chunk_target_bytes: usize,
    ) -> Result<MantleChunkedPublishReport, StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        let actual = Blake3Hex32::of_bytes(bytes);
        if &actual != expected_digest {
            return Err(StoreError::BlobDigestMismatch {
                expected: expected_digest.clone(),
                actual,
            });
        }

        let (manifest, chunk_payloads) =
            split_into_castore_chunks_with_kind(bytes, chunk_target_bytes, kind)?;
        let manifest_bytes = manifest.to_canonical_json_bytes()?;
        let manifest_len = u64::try_from(manifest_bytes.len()).map_err(|_| {
            MantleError::ChunkingInvalid("manifest byte length exceeds u64".to_string())
        })?;
        let manifest_node = MantleCastoreNode {
            payload_blake3: Blake3Hex32::of_bytes(&manifest_bytes),
            size: manifest_len,
            executable: false,
            kind: MantlePayloadKind::ProofManifest,
        };
        let (manifest_root, manifest_root_digest) = manifest_node.castore_root_name();

        // Plan all root changes through CasitaBatchPlanner to enforce conflict freedom and bounds.
        let mut planned_changes: Vec<MantleRootChange> =
            Vec::with_capacity(manifest.chunks.len().saturating_add(1));
        for entry in &manifest.chunks {
            let chunk_root_digest = parse_mantle_castore_root_name(&entry.castore_root)?;
            planned_changes.push(MantleRootChange {
                root_name: entry.castore_root.clone(),
                target_digest: chunk_root_digest,
            });
        }
        planned_changes.push(MantleRootChange {
            root_name: manifest_root.clone(),
            target_digest: manifest_root_digest,
        });
        let _batches = plan_casita_publication_batches(self.config.backend, &planned_changes)?;

        let mut chunks_reused = 0usize;
        let mut chunks_written = 0usize;
        let mut physical_bytes_written = 0u64;

        for (entry, (chunk_digest, chunk_bytes)) in
            manifest.chunks.iter().zip(chunk_payloads.iter())
        {
            let node = MantleCastoreNode {
                payload_blake3: chunk_digest.clone(),
                size: entry.byte_len,
                executable: false,
                kind: entry.kind,
            };
            let (_, _, reused) = self.publish_castore_envelope(&node, chunk_bytes)?;
            if reused {
                chunks_reused = chunks_reused.saturating_add(1);
            } else {
                chunks_written = chunks_written.saturating_add(1);
                physical_bytes_written = physical_bytes_written
                    .checked_add(entry.byte_len)
                    .ok_or_else(|| {
                        MantleError::ChunkingInvalid("physical_bytes_written overflow".to_string())
                    })?;
            }
        }

        let (_, _, manifest_reused) =
            self.publish_castore_envelope(&manifest_node, &manifest_bytes)?;
        if !manifest_reused {
            physical_bytes_written = physical_bytes_written
                .checked_add(manifest_len)
                .ok_or_else(|| {
                    MantleError::ChunkingInvalid("physical_bytes_written overflow".to_string())
                })?;
        }

        let ptr = ChunkedIndexPointer {
            full_blob_blake3: expected_digest.to_hex(),
            manifest_root: manifest_root.clone(),
        };
        let ptr_bytes = serde_json::to_vec(&ptr)
            .map_err(|err| MantleError::ChunkingInvalid(format!("serialize chunk ptr: {err}")))?;
        let ptr_path = self
            .index_chunked_dir
            .join(format!("{}.json", expected_digest.to_hex()));
        write_file_atomic_nofollow(&ptr_path, &ptr_bytes)?;

        Ok(MantleChunkedPublishReport {
            full_blob_blake3: expected_digest.clone(),
            manifest_root,
            chunks_total: manifest.chunks.len(),
            chunks_reused,
            chunks_written,
            logical_bytes: manifest.total_bytes,
            physical_bytes_written,
        })
    }

    /// Reconstruct a chunked blob from castore, verifying the manifest envelope, every chunk
    /// envelope, every chunk BLAKE3 digest, AND the full reassembled blob's BLAKE3 digest.
    pub fn get_chunked_blob(
        &self,
        expected_digest: &Blake3Hex32,
    ) -> Result<Option<Vec<u8>>, StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        let ptr_path = self
            .index_chunked_dir
            .join(format!("{}.json", expected_digest.to_hex()));
        let Some(ptr) = read_optional_index_json::<ChunkedIndexPointer>(&ptr_path)? else {
            return Ok(None);
        };
        if ptr.full_blob_blake3 != expected_digest.to_hex() {
            return Err(MantleError::ChunkingInvalid(format!(
                "chunked index pointer mismatch for {}",
                expected_digest.to_hex()
            ))
            .into());
        }
        let (manifest_node, manifest_bytes) =
            self.read_castore_envelope_by_name(&ptr.manifest_root)?;
        if manifest_node.kind != MantlePayloadKind::ProofManifest {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "manifest root `{}` has unexpected kind {:?}",
                ptr.manifest_root, manifest_node.kind
            ))
            .into());
        }
        let manifest = MantleChunkedBlobManifest::from_json_bytes(&manifest_bytes)?;
        if manifest.full_blob_blake3 != expected_digest.to_hex() {
            return Err(MantleError::ChunkingInvalid(format!(
                "manifest full_blob_blake3 `{}` disagrees with requested {}",
                manifest.full_blob_blake3,
                expected_digest.to_hex()
            ))
            .into());
        }

        let mut chunks: Vec<Vec<u8>> = Vec::with_capacity(manifest.chunks.len());
        for entry in &manifest.chunks {
            let (node, chunk_bytes) = self.read_castore_envelope_by_name(&entry.castore_root)?;
            if node.kind != entry.kind || node.size != entry.byte_len {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "chunk envelope `{}` metadata disagrees with manifest entry",
                    entry.castore_root
                ))
                .into());
            }
            chunks.push(chunk_bytes);
        }

        let full = reassemble_castore_chunks(&manifest, &chunks)?;
        Ok(Some(full))
    }

    /// Persist a content-addressed [`NobleRecipeV1`] and its materialized `output_bytes` in
    /// `mantle/castore/<64-hex>/{content, node.postcard}`, indexed under
    /// `noble-index/recipes/<recipe_blake3>.json`.
    ///
    /// - Re-validates `casita-trusted-public-keys` under `Casita`.
    /// - Recomputes and verifies `recipe.recompute_recipe_blake3() == recipe.recipe_blake3`
    ///   AND `BLAKE3(output_bytes) == recipe.expected_output_blake3` fail-closed.
    /// - Automatically chunks outputs `> 64 KiB` (`DEFAULT_CASTORE_CHUNK_BYTES`) into newline-aligned
    ///   castore chunks; stores outputs `<= 64 KiB` as a single castore envelope.
    /// - **CRITICAL TCB RULE:** Strictly a **reproducible artifact cache** — NEVER constructs
    ///   `AdmissionReceipt`, `AdmissionCapability`, or `VerifiedImplSlot`!
    pub fn put_recipe_realization(
        &mut self,
        recipe: &NobleRecipeV1,
        output_bytes: &[u8],
    ) -> Result<MantleRecipeRealizationReport, StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        verify_existing_dir_no_symlinks(&self.index_recipes_dir)?;

        recipe.validate().map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid NobleRecipeV1: {err}"))
        })?;
        let recipe_blake3 = Blake3Hex32::parse_hex(&recipe.recipe_blake3).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid recipe_blake3: {err}"))
        })?;
        let expected_output_blake3 = Blake3Hex32::parse_hex(&recipe.expected_output_blake3)
            .map_err(|err| {
                MantleError::CasitaEnvelopeInvalid(format!(
                    "invalid recipe expected_output_blake3: {err}"
                ))
            })?;

        if output_bytes.len() > MAX_BUNDLE_BYTES {
            return Err(StoreError::BlobTooLarge {
                actual: output_bytes.len(),
                max: MAX_BUNDLE_BYTES,
            });
        }
        let actual_output_blake3 = Blake3Hex32::of_bytes(output_bytes);
        if actual_output_blake3 != expected_output_blake3 {
            return Err(StoreError::BlobDigestMismatch {
                expected: expected_output_blake3,
                actual: actual_output_blake3,
            });
        }
        let output_byte_len = u64::try_from(output_bytes.len()).map_err(|_| {
            MantleError::CasitaEnvelopeInvalid("recipe output length exceeds u64".to_string())
        })?;

        // 1. Store canonical recipe JSON in `mantle/castore/<64-hex>/{content, node.postcard}`.
        let recipe_json = recipe.to_canonical_json();
        let recipe_bytes = recipe_json.as_bytes();
        let recipe_len = u64::try_from(recipe_bytes.len()).map_err(|_| {
            MantleError::CasitaEnvelopeInvalid("recipe JSON length exceeds u64".to_string())
        })?;
        let recipe_node = MantleCastoreNode {
            payload_blake3: Blake3Hex32::of_bytes(recipe_bytes),
            size: recipe_len,
            executable: false,
            kind: MantlePayloadKind::RecipeManifest,
        };
        let (recipe_castore_root, _, recipe_reused) =
            self.publish_castore_envelope(&recipe_node, recipe_bytes)?;

        // 2. Store materialized output bytes in castore (chunked if > 64 KiB, single envelope otherwise).
        let (output_castore_root, output_is_chunked, output_reused) =
            if output_bytes.len() > DEFAULT_CASTORE_CHUNK_BYTES {
                let report = self.put_chunked_blob_verified(
                    &expected_output_blake3,
                    output_bytes,
                    MantlePayloadKind::RecipeRealization,
                )?;
                (report.manifest_root, true, report.chunks_written == 0)
            } else {
                let output_node = MantleCastoreNode {
                    payload_blake3: expected_output_blake3.clone(),
                    size: output_byte_len,
                    executable: false,
                    kind: MantlePayloadKind::RecipeRealization,
                };
                let (out_root, _, reused) =
                    self.publish_castore_envelope(&output_node, output_bytes)?;
                (out_root, false, reused)
            };

        // 3. Persist recipe index pointer under `noble-index/recipes/<recipe_blake3>.json`.
        let pointer = MantleRecipeCachePointer {
            schema: MANTLE_RECIPE_CACHE_POINTER_SCHEMA.to_string(),
            recipe_blake3: recipe_blake3.to_hex(),
            recipe_castore_root: recipe_castore_root.clone(),
            expected_output_blake3: expected_output_blake3.to_hex(),
            output_castore_root: output_castore_root.clone(),
            output_is_chunked,
            output_byte_len,
        };
        let ptr_bytes = pointer.to_canonical_json_bytes()?;
        let ptr_path = self
            .index_recipes_dir
            .join(format!("{}.json", recipe_blake3.to_hex()));

        if fs::symlink_metadata(&ptr_path).is_ok() {
            let existing = read_recipe_cache_pointer(&ptr_path)?;
            if existing != pointer {
                return Err(MantleError::CasitaRootConflict(format!(
                    "recipe index pointer for `{}` already exists with differing metadata",
                    recipe_blake3.to_hex()
                ))
                .into());
            }
        } else {
            reject_symlink_dest(&ptr_path)?;
            write_file_atomic_nofollow(&ptr_path, &ptr_bytes)?;
        }

        Ok(MantleRecipeRealizationReport {
            recipe_blake3,
            recipe_castore_root,
            output_blake3: expected_output_blake3,
            output_castore_root,
            output_is_chunked,
            output_byte_len,
            recipe_reused,
            output_reused,
        })
    }

    /// Retrieve and cryptographically re-verify a cached [`NobleRecipeV1`] and its materialized
    /// output bytes indexed by `recipe_blake3`.
    ///
    /// - Re-validates `casita-trusted-public-keys` under `Casita`.
    /// - Re-verifies the recipe index pointer, the recipe castore envelope (including
    ///   `recompute_recipe_blake3() == recipe_blake3`), AND the output castore envelope(s)
    ///   (`BLAKE3(output) == recipe.expected_output_blake3`), failing closed with
    ///   `casita-envelope-invalid` on any 1-bit on-disk tamper!
    pub fn get_recipe_realization(
        &self,
        recipe_blake3: &Blake3Hex32,
    ) -> Result<Option<(NobleRecipeV1, Vec<u8>)>, StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        verify_existing_dir_no_symlinks(&self.index_recipes_dir)?;

        let ptr_path = self
            .index_recipes_dir
            .join(format!("{}.json", recipe_blake3.to_hex()));
        let ptr = match fs::symlink_metadata(&ptr_path) {
            Ok(_) => read_recipe_cache_pointer(&ptr_path)?,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(err) => {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "stat recipe cache pointer `{}`: {err}",
                    ptr_path.display()
                ))
                .into());
            }
        };

        if ptr.recipe_blake3 != recipe_blake3.to_hex() {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "recipe cache pointer recipe_blake3 `{}` disagrees with lookup `{}`",
                ptr.recipe_blake3,
                recipe_blake3.to_hex()
            ))
            .into());
        }

        // 1. Re-verify recipe castore envelope and recompute `recipe_blake3`.
        let (recipe_node, recipe_bytes) =
            self.read_castore_envelope_by_name(&ptr.recipe_castore_root)?;
        if recipe_node.kind != MantlePayloadKind::RecipeManifest {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "recipe castore root `{}` has unexpected kind {:?}",
                ptr.recipe_castore_root, recipe_node.kind
            ))
            .into());
        }
        let recipe = NobleRecipeV1::from_json_bytes(&recipe_bytes).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!(
                "cached NobleRecipeV1 failed strict verification: {err}"
            ))
        })?;
        if recipe.recipe_blake3 != recipe_blake3.to_hex() {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "cached recipe digest `{}` disagrees with requested `{}`",
                recipe.recipe_blake3,
                recipe_blake3.to_hex()
            ))
            .into());
        }
        if recipe.expected_output_blake3 != ptr.expected_output_blake3 {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "cached recipe expected_output_blake3 `{}` disagrees with pointer `{}`",
                recipe.expected_output_blake3, ptr.expected_output_blake3
            ))
            .into());
        }

        // 2. Re-verify materialized output castore envelope(s) on disk.
        let output_bytes = if ptr.output_is_chunked {
            let (manifest_node, manifest_bytes) =
                self.read_castore_envelope_by_name(&ptr.output_castore_root)?;
            if manifest_node.kind != MantlePayloadKind::ProofManifest {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "chunked recipe output root `{}` has unexpected kind {:?}",
                    ptr.output_castore_root, manifest_node.kind
                ))
                .into());
            }
            let manifest = MantleChunkedBlobManifest::from_json_bytes(&manifest_bytes).map_err(
                |err| {
                    MantleError::CasitaEnvelopeInvalid(format!(
                        "chunked recipe output manifest invalid: {err}"
                    ))
                },
            )?;
            if manifest.full_blob_blake3 != recipe.expected_output_blake3 {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "chunked recipe output manifest full_blob_blake3 `{}` disagrees with recipe expected_output_blake3 `{}`",
                    manifest.full_blob_blake3, recipe.expected_output_blake3
                ))
                .into());
            }
            let mut chunks: Vec<Vec<u8>> = Vec::with_capacity(manifest.chunks.len());
            for entry in &manifest.chunks {
                let (chunk_node, chunk_bytes) =
                    self.read_castore_envelope_by_name(&entry.castore_root)?;
                if chunk_node.kind != MantlePayloadKind::RecipeRealization
                    || chunk_node.size != entry.byte_len
                {
                    return Err(MantleError::CasitaEnvelopeInvalid(format!(
                        "recipe output chunk envelope `{}` metadata disagrees with manifest",
                        entry.castore_root
                    ))
                    .into());
                }
                chunks.push(chunk_bytes);
            }
            reassemble_castore_chunks(&manifest, &chunks).map_err(|err| {
                MantleError::CasitaEnvelopeInvalid(format!(
                    "chunked recipe output reassembly verification failed: {err}"
                ))
            })?
        } else {
            let (out_node, out_bytes) =
                self.read_castore_envelope_by_name(&ptr.output_castore_root)?;
            if out_node.kind != MantlePayloadKind::RecipeRealization {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "recipe output castore root `{}` has unexpected kind {:?}",
                    ptr.output_castore_root, out_node.kind
                ))
                .into());
            }
            out_bytes
        };

        let actual_len = u64::try_from(output_bytes.len()).map_err(|_| {
            MantleError::CasitaEnvelopeInvalid("cached output length exceeds u64".to_string())
        })?;
        if actual_len != ptr.output_byte_len {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "cached recipe output length {actual_len} disagrees with pointer {}",
                ptr.output_byte_len
            ))
            .into());
        }
        recipe
            .verify_replayed_output(&output_bytes, &recipe.pinned_toolchain_blake3)
            .map_err(|err| {
                MantleError::CasitaEnvelopeInvalid(format!(
                    "cached recipe output digest verification failed: {err}"
                ))
            })?;

        Ok(Some((recipe, output_bytes)))
    }

    /// Persist a proof-carrying `.npkg` container realization (v1 single-ISA or v1/v2 `NFAT`
    /// multi-ISA) indexed by `recipe.recipe_blake3` across BOTH `Snix` and `Casita`:
    ///
    /// 1. Re-verifies `recipe.validate()` (`recompute_recipe_blake3() == recipe.recipe_blake3`)
    ///    and `BLAKE3(npkg_bytes) == recipe.expected_output_blake3` fail-closed.
    /// 2. Structurally verifies `npkg_bytes` via `verify_npkg_structural_bytes` and binds
    ///    `NpkgContainerView` via `verify_npkg_container_bytes`.
    /// 3. Extracts and cryptographically verifies embedded `NpkgRecipeProvenanceV1` via
    ///    `extract_from_npkg_metadata` + `verify_against_npkg_view` (fails closed if missing).
    /// 4. If the `.npkg` carries a `noble-npkg-compact-witness/v1` witness section, verifies its
    ///    canonical digest and rewrite-trace slice binding fail-closed (transport pointer / trace
    ///    ONLY — NEVER grants execution admission!).
    /// 5. Persists the full `.npkg` realization under `put_recipe_realization`, writes every ISA
    ///    slice + optional compact witness as content-addressed `mantle/castore/<64-hex>` blobs,
    ///    and publishes the digest-bound (and Casita-authorized under `Casita`) thin-slice
    ///    manifest at `mantle/npkg-slices/<recipe_blake3>.json`.
    pub fn put_npkg_recipe_realization(
        &mut self,
        recipe: &NobleRecipeV1,
        npkg_bytes: &[u8],
    ) -> Result<MantleNpkgRealizationSummary, StoreError> {
        let trust_policy = self.revalidate_casita_trust_policy()?;
        verify_existing_dir_no_symlinks(&self.npkg_slices_dir)?;

        recipe.validate().map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid NobleRecipeV1: {err}"))
        })?;
        let recipe_blake3 = Blake3Hex32::parse_hex(&recipe.recipe_blake3).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid recipe_blake3: {err}"))
        })?;
        let expected_output =
            Blake3Hex32::parse_hex(&recipe.expected_output_blake3).map_err(|err| {
                MantleError::CasitaEnvelopeInvalid(format!(
                    "invalid recipe expected_output_blake3: {err}"
                ))
            })?;
        let npkg_blake3 = Blake3Hex32::of_bytes(npkg_bytes);
        if npkg_blake3 != expected_output {
            return Err(StoreError::BlobDigestMismatch {
                expected: expected_output,
                actual: npkg_blake3,
            });
        }

        let (view, prov, compact_witness) = verify_npkg_with_provenance_and_witness(npkg_bytes)?;
        let view_contract_hex = crate::core::encode_hex_lower(view.contract_id());
        let view_abi_hex = crate::core::encode_hex_lower(view.abi_id());
        if recipe.expected_canonical_ssa_blake3 != prov.package_recipe.expected_canonical_ssa_blake3
        {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "outer recipe expected_canonical_ssa_blake3 `{}` disagrees with embedded provenance `{}`",
                recipe.expected_canonical_ssa_blake3,
                prov.package_recipe.expected_canonical_ssa_blake3
            ))
            .into());
        }
        if recipe.expected_contract_id != prov.package_recipe.expected_contract_id
            || recipe.expected_contract_id != view_contract_hex
        {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "outer recipe expected_contract_id `{}` disagrees with provenance `{}` / container header `{view_contract_hex}`",
                recipe.expected_contract_id, prov.package_recipe.expected_contract_id
            ))
            .into());
        }
        if recipe.expected_abi_id != prov.package_recipe.expected_abi_id
            || recipe.expected_abi_id != view_abi_hex
        {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "outer recipe expected_abi_id `{}` disagrees with provenance `{}` / container header `{view_abi_hex}`",
                recipe.expected_abi_id, prov.package_recipe.expected_abi_id
            ))
            .into());
        }
        let provenance_blake3 =
            Blake3Hex32::parse_hex(&prov.provenance_blake3).map_err(|err| {
                MantleError::CasitaEnvelopeInvalid(format!("invalid provenance_blake3: {err}"))
            })?;
        let total_npkg_bytes = u64::try_from(npkg_bytes.len()).map_err(|_| {
            MantleError::CasitaEnvelopeInvalid("npkg byte length exceeds u64".to_string())
        })?;

        // Extract per-ISA slices from authenticated NpkgContainerView.
        let mut extracted_slices: Vec<(String, &[u8], Blake3Hex32)> = Vec::new();
        match view.format() {
            NpkgContainerFormat::FatMultiIsaV1 | NpkgContainerFormat::FatMultiIsaV2 => {
                for slice in view.fat_slices() {
                    extracted_slices.push((
                        slice.isa_profile().as_str().to_string(),
                        slice.payload_slice(),
                        Blake3Hex32::from_bytes(*slice.artifact_blake3()),
                    ));
                }
            }
            NpkgContainerFormat::SingleIsaV1 => {
                let isa = prov
                    .slice_recipes
                    .first()
                    .map(|e| e.isa_profile.clone())
                    .or_else(|| view.symbols().first().map(|s| s.isa().to_string()))
                    .ok_or_else(|| {
                        MantleError::CasitaEnvelopeInvalid(
                            "single-ISA v1 .npkg lacks ISA profile in provenance and symtab"
                                .to_string(),
                        )
                    })?;
                extracted_slices.push((
                    isa,
                    view.exec_text_slice(),
                    Blake3Hex32::from_bytes(*view.exec_text_blake3()),
                ));
            }
        }
        if extracted_slices.is_empty() || extracted_slices.len() > NPKG_MAX_ISA_SLICES {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                ".npkg extracted slice count {} must be in 1..={NPKG_MAX_ISA_SLICES}",
                extracted_slices.len()
            ))
            .into());
        }

        // Plan castore publication roots through CasitaBatchPlanner before mutating disk.
        let mut planned_changes: Vec<MantleRootChange> =
            Vec::with_capacity(extracted_slices.len().saturating_add(1));
        let mut slice_nodes: Vec<(String, &[u8], MantleCastoreNode)> =
            Vec::with_capacity(extracted_slices.len());
        for (isa, bytes, digest) in extracted_slices {
            if bytes.len() > MAX_BUNDLE_BYTES {
                return Err(StoreError::BlobTooLarge {
                    actual: bytes.len(),
                    max: MAX_BUNDLE_BYTES,
                });
            }
            let slice_len = u64::try_from(bytes.len()).map_err(|_| {
                MantleError::CasitaEnvelopeInvalid("slice byte length exceeds u64".to_string())
            })?;
            let node = MantleCastoreNode {
                payload_blake3: digest,
                size: slice_len,
                executable: true,
                kind: MantlePayloadKind::ArtifactBytes,
            };
            let (root_name, root_digest) = node.castore_root_name();
            planned_changes.push(MantleRootChange {
                root_name,
                target_digest: root_digest,
            });
            slice_nodes.push((isa, bytes, node));
        }

        let compact_witness_node = if compact_witness.is_some() {
            let cw_bytes = view.witness_slice();
            let cw_len = u64::try_from(cw_bytes.len()).map_err(|_| {
                MantleError::CasitaEnvelopeInvalid("compact witness length exceeds u64".to_string())
            })?;
            let node = MantleCastoreNode {
                payload_blake3: Blake3Hex32::of_bytes(cw_bytes),
                size: cw_len,
                executable: false,
                kind: MantlePayloadKind::ProofManifest,
            };
            let (root_name, root_digest) = node.castore_root_name();
            planned_changes.push(MantleRootChange {
                root_name,
                target_digest: root_digest,
            });
            Some((cw_bytes, node))
        } else {
            None
        };
        let _batches = plan_casita_publication_batches(self.config.backend, &planned_changes)?;

        // Resolve authorized Casita signer name from live trust policy when backend is Casita.
        let casita_signer_name = match trust_policy {
            Some(policy) => {
                let first_key = policy.keys().first().ok_or_else(|| {
                    MantleError::CasitaTrustPolicyInvalid(
                        "casita-trusted-public-keys has zero authorized keys".to_string(),
                    )
                })?;
                Some(first_key.name().to_string())
            }
            None => None,
        };

        // 1. Store full `.npkg` realization under the standard recipe cache.
        let _ = self.put_recipe_realization(recipe, npkg_bytes)?;

        // 2. Publish each per-ISA slice blob as its own content-addressed castore envelope.
        let mut manifest_entries: Vec<MantleNpkgSliceManifestEntry> =
            Vec::with_capacity(slice_nodes.len());
        let mut slice_isa_profiles: Vec<String> = Vec::with_capacity(slice_nodes.len());
        for (isa, bytes, node) in slice_nodes {
            let (castore_root, _, _) = self.publish_castore_envelope(&node, bytes)?;
            manifest_entries.push(MantleNpkgSliceManifestEntry {
                isa_profile: isa.clone(),
                slice_blake3: node.payload_blake3.to_hex(),
                slice_len_bytes: node.size,
                castore_root,
            });
            slice_isa_profiles.push(isa);
        }

        // 3. Publish optional compact witness blob as its own castore envelope.
        let (compact_witness_castore_root, compact_witness_blake3) =
            match compact_witness_node {
                Some((cw_bytes, cw_node)) => {
                    let (cw_root, _, _) = self.publish_castore_envelope(&cw_node, cw_bytes)?;
                    (Some(cw_root), Some(cw_node.payload_blake3.to_hex()))
                }
                None => (None, None),
            };

        // 4. Persist recipe-indexed thin-slice manifest at `mantle/npkg-slices/<recipe_blake3>.json`.
        let mut manifest = MantleNpkgSliceManifest {
            schema: MANTLE_NPKG_SLICE_MANIFEST_SCHEMA.to_string(),
            recipe_blake3: recipe_blake3.to_hex(),
            npkg_blake3: npkg_blake3.to_hex(),
            provenance_blake3: provenance_blake3.to_hex(),
            total_npkg_bytes,
            backend: self.config.backend,
            casita_signer_name,
            compact_witness_castore_root,
            compact_witness_blake3,
            slices: manifest_entries,
            manifest_blake3: String::new(),
        };
        manifest.manifest_blake3 = manifest.recompute_manifest_blake3();
        let manifest_bytes = manifest.to_canonical_json_bytes()?;
        let manifest_path = self
            .npkg_slices_dir
            .join(format!("{}.json", recipe_blake3.to_hex()));

        if fs::symlink_metadata(&manifest_path).is_ok() {
            let existing = read_npkg_slice_manifest(&manifest_path)?;
            if existing != manifest {
                return Err(MantleError::CasitaRootConflict(format!(
                    "npkg slice manifest for `{}` already exists with differing contents",
                    recipe_blake3.to_hex()
                ))
                .into());
            }
        } else {
            reject_symlink_dest(&manifest_path)?;
            write_file_atomic_nofollow(&manifest_path, &manifest_bytes)?;
        }

        Ok(MantleNpkgRealizationSummary {
            recipe_blake3,
            npkg_blake3,
            provenance_blake3,
            slice_isa_profiles,
            has_compact_witness: compact_witness.is_some(),
            total_npkg_bytes,
            backend: self.config.backend,
        })
    }

    /// Materialize and cryptographically re-verify a cached `.npkg` container from
    /// `recipe_blake3` (`get_recipe_realization` + `verify_npkg_structural_bytes` +
    /// `NpkgRecipeProvenanceV1::verify_against_npkg_view` + compact witness check).
    pub fn materialize_npkg_from_recipe(
        &self,
        recipe_blake3: &Blake3Hex32,
    ) -> Result<Vec<u8>, StoreError> {
        let Some((_recipe, npkg_bytes)) = self.get_recipe_realization(recipe_blake3)? else {
            return Err(MantleError::CasitaRootMissing(format!(
                "npkg recipe `{}` not found in Mantle store",
                recipe_blake3.to_hex()
            ))
            .into());
        };
        let (_view, _prov, _cw) = verify_npkg_with_provenance_and_witness(&npkg_bytes)?;
        Ok(npkg_bytes)
    }

    /// Fetch ONLY the requested ISA slice bytes (plus optional compact witness) for
    /// `recipe_blake3` directly from Mantle castore without materializing any other
    /// architecture's slices or the full fat `.npkg`.
    ///
    /// Re-verifies Casita trust policy & signer authorization (when backend is `Casita`),
    /// thin-slice manifest integrity (`manifest_blake3`), castore envelope integrity,
    /// `BLAKE3(slice_bytes) == expected_slice_blake3`, and compact witness digest on read;
    /// fails closed on missing ISA or any 1-bit tamper.
    pub fn fetch_thin_npkg_isa_slice(
        &self,
        recipe_blake3: &Blake3Hex32,
        isa_profile: &str,
    ) -> Result<MantleThinSliceBundle, StoreError> {
        let trust_policy = self.revalidate_casita_trust_policy()?;
        verify_existing_dir_no_symlinks(&self.npkg_slices_dir)?;

        let manifest_path = self
            .npkg_slices_dir
            .join(format!("{}.json", recipe_blake3.to_hex()));
        let manifest = match fs::symlink_metadata(&manifest_path) {
            Ok(_) => read_npkg_slice_manifest(&manifest_path)?,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
                return Err(MantleError::CasitaRootMissing(format!(
                    "npkg slice manifest for recipe `{}` not found",
                    recipe_blake3.to_hex()
                ))
                .into());
            }
            Err(err) => {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "stat npkg slice manifest `{}`: {err}",
                    manifest_path.display()
                ))
                .into());
            }
        };

        if manifest.recipe_blake3 != recipe_blake3.to_hex() {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "npkg slice manifest recipe_blake3 `{}` disagrees with requested `{}`",
                manifest.recipe_blake3,
                recipe_blake3.to_hex()
            ))
            .into());
        }
        if manifest.backend != self.config.backend {
            return Err(MantleError::StoreBackendMismatch {
                requested: self.config.backend,
                declared: manifest.backend.as_str().to_string(),
            }
            .into());
        }
        if let Some(policy) = trust_policy {
            let Some(signer) = manifest.casita_signer_name.as_deref() else {
                return Err(MantleError::CasitaTrustUnsignedUnsupported(format!(
                    "npkg slice manifest for `{}` is missing required casita_signer_name",
                    recipe_blake3.to_hex()
                ))
                .into());
            };
            let _ = policy.require_trusted_signer_name(signer)?;
        }

        let Some(entry) = manifest
            .slices
            .iter()
            .find(|s| s.isa_profile == isa_profile)
        else {
            return Err(MantleError::CasitaRootMissing(format!(
                "ISA profile `{isa_profile}` not present in .npkg recipe `{}`",
                recipe_blake3.to_hex()
            ))
            .into());
        };

        let expected_slice_blake3 = Blake3Hex32::parse_hex(&entry.slice_blake3).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("invalid slice_blake3: {err}"))
        })?;
        let provenance_blake3 =
            Blake3Hex32::parse_hex(&manifest.provenance_blake3).map_err(|err| {
                MantleError::CasitaEnvelopeInvalid(format!("invalid provenance_blake3: {err}"))
            })?;

        // Fetch ONLY the requested ISA slice's castore envelope.
        let (slice_node, slice_bytes) = self.read_castore_envelope_by_name(&entry.castore_root)?;
        if slice_node.kind != MantlePayloadKind::ArtifactBytes || !slice_node.executable {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "thin slice castore root `{}` must be executable ArtifactBytes",
                entry.castore_root
            ))
            .into());
        }
        let actual_len = u64::try_from(slice_bytes.len()).map_err(|_| {
            MantleError::CasitaEnvelopeInvalid("thin slice byte length exceeds u64".to_string())
        })?;
        if actual_len != entry.slice_len_bytes {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "thin slice `{isa_profile}` length {actual_len} disagrees with manifest {}",
                entry.slice_len_bytes
            ))
            .into());
        }
        let actual_slice_blake3 = Blake3Hex32::of_bytes(&slice_bytes);
        if actual_slice_blake3 != expected_slice_blake3
            || slice_node.payload_blake3 != expected_slice_blake3
        {
            return Err(StoreError::BlobDigestMismatch {
                expected: expected_slice_blake3,
                actual: actual_slice_blake3,
            });
        }

        // Optionally fetch and re-verify compact witness transport blob (NEVER execution admission!).
        let compact_witness_bytes = match (
            &manifest.compact_witness_castore_root,
            &manifest.compact_witness_blake3,
        ) {
            (Some(cw_root), Some(cw_hex)) => {
                let expected_cw = Blake3Hex32::parse_hex(cw_hex).map_err(|err| {
                    MantleError::CasitaEnvelopeInvalid(format!(
                        "invalid compact_witness_blake3: {err}"
                    ))
                })?;
                let (cw_node, cw_bytes) = self.read_castore_envelope_by_name(cw_root)?;
                if cw_node.kind != MantlePayloadKind::ProofManifest {
                    return Err(MantleError::CasitaEnvelopeInvalid(format!(
                        "compact witness castore root `{cw_root}` has unexpected kind {:?}",
                        cw_node.kind
                    ))
                    .into());
                }
                let actual_cw = Blake3Hex32::of_bytes(&cw_bytes);
                if actual_cw != expected_cw {
                    return Err(StoreError::BlobDigestMismatch {
                        expected: expected_cw,
                        actual: actual_cw,
                    });
                }
                let _ = NpkgCompactWitnessV1::from_json_bytes(&cw_bytes).map_err(|err| {
                    MantleError::CasitaEnvelopeInvalid(format!(
                        "stored compact witness failed strict verification: {err}"
                    ))
                })?;
                Some(cw_bytes)
            }
            (None, None) => None,
            _ => {
                return Err(MantleError::CasitaEnvelopeInvalid(
                    "inconsistent compact witness pointers in npkg slice manifest".to_string(),
                )
                .into());
            }
        };

        Ok(MantleThinSliceBundle {
            recipe_blake3: recipe_blake3.clone(),
            isa_profile: entry.isa_profile.clone(),
            slice_blake3: expected_slice_blake3,
            slice_bytes,
            compact_witness_bytes,
            provenance_blake3,
        })
    }

    /// Register an untrusted discovery entry in the O(1) `(contract_id, abi_id, text_blake3)` index.
    pub fn register_discovery_candidate(
        &mut self,
        entry: MantleCastoreIndexEntry,
    ) -> Result<(), StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        entry.validate()?;
        let contract_id = ContractId::parse_hex(&entry.contract_id)?;
        let abi_id = AbiId::parse_hex(&entry.abi_id)?;
        let text_hash = TextHash::parse_hex(&entry.text_blake3)?;
        let bucket_key =
            MantleCastoreIndexEntry::lookup_bucket_key(&contract_id, &abi_id, &text_hash);
        let bucket_path = self
            .index_by_key_dir
            .join(format!("{}.json", bucket_key.to_hex()));

        let mut bucket = match read_optional_index_json::<DiscoveryBucketFile>(&bucket_path)? {
            Some(existing) => {
                if existing.bucket_key != bucket_key.to_hex() {
                    return Err(MantleError::CasitaEnvelopeInvalid(
                        "discovery bucket key mismatch".to_string(),
                    )
                    .into());
                }
                existing
            }
            None => DiscoveryBucketFile {
                bucket_key: bucket_key.to_hex(),
                entries: Vec::new(),
            },
        };

        if !bucket.entries.contains(&entry) {
            if bucket.entries.len() >= MAX_MANTLE_BUCKET_ENTRIES {
                return Err(StoreError::CapacityExceeded {
                    kind: "mantle-discovery-bucket",
                    max: MAX_MANTLE_BUCKET_ENTRIES,
                });
            }
            bucket.entries.push(entry);
            bucket.entries.sort();
            let raw = serde_json::to_vec(&bucket).map_err(|err| {
                MantleError::CasitaEnvelopeInvalid(format!("serialize discovery bucket: {err}"))
            })?;
            write_file_atomic_nofollow(&bucket_path, &raw)?;
        }
        Ok(())
    }

    /// Read and validate the persisted retention-interest pin for `abi_id`, if present.
    pub fn read_retention_interest(
        &self,
        abi_id: &AbiId,
    ) -> Result<Option<MantleRetentionInterest>, StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        verify_existing_dir_no_symlinks(&self.retention_dir)?;
        let path = self.retention_dir.join(format!("{}.json", abi_id.to_hex()));
        match fs::symlink_metadata(&path) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.is_file() {
                    return Err(MantleError::RetentionInterestInvalid(format!(
                        "retention interest `{}` must be a regular non-symlink file",
                        path.display()
                    ))
                    .into());
                }
                let raw = read_regular_file_nofollow(&path, MAX_RETENTION_INTEREST_BYTES).map_err(
                    |err| match err {
                        ReadRegularFileError::SymlinkAttack(msg) => {
                            MantleError::RetentionInterestInvalid(msg)
                        }
                        ReadRegularFileError::Other => MantleError::RetentionInterestInvalid(
                            format!("failed reading `{}`", path.display()),
                        ),
                    },
                )?;
                let rec = MantleRetentionInterest::from_json_bytes(&raw)?;
                Ok(Some(rec))
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(err) => Err(MantleError::RetentionInterestInvalid(format!(
                "stat `{}`: {err}",
                path.display()
            ))
            .into()),
        }
    }

    fn read_store_identity_record(&self) -> Result<MantleStoreIdentityRecord, StoreError> {
        verify_existing_dir_no_symlinks(&self.state_dir)?;
        let id_path = self.state_dir.join(MANTLE_STORE_IDENTITY_FILE_NAME);
        let meta = fs::symlink_metadata(&id_path).map_err(|err| {
            MantleError::StoreIdentityMismatch(format!("stat `{}`: {err}", id_path.display()))
        })?;
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(MantleError::StoreIdentityMismatch(format!(
                "`{}` must be a regular non-symlink file",
                id_path.display()
            ))
            .into());
        }
        let raw =
            read_regular_file_nofollow(&id_path, MAX_MANTLE_IDENTITY_BYTES).map_err(|err| {
                match err {
                    ReadRegularFileError::SymlinkAttack(msg) => {
                        MantleError::StoreIdentityMismatch(format!("symlink attack: {msg}"))
                    }
                    ReadRegularFileError::Other => MantleError::StoreIdentityMismatch(format!(
                        "failed reading `{}`",
                        id_path.display()
                    )),
                }
            })?;
        let record = MantleStoreIdentityRecord::from_json_bytes(&raw)?;
        let _ = validate_mantle_store_identity(
            Some(&record),
            self.config.backend,
            &self.config.logical_prefix,
            &self.config.trust_policy_id,
        )?;
        Ok(record)
    }

    /// Read and cryptographically re-verify the persisted cross-restart active-slot incumbent
    /// metadata (`noble-index/active-meta/<abi_id>.json`) on disk.
    ///
    /// Re-validates `casita-trusted-public-keys` under `Casita`, reads the JSON file with
    /// `O_NOFOLLOW` + duplicate-key rejection, re-verifies the referenced `artifact_castore_root`
    /// envelope on disk (`BLAKE3(content) == artifact_blake3`), and re-verifies
    /// `retention-interests/<abi_id>.json` carries the exact matching `slot_receipt_blake3`.
    /// Fails closed with `casita-envelope-invalid` on any 1-bit tamper or mismatch.
    pub fn read_persisted_active_slot_meta(
        &self,
        abi_id: &AbiId,
    ) -> Result<Option<MantleActiveSlotMetadata>, StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        verify_existing_dir_no_symlinks(&self.index_active_meta_dir)?;
        let path = self
            .index_active_meta_dir
            .join(format!("{}.json", abi_id.to_hex()));
        let raw = match fs::symlink_metadata(&path) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.is_file() {
                    return Err(MantleError::CasitaEnvelopeInvalid(format!(
                        "active slot metadata `{}` must be a regular non-symlink file",
                        path.display()
                    ))
                    .into());
                }
                read_regular_file_nofollow(&path, MAX_ACTIVE_SLOT_META_BYTES).map_err(|err| {
                    match err {
                        ReadRegularFileError::SymlinkAttack(msg) => {
                            MantleError::CasitaEnvelopeInvalid(msg)
                        }
                        ReadRegularFileError::Other => MantleError::CasitaEnvelopeInvalid(format!(
                            "failed reading active slot metadata `{}`",
                            path.display()
                        )),
                    }
                })?
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(err) => {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "stat active slot metadata `{}`: {err}",
                    path.display()
                ))
                .into());
            }
        };

        let meta = MantleActiveSlotMetadata::from_json_bytes(&raw)?;
        if meta.abi_id != abi_id.to_hex() {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "active slot metadata abi_id `{}` disagrees with requested `{}`",
                meta.abi_id,
                abi_id.to_hex()
            ))
            .into());
        }

        // Re-verify the referenced executable artifact castore envelope on disk.
        let (node, content) = self.read_castore_envelope_by_name(&meta.artifact_castore_root)?;
        if node.kind != MantlePayloadKind::ArtifactBytes || !node.executable {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "active slot artifact root `{}` must be executable ArtifactBytes",
                meta.artifact_castore_root
            ))
            .into());
        }
        let actual_artifact_hex = Blake3Hex32::of_bytes(&content).to_hex();
        if node.payload_blake3.to_hex() != meta.artifact_blake3
            || actual_artifact_hex != meta.artifact_blake3
        {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "active slot `{}` artifact BLAKE3 mismatch: metadata={}, actual={actual_artifact_hex}",
                abi_id.to_hex(),
                meta.artifact_blake3
            ))
            .into());
        }

        // Re-verify retention-interests/<abi_id>.json matches slot_receipt_blake3 and pins the artifact root.
        let interest_opt = self.read_retention_interest(abi_id).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!(
                "retention-interests verification failed for active slot `{}`: {err}",
                abi_id.to_hex()
            ))
        })?;
        let Some(interest) = interest_opt else {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "missing retention-interests/{}.json for persisted active slot",
                abi_id.to_hex()
            ))
            .into());
        };
        if interest.abi_id != meta.abi_id
            || interest.slot_receipt_blake3 != meta.slot_receipt_blake3
            || !interest.pinned_roots.contains(&meta.artifact_castore_root)
        {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "retention-interests/{}.json binding mismatch with persisted active slot metadata",
                abi_id.to_hex()
            ))
            .into());
        }

        Ok(Some(meta))
    }

    /// Export a canonically hashed [`MantleCrunchBridgeExport`] manifest for this store after
    /// re-verifying EVERY castore envelope, output envelope, active slot metadata record, and
    /// retention interest on disk.
    pub fn export_crunch_bridge(&self) -> Result<MantleCrunchBridgeExport, StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        let store_identity = self.read_store_identity_record()?;

        verify_existing_dir_no_symlinks(&self.castore_dir)?;
        verify_existing_dir_no_symlinks(&self.outputs_dir)?;
        verify_existing_dir_no_symlinks(&self.retention_dir)?;
        verify_existing_dir_no_symlinks(&self.index_active_meta_dir)?;

        // 1. Enumerate and re-verify every castore root envelope on disk.
        let mut castore_roots: Vec<String> = Vec::new();
        for entry_res in fs::read_dir(&self.castore_dir).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("read_dir castore: {err}"))
        })? {
            let entry = entry_res.map_err(|err| {
                MantleError::CasitaEnvelopeInvalid(format!("readdir castore entry: {err}"))
            })?;
            let name_os = entry.file_name();
            let Some(name) = name_os.to_str() else {
                return Err(MantleError::CasitaEnvelopeInvalid(
                    "non-UTF8 entry in mantle/castore".to_string(),
                )
                .into());
            };
            if name.starts_with(".tmp.") {
                continue;
            }
            if castore_roots.len() >= MAX_BRIDGE_EXPORT_ROOTS {
                return Err(StoreError::CapacityExceeded {
                    kind: "mantle-bridge-castore-roots",
                    max: MAX_BRIDGE_EXPORT_ROOTS,
                });
            }
            let digest = Blake3Hex32::parse_hex(name).map_err(|err| {
                MantleError::CasitaEnvelopeInvalid(format!(
                    "unexpected entry `{name}` in mantle/castore: {err}"
                ))
            })?;
            let _ = self.read_castore_envelope(&digest)?;
            castore_roots.push(format!("{MANTLE_CASTORE_ROOT_PREFIX}{}", digest.to_hex()));
        }

        // 2. Enumerate and re-verify every output root envelope on disk.
        let mut output_roots: Vec<String> = Vec::new();
        for entry_res in fs::read_dir(&self.outputs_dir).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("read_dir outputs: {err}"))
        })? {
            let entry = entry_res.map_err(|err| {
                MantleError::CasitaEnvelopeInvalid(format!("readdir outputs entry: {err}"))
            })?;
            let name_os = entry.file_name();
            let Some(name) = name_os.to_str() else {
                return Err(MantleError::CasitaEnvelopeInvalid(
                    "non-UTF8 entry in mantle/outputs".to_string(),
                )
                .into());
            };
            if name.starts_with(".tmp.") {
                continue;
            }
            if output_roots.len() >= MAX_BRIDGE_EXPORT_ROOTS {
                return Err(StoreError::CapacityExceeded {
                    kind: "mantle-bridge-output-roots",
                    max: MAX_BRIDGE_EXPORT_ROOTS,
                });
            }
            let root_name = format!("{MANTLE_OUTPUT_ROOT_PREFIX}{name}");
            let digest20 = parse_mantle_output_root_name(&root_name)?;
            let _ = self.read_output_envelope(&digest20)?;
            output_roots.push(root_name);
        }

        // 3. Enumerate and re-verify every persisted active slot metadata record.
        let mut exported_slots: Vec<MantleActiveSlotMetadata> = Vec::new();
        for entry_res in fs::read_dir(&self.index_active_meta_dir).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("read_dir active-meta: {err}"))
        })? {
            let entry = entry_res.map_err(|err| {
                MantleError::CasitaEnvelopeInvalid(format!("readdir active-meta entry: {err}"))
            })?;
            let name_os = entry.file_name();
            let Some(name) = name_os.to_str() else {
                return Err(MantleError::CasitaEnvelopeInvalid(
                    "non-UTF8 entry in noble-index/active-meta".to_string(),
                )
                .into());
            };
            if name.starts_with(".tmp.") {
                continue;
            }
            if exported_slots.len() >= MAX_BRIDGE_EXPORT_SLOTS {
                return Err(StoreError::CapacityExceeded {
                    kind: "mantle-bridge-exported-slots",
                    max: MAX_BRIDGE_EXPORT_SLOTS,
                });
            }
            let Some(hex_stem) = name.strip_suffix(".json") else {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "unexpected file `{name}` in noble-index/active-meta"
                ))
                .into());
            };
            let abi_id = AbiId::parse_hex(hex_stem).map_err(|err| {
                MantleError::CasitaEnvelopeInvalid(format!(
                    "invalid active-meta filename `{name}`: {err}"
                ))
            })?;
            let Some(slot_meta) = self.read_persisted_active_slot_meta(&abi_id)? else {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "active-meta `{name}` disappeared during export"
                ))
                .into());
            };
            exported_slots.push(slot_meta);
        }

        // 4. Enumerate and re-verify every retention interest and its pinned roots.
        let mut retention_interests: Vec<MantleRetentionInterest> = Vec::new();
        for entry_res in fs::read_dir(&self.retention_dir).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("read_dir retention-interests: {err}"))
        })? {
            let entry = entry_res.map_err(|err| {
                MantleError::CasitaEnvelopeInvalid(format!(
                    "readdir retention-interests entry: {err}"
                ))
            })?;
            let name_os = entry.file_name();
            let Some(name) = name_os.to_str() else {
                return Err(MantleError::CasitaEnvelopeInvalid(
                    "non-UTF8 entry in retention-interests".to_string(),
                )
                .into());
            };
            if name.starts_with(".tmp.") {
                continue;
            }
            if retention_interests.len() >= MAX_BRIDGE_EXPORT_SLOTS {
                return Err(StoreError::CapacityExceeded {
                    kind: "mantle-bridge-retention-interests",
                    max: MAX_BRIDGE_EXPORT_SLOTS,
                });
            }
            let Some(hex_stem) = name.strip_suffix(".json") else {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "unexpected file `{name}` in retention-interests"
                ))
                .into());
            };
            let abi_id = AbiId::parse_hex(hex_stem).map_err(|err| {
                MantleError::CasitaEnvelopeInvalid(format!(
                    "invalid retention-interests filename `{name}`: {err}"
                ))
            })?;
            let Some(interest) = self.read_retention_interest(&abi_id)? else {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "retention-interests `{name}` disappeared during export"
                ))
                .into());
            };
            if interest.abi_id != abi_id.to_hex() {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "retention-interests `{name}` abi_id mismatch"
                ))
                .into());
            }
            for pinned in &interest.pinned_roots {
                if pinned.starts_with(MANTLE_CASTORE_ROOT_PREFIX) {
                    let _ = self.read_castore_envelope_by_name(pinned)?;
                } else {
                    let d20 = parse_mantle_output_root_name(pinned)?;
                    let _ = self.read_output_envelope(&d20)?;
                }
            }
            retention_interests.push(interest);
        }

        let export = MantleCrunchBridgeExport::build(
            store_identity,
            self.config.logical_prefix.clone(),
            self.config.backend,
            exported_slots,
            castore_roots,
            output_roots,
            retention_interests,
        )?;
        Ok(export)
    }

    /// Verify a [`MantleCrunchBridgeExport`] against this live store on disk:
    /// checks backend/identity match, recomputes `export_blake3`, and verifies every listed
    /// castore root, output root, active slot metadata, and retention interest exists and passes
    /// BLAKE3 envelope verification.
    pub fn verify_crunch_bridge_export(
        &self,
        export: &MantleCrunchBridgeExport,
    ) -> Result<(), StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        export.validate()?;

        let on_disk_identity = self.read_store_identity_record()?;
        let MantleCrunchBridgeExport {
            schema: _,
            store_identity,
            logical_prefix,
            backend,
            exported_slots,
            castore_roots,
            output_roots,
            retention_interests,
            export_blake3: _,
        } = export;

        if *backend != self.config.backend {
            return Err(MantleError::StoreBackendMismatch {
                requested: self.config.backend,
                declared: backend.as_str().to_string(),
            }
            .into());
        }
        if logical_prefix != &self.config.logical_prefix || store_identity != &on_disk_identity {
            return Err(MantleError::StoreIdentityMismatch(format!(
                "bridge export store identity disagrees with on-disk state at `{}`",
                self.state_dir.display()
            ))
            .into());
        }

        for root in castore_roots {
            let _ = self.read_castore_envelope_by_name(root)?;
        }
        for root in output_roots {
            let digest20 = parse_mantle_output_root_name(root)?;
            let _ = self.read_output_envelope(&digest20)?;
        }
        for slot in exported_slots {
            let abi_id = AbiId::parse_hex(&slot.abi_id)?;
            let on_disk = self.read_persisted_active_slot_meta(&abi_id)?;
            if on_disk.as_ref() != Some(slot) {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "bridge export active slot `{}` disagrees with on-disk active-meta",
                    slot.abi_id
                ))
                .into());
            }
        }
        for interest in retention_interests {
            let abi_id = AbiId::parse_hex(&interest.abi_id)?;
            let on_disk = self.read_retention_interest(&abi_id)?;
            if on_disk.as_ref() != Some(interest) {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "bridge export retention interest `{}` disagrees with on-disk record",
                    interest.abi_id
                ))
                .into());
            }
        }
        Ok(())
    }

    fn collect_chunked_roots_for_digest(
        &self,
        digest: &Blake3Hex32,
        pinned: &mut BTreeSet<String>,
    ) -> Result<(), StoreError> {
        for filename in [
            format!("{}.json", digest.to_hex()),
            format!("bundle-{}.json", digest.to_hex()),
        ] {
            let ptr_path = self.index_chunked_dir.join(filename);
            let Some(ptr) = read_optional_index_json::<ChunkedIndexPointer>(&ptr_path)? else {
                continue;
            };
            let (_, manifest_bytes) = self.read_castore_envelope_by_name(&ptr.manifest_root)?;
            let manifest = MantleChunkedBlobManifest::from_json_bytes(&manifest_bytes)?;
            if manifest.full_blob_blake3 != ptr.full_blob_blake3 {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "chunked index pointer full_blob_blake3 mismatch for {}",
                    ptr.manifest_root
                ))
                .into());
            }
            pinned.insert(ptr.manifest_root);
            for chunk in manifest.chunks {
                pinned.insert(chunk.castore_root);
            }
        }
        Ok(())
    }

    fn collect_blob_root_for_digest(
        &self,
        digest: &Blake3Hex32,
        pinned: &mut BTreeSet<String>,
    ) -> Result<(), StoreError> {
        let ptr_path = self
            .index_blobs_dir
            .join(format!("{}.json", digest.to_hex()));
        if let Some(ptr) = read_optional_index_json::<BlobIndexPointer>(&ptr_path)? {
            pinned.insert(ptr.castore_root);
        }
        Ok(())
    }

    fn collect_contract_root_for_id(
        &self,
        contract_id: &ContractId,
        pinned: &mut BTreeSet<String>,
    ) -> Result<(), StoreError> {
        let ptr_path = self
            .index_contracts_dir
            .join(format!("{}.json", contract_id.to_hex()));
        if let Some(ptr) = read_optional_index_json::<ContractIndexPointer>(&ptr_path)? {
            pinned.insert(ptr.castore_root);
        }
        Ok(())
    }
}

fn verify_npkg_with_provenance_and_witness<'a>(
    npkg_bytes: &'a [u8],
) -> Result<(NpkgContainerView<'a>, NpkgRecipeProvenanceV1, Option<NpkgCompactWitnessV1>), StoreError>
{
    let structural = verify_npkg_structural_bytes(npkg_bytes).map_err(|err| {
        MantleError::CasitaEnvelopeInvalid(format!(".npkg structural verification failed: {err}"))
    })?;
    let view = verify_npkg_container_bytes(
        npkg_bytes,
        &NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: *structural.spec_id(),
            expected_exec_text_blake3: *structural.exec_text_blake3(),
            expected_artifact_blake3: Some(*structural.artifact_blake3()),
        },
    )
    .map_err(|err| {
        MantleError::CasitaEnvelopeInvalid(format!(".npkg container view binding failed: {err}"))
    })?;

    let prov = NpkgRecipeProvenanceV1::extract_from_npkg_metadata(view.metadata_slice())
        .map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!(
                "embedded recipe_provenance invalid: {err}"
            ))
        })?
        .ok_or_else(|| {
            MantleError::CasitaEnvelopeInvalid(
                "missing required embedded recipe_provenance in .npkg metadata".to_string(),
            )
        })?;
    prov.verify_against_npkg_view(&view, npkg_bytes)
        .map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!(
                "recipe_provenance verification against .npkg failed: {err}"
            ))
        })?;
    let header_contract_hex = crate::core::encode_hex_lower(view.contract_id());
    if header_contract_hex != prov.package_recipe.expected_contract_id {
        return Err(MantleError::CasitaEnvelopeInvalid(format!(
            "container header contract_id `{header_contract_hex}` disagrees with provenance `{}`",
            prov.package_recipe.expected_contract_id
        ))
        .into());
    }
    let header_abi_hex = crate::core::encode_hex_lower(view.abi_id());
    if header_abi_hex != prov.package_recipe.expected_abi_id {
        return Err(MantleError::CasitaEnvelopeInvalid(format!(
            "container header abi_id `{header_abi_hex}` disagrees with provenance `{}`",
            prov.package_recipe.expected_abi_id
        ))
        .into());
    }

    let mut slice_hex_digests: Vec<String> = Vec::new();
    match view.format() {
        NpkgContainerFormat::FatMultiIsaV1 | NpkgContainerFormat::FatMultiIsaV2 => {
            for slice in view.fat_slices() {
                slice_hex_digests.push(crate::core::encode_hex_lower(slice.artifact_blake3()));
            }
        }
        NpkgContainerFormat::SingleIsaV1 => {
            slice_hex_digests.push(crate::core::encode_hex_lower(view.exec_text_blake3()));
        }
    }

    let witness_slice = view.witness_slice();
    let compact_witness = if witness_slice.is_empty() {
        None
    } else {
        match NpkgCompactWitnessV1::from_json_bytes(witness_slice) {
            Ok(cw) => {
                match &cw.witness_kind {
                    NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
                        full_proof_blake3: _,
                        manifest_castore_root: _,
                        chunk_count: _,
                        total_logical_bytes: _,
                        shared_base_chunks: _,
                    } => {}
                    NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
                        base_slice_blake3: _,
                        optimized_slice_blake3: _,
                        base_receipt_blake3: _,
                        rule_hashes: _,
                        rule_offsets: _,
                        ct_checked_final_program: _,
                        step_bound_non_increasing: _,
                        byte_len_before: _,
                        byte_len_after: _,
                    } => {
                        let matched = slice_hex_digests
                            .iter()
                            .any(|d| cw.verify_against_slice_digest(d).is_ok());
                        if !matched {
                            return Err(MantleError::CasitaEnvelopeInvalid(
                                "compact rewrite trace witness optimized_slice_blake3 does not match any verified .npkg slice".to_string(),
                            )
                            .into());
                        }
                    }
                }
                Some(cw)
            }
            Err(err) => {
                let first_non_ws = witness_slice
                    .iter()
                    .copied()
                    .find(|b| !b.is_ascii_whitespace());
                if first_non_ws == Some(b'{') {
                    reject_duplicate_json_keys(witness_slice).map_err(|dup_err| {
                        MantleError::CasitaEnvelopeInvalid(format!(
                            "embedded JSON witness failed strict syntax/duplicate-key check ({dup_err}) and compact witness verification ({err})"
                        ))
                    })?;
                    let parsed_val: serde_json::Value = serde_json::from_slice(witness_slice)
                        .map_err(|json_err| {
                            MantleError::CasitaEnvelopeInvalid(format!(
                                "embedded JSON witness failed parsing ({json_err}) and compact witness verification ({err})"
                            ))
                        })?;
                    let is_compact_candidate = parsed_val.as_object().is_some_and(|obj| {
                        let schema_matches = obj
                            .get("schema")
                            .and_then(|s| s.as_str())
                            .is_some_and(|schema| {
                                schema == NPKG_COMPACT_WITNESS_SCHEMA_V1
                                    || schema.starts_with("noble-npkg-compact-witness/")
                            });
                        schema_matches
                            || obj.contains_key("witness_kind")
                            || obj.contains_key("witness_blake3")
                    });
                    if is_compact_candidate {
                        return Err(MantleError::CasitaEnvelopeInvalid(format!(
                            "embedded compact witness failed strict verification: {err}"
                        ))
                        .into());
                    }
                }
                None
            }
        }
    };

    Ok((view, prov, compact_witness))
}

fn read_npkg_slice_manifest(path: &Path) -> Result<MantleNpkgSliceManifest, MantleError> {
    let meta = fs::symlink_metadata(path).map_err(|err| {
        MantleError::CasitaEnvelopeInvalid(format!(
            "stat npkg slice manifest `{}`: {err}",
            path.display()
        ))
    })?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(MantleError::CasitaEnvelopeInvalid(format!(
            "npkg slice manifest `{}` must be a regular non-symlink file",
            path.display()
        )));
    }
    let raw = read_regular_file_nofollow(path, MAX_NPKG_SLICE_MANIFEST_BYTES).map_err(|err| {
        match err {
            ReadRegularFileError::SymlinkAttack(msg) => MantleError::CasitaEnvelopeInvalid(msg),
            ReadRegularFileError::Other => MantleError::CasitaEnvelopeInvalid(format!(
                "failed reading npkg slice manifest `{}`",
                path.display()
            )),
        }
    })?;
    MantleNpkgSliceManifest::from_json_bytes(&raw)
}

fn read_recipe_cache_pointer(path: &Path) -> Result<MantleRecipeCachePointer, MantleError> {
    let meta = fs::symlink_metadata(path).map_err(|err| {
        MantleError::CasitaEnvelopeInvalid(format!(
            "stat recipe cache pointer `{}`: {err}",
            path.display()
        ))
    })?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(MantleError::CasitaEnvelopeInvalid(format!(
            "recipe cache pointer `{}` must be a regular non-symlink file",
            path.display()
        )));
    }
    let raw = read_regular_file_nofollow(path, MAX_RECIPE_CACHE_POINTER_BYTES).map_err(|err| {
        match err {
            ReadRegularFileError::SymlinkAttack(msg) => MantleError::CasitaEnvelopeInvalid(msg),
            ReadRegularFileError::Other => MantleError::CasitaEnvelopeInvalid(format!(
                "failed reading recipe cache pointer `{}`",
                path.display()
            )),
        }
    })?;
    MantleRecipeCachePointer::from_json_bytes(&raw)
}

fn read_optional_index_json<T: for<'de> Deserialize<'de>>(
    path: &Path,
) -> Result<Option<T>, StoreError> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.is_file() {
                return Err(MantleError::CasitaEnvelopeInvalid(format!(
                    "index file `{}` must be a regular non-symlink file",
                    path.display()
                ))
                .into());
            }
            let raw = read_regular_file_nofollow(path, MAX_INDEX_POINTER_BYTES).map_err(|err| {
                match err {
                    ReadRegularFileError::SymlinkAttack(msg) => {
                        MantleError::CasitaEnvelopeInvalid(msg)
                    }
                    ReadRegularFileError::Other => MantleError::CasitaEnvelopeInvalid(format!(
                        "failed reading index file `{}`",
                        path.display()
                    )),
                }
            })?;
            reject_duplicate_json_keys(&raw)
                .map_err(|err| MantleError::CasitaEnvelopeInvalid(err.to_string()))?;
            let parsed: T = serde_json::from_slice(&raw).map_err(|err| {
                MantleError::CasitaEnvelopeInvalid(format!("parse `{}`: {err}", path.display()))
            })?;
            Ok(Some(parsed))
        }
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(err) => Err(MantleError::CasitaEnvelopeInvalid(format!(
            "stat index file `{}`: {err}",
            path.display()
        ))
        .into()),
    }
}

impl MantleDiscoveryPort for MantleFsStore {
    fn discover_by_contract_abi_text(
        &self,
        contract_id: &ContractId,
        abi_id: &AbiId,
        text_blake3: &TextHash,
    ) -> Result<Vec<MantleCastoreIndexEntry>, StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        verify_existing_dir_no_symlinks(&self.index_by_key_dir)?;
        let bucket_key =
            MantleCastoreIndexEntry::lookup_bucket_key(contract_id, abi_id, text_blake3);
        let bucket_path = self
            .index_by_key_dir
            .join(format!("{}.json", bucket_key.to_hex()));
        let Some(bucket) = read_optional_index_json::<DiscoveryBucketFile>(&bucket_path)? else {
            return Ok(Vec::new());
        };
        if bucket.bucket_key != bucket_key.to_hex() {
            return Err(MantleError::CasitaEnvelopeInvalid(
                "discovery bucket key mismatch".to_string(),
            )
            .into());
        }
        if bucket.entries.len() > MAX_MANTLE_BUCKET_ENTRIES {
            return Err(StoreError::CapacityExceeded {
                kind: "mantle-discovery-bucket",
                max: MAX_MANTLE_BUCKET_ENTRIES,
            });
        }
        for entry in &bucket.entries {
            entry.validate()?;
        }
        Ok(bucket.entries)
    }
}

impl MantleRetentionPort for MantleFsStore {
    fn pin_retention_interest(
        &mut self,
        interest: &MantleRetentionInterest,
    ) -> Result<Blake3Hex32, StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        verify_existing_dir_no_symlinks(&self.retention_dir)?;
        let bytes = interest.to_canonical_json_bytes()?;
        let abi_id = AbiId::parse_hex(&interest.abi_id)?;
        let path = self.retention_dir.join(format!("{}.json", abi_id.to_hex()));
        reject_symlink_dest(&path)?;
        write_file_atomic_nofollow(&path, &bytes)?;
        Ok(Blake3Hex32::of_bytes(&bytes))
    }
}

impl SlotStoragePort for MantleFsStore {
    fn put_contract(&mut self, entry: &ContractStoreEntry) -> Result<(), StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        if let Some(existing) = self.get_contract(entry.contract_id())? {
            if &existing == entry {
                return Ok(());
            }
            return Err(StoreError::ContractAlreadyFrozenConflict {
                contract_id: entry.contract_id().clone(),
                existing_blake3: existing.entry_blake3().clone(),
                incoming_blake3: entry.entry_blake3().clone(),
            });
        }

        let wire = entry.to_wire_bytes()?;
        if wire.len() > MAX_CONTRACT_ENTRY_BYTES {
            return Err(StoreError::BlobTooLarge {
                actual: wire.len(),
                max: MAX_CONTRACT_ENTRY_BYTES,
            });
        }
        let wire_len = u64::try_from(wire.len()).map_err(|_| {
            MantleError::CasitaEnvelopeInvalid("contract wire length exceeds u64".to_string())
        })?;
        let node = MantleCastoreNode {
            payload_blake3: Blake3Hex32::of_bytes(&wire),
            size: wire_len,
            executable: false,
            kind: MantlePayloadKind::Contract,
        };
        let (castore_root, _, _) = self.publish_castore_envelope(&node, &wire)?;

        let ptr = ContractIndexPointer {
            contract_id: entry.contract_id().to_hex(),
            castore_root,
            entry_blake3: entry.entry_blake3().to_hex(),
        };
        let ptr_bytes = serde_json::to_vec(&ptr).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("serialize contract index: {err}"))
        })?;
        let ptr_path = self
            .index_contracts_dir
            .join(format!("{}.json", entry.contract_id().to_hex()));
        write_file_atomic_nofollow(&ptr_path, &ptr_bytes)?;
        Ok(())
    }

    fn get_contract(
        &self,
        contract_id: &ContractId,
    ) -> Result<Option<ContractStoreEntry>, StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        let ptr_path = self
            .index_contracts_dir
            .join(format!("{}.json", contract_id.to_hex()));
        let Some(ptr) = read_optional_index_json::<ContractIndexPointer>(&ptr_path)? else {
            return Ok(None);
        };
        if ptr.contract_id != contract_id.to_hex() {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "contract index pointer mismatch for {}",
                contract_id.to_hex()
            ))
            .into());
        }
        let (node, bytes) = self.read_castore_envelope_by_name(&ptr.castore_root)?;
        if node.kind != MantlePayloadKind::Contract {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "contract castore root `{}` has unexpected kind {:?}",
                ptr.castore_root, node.kind
            ))
            .into());
        }
        let parsed = ContractEntry::from_wire_bytes(&bytes)?;
        if parsed.contract_id() != contract_id {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "contract payload id `{}` disagrees with lookup `{}`",
                parsed.contract_id().to_hex(),
                contract_id.to_hex()
            ))
            .into());
        }
        Ok(Some(parsed))
    }

    fn put_blob_verified(
        &mut self,
        expected_digest: &Blake3Hex32,
        bytes: &[u8],
    ) -> Result<(), StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        if bytes.len() > MAX_BUNDLE_BYTES {
            return Err(StoreError::BlobTooLarge {
                actual: bytes.len(),
                max: MAX_BUNDLE_BYTES,
            });
        }
        let actual = Blake3Hex32::of_bytes(bytes);
        if &actual != expected_digest {
            return Err(StoreError::BlobDigestMismatch {
                expected: expected_digest.clone(),
                actual,
            });
        }
        let size = u64::try_from(bytes.len()).map_err(|_| {
            MantleError::CasitaEnvelopeInvalid("blob length exceeds u64".to_string())
        })?;
        let node = MantleCastoreNode {
            payload_blake3: expected_digest.clone(),
            size,
            executable: false,
            kind: MantlePayloadKind::ArtifactBytes,
        };
        let (castore_root, _, _) = self.publish_castore_envelope(&node, bytes)?;
        let ptr = BlobIndexPointer {
            payload_blake3: expected_digest.to_hex(),
            castore_root,
        };
        let ptr_bytes = serde_json::to_vec(&ptr).map_err(|err| {
            MantleError::CasitaEnvelopeInvalid(format!("serialize blob index: {err}"))
        })?;
        let ptr_path = self
            .index_blobs_dir
            .join(format!("{}.json", expected_digest.to_hex()));
        write_file_atomic_nofollow(&ptr_path, &ptr_bytes)?;
        Ok(())
    }

    fn get_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        let ptr_path = self
            .index_blobs_dir
            .join(format!("{}.json", digest.to_hex()));
        let Some(ptr) = read_optional_index_json::<BlobIndexPointer>(&ptr_path)? else {
            return Ok(None);
        };
        if ptr.payload_blake3 != digest.to_hex() {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "blob index pointer mismatch for {}",
                digest.to_hex()
            ))
            .into());
        }
        let (node, bytes) = self.read_castore_envelope_by_name(&ptr.castore_root)?;
        if &node.payload_blake3 != digest {
            return Err(StoreError::BlobDigestMismatch {
                expected: digest.clone(),
                actual: node.payload_blake3,
            });
        }
        let actual = Blake3Hex32::of_bytes(&bytes);
        if &actual != digest {
            return Err(StoreError::BlobDigestMismatch {
                expected: digest.clone(),
                actual,
            });
        }
        Ok(Some(bytes))
    }

    fn read_active_slot(&self, abi_id: &AbiId) -> Result<Option<VerifiedImplSlot>, StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;
        let Some(slot) = self.active_slots.get(abi_id) else {
            return Ok(None);
        };
        // Zero trust in memory cache: re-verify the backing castore envelope on disk!
        let root_name = self.active_slot_roots.get(abi_id).ok_or_else(|| {
            MantleError::CasitaRootMissing(format!(
                "missing castore root binding for active slot {}",
                abi_id.to_hex()
            ))
        })?;
        let (node, bytes) = self.read_castore_envelope_by_name(root_name)?;
        if &node.payload_blake3 != slot.artifact_blake3() || bytes.as_slice() != slot.artifact_bytes()
        {
            return Err(MantleError::CasitaEnvelopeInvalid(format!(
                "active slot `{}` artifact bytes drifted on disk",
                abi_id.to_hex()
            ))
            .into());
        }
        Ok(Some(slot.clone()))
    }

    fn commit_slot_atomic(&mut self, slot: VerifiedImplSlot) -> Result<(), StoreError> {
        let _ = self.revalidate_casita_trust_policy()?;

        let actual = Blake3Hex32::of_bytes(slot.artifact_bytes());
        if &actual != slot.artifact_blake3() {
            return Err(StoreError::BlobDigestMismatch {
                expected: slot.artifact_blake3().clone(),
                actual,
            });
        }
        let abi_id = slot.abi_id().clone();
        if !self.active_slots.contains_key(&abi_id)
            && self.active_slots.len() >= MAX_MANTLE_ACTIVE_SLOTS
        {
            return Err(StoreError::CapacityExceeded {
                kind: "mantle-active-slots",
                max: MAX_MANTLE_ACTIVE_SLOTS,
            });
        }

        // Validate linked layout and mint fresh artifact-bound InstalledSlotReceipt.
        let receipt = validate_and_bind_linked_layout(&slot, &self.slot_layout)?;

        // Publish executable artifact castore envelope (`mantle/castore/<64-hex>/{content, node.postcard}`).
        let art_len = u64::try_from(slot.artifact_bytes().len()).map_err(|_| {
            MantleError::CasitaEnvelopeInvalid("artifact length exceeds u64".to_string())
        })?;
        let artifact_node = MantleCastoreNode {
            payload_blake3: slot.artifact_blake3().clone(),
            size: art_len,
            executable: true,
            kind: MantlePayloadKind::ArtifactBytes,
        };
        let (artifact_root, _, _) =
            self.publish_castore_envelope(&artifact_node, slot.artifact_bytes())?;

        // Collect all castore roots belonging to this slot's closure for retention-interest pinning:
        // artifact + non-exec blob alias + contract + proof/bundle + transitive callees.
        let mut pinned_set: BTreeSet<String> = BTreeSet::new();
        pinned_set.insert(artifact_root.clone());
        self.collect_blob_root_for_digest(slot.artifact_blake3(), &mut pinned_set)?;
        self.collect_contract_root_for_id(slot.contract_id(), &mut pinned_set)?;
        self.collect_blob_root_for_digest(slot.bundle_blake3().as_digest(), &mut pinned_set)?;
        self.collect_chunked_roots_for_digest(slot.bundle_blake3().as_digest(), &mut pinned_set)?;
        for dep in slot.callee_binding().transitive_deps() {
            self.collect_contract_root_for_id(&dep.contract_id, &mut pinned_set)?;
            if let Some(dep_root) = self.active_slot_roots.get(&dep.abi_id) {
                pinned_set.insert(dep_root.clone());
            } else if let Some(dep_interest) = self.read_retention_interest(&dep.abi_id)? {
                for root in dep_interest.pinned_roots {
                    pinned_set.insert(root);
                }
            }
        }

        if pinned_set.len() > MAX_RETENTION_PINNED_ROOTS {
            return Err(MantleError::CasitaBatchLimit {
                count: pinned_set.len(),
                max: MAX_RETENTION_PINNED_ROOTS,
            }
            .into());
        }

        // Validate atomic batch bound for the pinned closure under the active backend.
        let mut batch_changes: Vec<MantleRootChange> = Vec::with_capacity(pinned_set.len());
        for root in &pinned_set {
            let root_digest = parse_mantle_castore_root_name(root)?;
            batch_changes.push(MantleRootChange {
                root_name: root.clone(),
                target_digest: root_digest,
            });
        }
        let _ = validate_single_atomic_batch(self.config.backend, &batch_changes)?;

        // Persist Mantle retention-interest record pinning the active slot's castore roots.
        let prefix = self.config.logical_prefix.trim_end_matches('/');
        let logical_path = format!("{prefix}/noble-slot-{}", abi_id.to_hex());
        let interest = MantleRetentionInterest {
            schema_version: MANTLE_INTEREST_SCHEMA_VERSION,
            owner: self.config.owner_scope.clone(),
            logical_path,
            reason: format!("noble-active-slot:{}", slot.artifact_blake3().to_hex()),
            pinned_roots: pinned_set.into_iter().collect(),
            abi_id: abi_id.to_hex(),
            slot_receipt_blake3: receipt.slot_receipt_blake3().to_hex(),
        };
        let _ = self.pin_retention_interest(&interest)?;

        // Persist atomic slot commit record under `noble-index/slots/`.
        let is_active_artifact = self
            .active_slots
            .get(&abi_id)
            .is_some_and(|cur| cur.artifact_blake3() == slot.artifact_blake3());
        persist_verified_slot_to_dir(&self.slots_dir, &slot, &receipt, is_active_artifact)
            .map_err(StoreError::Storage)?;

        // Atomically persist cross-restart active-slot incumbent metadata under
        // `noble-index/active-meta/<abi_id>.json` via `write_file_atomic_nofollow`.
        verify_existing_dir_no_symlinks(&self.index_active_meta_dir)?;
        let active_meta =
            MantleActiveSlotMetadata::from_verified_slot(&slot, &artifact_root, &receipt)?;
        let active_meta_bytes = active_meta.to_canonical_json_bytes()?;
        let active_meta_path = self
            .index_active_meta_dir
            .join(format!("{}.json", abi_id.to_hex()));
        reject_symlink_dest(&active_meta_path)?;
        write_file_atomic_nofollow(&active_meta_path, &active_meta_bytes)?;

        // Update O(1) `(contract_id, abi_id, text_blake3)` castore discovery index.
        let text_hash = TextHash::of_bytes(slot.artifact_bytes());
        let index_entry = MantleCastoreIndexEntry {
            contract_id: slot.contract_id().to_hex(),
            abi_id: abi_id.to_hex(),
            text_blake3: text_hash.to_hex(),
            castore_root: artifact_root.clone(),
            payload_blake3: slot.artifact_blake3().to_hex(),
            bundle_blake3: slot.bundle_blake3().to_hex(),
        };
        self.register_discovery_candidate(index_entry)?;

        self.active_slot_roots.insert(abi_id.clone(), artifact_root);
        self.active_slots.insert(abi_id, slot);
        Ok(())
    }
}
