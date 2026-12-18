#![forbid(unsafe_code)]
//! Deterministic FCIS Static-Mirror Bridge (`noble-content-store/v1`).
//!
//! Exports verified committed slots from a `noble-iroh-store` data directory into a
//! deterministic, static `tools/site.mjs`-compatible `noble-content-store/v1` tree:
//! - `<out_dir>/store/index.json` (`schema: "noble-content-store/v1"`, `count`, `items`
//!   sorted deterministically by `(spec_id, contract_id, abi_id, artifact_blake3)`)
//! - `<out_dir>/store/objects/<artifact_blake3>.json` carrying the canonical 4-layer
//!   identity (`spec_id`, `contract_id`, `abi_id`, `artifact_blake3`, `bundle_hash`,
//!   `verification_tier`, `step_bound`, `stack_bytes`, `provenance_verified`).
//!
//! Strictly outside Noble's TCB. Recomputes EVERY BLAKE3 digest directly from raw
//! on-disk artifact and bundle bytes BEFORE writing a single output file; rejects any
//! corrupt, tampered, missing-blob, or unverified/model-only slot fail-closed.

use std::collections::BTreeMap;
use std::fmt;
use std::path::Path;

use serde::{Deserialize, Serialize};

use crate::core::{
    reject_duplicate_json_keys, AbiId, Blake3Hex32, BundleHash, ContractId, ImplBundle, IsaTarget,
    SpecId, MAX_ARTIFACT_BYTES, MAX_BUNDLE_BYTES,
};
use crate::disk_store::{write_file_atomic_nofollow, DataDirLayout, DiskBlobStore};
use crate::fs_slot::{
    read_regular_file_nofollow, verify_existing_dir_no_symlinks, AtomicFsSlotTable,
    CommittedSlotRecord, ReadRegularFileError,
};
use noble_store_core::local_disk::ensure_hardened_dir;

/// Canonical schema tag for `<out_dir>/store/index.json` (compatible with `tools/site.mjs`).
pub const STORE_INDEX_SCHEMA_V1: &str = "noble-content-store/v1";
/// Canonical schema tag for `<out_dir>/store/objects/<artifact_blake3>.json`.
pub const STORE_OBJECT_SCHEMA_V1: &str = "noble-content-store-object/v1";
/// Domain separator for the canonical bridge manifest BLAKE3 digest.
pub const STORE_BRIDGE_MANIFEST_DOMAIN: &[u8] = b"noble-store-bridge-manifest/v1\0";
/// Hard cap on slots exported into a single static-mirror bridge tree.
pub const MAX_STORE_BRIDGE_ITEMS: usize = 4096;
/// Hard cap on reading back an exported `store/index.json` file (8 MiB).
pub const MAX_STORE_INDEX_JSON_BYTES: usize = 8 * 1024 * 1024;
/// Hard cap on reading back an exported `store/objects/<hash>.json` file (64 KiB).
pub const MAX_STORE_OBJECT_JSON_BYTES: usize = 64 * 1024;

pub const E_STORE_BRIDGE_IO: &str = "E_STORE_BRIDGE_IO";
pub const E_STORE_BRIDGE_TORN_SLOT: &str = "E_STORE_BRIDGE_TORN_SLOT";
pub const E_STORE_BRIDGE_MISSING_BLOB: &str = "E_STORE_BRIDGE_MISSING_BLOB";
pub const E_STORE_BRIDGE_BLOB_HASH_MISMATCH: &str = "E_STORE_BRIDGE_BLOB_HASH_MISMATCH";
pub const E_STORE_BRIDGE_ARTIFACT_HASH_MISMATCH: &str = "E_STORE_BRIDGE_ARTIFACT_HASH_MISMATCH";
pub const E_STORE_BRIDGE_CORRUPT_BUNDLE: &str = "E_STORE_BRIDGE_CORRUPT_BUNDLE";
pub const E_STORE_BRIDGE_IDENTITY_MISMATCH: &str = "E_STORE_BRIDGE_IDENTITY_MISMATCH";
pub const E_STORE_BRIDGE_UNVERIFIED_SLOT: &str = "E_STORE_BRIDGE_UNVERIFIED_SLOT";
pub const E_STORE_BRIDGE_CONFLICTING_OBJECT: &str = "E_STORE_BRIDGE_CONFLICTING_OBJECT";
pub const E_STORE_BRIDGE_CAPACITY_EXCEEDED: &str = "E_STORE_BRIDGE_CAPACITY_EXCEEDED";
pub const E_STORE_BRIDGE_INVALID_EXPORT: &str = "E_STORE_BRIDGE_INVALID_EXPORT";

/// Honest Noble verification tier attached to every exported object.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum VerificationTier {
    #[serde(rename = "T1_NATIVE_BYTES")]
    T1NativeBytes,
    #[serde(rename = "T1_RTL_HARDWARE")]
    T1RtlHardware,
    #[serde(rename = "T2_PORTABLE_BYTECODE")]
    T2PortableBytecode,
    #[serde(rename = "T3_ACCEL_IR")]
    T3AccelIr,
}

impl VerificationTier {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::T1NativeBytes => "T1_NATIVE_BYTES",
            Self::T1RtlHardware => "T1_RTL_HARDWARE",
            Self::T2PortableBytecode => "T2_PORTABLE_BYTECODE",
            Self::T3AccelIr => "T3_ACCEL_IR",
        }
    }
}

/// Closed fail-closed error type for static-mirror bridge construction, export, and verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StoreBridgeError {
    Io(String),
    TornOrCorruptSlot {
        torn_paths: Vec<String>,
    },
    MissingBlob {
        abi_id: String,
        bundle_hash: String,
    },
    BlobHashMismatch {
        abi_id: String,
        expected: String,
        actual: String,
    },
    ArtifactHashMismatch {
        abi_id: String,
        expected: String,
        actual: String,
    },
    CorruptBundle {
        abi_id: String,
        bundle_hash: String,
        detail: String,
    },
    IdentityMismatch {
        abi_id: String,
        detail: String,
    },
    UnverifiedSlot {
        abi_id: String,
        detail: String,
    },
    ConflictingObject {
        artifact_blake3: String,
        detail: String,
    },
    CapacityExceeded {
        actual: usize,
        max: usize,
    },
    InvalidExport(String),
}

impl StoreBridgeError {
    #[must_use]
    pub const fn code(&self) -> &'static str {
        match self {
            Self::Io(_) => E_STORE_BRIDGE_IO,
            Self::TornOrCorruptSlot { torn_paths: _ } => E_STORE_BRIDGE_TORN_SLOT,
            Self::MissingBlob {
                abi_id: _,
                bundle_hash: _,
            } => E_STORE_BRIDGE_MISSING_BLOB,
            Self::BlobHashMismatch {
                abi_id: _,
                expected: _,
                actual: _,
            } => E_STORE_BRIDGE_BLOB_HASH_MISMATCH,
            Self::ArtifactHashMismatch {
                abi_id: _,
                expected: _,
                actual: _,
            } => E_STORE_BRIDGE_ARTIFACT_HASH_MISMATCH,
            Self::CorruptBundle {
                abi_id: _,
                bundle_hash: _,
                detail: _,
            } => E_STORE_BRIDGE_CORRUPT_BUNDLE,
            Self::IdentityMismatch {
                abi_id: _,
                detail: _,
            } => E_STORE_BRIDGE_IDENTITY_MISMATCH,
            Self::UnverifiedSlot {
                abi_id: _,
                detail: _,
            } => E_STORE_BRIDGE_UNVERIFIED_SLOT,
            Self::ConflictingObject {
                artifact_blake3: _,
                detail: _,
            } => E_STORE_BRIDGE_CONFLICTING_OBJECT,
            Self::CapacityExceeded { actual: _, max: _ } => E_STORE_BRIDGE_CAPACITY_EXCEEDED,
            Self::InvalidExport(_) => E_STORE_BRIDGE_INVALID_EXPORT,
        }
    }
}

impl fmt::Display for StoreBridgeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let code = self.code();
        match self {
            Self::Io(msg) => write!(f, "{code}: {msg}"),
            Self::TornOrCorruptSlot { torn_paths } => write!(
                f,
                "{code}: refused export due to {} torn/corrupt slot receipt(s): {}",
                torn_paths.len(),
                torn_paths.join(", ")
            ),
            Self::MissingBlob {
                abi_id,
                bundle_hash,
            } => write!(
                f,
                "{code}: missing raw bundle blob {bundle_hash} referenced by committed slot {abi_id}"
            ),
            Self::BlobHashMismatch {
                abi_id,
                expected,
                actual,
            } => write!(
                f,
                "{code}: raw bundle blob BLAKE3 mismatch for slot {abi_id}: expected {expected}, computed {actual}"
            ),
            Self::ArtifactHashMismatch {
                abi_id,
                expected,
                actual,
            } => write!(
                f,
                "{code}: raw artifact BLAKE3 mismatch for slot {abi_id}: expected {expected}, computed {actual}"
            ),
            Self::CorruptBundle {
                abi_id,
                bundle_hash,
                detail,
            } => write!(
                f,
                "{code}: corrupt ImplBundle wire payload {bundle_hash} for slot {abi_id}: {detail}"
            ),
            Self::IdentityMismatch { abi_id, detail } => {
                write!(f, "{code}: identity mismatch for slot {abi_id}: {detail}")
            }
            Self::UnverifiedSlot { abi_id, detail } => {
                write!(f, "{code}: unverified slot {abi_id} rejected: {detail}")
            }
            Self::ConflictingObject {
                artifact_blake3,
                detail,
            } => write!(
                f,
                "{code}: conflicting object identity for artifact {artifact_blake3}: {detail}"
            ),
            Self::CapacityExceeded { actual, max } => {
                write!(f, "{code}: slot count {actual} exceeds hard cap {max}")
            }
            Self::InvalidExport(msg) => write!(f, "{code}: {msg}"),
        }
    }
}

impl std::error::Error for StoreBridgeError {}

/// Pure FCIS input record for one committed slot + raw on-disk artifact & bundle bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifiedBridgeSlotInput {
    pub spec_id: SpecId,
    pub contract_id: ContractId,
    pub abi_id: AbiId,
    pub artifact_blake3: Blake3Hex32,
    /// Canonical domain-separated `ImplBundle::bundle_blake3` recorded in the slot receipt.
    pub bundle_hash: BundleHash,
    /// Content-addressed wire-blob filename digest `BLAKE3(raw_bundle_bytes)` in `<data_dir>/blobs/`.
    pub wire_blob_hash: BundleHash,
    pub isa_required: IsaTarget,
    pub execution_model: String,
    pub slot_receipt_blake3: Blake3Hex32,
    pub step_bound: u64,
    pub stack_bytes: u64,
    pub artifact_len: usize,
    pub raw_artifact_bytes: Vec<u8>,
    pub raw_bundle_bytes: Vec<u8>,
}

/// One entry inside `<out_dir>/store/index.json` (`schema: "noble-content-store/v1"`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreIndexItemV1 {
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub bundle_hash: String,
    pub verification_tier: VerificationTier,
    pub step_bound: u64,
    pub stack_bytes: u64,
    pub provenance_verified: bool,
    pub object_path: String,
}

/// Top-level `<out_dir>/store/index.json` (`tools/site.mjs`-compatible `noble-content-store/v1`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreIndexV1 {
    pub schema: String,
    pub count: usize,
    pub items: Vec<StoreIndexItemV1>,
}

/// Per-artifact object file `<out_dir>/store/objects/<artifact_blake3>.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreObjectV1 {
    pub schema: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub bundle_hash: String,
    pub isa_required: IsaTarget,
    pub execution_model: String,
    pub verification_tier: VerificationTier,
    pub step_bound: u64,
    pub stack_bytes: u64,
    pub artifact_len: usize,
    pub slot_receipt_blake3: String,
    pub provenance_verified: bool,
}

/// Deterministic in-memory bridge output produced by the pure FCIS core.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoreBridgeTree {
    pub index: StoreIndexV1,
    pub objects: Vec<StoreObjectV1>,
    pub manifest_blake3: Blake3Hex32,
}

/// Summary report returned after atomically exporting the bridge tree to `<out_dir>`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StoreBridgeExportReport {
    pub schema: String,
    pub data_dir: String,
    pub out_dir: String,
    pub index_path: String,
    pub objects_dir: String,
    pub count: usize,
    pub manifest_blake3: String,
    pub items: Vec<StoreIndexItemV1>,
}

/// Classify a committed slot's `(isa_required, execution_model)` into an honest
/// [`VerificationTier`] fail-closed.
pub fn classify_verification_tier(
    abi_id: &AbiId,
    isa_required: IsaTarget,
    execution_model: &str,
) -> Result<VerificationTier, StoreBridgeError> {
    if execution_model.is_empty() || execution_model == "noble_region_machine" {
        return Err(StoreBridgeError::UnverifiedSlot {
            abi_id: abi_id.to_hex(),
            detail: format!(
                "model-only or empty execution_model `{execution_model}` is forbidden from verified export"
            ),
        });
    }
    match isa_required {
        IsaTarget::X86_64Baseline
        | IsaTarget::X86_64Avx2
        | IsaTarget::X86_64Avx512
        | IsaTarget::Aarch64 => match execution_model {
            "x86_64_store_world" | "x86_64_regalloc_linked" | "x86_64_native_admitted" => {
                Ok(VerificationTier::T1NativeBytes)
            }
            other => Err(StoreBridgeError::UnverifiedSlot {
                abi_id: abi_id.to_hex(),
                detail: format!(
                    "unrecognized native execution_model `{other}` for ISA `{}`",
                    isa_required.as_str()
                ),
            }),
        },
        IsaTarget::Wasm32 => Ok(VerificationTier::T2PortableBytecode),
    }
}

fn object_rel_path(artifact_blake3: &str) -> String {
    format!("store/objects/{artifact_blake3}.json")
}

fn hash_store_object_into(hasher: &mut blake3::Hasher, obj: &StoreObjectV1) {
    let StoreObjectV1 {
        schema,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        bundle_hash,
        isa_required,
        execution_model,
        verification_tier,
        step_bound,
        stack_bytes,
        artifact_len,
        slot_receipt_blake3,
        provenance_verified,
    } = obj;
    for field in [
        schema.as_str(),
        spec_id.as_str(),
        contract_id.as_str(),
        abi_id.as_str(),
        artifact_blake3.as_str(),
        bundle_hash.as_str(),
        isa_required.as_str(),
        execution_model.as_str(),
        verification_tier.as_str(),
        slot_receipt_blake3.as_str(),
    ] {
        hasher.update(&(field.len() as u64).to_le_bytes());
        hasher.update(field.as_bytes());
    }
    hasher.update(&step_bound.to_le_bytes());
    hasher.update(&stack_bytes.to_le_bytes());
    hasher.update(&(*artifact_len as u64).to_le_bytes());
    hasher.update(&[u8::from(*provenance_verified)]);
}

fn compute_bridge_manifest_blake3(objects: &[StoreObjectV1]) -> Blake3Hex32 {
    let mut hasher = blake3::Hasher::new();
    hasher.update(STORE_BRIDGE_MANIFEST_DOMAIN);
    hasher.update(&(objects.len() as u64).to_le_bytes());
    for obj in objects {
        hash_store_object_into(&mut hasher, obj);
    }
    Blake3Hex32::from_bytes(*hasher.finalize().as_bytes())
}

fn sort_key_of_object(obj: &StoreObjectV1) -> (&str, &str, &str, &str) {
    (
        obj.spec_id.as_str(),
        obj.contract_id.as_str(),
        obj.abi_id.as_str(),
        obj.artifact_blake3.as_str(),
    )
}

fn sort_key_of_item(item: &StoreIndexItemV1) -> (&str, &str, &str, &str) {
    (
        item.spec_id.as_str(),
        item.contract_id.as_str(),
        item.abi_id.as_str(),
        item.artifact_blake3.as_str(),
    )
}

/// Pure FCIS core: recompute EVERY BLAKE3 digest from raw bytes, verify 4-layer identity
/// parity between each committed slot receipt and its raw `ImplBundle`, classify its
/// honest [`VerificationTier`], sort deterministically by
/// `(spec_id, contract_id, abi_id, artifact_blake3)`, and return the complete bridge tree.
///
/// Zero filesystem I/O, zero ambient clock, zero `..` struct wildcards.
pub fn verify_and_build_bridge_tree(
    inputs: &[VerifiedBridgeSlotInput],
) -> Result<StoreBridgeTree, StoreBridgeError> {
    if inputs.len() > MAX_STORE_BRIDGE_ITEMS {
        return Err(StoreBridgeError::CapacityExceeded {
            actual: inputs.len(),
            max: MAX_STORE_BRIDGE_ITEMS,
        });
    }

    let mut objects: Vec<StoreObjectV1> = Vec::with_capacity(inputs.len());
    let mut seen_objects_by_artifact: BTreeMap<String, StoreObjectV1> = BTreeMap::new();

    for input in inputs {
        let VerifiedBridgeSlotInput {
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            bundle_hash,
            wire_blob_hash,
            isa_required,
            execution_model,
            slot_receipt_blake3,
            step_bound,
            stack_bytes,
            artifact_len,
            raw_artifact_bytes,
            raw_bundle_bytes,
        } = input;

        let abi_hex = abi_id.to_hex();

        if *step_bound == u64::MAX || *stack_bytes == 0 || *stack_bytes == u64::MAX {
            return Err(StoreBridgeError::UnverifiedSlot {
                abi_id: abi_hex,
                detail: format!(
                    "invalid proven bounds (step_bound={step_bound}, stack_bytes={stack_bytes})"
                ),
            });
        }
        if *artifact_len == 0
            || *artifact_len > MAX_ARTIFACT_BYTES
            || raw_artifact_bytes.len() != *artifact_len
        {
            return Err(StoreBridgeError::ArtifactHashMismatch {
                abi_id: abi_hex,
                expected: artifact_blake3.to_hex(),
                actual: Blake3Hex32::of_bytes(raw_artifact_bytes).to_hex(),
            });
        }

        // 1. Recompute artifact BLAKE3 directly from raw artifact bytes on disk.
        let recomputed_artifact = Blake3Hex32::of_bytes(raw_artifact_bytes);
        if &recomputed_artifact != artifact_blake3 {
            return Err(StoreBridgeError::ArtifactHashMismatch {
                abi_id: abi_hex,
                expected: artifact_blake3.to_hex(),
                actual: recomputed_artifact.to_hex(),
            });
        }

        // 2. Recompute raw wire-blob BLAKE3 directly from raw blob bytes on disk.
        if raw_bundle_bytes.is_empty() || raw_bundle_bytes.len() > MAX_BUNDLE_BYTES {
            return Err(StoreBridgeError::CorruptBundle {
                abi_id: abi_hex,
                bundle_hash: bundle_hash.to_hex(),
                detail: format!(
                    "raw bundle blob length {} outside 1..={MAX_BUNDLE_BYTES}",
                    raw_bundle_bytes.len()
                ),
            });
        }
        let recomputed_wire_blob = BundleHash::of_bytes(raw_bundle_bytes);
        if &recomputed_wire_blob != wire_blob_hash {
            return Err(StoreBridgeError::BlobHashMismatch {
                abi_id: abi_hex,
                expected: wire_blob_hash.to_hex(),
                actual: recomputed_wire_blob.to_hex(),
            });
        }

        // 3. Parse and self-verify raw ImplBundle bytes (recomputes bundle artifact_blake3 & semantic bundle_blake3).
        let bundle = ImplBundle::from_wire_bytes(raw_bundle_bytes).map_err(|err| {
            StoreBridgeError::CorruptBundle {
                abi_id: abi_hex.clone(),
                bundle_hash: bundle_hash.to_hex(),
                detail: err.to_string(),
            }
        })?;

        // 4. Verify exact 4-layer identity + raw artifact byte parity between slot receipt & bundle.
        if bundle.spec_id() != spec_id {
            return Err(StoreBridgeError::IdentityMismatch {
                abi_id: abi_hex,
                detail: format!(
                    "spec_id mismatch: slot {}, bundle {}",
                    spec_id.to_hex(),
                    bundle.spec_id().to_hex()
                ),
            });
        }
        if bundle.contract_id() != contract_id {
            return Err(StoreBridgeError::IdentityMismatch {
                abi_id: abi_hex,
                detail: format!(
                    "contract_id mismatch: slot {}, bundle {}",
                    contract_id.to_hex(),
                    bundle.contract_id().to_hex()
                ),
            });
        }
        if bundle.abi_id() != abi_id {
            return Err(StoreBridgeError::IdentityMismatch {
                abi_id: abi_hex,
                detail: format!(
                    "abi_id mismatch: slot {}, bundle {}",
                    abi_id.to_hex(),
                    bundle.abi_id().to_hex()
                ),
            });
        }
        if bundle.artifact_blake3() != artifact_blake3 {
            return Err(StoreBridgeError::ArtifactHashMismatch {
                abi_id: abi_hex,
                expected: artifact_blake3.to_hex(),
                actual: bundle.artifact_blake3().to_hex(),
            });
        }
        if bundle.bundle_blake3() != bundle_hash {
            return Err(StoreBridgeError::BlobHashMismatch {
                abi_id: abi_hex,
                expected: bundle_hash.to_hex(),
                actual: bundle.bundle_blake3().to_hex(),
            });
        }
        if bundle.artifact_bytes() != raw_artifact_bytes.as_slice() {
            return Err(StoreBridgeError::ArtifactHashMismatch {
                abi_id: abi_hex,
                expected: artifact_blake3.to_hex(),
                actual: Blake3Hex32::of_bytes(bundle.artifact_bytes()).to_hex(),
            });
        }
        if bundle.isa_required() != *isa_required {
            return Err(StoreBridgeError::IdentityMismatch {
                abi_id: abi_hex,
                detail: format!(
                    "isa_required mismatch: slot {}, bundle {}",
                    isa_required.as_str(),
                    bundle.isa_required().as_str()
                ),
            });
        }
        if *step_bound > bundle.claimed_step_bound() || *stack_bytes > bundle.claimed_stack_bytes() {
            return Err(StoreBridgeError::UnverifiedSlot {
                abi_id: abi_hex,
                detail: format!(
                    "proven bounds ({step_bound}, {stack_bytes}) exceed bundle claims ({}, {})",
                    bundle.claimed_step_bound(),
                    bundle.claimed_stack_bytes()
                ),
            });
        }

        // 5. Honest verification tier classification (rejects model-only / unrecognized models).
        let verification_tier = classify_verification_tier(abi_id, *isa_required, execution_model)?;

        let obj = StoreObjectV1 {
            schema: STORE_OBJECT_SCHEMA_V1.to_string(),
            spec_id: spec_id.to_hex(),
            contract_id: contract_id.to_hex(),
            abi_id: abi_hex,
            artifact_blake3: recomputed_artifact.to_hex(),
            bundle_hash: bundle.bundle_blake3().to_hex(),
            isa_required: *isa_required,
            execution_model: execution_model.clone(),
            verification_tier,
            step_bound: *step_bound,
            stack_bytes: *stack_bytes,
            artifact_len: *artifact_len,
            slot_receipt_blake3: slot_receipt_blake3.to_hex(),
            provenance_verified: true,
        };

        if let Some(existing) = seen_objects_by_artifact.get(&obj.artifact_blake3) {
            if existing != &obj {
                return Err(StoreBridgeError::ConflictingObject {
                    artifact_blake3: obj.artifact_blake3.clone(),
                    detail: format!(
                        "conflicting slot metadata for artifact {} (existing abi={}, incoming abi={})",
                        obj.artifact_blake3, existing.abi_id, obj.abi_id
                    ),
                });
            }
            continue;
        }
        seen_objects_by_artifact.insert(obj.artifact_blake3.clone(), obj.clone());
        objects.push(obj);
    }

    objects.sort_by(|a, b| sort_key_of_object(a).cmp(&sort_key_of_object(b)));

    let mut items = Vec::with_capacity(objects.len());
    for obj in &objects {
        let StoreObjectV1 {
            schema: _,
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            bundle_hash,
            isa_required: _,
            execution_model: _,
            verification_tier,
            step_bound,
            stack_bytes,
            artifact_len: _,
            slot_receipt_blake3: _,
            provenance_verified,
        } = obj;
        items.push(StoreIndexItemV1 {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            artifact_blake3: artifact_blake3.clone(),
            bundle_hash: bundle_hash.clone(),
            verification_tier: *verification_tier,
            step_bound: *step_bound,
            stack_bytes: *stack_bytes,
            provenance_verified: *provenance_verified,
            object_path: object_rel_path(artifact_blake3),
        });
    }

    let manifest_blake3 = compute_bridge_manifest_blake3(&objects);
    let index = StoreIndexV1 {
        schema: STORE_INDEX_SCHEMA_V1.to_string(),
        count: items.len(),
        items,
    };

    Ok(StoreBridgeTree {
        index,
        objects,
        manifest_blake3,
    })
}

/// Pure FCIS verifier for an already-serialized static-mirror bridge tree.
///
/// Rejects duplicate JSON keys, unknown fields, wrong schema tags, count mismatches,
/// unsorted items, missing objects, unverified entries, and any field discrepancy between
/// `store/index.json` and `store/objects/<artifact_blake3>.json`.
pub fn verify_exported_bridge_tree(
    index_json: &[u8],
    object_files: &BTreeMap<String, Vec<u8>>,
) -> Result<StoreBridgeTree, StoreBridgeError> {
    reject_duplicate_json_keys(index_json)
        .map_err(|e| StoreBridgeError::InvalidExport(format!("store/index.json: {e}")))?;
    let index: StoreIndexV1 = serde_json::from_slice(index_json)
        .map_err(|e| StoreBridgeError::InvalidExport(format!("parse store/index.json: {e}")))?;

    let StoreIndexV1 {
        schema,
        count,
        items,
    } = &index;
    if schema != STORE_INDEX_SCHEMA_V1 {
        return Err(StoreBridgeError::InvalidExport(format!(
            "unexpected store/index.json schema `{schema}` (expected `{STORE_INDEX_SCHEMA_V1}`)"
        )));
    }
    if *count != items.len() {
        return Err(StoreBridgeError::InvalidExport(format!(
            "store/index.json count ({count}) != items.len() ({})",
            items.len()
        )));
    }
    if items.len() > MAX_STORE_BRIDGE_ITEMS {
        return Err(StoreBridgeError::CapacityExceeded {
            actual: items.len(),
            max: MAX_STORE_BRIDGE_ITEMS,
        });
    }

    let mut objects = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        if idx > 0 && sort_key_of_item(&items[idx - 1]) >= sort_key_of_item(item) {
            return Err(StoreBridgeError::InvalidExport(
                "store/index.json items are not strictly sorted by (spec_id, contract_id, abi_id, artifact_blake3)"
                    .to_string(),
            ));
        }

        let StoreIndexItemV1 {
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            bundle_hash,
            verification_tier,
            step_bound,
            stack_bytes,
            provenance_verified,
            object_path,
        } = item;

        let _ = SpecId::parse_hex(spec_id)
            .map_err(|e| StoreBridgeError::InvalidExport(format!("invalid spec_id: {e}")))?;
        let _ = ContractId::parse_hex(contract_id)
            .map_err(|e| StoreBridgeError::InvalidExport(format!("invalid contract_id: {e}")))?;
        let parsed_abi = AbiId::parse_hex(abi_id)
            .map_err(|e| StoreBridgeError::InvalidExport(format!("invalid abi_id: {e}")))?;
        let _ = Blake3Hex32::parse_hex(artifact_blake3).map_err(|e| {
            StoreBridgeError::InvalidExport(format!("invalid artifact_blake3: {e}"))
        })?;
        let _ = BundleHash::parse_hex(bundle_hash)
            .map_err(|e| StoreBridgeError::InvalidExport(format!("invalid bundle_hash: {e}")))?;

        if !*provenance_verified {
            return Err(StoreBridgeError::UnverifiedSlot {
                abi_id: abi_id.clone(),
                detail: "index item has provenance_verified == false".to_string(),
            });
        }
        let expected_rel = object_rel_path(artifact_blake3);
        if object_path != &expected_rel {
            return Err(StoreBridgeError::InvalidExport(format!(
                "object_path `{object_path}` != expected `{expected_rel}`"
            )));
        }

        let Some(raw_obj) = object_files.get(artifact_blake3) else {
            return Err(StoreBridgeError::InvalidExport(format!(
                "missing exported object file `{expected_rel}`"
            )));
        };
        reject_duplicate_json_keys(raw_obj)
            .map_err(|e| StoreBridgeError::InvalidExport(format!("{expected_rel}: {e}")))?;
        let obj: StoreObjectV1 = serde_json::from_slice(raw_obj)
            .map_err(|e| StoreBridgeError::InvalidExport(format!("parse {expected_rel}: {e}")))?;

        let StoreObjectV1 {
            schema: obj_schema,
            spec_id: obj_spec,
            contract_id: obj_contract,
            abi_id: obj_abi,
            artifact_blake3: obj_artifact,
            bundle_hash: obj_bundle,
            isa_required: obj_isa,
            execution_model: obj_exec_model,
            verification_tier: obj_tier,
            step_bound: obj_step,
            stack_bytes: obj_stack,
            artifact_len: obj_art_len,
            slot_receipt_blake3: obj_receipt,
            provenance_verified: obj_prov,
        } = &obj;

        if obj_schema != STORE_OBJECT_SCHEMA_V1 {
            return Err(StoreBridgeError::InvalidExport(format!(
                "{expected_rel}: unexpected schema `{obj_schema}`"
            )));
        }
        let _ = Blake3Hex32::parse_hex(obj_receipt).map_err(|e| {
            StoreBridgeError::InvalidExport(format!("{expected_rel}: invalid slot_receipt_blake3: {e}"))
        })?;
        let expected_tier = classify_verification_tier(&parsed_abi, *obj_isa, obj_exec_model)?;
        if obj_spec != spec_id
            || obj_contract != contract_id
            || obj_abi != abi_id
            || obj_artifact != artifact_blake3
            || obj_bundle != bundle_hash
            || obj_tier != verification_tier
            || *obj_tier != expected_tier
            || obj_step != step_bound
            || obj_stack != stack_bytes
            || *obj_art_len == 0
            || *obj_art_len > MAX_ARTIFACT_BYTES
            || !*obj_prov
        {
            return Err(StoreBridgeError::InvalidExport(format!(
                "{expected_rel}: object metadata disagrees with store/index.json"
            )));
        }
        objects.push(obj);
    }

    let manifest_blake3 = compute_bridge_manifest_blake3(&objects);
    Ok(StoreBridgeTree {
        index,
        objects,
        manifest_blake3,
    })
}

fn read_checked_regular_file(
    path: &Path,
    max_bytes: usize,
) -> Result<Vec<u8>, StoreBridgeError> {
    read_regular_file_nofollow(path, max_bytes).map_err(|err| match err {
        ReadRegularFileError::SymlinkAttack(msg) => StoreBridgeError::Io(msg),
        ReadRegularFileError::Other => StoreBridgeError::Io(format!(
            "failed reading regular file `{}` (cap {max_bytes} bytes)",
            path.display()
        )),
    })
}

fn read_slot_inputs_from_data_dir(
    data_dir: &Path,
) -> Result<(DataDirLayout, Vec<VerifiedBridgeSlotInput>), StoreBridgeError> {
    let layout = DataDirLayout::open(data_dir.to_path_buf())
        .map_err(|e| StoreBridgeError::Io(format!("open data_dir `{}`: {e}", data_dir.display())))?;
    let blobs = DiskBlobStore::open(layout.blobs_dir().to_path_buf())
        .map_err(|e| StoreBridgeError::Io(format!("open blobs dir: {e}")))?;
    let slots = AtomicFsSlotTable::new(layout.slots_dir().to_path_buf())
        .map_err(|e| StoreBridgeError::Io(format!("open slots dir: {e}")))?;

    let recovery = slots
        .recover_slot_dir()
        .map_err(|e| StoreBridgeError::Io(format!("recover slots dir: {e}")))?;
    if !recovery.torn_slot_files.is_empty() {
        let torn_paths = recovery
            .torn_slot_files
            .iter()
            .map(|p| p.display().to_string())
            .collect();
        return Err(StoreBridgeError::TornOrCorruptSlot { torn_paths });
    }
    if recovery.valid_committed_slots.len() > MAX_STORE_BRIDGE_ITEMS {
        return Err(StoreBridgeError::CapacityExceeded {
            actual: recovery.valid_committed_slots.len(),
            max: MAX_STORE_BRIDGE_ITEMS,
        });
    }

    // Verify EVERY on-disk blob in `<data_dir>/blobs/` against its content-addressed filename
    // digest, and index valid `ImplBundle` wire payloads by their canonical `bundle_blake3`.
    // Any corrupt/tampered blob on disk fails closed immediately!
    let blob_hashes = blobs
        .list_blob_hashes()
        .map_err(|e| StoreBridgeError::Io(format!("list blobs: {e}")))?;
    let mut blobs_by_bundle_digest: BTreeMap<BundleHash, (BundleHash, Vec<u8>)> = BTreeMap::new();
    for wire_hash in blob_hashes {
        let blob_path = blobs.blob_path(&wire_hash);
        let raw_bytes = read_checked_regular_file(&blob_path, MAX_BUNDLE_BYTES)?;
        let actual_wire_hash = BundleHash::of_bytes(&raw_bytes);
        if actual_wire_hash != wire_hash {
            return Err(StoreBridgeError::BlobHashMismatch {
                abi_id: "store-blobs".to_string(),
                expected: wire_hash.to_hex(),
                actual: actual_wire_hash.to_hex(),
            });
        }
        if let Ok(parsed_bundle) = ImplBundle::from_wire_bytes(&raw_bytes) {
            blobs_by_bundle_digest.insert(
                parsed_bundle.bundle_blake3().clone(),
                (wire_hash, raw_bytes),
            );
        }
    }

    let mut inputs = Vec::with_capacity(recovery.valid_committed_slots.len());
    for committed in recovery.valid_committed_slots {
        let CommittedSlotRecord {
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            bundle_blake3,
            isa_required,
            execution_model,
            checker_digest: _,
            capability_blake3: _,
            layout_binding_blake3: _,
            slot_receipt_blake3,
            artifact_path,
            receipt_path: _,
            step_bound,
            stack_bytes,
            artifact_len,
            target_offset: _,
        } = committed;

        let raw_artifact_bytes = read_checked_regular_file(&artifact_path, MAX_ARTIFACT_BYTES)?;

        let Some((wire_blob_hash, raw_bundle_bytes)) =
            blobs_by_bundle_digest.get(&bundle_blake3).cloned()
        else {
            return Err(StoreBridgeError::MissingBlob {
                abi_id: abi_id.to_hex(),
                bundle_hash: bundle_blake3.to_hex(),
            });
        };

        inputs.push(VerifiedBridgeSlotInput {
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            bundle_hash: bundle_blake3,
            wire_blob_hash,
            isa_required,
            execution_model,
            slot_receipt_blake3,
            step_bound,
            stack_bytes,
            artifact_len,
            raw_artifact_bytes,
            raw_bundle_bytes,
        });
    }

    Ok((layout, inputs))
}

/// Thin imperative shell: verify every committed slot + raw artifact + raw bundle blob
/// under `data_dir`, then atomically write `<out_dir>/store/objects/<artifact_blake3>.json`
/// and `<out_dir>/store/index.json` (`noble-content-store/v1`).
///
/// Fails closed BEFORE writing any output files if ANY slot is torn, tampered, unverified,
/// or missing its underlying bundle blob.
pub fn export_store_bridge(
    data_dir: &Path,
    out_dir: &Path,
) -> Result<StoreBridgeExportReport, StoreBridgeError> {
    let (layout, inputs) = read_slot_inputs_from_data_dir(data_dir)?;
    let tree = verify_and_build_bridge_tree(&inputs)?;

    let verified_out = ensure_hardened_dir(out_dir)
        .map_err(|e| StoreBridgeError::Io(format!("prepare out_dir `{}`: {e}", out_dir.display())))?;
    let store_dir = ensure_hardened_dir(&verified_out.join("store"))
        .map_err(|e| StoreBridgeError::Io(format!("prepare store dir: {e}")))?;
    let objects_dir = ensure_hardened_dir(&store_dir.join("objects"))
        .map_err(|e| StoreBridgeError::Io(format!("prepare store/objects dir: {e}")))?;

    for obj in &tree.objects {
        let obj_path = objects_dir.join(format!("{}.json", obj.artifact_blake3));
        let mut bytes = serde_json::to_vec_pretty(obj)
            .map_err(|e| StoreBridgeError::Io(format!("serialize store object: {e}")))?;
        bytes.push(b'\n');
        write_file_atomic_nofollow(&obj_path, &bytes).map_err(|e| {
            StoreBridgeError::Io(format!("write `{}`: {e}", obj_path.display()))
        })?;
    }

    let index_path = store_dir.join("index.json");
    let mut index_bytes = serde_json::to_vec_pretty(&tree.index)
        .map_err(|e| StoreBridgeError::Io(format!("serialize store/index.json: {e}")))?;
    index_bytes.push(b'\n');
    write_file_atomic_nofollow(&index_path, &index_bytes).map_err(|e| {
        StoreBridgeError::Io(format!("write `{}`: {e}", index_path.display()))
    })?;

    Ok(StoreBridgeExportReport {
        schema: STORE_INDEX_SCHEMA_V1.to_string(),
        data_dir: layout.root_dir().display().to_string(),
        out_dir: verified_out.display().to_string(),
        index_path: index_path.display().to_string(),
        objects_dir: objects_dir.display().to_string(),
        count: tree.index.count,
        manifest_blake3: tree.manifest_blake3.to_hex(),
        items: tree.index.items,
    })
}

/// Read back and fail-closed verify an exported static-mirror directory `<out_dir>/store/`.
pub fn verify_store_bridge_dir(out_dir: &Path) -> Result<StoreBridgeTree, StoreBridgeError> {
    let store_dir = out_dir.join("store");
    let objects_dir = store_dir.join("objects");
    verify_existing_dir_no_symlinks(&store_dir)
        .map_err(|e| StoreBridgeError::InvalidExport(format!("verify store dir: {e}")))?;
    verify_existing_dir_no_symlinks(&objects_dir)
        .map_err(|e| StoreBridgeError::InvalidExport(format!("verify store/objects dir: {e}")))?;

    let index_path = store_dir.join("index.json");
    let index_bytes = read_checked_regular_file(&index_path, MAX_STORE_INDEX_JSON_BYTES)?;
    reject_duplicate_json_keys(&index_bytes)
        .map_err(|e| StoreBridgeError::InvalidExport(format!("store/index.json: {e}")))?;
    let preliminary: StoreIndexV1 = serde_json::from_slice(&index_bytes)
        .map_err(|e| StoreBridgeError::InvalidExport(format!("parse store/index.json: {e}")))?;

    let mut object_files: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    for item in &preliminary.items {
        let _ = Blake3Hex32::parse_hex(&item.artifact_blake3).map_err(|e| {
            StoreBridgeError::InvalidExport(format!("invalid artifact_blake3 in index: {e}"))
        })?;
        let obj_path = objects_dir.join(format!("{}.json", item.artifact_blake3));
        let obj_bytes = read_checked_regular_file(&obj_path, MAX_STORE_OBJECT_JSON_BYTES)?;
        object_files.insert(item.artifact_blake3.clone(), obj_bytes);
    }

    verify_exported_bridge_tree(&index_bytes, &object_files)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::{
        AdmissionReceipt, BlobStorePort, CalleeBindingParams, CalleeBindingRecord,
        CertifiedCheckerMetadata, ImplBundleParams, PeakStackBinding, SlotTablePort,
        VerifiedImplSlot,
    };
    use noble_verify_core::evidence::{
        AdapterSoundnessMeta, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
        EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities, ExecutionModel,
        ProofScope, PropertyStatus, ReleaseProfile, ResearchEvidence, ResourceObserverKind,
        SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef,
    };
    use noble_verify_core::resource_bound::{
        AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceEvidence, ResourceUnit,
    };
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    static BRIDGE_TEST_SEQ: AtomicU64 = AtomicU64::new(1);

    fn temp_dir(label: &str) -> PathBuf {
        let seq = BRIDGE_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-store-bridge-{label}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    fn mint_test_receipt(bundle: &ImplBundle) -> AdmissionReceipt {
        let checker = *blake3::hash(b"bridge-test-checker").as_bytes();
        let policy = ConsumerAdmissionPolicy::strict(checker).unwrap();
        let dom = InputDomain::new("unit", BTreeMap::new()).unwrap();
        let step_b = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            dom.clone(),
            BoundExpr::Const(bundle.claimed_step_bound()),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::InclusiveNativeInsnCount,
            "BridgeTest.step",
        )
        .unwrap();
        let stack_b = ProvenBound::new(
            ResourceUnit::StackBytes,
            dom,
            BoundExpr::Const(bundle.claimed_stack_bytes()),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::StaticPeakStackBytes,
            "BridgeTest.stack",
        )
        .unwrap();
        let thm = |n: &str| {
            TheoremRef::new("BridgeTest", n, *blake3::hash(n.as_bytes()).as_bytes()).unwrap()
        };
        let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
        let auth = policy
            .mint_verified_authority(*blake3::hash(bundle.artifact_bytes()).as_bytes())
            .unwrap();
        let ev = ResearchEvidence::new(
            EvidenceIdentities {
                kernel_name: "bridge_test".to_string(),
                artifact_blake3: *bundle.artifact_blake3().as_bytes(),
                source_ssa_blake3: *blake3::hash(b"bridge_ssa").as_bytes(),
                spec_id: Some(spec_bytes),
                checker_digest: checker,
                statement_authority: auth,
            },
            ExecutionModel::X86_64StoreWorld,
            ProofScope::UnboundedSymbolic,
            AdapterSoundnessMeta {
                stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
                entry_precondition: EntryPreconditionWitness::Inhabited(thm("entry")),
                resource_observer: ResourceObserverKind::ConcreteComputable,
            },
            EstablishedProperties {
                return_value: PropertyStatus::Established(thm("ret")),
                final_memory: CallerVisibleMemoryObligations {
                    output_bytes_match_source: PropertyStatus::Established(thm("out")),
                    preservation_outside_write_footprint: PropertyStatus::Established(thm("pres")),
                    private_frame_extent: PropertyStatus::Established(thm("frame")),
                    stack_safety: PropertyStatus::Established(thm("ss")),
                    return_slot_integrity: PropertyStatus::Established(thm("rs")),
                    region_frame_disjointness: PropertyStatus::Established(thm("rd")),
                    stack_bound: PropertyStatus::Established(stack_b.clone()),
                },
                spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                    spec_id: spec_bytes,
                    behavioral_spec_ref: thm("spec"),
                }),
                termination: PropertyStatus::Established(thm("term")),
                execution_bound: ResourceEvidence::proven(step_b),
                access_safety: PropertyStatus::Established(thm("acc")),
                abi_restoration: PropertyStatus::Established(thm("abi")),
                leakage: None,
            },
        )
        .unwrap();
        let cap = policy.authorize(&ev, ReleaseProfile::CallableCallee).unwrap();
        let binding = CalleeBindingRecord::new(CalleeBindingParams {
            entry_precondition: "SWEntryPreSat".to_string(),
            target_offset: 0,
            callee_bytes_blake3: bundle.artifact_blake3().clone(),
            contract_id: bundle.contract_id().clone(),
            exec_fn: "ExecStoreWorldLinked".to_string(),
            peak_stack_fn: PeakStackBinding::new("peakStack", bundle.claimed_stack_bytes())
                .unwrap(),
            transitive_deps: Vec::new(),
        })
        .unwrap();
        AdmissionReceipt::from_capability(
            &cap,
            CertifiedCheckerMetadata {
                spec_id: bundle.spec_id().clone(),
                contract_id: bundle.contract_id().clone(),
                abi_id: bundle.abi_id().clone(),
                bundle_blake3: bundle.bundle_blake3().clone(),
                required_isa: bundle.isa_required(),
                proven_stack_bound: stack_b,
                callee_binding: binding,
                checker_summary: "bridge-unit-ok".to_string(),
            },
        )
        .unwrap()
    }

    fn make_bundle(tag: &[u8], bytes: &[u8], step: u64, stack: u64) -> ImplBundle {
        let mut s_tag = b"spec-".to_vec();
        s_tag.extend_from_slice(tag);
        let mut c_tag = b"contract-".to_vec();
        c_tag.extend_from_slice(tag);
        let mut a_tag = b"abi-".to_vec();
        a_tag.extend_from_slice(tag);
        ImplBundle::build(ImplBundleParams {
            spec_id: SpecId::from_digest(Blake3Hex32::of_bytes(&s_tag)),
            contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(&c_tag)),
            abi_id: AbiId::from_digest(Blake3Hex32::of_bytes(&a_tag)),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: step,
            claimed_stack_bytes: stack,
            artifact_bytes: bytes.to_vec(),
            witness_payload: "HONEST_OK".to_string(),
        })
        .unwrap()
    }

    fn make_input(bundle: &ImplBundle) -> VerifiedBridgeSlotInput {
        let raw_bundle = bundle.to_wire_bytes().unwrap();
        VerifiedBridgeSlotInput {
            spec_id: bundle.spec_id().clone(),
            contract_id: bundle.contract_id().clone(),
            abi_id: bundle.abi_id().clone(),
            artifact_blake3: bundle.artifact_blake3().clone(),
            bundle_hash: bundle.bundle_blake3().clone(),
            wire_blob_hash: BundleHash::of_bytes(&raw_bundle),
            isa_required: bundle.isa_required(),
            execution_model: "x86_64_store_world".to_string(),
            slot_receipt_blake3: Blake3Hex32::of_bytes(b"slot-receipt"),
            step_bound: bundle.claimed_step_bound(),
            stack_bytes: bundle.claimed_stack_bytes(),
            artifact_len: bundle.artifact_bytes().len(),
            raw_artifact_bytes: bundle.artifact_bytes().to_vec(),
            raw_bundle_bytes: raw_bundle,
        }
    }

    #[test]
    fn pure_fcis_bridge_sorts_deterministically_and_rejects_tamper() {
        let b_a = make_bundle(b"alpha", b"\x31\xc0\xc3", 40, 32);
        let b_b = make_bundle(b"beta", b"\x48\x31\xc0\xc3", 25, 48);
        let in_a = make_input(&b_a);
        let in_b = make_input(&b_b);

        let tree_ab = verify_and_build_bridge_tree(&[in_a.clone(), in_b.clone()]).expect("build ab");
        let tree_ba = verify_and_build_bridge_tree(&[in_b.clone(), in_a.clone()]).expect("build ba");
        assert_eq!(tree_ab.index, tree_ba.index);
        assert_eq!(tree_ab.objects, tree_ba.objects);
        assert_eq!(tree_ab.manifest_blake3, tree_ba.manifest_blake3);
        assert_eq!(tree_ab.index.schema, STORE_INDEX_SCHEMA_V1);
        assert_eq!(tree_ab.index.count, 2);

        // Negative 1: 1-bit flip in raw artifact bytes -> E_STORE_BRIDGE_ARTIFACT_HASH_MISMATCH
        let mut bad_art = in_a.clone();
        bad_art.raw_artifact_bytes[0] ^= 0x01;
        let err_art = verify_and_build_bridge_tree(&[bad_art]).expect_err("tampered artifact");
        assert_eq!(err_art.code(), E_STORE_BRIDGE_ARTIFACT_HASH_MISMATCH);

        // Negative 2: 1-bit flip in raw bundle bytes -> E_STORE_BRIDGE_BLOB_HASH_MISMATCH
        let mut bad_blob = in_a.clone();
        bad_blob.raw_bundle_bytes[0] ^= 0x01;
        let err_blob = verify_and_build_bridge_tree(&[bad_blob]).expect_err("tampered blob");
        assert_eq!(err_blob.code(), E_STORE_BRIDGE_BLOB_HASH_MISMATCH);

        // Negative 3: Corrupt unparseable bundle bytes even with matching wire hash -> E_STORE_BRIDGE_CORRUPT_BUNDLE
        let mut bad_wire = in_a.clone();
        bad_wire.raw_bundle_bytes = b"not-a-valid-bundle".to_vec();
        bad_wire.wire_blob_hash = BundleHash::of_bytes(&bad_wire.raw_bundle_bytes);
        let err_wire = verify_and_build_bridge_tree(&[bad_wire]).expect_err("corrupt wire");
        assert_eq!(err_wire.code(), E_STORE_BRIDGE_CORRUPT_BUNDLE);

        // Negative 4: Model-only execution model -> E_STORE_BRIDGE_UNVERIFIED_SLOT
        let mut model_only = in_a.clone();
        model_only.execution_model = "noble_region_machine".to_string();
        let err_model = verify_and_build_bridge_tree(&[model_only]).expect_err("model only");
        assert_eq!(err_model.code(), E_STORE_BRIDGE_UNVERIFIED_SLOT);

        // Negative 5: Slot spec_id disagrees with bundle spec_id -> E_STORE_BRIDGE_IDENTITY_MISMATCH
        let mut bad_spec = in_a;
        bad_spec.spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"spoofed-spec"));
        let err_spec = verify_and_build_bridge_tree(&[bad_spec]).expect_err("spec mismatch");
        assert_eq!(err_spec.code(), E_STORE_BRIDGE_IDENTITY_MISMATCH);
    }

    #[test]
    fn disk_export_and_verify_roundtrip_plus_corrupt_blob_and_missing_blob_rejection() {
        let work = temp_dir("disk-roundtrip");
        let data_dir = work.join("data");
        let out_dir = work.join("site-out");

        let layout = DataDirLayout::open(data_dir.clone()).unwrap();
        let blobs = DiskBlobStore::open(layout.blobs_dir().to_path_buf()).unwrap();
        let mut slots = AtomicFsSlotTable::new(layout.slots_dir().to_path_buf()).unwrap();

        let bundle = make_bundle(b"chacha20", b"\x31\xc0\x90\xc3", 64, 48);
        let wire = bundle.to_wire_bytes().unwrap();
        let blob_hash = blobs.put_blob(&wire).unwrap();
        let receipt = mint_test_receipt(&bundle);
        let verified_slot = VerifiedImplSlot::admit(bundle.clone(), receipt, None).unwrap();
        slots.install_or_swap(verified_slot).unwrap();

        // 1. Honest export succeeds and passes full read-back verification.
        let report = export_store_bridge(&data_dir, &out_dir).expect("honest export");
        assert_eq!(report.schema, STORE_INDEX_SCHEMA_V1);
        assert_eq!(report.count, 1);
        let verified_tree = verify_store_bridge_dir(&out_dir).expect("verify exported dir");
        assert_eq!(verified_tree.manifest_blake3.to_hex(), report.manifest_blake3);
        assert_eq!(verified_tree.objects.len(), 1);
        assert!(verified_tree.objects[0].provenance_verified);
        assert_eq!(
            verified_tree.objects[0].verification_tier,
            VerificationTier::T1NativeBytes
        );

        // 2. Corrupt blob on disk -> export fails closed with E_STORE_BRIDGE_BLOB_HASH_MISMATCH
        //    and writes ZERO files into fresh out_dir_corrupt!
        let blob_path = blobs.blob_path(&blob_hash);
        let mut corrupted = fs::read(&blob_path).unwrap();
        corrupted[0] ^= 0xff;
        fs::write(&blob_path, &corrupted).unwrap();

        let out_corrupt = work.join("out-corrupt");
        let err_corrupt =
            export_store_bridge(&data_dir, &out_corrupt).expect_err("corrupt blob must fail");
        assert_eq!(err_corrupt.code(), E_STORE_BRIDGE_BLOB_HASH_MISMATCH);
        assert!(
            !out_corrupt.join("store/index.json").exists(),
            "failed export must not write partial store/index.json"
        );

        // 3. Missing blob on disk -> export fails closed with E_STORE_BRIDGE_MISSING_BLOB.
        fs::remove_file(&blob_path).unwrap();
        let out_missing = work.join("out-missing");
        let err_missing =
            export_store_bridge(&data_dir, &out_missing).expect_err("missing blob must fail");
        assert_eq!(err_missing.code(), E_STORE_BRIDGE_MISSING_BLOB);

        let _ = fs::remove_dir_all(&work);
    }
}
