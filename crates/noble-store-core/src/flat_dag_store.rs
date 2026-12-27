#![forbid(unsafe_code)]
//! Store-native `#![no_std]` + `alloc` Content-Addressed Flat Hash-Consed SSA DAG (`NFD1`)
//! persistence over [`SlotStoragePort`].
//!
//! Wires Noble's audited [`FlatDagArena`] directly into the zero-POSIX content-addressed store
//! (`InMemorySlotStorage` in `#![no_std]` and `LocalOfflineStore` under `std`):
//! - Canonical `NFD1` wire payloads are BLAKE3-hashed via [`Blake3Hex32::of_bytes`] and persisted
//!   strictly through [`SlotStoragePort::put_blob_verified`].
//! - Reads verify blob BLAKE3 integrity, decode `NFD1` fail-closed via
//!   [`FlatDagArena::decode_nfd1`], and enforce exact `arena.root_digest() == expected_root`.
//! - `NFD1` is strictly an IR/AST DAG encoding, NEVER an executable container (executables remain
//!   `.npkg` v3 only).

use alloc::format;
use alloc::string::ToString;

use noble_verify_ext::flat_ssa_dag::{DagDigest, FlatDagArena, ReconstructedStoreWorldProg};
use noble_verify_ext::noble_ssa_ast::ast::StoreWorldSsaProgram;
use noble_verify_ext::refinement_types::CanonicalRefinedType;

use crate::core::{Blake3Hex32, CoreError};
use crate::storage_port::{SlotStoragePort, StoreError};

/// Fail-closed error code returned when a requested `NFD1` CAS blob is absent from storage.
pub const E_FLAT_DAG_BLOB_NOT_FOUND: &str = "E_FLAT_DAG_BLOB_NOT_FOUND";

/// Fail-closed error code returned when a decoded `NFD1` arena's root digest disagrees with the
/// caller's expected [`DagDigest`].
pub const E_FLAT_DAG_ROOT_MISMATCH: &str = "E_FLAT_DAG_ROOT_MISMATCH";

/// Unforgeable receipt proving an `NFD1` [`FlatDagArena`] blob was canonically encoded,
/// BLAKE3-hashed, and persisted via [`SlotStoragePort::put_blob_verified`].
///
/// Private fields prevent external forgery (`ZERO` `Deserialize`, `ZERO` `Default`).
///
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::flat_dag_store::StoredFlatDagReceipt;
/// use noble_verify_ext::flat_ssa_dag::DagDigest;
///
/// fn forge(root_digest: DagDigest, wire_blob_blake3: Blake3Hex32) -> StoredFlatDagReceipt {
///     StoredFlatDagReceipt {
///         root_digest,
///         wire_blob_blake3,
///         wire_len: 48,
///         node_count: 1,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoredFlatDagReceipt {
    root_digest: DagDigest,
    wire_blob_blake3: Blake3Hex32,
    wire_len: usize,
    node_count: usize,
}

impl StoredFlatDagReceipt {
    /// Bottom-up BLAKE3 structural digest of the stored DAG root node.
    #[must_use]
    pub const fn root_digest(&self) -> DagDigest {
        self.root_digest
    }

    /// Content-addressed BLAKE3 digest of the canonical `NFD1` wire blob.
    #[must_use]
    pub const fn wire_blob_blake3(&self) -> &Blake3Hex32 {
        &self.wire_blob_blake3
    }

    /// Byte length of the canonical `NFD1` wire payload persisted in storage.
    #[must_use]
    pub const fn wire_len(&self) -> usize {
        self.wire_len
    }

    /// Number of hash-consed nodes in the persisted [`FlatDagArena`].
    #[must_use]
    pub const fn node_count(&self) -> usize {
        self.node_count
    }
}

/// Encode `arena` into canonical `NFD1` wire bytes and persist it into `storage` under its
/// content-addressed BLAKE3 digest via [`SlotStoragePort::put_blob_verified`].
pub fn put_flat_dag<S: SlotStoragePort>(
    storage: &mut S,
    arena: &FlatDagArena,
) -> Result<StoredFlatDagReceipt, StoreError> {
    let bytes = arena
        .encode_nfd1()
        .map_err(|err| StoreError::Storage(err.to_string()))?;
    let wire_blob_blake3 = Blake3Hex32::of_bytes(&bytes);
    storage.put_blob_verified(&wire_blob_blake3, &bytes)?;
    Ok(StoredFlatDagReceipt {
        root_digest: arena.root_digest(),
        wire_blob_blake3,
        wire_len: bytes.len(),
        node_count: arena.node_count(),
    })
}

/// Fetch an `NFD1` blob from `storage` by `wire_blob_blake3`, verify blob integrity, decode
/// fail-closed via [`FlatDagArena::decode_nfd1`], and assert exact `root_digest == expected_root`.
pub fn get_flat_dag<S: SlotStoragePort>(
    storage: &S,
    wire_blob_blake3: &Blake3Hex32,
    expected_root: DagDigest,
) -> Result<FlatDagArena, StoreError> {
    let bytes = match storage.get_blob(wire_blob_blake3) {
        Ok(Some(raw)) => raw,
        Ok(None) => {
            return Err(StoreError::Storage(format!(
                "{E_FLAT_DAG_BLOB_NOT_FOUND}: NFD1 blob `{}` not found in storage",
                wire_blob_blake3.to_hex()
            )));
        }
        Err(StoreError::Core(CoreError::BundleHashMismatch { expected, actual })) => {
            return Err(StoreError::BlobDigestMismatch {
                expected: Blake3Hex32::parse_hex(&expected)?,
                actual: Blake3Hex32::parse_hex(&actual)?,
            });
        }
        Err(err) => return Err(err),
    };

    let actual_blob = Blake3Hex32::of_bytes(&bytes);
    if &actual_blob != wire_blob_blake3 {
        return Err(StoreError::BlobDigestMismatch {
            expected: wire_blob_blake3.clone(),
            actual: actual_blob,
        });
    }

    let arena =
        FlatDagArena::decode_nfd1(&bytes).map_err(|err| StoreError::Storage(err.to_string()))?;
    if arena.root_digest() != expected_root {
        return Err(StoreError::Storage(format!(
            "{E_FLAT_DAG_ROOT_MISMATCH}: expected root digest {}, decoded {}",
            expected_root,
            arena.root_digest()
        )));
    }
    Ok(arena)
}

/// Lower a [`StoreWorldSsaProgram`] into an alpha-canonical [`FlatDagArena`] and store it in
/// `storage` as a verified `NFD1` CAS blob.
pub fn put_store_world_prog_dag<S: SlotStoragePort>(
    storage: &mut S,
    prog: &StoreWorldSsaProgram,
) -> Result<StoredFlatDagReceipt, StoreError> {
    let arena = FlatDagArena::from_store_world_prog(prog)
        .map_err(|err| StoreError::Storage(err.to_string()))?;
    put_flat_dag(storage, &arena)
}

/// Load a verified `NFD1` [`FlatDagArena`] from `storage` and reconstruct its alpha-canonical
/// [`ReconstructedStoreWorldProg`] fail-closed.
pub fn get_store_world_prog_dag<S: SlotStoragePort>(
    storage: &S,
    wire_blob_blake3: &Blake3Hex32,
    expected_root: DagDigest,
) -> Result<ReconstructedStoreWorldProg, StoreError> {
    let arena = get_flat_dag(storage, wire_blob_blake3, expected_root)?;
    arena
        .to_store_world_prog()
        .map_err(|err| StoreError::Storage(err.to_string()))
}

/// Lower a [`CanonicalRefinedType`] into a structurally hash-consed [`FlatDagArena`] and store it
/// in `storage` as a verified `NFD1` CAS blob.
pub fn put_refined_type_dag<S: SlotStoragePort>(
    storage: &mut S,
    ty: &CanonicalRefinedType,
) -> Result<StoredFlatDagReceipt, StoreError> {
    let arena = FlatDagArena::from_canonical_refined_type(ty)
        .map_err(|err| StoreError::Storage(err.to_string()))?;
    put_flat_dag(storage, &arena)
}

/// Load a verified `NFD1` [`FlatDagArena`] from `storage` and reconstruct its
/// [`CanonicalRefinedType`] fail-closed.
pub fn get_refined_type_dag<S: SlotStoragePort>(
    storage: &S,
    wire_blob_blake3: &Blake3Hex32,
    expected_root: DagDigest,
) -> Result<CanonicalRefinedType, StoreError> {
    let arena = get_flat_dag(storage, wire_blob_blake3, expected_root)?;
    arena
        .to_canonical_refined_type()
        .map_err(|err| StoreError::Storage(err.to_string()))
}
