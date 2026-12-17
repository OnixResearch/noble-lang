#![forbid(unsafe_code)]
//! Crash-safe content-addressed on-disk and blob-store persistence for `.nsto`
//! refinement subtyping certificate edges (`refine_type_id_A <: refine_type_id_B`)
//! and zero-reproof callee upgrade certificates (`C -> C'`) in `noble-iroh-store`.
//!
//! Security & TCB Invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards.
//! - Uses `O_NOFOLLOW` + atomic temp-file writes (`write_file_atomic_nofollow`,
//!   `read_regular_file_nofollow`, `verify_existing_dir_no_symlinks`).
//! - NEVER trusts persisted JSON bytes blindly: EVERY read re-parses and re-verifies
//!   semantic subtyping / contravariant-input & covariant-output variance via
//!   `noble_verify_core::vcgen_refine_pipeline::refinements::check_refinement_subtyping_variance`
//!   and checks exact constant-time BLAKE3 digest equality against the requested key.

use std::fs;
use std::path::{Path, PathBuf};

use noble_store_core::core::{encode_hex_lower, Blake3Hex32, BlobStorePort, BundleHash, CoreError};
use noble_store_core::fs_slot::{read_regular_file_nofollow, verify_existing_dir_no_symlinks};
use noble_store_core::local_disk::{
    ensure_hardened_dir, map_read_err, reject_symlink_dest, write_file_atomic_nofollow,
    DiskBlobStore,
};
use noble_store_core::nsto_subtype_edges::{
    NstoSubtypeEdgeCatalog, NstoSubtypeError, NstoSubtypeErrorKind, VerifiedNstoSubtypeEdge,
    VerifiedNstoUpgradeCert, MAX_NSTO_SUBTYPE_EDGES, MAX_NSTO_SUBTYPE_WIRE_BYTES,
    MAX_NSTO_UPGRADE_CERTS,
};
use noble_verify_core::pqc_lms::ct_root_eq;
use noble_verify_core::vcgen_refine_pipeline::refinements::{
    CanonicalRefinedType, RefinementCalleeContract,
};

const EDGE_FILE_SUFFIX: &str = ".edge.json";
const UPGRADE_FILE_SUFFIX: &str = ".upgrade.json";

/// Crash-safe content-addressed on-disk store for verified `.nsto` refinement subtyping edges
/// and zero-reproof callee upgrade certificates under `<root>/subtype_edges/`.
#[derive(Debug, Clone)]
pub struct DiskSubtypeEdgeStore {
    edges_dir: PathBuf,
}

impl DiskSubtypeEdgeStore {
    /// Open or create `<root>/subtype_edges/` with strict symlink-free directory checks.
    pub fn open(edges_dir: PathBuf) -> Result<Self, CoreError> {
        let resolved = ensure_hardened_dir(&edges_dir)?;
        Ok(Self {
            edges_dir: resolved,
        })
    }

    pub fn edges_dir(&self) -> &Path {
        &self.edges_dir
    }

    pub fn edge_path(&self, edge_digest: &[u8; 32]) -> PathBuf {
        self.edges_dir
            .join(format!("{}{EDGE_FILE_SUFFIX}", encode_hex_lower(edge_digest)))
    }

    pub fn upgrade_cert_path(&self, cert_digest: &[u8; 32]) -> PathBuf {
        self.edges_dir.join(format!(
            "{}{UPGRADE_FILE_SUFFIX}",
            encode_hex_lower(cert_digest)
        ))
    }

    /// Prove `sub <: sup` via `check_refinement_subtype` and atomically persist the
    /// content-addressed edge under `<edge_digest_blake3>.edge.json`.
    pub fn prove_and_put_edge(
        &self,
        sub: &CanonicalRefinedType,
        sup: &CanonicalRefinedType,
    ) -> Result<VerifiedNstoSubtypeEdge, NstoSubtypeError> {
        let verified = VerifiedNstoSubtypeEdge::prove(sub, sup)?;
        self.put_verified_edge(&verified)?;
        Ok(verified)
    }

    /// Persist a verified subtyping edge atomically using `O_NOFOLLOW` temp file rename.
    pub fn put_verified_edge(
        &self,
        edge: &VerifiedNstoSubtypeEdge,
    ) -> Result<(), NstoSubtypeError> {
        verify_existing_dir_no_symlinks(&self.edges_dir).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("edges_dir symlink check failed: {e}"),
            )
        })?;
        let dest = self.edge_path(&edge.edge_digest_blake3());
        reject_symlink_dest(&dest).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("edge destination symlink check failed: {e}"),
            )
        })?;
        let wire = edge.encode_wire_json()?;
        write_file_atomic_nofollow(&dest, &wire).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("atomic write subtype edge `{}`: {e}", dest.display()),
            )
        })
    }

    /// Read and semantically re-verify a subtyping edge by content-addressed digest.
    /// Fails closed on tamper, digest mismatch, or weakened entailment.
    pub fn get_verified_edge(
        &self,
        expected_digest: &[u8; 32],
    ) -> Result<Option<VerifiedNstoSubtypeEdge>, NstoSubtypeError> {
        verify_existing_dir_no_symlinks(&self.edges_dir).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("edges_dir symlink check failed: {e}"),
            )
        })?;
        let path = self.edge_path(expected_digest);
        match fs::symlink_metadata(&path) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.is_file() {
                    return Err(NstoSubtypeError::new(
                        NstoSubtypeErrorKind::WireInvalid,
                        format!("subtype edge `{}` must be a regular non-symlink file", path.display()),
                    ));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => {
                return Err(NstoSubtypeError::new(
                    NstoSubtypeErrorKind::WireInvalid,
                    format!("stat subtype edge `{}`: {e}", path.display()),
                ));
            }
        }
        let raw = read_regular_file_nofollow(&path, MAX_NSTO_SUBTYPE_WIRE_BYTES).map_err(|e| {
            let ce = map_read_err(&path, e);
            NstoSubtypeError::new(NstoSubtypeErrorKind::WireInvalid, format!("{ce}"))
        })?;
        let verified = VerifiedNstoSubtypeEdge::decode_and_verify_json(&raw)?;
        if !ct_root_eq(&verified.edge_digest_blake3(), expected_digest) {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::DigestMismatch,
                format!(
                    "on-disk edge `{}` digest {} != requested {}",
                    path.display(),
                    verified.edge_digest_hex(),
                    encode_hex_lower(expected_digest)
                ),
            ));
        }
        Ok(Some(verified))
    }

    /// Prove `old_callee -> new_callee` zero-reproof upgrade admissibility via
    /// `check_refinement_subtyping_variance` and atomically persist BOTH the upgrade
    /// certificate (`<certificate_blake3>.upgrade.json`) AND every constituent subtyping edge!
    pub fn prove_and_put_upgrade_cert(
        &self,
        old_callee: &RefinementCalleeContract,
        new_callee: &RefinementCalleeContract,
    ) -> Result<VerifiedNstoUpgradeCert, NstoSubtypeError> {
        let cert = VerifiedNstoUpgradeCert::prove(old_callee, new_callee)?;
        self.put_verified_upgrade_cert(&cert)?;
        Ok(cert)
    }

    /// Atomically persist a verified upgrade certificate and its constituent subtyping edges.
    pub fn put_verified_upgrade_cert(
        &self,
        cert: &VerifiedNstoUpgradeCert,
    ) -> Result<(), NstoSubtypeError> {
        verify_existing_dir_no_symlinks(&self.edges_dir).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("edges_dir symlink check failed: {e}"),
            )
        })?;
        for edge in cert.verified_edges()? {
            self.put_verified_edge(&edge)?;
        }
        let dest = self.upgrade_cert_path(&cert.certificate_blake3());
        reject_symlink_dest(&dest).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("upgrade cert destination symlink check failed: {e}"),
            )
        })?;
        let wire = cert.encode_wire_json()?;
        write_file_atomic_nofollow(&dest, &wire).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("atomic write upgrade cert `{}`: {e}", dest.display()),
            )
        })
    }

    /// Read and semantically re-verify an upgrade certificate by `certificate_blake3`.
    /// Rejects any tampered disk bytes or weakened variance fail-closed!
    pub fn get_verified_upgrade_cert(
        &self,
        expected_cert_digest: &[u8; 32],
    ) -> Result<Option<VerifiedNstoUpgradeCert>, NstoSubtypeError> {
        verify_existing_dir_no_symlinks(&self.edges_dir).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("edges_dir symlink check failed: {e}"),
            )
        })?;
        let path = self.upgrade_cert_path(expected_cert_digest);
        match fs::symlink_metadata(&path) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.is_file() {
                    return Err(NstoSubtypeError::new(
                        NstoSubtypeErrorKind::WireInvalid,
                        format!(
                            "upgrade cert `{}` must be a regular non-symlink file",
                            path.display()
                        ),
                    ));
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => {
                return Err(NstoSubtypeError::new(
                    NstoSubtypeErrorKind::WireInvalid,
                    format!("stat upgrade cert `{}`: {e}", path.display()),
                ));
            }
        }
        let raw = read_regular_file_nofollow(&path, MAX_NSTO_SUBTYPE_WIRE_BYTES).map_err(|e| {
            let ce = map_read_err(&path, e);
            NstoSubtypeError::new(NstoSubtypeErrorKind::WireInvalid, format!("{ce}"))
        })?;
        let verified = VerifiedNstoUpgradeCert::decode_and_verify_json(&raw)?;
        if !ct_root_eq(&verified.certificate_blake3(), expected_cert_digest) {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::DigestMismatch,
                format!(
                    "on-disk upgrade cert `{}` digest {} != requested {}",
                    path.display(),
                    verified.certificate_hex(),
                    encode_hex_lower(expected_cert_digest)
                ),
            ));
        }
        Ok(Some(verified))
    }

    /// Load and semantically re-verify EVERY persisted subtyping edge and upgrade certificate
    /// into an in-memory [`NstoSubtypeEdgeCatalog`], failing closed if ANY on-disk record was
    /// tampered or forged.
    pub fn load_verified_catalog(&self) -> Result<NstoSubtypeEdgeCatalog, NstoSubtypeError> {
        verify_existing_dir_no_symlinks(&self.edges_dir).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("edges_dir symlink check failed: {e}"),
            )
        })?;
        let mut catalog = NstoSubtypeEdgeCatalog::new();
        let read_dir = fs::read_dir(&self.edges_dir).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("read_dir `{}`: {e}", self.edges_dir.display()),
            )
        })?;
        let mut entries: Vec<PathBuf> = Vec::new();
        for entry_res in read_dir {
            let entry = entry_res.map_err(|e| {
                NstoSubtypeError::new(
                    NstoSubtypeErrorKind::WireInvalid,
                    format!("read_dir entry `{}`: {e}", self.edges_dir.display()),
                )
            })?;
            entries.push(entry.path());
            if entries.len() > MAX_NSTO_SUBTYPE_EDGES.saturating_add(MAX_NSTO_UPGRADE_CERTS) {
                return Err(NstoSubtypeError::new(
                    NstoSubtypeErrorKind::CatalogFull,
                    "subtype_edges directory exceeds bounded capacity",
                ));
            }
        }
        entries.sort();

        for path in entries {
            let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
                continue;
            };
            if name.starts_with('.') {
                continue;
            }
            if let Some(stem) = name.strip_suffix(EDGE_FILE_SUFFIX) {
                let expected = Blake3Hex32::parse_hex(stem).map_err(|e| {
                    NstoSubtypeError::new(
                        NstoSubtypeErrorKind::WireInvalid,
                        format!("invalid edge filename `{name}`: {e}"),
                    )
                })?;
                if let Some(edge) = self.get_verified_edge(expected.as_bytes())? {
                    catalog.insert_verified_edge(edge)?;
                }
            } else if let Some(stem) = name.strip_suffix(UPGRADE_FILE_SUFFIX) {
                let expected = Blake3Hex32::parse_hex(stem).map_err(|e| {
                    NstoSubtypeError::new(
                        NstoSubtypeErrorKind::WireInvalid,
                        format!("invalid upgrade cert filename `{name}`: {e}"),
                    )
                })?;
                if let Some(cert) = self.get_verified_upgrade_cert(expected.as_bytes())? {
                    catalog.insert_verified_upgrade_cert(cert)?;
                }
            }
        }
        Ok(catalog)
    }

    /// Store a verified subtyping edge as a content-addressed blob in [`DiskBlobStore`]
    /// (suitable for Iroh QUIC gossip/blob replication), returning its blob [`BundleHash`].
    pub fn publish_edge_to_blob_store(
        blob_store: &mut DiskBlobStore,
        edge: &VerifiedNstoSubtypeEdge,
    ) -> Result<BundleHash, NstoSubtypeError> {
        let wire = edge.encode_wire_json()?;
        blob_store.put_blob(&wire).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("put subtype edge blob: {e}"),
            )
        })
    }

    /// Fetch a subtyping edge blob from [`DiskBlobStore`] and semantically re-verify it.
    pub fn fetch_and_verify_edge_from_blob_store(
        blob_store: &DiskBlobStore,
        blob_hash: &BundleHash,
    ) -> Result<VerifiedNstoSubtypeEdge, NstoSubtypeError> {
        let raw = blob_store
            .get_blob(blob_hash, MAX_NSTO_SUBTYPE_WIRE_BYTES)
            .map_err(|e| {
                NstoSubtypeError::new(
                    NstoSubtypeErrorKind::WireInvalid,
                    format!("get subtype edge blob: {e}"),
                )
            })?;
        VerifiedNstoSubtypeEdge::decode_and_verify_json(&raw)
    }

    /// Store a verified upgrade certificate as a content-addressed blob in [`DiskBlobStore`].
    pub fn publish_upgrade_cert_to_blob_store(
        blob_store: &mut DiskBlobStore,
        cert: &VerifiedNstoUpgradeCert,
    ) -> Result<BundleHash, NstoSubtypeError> {
        let wire = cert.encode_wire_json()?;
        blob_store.put_blob(&wire).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("put upgrade cert blob: {e}"),
            )
        })
    }

    /// Fetch an upgrade certificate blob from [`DiskBlobStore`] and semantically re-verify it
    /// via `check_refinement_subtyping_variance`.
    pub fn fetch_and_verify_upgrade_cert_from_blob_store(
        blob_store: &DiskBlobStore,
        blob_hash: &BundleHash,
    ) -> Result<VerifiedNstoUpgradeCert, NstoSubtypeError> {
        let raw = blob_store
            .get_blob(blob_hash, MAX_NSTO_SUBTYPE_WIRE_BYTES)
            .map_err(|e| {
                NstoSubtypeError::new(
                    NstoSubtypeErrorKind::WireInvalid,
                    format!("get upgrade cert blob: {e}"),
                )
            })?;
        VerifiedNstoUpgradeCert::decode_and_verify_json(&raw)
    }
}
