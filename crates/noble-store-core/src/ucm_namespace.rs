#![forbid(unsafe_code)]
//! Unison-Grade Store-First Content-Addressed Namespace Core (`ucm_namespace`).
//!
//! Pure `#![no_std]` + `alloc` namespace branch snapshots, zero-cost rename/alias,
//! cycle-safe transitive reverse-dependency propagation (`update` / `patch`),
//! signature/hash/prefix search (`find`), 3-way hash-addressed namespace merge,
//! and BLAKE3 + `.npkg` v3 remote closure planning & verification strictly over
//! [`SlotStoragePort`].
//!
//! Structural invariants:
//! - Strict `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`,
//!   ZERO `..` struct wildcards, ZERO `#[cfg(test)]`, ZERO POSIX/std I/O.
//! - Binary wire codec (`NUCM\x01\x00\x00\x00`) is strictly namespace metadata — NEVER
//!   an executable container (executables remain `.npkg` v3 only).
//! - [`RemoteClosurePlan::execution_admitted`] is structurally pinned to `false`:
//!   remote pull verifies `.npkg` v3 magic and BLAKE3 closure integrity, while RX
//!   sealing remains strictly gated by typed Gate 17 `.npkg` v3 admission.

use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use core::fmt;

use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;

use crate::core::Blake3Hex32;
use crate::merkle_world::NPKG_V3_MAGIC;
use crate::storage_port::{SlotStoragePort, StoreError};

/// Canonical 8-byte wire magic + version prefix for UCM namespace snapshots
/// (`b"NUCM"` + `1u32` little-endian). Strictly namespace metadata, NOT an executable container.
pub const NUCM_MAGIC: [u8; 8] = *b"NUCM\x01\x00\x00\x00";

/// Maximum serialized byte size of a single `NUCM` namespace snapshot (`256 KiB`).
pub const MAX_UCM_SNAPSHOT_BYTES: usize = 256 * 1024;

/// Maximum UTF-8 byte length of a validated [`UcmPath`].
pub const MAX_UCM_PATH_BYTES: usize = 128;

/// Maximum dot-separated segments permitted in a validated [`UcmPath`].
pub const MAX_UCM_PATH_SEGMENTS: usize = 16;

/// Maximum term bindings stored in a single [`NamespaceSnapshot`].
pub const MAX_UCM_TERMS: usize = 4_096;

/// Maximum recorded [`PatchEntry`] records in a single [`NamespaceSnapshot`].
pub const MAX_UCM_PATCHES: usize = 4_096;

/// Maximum direct callee roots recorded on a single [`TermBinding`].
pub const MAX_UCM_CALLEE_ROOTS: usize = 256;

/// Maximum UTF-8 byte length of `TermBinding::doc_summary`.
pub const MAX_UCM_DOC_SUMMARY_BYTES: usize = 1_024;

/// Maximum affected dependent term paths recorded on a single [`PatchEntry`].
pub const MAX_UCM_AFFECTED_DEPENDENTS: usize = 4_096;

/// Maximum unique content-addressed blobs included in a single [`RemoteClosurePlan`].
pub const MAX_UCM_CLOSURE_BLOBS: usize = 512;

/// Hard bound on BFS worklist visits during transitive dependency traversals.
pub const MAX_UCM_TRAVERSAL_STEPS: usize = 16_384;

const MIN_TERM_ENTRY_WIRE_BYTES: usize = 111;
const MIN_PATCH_ENTRY_WIRE_BYTES: usize = 69;
const MIN_CALLEE_ROOT_WIRE_BYTES: usize = 32;
const MIN_DEPENDENT_WIRE_BYTES: usize = 5;

/// Fail-closed error code: malformed dotted namespace path.
pub const E_UCM_INVALID_PATH: &str = "E_UCM_INVALID_PATH";
/// Fail-closed error code: `NUCM` wire magic or version mismatch.
pub const E_UCM_WIRE_MAGIC: &str = "E_UCM_WIRE_MAGIC";
/// Fail-closed error code: truncated `NUCM` binary payload.
pub const E_UCM_WIRE_TRUNCATED: &str = "E_UCM_WIRE_TRUNCATED";
/// Fail-closed error code: trailing unparsed bytes after `NUCM` payload.
pub const E_UCM_WIRE_TRAILING_BYTES: &str = "E_UCM_WIRE_TRAILING_BYTES";
/// Fail-closed error code: unsorted, duplicate, or invalid-tag `NUCM` wire field.
pub const E_UCM_WIRE_NON_CANONICAL: &str = "E_UCM_WIRE_NON_CANONICAL";
/// Fail-closed error code: serialized `NUCM` payload exceeds [`MAX_UCM_SNAPSHOT_BYTES`].
pub const E_UCM_WIRE_TOO_LARGE: &str = "E_UCM_WIRE_TOO_LARGE";
/// Fail-closed error code: invalid UTF-8 in `NUCM` wire string field.
pub const E_UCM_WIRE_INVALID_UTF8: &str = "E_UCM_WIRE_INVALID_UTF8";
/// Fail-closed error code: referenced namespace snapshot blob absent from storage.
pub const E_UCM_SNAPSHOT_NOT_FOUND: &str = "E_UCM_SNAPSHOT_NOT_FOUND";
/// Fail-closed error code: target path already exists in namespace snapshot.
pub const E_UCM_TERM_ALREADY_EXISTS: &str = "E_UCM_TERM_ALREADY_EXISTS";
/// Fail-closed error code: referenced path does not exist in namespace snapshot.
pub const E_UCM_TERM_NOT_FOUND: &str = "E_UCM_TERM_NOT_FOUND";
/// Fail-closed error code: non-monotonic snapshot generation relative to parent snapshot.
pub const E_UCM_GENERATION_REGRESSION: &str = "E_UCM_GENERATION_REGRESSION";
/// Fail-closed error code: namespace table, patch log, or traversal exceeded hard capacity.
pub const E_UCM_CAPACITY_EXCEEDED: &str = "E_UCM_CAPACITY_EXCEEDED";
/// Fail-closed error code: remote executable container blob lacks `.npkg` v3 magic.
pub const E_UCM_INVALID_NPKG_V3: &str = "E_UCM_INVALID_NPKG_V3";
/// Fail-closed error code: required remote closure blob is missing from storage.
pub const E_UCM_CLOSURE_BLOB_MISSING: &str = "E_UCM_CLOSURE_BLOB_MISSING";
/// Fail-closed error code: remote closure plan is missing required primary digests.
pub const E_UCM_CLOSURE_INVALID: &str = "E_UCM_CLOSURE_INVALID";
/// Fail-closed error code: invalid search query parameter.
pub const E_UCM_INVALID_QUERY: &str = "E_UCM_INVALID_QUERY";

fn ucm_err(code: &'static str, detail: impl fmt::Display) -> StoreError {
    StoreError::Storage(format!("{code}: {detail}"))
}

/// Validated dotted namespace path (e.g. `"crypto.blake3"`).
///
/// Invariants enforced at construction:
/// - `1..=16` non-empty segments separated by `.`
/// - Each segment strictly lowercase ASCII `[a-z0-9_]`
/// - Total length `<= 128` bytes; zero `/`, zero `..`, zero empty segments
///
/// ```compile_fail,E0451
/// use noble_store_core::ucm_namespace::UcmPath;
/// let _forged = UcmPath { 0: "../escape".to_string() };
/// ```
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UcmPath(String);

impl UcmPath {
    /// Parse and validate a canonical dotted UCM namespace path fail-closed.
    pub fn parse(raw: &str) -> Result<Self, StoreError> {
        if raw.is_empty() || raw.len() > MAX_UCM_PATH_BYTES {
            return Err(ucm_err(
                E_UCM_INVALID_PATH,
                format!(
                    "path length {} outside 1..={MAX_UCM_PATH_BYTES}",
                    raw.len()
                ),
            ));
        }
        if raw.contains('/') || raw.contains("..") {
            return Err(ucm_err(
                E_UCM_INVALID_PATH,
                format!("path `{raw}` contains forbidden `/` or `..` sequence"),
            ));
        }
        let mut segment_count = 0usize;
        for segment in raw.split('.') {
            segment_count = segment_count.saturating_add(1);
            if segment_count > MAX_UCM_PATH_SEGMENTS {
                return Err(ucm_err(
                    E_UCM_INVALID_PATH,
                    format!(
                        "path `{raw}` exceeds maximum {MAX_UCM_PATH_SEGMENTS} segments"
                    ),
                ));
            }
            if segment.is_empty() {
                return Err(ucm_err(
                    E_UCM_INVALID_PATH,
                    format!("path `{raw}` contains an empty segment"),
                ));
            }
            if !segment
                .bytes()
                .all(|b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'_'))
            {
                return Err(ucm_err(
                    E_UCM_INVALID_PATH,
                    format!(
                        "path `{raw}` segment `{segment}` contains characters outside [a-z0-9_]"
                    ),
                ));
            }
        }
        Ok(Self(raw.to_string()))
    }

    /// Borrow the validated canonical dotted path string.
    #[must_use]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }

    /// Iterate over dot-separated segments in order.
    pub fn segments(&self) -> core::str::Split<'_, char> {
        self.0.split('.')
    }

    /// Return the final (leaf) segment of this path.
    #[must_use]
    pub fn leaf_name(&self) -> &str {
        match self.0.rsplit('.').next() {
            Some(seg) => seg,
            None => self.0.as_str(),
        }
    }
}

impl fmt::Display for UcmPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0.as_str())
    }
}

/// Content-addressed term binding stored inside a [`NamespaceSnapshot`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TermBinding {
    pub dag_blob: Blake3Hex32,
    pub dag_root: Blake3Hex32,
    pub signature_digest: Blake3Hex32,
    pub spec_id: Option<Blake3Hex32>,
    pub npkg_v3_blob: Option<Blake3Hex32>,
    pub callee_roots: Vec<Blake3Hex32>,
    pub doc_summary: String,
}

impl TermBinding {
    /// Enforce hard capacity bounds on this term binding fail-closed.
    pub fn validate(&self) -> Result<(), StoreError> {
        let Self {
            dag_blob: _,
            dag_root: _,
            signature_digest: _,
            spec_id: _,
            npkg_v3_blob: _,
            callee_roots,
            doc_summary,
        } = self;
        if callee_roots.len() > MAX_UCM_CALLEE_ROOTS {
            return Err(ucm_err(
                E_UCM_CAPACITY_EXCEEDED,
                format!(
                    "term callee_roots count {} exceeds {MAX_UCM_CALLEE_ROOTS}",
                    callee_roots.len()
                ),
            ));
        }
        let mut prev_callee: Option<&Blake3Hex32> = None;
        for root in callee_roots {
            if let Some(prev) = prev_callee {
                if root <= prev {
                    return Err(ucm_err(
                        E_UCM_WIRE_NON_CANONICAL,
                        "term callee_roots must be strictly ascending and unique",
                    ));
                }
            }
            prev_callee = Some(root);
        }
        if doc_summary.len() > MAX_UCM_DOC_SUMMARY_BYTES {
            return Err(ucm_err(
                E_UCM_CAPACITY_EXCEEDED,
                format!(
                    "term doc_summary byte len {} exceeds {MAX_UCM_DOC_SUMMARY_BYTES}",
                    doc_summary.len()
                ),
            ));
        }
        Ok(())
    }
}

/// Recorded term update patch capturing alpha-equivalence early cutoff and reverse-dep frontier.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct PatchEntry {
    pub old_root: Blake3Hex32,
    pub new_root: Blake3Hex32,
    pub alpha_equivalent: bool,
    pub affected_dependents: Vec<String>,
}

impl PatchEntry {
    fn validate(&self) -> Result<(), StoreError> {
        let Self {
            old_root,
            new_root,
            alpha_equivalent,
            affected_dependents,
        } = self;
        if *alpha_equivalent != (old_root == new_root) {
            return Err(ucm_err(
                E_UCM_WIRE_NON_CANONICAL,
                "patch alpha_equivalent flag disagrees with (old_root == new_root)",
            ));
        }
        if *alpha_equivalent && !affected_dependents.is_empty() {
            return Err(ucm_err(
                E_UCM_WIRE_NON_CANONICAL,
                "alpha-equivalent patch must have empty affected_dependents",
            ));
        }
        if affected_dependents.len() > MAX_UCM_AFFECTED_DEPENDENTS {
            return Err(ucm_err(
                E_UCM_CAPACITY_EXCEEDED,
                format!(
                    "patch affected_dependents count {} exceeds {MAX_UCM_AFFECTED_DEPENDENTS}",
                    affected_dependents.len()
                ),
            ));
        }
        let mut prev_dep: Option<&str> = None;
        for dep in affected_dependents {
            let parsed = UcmPath::parse(dep)?;
            if let Some(prev) = prev_dep {
                if parsed.as_str() <= prev {
                    return Err(ucm_err(
                        E_UCM_WIRE_NON_CANONICAL,
                        "patch affected_dependents must be strictly ascending and unique",
                    ));
                }
            }
            prev_dep = Some(dep.as_str());
        }
        Ok(())
    }
}

/// Immutable content-addressed snapshot of a UCM namespace branch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NamespaceSnapshot {
    pub generation: u64,
    pub parent_snapshot: Option<Blake3Hex32>,
    pub terms: BTreeMap<String, TermBinding>,
    pub patches: Vec<PatchEntry>,
}

impl NamespaceSnapshot {
    /// Construct a fresh generation-0 empty namespace snapshot.
    #[must_use]
    pub fn empty() -> Self {
        Self {
            generation: 0,
            parent_snapshot: None,
            terms: BTreeMap::new(),
            patches: Vec::new(),
        }
    }

    /// Validate all structural invariants on this snapshot fail-closed.
    pub fn validate(&self) -> Result<(), StoreError> {
        let Self {
            generation,
            parent_snapshot,
            terms,
            patches,
        } = self;
        if parent_snapshot.is_some() && *generation == 0 {
            return Err(ucm_err(
                E_UCM_GENERATION_REGRESSION,
                "snapshot with parent_snapshot must have generation >= 1",
            ));
        }
        if parent_snapshot.is_none() && *generation != 0 {
            return Err(ucm_err(
                E_UCM_WIRE_NON_CANONICAL,
                "genesis snapshot without parent_snapshot must have generation == 0",
            ));
        }
        if terms.len() > MAX_UCM_TERMS {
            return Err(ucm_err(
                E_UCM_CAPACITY_EXCEEDED,
                format!("snapshot terms count {} exceeds {MAX_UCM_TERMS}", terms.len()),
            ));
        }
        if patches.len() > MAX_UCM_PATCHES {
            return Err(ucm_err(
                E_UCM_CAPACITY_EXCEEDED,
                format!(
                    "snapshot patches count {} exceeds {MAX_UCM_PATCHES}",
                    patches.len()
                ),
            ));
        }
        for (path, binding) in terms {
            let _ = UcmPath::parse(path)?;
            binding.validate()?;
        }
        for patch in patches {
            patch.validate()?;
        }
        Ok(())
    }

    /// Encode this snapshot into deterministic `NUCM\x01\x00\x00\x00` binary wire bytes.
    pub fn encode_wire(&self) -> Result<Vec<u8>, StoreError> {
        self.validate()?;
        let Self {
            generation,
            parent_snapshot,
            terms,
            patches,
        } = self;

        let mut out: Vec<u8> = Vec::new();
        out.extend_from_slice(&NUCM_MAGIC);
        out.extend_from_slice(&generation.to_le_bytes());
        encode_opt_digest(&mut out, parent_snapshot.as_ref());

        encode_u32_len(&mut out, terms.len(), "terms")?;
        for (path, binding) in terms {
            encode_str(&mut out, path, "term path")?;
            encode_term_binding(&mut out, binding)?;
            check_wire_size(out.len())?;
        }

        encode_u32_len(&mut out, patches.len(), "patches")?;
        for patch in patches {
            encode_patch_entry(&mut out, patch)?;
            check_wire_size(out.len())?;
        }

        check_wire_size(out.len())?;
        Ok(out)
    }

    /// Decode a deterministic `NUCM\x01\x00\x00\x00` snapshot fail-closed.
    pub fn decode_wire(bytes: &[u8]) -> Result<Self, StoreError> {
        check_wire_size(bytes.len())?;
        let mut cursor = WireReader::new(bytes);
        let magic = cursor.read_array::<8>()?;
        if magic != NUCM_MAGIC {
            return Err(ucm_err(
                E_UCM_WIRE_MAGIC,
                "invalid NUCM namespace snapshot magic/version",
            ));
        }
        let generation = cursor.read_u64_le()?;
        let parent_snapshot = cursor.read_opt_digest()?;
        let terms = decode_terms_map(&mut cursor)?;
        let patches = decode_patches_vec(&mut cursor)?;

        if cursor.remaining() != 0 {
            return Err(ucm_err(
                E_UCM_WIRE_TRAILING_BYTES,
                format!("{} trailing bytes after NUCM snapshot payload", cursor.remaining()),
            ));
        }

        let snap = Self {
            generation,
            parent_snapshot,
            terms,
            patches,
        };
        snap.validate()?;
        Ok(snap)
    }

    /// Compute the deterministic BLAKE3 digest of this snapshot's canonical wire encoding.
    pub fn snapshot_digest(&self) -> Result<Blake3Hex32, StoreError> {
        let wire = self.encode_wire()?;
        Ok(Blake3Hex32::of_bytes(&wire))
    }
}

/// One conflicting term path encountered during 3-way namespace merge.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MergeConflict {
    pub path: String,
    pub base_root: Option<Blake3Hex32>,
    pub ours_root: Option<Blake3Hex32>,
    pub theirs_root: Option<Blake3Hex32>,
    pub reason: String,
}

/// Closed outcome of 3-way hash-addressed namespace merge.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MergeOutcome {
    Clean(NamespaceSnapshot),
    Conflicts(Vec<MergeConflict>),
}

/// Query filter for deterministic `find_terms` namespace search.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TermQuery {
    pub prefix: Option<String>,
    pub hash_prefix: Option<String>,
    pub signature_digest: Option<Blake3Hex32>,
    pub spec_id: Option<Blake3Hex32>,
}

impl TermQuery {
    /// Construct an unfiltered query matching every term in a snapshot.
    #[must_use]
    pub const fn all() -> Self {
        Self {
            prefix: None,
            hash_prefix: None,
            signature_digest: None,
            spec_id: None,
        }
    }
}

/// Single deterministic match returned by [`find_terms`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TermMatch {
    pub path: String,
    pub binding: TermBinding,
}

/// Zero-cost rename detected between two snapshots sharing an identical `dag_root`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RenamedTerm {
    pub old_path: String,
    pub new_path: String,
    pub dag_root: Blake3Hex32,
    pub dag_blob: Blake3Hex32,
}

/// Changed term present at the same path across two snapshots.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChangedTerm {
    pub path: String,
    pub old_root: Blake3Hex32,
    pub new_root: Blake3Hex32,
    pub alpha_equivalent: bool,
}

/// Deterministic structural diff between two [`NamespaceSnapshot`]s.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SnapshotDiff {
    pub added: Vec<String>,
    pub removed: Vec<String>,
    pub changed: Vec<ChangedTerm>,
    pub renamed_same_hash: Vec<RenamedTerm>,
}

/// Pure read-only preview of an update's alpha-equivalence and reverse-dependency frontier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UpdateFrontierPreview {
    pub old_root: Blake3Hex32,
    pub alpha_equivalent: bool,
    pub affected_dependents: Vec<String>,
}

/// Remote pull closure plan pairing a term's `NFD1` DAG closure with its `.npkg` v3 artifact.
///
/// Honest trust boundary: `execution_admitted` is ALWAYS `false` and all fields are private so
/// remote closure verification can NEVER be forged into an execution admission witness.
///
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::ucm_namespace::RemoteClosurePlan;
///
/// fn forge(d: Blake3Hex32) -> RemoteClosurePlan {
///     RemoteClosurePlan {
///         term_path: "math.add".to_string(),
///         dag_blob: d.clone(),
///         dag_root: d.clone(),
///         npkg_v3_blob: d.clone(),
///         closure_blobs: vec![d],
///         execution_admitted: true,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RemoteClosurePlan {
    term_path: String,
    dag_blob: Blake3Hex32,
    dag_root: Blake3Hex32,
    npkg_v3_blob: Blake3Hex32,
    closure_blobs: Vec<Blake3Hex32>,
    execution_admitted: bool,
}

impl RemoteClosurePlan {
    /// Construct a validated [`RemoteClosurePlan`] with `execution_admitted` pinned to `false`.
    pub fn new(
        term_path: &UcmPath,
        dag_blob: Blake3Hex32,
        dag_root: Blake3Hex32,
        npkg_v3_blob: Blake3Hex32,
        closure_blobs: Vec<Blake3Hex32>,
    ) -> Result<Self, StoreError> {
        validate_closure_blob_list(&closure_blobs, &dag_blob, &npkg_v3_blob)?;
        Ok(Self {
            term_path: term_path.as_str().to_string(),
            dag_blob,
            dag_root,
            npkg_v3_blob,
            closure_blobs,
            execution_admitted: false,
        })
    }

    /// Borrow the canonical dotted term path covered by this plan.
    #[must_use]
    pub fn term_path(&self) -> &str {
        self.term_path.as_str()
    }

    /// Borrow the primary `NFD1` DAG blob digest.
    #[must_use]
    pub const fn dag_blob(&self) -> &Blake3Hex32 {
        &self.dag_blob
    }

    /// Borrow the expected `NFD1` DAG root digest.
    #[must_use]
    pub const fn dag_root(&self) -> &Blake3Hex32 {
        &self.dag_root
    }

    /// Borrow the primary `.npkg` v3 container blob digest.
    #[must_use]
    pub const fn npkg_v3_blob(&self) -> &Blake3Hex32 {
        &self.npkg_v3_blob
    }

    /// Borrow the deduplicated list of content-addressed closure blob digests.
    #[must_use]
    pub fn closure_blobs(&self) -> &[Blake3Hex32] {
        self.closure_blobs.as_slice()
    }

    /// Always returns `false`: RX sealing remains strictly gated by Gate 17
    /// typed Gate 17 `.npkg` v3 admission.
    #[must_use]
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
}

fn validate_closure_blob_list(
    closure_blobs: &[Blake3Hex32],
    dag_blob: &Blake3Hex32,
    npkg_v3_blob: &Blake3Hex32,
) -> Result<(), StoreError> {
    if closure_blobs.is_empty() || closure_blobs.len() > MAX_UCM_CLOSURE_BLOBS {
        return Err(ucm_err(
            E_UCM_CLOSURE_INVALID,
            format!(
                "closure_blobs count {} outside 1..={MAX_UCM_CLOSURE_BLOBS}",
                closure_blobs.len()
            ),
        ));
    }
    let mut seen: BTreeSet<&Blake3Hex32> = BTreeSet::new();
    for digest in closure_blobs {
        if !seen.insert(digest) {
            return Err(ucm_err(
                E_UCM_CLOSURE_INVALID,
                format!("duplicate digest `{}` in closure_blobs", digest.to_hex()),
            ));
        }
    }
    if !seen.contains(dag_blob) || !seen.contains(npkg_v3_blob) {
        return Err(ucm_err(
            E_UCM_CLOSURE_INVALID,
            "closure_blobs must include both dag_blob and npkg_v3_blob",
        ));
    }
    Ok(())
}

/// Persist a [`NamespaceSnapshot`] into `storage` via [`SlotStoragePort::put_blob_verified`],
/// enforcing monotonic generation relative to its stored parent snapshot when present.
pub fn put_snapshot<S: SlotStoragePort>(
    storage: &mut S,
    snapshot: &NamespaceSnapshot,
) -> Result<Blake3Hex32, StoreError> {
    snapshot.validate()?;
    if let Some(ref parent_digest) = snapshot.parent_snapshot {
        if let Some(parent_bytes) = storage.get_blob(parent_digest)? {
            let actual = Blake3Hex32::of_bytes(&parent_bytes);
            if &actual != parent_digest {
                return Err(StoreError::BlobDigestMismatch {
                    expected: parent_digest.clone(),
                    actual,
                });
            }
            let parent = NamespaceSnapshot::decode_wire(&parent_bytes)?;
            if snapshot.generation <= parent.generation {
                return Err(ucm_err(
                    E_UCM_GENERATION_REGRESSION,
                    format!(
                        "snapshot generation {} must be strictly greater than parent generation {}",
                        snapshot.generation, parent.generation
                    ),
                ));
            }
        }
    }
    let wire = snapshot.encode_wire()?;
    let digest = Blake3Hex32::of_bytes(&wire);
    storage.put_blob_verified(&digest, &wire)?;
    Ok(digest)
}

/// Fetch and cryptographically verify a [`NamespaceSnapshot`] from `storage` fail-closed.
pub fn get_snapshot<S: SlotStoragePort>(
    storage: &S,
    digest: &Blake3Hex32,
) -> Result<NamespaceSnapshot, StoreError> {
    let bytes = match storage.get_blob(digest)? {
        Some(raw) => raw,
        None => {
            return Err(ucm_err(
                E_UCM_SNAPSHOT_NOT_FOUND,
                format!("namespace snapshot `{}` not found in storage", digest.to_hex()),
            ));
        }
    };
    let actual = Blake3Hex32::of_bytes(&bytes);
    if &actual != digest {
        return Err(StoreError::BlobDigestMismatch {
            expected: digest.clone(),
            actual,
        });
    }
    NamespaceSnapshot::decode_wire(&bytes)
}

/// Bind a new term at `path` inside `snap`, failing closed if `path` already exists.
pub fn add_term(
    snap: &NamespaceSnapshot,
    path: &UcmPath,
    binding: TermBinding,
) -> Result<NamespaceSnapshot, StoreError> {
    snap.validate()?;
    binding.validate()?;
    if snap.terms.contains_key(path.as_str()) {
        return Err(ucm_err(
            E_UCM_TERM_ALREADY_EXISTS,
            format!(
                "term `{}` already exists (use update_term to replace it)",
                path.as_str()
            ),
        ));
    }
    if snap.terms.len() >= MAX_UCM_TERMS {
        return Err(ucm_err(
            E_UCM_CAPACITY_EXCEEDED,
            format!("namespace reached maximum {MAX_UCM_TERMS} terms"),
        ));
    }
    let parent_digest = snap.snapshot_digest()?;
    let next_gen = next_generation(snap.generation)?;
    let mut terms = snap.terms.clone();
    terms.insert(path.as_str().to_string(), binding);
    Ok(NamespaceSnapshot {
        generation: next_gen,
        parent_snapshot: Some(parent_digest),
        terms,
        patches: snap.patches.clone(),
    })
}

/// Update an existing term at `path`, computing the exact cycle-safe transitive reverse-dependency
/// frontier across `snap.terms`, applying alpha-equivalence early cutoff when
/// `old_root == new_root`, appending a [`PatchEntry`], and advancing `generation + 1`.
pub fn update_term(
    snap: &NamespaceSnapshot,
    path: &UcmPath,
    new_binding: TermBinding,
) -> Result<(NamespaceSnapshot, PatchEntry), StoreError> {
    snap.validate()?;
    new_binding.validate()?;
    let old_binding = match snap.terms.get(path.as_str()) {
        Some(existing) => existing,
        None => {
            return Err(ucm_err(
                E_UCM_TERM_NOT_FOUND,
                format!("cannot update unknown term `{}`", path.as_str()),
            ));
        }
    };
    if snap.patches.len() >= MAX_UCM_PATCHES {
        return Err(ucm_err(
            E_UCM_CAPACITY_EXCEEDED,
            format!("namespace patch log reached maximum {MAX_UCM_PATCHES} entries"),
        ));
    }

    let old_root = old_binding.dag_root.clone();
    let new_root = new_binding.dag_root.clone();
    let alpha_equivalent = old_root == new_root;

    let affected_dependents = if alpha_equivalent {
        Vec::new()
    } else {
        compute_reverse_dep_frontier(snap, path.as_str(), &old_root)?
    };

    let patch = PatchEntry {
        old_root,
        new_root,
        alpha_equivalent,
        affected_dependents,
    };

    let parent_digest = snap.snapshot_digest()?;
    let next_gen = next_generation(snap.generation)?;
    let mut terms = snap.terms.clone();
    terms.insert(path.as_str().to_string(), new_binding);
    let mut patches = snap.patches.clone();
    patches.push(patch.clone());

    let next_snap = NamespaceSnapshot {
        generation: next_gen,
        parent_snapshot: Some(parent_digest),
        terms,
        patches,
    };
    Ok((next_snap, patch))
}

/// Pure read-only preview of updating `path` to `new_root` without mutating or cloning `snap`.
pub fn preview_update_frontier(
    snap: &NamespaceSnapshot,
    path: &UcmPath,
    new_root: &Blake3Hex32,
) -> Result<Option<UpdateFrontierPreview>, StoreError> {
    snap.validate()?;
    let Some(existing) = snap.terms.get(path.as_str()) else {
        return Ok(None);
    };
    let old_root = existing.dag_root.clone();
    let alpha_equivalent = &old_root == new_root;
    let affected_dependents = if alpha_equivalent {
        Vec::new()
    } else {
        compute_reverse_dep_frontier(snap, path.as_str(), &old_root)?
    };
    Ok(Some(UpdateFrontierPreview {
        old_root,
        alpha_equivalent,
        affected_dependents,
    }))
}

/// Zero-cost namespace rename preserving the exact `dag_blob` and `dag_root` without recompilation.
pub fn move_term(
    snap: &NamespaceSnapshot,
    old_path: &UcmPath,
    new_path: &UcmPath,
) -> Result<NamespaceSnapshot, StoreError> {
    snap.validate()?;
    let binding = match snap.terms.get(old_path.as_str()) {
        Some(existing) => existing.clone(),
        None => {
            return Err(ucm_err(
                E_UCM_TERM_NOT_FOUND,
                format!("source path `{}` does not exist", old_path.as_str()),
            ));
        }
    };
    if snap.terms.contains_key(new_path.as_str()) {
        return Err(ucm_err(
            E_UCM_TERM_ALREADY_EXISTS,
            format!("destination path `{}` already exists", new_path.as_str()),
        ));
    }
    let parent_digest = snap.snapshot_digest()?;
    let next_gen = next_generation(snap.generation)?;
    let mut terms = snap.terms.clone();
    let _ = terms.remove(old_path.as_str());
    terms.insert(new_path.as_str().to_string(), binding);
    Ok(NamespaceSnapshot {
        generation: next_gen,
        parent_snapshot: Some(parent_digest),
        terms,
        patches: snap.patches.clone(),
    })
}

/// Zero-cost namespace alias preserving the exact `dag_blob` and `dag_root` without recompilation.
pub fn alias_term(
    snap: &NamespaceSnapshot,
    src_path: &UcmPath,
    alias_path: &UcmPath,
) -> Result<NamespaceSnapshot, StoreError> {
    snap.validate()?;
    let binding = match snap.terms.get(src_path.as_str()) {
        Some(existing) => existing.clone(),
        None => {
            return Err(ucm_err(
                E_UCM_TERM_NOT_FOUND,
                format!("source path `{}` does not exist", src_path.as_str()),
            ));
        }
    };
    if snap.terms.contains_key(alias_path.as_str()) {
        return Err(ucm_err(
            E_UCM_TERM_ALREADY_EXISTS,
            format!("alias path `{}` already exists", alias_path.as_str()),
        ));
    }
    if snap.terms.len() >= MAX_UCM_TERMS {
        return Err(ucm_err(
            E_UCM_CAPACITY_EXCEEDED,
            format!("namespace reached maximum {MAX_UCM_TERMS} terms"),
        ));
    }
    let parent_digest = snap.snapshot_digest()?;
    let next_gen = next_generation(snap.generation)?;
    let mut terms = snap.terms.clone();
    terms.insert(alias_path.as_str().to_string(), binding);
    Ok(NamespaceSnapshot {
        generation: next_gen,
        parent_snapshot: Some(parent_digest),
        terms,
        patches: snap.patches.clone(),
    })
}

/// Deterministic sorted search across `snap.terms` by path prefix, hash prefix,
/// canonical `signature_digest`, and/or `spec_id`.
pub fn find_terms(
    snap: &NamespaceSnapshot,
    query: &TermQuery,
) -> Result<Vec<TermMatch>, StoreError> {
    snap.validate()?;
    validate_term_query(query)?;

    let mut matches: Vec<TermMatch> = Vec::new();
    for (path, binding) in &snap.terms {
        if !binding_matches_query(path, binding, query) {
            continue;
        }
        if matches.len() >= MAX_UCM_TERMS {
            return Err(ucm_err(
                E_UCM_CAPACITY_EXCEEDED,
                format!("find_terms result cap {MAX_UCM_TERMS} exceeded"),
            ));
        }
        matches.push(TermMatch {
            path: path.clone(),
            binding: binding.clone(),
        });
    }
    Ok(matches)
}

fn validate_term_query(query: &TermQuery) -> Result<(), StoreError> {
    let TermQuery {
        prefix,
        hash_prefix,
        signature_digest: _,
        spec_id: _,
    } = query;
    if let Some(ref p) = prefix {
        if p.is_empty()
            || p.len() > MAX_UCM_PATH_BYTES
            || !p
                .bytes()
                .all(|b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'_' | b'.'))
        {
            return Err(ucm_err(
                E_UCM_INVALID_QUERY,
                format!("invalid path prefix `{p}`"),
            ));
        }
    }
    if let Some(ref hp) = hash_prefix {
        if hp.is_empty()
            || hp.len() > 64
            || !hp
                .bytes()
                .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        {
            return Err(ucm_err(
                E_UCM_INVALID_QUERY,
                format!("invalid lowercase hex hash prefix `{hp}`"),
            ));
        }
    }
    Ok(())
}

fn binding_matches_query(path: &str, binding: &TermBinding, query: &TermQuery) -> bool {
    let TermQuery {
        prefix,
        hash_prefix,
        signature_digest,
        spec_id,
    } = query;
    if let Some(ref p) = prefix {
        if !path.starts_with(p.as_str()) {
            return false;
        }
    }
    if let Some(ref hp) = hash_prefix {
        let root_hex = binding.dag_root.to_hex();
        let blob_hex = binding.dag_blob.to_hex();
        if !root_hex.starts_with(hp.as_str()) && !blob_hex.starts_with(hp.as_str()) {
            return false;
        }
    }
    if let Some(ref sig) = signature_digest {
        if &binding.signature_digest != sig {
            return false;
        }
    }
    if let Some(ref sid) = spec_id {
        if binding.spec_id.as_ref() != Some(sid) {
            return false;
        }
    }
    true
}

/// Compute a deterministic diff between `a` and `b`, explicitly pairing zero-cost renames
/// (`renamed_same_hash`) where a removed path and an added path share an identical `dag_root`.
pub fn diff_snapshots(
    a: &NamespaceSnapshot,
    b: &NamespaceSnapshot,
) -> Result<SnapshotDiff, StoreError> {
    a.validate()?;
    b.validate()?;

    let mut raw_removed: Vec<(&String, &TermBinding)> = Vec::new();
    let mut raw_added: Vec<(&String, &TermBinding)> = Vec::new();
    let mut changed: Vec<ChangedTerm> = Vec::new();

    for (path, bind_a) in &a.terms {
        match b.terms.get(path) {
            None => raw_removed.push((path, bind_a)),
            Some(bind_b) => {
                if bind_a != bind_b {
                    changed.push(ChangedTerm {
                        path: path.clone(),
                        old_root: bind_a.dag_root.clone(),
                        new_root: bind_b.dag_root.clone(),
                        alpha_equivalent: bind_a.dag_root == bind_b.dag_root,
                    });
                }
            }
        }
    }
    for (path, bind_b) in &b.terms {
        if !a.terms.contains_key(path) {
            raw_added.push((path, bind_b));
        }
    }

    let (added, removed, renamed_same_hash) = pair_same_hash_renames(&raw_removed, &raw_added);
    Ok(SnapshotDiff {
        added,
        removed,
        changed,
        renamed_same_hash,
    })
}

fn pair_same_hash_renames(
    raw_removed: &[(&String, &TermBinding)],
    raw_added: &[(&String, &TermBinding)],
) -> (Vec<String>, Vec<String>, Vec<RenamedTerm>) {
    let mut added_by_root: BTreeMap<&Blake3Hex32, VecDeque<usize>> = BTreeMap::new();
    for (idx, &(_, new_bind)) in raw_added.iter().enumerate() {
        added_by_root
            .entry(&new_bind.dag_root)
            .or_default()
            .push_back(idx);
    }

    let mut matched_added: BTreeSet<usize> = BTreeSet::new();
    let mut renamed_same_hash: Vec<RenamedTerm> = Vec::new();
    let mut removed: Vec<String> = Vec::new();

    for &(old_path, old_bind) in raw_removed {
        let found = added_by_root
            .get_mut(&old_bind.dag_root)
            .and_then(VecDeque::pop_front);
        match found {
            Some(idx) => {
                matched_added.insert(idx);
                let (new_path, new_bind) = raw_added[idx];
                renamed_same_hash.push(RenamedTerm {
                    old_path: old_path.clone(),
                    new_path: new_path.clone(),
                    dag_root: new_bind.dag_root.clone(),
                    dag_blob: new_bind.dag_blob.clone(),
                });
            }
            None => removed.push(old_path.clone()),
        }
    }

    let added: Vec<String> = raw_added
        .iter()
        .enumerate()
        .filter(|&(idx, _)| !matched_added.contains(&idx))
        .map(|(_, (new_path, _))| (*new_path).clone())
        .collect();
    (added, removed, renamed_same_hash)
}

/// 3-way hash-addressed namespace merge (`base`, `ours`, `theirs`).
///
/// - Identical bindings or identical `dag_root` on both sides auto-resolve cleanly.
/// - Single-side additions, updates, or deletions auto-resolve cleanly.
/// - Divergent `dag_root`s on the same path (or modify-vs-delete) return
///   [`MergeOutcome::Conflicts`] fail-closed without synthesizing a merged snapshot.
pub fn merge_snapshots(
    base: &NamespaceSnapshot,
    ours: &NamespaceSnapshot,
    theirs: &NamespaceSnapshot,
) -> Result<MergeOutcome, StoreError> {
    base.validate()?;
    ours.validate()?;
    theirs.validate()?;

    let mut all_paths: BTreeSet<&str> = BTreeSet::new();
    for k in base
        .terms
        .keys()
        .chain(ours.terms.keys())
        .chain(theirs.terms.keys())
    {
        all_paths.insert(k.as_str());
    }

    let mut merged_terms: BTreeMap<String, TermBinding> = BTreeMap::new();
    let mut conflicts: Vec<MergeConflict> = Vec::new();
    for path in all_paths {
        merge_single_path(
            path,
            base.terms.get(path),
            ours.terms.get(path),
            theirs.terms.get(path),
            &mut merged_terms,
            &mut conflicts,
        )?;
    }

    if !conflicts.is_empty() {
        return Ok(MergeOutcome::Conflicts(conflicts));
    }

    let patches = merge_patch_logs(&base.patches, &ours.patches, &theirs.patches)?;
    let max_gen = ours.generation.max(theirs.generation).max(base.generation);
    let next_gen = next_generation(max_gen)?;
    let parent_digest = ours.snapshot_digest()?;

    Ok(MergeOutcome::Clean(NamespaceSnapshot {
        generation: next_gen,
        parent_snapshot: Some(parent_digest),
        terms: merged_terms,
        patches,
    }))
}

fn merge_single_path(
    path: &str,
    b: Option<&TermBinding>,
    o: Option<&TermBinding>,
    t: Option<&TermBinding>,
    merged_terms: &mut BTreeMap<String, TermBinding>,
    conflicts: &mut Vec<MergeConflict>,
) -> Result<(), StoreError> {
    if o == t {
        if let Some(binding) = o {
            insert_bounded_term(merged_terms, path, binding.clone())?;
        }
        return Ok(());
    }
    if o == b {
        if let Some(binding) = t {
            insert_bounded_term(merged_terms, path, binding.clone())?;
        }
        return Ok(());
    }
    if t == b {
        if let Some(binding) = o {
            insert_bounded_term(merged_terms, path, binding.clone())?;
        }
        return Ok(());
    }
    if let (Some(ob), Some(tb)) = (o, t) {
        if ob.dag_root == tb.dag_root {
            match merge_same_root_binding(ob, tb)? {
                Ok(resolved) => return insert_bounded_term(merged_terms, path, resolved),
                Err(reason) => {
                    conflicts.push(MergeConflict {
                        path: path.to_string(),
                        base_root: b.map(|x| x.dag_root.clone()),
                        ours_root: Some(ob.dag_root.clone()),
                        theirs_root: Some(tb.dag_root.clone()),
                        reason,
                    });
                    return Ok(());
                }
            }
        }
    }
    let reason = match (o, t) {
        (Some(_), Some(_)) => "divergent dag_root on both branches".to_string(),
        (Some(_), None) => "modified on ours, deleted on theirs".to_string(),
        (None, Some(_)) => "deleted on ours, modified on theirs".to_string(),
        (None, None) => "unexpected empty divergence".to_string(),
    };
    conflicts.push(MergeConflict {
        path: path.to_string(),
        base_root: b.map(|x| x.dag_root.clone()),
        ours_root: o.map(|x| x.dag_root.clone()),
        theirs_root: t.map(|x| x.dag_root.clone()),
        reason,
    });
    Ok(())
}

fn merge_patch_logs(
    base: &[PatchEntry],
    ours: &[PatchEntry],
    theirs: &[PatchEntry],
) -> Result<Vec<PatchEntry>, StoreError> {
    let mut seen: BTreeSet<&PatchEntry> = BTreeSet::new();
    let mut patches: Vec<PatchEntry> = Vec::new();
    for p in base.iter().chain(ours.iter()).chain(theirs.iter()) {
        if !seen.insert(p) {
            continue;
        }
        if patches.len() >= MAX_UCM_PATCHES {
            return Err(ucm_err(
                E_UCM_CAPACITY_EXCEEDED,
                format!("merged patch log exceeds {MAX_UCM_PATCHES}"),
            ));
        }
        patches.push(p.clone());
    }
    Ok(patches)
}

/// Build and verify a [`RemoteClosurePlan`] for `path` + `npkg_v3_blob` from `storage` and `snap`.
///
/// Collects the cycle-safe transitive closure of `dag_blob`s reachable via `callee_roots` in
/// `snap.terms`, adds `npkg_v3_blob`, verifies all blobs exist with exact BLAKE3 digests and
/// that `npkg_v3_blob` starts with `NPKG\x03\x00\x00\x00`, and returns a plan with
/// `execution_admitted() == false`.
pub fn build_remote_closure_plan<S: SlotStoragePort>(
    storage: &S,
    snap: &NamespaceSnapshot,
    path: &UcmPath,
    npkg_v3_blob: Blake3Hex32,
) -> Result<RemoteClosurePlan, StoreError> {
    snap.validate()?;
    let root_binding = match snap.terms.get(path.as_str()) {
        Some(binding) => binding,
        None => {
            return Err(ucm_err(
                E_UCM_TERM_NOT_FOUND,
                format!("term `{}` not found in namespace snapshot", path.as_str()),
            ));
        }
    };

    let mut by_root: BTreeMap<&Blake3Hex32, Vec<&TermBinding>> = BTreeMap::new();
    for binding in snap.terms.values() {
        by_root.entry(&binding.dag_root).or_default().push(binding);
    }

    let mut blob_set: BTreeSet<Blake3Hex32> = BTreeSet::new();
    let mut npkg_blobs: BTreeSet<Blake3Hex32> = BTreeSet::new();
    insert_bounded_blob(&mut blob_set, root_binding.dag_blob.clone())?;
    insert_bounded_blob(&mut blob_set, npkg_v3_blob.clone())?;
    npkg_blobs.insert(npkg_v3_blob.clone());
    collect_callee_closure_blobs(&by_root, root_binding, &mut blob_set, &mut npkg_blobs)?;

    let closure_blobs: Vec<Blake3Hex32> = blob_set.into_iter().collect();
    let plan = RemoteClosurePlan::new(
        path,
        root_binding.dag_blob.clone(),
        root_binding.dag_root.clone(),
        npkg_v3_blob,
        closure_blobs,
    )?;
    let _ = verify_remote_closure_blobs(storage, &plan)?;
    for dep_npkg in &npkg_blobs {
        let raw = fetch_verified_closure_blob(storage, dep_npkg)?;
        verify_npkg_v3_container_bytes(&raw)?;
    }
    Ok(plan)
}

fn insert_bounded_blob(
    blob_set: &mut BTreeSet<Blake3Hex32>,
    digest: Blake3Hex32,
) -> Result<(), StoreError> {
    if !blob_set.contains(&digest) && blob_set.len() >= MAX_UCM_CLOSURE_BLOBS {
        return Err(ucm_err(
            E_UCM_CAPACITY_EXCEEDED,
            format!("remote closure exceeds {MAX_UCM_CLOSURE_BLOBS} blobs"),
        ));
    }
    blob_set.insert(digest);
    Ok(())
}

fn collect_callee_closure_blobs<'a>(
    by_root: &BTreeMap<&'a Blake3Hex32, Vec<&'a TermBinding>>,
    root_binding: &'a TermBinding,
    blob_set: &mut BTreeSet<Blake3Hex32>,
    npkg_blobs: &mut BTreeSet<Blake3Hex32>,
) -> Result<(), StoreError> {
    let mut visited_roots: BTreeSet<Blake3Hex32> = BTreeSet::new();
    let mut queue: VecDeque<&TermBinding> = VecDeque::new();
    visited_roots.insert(root_binding.dag_root.clone());
    queue.push_back(root_binding);

    let mut steps = 0usize;
    while let Some(curr) = queue.pop_front() {
        steps = steps.saturating_add(1);
        if steps > MAX_UCM_TRAVERSAL_STEPS {
            return Err(ucm_err(
                E_UCM_CAPACITY_EXCEEDED,
                format!("remote closure traversal exceeded {MAX_UCM_TRAVERSAL_STEPS} steps"),
            ));
        }
        for callee_root in &curr.callee_roots {
            if !visited_roots.insert(callee_root.clone()) {
                continue;
            }
            let Some(callee_bindings) = by_root.get(callee_root) else {
                return Err(ucm_err(
                    E_UCM_CLOSURE_BLOB_MISSING,
                    format!(
                        "callee root `{}` cannot be resolved in namespace snapshot",
                        callee_root.to_hex()
                    ),
                ));
            };
            for cb in callee_bindings {
                insert_bounded_blob(blob_set, cb.dag_blob.clone())?;
                if let Some(ref dep_npkg) = cb.npkg_v3_blob {
                    insert_bounded_blob(blob_set, dep_npkg.clone())?;
                    npkg_blobs.insert(dep_npkg.clone());
                }
                queue.push_back(cb);
            }
        }
    }
    Ok(())
}

fn fetch_verified_closure_blob<S: SlotStoragePort>(
    storage: &S,
    digest: &Blake3Hex32,
) -> Result<Vec<u8>, StoreError> {
    let bytes = match storage.get_blob(digest)? {
        Some(raw) => raw,
        None => {
            return Err(ucm_err(
                E_UCM_CLOSURE_BLOB_MISSING,
                format!("closure blob `{}` missing from storage", digest.to_hex()),
            ));
        }
    };
    let actual = Blake3Hex32::of_bytes(&bytes);
    if &actual != digest {
        return Err(StoreError::BlobDigestMismatch {
            expected: digest.clone(),
            actual,
        });
    }
    Ok(bytes)
}

/// Fail-closed integrity check for a [`RemoteClosurePlan`] against `storage`.
///
/// Verifies every blob in `plan.closure_blobs()` exists in `storage` with an exact BLAKE3 match
/// and enforces Verus structural `.npkg` v3 validation (`verify_npkg_v3_structural_bytes`) on
/// `plan.npkg_v3_blob()` and any `.npkg` container blob in the closure. Returns the number of
/// verified blobs.
pub fn verify_remote_closure_blobs<S: SlotStoragePort>(
    storage: &S,
    plan: &RemoteClosurePlan,
) -> Result<usize, StoreError> {
    let _ = UcmPath::parse(plan.term_path())?;
    if plan.execution_admitted() {
        return Err(ucm_err(
            E_UCM_CLOSURE_INVALID,
            "remote closure plan cannot carry execution_admitted=true",
        ));
    }
    validate_closure_blob_list(plan.closure_blobs(), plan.dag_blob(), plan.npkg_v3_blob())?;

    let mut verified_count = 0usize;
    for digest in plan.closure_blobs() {
        let bytes = fetch_verified_closure_blob(storage, digest)?;
        if digest == plan.npkg_v3_blob()
            || bytes.starts_with(b"NPKG")
            || bytes.starts_with(b"UNPK")
        {
            verify_npkg_v3_container_bytes(&bytes)?;
        }
        verified_count = verified_count.saturating_add(1);
    }

    Ok(verified_count)
}

/// Fail-closed Verus structural verification for a `.npkg` v3 executable container blob.
pub fn verify_npkg_v3_container_bytes(bytes: &[u8]) -> Result<(), StoreError> {
    if !is_npkg_v3_magic(bytes) {
        return Err(ucm_err(
            E_UCM_INVALID_NPKG_V3,
            "blob does not start with canonical .npkg v3 magic (NPKG\\x03\\x00\\x00\\x00)",
        ));
    }
    let _ = verify_npkg_v3_structural_bytes(bytes).map_err(|e| {
        ucm_err(
            E_UCM_INVALID_NPKG_V3,
            format!("blob failed Verus structural .npkg v3 check: {e}"),
        )
    })?;
    Ok(())
}

/// Returns `true` iff `bytes` begins with canonical `.npkg` v3 magic (`NPKG\x03\x00\x00\x00`).
#[must_use]
pub fn is_npkg_v3_magic(bytes: &[u8]) -> bool {
    match bytes.get(..NPKG_V3_MAGIC.len()) {
        Some(prefix) => prefix == NPKG_V3_MAGIC,
        None => false,
    }
}

fn next_generation(curr: u64) -> Result<u64, StoreError> {
    curr.checked_add(1).ok_or_else(|| {
        ucm_err(
            E_UCM_CAPACITY_EXCEEDED,
            "namespace generation counter overflowed u64::MAX",
        )
    })
}

fn insert_bounded_term(
    terms: &mut BTreeMap<String, TermBinding>,
    path: &str,
    binding: TermBinding,
) -> Result<(), StoreError> {
    if !terms.contains_key(path) && terms.len() >= MAX_UCM_TERMS {
        return Err(ucm_err(
            E_UCM_CAPACITY_EXCEEDED,
            format!("merged namespace exceeds {MAX_UCM_TERMS} terms"),
        ));
    }
    terms.insert(path.to_string(), binding);
    Ok(())
}

fn merge_optional_digest(
    ours: Option<&Blake3Hex32>,
    theirs: Option<&Blake3Hex32>,
    label: &str,
) -> Result<Option<Blake3Hex32>, String> {
    match (ours, theirs) {
        (Some(a), Some(b)) if a != b => Err(format!("conflicting {label} on same dag_root")),
        (Some(a), _) => Ok(Some(a.clone())),
        (None, Some(b)) => Ok(Some(b.clone())),
        (None, None) => Ok(None),
    }
}

fn merge_same_root_binding(
    ours: &TermBinding,
    theirs: &TermBinding,
) -> Result<Result<TermBinding, String>, StoreError> {
    if ours.dag_blob != theirs.dag_blob || ours.signature_digest != theirs.signature_digest {
        return Ok(Err(
            "same dag_root but divergent dag_blob or signature_digest".to_string(),
        ));
    }
    let spec_id = match merge_optional_digest(
        ours.spec_id.as_ref(),
        theirs.spec_id.as_ref(),
        "spec_id",
    ) {
        Ok(v) => v,
        Err(reason) => return Ok(Err(reason)),
    };
    let npkg_v3_blob = match merge_optional_digest(
        ours.npkg_v3_blob.as_ref(),
        theirs.npkg_v3_blob.as_ref(),
        "npkg_v3_blob",
    ) {
        Ok(v) => v,
        Err(reason) => return Ok(Err(reason)),
    };
    let doc_summary = if ours.doc_summary.is_empty() {
        theirs.doc_summary.clone()
    } else if theirs.doc_summary.is_empty() || ours.doc_summary == theirs.doc_summary {
        ours.doc_summary.clone()
    } else {
        return Ok(Err(
            "conflicting non-empty doc_summary on same dag_root".to_string(),
        ));
    };
    let mut merged_callees: BTreeSet<Blake3Hex32> = BTreeSet::new();
    for root in ours.callee_roots.iter().chain(theirs.callee_roots.iter()) {
        merged_callees.insert(root.clone());
    }
    if merged_callees.len() > MAX_UCM_CALLEE_ROOTS {
        return Err(ucm_err(
            E_UCM_CAPACITY_EXCEEDED,
            format!(
                "merged callee_roots count {} exceeds {MAX_UCM_CALLEE_ROOTS}",
                merged_callees.len()
            ),
        ));
    }
    Ok(Ok(TermBinding {
        dag_blob: ours.dag_blob.clone(),
        dag_root: ours.dag_root.clone(),
        signature_digest: ours.signature_digest.clone(),
        spec_id,
        npkg_v3_blob,
        callee_roots: merged_callees.into_iter().collect(),
        doc_summary,
    }))
}

fn compute_reverse_dep_frontier(
    snap: &NamespaceSnapshot,
    updated_path: &str,
    old_root: &Blake3Hex32,
) -> Result<Vec<String>, StoreError> {
    let mut rev_edges: BTreeMap<&Blake3Hex32, Vec<(&str, &Blake3Hex32)>> = BTreeMap::new();
    for (term_path, binding) in &snap.terms {
        if term_path.as_str() == updated_path {
            continue;
        }
        for callee_root in &binding.callee_roots {
            rev_edges
                .entry(callee_root)
                .or_default()
                .push((term_path.as_str(), &binding.dag_root));
        }
    }

    let mut worklist: VecDeque<&Blake3Hex32> = VecDeque::new();
    let mut visited_roots: BTreeSet<&Blake3Hex32> = BTreeSet::new();
    let mut affected: BTreeSet<String> = BTreeSet::new();

    visited_roots.insert(old_root);
    worklist.push_back(old_root);

    let mut steps = 0usize;
    while let Some(curr_root) = worklist.pop_front() {
        steps = steps.saturating_add(1);
        if steps > MAX_UCM_TRAVERSAL_STEPS {
            return Err(ucm_err(
                E_UCM_CAPACITY_EXCEEDED,
                format!(
                    "reverse-dependency traversal exceeded {MAX_UCM_TRAVERSAL_STEPS} steps"
                ),
            ));
        }
        if let Some(dependents) = rev_edges.get(curr_root) {
            for &(dep_path, dep_root) in dependents {
                if affected.insert(dep_path.to_string()) {
                    if affected.len() > MAX_UCM_AFFECTED_DEPENDENTS {
                        return Err(ucm_err(
                            E_UCM_CAPACITY_EXCEEDED,
                            format!(
                                "affected_dependents exceeded {MAX_UCM_AFFECTED_DEPENDENTS}"
                            ),
                        ));
                    }
                    if visited_roots.insert(dep_root) {
                        worklist.push_back(dep_root);
                    }
                }
            }
        }
    }

    Ok(affected.into_iter().collect())
}

fn check_wire_size(len: usize) -> Result<(), StoreError> {
    if len > MAX_UCM_SNAPSHOT_BYTES {
        return Err(ucm_err(
            E_UCM_WIRE_TOO_LARGE,
            format!("NUCM snapshot wire size {len} exceeds {MAX_UCM_SNAPSHOT_BYTES} bytes"),
        ));
    }
    Ok(())
}

fn encode_u32_len(out: &mut Vec<u8>, len: usize, label: &str) -> Result<(), StoreError> {
    let val = u32::try_from(len).map_err(|_| {
        ucm_err(
            E_UCM_CAPACITY_EXCEEDED,
            format!("{label} length {len} exceeds u32::MAX"),
        )
    })?;
    out.extend_from_slice(&val.to_le_bytes());
    Ok(())
}

fn encode_str(out: &mut Vec<u8>, s: &str, label: &str) -> Result<(), StoreError> {
    encode_u32_len(out, s.len(), label)?;
    out.extend_from_slice(s.as_bytes());
    Ok(())
}

fn encode_opt_digest(out: &mut Vec<u8>, digest: Option<&Blake3Hex32>) {
    match digest {
        None => out.push(0x00),
        Some(d) => {
            out.push(0x01);
            out.extend_from_slice(d.as_bytes());
        }
    }
}

fn encode_term_binding(out: &mut Vec<u8>, binding: &TermBinding) -> Result<(), StoreError> {
    let TermBinding {
        dag_blob,
        dag_root,
        signature_digest,
        spec_id,
        npkg_v3_blob,
        callee_roots,
        doc_summary,
    } = binding;
    out.extend_from_slice(dag_blob.as_bytes());
    out.extend_from_slice(dag_root.as_bytes());
    out.extend_from_slice(signature_digest.as_bytes());
    encode_opt_digest(out, spec_id.as_ref());
    encode_opt_digest(out, npkg_v3_blob.as_ref());
    encode_u32_len(out, callee_roots.len(), "callee_roots")?;
    for root in callee_roots {
        out.extend_from_slice(root.as_bytes());
    }
    encode_str(out, doc_summary, "doc_summary")?;
    Ok(())
}

fn encode_patch_entry(out: &mut Vec<u8>, patch: &PatchEntry) -> Result<(), StoreError> {
    let PatchEntry {
        old_root,
        new_root,
        alpha_equivalent,
        affected_dependents,
    } = patch;
    out.extend_from_slice(old_root.as_bytes());
    out.extend_from_slice(new_root.as_bytes());
    out.push(if *alpha_equivalent { 0x01 } else { 0x00 });
    encode_u32_len(out, affected_dependents.len(), "affected_dependents")?;
    for dep in affected_dependents {
        encode_str(out, dep, "affected_dependent")?;
    }
    Ok(())
}

struct WireReader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> WireReader<'a> {
    const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    const fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], StoreError> {
        let end = self.pos.checked_add(len).ok_or_else(|| {
            ucm_err(E_UCM_WIRE_TRUNCATED, "wire cursor overflow")
        })?;
        let slice = self.bytes.get(self.pos..end).ok_or_else(|| {
            ucm_err(
                E_UCM_WIRE_TRUNCATED,
                format!(
                    "unexpected EOF reading {len} bytes at offset {}",
                    self.pos
                ),
            )
        })?;
        self.pos = end;
        Ok(slice)
    }

    fn read_array<const N: usize>(&mut self) -> Result<[u8; N], StoreError> {
        let slice = self.read_slice(N)?;
        let mut out = [0u8; N];
        out.copy_from_slice(slice);
        Ok(out)
    }

    fn read_u8(&mut self) -> Result<u8, StoreError> {
        let arr = self.read_array::<1>()?;
        Ok(arr[0])
    }

    fn read_u32_le_as_usize(&mut self) -> Result<usize, StoreError> {
        let val = u32::from_le_bytes(self.read_array::<4>()?);
        usize::try_from(val).map_err(|_| {
            ucm_err(
                E_UCM_CAPACITY_EXCEEDED,
                "wire u32 length exceeds host usize",
            )
        })
    }

    fn read_u64_le(&mut self) -> Result<u64, StoreError> {
        Ok(u64::from_le_bytes(self.read_array::<8>()?))
    }

    fn read_digest(&mut self) -> Result<Blake3Hex32, StoreError> {
        Ok(Blake3Hex32::from_bytes(self.read_array::<32>()?))
    }

    fn read_opt_digest(&mut self) -> Result<Option<Blake3Hex32>, StoreError> {
        match self.read_u8()? {
            0x00 => Ok(None),
            0x01 => Ok(Some(self.read_digest()?)),
            tag => Err(ucm_err(
                E_UCM_WIRE_NON_CANONICAL,
                format!("invalid optional digest tag 0x{tag:02x}"),
            )),
        }
    }

    fn read_bool(&mut self) -> Result<bool, StoreError> {
        match self.read_u8()? {
            0x00 => Ok(false),
            0x01 => Ok(true),
            tag => Err(ucm_err(
                E_UCM_WIRE_NON_CANONICAL,
                format!("invalid bool tag 0x{tag:02x}"),
            )),
        }
    }

    fn read_str(&mut self, max_len: usize) -> Result<String, StoreError> {
        let len = self.read_u32_le_as_usize()?;
        if len > max_len {
            return Err(ucm_err(
                E_UCM_CAPACITY_EXCEEDED,
                format!("wire string length {len} exceeds max {max_len}"),
            ));
        }
        let raw = self.read_slice(len)?;
        let s = core::str::from_utf8(raw).map_err(|err| {
            ucm_err(E_UCM_WIRE_INVALID_UTF8, format!("invalid UTF-8 string: {err}"))
        })?;
        Ok(s.to_string())
    }
}

fn check_wire_min_remaining(
    count: usize,
    min_item_bytes: usize,
    remaining: usize,
    label: &str,
) -> Result<(), StoreError> {
    let min_needed = count.saturating_mul(min_item_bytes);
    if min_needed > remaining {
        return Err(ucm_err(
            E_UCM_WIRE_TRUNCATED,
            format!(
                "wire {label} count {count} requires at least {min_needed} bytes, only {remaining} remain"
            ),
        ));
    }
    Ok(())
}

fn decode_terms_map(
    cursor: &mut WireReader<'_>,
) -> Result<BTreeMap<String, TermBinding>, StoreError> {
    let term_count = cursor.read_u32_le_as_usize()?;
    if term_count > MAX_UCM_TERMS {
        return Err(ucm_err(
            E_UCM_CAPACITY_EXCEEDED,
            format!("decoded terms count {term_count} exceeds {MAX_UCM_TERMS}"),
        ));
    }
    check_wire_min_remaining(
        term_count,
        MIN_TERM_ENTRY_WIRE_BYTES,
        cursor.remaining(),
        "terms",
    )?;
    let mut terms: BTreeMap<String, TermBinding> = BTreeMap::new();
    let mut prev_key: Option<String> = None;
    for _ in 0..term_count {
        let path_raw = cursor.read_str(MAX_UCM_PATH_BYTES)?;
        let path = UcmPath::parse(&path_raw)?;
        if let Some(ref prev) = prev_key {
            if path.as_str() <= prev.as_str() {
                return Err(ucm_err(
                    E_UCM_WIRE_NON_CANONICAL,
                    format!(
                        "term key `{}` is duplicate or out of strict ascending order after `{prev}`",
                        path.as_str()
                    ),
                ));
            }
        }
        let binding = decode_term_binding(cursor)?;
        prev_key = Some(path.as_str().to_string());
        terms.insert(path.as_str().to_string(), binding);
    }
    Ok(terms)
}

fn decode_patches_vec(cursor: &mut WireReader<'_>) -> Result<Vec<PatchEntry>, StoreError> {
    let patch_count = cursor.read_u32_le_as_usize()?;
    if patch_count > MAX_UCM_PATCHES {
        return Err(ucm_err(
            E_UCM_CAPACITY_EXCEEDED,
            format!("decoded patches count {patch_count} exceeds {MAX_UCM_PATCHES}"),
        ));
    }
    check_wire_min_remaining(
        patch_count,
        MIN_PATCH_ENTRY_WIRE_BYTES,
        cursor.remaining(),
        "patches",
    )?;
    let mut patches: Vec<PatchEntry> = Vec::with_capacity(patch_count);
    for _ in 0..patch_count {
        patches.push(decode_patch_entry(cursor)?);
    }
    Ok(patches)
}

fn decode_term_binding(cursor: &mut WireReader<'_>) -> Result<TermBinding, StoreError> {
    let dag_blob = cursor.read_digest()?;
    let dag_root = cursor.read_digest()?;
    let signature_digest = cursor.read_digest()?;
    let spec_id = cursor.read_opt_digest()?;
    let npkg_v3_blob = cursor.read_opt_digest()?;
    let callee_count = cursor.read_u32_le_as_usize()?;
    if callee_count > MAX_UCM_CALLEE_ROOTS {
        return Err(ucm_err(
            E_UCM_CAPACITY_EXCEEDED,
            format!("decoded callee_roots count {callee_count} exceeds {MAX_UCM_CALLEE_ROOTS}"),
        ));
    }
    check_wire_min_remaining(
        callee_count,
        MIN_CALLEE_ROOT_WIRE_BYTES,
        cursor.remaining(),
        "callee_roots",
    )?;
    let mut callee_roots: Vec<Blake3Hex32> = Vec::with_capacity(callee_count);
    for _ in 0..callee_count {
        callee_roots.push(cursor.read_digest()?);
    }
    let doc_summary = cursor.read_str(MAX_UCM_DOC_SUMMARY_BYTES)?;
    Ok(TermBinding {
        dag_blob,
        dag_root,
        signature_digest,
        spec_id,
        npkg_v3_blob,
        callee_roots,
        doc_summary,
    })
}

fn decode_patch_entry(cursor: &mut WireReader<'_>) -> Result<PatchEntry, StoreError> {
    let old_root = cursor.read_digest()?;
    let new_root = cursor.read_digest()?;
    let alpha_equivalent = cursor.read_bool()?;
    let dep_count = cursor.read_u32_le_as_usize()?;
    if dep_count > MAX_UCM_AFFECTED_DEPENDENTS {
        return Err(ucm_err(
            E_UCM_CAPACITY_EXCEEDED,
            format!(
                "decoded affected_dependents count {dep_count} exceeds {MAX_UCM_AFFECTED_DEPENDENTS}"
            ),
        ));
    }
    check_wire_min_remaining(
        dep_count,
        MIN_DEPENDENT_WIRE_BYTES,
        cursor.remaining(),
        "affected_dependents",
    )?;
    let mut affected_dependents: Vec<String> = Vec::with_capacity(dep_count);
    for _ in 0..dep_count {
        let raw_dep = cursor.read_str(MAX_UCM_PATH_BYTES)?;
        let dep = UcmPath::parse(&raw_dep)?;
        affected_dependents.push(dep.as_str().to_string());
    }
    Ok(PatchEntry {
        old_root,
        new_root,
        alpha_equivalent,
        affected_dependents,
    })
}
