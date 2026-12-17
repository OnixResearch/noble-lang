//! Verus-verified Pure `#![no_std]` Zero-Dependency Base `.olean` Staging, `LEAN_PATH`
//! Ordering, Cache-Key Derivation, and Manifest Integrity Core (`r[TCBGLUE-SANDBOX-01]`).
//!
//! Guarantees proven by Verus (`--no-cheating`):
//! - Strict `LEAN_PATH` ordering (`validate_staged_lean_path_order`): `out_dir` is strictly
//!   index `0`, every subsequent entry is a verified `StagedBaseDir`, and raw `--olean-dir`
//!   (`RawUntrustedOleanDir`) is ALWAYS rejected fail-closed.
//! - Option B sandbox `LEAN_PATH` ordering (`validate_sandbox_lean_path_order`): pinned `/base`
//!   strictly precedes `/work` when base closure is present, never raw untrusted dirs.
//! - Pure `#![no_std]` content-addressed cache-key derivation matching
//!   `BLAKE3("noble-optb-base-olean-stage/v1\0" || lean_sha256 || "\0" || libleanshared_sha256 || "\0" || closure_b3)`.
//! - Enumerated-only directory staging (`validate_enumerated_stage_entries`): rejects any
//!   symlink, non-regular file, unlisted extra file, or missing required file.
//! - Manifest BLAKE3 integrity & toolchain/closure/key pin matching (`validate_base_olean_manifest_integrity`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::text_early_cutoff::Blake3HasherNoStd;

/// Exact domain tag `b"noble-optb-base-olean-stage/v1"` (`30` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BASE_OLEAN_STAGE_KEY_DOMAIN_BYTES: [u8; 30] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 111u8, 112u8, 116u8, 98u8, 45u8, 98u8, 97u8, 115u8,
    101u8, 45u8, 111u8, 108u8, 101u8, 97u8, 110u8, 45u8, 115u8, 116u8, 97u8, 103u8, 101u8, 47u8,
    118u8, 49u8,
];

/// Required Unix permission bits for sealed read-only `.olean` files (`0o400`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BASE_OLEAN_FILE_MODE_SEALED: u32 = 0o400;

/// Required Unix permission bits for sealed staging directories (`0o500`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BASE_OLEAN_DIR_MODE_SEALED: u32 = 0o500;

/// Maximum permitted single `.olean` file size (`256 MiB`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const BASE_OLEAN_MAX_SINGLE_BYTES: u64 = 256 * 1024 * 1024;

/// Closed classification of `LEAN_PATH` directory entries.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeanPathEntryKind {
    /// Ephemeral compilation output directory (`out_dir` / `/work`).
    OutOleanDir,
    /// Verified, sealed `0o500` base `.olean` staging directory (`staged_base` / `/base`).
    StagedBaseDir,
    /// Raw user/caller `--olean-dir` — ALWAYS forbidden in verified `LEAN_PATH`.
    RawUntrustedOleanDir,
}

/// Closed classification of verified base `.olean` manifest schema versions.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseOleanManifestVersion {
    V1Sha256Only,
    V2WithBlake3,
}

/// Closed fail-closed error enum for base `.olean` staging and `LEAN_PATH` enforcement.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseOleanStageCoreError {
    EmptyLeanPath,
    InvalidLeanPathOrder,
    RawOleanDirForbidden,
    SymlinkForbidden,
    NonRegularEntry,
    ExtraFileForbidden,
    MissingRequiredFile,
    InvalidManifestSchema,
    ModuleCountMismatch,
    ToolchainMismatch,
    ClosureMismatch,
    CacheKeyMismatch,
    ManifestDigestMismatch,
    FileOversized,
}

/// Structured input for verifying a base `.olean` stage manifest (ZERO `..` wildcards).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BaseOleanManifestAuditInput {
    pub is_schema_v1: bool,
    pub is_schema_v2: bool,
    pub has_blake3_map: bool,
    pub expected_module_count: usize,
    pub sha256_map_len: usize,
    pub blake3_map_len: usize,
    pub lean_sha256_matches: bool,
    pub libleanshared_sha256_matches: bool,
    pub base_closure_matches: bool,
    pub cache_key_matches: bool,
    pub manifest_blake3_matches: bool,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Pure spec predicate for valid staged `LEAN_PATH` order:
/// index `0` is strictly `OutOleanDir`, all remaining entries are `StagedBaseDir`,
/// and `RawUntrustedOleanDir` never appears at any index.
pub open spec fn spec_valid_staged_lean_path(entries: Seq<LeanPathEntryKind>) -> bool {
    entries.len() >= 1
        && entries[0] == LeanPathEntryKind::OutOleanDir
        && (forall|i: int| 1 <= i < entries.len() ==> #[trigger] entries[i] == LeanPathEntryKind::StagedBaseDir)
}

/// Pure spec predicate that `RawUntrustedOleanDir` does not appear anywhere in `entries`.
pub open spec fn spec_no_raw_olean_dir(entries: Seq<LeanPathEntryKind>) -> bool {
    forall|i: int| 0 <= i < entries.len() ==> #[trigger] entries[i] != LeanPathEntryKind::RawUntrustedOleanDir
}

/// Pure spec predicate for Option B sandbox `LEAN_PATH`:
/// with base closure: exact `[StagedBaseDir, OutOleanDir]` (`/base:/work`),
/// without base closure: exact `[OutOleanDir]` (`/work`).
pub open spec fn spec_valid_sandbox_lean_path(has_base: bool, entries: Seq<LeanPathEntryKind>) -> bool {
    if has_base {
        entries.len() == 2
            && entries[0] == LeanPathEntryKind::StagedBaseDir
            && entries[1] == LeanPathEntryKind::OutOleanDir
    } else {
        entries.len() == 1
            && entries[0] == LeanPathEntryKind::OutOleanDir
    }
}

/// Proves that any valid staged `LEAN_PATH` never contains `RawUntrustedOleanDir`.
pub proof fn lemma_valid_staged_lean_path_forbids_raw(entries: Seq<LeanPathEntryKind>)
    requires
        spec_valid_staged_lean_path(entries),
    ensures
        spec_no_raw_olean_dir(entries),
{
    assert forall|i: int| 0 <= i < entries.len() implies entries[i] != LeanPathEntryKind::RawUntrustedOleanDir by {
        if i == 0 {
            assert(entries[0] == LeanPathEntryKind::OutOleanDir);
        } else {
            assert(entries[i] == LeanPathEntryKind::StagedBaseDir);
        }
    }
}

/// Proves that any valid Option B sandbox `LEAN_PATH` never contains `RawUntrustedOleanDir`.
pub proof fn lemma_valid_sandbox_lean_path_forbids_raw(has_base: bool, entries: Seq<LeanPathEntryKind>)
    requires
        spec_valid_sandbox_lean_path(has_base, entries),
    ensures
        spec_no_raw_olean_dir(entries),
{
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (k == LeanPathEntryKind::RawUntrustedOleanDir),
))]
#[inline]
fn is_raw_untrusted_dir(k: LeanPathEntryKind) -> bool {
    match k {
        LeanPathEntryKind::RawUntrustedOleanDir => true,
        LeanPathEntryKind::OutOleanDir | LeanPathEntryKind::StagedBaseDir => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (k == LeanPathEntryKind::OutOleanDir),
))]
#[inline]
fn is_out_olean_dir(k: LeanPathEntryKind) -> bool {
    match k {
        LeanPathEntryKind::OutOleanDir => true,
        LeanPathEntryKind::StagedBaseDir | LeanPathEntryKind::RawUntrustedOleanDir => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (k == LeanPathEntryKind::StagedBaseDir),
))]
#[inline]
fn is_staged_base_dir(k: LeanPathEntryKind) -> bool {
    match k {
        LeanPathEntryKind::StagedBaseDir => true,
        LeanPathEntryKind::OutOleanDir | LeanPathEntryKind::RawUntrustedOleanDir => false,
    }
}

/// Enforce strict `LEAN_PATH` ordering (`[OutOleanDir, StagedBaseDir...]`, strictly forbidding
/// `RawUntrustedOleanDir` at any position and enforcing `OutOleanDir` strictly at index 0).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => spec_valid_staged_lean_path(entries@) && spec_no_raw_olean_dir(entries@),
            Err(BaseOleanStageCoreError::EmptyLeanPath) => entries@.len() == 0,
            Err(BaseOleanStageCoreError::RawOleanDirForbidden) => !spec_no_raw_olean_dir(entries@),
            Err(BaseOleanStageCoreError::InvalidLeanPathOrder) => !spec_valid_staged_lean_path(entries@),
            Err(_) => false,
        }
))]
pub fn validate_staged_lean_path_order(
    entries: &[LeanPathEntryKind],
) -> Result<(), BaseOleanStageCoreError> {
    if entries.len() == 0 {
        return Err(BaseOleanStageCoreError::EmptyLeanPath);
    }
    // Check raw untrusted dir ban across all positions first so RawOleanDirForbidden takes precedence.
    let mut r: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= r <= entries@.len(),
            forall|k: int| 0 <= k < r as int ==> #[trigger] entries@[k] != LeanPathEntryKind::RawUntrustedOleanDir,
        decreases entries@.len() - r,
    ))]
    while r < entries.len() {
        if is_raw_untrusted_dir(entries[r]) {
            return Err(BaseOleanStageCoreError::RawOleanDirForbidden);
        }
        r = r + 1;
    }
    if !is_out_olean_dir(entries[0]) {
        return Err(BaseOleanStageCoreError::InvalidLeanPathOrder);
    }
    let mut i: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= entries@.len(),
            entries@[0] == LeanPathEntryKind::OutOleanDir,
            spec_no_raw_olean_dir(entries@),
            forall|k: int| 1 <= k < i as int ==> #[trigger] entries@[k] == LeanPathEntryKind::StagedBaseDir,
        decreases entries@.len() - i,
    ))]
    while i < entries.len() {
        if !is_staged_base_dir(entries[i]) {
            return Err(BaseOleanStageCoreError::InvalidLeanPathOrder);
        }
        i = i + 1;
    }
    Ok(())
}

/// Enforce strict Option B sandbox `LEAN_PATH` ordering (`/base:/work` when `has_base`,
/// `/work` otherwise, never `RawUntrustedOleanDir`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => spec_valid_sandbox_lean_path(has_base, entries@) && spec_no_raw_olean_dir(entries@),
            Err(_) => !spec_valid_sandbox_lean_path(has_base, entries@),
        }
))]
pub fn validate_sandbox_lean_path_order(
    has_base: bool,
    entries: &[LeanPathEntryKind],
) -> Result<(), BaseOleanStageCoreError> {
    let mut r: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= r <= entries@.len(),
            forall|k: int| 0 <= k < r as int ==> #[trigger] entries@[k] != LeanPathEntryKind::RawUntrustedOleanDir,
        decreases entries@.len() - r,
    ))]
    while r < entries.len() {
        if is_raw_untrusted_dir(entries[r]) {
            return Err(BaseOleanStageCoreError::RawOleanDirForbidden);
        }
        r = r + 1;
    }
    if has_base {
        if entries.len() != 2
            || !is_staged_base_dir(entries[0])
            || !is_out_olean_dir(entries[1])
        {
            return Err(BaseOleanStageCoreError::InvalidLeanPathOrder);
        }
    } else if entries.len() != 1 || !is_out_olean_dir(entries[0]) {
        return Err(BaseOleanStageCoreError::InvalidLeanPathOrder);
    }
    Ok(())
}

/// Enforce enumerated-only directory staging: zero symlinks, zero non-regular files,
/// zero unlisted extra files, and exact cardinality match with the pinned closure (`expected_count`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => !saw_symlink && !saw_non_regular && !saw_extra && seen_unique_expected == expected_count,
            Err(BaseOleanStageCoreError::SymlinkForbidden) => saw_symlink,
            Err(BaseOleanStageCoreError::NonRegularEntry) => !saw_symlink && saw_non_regular,
            Err(BaseOleanStageCoreError::ExtraFileForbidden) => !saw_symlink && !saw_non_regular && (saw_extra || seen_unique_expected > expected_count),
            Err(BaseOleanStageCoreError::MissingRequiredFile) => !saw_symlink && !saw_non_regular && !saw_extra && seen_unique_expected < expected_count,
            Err(_) => false,
        }
))]
pub fn validate_enumerated_stage_entries(
    expected_count: usize,
    seen_unique_expected: usize,
    saw_symlink: bool,
    saw_non_regular: bool,
    saw_extra: bool,
) -> Result<(), BaseOleanStageCoreError> {
    if saw_symlink {
        return Err(BaseOleanStageCoreError::SymlinkForbidden);
    }
    if saw_non_regular {
        return Err(BaseOleanStageCoreError::NonRegularEntry);
    }
    if saw_extra || seen_unique_expected > expected_count {
        return Err(BaseOleanStageCoreError::ExtraFileForbidden);
    }
    if seen_unique_expected < expected_count {
        return Err(BaseOleanStageCoreError::MissingRequiredFile);
    }
    Ok(())
}

/// Audit a single staged `.olean` file's metadata: rejects symlinks, non-regular entries,
/// and files exceeding `max_bytes`. Returns `Ok(true)` iff the file is strictly `0o400`
/// (eligible for zero-copy hardlinking).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(hardlink_ok) => {
                !is_symlink
                    && is_regular_file
                    && file_len <= max_bytes
                    && (hardlink_ok <==> (mode_bits & 0o777u32) == BASE_OLEAN_FILE_MODE_SEALED)
            },
            Err(BaseOleanStageCoreError::SymlinkForbidden) => is_symlink,
            Err(BaseOleanStageCoreError::NonRegularEntry) => !is_symlink && !is_regular_file,
            Err(BaseOleanStageCoreError::FileOversized) => !is_symlink && is_regular_file && file_len > max_bytes,
            Err(_) => false,
        }
))]
pub fn audit_stage_file_metadata(
    is_symlink: bool,
    is_regular_file: bool,
    mode_bits: u32,
    file_len: u64,
    max_bytes: u64,
) -> Result<bool, BaseOleanStageCoreError> {
    if is_symlink {
        return Err(BaseOleanStageCoreError::SymlinkForbidden);
    }
    if !is_regular_file {
        return Err(BaseOleanStageCoreError::NonRegularEntry);
    }
    if file_len > max_bytes {
        return Err(BaseOleanStageCoreError::FileOversized);
    }
    Ok((mode_bits & 0o777u32) == BASE_OLEAN_FILE_MODE_SEALED)
}

/// Verify base `.olean` manifest schema, module counts, toolchain SHA-256 pins,
/// source closure BLAKE3, cache key, and manifest BLAKE3 digest (fail-closed, ZERO `..` wildcards).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(ver) => {
                input.sha256_map_len == input.expected_module_count
                    && input.lean_sha256_matches
                    && input.libleanshared_sha256_matches
                    && input.base_closure_matches
                    && input.cache_key_matches
                    && input.manifest_blake3_matches
                    && match ver {
                        BaseOleanManifestVersion::V2WithBlake3 => {
                            input.is_schema_v2
                                && !input.is_schema_v1
                                && input.has_blake3_map
                                && input.blake3_map_len == input.expected_module_count
                        },
                        BaseOleanManifestVersion::V1Sha256Only => {
                            input.is_schema_v1 && !input.is_schema_v2 && !input.has_blake3_map
                        },
                    }
            },
            Err(_) => true,
        }
))]
pub fn validate_base_olean_manifest_integrity(
    input: &BaseOleanManifestAuditInput,
) -> Result<BaseOleanManifestVersion, BaseOleanStageCoreError> {
    let BaseOleanManifestAuditInput {
        is_schema_v1,
        is_schema_v2,
        has_blake3_map,
        expected_module_count,
        sha256_map_len,
        blake3_map_len,
        lean_sha256_matches,
        libleanshared_sha256_matches,
        base_closure_matches,
        cache_key_matches,
        manifest_blake3_matches,
    } = *input;

    let version = if is_schema_v2
        && !is_schema_v1
        && has_blake3_map
        && blake3_map_len == expected_module_count
    {
        BaseOleanManifestVersion::V2WithBlake3
    } else if is_schema_v1 && !is_schema_v2 && !has_blake3_map {
        BaseOleanManifestVersion::V1Sha256Only
    } else {
        return Err(BaseOleanStageCoreError::InvalidManifestSchema);
    };

    if sha256_map_len != expected_module_count {
        return Err(BaseOleanStageCoreError::ModuleCountMismatch);
    }
    if !lean_sha256_matches || !libleanshared_sha256_matches {
        return Err(BaseOleanStageCoreError::ToolchainMismatch);
    }
    if !base_closure_matches {
        return Err(BaseOleanStageCoreError::ClosureMismatch);
    }
    if !cache_key_matches {
        return Err(BaseOleanStageCoreError::CacheKeyMismatch);
    }
    if !manifest_blake3_matches {
        return Err(BaseOleanStageCoreError::ManifestDigestMismatch);
    }
    Ok(version)
}

/// Compute the pure `#![no_std]` content-addressed base `.olean` stage cache key:
/// `BLAKE3("noble-optb-base-olean-stage/v1\0" || lean_sha || "\0" || liblean_sha || "\0" || closure_b3)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_base_olean_stage_cache_key_nostd(
    lean_sha: &[u8],
    liblean_sha: &[u8],
    closure_b3: &[u8],
) -> [u8; 32] {
    let sep = [0u8; 1];
    let mut h = Blake3HasherNoStd::new();
    h.update(&BASE_OLEAN_STAGE_KEY_DOMAIN_BYTES);
    h.update(&sep);
    h.update(lean_sha);
    h.update(&sep);
    h.update(liblean_sha);
    h.update(&sep);
    h.update(closure_b3);
    h.finalize()
}
