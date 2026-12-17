#![forbid(unsafe_code)]
//! Content-Addressed Verified Base `.olean` Staging for Option B (`base_olean_stage.rs`).
//! Cache key = `BLAKE3("noble-optb-base-olean-stage/v1\0" || lean_sha256 || "\0"
//! || libleanshared_sha256 || "\0" || base_closure_blake3)`. Fails closed on any symlink,
//! extra/missing file, toolchain/closure mismatch, manifest tamper, or 1-bit `.olean` flip.
//!
//! Speedup A (Wave 18): parallel single-read BLAKE3 verification (v2 manifest, backward-compatible
//! with v1 SHA-256 manifests) + zero-copy `0o400` hardlinking into a private `0o500` ephemeral
//! staging directory on the same filesystem (with safe `0o400` private-copy fallback across
//! filesystems or for non-`0o400` cache files).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read as _;
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, MetadataExt as _};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;

use serde::{Deserialize, Serialize};

use crate::pcc_elf::{apply_scrubbed_lean_env_with_paths, sha256_hex};
use super::custody::{
    PinnedToolchain, ReleaseDenial, PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD, SOURCE_CLOSURE_DOMAIN,
};
use super::option_b_sandbox::{
    create_private_subdir, safe_remove_private_tree, set_mode_optb, EphemeralPrivateDir,
};
use super::runner::{run_pinned_cmd_bounded, MAX_RELEASE_DIAG_OUTPUT_BYTES};

pub const BASE_OLEAN_STAGE_KEY_DOMAIN: &str = "noble-optb-base-olean-stage/v1";
pub const BASE_OLEAN_MANIFEST_DIGEST_DOMAIN: &str = "noble-optb-base-olean-manifest/v1";
pub const BASE_OLEAN_MANIFEST_SCHEMA: &str = "noble-optb-base-olean-stage-manifest/v1";
pub const BASE_OLEAN_MANIFEST_SCHEMA_V2: &str = "noble-optb-base-olean-stage-manifest/v2";
pub const BASE_OLEAN_MANIFEST_FILE: &str = "base-oleans-manifest.json";
pub const ENV_NOBLE_PCC_BASE_OLEANS_DIR: &str = "NOBLE_PCC_BASE_OLEANS_DIR";
pub const PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439: &str =
    "243d3e59b9ca49bd3f3f66a2756e7da082422b8334ef7deccbe8cfa968a77491";
pub const PINNED_RELEASE_SOURCE_CLOSURE_NOBLE_BASE_DEFS: &str =
    "778434c4bb56558fb3bdb7d8e6be140f3143f198fbf289477b71f9cfe184b952";

const MAX_MANIFEST_BYTES: u64 = 1024 * 1024;
const MAX_SINGLE_OLEAN_BYTES: u64 = 256 * 1024 * 1024;
const BASE_OLEAN_COMPILE_TIMEOUT_MS: u64 = 300_000;
static PUBLISH_SEQ: AtomicU64 = AtomicU64::new(1);

const ALL_BASE_MODULES: [&str; 11] = [
    "NobleMemSem", "X86_64MemSem", "X86_64LoopInv", "X86_64Avx2Sem", "X86_64Fnv1aSem",
    "X86_64MemEqSem", "X86_64CksumSem", "X86_64RespIndexSem", "X86_64CallLinkSem",
    "X86_64StoreWorldSem", "NobleRfc8439Sem",
];
const ALL_BASE_WAVES: [&[&str]; 8] = [
    &["NobleMemSem"], &["X86_64MemSem"], &["X86_64LoopInv"],
    &["X86_64Avx2Sem", "X86_64Fnv1aSem", "X86_64CksumSem"],
    &["X86_64MemEqSem", "X86_64RespIndexSem"],
    &["X86_64CallLinkSem"], &["X86_64StoreWorldSem"], &["NobleRfc8439Sem"],
];
const NOBLE_BASE_DEFS_MODULES: [&str; 1] = ["NobleBaseDefs"];
const NOBLE_BASE_DEFS_WAVES: [&[&str]; 1] = [&["NobleBaseDefs"]];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseOleanClosure { StoreWorld, StoreWorldRfc8439, NobleBaseDefs }

impl BaseOleanClosure {
    pub const fn modules(self) -> &'static [&'static str] {
        match self {
            Self::StoreWorld => ALL_BASE_MODULES.split_at(10).0,
            Self::StoreWorldRfc8439 => &ALL_BASE_MODULES,
            Self::NobleBaseDefs => &NOBLE_BASE_DEFS_MODULES,
        }
    }
    pub const fn compile_waves(self) -> &'static [&'static [&'static str]] {
        match self {
            Self::StoreWorld => ALL_BASE_WAVES.split_at(7).0,
            Self::StoreWorldRfc8439 => &ALL_BASE_WAVES,
            Self::NobleBaseDefs => &NOBLE_BASE_DEFS_WAVES,
        }
    }
    pub const fn pinned_source_closure_blake3(self) -> &'static str {
        match self {
            Self::StoreWorld => PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD,
            Self::StoreWorldRfc8439 => PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439,
            Self::NobleBaseDefs => PINNED_RELEASE_SOURCE_CLOSURE_NOBLE_BASE_DEFS,
        }
    }
}

/// Explicit cache location policy for [`VerifiedBaseOleanStage::load_or_build`] (zero ambient env,
/// zero raw `bool`s — callers capture `NOBLE_PCC_BASE_OLEANS_DIR` / cache roots at the shell edge).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BaseOleanCachePolicy {
    PrebuiltOrCacheRoot { prebuilt_root: Option<PathBuf>, cache_root: PathBuf },
    CustomCacheRoot(PathBuf),
    ReadOnlyPrebuilt(PathBuf),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseOleanStageSource { CacheHit, ColdBuilt }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseOleanStageMode { ZeroCopyHardlinked, PrivateCopyFallback }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ManifestUpgradePolicy { ReadOnly, UpgradeV1InPlace }

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawBaseOleanManifest {
    schema: String,
    cache_key: String,
    lean_binary_sha256: String,
    libleanshared_sha256: String,
    base_closure_blake3: String,
    olean_sha256: BTreeMap<String, String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    olean_blake3: Option<BTreeMap<String, String>>,
    manifest_blake3: String,
}

/// Private-constructor, zero-`Deserialize` handle to a `0o500` dir of verified `0o400` `.olean`s.
#[derive(Debug)]
pub struct VerifiedBaseOleanStage {
    staged_dir: EphemeralPrivateDir,
    closure: BaseOleanClosure,
    cache_key: String,
    source: BaseOleanStageSource,
    stage_mode: BaseOleanStageMode,
    olean_sha256: BTreeMap<String, String>,
}

fn deny(code: &'static str, msg: impl Into<String>) -> ReleaseDenial { ReleaseDenial::new(code, msg) }

fn write_sealed_file(path: &Path, bytes: &[u8]) -> Result<(), ReleaseDenial> {
    use std::io::Write;
    let mut opts = fs::OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let mut file = opts
        .open(path)
        .map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("create `{}` failed: {e}", path.display())))?;
    if let Err(e) = file.write_all(bytes) {
        let _ = fs::remove_file(path);
        return Err(deny("E_OPTB_BASE_STAGE_IO", format!("write `{}` failed: {e}", path.display())));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        file.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("seal `{}` failed: {e}", path.display())))?;
        Ok(())
    }
    #[cfg(not(unix))]
    {
        set_mode_optb(path, 0o400)
    }
}

fn blake3_hex(bytes: &[u8]) -> String { blake3::hash(bytes).to_hex().to_string() }

fn stream_blake3_bounded(path: &Path, max_bytes: u64) -> Result<String, ReleaseDenial> {
    let mut f = fs::File::open(path).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("open `{}`: {e}", path.display())))?;
    let mut hasher = blake3::Hasher::new();
    let mut buf = vec![0u8; 64 * 1024];
    let mut total = 0u64;
    loop {
        let n = f.read(&mut buf).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("read `{}`: {e}", path.display())))?;
        if n == 0 { break; }
        total = total.saturating_add(n as u64);
        if total > max_bytes { return Err(deny("E_OPTB_BASE_STAGE_IO", format!("oversized file `{}`", path.display()))); }
        hasher.update(&buf[..n]);
    }
    Ok(hasher.finalize().to_hex().to_string())
}

#[cfg(unix)]
fn is_readonly_0400_regular(meta: &fs::Metadata) -> bool {
    !meta.file_type().is_symlink() && meta.file_type().is_file() && (meta.mode() & 0o777) == 0o400
}

#[cfg(not(unix))]
fn is_readonly_0400_regular(_meta: &fs::Metadata) -> bool { false }

fn verify_and_stage_one_file(
    src_path: &Path,
    dst_path: &Path,
    expected_sha256: &str,
    expected_blake3: Option<&str>,
) -> Result<(BaseOleanStageMode, String), ReleaseDenial> {
    let src_meta = fs::symlink_metadata(src_path)
        .map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("lstat `{}`: {e}", src_path.display())))?;
    if src_meta.file_type().is_symlink() {
        return Err(deny("E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN", format!("symlink forbidden at `{}`", src_path.display())));
    }
    if !src_meta.file_type().is_file() || src_meta.len() > MAX_SINGLE_OLEAN_BYTES {
        return Err(deny("E_OPTB_BASE_STAGE_IO", format!("invalid or oversized file `{}`", src_path.display())));
    }
    // Zero-copy fast path: hardlink immutable `0o400` file into private staging dir first, then
    // verify the staged inode in a single streaming read (zero full-file RAM copy, zero disk copy).
    if is_readonly_0400_regular(&src_meta) && fs::hard_link(src_path, dst_path).is_ok() {
        let dst_meta = fs::symlink_metadata(dst_path)
            .map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("lstat staged `{}`: {e}", dst_path.display())))?;
        if !is_readonly_0400_regular(&dst_meta) || dst_meta.len() > MAX_SINGLE_OLEAN_BYTES {
            return Err(deny("E_OPTB_BASE_STAGE_IO", format!("staged `{}` failed post-link audit", dst_path.display())));
        }
        if let Some(exp_b3) = expected_blake3 {
            let actual_b3 = stream_blake3_bounded(dst_path, MAX_SINGLE_OLEAN_BYTES)?;
            if actual_b3 != exp_b3 {
                return Err(deny("E_OPTB_BASE_STAGE_OLEAN_TAMPERED", format!("cached `{}` BLAKE3 `{actual_b3}` != `{exp_b3}`", dst_path.display())));
            }
            return Ok((BaseOleanStageMode::ZeroCopyHardlinked, actual_b3));
        }
        let bytes = read_regular_bounded(dst_path, MAX_SINGLE_OLEAN_BYTES, "E_OPTB_BASE_STAGE_IO")?;
        let actual_sha = sha256_hex(&bytes);
        if actual_sha != expected_sha256 {
            return Err(deny("E_OPTB_BASE_STAGE_OLEAN_TAMPERED", format!("cached `{}` SHA-256 `{actual_sha}` != `{expected_sha256}`", dst_path.display())));
        }
        return Ok((BaseOleanStageMode::ZeroCopyHardlinked, blake3_hex(&bytes)));
    }
    // Safe fallback (cross-FS EXDEV or non-0o400 source): single-read verify then write sealed 0o400 copy.
    let bytes = read_regular_bounded(src_path, MAX_SINGLE_OLEAN_BYTES, "E_OPTB_BASE_STAGE_IO")?;
    let actual_b3 = blake3_hex(&bytes);
    if let Some(exp_b3) = expected_blake3 {
        if actual_b3 != exp_b3 {
            return Err(deny("E_OPTB_BASE_STAGE_OLEAN_TAMPERED", format!("cached `{}` BLAKE3 `{actual_b3}` != `{exp_b3}`", src_path.display())));
        }
    } else {
        let actual_sha = sha256_hex(&bytes);
        if actual_sha != expected_sha256 {
            return Err(deny("E_OPTB_BASE_STAGE_OLEAN_TAMPERED", format!("cached `{}` SHA-256 `{actual_sha}` != `{expected_sha256}`", src_path.display())));
        }
    }
    write_sealed_file(dst_path, &bytes)?;
    Ok((BaseOleanStageMode::PrivateCopyFallback, actual_b3))
}

fn create_stage_dir_near(cache_dir: &Path) -> Result<EphemeralPrivateDir, ReleaseDenial> {
    if let Some(parent) = cache_dir.parent() {
        if let Ok(same_fs) = EphemeralPrivateDir::create_in(parent, "base-stage") {
            return Ok(same_fs);
        }
    }
    EphemeralPrivateDir::create("base-stage")
}

fn try_upgrade_v1_manifest_in_place(
    cache_dir: &Path,
    cache_key: &str,
    toolchain: &PinnedToolchain,
    closure: BaseOleanClosure,
    olean_sha256: &BTreeMap<String, String>,
    olean_blake3: &BTreeMap<String, String>,
) {
    let manifest = RawBaseOleanManifest {
        schema: BASE_OLEAN_MANIFEST_SCHEMA_V2.to_string(),
        cache_key: cache_key.to_string(),
        lean_binary_sha256: toolchain.lean_binary_sha256().to_string(),
        libleanshared_sha256: toolchain.libleanshared_sha256().to_string(),
        base_closure_blake3: closure.pinned_source_closure_blake3().to_string(),
        manifest_blake3: compute_manifest_blake3_v2(
            BASE_OLEAN_MANIFEST_SCHEMA_V2, cache_key, toolchain.lean_binary_sha256(),
            toolchain.libleanshared_sha256(), closure.pinned_source_closure_blake3(),
            olean_sha256, olean_blake3,
        ),
        olean_sha256: olean_sha256.clone(),
        olean_blake3: Some(olean_blake3.clone()),
    };
    let Ok(json) = serde_json::to_vec_pretty(&manifest) else { return; };
    let Some(parent) = cache_dir.parent() else { return; };
    let Ok(meta) = fs::symlink_metadata(cache_dir) else { return; };
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return;
    }
    let Ok(private_tmp_dir) = EphemeralPrivateDir::create_in(parent, "manifest-upgrade") else { return; };
    let tmp = private_tmp_dir.path().join(BASE_OLEAN_MANIFEST_FILE);
    if write_sealed_file(&tmp, &json).is_err() {
        return;
    }
    let Ok(current) = fs::symlink_metadata(cache_dir) else { return; };
    if current.file_type().is_symlink() || !current.is_dir() {
        return;
    }
    if set_mode_optb(cache_dir, 0o700).is_ok() {
        if fs::rename(&tmp, cache_dir.join(BASE_OLEAN_MANIFEST_FILE)).is_err() && fs::remove_file(&tmp).is_err() {}
        if set_mode_optb(cache_dir, 0o500).is_err() {}
    } else if fs::remove_file(&tmp).is_err() {}
}

impl VerifiedBaseOleanStage {
    pub fn path(&self) -> &Path { self.staged_dir.path() }
    pub const fn closure(&self) -> BaseOleanClosure { self.closure }
    pub fn cache_key(&self) -> &str { &self.cache_key }
    pub const fn source(&self) -> BaseOleanStageSource { self.source }
    pub const fn stage_mode(&self) -> BaseOleanStageMode { self.stage_mode }
    pub fn olean_sha256(&self) -> &BTreeMap<String, String> { &self.olean_sha256 }

    /// Strict fail-closed loader for a single content-addressed cache directory.
    pub fn load_verified_from_dir(cache_dir: &Path, toolchain: &PinnedToolchain, closure: BaseOleanClosure) -> Result<Self, ReleaseDenial> {
        Self::load_verified_from_dir_inner(cache_dir, toolchain, closure, ManifestUpgradePolicy::ReadOnly)
    }

    fn load_verified_from_dir_inner(
        cache_dir: &Path,
        toolchain: &PinnedToolchain,
        closure: BaseOleanClosure,
        upgrade: ManifestUpgradePolicy,
    ) -> Result<Self, ReleaseDenial> {
        let dir_meta = fs::symlink_metadata(cache_dir).map_err(|e| deny("E_OPTB_BASE_STAGE_MISSING", format!("cache dir `{}` unavailable: {e}", cache_dir.display())))?;
        if dir_meta.file_type().is_symlink() { return Err(deny("E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN", format!("cache dir `{}` is a symlink", cache_dir.display()))); }
        if !dir_meta.is_dir() { return Err(deny("E_OPTB_BASE_STAGE_MISSING", format!("cache path `{}` is not a dir", cache_dir.display()))); }
        let expected_key = compute_base_olean_stage_cache_key(toolchain.lean_binary_sha256(), toolchain.libleanshared_sha256(), closure.pinned_source_closure_blake3());
        let mut expected_files: BTreeSet<String> = closure.modules().iter().map(|m| format!("{m}.olean")).collect();
        expected_files.insert(BASE_OLEAN_MANIFEST_FILE.to_string());
        let max_entries = expected_files.len();
        let mut actual_files = Vec::with_capacity(max_entries);
        for entry_res in fs::read_dir(cache_dir).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("read_dir failed: {e}")))? {
            let entry = entry_res.map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("read_dir entry: {e}")))?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("lstat `{}`: {e}", path.display())))?;
            if meta.file_type().is_symlink() { return Err(deny("E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN", format!("symlink forbidden: `{}`", path.display()))); }
            if !meta.file_type().is_file() { return Err(deny("E_OPTB_BASE_STAGE_INVALID_ENTRY", format!("non-regular entry: `{}`", path.display()))); }
            let Some(name) = entry.file_name().to_str().map(str::to_string) else { return Err(deny("E_OPTB_BASE_STAGE_INVALID_ENTRY", "non-UTF-8 filename")); };
            if !expected_files.contains(&name) || actual_files.len() >= max_entries { return Err(deny("E_OPTB_BASE_STAGE_EXTRA_FILE", format!("unexpected extra file `{name}`"))); }
            actual_files.push(name);
        }
        let actual_set: BTreeSet<String> = actual_files.into_iter().collect();
        for req in &expected_files {
            if !actual_set.contains(req) { return Err(deny("E_OPTB_BASE_STAGE_MISSING_FILE", format!("missing required file `{req}`"))); }
        }
        let manifest_bytes = read_regular_bounded(&cache_dir.join(BASE_OLEAN_MANIFEST_FILE), MAX_MANIFEST_BYTES, "E_OPTB_BASE_STAGE_MANIFEST_INVALID")?;
        let manifest_str = std::str::from_utf8(&manifest_bytes)
            .map_err(|e| deny("E_OPTB_BASE_STAGE_MANIFEST_INVALID", format!("manifest is not UTF-8: {e}")))?;
        let manifest_val = crate::strict_json::parse_strict_json_object(manifest_str)
            .map_err(|e| deny("E_OPTB_BASE_STAGE_MANIFEST_INVALID", format!("invalid manifest JSON: {e}")))?;
        let RawBaseOleanManifest {
            schema, cache_key, lean_binary_sha256, libleanshared_sha256,
            base_closure_blake3, olean_sha256, olean_blake3, manifest_blake3,
        } = serde_json::from_value::<RawBaseOleanManifest>(manifest_val)
            .map_err(|e| deny("E_OPTB_BASE_STAGE_MANIFEST_INVALID", format!("invalid manifest JSON: {e}")))?;
        let is_v2 = match (schema.as_str(), &olean_blake3) {
            (BASE_OLEAN_MANIFEST_SCHEMA_V2, Some(b3)) if b3.len() == closure.modules().len() => true,
            (BASE_OLEAN_MANIFEST_SCHEMA, None) => false,
            _ => return Err(deny("E_OPTB_BASE_STAGE_MANIFEST_INVALID", "invalid manifest schema or digest map")),
        };
        if olean_sha256.len() != closure.modules().len() { return Err(deny("E_OPTB_BASE_STAGE_MANIFEST_INVALID", "invalid manifest module count")); }
        if lean_binary_sha256 != toolchain.lean_binary_sha256() || libleanshared_sha256 != toolchain.libleanshared_sha256() { return Err(deny("E_OPTB_BASE_STAGE_TOOLCHAIN_MISMATCH", "manifest toolchain SHA-256 mismatch")); }
        if base_closure_blake3 != closure.pinned_source_closure_blake3() { return Err(deny("E_OPTB_BASE_STAGE_CLOSURE_MISMATCH", "manifest source closure BLAKE3 mismatch")); }
        if cache_key != expected_key { return Err(deny("E_OPTB_BASE_STAGE_KEY_MISMATCH", format!("manifest cache_key `{cache_key}` != `{expected_key}`"))); }
        let recomputed = if let Some(ref b3_map) = olean_blake3 {
            compute_manifest_blake3_v2(&schema, &cache_key, &lean_binary_sha256, &libleanshared_sha256, &base_closure_blake3, &olean_sha256, b3_map)
        } else {
            compute_manifest_blake3(&schema, &cache_key, &lean_binary_sha256, &libleanshared_sha256, &base_closure_blake3, &olean_sha256)
        };
        if manifest_blake3 != recomputed { return Err(deny("E_OPTB_BASE_STAGE_MANIFEST_MISMATCH", format!("manifest_blake3 `{manifest_blake3}` != `{recomputed}`"))); }

        let staged_dir = create_stage_dir_near(cache_dir)?;
        let staged_root = staged_dir.path();
        let results: Vec<Result<(String, BaseOleanStageMode, String), ReleaseDenial>> = thread::scope(|scope| {
            let handles: Vec<_> = closure.modules().iter().map(|&module| {
                let fname = format!("{module}.olean");
                let sha_ref = &olean_sha256;
                let b3_ref = &olean_blake3;
                scope.spawn(move || -> Result<(String, BaseOleanStageMode, String), ReleaseDenial> {
                    let Some(expected_sha) = sha_ref.get(&fname) else {
                        return Err(deny("E_OPTB_BASE_STAGE_MANIFEST_INVALID", format!("manifest missing SHA-256 for `{fname}`")));
                    };
                    let expected_b3 = match b3_ref {
                        Some(map) => Some(map.get(&fname).ok_or_else(|| deny("E_OPTB_BASE_STAGE_MANIFEST_INVALID", format!("manifest missing BLAKE3 for `{fname}`")))?.as_str()),
                        None => None,
                    };
                    let (mode, computed_b3) = verify_and_stage_one_file(
                        &cache_dir.join(&fname), &staged_root.join(&fname), expected_sha, expected_b3,
                    )?;
                    Ok((fname, mode, computed_b3))
                })
            }).collect();
            handles.into_iter().map(|h| h.join().unwrap_or_else(|_| Err(deny("E_OPTB_BASE_STAGE_IO", "base stage verify thread panicked")))).collect()
        });
        let mut all_hardlinked = true;
        let mut computed_b3_vec = Vec::with_capacity(closure.modules().len());
        for res in results {
            let (fname, mode, b3) = res?;
            if mode != BaseOleanStageMode::ZeroCopyHardlinked { all_hardlinked = false; }
            computed_b3_vec.push((fname, b3));
        }
        set_mode_optb(staged_dir.path(), 0o500)?;
        if !is_v2 && upgrade == ManifestUpgradePolicy::UpgradeV1InPlace {
            let computed_b3_map: BTreeMap<String, String> = computed_b3_vec.into_iter().collect();
            try_upgrade_v1_manifest_in_place(cache_dir, &expected_key, toolchain, closure, &olean_sha256, &computed_b3_map);
        }
        let stage_mode = if all_hardlinked { BaseOleanStageMode::ZeroCopyHardlinked } else { BaseOleanStageMode::PrivateCopyFallback };
        Ok(Self { staged_dir, closure, cache_key: expected_key, source: BaseOleanStageSource::CacheHit, stage_mode, olean_sha256 })
    }

    /// Load a verified base `.olean` stage from cache/prebuilt Nix dir, or cold-build once from
    /// verified in-memory `src_snapshot/` and atomically publish into the content-addressed cache.
    pub fn load_or_build(
        toolchain: &PinnedToolchain, proof_dir: &Path, closure: BaseOleanClosure, policy: BaseOleanCachePolicy,
    ) -> Result<Self, ReleaseDenial> {
        let cache_key = compute_base_olean_stage_cache_key(
            toolchain.lean_binary_sha256(), toolchain.libleanshared_sha256(), closure.pinned_source_closure_blake3(),
        );
        let publish_root: PathBuf = match policy {
            BaseOleanCachePolicy::ReadOnlyPrebuilt(root) => {
                let target = resolve_prebuilt_key_dir(&root, &cache_key).unwrap_or(root);
                return Self::load_verified_from_dir_inner(&target, toolchain, closure, ManifestUpgradePolicy::ReadOnly);
            }
            BaseOleanCachePolicy::CustomCacheRoot(root) => {
                let key_dir = root.join(&cache_key);
                if fs::symlink_metadata(&key_dir).is_ok() {
                    return Self::load_verified_from_dir_inner(&key_dir, toolchain, closure, ManifestUpgradePolicy::UpgradeV1InPlace);
                }
                root
            }
            BaseOleanCachePolicy::PrebuiltOrCacheRoot { prebuilt_root, cache_root } => {
                if let Some(root) = prebuilt_root {
                    if let Some(target) = resolve_prebuilt_key_dir(&root, &cache_key) {
                        return Self::load_verified_from_dir_inner(&target, toolchain, closure, ManifestUpgradePolicy::ReadOnly);
                    }
                }
                let key_dir = cache_root.join(&cache_key);
                if fs::symlink_metadata(&key_dir).is_ok() {
                    return Self::load_verified_from_dir_inner(&key_dir, toolchain, closure, ManifestUpgradePolicy::UpgradeV1InPlace);
                }
                cache_root
            }
        };
        let (verified_oleans, olean_sha256, olean_blake3) = cold_build_from_verified_snapshot(toolchain, proof_dir, closure)?;
        let manifest = RawBaseOleanManifest {
            schema: BASE_OLEAN_MANIFEST_SCHEMA_V2.to_string(),
            cache_key: cache_key.clone(),
            lean_binary_sha256: toolchain.lean_binary_sha256().to_string(),
            libleanshared_sha256: toolchain.libleanshared_sha256().to_string(),
            base_closure_blake3: closure.pinned_source_closure_blake3().to_string(),
            manifest_blake3: compute_manifest_blake3_v2(
                BASE_OLEAN_MANIFEST_SCHEMA_V2, &cache_key, toolchain.lean_binary_sha256(),
                toolchain.libleanshared_sha256(), closure.pinned_source_closure_blake3(),
                &olean_sha256, &olean_blake3,
            ),
            olean_sha256: olean_sha256.clone(),
            olean_blake3: Some(olean_blake3),
        };
        publish_cache_atomically(&publish_root, &cache_key, &verified_oleans, &manifest)?;
        let staged_dir = materialize_private_ro_stage(&verified_oleans)?;
        Ok(Self {
            staged_dir, closure, cache_key, source: BaseOleanStageSource::ColdBuilt,
            stage_mode: BaseOleanStageMode::PrivateCopyFallback, olean_sha256,
        })
    }
}

pub fn compute_base_olean_stage_cache_key(lean_sha: &str, liblean_sha: &str, closure_b3: &str) -> String {
    let mut h = blake3::Hasher::new();
    for (i, p) in [BASE_OLEAN_STAGE_KEY_DOMAIN, lean_sha, liblean_sha, closure_b3].iter().enumerate() {
        if i > 0 { h.update(&[0u8]); }
        h.update(p.as_bytes());
    }
    h.finalize().to_hex().to_string()
}

fn compute_manifest_blake3(
    schema: &str, cache_key: &str, lean_sha: &str, liblean_sha: &str,
    closure_b3: &str, olean_sha256: &BTreeMap<String, String>,
) -> String {
    let mut h = blake3::Hasher::new();
    for f in [BASE_OLEAN_MANIFEST_DIGEST_DOMAIN, schema, cache_key, lean_sha, liblean_sha, closure_b3] {
        h.update(f.as_bytes()); h.update(&[0u8]);
    }
    for (fname, sha) in olean_sha256 {
        h.update(fname.as_bytes()); h.update(&[0u8]); h.update(sha.as_bytes()); h.update(&[0u8]);
    }
    h.finalize().to_hex().to_string()
}

fn compute_manifest_blake3_v2(
    schema: &str, cache_key: &str, lean_sha: &str, liblean_sha: &str,
    closure_b3: &str, olean_sha256: &BTreeMap<String, String>, olean_blake3: &BTreeMap<String, String>,
) -> String {
    let mut h = blake3::Hasher::new();
    for f in [BASE_OLEAN_MANIFEST_DIGEST_DOMAIN, schema, cache_key, lean_sha, liblean_sha, closure_b3] {
        h.update(f.as_bytes()); h.update(&[0u8]);
    }
    for (fname, sha) in olean_sha256 {
        h.update(fname.as_bytes()); h.update(&[0u8]); h.update(sha.as_bytes()); h.update(&[0u8]);
    }
    h.update(b"blake3\0");
    for (fname, b3) in olean_blake3 {
        h.update(fname.as_bytes()); h.update(&[0u8]); h.update(b3.as_bytes()); h.update(&[0u8]);
    }
    h.finalize().to_hex().to_string()
}

fn resolve_prebuilt_key_dir(root: &Path, cache_key: &str) -> Option<PathBuf> {
    let keyed = root.join(cache_key);
    if fs::symlink_metadata(&keyed).is_ok() { return Some(keyed); }
    if fs::symlink_metadata(root.join(BASE_OLEAN_MANIFEST_FILE)).is_ok() { return Some(root.to_path_buf()); }
    None
}

fn read_regular_bounded(path: &Path, max_bytes: u64, err_code: &'static str) -> Result<Vec<u8>, ReleaseDenial> {
    let meta = fs::symlink_metadata(path).map_err(|e| deny(err_code, format!("lstat `{}`: {e}", path.display())))?;
    if meta.file_type().is_symlink() {
        return Err(deny("E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN", format!("symlink forbidden at `{}`", path.display())));
    }
    let file = fs::File::open(path).map_err(|e| deny(err_code, format!("open `{}`: {e}", path.display())))?;
    let fmeta = file.metadata().map_err(|e| deny(err_code, format!("fstat `{}`: {e}", path.display())))?;
    if !fmeta.file_type().is_file() || fmeta.len() > max_bytes {
        return Err(deny(err_code, format!("invalid or oversized file `{}`", path.display())));
    }
    let mut buf = Vec::with_capacity(usize::try_from(fmeta.len()).unwrap_or(0));
    file.take(max_bytes.saturating_add(1))
        .read_to_end(&mut buf)
        .map_err(|e| deny(err_code, format!("read `{}`: {e}", path.display())))?;
    if buf.len() as u64 > max_bytes {
        return Err(deny(err_code, format!("oversized file `{}` (> {max_bytes} bytes)", path.display())));
    }
    Ok(buf)
}

fn materialize_private_ro_stage(oleans: &BTreeMap<String, Vec<u8>>) -> Result<EphemeralPrivateDir, ReleaseDenial> {
    let staged = EphemeralPrivateDir::create("base-stage")?;
    for (fname, bytes) in oleans { write_sealed_file(&staged.path().join(fname), bytes)?; }
    set_mode_optb(staged.path(), 0o500)?;
    Ok(staged)
}

fn publish_cache_atomically(
    root: &Path, cache_key: &str, oleans: &BTreeMap<String, Vec<u8>>, manifest: &RawBaseOleanManifest,
) -> Result<(), ReleaseDenial> {
    fs::create_dir_all(root).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("create_dir_all `{}`: {e}", root.display())))?;
    set_mode_optb(root, 0o700)?;
    let tmp_dir = root.join(format!(".staging-{}-{}", std::process::id(), PUBLISH_SEQ.fetch_add(1, Ordering::Relaxed)));
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    builder.mode(0o700);
    builder.create(&tmp_dir).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("create `{}`: {e}", tmp_dir.display())))?;
    let write_res: Result<(), ReleaseDenial> = (|| {
        for (fname, bytes) in oleans { write_sealed_file(&tmp_dir.join(fname), bytes)?; }
        let json = serde_json::to_vec_pretty(manifest).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("encode manifest: {e}")))?;
        write_sealed_file(&tmp_dir.join(BASE_OLEAN_MANIFEST_FILE), &json)?;
        set_mode_optb(&tmp_dir, 0o500)
    })();
    if let Err(err) = write_res { safe_remove_private_tree(&tmp_dir); return Err(err); }
    let final_dir = root.join(cache_key);
    if let Err(e) = fs::rename(&tmp_dir, &final_dir) {
        safe_remove_private_tree(&tmp_dir);
        if fs::symlink_metadata(&final_dir).is_err() {
            return Err(deny("E_OPTB_BASE_STAGE_IO", format!("atomic rename into `{}` failed: {e}", final_dir.display())));
        }
    }
    Ok(())
}

type ColdBuildOutputs = (BTreeMap<String, Vec<u8>>, BTreeMap<String, String>, BTreeMap<String, String>);

fn cold_build_from_verified_snapshot(
    toolchain: &PinnedToolchain, proof_dir: &Path, closure: BaseOleanClosure,
) -> Result<ColdBuildOutputs, ReleaseDenial> {
    let canonical_proof_dir = fs::canonicalize(proof_dir)
        .map_err(|e| deny("E_OPTB_BASE_STAGE_SOURCE_MISSING", format!("canonicalize `{}`: {e}", proof_dir.display())))?;
    let mut src_vec = Vec::with_capacity(closure.modules().len());
    for &module in closure.modules() {
        let fname = format!("{module}.lean");
        src_vec.push((fname.clone(), read_regular_bounded(&canonical_proof_dir.join(&fname), MAX_SINGLE_OLEAN_BYTES, "E_OPTB_BASE_STAGE_SOURCE_MISSING")?));
    }
    let in_mem_sources: BTreeMap<String, Vec<u8>> = src_vec.into_iter().collect();
    let mut ch = blake3::Hasher::new();
    ch.update(SOURCE_CLOSURE_DOMAIN.as_bytes()); ch.update(&[0u8]);
    for (fname, bytes) in &in_mem_sources {
        let len_u64 = u64::try_from(bytes.len()).map_err(|_| deny("E_OPTB_BASE_STAGE_IO", "source length overflow"))?;
        ch.update(fname.as_bytes()); ch.update(&[0u8]); ch.update(&len_u64.to_le_bytes()); ch.update(blake3::hash(bytes).as_bytes());
    }
    let actual_closure = ch.finalize().to_hex().to_string();
    if actual_closure != closure.pinned_source_closure_blake3() {
        return Err(deny("E_OPTB_BASE_STAGE_SOURCE_CLOSURE_MISMATCH", format!("source closure `{actual_closure}` != pinned `{}`", closure.pinned_source_closure_blake3())));
    }
    let work = EphemeralPrivateDir::create("base-build")?;
    let src_snapshot = create_private_subdir(work.path(), "src_snapshot", 0o700)?;
    let build_out = create_private_subdir(work.path(), "build_out", 0o700)?;
    for (fname, bytes) in &in_mem_sources { write_sealed_file(&src_snapshot.join(fname), bytes)?; }
    set_mode_optb(&src_snapshot, 0o500)?;
    for &wave in closure.compile_waves() {
        let results: Vec<Result<(), ReleaseDenial>> = thread::scope(|scope| {
            let handles: Vec<_> = wave.iter().map(|&module| {
                let (src_ref, out_ref, work_root) = (&src_snapshot, &build_out, work.path());
                scope.spawn(move || -> Result<(), ReleaseDenial> {
                    let s = create_private_subdir(work_root, &format!("s_{module}"), 0o700)?;
                    let (cwd, home, tmp) = (create_private_subdir(&s, "cwd", 0o700)?, create_private_subdir(&s, "home", 0o700)?, create_private_subdir(&s, "tmp", 0o700)?);
                    let mut cmd = Command::new(toolchain.lean_bin());
                    cmd.arg("-R").arg(src_ref).arg("-o").arg(out_ref.join(format!("{module}.olean"))).arg(src_ref.join(format!("{module}.lean")));
                    apply_scrubbed_lean_env_with_paths(&mut cmd, toolchain.lean_bin(), &cwd, &home, &tmp, &[out_ref.as_path()]);
                    let out = run_pinned_cmd_bounded(cmd, BASE_OLEAN_COMPILE_TIMEOUT_MS, &format!("optb base lean {module}"), MAX_RELEASE_DIAG_OUTPUT_BYTES, MAX_RELEASE_DIAG_OUTPUT_BYTES)?;
                    if !out.success || out.exit_code != Some(0) {
                        return Err(deny("E_OPTB_BASE_STAGE_COMPILE_FAILED", format!("lean failed compiling `{module}` (exit {:?}): {}\n{}", out.exit_code, out.stdout, out.stderr)));
                    }
                    Ok(())
                })
            }).collect();
            handles.into_iter().map(|h| h.join().unwrap_or_else(|_| Err(deny("E_OPTB_BASE_STAGE_COMPILE_FAILED", "base compile thread panicked")))).collect()
        });
        for res in results { res?; }
    }
    let mut olean_vec = Vec::with_capacity(closure.modules().len());
    let mut sha_vec = Vec::with_capacity(closure.modules().len());
    let mut b3_vec = Vec::with_capacity(closure.modules().len());
    for &module in closure.modules() {
        let fname = format!("{module}.olean");
        let bytes = read_regular_bounded(&build_out.join(&fname), MAX_SINGLE_OLEAN_BYTES, "E_OPTB_BASE_STAGE_COMPILE_FAILED")?;
        sha_vec.push((fname.clone(), sha256_hex(&bytes)));
        b3_vec.push((fname.clone(), blake3_hex(&bytes)));
        olean_vec.push((fname, bytes));
    }
    Ok((olean_vec.into_iter().collect(), sha_vec.into_iter().collect(), b3_vec.into_iter().collect()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::{symlink, PermissionsExt as _};

    fn write_synthetic_cache_dir(
        dir: &Path,
        toolchain: &PinnedToolchain,
        closure: BaseOleanClosure,
    ) -> (String, BTreeMap<String, Vec<u8>>) {
        fs::create_dir_all(dir).expect("create synthetic cache dir");
        let cache_key = compute_base_olean_stage_cache_key(
            toolchain.lean_binary_sha256(),
            toolchain.libleanshared_sha256(),
            closure.pinned_source_closure_blake3(),
        );
        let mut olean_bytes = BTreeMap::new();
        let mut olean_sha256 = BTreeMap::new();
        for (idx, &m) in closure.modules().iter().enumerate() {
            let fname = format!("{m}.olean");
            let payload = format!("synthetic-olean-{idx}-{m}").into_bytes();
            fs::write(dir.join(&fname), &payload).expect("write synthetic olean");
            olean_sha256.insert(fname.clone(), sha256_hex(&payload));
            olean_bytes.insert(fname, payload);
        }
        let manifest = RawBaseOleanManifest {
            schema: BASE_OLEAN_MANIFEST_SCHEMA.to_string(),
            cache_key: cache_key.clone(),
            lean_binary_sha256: toolchain.lean_binary_sha256().to_string(),
            libleanshared_sha256: toolchain.libleanshared_sha256().to_string(),
            base_closure_blake3: closure.pinned_source_closure_blake3().to_string(),
            manifest_blake3: compute_manifest_blake3(
                BASE_OLEAN_MANIFEST_SCHEMA,
                &cache_key,
                toolchain.lean_binary_sha256(),
                toolchain.libleanshared_sha256(),
                closure.pinned_source_closure_blake3(),
                &olean_sha256,
            ),
            olean_sha256,
            olean_blake3: None,
        };
        let json = serde_json::to_vec_pretty(&manifest).expect("encode manifest");
        fs::write(dir.join(BASE_OLEAN_MANIFEST_FILE), json).expect("write manifest");
        (cache_key, olean_bytes)
    }

    fn write_synthetic_v2_sealed_cache_dir(
        dir: &Path,
        toolchain: &PinnedToolchain,
        closure: BaseOleanClosure,
    ) -> (String, BTreeMap<String, Vec<u8>>) {
        fs::create_dir_all(dir).expect("create synthetic v2 cache dir");
        let cache_key = compute_base_olean_stage_cache_key(
            toolchain.lean_binary_sha256(),
            toolchain.libleanshared_sha256(),
            closure.pinned_source_closure_blake3(),
        );
        let mut olean_bytes = BTreeMap::new();
        let mut olean_sha256 = BTreeMap::new();
        let mut olean_blake3 = BTreeMap::new();
        for (idx, &m) in closure.modules().iter().enumerate() {
            let fname = format!("{m}.olean");
            let payload = format!("synthetic-v2-olean-{idx}-{m}").into_bytes();
            write_sealed_file(&dir.join(&fname), &payload).expect("write sealed v2 olean");
            olean_sha256.insert(fname.clone(), sha256_hex(&payload));
            olean_blake3.insert(fname.clone(), blake3_hex(&payload));
            olean_bytes.insert(fname, payload);
        }
        let manifest = RawBaseOleanManifest {
            schema: BASE_OLEAN_MANIFEST_SCHEMA_V2.to_string(),
            cache_key: cache_key.clone(),
            lean_binary_sha256: toolchain.lean_binary_sha256().to_string(),
            libleanshared_sha256: toolchain.libleanshared_sha256().to_string(),
            base_closure_blake3: closure.pinned_source_closure_blake3().to_string(),
            manifest_blake3: compute_manifest_blake3_v2(
                BASE_OLEAN_MANIFEST_SCHEMA_V2,
                &cache_key,
                toolchain.lean_binary_sha256(),
                toolchain.libleanshared_sha256(),
                closure.pinned_source_closure_blake3(),
                &olean_sha256,
                &olean_blake3,
            ),
            olean_sha256,
            olean_blake3: Some(olean_blake3),
        };
        let json = serde_json::to_vec_pretty(&manifest).expect("encode v2 manifest");
        write_sealed_file(&dir.join(BASE_OLEAN_MANIFEST_FILE), &json).expect("write sealed v2 manifest");
        set_mode_optb(dir, 0o500).expect("chmod v2 cache dir 0o500");
        (cache_key, olean_bytes)
    }

    #[test]
    fn cache_key_binds_toolchain_and_closure_deterministically() {
        let tc = PinnedToolchain::pinned_for_test();
        let k_sw = compute_base_olean_stage_cache_key(
            tc.lean_binary_sha256(),
            tc.libleanshared_sha256(),
            BaseOleanClosure::StoreWorld.pinned_source_closure_blake3(),
        );
        let k_rfc = compute_base_olean_stage_cache_key(
            tc.lean_binary_sha256(),
            tc.libleanshared_sha256(),
            BaseOleanClosure::StoreWorldRfc8439.pinned_source_closure_blake3(),
        );
        let k_bd = compute_base_olean_stage_cache_key(
            tc.lean_binary_sha256(),
            tc.libleanshared_sha256(),
            BaseOleanClosure::NobleBaseDefs.pinned_source_closure_blake3(),
        );
        let k_bad_lean = compute_base_olean_stage_cache_key(
            "0000000000000000000000000000000000000000000000000000000000000000",
            tc.libleanshared_sha256(),
            BaseOleanClosure::StoreWorld.pinned_source_closure_blake3(),
        );
        assert_eq!(k_sw.len(), 64);
        assert_ne!(k_sw, k_rfc);
        assert_ne!(k_sw, k_bd);
        assert_ne!(k_sw, k_bad_lean);
    }

    #[test]
    fn positive_cache_hit_materializes_private_0500_stage_without_manifest() {
        let tc = PinnedToolchain::pinned_for_test();
        let root = EphemeralPrivateDir::create("stage-pos").expect("temp root");
        let cache_dir = root.path().join("hit");
        let (expected_key, expected_bytes) =
            write_synthetic_cache_dir(&cache_dir, &tc, BaseOleanClosure::StoreWorld);

        let stage = VerifiedBaseOleanStage::load_verified_from_dir(
            &cache_dir,
            &tc,
            BaseOleanClosure::StoreWorld,
        )
        .expect("valid cache dir MUST load");
        assert_eq!(stage.cache_key(), expected_key);
        assert_eq!(stage.source(), BaseOleanStageSource::CacheHit);
        assert_eq!(stage.stage_mode(), BaseOleanStageMode::PrivateCopyFallback);
        assert_eq!(stage.closure(), BaseOleanClosure::StoreWorld);
        assert_eq!(stage.olean_sha256().len(), BaseOleanClosure::StoreWorld.modules().len());

        let staged_path = stage.path().to_path_buf();
        let dir_mode = fs::symlink_metadata(&staged_path)
            .expect("stat staged dir")
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(dir_mode, 0o500);
        assert!(!staged_path.join(BASE_OLEAN_MANIFEST_FILE).exists());
        for (fname, bytes) in &expected_bytes {
            let p = staged_path.join(fname);
            assert_eq!(fs::read(&p).expect("read staged olean"), *bytes);
            assert_eq!(
                fs::symlink_metadata(&p).expect("stat file").permissions().mode() & 0o777,
                0o400
            );
        }
        drop(stage);
        assert!(!staged_path.exists(), "Drop must wipe private staged dir");
    }

    #[test]
    fn positive_v2_sealed_cache_hit_zero_copy_hardlinks_and_rejects_1bit_tamper() {
        let tc = PinnedToolchain::pinned_for_test();
        let root = EphemeralPrivateDir::create("stage-v2").expect("temp root");
        let cache_dir = root.path().join("v2hit");
        let (expected_key, expected_bytes) =
            write_synthetic_v2_sealed_cache_dir(&cache_dir, &tc, BaseOleanClosure::NobleBaseDefs);

        let stage = VerifiedBaseOleanStage::load_verified_from_dir(
            &cache_dir,
            &tc,
            BaseOleanClosure::NobleBaseDefs,
        )
        .expect("sealed v2 cache dir MUST load via zero-copy hardlink");
        assert_eq!(stage.cache_key(), expected_key);
        assert_eq!(stage.source(), BaseOleanStageSource::CacheHit);
        assert_eq!(stage.stage_mode(), BaseOleanStageMode::ZeroCopyHardlinked);
        let src_ino = fs::symlink_metadata(cache_dir.join("NobleBaseDefs.olean")).expect("src stat").ino();
        let dst_ino = fs::symlink_metadata(stage.path().join("NobleBaseDefs.olean")).expect("dst stat").ino();
        assert_eq!(src_ino, dst_ino, "zero-copy hardlink must share immutable 0o400 inode");
        assert_eq!(
            fs::read(stage.path().join("NobleBaseDefs.olean")).expect("read staged"),
            expected_bytes["NobleBaseDefs.olean"]
        );
        let staged_path = stage.path().to_path_buf();
        drop(stage);
        assert!(!staged_path.exists(), "Drop must wipe hardlinked staging dir");
        assert!(cache_dir.join("NobleBaseDefs.olean").exists(), "Drop must never disturb cache dir");

        // 1-bit tamper on v2 BLAKE3-verified .olean MUST fail closed!
        set_mode_optb(&cache_dir, 0o700).expect("unlock for tamper test");
        let olean_path = cache_dir.join("NobleBaseDefs.olean");
        set_mode_optb(&olean_path, 0o600).expect("unlock olean");
        let mut bytes = fs::read(&olean_path).expect("read v2 olean");
        bytes[0] ^= 0x01;
        fs::remove_file(&olean_path).expect("remove old tamper target");
        write_sealed_file(&olean_path, &bytes).expect("rewrite tampered v2 olean");
        set_mode_optb(&cache_dir, 0o500).expect("reseal dir");
        let err = VerifiedBaseOleanStage::load_verified_from_dir(
            &cache_dir,
            &tc,
            BaseOleanClosure::NobleBaseDefs,
        )
        .expect_err("1-bit tampered v2 .olean MUST fail closed");
        assert_eq!(err.code, "E_OPTB_BASE_STAGE_OLEAN_TAMPERED");
    }

    #[test]
    fn negative_controls_tampered_olean_symlink_extra_missing_and_wrong_lean_sha_fail_closed() {
        let tc = PinnedToolchain::pinned_for_test();
        let root = EphemeralPrivateDir::create("stage-neg").expect("temp root");

        // 1. 1-bit tamper in cached .olean MUST fail closed!
        let dir_tamper = root.path().join("tamper");
        write_synthetic_cache_dir(&dir_tamper, &tc, BaseOleanClosure::StoreWorld);
        let olean_path = dir_tamper.join("X86_64StoreWorldSem.olean");
        let mut bytes = fs::read(&olean_path).expect("read cached olean");
        bytes[0] ^= 0x01;
        fs::write(&olean_path, bytes).expect("write 1-bit tampered olean");
        let err = VerifiedBaseOleanStage::load_verified_from_dir(
            &dir_tamper,
            &tc,
            BaseOleanClosure::StoreWorld,
        )
        .expect_err("1-bit tampered .olean MUST fail closed");
        assert_eq!(err.code, "E_OPTB_BASE_STAGE_OLEAN_TAMPERED");

        // 2. Symlink in cache dir (both symlinked file & symlinked cache dir) MUST fail closed!
        let dir_sym = root.path().join("symlink_entry");
        write_synthetic_cache_dir(&dir_sym, &tc, BaseOleanClosure::StoreWorld);
        let real_target = root.path().join("outside.olean");
        fs::write(&real_target, b"synthetic-olean-0-NobleMemSem").expect("write outside");
        fs::remove_file(dir_sym.join("NobleMemSem.olean")).expect("rm original");
        symlink(&real_target, dir_sym.join("NobleMemSem.olean")).expect("create symlink");
        let err = VerifiedBaseOleanStage::load_verified_from_dir(
            &dir_sym,
            &tc,
            BaseOleanClosure::StoreWorld,
        )
        .expect_err("symlinked .olean MUST fail closed");
        assert_eq!(err.code, "E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN");

        let dir_valid = root.path().join("valid_for_symdir");
        write_synthetic_cache_dir(&dir_valid, &tc, BaseOleanClosure::StoreWorld);
        let sym_cache_dir = root.path().join("sym_dir");
        symlink(&dir_valid, &sym_cache_dir).expect("create symlink dir");
        let err = VerifiedBaseOleanStage::load_verified_from_dir(
            &sym_cache_dir,
            &tc,
            BaseOleanClosure::StoreWorld,
        )
        .expect_err("symlinked cache dir MUST fail closed");
        assert_eq!(err.code, "E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN");

        // 3. Wrong lean_binary_sha256 in manifest (even with recomputed manifest_blake3!) MUST fail closed!
        let dir_wrong_lean = root.path().join("wrong_lean");
        write_synthetic_cache_dir(&dir_wrong_lean, &tc, BaseOleanClosure::StoreWorld);
        let manifest_path = dir_wrong_lean.join(BASE_OLEAN_MANIFEST_FILE);
        let mut raw: RawBaseOleanManifest =
            serde_json::from_slice(&fs::read(&manifest_path).expect("read manifest"))
                .expect("parse manifest");
        raw.lean_binary_sha256 =
            "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff".to_string();
        raw.manifest_blake3 = compute_manifest_blake3(
            &raw.schema,
            &raw.cache_key,
            &raw.lean_binary_sha256,
            &raw.libleanshared_sha256,
            &raw.base_closure_blake3,
            &raw.olean_sha256,
        );
        fs::write(&manifest_path, serde_json::to_vec_pretty(&raw).expect("encode"))
            .expect("rewrite manifest");
        let err = VerifiedBaseOleanStage::load_verified_from_dir(
            &dir_wrong_lean,
            &tc,
            BaseOleanClosure::StoreWorld,
        )
        .expect_err("wrong lean_binary_sha256 MUST fail closed");
        assert_eq!(err.code, "E_OPTB_BASE_STAGE_TOOLCHAIN_MISMATCH");

        // 4. Extra rogue file in cache dir MUST fail closed!
        let dir_extra = root.path().join("extra_file");
        write_synthetic_cache_dir(&dir_extra, &tc, BaseOleanClosure::StoreWorld);
        fs::write(dir_extra.join("RogueShadow.olean"), b"evil").expect("write extra");
        let err = VerifiedBaseOleanStage::load_verified_from_dir(
            &dir_extra,
            &tc,
            BaseOleanClosure::StoreWorld,
        )
        .expect_err("extra file MUST fail closed");
        assert_eq!(err.code, "E_OPTB_BASE_STAGE_EXTRA_FILE");

        // 5. Missing file in cache dir MUST fail closed!
        let dir_missing = root.path().join("missing_file");
        write_synthetic_cache_dir(&dir_missing, &tc, BaseOleanClosure::StoreWorld);
        fs::remove_file(dir_missing.join("X86_64CallLinkSem.olean")).expect("rm file");
        let err = VerifiedBaseOleanStage::load_verified_from_dir(
            &dir_missing,
            &tc,
            BaseOleanClosure::StoreWorld,
        )
        .expect_err("missing file MUST fail closed");
        assert_eq!(err.code, "E_OPTB_BASE_STAGE_MISSING_FILE");

        // 6. Tampered source during cold build MUST fail closed BEFORE compiling!
        let bad_proof_dir = root.path().join("bad_proofs");
        fs::create_dir_all(&bad_proof_dir).expect("mkdir bad_proofs");
        for &m in BaseOleanClosure::StoreWorld.modules() {
            fs::write(bad_proof_dir.join(format!("{m}.lean")), b"-- tampered\n")
                .expect("write bad lean");
        }
        let empty_cache = root.path().join("empty_cache");
        let err = VerifiedBaseOleanStage::load_or_build(
            &tc,
            &bad_proof_dir,
            BaseOleanClosure::StoreWorld,
            BaseOleanCachePolicy::CustomCacheRoot(empty_cache),
        )
        .expect_err("tampered source closure MUST fail closed before invoking lean");
        assert_eq!(err.code, "E_OPTB_BASE_STAGE_SOURCE_CLOSURE_MISMATCH");

        // 7. ReadOnlyPrebuilt on missing dir MUST fail closed!
        let err = VerifiedBaseOleanStage::load_or_build(
            &tc,
            &bad_proof_dir,
            BaseOleanClosure::StoreWorld,
            BaseOleanCachePolicy::ReadOnlyPrebuilt(root.path().join("nonexistent")),
        )
        .expect_err("missing prebuilt dir MUST fail closed");
        assert_eq!(err.code, "E_OPTB_BASE_STAGE_MISSING");

        // 8. P2-2: duplicate JSON key and non-object JSON root in manifest MUST fail closed!
        let dir_dup = root.path().join("dup_key");
        write_synthetic_cache_dir(&dir_dup, &tc, BaseOleanClosure::StoreWorld);
        let raw_manifest = fs::read_to_string(dir_dup.join(BASE_OLEAN_MANIFEST_FILE)).expect("read");
        let dup_manifest = raw_manifest.replacen('{', "{\"schema\":\"dup\",", 1);
        fs::write(dir_dup.join(BASE_OLEAN_MANIFEST_FILE), dup_manifest).expect("write dup");
        assert_eq!(
            VerifiedBaseOleanStage::load_verified_from_dir(&dir_dup, &tc, BaseOleanClosure::StoreWorld)
                .expect_err("duplicate manifest JSON key MUST fail closed")
                .code,
            "E_OPTB_BASE_STAGE_MANIFEST_INVALID"
        );
        fs::write(dir_dup.join(BASE_OLEAN_MANIFEST_FILE), b"[]").expect("write array");
        assert_eq!(
            VerifiedBaseOleanStage::load_verified_from_dir(&dir_dup, &tc, BaseOleanClosure::StoreWorld)
                .expect_err("non-object manifest JSON root MUST fail closed")
                .code,
            "E_OPTB_BASE_STAGE_MANIFEST_INVALID"
        );
    }
}
