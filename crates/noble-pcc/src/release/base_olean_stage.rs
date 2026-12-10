#![forbid(unsafe_code)]
//! Content-Addressed Verified Base `.olean` Staging for Option B (`base_olean_stage.rs`).
//! Cache key = `BLAKE3("noble-optb-base-olean-stage/v1\0" || lean_sha256 || "\0"
//! || libleanshared_sha256 || "\0" || base_closure_blake3)`. Fails closed on any symlink,
//! extra/missing file, toolchain/closure mismatch, manifest tamper, or 1-bit `.olean` flip.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::DirBuilderExt as _;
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
pub const BASE_OLEAN_MANIFEST_FILE: &str = "base-oleans-manifest.json";
pub const ENV_NOBLE_PCC_BASE_OLEANS_DIR: &str = "NOBLE_PCC_BASE_OLEANS_DIR";
pub const PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439: &str =
    "41deae6da9cb0a74c56112d08eaa16942fe6a903ac6d2270ad9d904fc3bcdef6";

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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseOleanClosure { StoreWorld, StoreWorldRfc8439 }

impl BaseOleanClosure {
    pub const fn modules(self) -> &'static [&'static str] {
        match self { Self::StoreWorld => ALL_BASE_MODULES.split_at(10).0, Self::StoreWorldRfc8439 => &ALL_BASE_MODULES }
    }
    pub const fn compile_waves(self) -> &'static [&'static [&'static str]] {
        match self { Self::StoreWorld => ALL_BASE_WAVES.split_at(7).0, Self::StoreWorldRfc8439 => &ALL_BASE_WAVES }
    }
    pub const fn pinned_source_closure_blake3(self) -> &'static str {
        match self {
            Self::StoreWorld => PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD,
            Self::StoreWorldRfc8439 => PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439,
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

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawBaseOleanManifest {
    schema: String,
    cache_key: String,
    lean_binary_sha256: String,
    libleanshared_sha256: String,
    base_closure_blake3: String,
    olean_sha256: BTreeMap<String, String>,
    manifest_blake3: String,
}

/// Private-constructor, zero-`Deserialize` handle to a `0o500` dir of verified `0o400` `.olean`s.
#[derive(Debug)]
pub struct VerifiedBaseOleanStage {
    staged_dir: EphemeralPrivateDir,
    closure: BaseOleanClosure,
    cache_key: String,
    source: BaseOleanStageSource,
    olean_sha256: BTreeMap<String, String>,
}

fn deny(code: &'static str, msg: impl Into<String>) -> ReleaseDenial { ReleaseDenial::new(code, msg) }

fn write_sealed_file(path: &Path, bytes: &[u8]) -> Result<(), ReleaseDenial> {
    fs::write(path, bytes).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("write `{}` failed: {e}", path.display())))?;
    set_mode_optb(path, 0o400)
}

impl VerifiedBaseOleanStage {
    pub fn path(&self) -> &Path { self.staged_dir.path() }
    pub const fn closure(&self) -> BaseOleanClosure { self.closure }
    pub fn cache_key(&self) -> &str { &self.cache_key }
    pub const fn source(&self) -> BaseOleanStageSource { self.source }
    pub fn olean_sha256(&self) -> &BTreeMap<String, String> { &self.olean_sha256 }

    /// Strict fail-closed loader for a single content-addressed cache directory.
    pub fn load_verified_from_dir(cache_dir: &Path, toolchain: &PinnedToolchain, closure: BaseOleanClosure) -> Result<Self, ReleaseDenial> {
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
        let RawBaseOleanManifest {
            schema, cache_key, lean_binary_sha256, libleanshared_sha256,
            base_closure_blake3, olean_sha256, manifest_blake3,
        } = serde_json::from_slice::<RawBaseOleanManifest>(&manifest_bytes)
            .map_err(|e| deny("E_OPTB_BASE_STAGE_MANIFEST_INVALID", format!("invalid manifest JSON: {e}")))?;
        if schema != BASE_OLEAN_MANIFEST_SCHEMA || olean_sha256.len() != closure.modules().len() { return Err(deny("E_OPTB_BASE_STAGE_MANIFEST_INVALID", "invalid manifest schema or module count")); }
        if lean_binary_sha256 != toolchain.lean_binary_sha256() || libleanshared_sha256 != toolchain.libleanshared_sha256() { return Err(deny("E_OPTB_BASE_STAGE_TOOLCHAIN_MISMATCH", "manifest toolchain SHA-256 mismatch")); }
        if base_closure_blake3 != closure.pinned_source_closure_blake3() { return Err(deny("E_OPTB_BASE_STAGE_CLOSURE_MISMATCH", "manifest source closure BLAKE3 mismatch")); }
        if cache_key != expected_key { return Err(deny("E_OPTB_BASE_STAGE_KEY_MISMATCH", format!("manifest cache_key `{cache_key}` != `{expected_key}`"))); }
        let recomputed = compute_manifest_blake3(&schema, &cache_key, &lean_binary_sha256, &libleanshared_sha256, &base_closure_blake3, &olean_sha256);
        if manifest_blake3 != recomputed { return Err(deny("E_OPTB_BASE_STAGE_MANIFEST_MISMATCH", format!("manifest_blake3 `{manifest_blake3}` != `{recomputed}`"))); }
        let mut verified_vec = Vec::with_capacity(closure.modules().len());
        for &module in closure.modules() {
            let fname = format!("{module}.olean");
            let Some(expected_sha) = olean_sha256.get(&fname) else { return Err(deny("E_OPTB_BASE_STAGE_MANIFEST_INVALID", format!("manifest missing digest for `{fname}`"))); };
            let bytes = read_regular_bounded(&cache_dir.join(&fname), MAX_SINGLE_OLEAN_BYTES, "E_OPTB_BASE_STAGE_IO")?;
            let actual_sha = sha256_hex(&bytes);
            if actual_sha != *expected_sha { return Err(deny("E_OPTB_BASE_STAGE_OLEAN_TAMPERED", format!("cached `{fname}` SHA-256 `{actual_sha}` != `{expected_sha}`"))); }
            verified_vec.push((fname, bytes));
        }
        let verified_oleans: BTreeMap<String, Vec<u8>> = verified_vec.into_iter().collect();
        let staged_dir = materialize_private_ro_stage(&verified_oleans)?;
        Ok(Self { staged_dir, closure, cache_key: expected_key, source: BaseOleanStageSource::CacheHit, olean_sha256 })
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
                return Self::load_verified_from_dir(&target, toolchain, closure);
            }
            BaseOleanCachePolicy::CustomCacheRoot(root) => {
                let key_dir = root.join(&cache_key);
                if fs::symlink_metadata(&key_dir).is_ok() { return Self::load_verified_from_dir(&key_dir, toolchain, closure); }
                root
            }
            BaseOleanCachePolicy::PrebuiltOrCacheRoot { prebuilt_root, cache_root } => {
                if let Some(root) = prebuilt_root {
                    if let Some(target) = resolve_prebuilt_key_dir(&root, &cache_key) {
                        return Self::load_verified_from_dir(&target, toolchain, closure);
                    }
                }
                let key_dir = cache_root.join(&cache_key);
                if fs::symlink_metadata(&key_dir).is_ok() { return Self::load_verified_from_dir(&key_dir, toolchain, closure); }
                cache_root
            }
        };
        let (verified_oleans, olean_sha256) = cold_build_from_verified_snapshot(toolchain, proof_dir, closure)?;
        let manifest = RawBaseOleanManifest {
            schema: BASE_OLEAN_MANIFEST_SCHEMA.to_string(),
            cache_key: cache_key.clone(),
            lean_binary_sha256: toolchain.lean_binary_sha256().to_string(),
            libleanshared_sha256: toolchain.libleanshared_sha256().to_string(),
            base_closure_blake3: closure.pinned_source_closure_blake3().to_string(),
            manifest_blake3: compute_manifest_blake3(
                BASE_OLEAN_MANIFEST_SCHEMA, &cache_key, toolchain.lean_binary_sha256(),
                toolchain.libleanshared_sha256(), closure.pinned_source_closure_blake3(), &olean_sha256,
            ),
            olean_sha256: olean_sha256.clone(),
        };
        publish_cache_atomically(&publish_root, &cache_key, &verified_oleans, &manifest)?;
        let staged_dir = materialize_private_ro_stage(&verified_oleans)?;
        Ok(Self { staged_dir, closure, cache_key, source: BaseOleanStageSource::ColdBuilt, olean_sha256 })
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
    if !meta.file_type().is_file() || meta.len() > max_bytes {
        return Err(deny(err_code, format!("invalid or oversized file `{}`", path.display())));
    }
    fs::read(path).map_err(|e| deny(err_code, format!("read `{}`: {e}", path.display())))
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

fn cold_build_from_verified_snapshot(
    toolchain: &PinnedToolchain, proof_dir: &Path, closure: BaseOleanClosure,
) -> Result<(BTreeMap<String, Vec<u8>>, BTreeMap<String, String>), ReleaseDenial> {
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
    for &module in closure.modules() {
        let fname = format!("{module}.olean");
        let bytes = read_regular_bounded(&build_out.join(&fname), MAX_SINGLE_OLEAN_BYTES, "E_OPTB_BASE_STAGE_COMPILE_FAILED")?;
        sha_vec.push((fname.clone(), sha256_hex(&bytes)));
        olean_vec.push((fname, bytes));
    }
    Ok((olean_vec.into_iter().collect(), sha_vec.into_iter().collect()))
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
        };
        let json = serde_json::to_vec_pretty(&manifest).expect("encode manifest");
        fs::write(dir.join(BASE_OLEAN_MANIFEST_FILE), json).expect("write manifest");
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
        let k_bad_lean = compute_base_olean_stage_cache_key(
            "0000000000000000000000000000000000000000000000000000000000000000",
            tc.libleanshared_sha256(),
            BaseOleanClosure::StoreWorld.pinned_source_closure_blake3(),
        );
        assert_eq!(k_sw.len(), 64);
        assert_ne!(k_sw, k_rfc);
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
    }
}
