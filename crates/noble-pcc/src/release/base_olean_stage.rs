#![forbid(unsafe_code)]
//! Content-Addressed Verified Base `.olean` Staging for Option B (parallel single-read BLAKE3 + `0o400` hardlink/copy).

use std::collections::{BTreeMap, BTreeSet};
use std::{fs, io::Read as _, path::{Path, PathBuf}, process::Command, sync::atomic::{AtomicU64, Ordering}, thread};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, MetadataExt as _};

use noble_pcc_elf_core::tcb_parsers::base_olean_stage_core::{
    self as stage_core, BaseOleanManifestAuditInput, BaseOleanManifestVersion, BaseOleanStageCoreError, LeanPathEntryKind,
};
use serde::{Deserialize, Serialize};

use crate::pcc_elf::{apply_scrubbed_lean_env_with_paths, sha256_hex};
use super::custody::{PinnedToolchain, ReleaseDenial, PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD, SOURCE_CLOSURE_DOMAIN};
use super::option_b_sandbox::{create_private_subdir, safe_remove_private_tree, set_mode_optb, EphemeralPrivateDir};
use super::runner::{run_pinned_cmd_bounded, MAX_RELEASE_DIAG_OUTPUT_BYTES};

pub const BASE_OLEAN_STAGE_KEY_DOMAIN: &str = "noble-optb-base-olean-stage/v1";
pub const BASE_OLEAN_MANIFEST_DIGEST_DOMAIN: &str = "noble-optb-base-olean-manifest/v1";
pub const BASE_OLEAN_MANIFEST_SCHEMA: &str = "noble-optb-base-olean-stage-manifest/v1";
pub const BASE_OLEAN_MANIFEST_SCHEMA_V2: &str = "noble-optb-base-olean-stage-manifest/v2";
pub const BASE_OLEAN_MANIFEST_FILE: &str = "base-oleans-manifest.json";
pub const ENV_NOBLE_PCC_BASE_OLEANS_DIR: &str = "NOBLE_PCC_BASE_OLEANS_DIR";
pub const PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439: &str = "36f1a7d56d035dcf0e936ed7d1f833b848c0907ca4798482883bb31f1c8949c6";
pub const PINNED_RELEASE_SOURCE_CLOSURE_NOBLE_BASE_DEFS: &str = "778434c4bb56558fb3bdb7d8e6be140f3143f198fbf289477b71f9cfe184b952";

const MAX_MANIFEST_BYTES: u64 = 1 << 20; const MAX_SINGLE_OLEAN_BYTES: u64 = 256 << 20;
const BASE_OLEAN_COMPILE_TIMEOUT_MS: u64 = 300_000; static PUBLISH_SEQ: AtomicU64 = AtomicU64::new(1);
const ALL_BASE_MODULES: [&str; 11] = ["NobleMemSem", "X86_64MemSem", "X86_64LoopInv", "X86_64Avx2Sem", "X86_64Fnv1aSem", "X86_64MemEqSem", "X86_64CksumSem", "X86_64RespIndexSem", "X86_64CallLinkSem", "X86_64StoreWorldSem", "NobleRfc8439Sem"];
const ALL_BASE_WAVES: [&[&str]; 8] = [&["NobleMemSem"], &["X86_64MemSem"], &["X86_64LoopInv"], &["X86_64Avx2Sem", "X86_64Fnv1aSem", "X86_64CksumSem"], &["X86_64MemEqSem", "X86_64RespIndexSem"], &["X86_64CallLinkSem"], &["X86_64StoreWorldSem"], &["NobleRfc8439Sem"]];
const NOBLE_BASE_DEFS_MODULES: [&str; 1] = ["NobleBaseDefs"]; const NOBLE_BASE_DEFS_WAVES: [&[&str]; 1] = [&["NobleBaseDefs"]];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseOleanClosure { StoreWorld, StoreWorldRfc8439, NobleBaseDefs }
impl BaseOleanClosure {
    pub const fn modules(self) -> &'static [&'static str] { match self { Self::StoreWorld => ALL_BASE_MODULES.split_at(10).0, Self::StoreWorldRfc8439 => &ALL_BASE_MODULES, Self::NobleBaseDefs => &NOBLE_BASE_DEFS_MODULES } }
    pub const fn compile_waves(self) -> &'static [&'static [&'static str]] { match self { Self::StoreWorld => ALL_BASE_WAVES.split_at(7).0, Self::StoreWorldRfc8439 => &ALL_BASE_WAVES, Self::NobleBaseDefs => &NOBLE_BASE_DEFS_WAVES } }
    pub const fn pinned_source_closure_blake3(self) -> &'static str { match self { Self::StoreWorld => PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD, Self::StoreWorldRfc8439 => PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439, Self::NobleBaseDefs => PINNED_RELEASE_SOURCE_CLOSURE_NOBLE_BASE_DEFS } }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BaseOleanCachePolicy { PrebuiltOrCacheRoot { prebuilt_root: Option<PathBuf>, cache_root: PathBuf }, CustomCacheRoot(PathBuf), ReadOnlyPrebuilt(PathBuf) }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum BaseOleanStageSource { CacheHit, ColdBuilt }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseOleanStageMode { ZeroCopyHardlinked, PrivateCopyFallback }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] enum ManifestUpgradePolicy { ReadOnly, UpgradeV1InPlace }

#[derive(Serialize, Deserialize)] #[serde(deny_unknown_fields)]
struct RawBaseOleanManifest {
    schema: String, cache_key: String, lean_binary_sha256: String, libleanshared_sha256: String,
    base_closure_blake3: String, olean_sha256: BTreeMap<String, String>,
    #[serde(skip_serializing_if = "Option::is_none")] olean_blake3: Option<BTreeMap<String, String>>,
    manifest_blake3: String,
}

#[derive(Debug)]
pub struct VerifiedBaseOleanStage {
    staged_dir: EphemeralPrivateDir, closure: BaseOleanClosure, cache_key: String,
    source: BaseOleanStageSource, stage_mode: BaseOleanStageMode, olean_sha256: BTreeMap<String, String>,
}

fn deny(code: &'static str, msg: impl Into<String>) -> ReleaseDenial { ReleaseDenial::new(code, msg) }
fn blake3_hex(bytes: &[u8]) -> String { blake3::hash(bytes).to_hex().to_string() }
fn is_real_dir(path: &Path) -> bool { fs::symlink_metadata(path).is_ok_and(|m| !m.file_type().is_symlink() && m.is_dir()) }
#[cfg(unix)] fn meta_mode_bits(meta: &fs::Metadata) -> u32 { meta.mode() }
#[cfg(not(unix))] fn meta_mode_bits(_meta: &fs::Metadata) -> u32 { 0 }

fn write_sealed_file(path: &Path, bytes: &[u8]) -> Result<(), ReleaseDenial> {
    use std::io::Write;
    let mut opts = fs::OpenOptions::new(); opts.write(true).create_new(true);
    #[cfg(unix)] { use std::os::unix::fs::OpenOptionsExt; opts.mode(0o600); }
    let mut file = opts.open(path).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("create `{}`: {e}", path.display())))?;
    if let Err(e) = file.write_all(bytes) { let _ = fs::remove_file(path); return Err(deny("E_OPTB_BASE_STAGE_IO", format!("write `{}`: {e}", path.display()))); }
    #[cfg(unix)] { use std::os::unix::fs::PermissionsExt; return file.set_permissions(fs::Permissions::from_mode(0o400)).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("seal `{}`: {e}", path.display()))); }
    #[cfg(not(unix))] set_mode_optb(path, 0o400)
}

fn stream_blake3_bounded(path: &Path, max_bytes: u64) -> Result<String, ReleaseDenial> {
    let mut f = fs::File::open(path).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("open `{}`: {e}", path.display())))?;
    let (mut h, mut buf, mut total) = (blake3::Hasher::new(), vec![0u8; 64 << 10], 0u64);
    loop {
        let n = f.read(&mut buf).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("read `{}`: {e}", path.display())))?;
        if n == 0 { break; }
        total = total.saturating_add(n as u64);
        if total > max_bytes { return Err(deny("E_OPTB_BASE_STAGE_IO", format!("oversized `{}`", path.display()))); }
        h.update(&buf[..n]);
    }
    Ok(h.finalize().to_hex().to_string())
}
fn check_digest(path: &Path, alg: &str, actual: &str, expected: &str) -> Result<(), ReleaseDenial> {
    if actual != expected { return Err(deny("E_OPTB_BASE_STAGE_OLEAN_TAMPERED", format!("cached `{}` {alg} `{actual}` != `{expected}`", path.display()))); }
    Ok(())
}

fn verify_and_stage_one_file(src: &Path, dst: &Path, expected_sha: &str, expected_b3: Option<&str>) -> Result<(BaseOleanStageMode, String), ReleaseDenial> {
    let sm = fs::symlink_metadata(src).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("lstat `{}`: {e}", src.display())))?;
    let hl_ok = stage_core::audit_stage_file_metadata(sm.file_type().is_symlink(), sm.file_type().is_file(), meta_mode_bits(&sm), sm.len(), MAX_SINGLE_OLEAN_BYTES).map_err(|e| match e {
        BaseOleanStageCoreError::SymlinkForbidden => deny("E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN", format!("symlink forbidden `{}`", src.display())),
        _ => deny("E_OPTB_BASE_STAGE_IO", format!("invalid or oversized `{}`", src.display())),
    })?;
    if hl_ok && fs::hard_link(src, dst).is_ok() {
        let dm = fs::symlink_metadata(dst).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("lstat staged `{}`: {e}", dst.display())))?;
        if !stage_core::audit_stage_file_metadata(dm.file_type().is_symlink(), dm.file_type().is_file(), meta_mode_bits(&dm), dm.len(), MAX_SINGLE_OLEAN_BYTES).unwrap_or(false) { return Err(deny("E_OPTB_BASE_STAGE_IO", format!("staged `{}` failed audit", dst.display()))); }
        let b3 = if let Some(exp) = expected_b3 { let act = stream_blake3_bounded(dst, MAX_SINGLE_OLEAN_BYTES)?; check_digest(dst, "BLAKE3", &act, exp)?; act }
            else { let bytes = read_regular_bounded(dst, MAX_SINGLE_OLEAN_BYTES, "E_OPTB_BASE_STAGE_IO")?; check_digest(dst, "SHA-256", &sha256_hex(&bytes), expected_sha)?; blake3_hex(&bytes) };
        return Ok((BaseOleanStageMode::ZeroCopyHardlinked, b3));
    }
    let bytes = read_regular_bounded(src, MAX_SINGLE_OLEAN_BYTES, "E_OPTB_BASE_STAGE_IO")?;
    let act_b3 = blake3_hex(&bytes);
    if let Some(exp) = expected_b3 { check_digest(src, "BLAKE3", &act_b3, exp)?; } else { check_digest(src, "SHA-256", &sha256_hex(&bytes), expected_sha)?; }
    write_sealed_file(dst, &bytes)?;
    Ok((BaseOleanStageMode::PrivateCopyFallback, act_b3))
}

fn build_v2_manifest(cache_key: &str, tc: &PinnedToolchain, closure: BaseOleanClosure, olean_sha256: &BTreeMap<String, String>, olean_blake3: BTreeMap<String, String>) -> RawBaseOleanManifest {
    let manifest_blake3 = compute_manifest_blake3(BASE_OLEAN_MANIFEST_SCHEMA_V2, cache_key, tc.lean_binary_sha256(), tc.libleanshared_sha256(), closure.pinned_source_closure_blake3(), olean_sha256, Some(&olean_blake3));
    RawBaseOleanManifest { schema: BASE_OLEAN_MANIFEST_SCHEMA_V2.into(), cache_key: cache_key.into(), lean_binary_sha256: tc.lean_binary_sha256().into(), libleanshared_sha256: tc.libleanshared_sha256().into(), base_closure_blake3: closure.pinned_source_closure_blake3().into(), olean_sha256: olean_sha256.clone(), olean_blake3: Some(olean_blake3), manifest_blake3 }
}

fn try_upgrade_v1_manifest_in_place(cache_dir: &Path, cache_key: &str, tc: &PinnedToolchain, closure: BaseOleanClosure, sha: &BTreeMap<String, String>, b3: BTreeMap<String, String>) {
    let (Ok(json), Some(parent)) = (serde_json::to_vec_pretty(&build_v2_manifest(cache_key, tc, closure, sha, b3)), cache_dir.parent().filter(|_| is_real_dir(cache_dir))) else { return; };
    let Ok(tmp_dir) = EphemeralPrivateDir::create_in(parent, "manifest-upgrade") else { return; };
    let tmp = tmp_dir.path().join(BASE_OLEAN_MANIFEST_FILE);
    if write_sealed_file(&tmp, &json).is_err() || !is_real_dir(cache_dir) { return; }
    if set_mode_optb(cache_dir, 0o700).is_ok() { let _ = fs::rename(&tmp, cache_dir.join(BASE_OLEAN_MANIFEST_FILE)).map_err(|_| fs::remove_file(&tmp)); let _ = set_mode_optb(cache_dir, 0o500); }
    else { let _ = fs::remove_file(&tmp); }
}

impl VerifiedBaseOleanStage {
    pub fn path(&self) -> &Path { self.staged_dir.path() }
    pub const fn closure(&self) -> BaseOleanClosure { self.closure }
    pub fn cache_key(&self) -> &str { &self.cache_key }
    pub const fn source(&self) -> BaseOleanStageSource { self.source }
    pub const fn stage_mode(&self) -> BaseOleanStageMode { self.stage_mode }
    pub fn olean_sha256(&self) -> &BTreeMap<String, String> { &self.olean_sha256 }

    pub fn load_verified_from_dir(cache_dir: &Path, toolchain: &PinnedToolchain, closure: BaseOleanClosure) -> Result<Self, ReleaseDenial> {
        Self::load_verified_from_dir_inner(cache_dir, toolchain, closure, ManifestUpgradePolicy::ReadOnly)
    }
    fn load_verified_from_dir_inner(cache_dir: &Path, tc: &PinnedToolchain, closure: BaseOleanClosure, upgrade: ManifestUpgradePolicy) -> Result<Self, ReleaseDenial> {
        let dm = fs::symlink_metadata(cache_dir).map_err(|e| deny("E_OPTB_BASE_STAGE_MISSING", format!("cache dir `{}`: {e}", cache_dir.display())))?;
        if dm.file_type().is_symlink() { return Err(deny("E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN", format!("cache dir `{}` is symlink", cache_dir.display()))); }
        if !dm.is_dir() { return Err(deny("E_OPTB_BASE_STAGE_MISSING", format!("`{}` is not a dir", cache_dir.display()))); }
        let expected_key = compute_base_olean_stage_cache_key(tc.lean_binary_sha256(), tc.libleanshared_sha256(), closure.pinned_source_closure_blake3());
        let mut expected: BTreeSet<String> = closure.modules().iter().map(|m| format!("{m}.olean")).collect(); expected.insert(BASE_OLEAN_MANIFEST_FILE.into());
        let mut actual = BTreeSet::new();
        for entry_res in fs::read_dir(cache_dir).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("read_dir: {e}")))? {
            let entry = entry_res.map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("read_dir entry: {e}")))?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("lstat `{}`: {e}", path.display())))?;
            if meta.file_type().is_symlink() { return Err(deny("E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN", format!("symlink `{}`", path.display()))); }
            if !meta.file_type().is_file() { return Err(deny("E_OPTB_BASE_STAGE_INVALID_ENTRY", format!("non-regular `{}`", path.display()))); }
            let Some(name) = entry.file_name().to_str().map(str::to_string) else { return Err(deny("E_OPTB_BASE_STAGE_INVALID_ENTRY", "non-UTF-8 filename")); };
            if !expected.contains(&name) || actual.len() >= expected.len() { return Err(deny("E_OPTB_BASE_STAGE_EXTRA_FILE", format!("extra file `{name}`"))); }
            actual.insert(name);
        }
        stage_core::validate_enumerated_stage_entries(expected.len(), actual.len(), false, false, false).map_err(|_| deny("E_OPTB_BASE_STAGE_MISSING_FILE", "missing staged .olean or manifest"))?;
        let mbytes = read_regular_bounded(&cache_dir.join(BASE_OLEAN_MANIFEST_FILE), MAX_MANIFEST_BYTES, "E_OPTB_BASE_STAGE_MANIFEST_INVALID")?;
        let mval = crate::strict_json::parse_strict_json_object(std::str::from_utf8(&mbytes).map_err(|e| deny("E_OPTB_BASE_STAGE_MANIFEST_INVALID", format!("UTF-8: {e}")))?).map_err(|e| deny("E_OPTB_BASE_STAGE_MANIFEST_INVALID", format!("JSON: {e}")))?;
        let RawBaseOleanManifest { schema, cache_key, lean_binary_sha256, libleanshared_sha256, base_closure_blake3, olean_sha256, olean_blake3, manifest_blake3 } = serde_json::from_value(mval).map_err(|e| deny("E_OPTB_BASE_STAGE_MANIFEST_INVALID", format!("JSON: {e}")))?;
        let recomputed = compute_manifest_blake3(&schema, &cache_key, &lean_binary_sha256, &libleanshared_sha256, &base_closure_blake3, &olean_sha256, olean_blake3.as_ref());
        let ver = stage_core::validate_base_olean_manifest_integrity(&BaseOleanManifestAuditInput {
            is_schema_v1: schema == BASE_OLEAN_MANIFEST_SCHEMA, is_schema_v2: schema == BASE_OLEAN_MANIFEST_SCHEMA_V2, has_blake3_map: olean_blake3.is_some(),
            expected_module_count: closure.modules().len(), sha256_map_len: olean_sha256.len(), blake3_map_len: olean_blake3.as_ref().map_or(0, BTreeMap::len),
            lean_sha256_matches: lean_binary_sha256 == tc.lean_binary_sha256(), libleanshared_sha256_matches: libleanshared_sha256 == tc.libleanshared_sha256(),
            base_closure_matches: base_closure_blake3 == closure.pinned_source_closure_blake3(), cache_key_matches: cache_key == expected_key, manifest_blake3_matches: manifest_blake3 == recomputed,
        }).map_err(|e| match e {
            BaseOleanStageCoreError::InvalidManifestSchema | BaseOleanStageCoreError::ModuleCountMismatch => deny("E_OPTB_BASE_STAGE_MANIFEST_INVALID", format!("invalid manifest: {e:?}")),
            BaseOleanStageCoreError::ToolchainMismatch => deny("E_OPTB_BASE_STAGE_TOOLCHAIN_MISMATCH", "toolchain SHA-256 mismatch"),
            BaseOleanStageCoreError::ClosureMismatch => deny("E_OPTB_BASE_STAGE_CLOSURE_MISMATCH", "source closure BLAKE3 mismatch"),
            BaseOleanStageCoreError::CacheKeyMismatch => deny("E_OPTB_BASE_STAGE_KEY_MISMATCH", format!("cache_key `{cache_key}` != `{expected_key}`")),
            _ => deny("E_OPTB_BASE_STAGE_MANIFEST_MISMATCH", format!("manifest_blake3 `{manifest_blake3}` != `{recomputed}`")),
        })?;
        let staged_dir = cache_dir.parent().and_then(|p| EphemeralPrivateDir::create_in(p, "base-stage").ok()).map_or_else(|| EphemeralPrivateDir::create("base-stage"), Ok)?;
        let staged_root = staged_dir.path();
        let results: Vec<Result<(String, BaseOleanStageMode, String), ReleaseDenial>> = thread::scope(|scope| {
            closure.modules().iter().map(|&m| {
                let (fname, sha_ref, b3_ref) = (format!("{m}.olean"), &olean_sha256, &olean_blake3);
                scope.spawn(move || {
                    let exp_sha = sha_ref.get(&fname).ok_or_else(|| deny("E_OPTB_BASE_STAGE_MANIFEST_INVALID", format!("missing SHA-256 `{fname}`")))?;
                    let exp_b3 = b3_ref.as_ref().map(|mp| mp.get(&fname).map(String::as_str).ok_or_else(|| deny("E_OPTB_BASE_STAGE_MANIFEST_INVALID", format!("missing BLAKE3 `{fname}`")))).transpose()?;
                    let (mode, b3) = verify_and_stage_one_file(&cache_dir.join(&fname), &staged_root.join(&fname), exp_sha, exp_b3)?;
                    Ok((fname, mode, b3))
                })
            }).collect::<Vec<_>>().into_iter().map(|h| h.join().unwrap_or_else(|_| Err(deny("E_OPTB_BASE_STAGE_IO", "base stage thread panicked")))).collect()
        });
        let (mut all_hl, mut b3_map) = (true, BTreeMap::new());
        for res in results { let (fname, mode, b3) = res?; if mode != BaseOleanStageMode::ZeroCopyHardlinked { all_hl = false; } b3_map.insert(fname, b3); }
        set_mode_optb(staged_dir.path(), 0o500)?;
        if ver != BaseOleanManifestVersion::V2WithBlake3 && upgrade == ManifestUpgradePolicy::UpgradeV1InPlace { try_upgrade_v1_manifest_in_place(cache_dir, &expected_key, tc, closure, &olean_sha256, b3_map); }
        Ok(Self { staged_dir, closure, cache_key: expected_key, source: BaseOleanStageSource::CacheHit, stage_mode: if all_hl { BaseOleanStageMode::ZeroCopyHardlinked } else { BaseOleanStageMode::PrivateCopyFallback }, olean_sha256 })
    }

    pub fn load_or_build(tc: &PinnedToolchain, proof_dir: &Path, closure: BaseOleanClosure, policy: BaseOleanCachePolicy) -> Result<Self, ReleaseDenial> {
        let cache_key = compute_base_olean_stage_cache_key(tc.lean_binary_sha256(), tc.libleanshared_sha256(), closure.pinned_source_closure_blake3());
        let publish_root = match policy {
            BaseOleanCachePolicy::ReadOnlyPrebuilt(root) => return Self::load_verified_from_dir_inner(&resolve_prebuilt_key_dir(&root, &cache_key).unwrap_or(root), tc, closure, ManifestUpgradePolicy::ReadOnly),
            BaseOleanCachePolicy::CustomCacheRoot(root) => root,
            BaseOleanCachePolicy::PrebuiltOrCacheRoot { prebuilt_root, cache_root } => {
                if let Some(target) = prebuilt_root.and_then(|r| resolve_prebuilt_key_dir(&r, &cache_key)) { return Self::load_verified_from_dir_inner(&target, tc, closure, ManifestUpgradePolicy::ReadOnly); }
                cache_root
            }
        };
        let key_dir = publish_root.join(&cache_key);
        if fs::symlink_metadata(&key_dir).is_ok() { return Self::load_verified_from_dir_inner(&key_dir, tc, closure, ManifestUpgradePolicy::UpgradeV1InPlace); }
        let (oleans, olean_sha256, olean_blake3) = cold_build_from_verified_snapshot(tc, proof_dir, closure)?;
        publish_cache_atomically(&publish_root, &cache_key, &oleans, &build_v2_manifest(&cache_key, tc, closure, &olean_sha256, olean_blake3))?;
        let staged_dir = EphemeralPrivateDir::create("base-stage")?;
        for (fname, bytes) in &oleans { write_sealed_file(&staged_dir.path().join(fname), bytes)?; }
        set_mode_optb(staged_dir.path(), 0o500)?;
        Ok(Self { staged_dir, closure, cache_key, source: BaseOleanStageSource::ColdBuilt, stage_mode: BaseOleanStageMode::PrivateCopyFallback, olean_sha256 })
    }
}

pub fn compute_base_olean_stage_cache_key(lean_sha: &str, liblean_sha: &str, closure_b3: &str) -> String {
    blake3::Hash::from_bytes(stage_core::compute_base_olean_stage_cache_key_nostd(lean_sha.as_bytes(), liblean_sha.as_bytes(), closure_b3.as_bytes())).to_hex().to_string()
}
fn compute_manifest_blake3(schema: &str, cache_key: &str, lean_sha: &str, liblean_sha: &str, closure_b3: &str, olean_sha256: &BTreeMap<String, String>, olean_blake3: Option<&BTreeMap<String, String>>) -> String {
    let mut h = blake3::Hasher::new();
    for f in [BASE_OLEAN_MANIFEST_DIGEST_DOMAIN, schema, cache_key, lean_sha, liblean_sha, closure_b3] { h.update(f.as_bytes()); h.update(&[0u8]); }
    let hash_map = |h: &mut blake3::Hasher, m: &BTreeMap<String, String>| { for (k, v) in m { h.update(k.as_bytes()); h.update(&[0u8]); h.update(v.as_bytes()); h.update(&[0u8]); } };
    hash_map(&mut h, olean_sha256);
    if let Some(b3_map) = olean_blake3 { h.update(b"blake3\0"); hash_map(&mut h, b3_map); }
    h.finalize().to_hex().to_string()
}
fn resolve_prebuilt_key_dir(root: &Path, cache_key: &str) -> Option<PathBuf> {
    let keyed = root.join(cache_key);
    if fs::symlink_metadata(&keyed).is_ok() { Some(keyed) } else if fs::symlink_metadata(root.join(BASE_OLEAN_MANIFEST_FILE)).is_ok() { Some(root.to_path_buf()) } else { None }
}
fn read_regular_bounded(path: &Path, max_bytes: u64, err_code: &'static str) -> Result<Vec<u8>, ReleaseDenial> {
    if fs::symlink_metadata(path).map_err(|e| deny(err_code, format!("lstat `{}`: {e}", path.display())))?.file_type().is_symlink() { return Err(deny("E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN", format!("symlink `{}`", path.display()))); }
    let file = fs::File::open(path).map_err(|e| deny(err_code, format!("open `{}`: {e}", path.display())))?;
    let fmeta = file.metadata().map_err(|e| deny(err_code, format!("fstat `{}`: {e}", path.display())))?;
    if !fmeta.file_type().is_file() || fmeta.len() > max_bytes { return Err(deny(err_code, format!("invalid/oversized `{}`", path.display()))); }
    let mut buf = Vec::with_capacity(usize::try_from(fmeta.len()).unwrap_or(0));
    file.take(max_bytes.saturating_add(1)).read_to_end(&mut buf).map_err(|e| deny(err_code, format!("read `{}`: {e}", path.display())))?;
    if buf.len() as u64 > max_bytes { return Err(deny(err_code, format!("oversized `{}`", path.display()))); }
    Ok(buf)
}
fn publish_cache_atomically(root: &Path, cache_key: &str, oleans: &BTreeMap<String, Vec<u8>>, manifest: &RawBaseOleanManifest) -> Result<(), ReleaseDenial> {
    fs::create_dir_all(root).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("create_dir_all `{}`: {e}", root.display())))?;
    set_mode_optb(root, 0o700)?;
    let tmp_dir = root.join(format!(".staging-{}-{}", std::process::id(), PUBLISH_SEQ.fetch_add(1, Ordering::Relaxed)));
    let mut b = fs::DirBuilder::new(); #[cfg(unix)] b.mode(0o700);
    b.create(&tmp_dir).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("create `{}`: {e}", tmp_dir.display())))?;
    let write_res: Result<(), ReleaseDenial> = (|| {
        for (fname, bytes) in oleans { write_sealed_file(&tmp_dir.join(fname), bytes)?; }
        write_sealed_file(&tmp_dir.join(BASE_OLEAN_MANIFEST_FILE), &serde_json::to_vec_pretty(manifest).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("encode manifest: {e}")))?)?;
        set_mode_optb(&tmp_dir, 0o500)
    })();
    if let Err(err) = write_res { safe_remove_private_tree(&tmp_dir); return Err(err); }
    let final_dir = root.join(cache_key);
    if let Err(e) = fs::rename(&tmp_dir, &final_dir) { safe_remove_private_tree(&tmp_dir); if fs::symlink_metadata(&final_dir).is_err() { return Err(deny("E_OPTB_BASE_STAGE_IO", format!("rename `{}`: {e}", final_dir.display()))); } }
    Ok(())
}

type ColdBuildOutputs = (BTreeMap<String, Vec<u8>>, BTreeMap<String, String>, BTreeMap<String, String>);
fn cold_build_from_verified_snapshot(tc: &PinnedToolchain, proof_dir: &Path, closure: BaseOleanClosure) -> Result<ColdBuildOutputs, ReleaseDenial> {
    let canon = fs::canonicalize(proof_dir).map_err(|e| deny("E_OPTB_BASE_STAGE_SOURCE_MISSING", format!("canonicalize `{}`: {e}", proof_dir.display())))?;
    let in_mem: BTreeMap<String, Vec<u8>> = closure.modules().iter().map(|&m| { let f = format!("{m}.lean"); Ok((f.clone(), read_regular_bounded(&canon.join(&f), MAX_SINGLE_OLEAN_BYTES, "E_OPTB_BASE_STAGE_SOURCE_MISSING")?)) }).collect::<Result<_, ReleaseDenial>>()?;
    let mut ch = blake3::Hasher::new(); ch.update(SOURCE_CLOSURE_DOMAIN.as_bytes()); ch.update(&[0u8]);
    for (f, b) in &in_mem { let l = u64::try_from(b.len()).map_err(|_| deny("E_OPTB_BASE_STAGE_IO", "source len overflow"))?; ch.update(f.as_bytes()); ch.update(&[0u8]); ch.update(&l.to_le_bytes()); ch.update(blake3::hash(b).as_bytes()); }
    let act = ch.finalize().to_hex().to_string();
    if act != closure.pinned_source_closure_blake3() { return Err(deny("E_OPTB_BASE_STAGE_SOURCE_CLOSURE_MISMATCH", format!("source closure `{act}` != `{}`", closure.pinned_source_closure_blake3()))); }
    let work = EphemeralPrivateDir::create("base-build")?;
    let (src_snap, build_out) = (create_private_subdir(work.path(), "src_snapshot", 0o700)?, create_private_subdir(work.path(), "build_out", 0o700)?);
    for (f, b) in &in_mem { write_sealed_file(&src_snap.join(f), b)?; }
    set_mode_optb(&src_snap, 0o500)?;
    for &wave in closure.compile_waves() {
        let results: Vec<Result<(), ReleaseDenial>> = thread::scope(|scope| {
            wave.iter().map(|&m| {
                let (sr, or, wr) = (&src_snap, &build_out, work.path());
                scope.spawn(move || {
                    let s = create_private_subdir(wr, &format!("s_{m}"), 0o700)?;
                    let (cwd, home, tmp) = (create_private_subdir(&s, "cwd", 0o700)?, create_private_subdir(&s, "home", 0o700)?, create_private_subdir(&s, "tmp", 0o700)?);
                    let mut cmd = Command::new(tc.lean_bin()); cmd.arg("-R").arg(sr).arg("-o").arg(or.join(format!("{m}.olean"))).arg(sr.join(format!("{m}.lean")));
                    stage_core::validate_staged_lean_path_order(&[LeanPathEntryKind::OutOleanDir]).map_err(|e| deny("E_OPTB_BASE_STAGE_IO", format!("LEAN_PATH order: {e:?}")))?;
                    apply_scrubbed_lean_env_with_paths(&mut cmd, tc.lean_bin(), &cwd, &home, &tmp, &[or.as_path()]);
                    let out = run_pinned_cmd_bounded(cmd, BASE_OLEAN_COMPILE_TIMEOUT_MS, &format!("optb base lean {m}"), MAX_RELEASE_DIAG_OUTPUT_BYTES, MAX_RELEASE_DIAG_OUTPUT_BYTES)?;
                    if !out.success || out.exit_code != Some(0) { return Err(deny("E_OPTB_BASE_STAGE_COMPILE_FAILED", format!("lean `{m}` failed (exit {:?}): {}\n{}", out.exit_code, out.stdout, out.stderr))); }
                    Ok(())
                })
            }).collect::<Vec<_>>().into_iter().map(|h| h.join().unwrap_or_else(|_| Err(deny("E_OPTB_BASE_STAGE_COMPILE_FAILED", "base compile panicked")))).collect()
        });
        for r in results { r?; }
    }
    let (mut oleans, mut shas, mut b3s) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
    for &m in closure.modules() {
        let f = format!("{m}.olean"); let bytes = read_regular_bounded(&build_out.join(&f), MAX_SINGLE_OLEAN_BYTES, "E_OPTB_BASE_STAGE_COMPILE_FAILED")?;
        shas.insert(f.clone(), sha256_hex(&bytes)); b3s.insert(f.clone(), blake3_hex(&bytes)); oleans.insert(f, bytes);
    }
    Ok((oleans, shas, b3s))
}
