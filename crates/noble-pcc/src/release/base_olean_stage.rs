use super::{
    check::decode_hex_32,
    custody::{
        PinnedToolchain, ReleaseDenial, PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD,
        SOURCE_CLOSURE_DOMAIN,
    },
    dn,
    option_b_sandbox::{
        create_private_subdir, safe_remove_private_tree, set_mode_optb, EphemeralPrivateDir,
    },
    runner::run_scrubbed_tool,
};
use crate::{pcc_elf::sha256_hex, strict_json::parse_strict_json_as};
use noble_pcc_elf_core::{
    option_b_base_stage_core::{
        verify_base_stage_permissions, verify_base_stage_policy_witness,
        verify_staged_lean_path_order, BASE_STAGE_DIR_MODE, BASE_STAGE_FILE_MODE,
        BASE_STAGE_LEAN_PATH_ENTRIES, BASE_STAGE_OUT_OLEAN_IDX, BASE_STAGE_STAGED_BASE_IDX,
    },
    tcb_parsers::base_olean_stage_core::{
        self as stage_core, BaseOleanManifestAuditInput, BaseOleanManifestVersion,
        BaseOleanStageCoreError, LeanPathEntryKind,
    },
};
use serde::{Deserialize, Serialize};
#[cfg(unix)]
use std::os::unix::fs::{
    DirBuilderExt as _, MetadataExt as _, OpenOptionsExt as _, PermissionsExt as _,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{Read as _, Write as _},
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    thread,
};
pub const BASE_OLEAN_STAGE_KEY_DOMAIN: &str = "noble-optb-base-olean-stage/v1";
pub const BASE_OLEAN_MANIFEST_DIGEST_DOMAIN: &str = "noble-optb-base-olean-manifest/v1";
pub const BASE_OLEAN_MANIFEST_SCHEMA: &str = "noble-optb-base-olean-stage-manifest/v1";
pub const BASE_OLEAN_MANIFEST_SCHEMA_V2: &str = "noble-optb-base-olean-stage-manifest/v2";
pub const BASE_OLEAN_MANIFEST_FILE: &str = "base-oleans-manifest.json";
pub const ENV_NOBLE_PCC_BASE_OLEANS_DIR: &str = "NOBLE_PCC_BASE_OLEANS_DIR";
pub const PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439: &str =
    "36f1a7d56d035dcf0e936ed7d1f833b848c0907ca4798482883bb31f1c8949c6";
pub const PINNED_RELEASE_SOURCE_CLOSURE_NOBLE_BASE_DEFS: &str =
    "778434c4bb56558fb3bdb7d8e6be140f3143f198fbf289477b71f9cfe184b952";
const MAX_SINGLE_OLEAN_BYTES: u64 = 256 << 20;
static PUBLISH_SEQ: AtomicU64 = AtomicU64::new(1);
const NOBLE_BASE_DEFS_MODULES: [&str; 1] = ["NobleBaseDefs"];
const NOBLE_BASE_DEFS_WAVES: [&[&str]; 1] = [&["NobleBaseDefs"]];
const ALL_BASE_MODULES: [&str; 11] = [
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64MemEqSem",
    "X86_64CksumSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64StoreWorldSem",
    "NobleRfc8439Sem",
];
const ALL_BASE_WAVES: [&[&str]; 8] = [
    &["NobleMemSem"],
    &["X86_64MemSem"],
    &["X86_64LoopInv"],
    &["X86_64Avx2Sem", "X86_64Fnv1aSem", "X86_64CksumSem"],
    &["X86_64MemEqSem", "X86_64RespIndexSem"],
    &["X86_64CallLinkSem"],
    &["X86_64StoreWorldSem"],
    &["NobleRfc8439Sem"],
];
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseOleanClosure {
    StoreWorld,
    StoreWorldRfc8439,
    NobleBaseDefs,
}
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
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BaseOleanCachePolicy {
    PrebuiltOrCacheRoot {
        prebuilt_root: Option<PathBuf>,
        cache_root: PathBuf,
    },
    CustomCacheRoot(PathBuf),
    ReadOnlyPrebuilt(PathBuf),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseOleanStageSource {
    CacheHit,
    ColdBuilt,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseOleanStageMode {
    ZeroCopyHardlinked,
    PrivateCopyFallback,
}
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
#[derive(Debug)]
#[doc = "```compile_fail,E0451\nuse std::collections::BTreeMap; use noble_pcc::release::{BaseOleanClosure, BaseOleanStageMode, BaseOleanStageSource, VerifiedBaseOleanStage}; fn forge() -> VerifiedBaseOleanStage { VerifiedBaseOleanStage { staged_dir: todo!(), closure: BaseOleanClosure::StoreWorld, cache_key: String::new(), source: BaseOleanStageSource::CacheHit, stage_mode: BaseOleanStageMode::ZeroCopyHardlinked, olean_sha256: BTreeMap::new() } }\n```"]
pub struct VerifiedBaseOleanStage {
    staged_dir: EphemeralPrivateDir,
    closure: BaseOleanClosure,
    cache_key: String,
    source: BaseOleanStageSource,
    stage_mode: BaseOleanStageMode,
    olean_sha256: BTreeMap<String, String>,
}
fn io_err(m: String) -> ReleaseDenial {
    dn("E_OPTB_BASE_STAGE_IO", m)
}
fn lstat_no_symlink(p: &Path, code: &'static str) -> Result<fs::Metadata, ReleaseDenial> {
    let m =
        fs::symlink_metadata(p).map_err(|e| dn(code, format!("lstat `{}`: {e}", p.display())))?;
    ensure_err!(
        !m.file_type().is_symlink(),
        dn(
            "E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN",
            format!("symlink `{}`", p.display())
        )
    );
    Ok(m)
}
fn write_sealed_file(p: &Path, bytes: &[u8]) -> Result<(), ReleaseDenial> {
    let mut opts = fs::OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    opts.mode(0o600);
    let mut f = opts
        .open(p)
        .map_err(|e| io_err(format!("create `{}`: {e}", p.display())))?;
    if let Err(e) = f.write_all(bytes) {
        let _ = fs::remove_file(p);
        return Err(io_err(format!("write `{}`: {e}", p.display())));
    }
    #[cfg(unix)]
    {
        return f
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|e| io_err(format!("seal `{}`: {e}", p.display())));
    }
    #[cfg(not(unix))]
    set_mode_optb(p, 0o400)
}
fn read_regular_bounded(p: &Path, max: u64, code: &'static str) -> Result<Vec<u8>, ReleaseDenial> {
    let _ = lstat_no_symlink(p, code)?;
    let f = fs::File::open(p).map_err(|e| dn(code, format!("open `{}`: {e}", p.display())))?;
    let fm = f
        .metadata()
        .map_err(|e| dn(code, format!("fstat `{}`: {e}", p.display())))?;
    ensure_err!(
        fm.file_type().is_file() && fm.len() <= max,
        dn(code, format!("invalid/oversized `{}`", p.display()))
    );
    let mut buf = Vec::with_capacity(usize::try_from(fm.len()).unwrap_or(0));
    f.take(max + 1)
        .read_to_end(&mut buf)
        .map_err(|e| dn(code, format!("read `{}`: {e}", p.display())))?;
    (buf.len() as u64 <= max)
        .then_some(buf)
        .ok_or_else(|| dn(code, format!("oversized `{}`", p.display())))
}
fn verify_and_stage_one_file(
    src: &Path,
    dst: &Path,
    exp_sha: &str,
    exp_b3: Option<&str>,
) -> Result<(BaseOleanStageMode, String), ReleaseDenial> {
    let (chk, audit) = (
        |p: &Path, alg, act: &str, exp| {
            (act == exp).then_some(()).ok_or_else(|| {
                dn(
                    "E_OPTB_BASE_STAGE_OLEAN_TAMPERED",
                    format!("cached `{}` {alg} `{act}` != `{exp}`", p.display()),
                )
            })
        },
        |p: &Path| {
            let m = fs::symlink_metadata(p)
                .map_err(|e| io_err(format!("lstat `{}`: {e}", p.display())))?;
            #[cfg(unix)]
            let mb = m.mode();
            #[cfg(not(unix))]
            let mb = 0u32;
            stage_core::audit_stage_file_metadata(
                m.file_type().is_symlink(),
                m.file_type().is_file(),
                mb,
                m.len(),
                MAX_SINGLE_OLEAN_BYTES,
            )
            .map_err(|e| {
                dn(
                    if e == BaseOleanStageCoreError::SymlinkForbidden {
                        "E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN"
                    } else {
                        "E_OPTB_BASE_STAGE_IO"
                    },
                    format!("audit `{}`: {e:?}", p.display()),
                )
            })
        },
    );
    if audit(src)? && fs::hard_link(src, dst).is_ok() {
        ensure_err!(
            audit(dst).unwrap_or(false),
            io_err(format!("staged `{}` failed audit", dst.display()))
        );
        if let Some(exp) = exp_b3 {
            let mut h = blake3::Hasher::new();
            ensure_err!(
                std::io::copy(
                    &mut fs::File::open(dst)
                        .map_err(|e| io_err(format!("open: {e}")))?
                        .take(MAX_SINGLE_OLEAN_BYTES + 1),
                    &mut h
                )
                .map_err(|e| io_err(format!("read: {e}")))?
                    <= MAX_SINGLE_OLEAN_BYTES,
                io_err("oversized staged .olean".into())
            );
            let a = h.finalize().to_hex().to_string();
            chk(dst, "BLAKE3", &a, exp)?;
            return Ok((BaseOleanStageMode::ZeroCopyHardlinked, a));
        }
        let b = read_regular_bounded(dst, MAX_SINGLE_OLEAN_BYTES, "E_OPTB_BASE_STAGE_IO")?;
        chk(dst, "SHA-256", &sha256_hex(&b), exp_sha)?;
        return Ok((
            BaseOleanStageMode::ZeroCopyHardlinked,
            blake3::hash(&b).to_hex().to_string(),
        ));
    }
    let bytes = read_regular_bounded(src, MAX_SINGLE_OLEAN_BYTES, "E_OPTB_BASE_STAGE_IO")?;
    let act_b3 = blake3::hash(&bytes).to_hex().to_string();
    if let Some(exp) = exp_b3 {
        chk(src, "BLAKE3", &act_b3, exp)?;
    } else {
        chk(src, "SHA-256", &sha256_hex(&bytes), exp_sha)?;
    }
    write_sealed_file(dst, &bytes)?;
    Ok((BaseOleanStageMode::PrivateCopyFallback, act_b3))
}
pub fn compute_base_olean_stage_cache_key(
    lean_sha: &str,
    liblean_sha: &str,
    closure_b3: &str,
) -> String {
    blake3::Hash::from_bytes(stage_core::compute_base_olean_stage_cache_key_nostd(
        lean_sha.as_bytes(),
        liblean_sha.as_bytes(),
        closure_b3.as_bytes(),
    ))
    .to_hex()
    .to_string()
}
fn compute_manifest_blake3(
    schema: &str,
    cache_key: &str,
    lean_sha: &str,
    liblean_sha: &str,
    closure_b3: &str,
    olean_sha256: &BTreeMap<String, String>,
    olean_blake3: Option<&BTreeMap<String, String>>,
) -> String {
    let mut h = blake3::Hasher::new();
    for f in [
        BASE_OLEAN_MANIFEST_DIGEST_DOMAIN,
        schema,
        cache_key,
        lean_sha,
        liblean_sha,
        closure_b3,
    ] {
        h.update(f.as_bytes());
        h.update(&[0]);
    }
    for (tag, m) in [(None, olean_sha256)]
        .into_iter()
        .chain(olean_blake3.map(|b| (Some(b"blake3\0".as_slice()), b)))
    {
        if let Some(t) = tag {
            h.update(t);
        }
        for (k, v) in m {
            h.update(k.as_bytes());
            h.update(&[0]);
            h.update(v.as_bytes());
            h.update(&[0]);
        }
    }
    h.finalize().to_hex().to_string()
}
fn build_v2_manifest(
    cache_key: &str,
    tc: &PinnedToolchain,
    cl: BaseOleanClosure,
    sha: &BTreeMap<String, String>,
    b3: BTreeMap<String, String>,
) -> RawBaseOleanManifest {
    let manifest_blake3 = compute_manifest_blake3(
        BASE_OLEAN_MANIFEST_SCHEMA_V2,
        cache_key,
        tc.lean_binary_sha256(),
        tc.libleanshared_sha256(),
        cl.pinned_source_closure_blake3(),
        sha,
        Some(&b3),
    );
    RawBaseOleanManifest {
        schema: BASE_OLEAN_MANIFEST_SCHEMA_V2.into(),
        cache_key: cache_key.into(),
        lean_binary_sha256: tc.lean_binary_sha256().into(),
        libleanshared_sha256: tc.libleanshared_sha256().into(),
        base_closure_blake3: cl.pinned_source_closure_blake3().into(),
        olean_sha256: sha.clone(),
        olean_blake3: Some(b3),
        manifest_blake3,
    }
}
impl VerifiedBaseOleanStage {
    pub fn path(&self) -> &Path {
        self.staged_dir.path()
    }
    getters!(
        copy closure: BaseOleanClosure;
        str cache_key: &str;
        copy source: BaseOleanStageSource;
        copy stage_mode: BaseOleanStageMode;
        ref olean_sha256: BTreeMap<String, String>;
    );
    fn load_verified_from_dir_inner(
        cache_dir: &Path,
        tc: &PinnedToolchain,
        closure: BaseOleanClosure,
        upgrade_v1: bool,
    ) -> Result<Self, ReleaseDenial> {
        ensure_err!(
            lstat_no_symlink(cache_dir, "E_OPTB_BASE_STAGE_MISSING")?.is_dir(),
            dn(
                "E_OPTB_BASE_STAGE_MISSING",
                format!("`{}` not a dir", cache_dir.display())
            )
        );
        let (expected_key, expected, mut actual) = (
            compute_base_olean_stage_cache_key(
                tc.lean_binary_sha256(),
                tc.libleanshared_sha256(),
                closure.pinned_source_closure_blake3(),
            ),
            closure
                .modules()
                .iter()
                .map(|m| format!("{m}.olean"))
                .chain([BASE_OLEAN_MANIFEST_FILE.into()])
                .collect::<BTreeSet<_>>(),
            BTreeSet::new(),
        );
        for er in fs::read_dir(cache_dir).map_err(|e| io_err(format!("read_dir: {e}")))? {
            let entry = er.map_err(|e| io_err(format!("read_dir entry: {e}")))?;
            let path = entry.path();
            let Some(name) = lstat_no_symlink(&path, "E_OPTB_BASE_STAGE_IO")?
                .file_type()
                .is_file()
                .then(|| entry.file_name().to_str().map(str::to_string))
                .flatten()
            else {
                return Err(dn(
                    "E_OPTB_BASE_STAGE_INVALID_ENTRY",
                    format!("invalid entry `{}`", path.display()),
                ));
            };
            ensure_err!(
                expected.contains(&name) && actual.len() < expected.len(),
                dn(
                    "E_OPTB_BASE_STAGE_EXTRA_FILE",
                    format!("extra file `{name}`")
                )
            );
            actual.insert(name);
        }
        stage_core::validate_enumerated_stage_entries(
            expected.len(),
            actual.len(),
            false,
            false,
            false,
        )
        .map_err(|_| {
            dn(
                "E_OPTB_BASE_STAGE_MISSING_FILE",
                "missing staged .olean or manifest",
            )
        })?;
        let mi = "E_OPTB_BASE_STAGE_MANIFEST_INVALID";
        let mbytes = read_regular_bounded(&cache_dir.join(BASE_OLEAN_MANIFEST_FILE), 1 << 20, mi)?;
        let RawBaseOleanManifest {
            schema,
            cache_key,
            lean_binary_sha256,
            libleanshared_sha256,
            base_closure_blake3,
            olean_sha256,
            olean_blake3,
            manifest_blake3,
        } = parse_strict_json_as(
            std::str::from_utf8(&mbytes).map_err(|e| dn(mi, format!("UTF-8: {e}")))?,
            mi,
            mi,
            mi,
            "base olean manifest",
            ReleaseDenial::new,
        )?;
        let ver =
            stage_core::validate_base_olean_manifest_integrity(&BaseOleanManifestAuditInput {
                is_schema_v1: schema == BASE_OLEAN_MANIFEST_SCHEMA,
                is_schema_v2: schema == BASE_OLEAN_MANIFEST_SCHEMA_V2,
                has_blake3_map: olean_blake3.is_some(),
                expected_module_count: closure.modules().len(),
                sha256_map_len: olean_sha256.len(),
                blake3_map_len: olean_blake3.as_ref().map_or(0, BTreeMap::len),
                lean_sha256_matches: lean_binary_sha256 == tc.lean_binary_sha256(),
                libleanshared_sha256_matches: libleanshared_sha256 == tc.libleanshared_sha256(),
                base_closure_matches: base_closure_blake3 == closure.pinned_source_closure_blake3(),
                cache_key_matches: cache_key == expected_key,
                manifest_blake3_matches: manifest_blake3
                    == compute_manifest_blake3(
                        &schema,
                        &cache_key,
                        &lean_binary_sha256,
                        &libleanshared_sha256,
                        &base_closure_blake3,
                        &olean_sha256,
                        olean_blake3.as_ref(),
                    ),
            })
            .map_err(|e| {
                dn(
                    match e {
                        BaseOleanStageCoreError::InvalidManifestSchema
                        | BaseOleanStageCoreError::ModuleCountMismatch => mi,
                        BaseOleanStageCoreError::ToolchainMismatch => {
                            "E_OPTB_BASE_STAGE_TOOLCHAIN_MISMATCH"
                        }
                        BaseOleanStageCoreError::ClosureMismatch => {
                            "E_OPTB_BASE_STAGE_CLOSURE_MISMATCH"
                        }
                        BaseOleanStageCoreError::CacheKeyMismatch => {
                            "E_OPTB_BASE_STAGE_KEY_MISMATCH"
                        }
                        _ => "E_OPTB_BASE_STAGE_MANIFEST_MISMATCH",
                    },
                    format!("manifest audit: {e:?}"),
                )
            })?;
        let staged_dir = cache_dir
            .parent()
            .and_then(|p| EphemeralPrivateDir::create_in(p, "base-stage").ok())
            .map_or_else(|| EphemeralPrivateDir::create("base-stage"), Ok)?;
        let results: Vec<Result<(String, BaseOleanStageMode, String), ReleaseDenial>> =
            thread::scope(|scope| {
                closure
                    .modules()
                    .iter()
                    .map(|&m| {
                        let (f, sr, br, sroot) = (
                            format!("{m}.olean"),
                            &olean_sha256,
                            &olean_blake3,
                            staged_dir.path(),
                        );
                        scope.spawn(move || {
                            let es = sr
                                .get(&f)
                                .ok_or_else(|| dn(mi, format!("missing SHA-256 `{f}`")))?;
                            let eb = br
                                .as_ref()
                                .map(|mp| {
                                    mp.get(&f)
                                        .map(String::as_str)
                                        .ok_or_else(|| dn(mi, format!("missing BLAKE3 `{f}`")))
                                })
                                .transpose()?;
                            let (mode, b3) = verify_and_stage_one_file(
                                &cache_dir.join(&f),
                                &sroot.join(&f),
                                es,
                                eb,
                            )?;
                            Ok((f, mode, b3))
                        })
                    })
                    .collect::<Vec<_>>()
                    .into_iter()
                    .map(|h| {
                        h.join()
                            .unwrap_or_else(|_| Err(io_err("base stage panicked".into())))
                    })
                    .collect()
            });
        let (mut all_hl, mut b3_map) = (true, BTreeMap::new());
        for r in results {
            let (f, mode, b3) = r?;
            all_hl &= mode == BaseOleanStageMode::ZeroCopyHardlinked;
            b3_map.insert(f, b3);
        }
        let cb3 = decode_hex_32(
            closure.pinned_source_closure_blake3(),
            "base_closure_blake3",
        )?;
        let stage_w = verify_base_stage_policy_witness(
            BASE_STAGE_DIR_MODE,
            BASE_STAGE_FILE_MODE,
            BASE_STAGE_OUT_OLEAN_IDX,
            BASE_STAGE_STAGED_BASE_IDX,
            BASE_STAGE_LEAN_PATH_ENTRIES,
            false,
            closure.modules().len(),
            cb3,
        )
        .map_err(|c| {
            dn(
                "E_OPTB_BASE_STAGE_POLICY_INVALID",
                format!("Verus option_b_base_stage_core rejected witness (code {c})"),
            )
        })?;
        set_mode_optb(staged_dir.path(), stage_w.dir_mode())?;
        if ver != BaseOleanManifestVersion::V2WithBlake3 && upgrade_v1 {
            let is_dir = |p: &Path| {
                fs::symlink_metadata(p).is_ok_and(|m| !m.file_type().is_symlink() && m.is_dir())
            };
            if let (Ok(json), Some(parent)) = (
                serde_json::to_vec_pretty(&build_v2_manifest(
                    &expected_key,
                    tc,
                    closure,
                    &olean_sha256,
                    b3_map,
                )),
                cache_dir.parent().filter(|_| is_dir(cache_dir)),
            ) {
                if let Ok(td) = EphemeralPrivateDir::create_in(parent, "manifest-upgrade") {
                    let tmp = td.path().join(BASE_OLEAN_MANIFEST_FILE);
                    if write_sealed_file(&tmp, &json).is_ok()
                        && is_dir(cache_dir)
                        && set_mode_optb(cache_dir, 0o700).is_ok()
                    {
                        let _ = fs::rename(&tmp, cache_dir.join(BASE_OLEAN_MANIFEST_FILE))
                            .map_err(|_| fs::remove_file(&tmp));
                        let _ = set_mode_optb(cache_dir, stage_w.dir_mode());
                    } else {
                        let _ = fs::remove_file(&tmp);
                    }
                }
            }
        }
        Ok(Self {
            staged_dir,
            closure,
            cache_key: expected_key,
            source: BaseOleanStageSource::CacheHit,
            stage_mode: if all_hl {
                BaseOleanStageMode::ZeroCopyHardlinked
            } else {
                BaseOleanStageMode::PrivateCopyFallback
            },
            olean_sha256,
        })
    }
    pub fn load_or_build(
        tc: &PinnedToolchain,
        proof_dir: &Path,
        closure: BaseOleanClosure,
        policy: BaseOleanCachePolicy,
    ) -> Result<Self, ReleaseDenial> {
        let (cache_key, prebuilt) = (
            compute_base_olean_stage_cache_key(
                tc.lean_binary_sha256(),
                tc.libleanshared_sha256(),
                closure.pinned_source_closure_blake3(),
            ),
            |root: &Path, key: &str| {
                let k = root.join(key);
                if fs::symlink_metadata(&k).is_ok() {
                    Some(k)
                } else if fs::symlink_metadata(root.join(BASE_OLEAN_MANIFEST_FILE)).is_ok() {
                    Some(root.to_path_buf())
                } else {
                    None
                }
            },
        );
        let publish_root = match policy {
            BaseOleanCachePolicy::ReadOnlyPrebuilt(root) => {
                return Self::load_verified_from_dir_inner(
                    &prebuilt(&root, &cache_key).unwrap_or(root),
                    tc,
                    closure,
                    false,
                )
            }
            BaseOleanCachePolicy::CustomCacheRoot(root) => root,
            BaseOleanCachePolicy::PrebuiltOrCacheRoot {
                prebuilt_root,
                cache_root,
            } => {
                if let Some(t) = prebuilt_root.and_then(|r| prebuilt(&r, &cache_key)) {
                    return Self::load_verified_from_dir_inner(&t, tc, closure, false);
                }
                cache_root
            }
        };
        let key_dir = publish_root.join(&cache_key);
        if fs::symlink_metadata(&key_dir).is_ok() {
            return Self::load_verified_from_dir_inner(&key_dir, tc, closure, true);
        }
        let canon = fs::canonicalize(proof_dir).map_err(|e| {
            dn(
                "E_OPTB_BASE_STAGE_SOURCE_MISSING",
                format!("canonicalize `{}`: {e}", proof_dir.display()),
            )
        })?;
        let in_mem: BTreeMap<_, _> = closure
            .modules()
            .iter()
            .map(|&m| {
                let f = format!("{m}.lean");
                Ok((
                    f.clone(),
                    read_regular_bounded(
                        &canon.join(&f),
                        MAX_SINGLE_OLEAN_BYTES,
                        "E_OPTB_BASE_STAGE_SOURCE_MISSING",
                    )?,
                ))
            })
            .collect::<Result<_, ReleaseDenial>>()?;
        let mut ch = blake3::Hasher::new();
        ch.update(SOURCE_CLOSURE_DOMAIN.as_bytes());
        ch.update(&[0]);
        for (f, b) in &in_mem {
            ch.update(f.as_bytes());
            ch.update(&[0]);
            ch.update(
                &u64::try_from(b.len())
                    .map_err(|_| io_err("source len ovf".into()))?
                    .to_le_bytes(),
            );
            ch.update(blake3::hash(b).as_bytes());
        }
        let act = ch.finalize().to_hex().to_string();
        ensure_err!(
            act == closure.pinned_source_closure_blake3(),
            dn(
                "E_OPTB_BASE_STAGE_SOURCE_CLOSURE_MISMATCH",
                format!(
                    "source closure `{act}` != `{}`",
                    closure.pinned_source_closure_blake3()
                )
            )
        );
        let work = EphemeralPrivateDir::create("base-build")?;
        let (src_snap, build_out) = (
            create_private_subdir(work.path(), "src_snapshot", 0o700)?,
            create_private_subdir(work.path(), "build_out", 0o700)?,
        );
        verify_base_stage_permissions(BASE_STAGE_DIR_MODE, BASE_STAGE_FILE_MODE)
            .map_err(|c| io_err(format!("Verus perms (code {c})")))?;
        for (f, b) in &in_mem {
            write_sealed_file(&src_snap.join(f), b)?;
        }
        set_mode_optb(&src_snap, BASE_STAGE_DIR_MODE)?;
        for &wave in closure.compile_waves() {
            for r in thread::scope(|scope| {
                wave.iter()
                    .map(|&m| {
                        let (sr, or, wr) = (&src_snap, &build_out, work.path());
                        scope.spawn(move || {
                            stage_core::validate_staged_lean_path_order(&[
                                LeanPathEntryKind::OutOleanDir,
                            ])
                            .map_err(|e| io_err(format!("LEAN_PATH order: {e:?}")))?;
                            verify_staged_lean_path_order(
                                BASE_STAGE_OUT_OLEAN_IDX,
                                BASE_STAGE_STAGED_BASE_IDX,
                                BASE_STAGE_LEAN_PATH_ENTRIES,
                                false,
                            )
                            .map_err(|c| io_err(format!("Verus LEAN_PATH order (code {c})")))?;
                            let mut cmd = Command::new(tc.lean_bin());
                            cmd.arg("-R")
                                .arg(sr)
                                .arg("-o")
                                .arg(or.join(format!("{m}.olean")))
                                .arg(sr.join(format!("{m}.lean")));
                            let out = run_scrubbed_tool(
                                wr,
                                &format!("s_{m}"),
                                cmd,
                                tc,
                                &[or.as_path()],
                                300_000,
                                &format!("optb base lean {m}"),
                            )?;
                            ensure_err!(
                                out.success && out.exit_code == Some(0),
                                dn(
                                    "E_OPTB_BASE_STAGE_COMPILE_FAILED",
                                    format!(
                                        "lean `{m}` failed (exit {:?}): {}\n{}",
                                        out.exit_code, out.stdout, out.stderr
                                    )
                                )
                            );
                            Ok(())
                        })
                    })
                    .collect::<Vec<_>>()
                    .into_iter()
                    .map(|h| {
                        h.join().unwrap_or_else(|_| {
                            Err(dn(
                                "E_OPTB_BASE_STAGE_COMPILE_FAILED",
                                "base compile panicked",
                            ))
                        })
                    })
                    .collect::<Vec<_>>()
            }) {
                r?;
            }
        }
        let (mut oleans, mut olean_sha256, mut olean_blake3) =
            (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
        for &m in closure.modules() {
            let f = format!("{m}.olean");
            let b = read_regular_bounded(
                &build_out.join(&f),
                MAX_SINGLE_OLEAN_BYTES,
                "E_OPTB_BASE_STAGE_COMPILE_FAILED",
            )?;
            olean_sha256.insert(f.clone(), sha256_hex(&b));
            olean_blake3.insert(f.clone(), blake3::hash(&b).to_hex().to_string());
            oleans.insert(f, b);
        }
        let seal_dir =
            |dir: &Path, manifest: Option<&RawBaseOleanManifest>| -> Result<(), ReleaseDenial> {
                for (f, b) in &oleans {
                    write_sealed_file(&dir.join(f), b)?;
                }
                if let Some(m) = manifest {
                    write_sealed_file(
                        &dir.join(BASE_OLEAN_MANIFEST_FILE),
                        &serde_json::to_vec_pretty(m)
                            .map_err(|e| io_err(format!("encode manifest: {e}")))?,
                    )?;
                }
                set_mode_optb(dir, 0o500)
            };
        fs::create_dir_all(&publish_root)
            .map_err(|e| io_err(format!("create_dir_all `{}`: {e}", publish_root.display())))?;
        set_mode_optb(&publish_root, 0o700)?;
        let (tmp_dir, mut db) = (
            publish_root.join(format!(
                ".staging-{}-{}",
                std::process::id(),
                PUBLISH_SEQ.fetch_add(1, Ordering::Relaxed)
            )),
            fs::DirBuilder::new(),
        );
        #[cfg(unix)]
        db.mode(0o700);
        db.create(&tmp_dir)
            .map_err(|e| io_err(format!("create `{}`: {e}", tmp_dir.display())))?;
        if let Err(err) = seal_dir(
            &tmp_dir,
            Some(&build_v2_manifest(
                &cache_key,
                tc,
                closure,
                &olean_sha256,
                olean_blake3,
            )),
        ) {
            safe_remove_private_tree(&tmp_dir);
            return Err(err);
        }
        if let Err(e) = fs::rename(&tmp_dir, &key_dir) {
            safe_remove_private_tree(&tmp_dir);
            ensure_err!(
                fs::symlink_metadata(&key_dir).is_ok(),
                io_err(format!("rename `{}`: {e}", key_dir.display()))
            );
        }
        let cb3 = decode_hex_32(
            closure.pinned_source_closure_blake3(),
            "base_closure_blake3",
        )?;
        let _stage_w = verify_base_stage_policy_witness(
            BASE_STAGE_DIR_MODE,
            BASE_STAGE_FILE_MODE,
            BASE_STAGE_OUT_OLEAN_IDX,
            BASE_STAGE_STAGED_BASE_IDX,
            BASE_STAGE_LEAN_PATH_ENTRIES,
            false,
            closure.modules().len(),
            cb3,
        )
        .map_err(|c| {
            dn(
                "E_OPTB_BASE_STAGE_POLICY_INVALID",
                format!("Verus option_b_base_stage_core rejected witness (code {c})"),
            )
        })?;
        let staged_dir = EphemeralPrivateDir::create("base-stage")?;
        seal_dir(staged_dir.path(), None)?;
        Ok(Self {
            staged_dir,
            closure,
            cache_key,
            source: BaseOleanStageSource::ColdBuilt,
            stage_mode: BaseOleanStageMode::PrivateCopyFallback,
            olean_sha256,
        })
    }
}
