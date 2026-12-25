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
    RRes,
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
const MAX_OL: u64 = 256 << 20;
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
const E_IO: &str = "E_OPTB_BASE_STAGE_IO";
const E_SYM: &str = "E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN";
const E_MI: &str = "E_OPTB_BASE_STAGE_MANIFEST_INVALID";
const E_CF: &str = "E_OPTB_BASE_STAGE_COMPILE_FAILED";
const E_SM: &str = "E_OPTB_BASE_STAGE_SOURCE_MISSING";
type SM = BaseOleanStageMode;
type CP = BaseOleanCachePolicy;
type Cl = BaseOleanClosure;
fn io_err(m: impl Into<String>) -> ReleaseDenial {
    dn(E_IO, m)
}
fn stage_key(tc: &PinnedToolchain, cl: Cl) -> String {
    compute_base_olean_stage_cache_key(
        tc.lean_binary_sha256(),
        tc.libleanshared_sha256(),
        cl.pinned_source_closure_blake3(),
    )
}
fn lstat_no_symlink(p: &Path, code: &'static str) -> RRes<fs::Metadata> {
    let m =
        fs::symlink_metadata(p).map_err(|e| dn(code, format!("lstat `{}`: {e}", p.display())))?;
    ensure_dn!(
        !m.file_type().is_symlink(),
        E_SYM,
        "symlink `{}`",
        p.display()
    );
    Ok(m)
}
fn write_sealed_file(p: &Path, bytes: &[u8]) -> RRes<()> {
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
fn read_regular_bounded(p: &Path, max: u64, code: &'static str) -> RRes<Vec<u8>> {
    let _ = lstat_no_symlink(p, code)?;
    let f = fs::File::open(p).map_err(|e| dn(code, format!("open `{}`: {e}", p.display())))?;
    let fm = f
        .metadata()
        .map_err(|e| dn(code, format!("fstat `{}`: {e}", p.display())))?;
    ensure_dn!(
        fm.file_type().is_file() && fm.len() <= max,
        code,
        "invalid/oversized `{}`",
        p.display()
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
) -> RRes<(SM, String)> {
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
                MAX_OL,
            )
            .map_err(|e| {
                dn(
                    if e == BaseOleanStageCoreError::SymlinkForbidden {
                        E_SYM
                    } else {
                        E_IO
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
                        .take(MAX_OL + 1),
                    &mut h
                )
                .map_err(|e| io_err(format!("read: {e}")))?
                    <= MAX_OL,
                io_err("oversized staged .olean")
            );
            let a = h.finalize().to_hex().to_string();
            chk(dst, "BLAKE3", &a, exp)?;
            return Ok((SM::ZeroCopyHardlinked, a));
        }
        let b = read_regular_bounded(dst, MAX_OL, E_IO)?;
        chk(dst, "SHA-256", &sha256_hex(&b), exp_sha)?;
        return Ok((
            SM::ZeroCopyHardlinked,
            blake3::hash(&b).to_hex().to_string(),
        ));
    }
    let bytes = read_regular_bounded(src, MAX_OL, E_IO)?;
    let act_b3 = blake3::hash(&bytes).to_hex().to_string();
    if let Some(exp) = exp_b3 {
        chk(src, "BLAKE3", &act_b3, exp)?;
    } else {
        chk(src, "SHA-256", &sha256_hex(&bytes), exp_sha)?;
    }
    write_sealed_file(dst, &bytes)?;
    Ok((SM::PrivateCopyFallback, act_b3))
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
fn write_sealed_map(dir: &Path, files: &BTreeMap<String, Vec<u8>>) -> RRes<()> {
    for (f, b) in files {
        write_sealed_file(&dir.join(f), b)?;
    }
    Ok(())
}
fn verify_stage_policy(
    closure: BaseOleanClosure,
) -> RRes<noble_pcc_elf_core::option_b_base_stage_core::VerifiedBaseStagePolicyWitness> {
    let cb3 = decode_hex_32(
        closure.pinned_source_closure_blake3(),
        "base_closure_blake3",
    )?;
    verify_base_stage_policy_witness(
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
    })
}
fn map_stage_manifest_err(e: BaseOleanStageCoreError) -> ReleaseDenial {
    use BaseOleanStageCoreError as E;
    let code = match e {
        E::InvalidManifestSchema | E::ModuleCountMismatch => E_MI,
        E::ToolchainMismatch => "E_OPTB_BASE_STAGE_TOOLCHAIN_MISMATCH",
        E::ClosureMismatch => "E_OPTB_BASE_STAGE_CLOSURE_MISMATCH",
        E::CacheKeyMismatch => "E_OPTB_BASE_STAGE_KEY_MISMATCH",
        _ => "E_OPTB_BASE_STAGE_MANIFEST_MISMATCH",
    };
    dn(code, format!("manifest audit: {e:?}"))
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
    let mut h = crate::HashBuf::new(BASE_OLEAN_MANIFEST_DIGEST_DOMAIN);
    for f in [schema, cache_key, lean_sha, liblean_sha, closure_b3] {
        h.cstr(f);
    }
    h.kv_map(olean_sha256, true);
    if let Some(b) = olean_blake3 {
        h.cstr("blake3");
        h.kv_map(b, true);
    }
    h.hex()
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
        dir: &Path,
        tc: &PinnedToolchain,
        cl: Cl,
        up_v1: bool,
    ) -> RRes<Self> {
        ensure_dn!(
            lstat_no_symlink(dir, "E_OPTB_BASE_STAGE_MISSING")?.is_dir(),
            "E_OPTB_BASE_STAGE_MISSING",
            "`{}` not a dir",
            dir.display()
        );
        let (ekey, exp, mut act) = (
            stage_key(tc, cl),
            cl.modules()
                .iter()
                .map(|m| format!("{m}.olean"))
                .chain([BASE_OLEAN_MANIFEST_FILE.into()])
                .collect::<BTreeSet<_>>(),
            BTreeSet::new(),
        );
        for er in fs::read_dir(dir).map_err(|e| io_err(format!("read_dir: {e}")))? {
            let ent = er.map_err(|e| io_err(format!("read_dir entry: {e}")))?;
            let path = ent.path();
            let Some(name) = lstat_no_symlink(&path, E_IO)?
                .file_type()
                .is_file()
                .then(|| ent.file_name().to_str().map(str::to_string))
                .flatten()
            else {
                return Err(dn(
                    "E_OPTB_BASE_STAGE_INVALID_ENTRY",
                    format!("invalid entry `{}`", path.display()),
                ));
            };
            ensure_dn!(
                exp.contains(&name) && act.len() < exp.len(),
                "E_OPTB_BASE_STAGE_EXTRA_FILE",
                "extra file `{name}`"
            );
            act.insert(name);
        }
        stage_core::validate_enumerated_stage_entries(exp.len(), act.len(), false, false, false)
            .map_err(|_| {
                dn(
                    "E_OPTB_BASE_STAGE_MISSING_FILE",
                    "missing staged .olean or manifest",
                )
            })?;
        let mb = read_regular_bounded(&dir.join(BASE_OLEAN_MANIFEST_FILE), 1 << 20, E_MI)?;
        let RawBaseOleanManifest {
            schema: sc,
            cache_key: ck,
            lean_binary_sha256: lb,
            libleanshared_sha256: ll,
            base_closure_blake3: bc,
            olean_sha256: os,
            olean_blake3: ob,
            manifest_blake3: mbl,
        } = parse_strict_json_as(
            std::str::from_utf8(&mb).map_err(|e| dn(E_MI, format!("UTF-8: {e}")))?,
            E_MI,
            E_MI,
            E_MI,
            "base olean manifest",
            ReleaseDenial::new,
        )?;
        let ver =
            stage_core::validate_base_olean_manifest_integrity(&BaseOleanManifestAuditInput {
                is_schema_v1: sc == BASE_OLEAN_MANIFEST_SCHEMA,
                is_schema_v2: sc == BASE_OLEAN_MANIFEST_SCHEMA_V2,
                has_blake3_map: ob.is_some(),
                expected_module_count: cl.modules().len(),
                sha256_map_len: os.len(),
                blake3_map_len: ob.as_ref().map_or(0, BTreeMap::len),
                lean_sha256_matches: lb == tc.lean_binary_sha256(),
                libleanshared_sha256_matches: ll == tc.libleanshared_sha256(),
                base_closure_matches: bc == cl.pinned_source_closure_blake3(),
                cache_key_matches: ck == ekey,
                manifest_blake3_matches: mbl
                    == compute_manifest_blake3(&sc, &ck, &lb, &ll, &bc, &os, ob.as_ref()),
            })
            .map_err(map_stage_manifest_err)?;
        let sd = dir
            .parent()
            .and_then(|p| EphemeralPrivateDir::create_in(p, "base-stage").ok())
            .map_or_else(|| EphemeralPrivateDir::create("base-stage"), Ok)?;
        let res: Vec<RRes<(String, SM, String)>> = thread::scope(|scope| {
            cl.modules()
                .iter()
                .map(|&m| {
                    let (f, sr, br, sroot) = (format!("{m}.olean"), &os, &ob, sd.path());
                    scope.spawn(move || {
                        let es = sr
                            .get(&f)
                            .ok_or_else(|| dn(E_MI, format!("missing SHA-256 `{f}`")))?;
                        let eb = br
                            .as_ref()
                            .map(|mp| {
                                mp.get(&f)
                                    .map(String::as_str)
                                    .ok_or_else(|| dn(E_MI, format!("missing BLAKE3 `{f}`")))
                            })
                            .transpose()?;
                        let (mode, b3) =
                            verify_and_stage_one_file(&dir.join(&f), &sroot.join(&f), es, eb)?;
                        Ok((f, mode, b3))
                    })
                })
                .collect::<Vec<_>>()
                .into_iter()
                .map(|h| {
                    h.join()
                        .unwrap_or_else(|_| Err(io_err("base stage panicked")))
                })
                .collect()
        });
        let (mut hl, mut b3m) = (true, BTreeMap::new());
        for r in res {
            let (f, mode, b3) = r?;
            hl &= mode == SM::ZeroCopyHardlinked;
            b3m.insert(f, b3);
        }
        let sw = verify_stage_policy(cl)?;
        set_mode_optb(sd.path(), sw.dir_mode())?;
        if ver != BaseOleanManifestVersion::V2WithBlake3 && up_v1 {
            let is_dir = |p: &Path| {
                fs::symlink_metadata(p).is_ok_and(|m| !m.file_type().is_symlink() && m.is_dir())
            };
            if let (Ok(json), Some(parent)) = (
                serde_json::to_vec_pretty(&build_v2_manifest(&ekey, tc, cl, &os, b3m)),
                dir.parent().filter(|_| is_dir(dir)),
            ) {
                if let Ok(td) = EphemeralPrivateDir::create_in(parent, "manifest-upgrade") {
                    let tmp = td.path().join(BASE_OLEAN_MANIFEST_FILE);
                    if write_sealed_file(&tmp, &json).is_ok()
                        && is_dir(dir)
                        && set_mode_optb(dir, 0o700).is_ok()
                    {
                        let _ = fs::rename(&tmp, dir.join(BASE_OLEAN_MANIFEST_FILE))
                            .map_err(|_| fs::remove_file(&tmp));
                        let _ = set_mode_optb(dir, sw.dir_mode());
                    } else {
                        let _ = fs::remove_file(&tmp);
                    }
                }
            }
        }
        Ok(Self {
            staged_dir: sd,
            closure: cl,
            cache_key: ekey,
            source: BaseOleanStageSource::CacheHit,
            stage_mode: if hl {
                SM::ZeroCopyHardlinked
            } else {
                SM::PrivateCopyFallback
            },
            olean_sha256: os,
        })
    }
    pub fn load_or_build(tc: &PinnedToolchain, pdir: &Path, cl: Cl, pol: CP) -> RRes<Self> {
        let (key, prebuilt) = (stage_key(tc, cl), |root: &Path, k: &str| {
            let kp = root.join(k);
            if fs::symlink_metadata(&kp).is_ok() {
                Some(kp)
            } else if fs::symlink_metadata(root.join(BASE_OLEAN_MANIFEST_FILE)).is_ok() {
                Some(root.to_path_buf())
            } else {
                None
            }
        });
        let proot = match pol {
            CP::ReadOnlyPrebuilt(r) => {
                return Self::load_verified_from_dir_inner(
                    &prebuilt(&r, &key).unwrap_or(r),
                    tc,
                    cl,
                    false,
                );
            }
            CP::PrebuiltOrCacheRoot {
                prebuilt_root: Some(r),
                cache_root,
            } => match prebuilt(&r, &key) {
                Some(t) => return Self::load_verified_from_dir_inner(&t, tc, cl, false),
                None => cache_root,
            },
            CP::PrebuiltOrCacheRoot {
                prebuilt_root: None,
                cache_root,
            }
            | CP::CustomCacheRoot(cache_root) => cache_root,
        };
        let kdir = proot.join(&key);
        if fs::symlink_metadata(&kdir).is_ok() {
            return Self::load_verified_from_dir_inner(&kdir, tc, cl, true);
        }
        let canon = fs::canonicalize(pdir)
            .map_err(|e| dn(E_SM, format!("canonicalize `{}`: {e}", pdir.display())))?;
        let in_mem: BTreeMap<_, _> = cl
            .modules()
            .iter()
            .map(|&m| {
                let f = format!("{m}.lean");
                Ok((
                    f.clone(),
                    read_regular_bounded(&canon.join(&f), MAX_OL, E_SM)?,
                ))
            })
            .collect::<RRes<_>>()?;
        let mut ch = crate::HashBuf::new(SOURCE_CLOSURE_DOMAIN);
        for (f, b) in &in_mem {
            ch.cstr(f);
            ch.u64(u64::try_from(b.len()).map_err(|_| io_err("source len ovf"))?);
            ch.raw(blake3::hash(b).as_bytes());
        }
        let act = ch.hex();
        ensure_dn!(
            act == cl.pinned_source_closure_blake3(),
            "E_OPTB_BASE_STAGE_SOURCE_CLOSURE_MISMATCH",
            "source closure `{act}` != `{}`",
            cl.pinned_source_closure_blake3()
        );
        let work = EphemeralPrivateDir::create("base-build")?;
        let (src_s, out_d) = (
            create_private_subdir(work.path(), "src_snapshot", 0o700)?,
            create_private_subdir(work.path(), "build_out", 0o700)?,
        );
        verify_base_stage_permissions(BASE_STAGE_DIR_MODE, BASE_STAGE_FILE_MODE)
            .map_err(|c| io_err(format!("Verus perms (code {c})")))?;
        write_sealed_map(&src_s, &in_mem)?;
        set_mode_optb(&src_s, BASE_STAGE_DIR_MODE)?;
        for &wave in cl.compile_waves() {
            for r in thread::scope(|scope| {
                wave.iter()
                    .map(|&m| {
                        let (sr, or, wr) = (&src_s, &out_d, work.path());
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
                            ensure_dn!(
                                out.success && out.exit_code == Some(0),
                                E_CF,
                                "lean `{m}` failed (exit {:?}): {}\n{}",
                                out.exit_code,
                                out.stdout,
                                out.stderr
                            );
                            Ok(())
                        })
                    })
                    .collect::<Vec<_>>()
                    .into_iter()
                    .map(|h| {
                        h.join()
                            .unwrap_or_else(|_| Err(dn(E_CF, "base compile panicked")))
                    })
                    .collect::<Vec<_>>()
            }) {
                r?;
            }
        }
        let (mut ol, mut osha, mut ob3) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
        for &m in cl.modules() {
            let f = format!("{m}.olean");
            let b = read_regular_bounded(&out_d.join(&f), MAX_OL, E_CF)?;
            osha.insert(f.clone(), sha256_hex(&b));
            ob3.insert(f.clone(), blake3::hash(&b).to_hex().to_string());
            ol.insert(f, b);
        }
        let seal_dir = |dir: &Path, manifest: Option<&RawBaseOleanManifest>| -> RRes<()> {
            write_sealed_map(dir, &ol)?;
            if let Some(m) = manifest {
                write_sealed_file(
                    &dir.join(BASE_OLEAN_MANIFEST_FILE),
                    &serde_json::to_vec_pretty(m)
                        .map_err(|e| io_err(format!("encode manifest: {e}")))?,
                )?;
            }
            set_mode_optb(dir, 0o500)
        };
        fs::create_dir_all(&proot)
            .map_err(|e| io_err(format!("create_dir_all `{}`: {e}", proot.display())))?;
        set_mode_optb(&proot, 0o700)?;
        let (tmp, mut db) = (
            proot.join(format!(
                ".staging-{}-{}",
                std::process::id(),
                PUBLISH_SEQ.fetch_add(1, Ordering::Relaxed)
            )),
            fs::DirBuilder::new(),
        );
        #[cfg(unix)]
        db.mode(0o700);
        db.create(&tmp)
            .map_err(|e| io_err(format!("create `{}`: {e}", tmp.display())))?;
        if let Err(err) = seal_dir(&tmp, Some(&build_v2_manifest(&key, tc, cl, &osha, ob3))) {
            safe_remove_private_tree(&tmp);
            return Err(err);
        }
        if let Err(e) = fs::rename(&tmp, &kdir) {
            safe_remove_private_tree(&tmp);
            ensure_err!(
                fs::symlink_metadata(&kdir).is_ok(),
                io_err(format!("rename `{}`: {e}", kdir.display()))
            );
        }
        let _sw = verify_stage_policy(cl)?;
        let sd = EphemeralPrivateDir::create("base-stage")?;
        seal_dir(sd.path(), None)?;
        Ok(Self {
            staged_dir: sd,
            closure: cl,
            cache_key: key,
            source: BaseOleanStageSource::ColdBuilt,
            stage_mode: SM::PrivateCopyFallback,
            olean_sha256: osha,
        })
    }
}
