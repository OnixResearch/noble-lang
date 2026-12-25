use super::{
    check::decode_hex_32,
    custody::*,
    dn,
    option_b_sandbox::{
        create_private_subdir as mk_sub, safe_remove_private_tree as rm_tree,
        set_mode_optb as chmod, EphemeralPrivateDir,
    },
    runner::run_scrubbed_tool,
    RRes,
};
use crate::{pcc_elf::sha256_hex, strict_json::parse_strict_json_as};
use noble_pcc_elf_core::{
    option_b_base_stage_core::*,
    tcb_parsers::base_olean_stage_core::{self as sc, *},
};
type Tc = PinnedToolchain;
type Den = ReleaseDenial;
type AuditIn = BaseOleanManifestAuditInput;
type MVer = BaseOleanManifestVersion;
type CErr = BaseOleanStageCoreError;
type Lpk = LeanPathEntryKind;
use serde::{Deserialize, Serialize};
#[cfg(unix)]
use std::os::unix::fs::{MetadataExt as _, OpenOptionsExt as _, PermissionsExt as _};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::{Debug, Display},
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

const MF: &str = BASE_OLEAN_MANIFEST_FILE;
const DM: u32 = BASE_STAGE_DIR_MODE;
const FM: u32 = BASE_STAGE_FILE_MODE;
const OI: usize = BASE_STAGE_OUT_OLEAN_IDX;
const BI: usize = BASE_STAGE_STAGED_BASE_IDX;
const LN: usize = BASE_STAGE_LEAN_PATH_ENTRIES;
const MAX_OL: u64 = 256 << 20;
static PUB_SEQ: AtomicU64 = AtomicU64::new(1);
const BD_MODS: [&str; 1] = ["NobleBaseDefs"];
const BD_WAVES: [&[&str]; 1] = [&BD_MODS];
const MODS: [&str; 11] = [
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64CksumSem",
    "X86_64MemEqSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64StoreWorldSem",
    "NobleRfc8439Sem",
];
const fn sl(a: usize, b: usize) -> &'static [&'static str] {
    MODS.split_at(b).0.split_at(a).1
}
const WAVES: [&[&str]; 8] = [
    sl(0, 1),
    sl(1, 2),
    sl(2, 3),
    sl(3, 6),
    sl(6, 8),
    sl(8, 9),
    sl(9, 10),
    sl(10, 11),
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseOleanClosure {
    StoreWorld,
    StoreWorldRfc8439,
    NobleBaseDefs,
}
impl Cl {
    pub const fn modules(self) -> &'static [&'static str] {
        [sl(0, 10), &MODS, &BD_MODS][self as usize]
    }
    pub const fn compile_waves(self) -> &'static [&'static [&'static str]] {
        [WAVES.split_at(7).0, &WAVES, &BD_WAVES][self as usize]
    }
    pub const fn pinned_source_closure_blake3(self) -> &'static str {
        [
            PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD,
            PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439,
            PINNED_RELEASE_SOURCE_CLOSURE_NOBLE_BASE_DEFS,
        ][self as usize]
    }
    const fn pcb(self) -> &'static str {
        self.pinned_source_closure_blake3()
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
struct RawM {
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
type SMap = BTreeMap<String, String>;
impl RawM {
    fn digest(&self) -> String {
        let Self {
            schema: s,
            cache_key: k,
            lean_binary_sha256: lb,
            libleanshared_sha256: ll,
            base_closure_blake3: bc,
            olean_sha256: os,
            olean_blake3: ob,
            manifest_blake3: _,
        } = self;
        let mut h = crate::HashBuf::new(BASE_OLEAN_MANIFEST_DIGEST_DOMAIN);
        for f in [s, k, lb, ll, bc] {
            h.cstr(f);
        }
        h.kv_map(os, true);
        if let Some(b) = ob {
            h.cstr("blake3");
            h.kv_map(b, true);
        }
        h.hex()
    }
    fn v2(k: &str, tc: &Tc, cl: Cl, sha: &SMap, b3: SMap) -> Self {
        let (lb, ll) = tc_shas(tc);
        let mut m = Self {
            schema: BASE_OLEAN_MANIFEST_SCHEMA_V2.into(),
            cache_key: k.into(),
            lean_binary_sha256: lb.into(),
            libleanshared_sha256: ll.into(),
            base_closure_blake3: cl.pcb().into(),
            olean_sha256: sha.clone(),
            olean_blake3: Some(b3),
            manifest_blake3: String::new(),
        };
        m.manifest_blake3 = m.digest();
        m
    }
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
type Eph = EphemeralPrivateDir;
type Vbos = VerifiedBaseOleanStage;

const E_IO: &str = "E_OPTB_BASE_STAGE_IO";
const E_SYM: &str = "E_OPTB_BASE_STAGE_SYMLINK_FORBIDDEN";
const E_MI: &str = "E_OPTB_BASE_STAGE_MANIFEST_INVALID";
const E_CF: &str = "E_OPTB_BASE_STAGE_COMPILE_FAILED";
const E_SM: &str = "E_OPTB_BASE_STAGE_SOURCE_MISSING";
const E_MS: &str = "E_OPTB_BASE_STAGE_MISSING";
type SM = BaseOleanStageMode;
type CP = BaseOleanCachePolicy;
type Cl = BaseOleanClosure;
type Src = BaseOleanStageSource;

fn io_e(m: impl Into<String>) -> Den {
    dn(E_IO, m)
}
fn dbg_io(e: impl Debug) -> Den {
    io_e(format!("{e:?}"))
}
fn pe(c: &'static str, p: &Path, m: impl Display) -> Den {
    dn(c, format!("`{}`: {m}", p.display()))
}
fn per<T, E: Display>(r: Result<T, E>, c: &'static str, p: &Path) -> RRes<T> {
    r.map_err(|e| pe(c, p, e))
}
fn exists(p: &Path) -> bool {
    fs::symlink_metadata(p).is_ok()
}
fn b3_hex(b: &[u8]) -> String {
    blake3::hash(b).to_hex().to_string()
}
fn ol_name(m: &str) -> String {
    format!("{m}.olean")
}
fn tc_shas(tc: &Tc) -> (&str, &str) {
    (tc.lean_binary_sha256(), tc.libleanshared_sha256())
}
fn stage_key(tc: &Tc, cl: Cl) -> String {
    let (a, b) = tc_shas(tc);
    compute_base_olean_stage_cache_key(a, b, cl.pcb())
}
fn par_map<T: Sync, U: Send>(
    xs: &[T],
    code: &'static str,
    f: impl Fn(&T) -> RRes<U> + Sync,
) -> RRes<Vec<U>> {
    thread::scope(|s| {
        let hs: Vec<_> = xs.iter().map(|x| s.spawn(|| f(x))).collect();
        hs.into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err(dn(code, "panicked"))))
            .collect()
    })
}
fn lstat(p: &Path, code: &'static str) -> RRes<fs::Metadata> {
    let m = per(fs::symlink_metadata(p), code, p)?;
    ensure_dn!(!m.file_type().is_symlink(), E_SYM, "symlink");
    Ok(m)
}
fn write_ro(p: &Path, bytes: &[u8]) -> RRes<()> {
    let mut o = fs::OpenOptions::new();
    o.write(true).create_new(true);
    #[cfg(unix)]
    o.mode(0o600);
    let mut f = per(o.open(p), E_IO, p)?;
    if let Err(e) = f.write_all(bytes) {
        let _ = fs::remove_file(p);
        return Err(pe(E_IO, p, e));
    }
    #[cfg(unix)]
    return per(
        f.set_permissions(fs::Permissions::from_mode(0o400)),
        E_IO,
        p,
    );
    #[cfg(not(unix))]
    chmod(p, 0o400)
}
fn read_reg(p: &Path, max: u64, code: &'static str) -> RRes<Vec<u8>> {
    lstat(p, code)?;
    let f = per(fs::File::open(p), code, p)?;
    let fm = per(f.metadata(), code, p)?;
    ensure_dn!(fm.file_type().is_file() && fm.len() <= max, code, "bad");
    let mut buf = Vec::with_capacity(usize::try_from(fm.len()).unwrap_or(0));
    per(f.take(max + 1).read_to_end(&mut buf), code, p)?;
    (buf.len() as u64 <= max)
        .then_some(buf)
        .ok_or_else(|| pe(code, p, "oversized"))
}
fn audit_meta(p: &Path) -> RRes<bool> {
    let m = per(fs::symlink_metadata(p), E_IO, p)?;
    #[cfg(unix)]
    let mb = m.mode();
    #[cfg(not(unix))]
    let mb = 0u32;
    let ft = m.file_type();
    sc::audit_stage_file_metadata(ft.is_symlink(), ft.is_file(), mb, m.len(), MAX_OL).map_err(|e| {
        pe(
            if e == CErr::SymlinkForbidden {
                E_SYM
            } else {
                E_IO
            },
            p,
            format!("{e:?}"),
        )
    })
}
fn chk_dig(p: &Path, act: &str, exp: &str) -> RRes<()> {
    ensure_dn!(
        act == exp,
        "E_OPTB_BASE_STAGE_OLEAN_TAMPERED",
        "{}",
        p.display()
    );
    Ok(())
}
fn stage_one(src: &Path, dst: &Path, exp_sha: &str, exp_b3: Option<&str>) -> RRes<(SM, String)> {
    let chk_b = |p: &Path, b: &[u8]| -> RRes<String> {
        let b3 = b3_hex(b);
        match exp_b3 {
            Some(e) => chk_dig(p, &b3, e)?,
            None => chk_dig(p, &sha256_hex(b), exp_sha)?,
        }
        Ok(b3)
    };
    if audit_meta(src)? && fs::hard_link(src, dst).is_ok() {
        ensure_err!(audit_meta(dst).unwrap_or(false), pe(E_IO, dst, "audit"));
        let b3 = if let Some(exp) = exp_b3 {
            let mut h = blake3::Hasher::new();
            let n = per(
                std::io::copy(
                    &mut per(fs::File::open(dst), E_IO, dst)?.take(MAX_OL + 1),
                    &mut h,
                ),
                E_IO,
                dst,
            )?;
            ensure_err!(n <= MAX_OL, pe(E_IO, dst, "oversized"));
            let a = h.finalize().to_hex().to_string();
            chk_dig(dst, &a, exp)?;
            a
        } else {
            chk_b(dst, &read_reg(dst, MAX_OL, E_IO)?)?
        };
        return Ok((SM::ZeroCopyHardlinked, b3));
    }
    let b = read_reg(src, MAX_OL, E_IO)?;
    let b3 = chk_b(src, &b)?;
    write_ro(dst, &b)?;
    Ok((SM::PrivateCopyFallback, b3))
}
pub fn compute_base_olean_stage_cache_key(
    lean_sha: &str,
    liblean_sha: &str,
    closure_b3: &str,
) -> String {
    blake3::Hash::from_bytes(sc::compute_base_olean_stage_cache_key_nostd(
        lean_sha.as_bytes(),
        liblean_sha.as_bytes(),
        closure_b3.as_bytes(),
    ))
    .to_hex()
    .to_string()
}
fn write_ro_map(dir: &Path, files: &BTreeMap<String, Vec<u8>>) -> RRes<()> {
    for (f, b) in files {
        write_ro(&dir.join(f), b)?;
    }
    Ok(())
}
fn verify_policy(cl: Cl) -> RRes<VerifiedBaseStagePolicyWitness> {
    verify_base_stage_policy_witness(
        DM,
        FM,
        OI,
        BI,
        LN,
        false,
        cl.modules().len(),
        decode_hex_32(cl.pcb(), "base_closure_blake3")?,
    )
    .map_err(|c| dn("E_OPTB_BASE_STAGE_POLICY_INVALID", format!("{c}")))
}
fn map_manifest_err(e: CErr) -> Den {
    dn(
        match e {
            CErr::InvalidManifestSchema | CErr::ModuleCountMismatch => E_MI,
            CErr::ToolchainMismatch => "E_OPTB_BASE_STAGE_TOOLCHAIN_MISMATCH",
            CErr::ClosureMismatch => "E_OPTB_BASE_STAGE_CLOSURE_MISMATCH",
            CErr::CacheKeyMismatch => "E_OPTB_BASE_STAGE_KEY_MISMATCH",
            _ => "E_OPTB_BASE_STAGE_MANIFEST_MISMATCH",
        },
        format!("{e:?}"),
    )
}
fn upgrade_v1(dir: &Path, m: &RawM, dm: u32) -> Option<()> {
    let is_d = || lstat(dir, E_IO).is_ok_and(|x| x.is_dir());
    let json = serde_json::to_vec_pretty(m).ok()?;
    let td = Eph::create_in(dir.parent().filter(|_| is_d())?, "manifest-upgrade").ok()?;
    let tmp = td.path().join(MF);
    if write_ro(&tmp, &json).is_ok() && is_d() && chmod(dir, 0o700).is_ok() {
        let _ = fs::rename(&tmp, dir.join(MF)).map_err(|_| fs::remove_file(&tmp));
        let _ = chmod(dir, dm);
    } else {
        let _ = fs::remove_file(&tmp);
    }
    Some(())
}

impl Vbos {
    pub fn path(&self) -> &Path {
        self.staged_dir.path()
    }
    getters!(
        copy closure: Cl;
        str cache_key: &str;
        copy source: Src;
        copy stage_mode: SM;
        ref olean_sha256: SMap;
    );
    fn load_dir(dir: &Path, tc: &Tc, cl: Cl, up_v1: bool) -> RRes<Self> {
        ensure_dn!(lstat(dir, E_MS)?.is_dir(), E_MS, "dir");
        let (mods, ekey, mut act, (lb, ll)) = (
            cl.modules(),
            stage_key(tc, cl),
            BTreeSet::new(),
            tc_shas(tc),
        );
        let exp: BTreeSet<_> = mods.iter().map(|m| ol_name(m)).chain([MF.into()]).collect();
        for er in per(fs::read_dir(dir), E_IO, dir)? {
            let ent = per(er, E_IO, dir)?;
            let p = ent.path();
            let nm = lstat(&p, E_IO)?
                .file_type()
                .is_file()
                .then(|| ent.file_name().to_str().map(str::to_string))
                .flatten()
                .ok_or_else(|| pe("E_OPTB_BASE_STAGE_INVALID_ENTRY", &p, "entry"))?;
            ensure_dn!(
                exp.contains(&nm) && act.len() < exp.len(),
                "E_OPTB_BASE_STAGE_EXTRA_FILE",
                "{nm}"
            );
            act.insert(nm);
        }
        sc::validate_enumerated_stage_entries(exp.len(), act.len(), false, false, false)
            .map_err(|_| dn("E_OPTB_BASE_STAGE_MISSING_FILE", "missing"))?;
        let mb = read_reg(&dir.join(MF), 1 << 20, E_MI)?;
        let raw: RawM = parse_strict_json_as(
            std::str::from_utf8(&mb).map_err(|e| dn(E_MI, format!("{e}")))?,
            E_MI,
            E_MI,
            E_MI,
            "manifest",
            Den::new,
        )?;
        let ver = sc::validate_base_olean_manifest_integrity(&AuditIn {
            is_schema_v1: raw.schema == BASE_OLEAN_MANIFEST_SCHEMA,
            is_schema_v2: raw.schema == BASE_OLEAN_MANIFEST_SCHEMA_V2,
            has_blake3_map: raw.olean_blake3.is_some(),
            expected_module_count: mods.len(),
            sha256_map_len: raw.olean_sha256.len(),
            blake3_map_len: raw.olean_blake3.as_ref().map_or(0, BTreeMap::len),
            lean_sha256_matches: raw.lean_binary_sha256 == lb,
            libleanshared_sha256_matches: raw.libleanshared_sha256 == ll,
            base_closure_matches: raw.base_closure_blake3 == cl.pcb(),
            cache_key_matches: raw.cache_key == ekey,
            manifest_blake3_matches: raw.manifest_blake3 == raw.digest(),
        })
        .map_err(map_manifest_err)?;
        let sd = dir
            .parent()
            .and_then(|p| Eph::create_in(p, "base-stage").ok())
            .map_or_else(|| Eph::create("base-stage"), Ok)?;
        let (os, ob) = (raw.olean_sha256, raw.olean_blake3);
        let (mut hl, mut b3m) = (true, BTreeMap::new());
        for (f, h, b3) in par_map(mods, E_IO, |&m| {
            let f = ol_name(m);
            let es = os.get(&f).ok_or_else(|| dn(E_MI, &f))?;
            let eb = ob
                .as_ref()
                .map(|mp| mp.get(&f).map(String::as_str).ok_or_else(|| dn(E_MI, &f)))
                .transpose()?;
            let (mode, b3) = stage_one(&dir.join(&f), &sd.path().join(&f), es, eb)?;
            Ok((f, mode == SM::ZeroCopyHardlinked, b3))
        })? {
            hl &= h;
            b3m.insert(f, b3);
        }
        let dm = verify_policy(cl)?.dir_mode();
        chmod(sd.path(), dm)?;
        if ver != MVer::V2WithBlake3 && up_v1 {
            let _ = upgrade_v1(dir, &RawM::v2(&ekey, tc, cl, &os, b3m), dm);
        }
        Ok(Self {
            staged_dir: sd,
            closure: cl,
            cache_key: ekey,
            source: Src::CacheHit,
            stage_mode: if hl {
                SM::ZeroCopyHardlinked
            } else {
                SM::PrivateCopyFallback
            },
            olean_sha256: os,
        })
    }
    pub fn load_or_build(tc: &Tc, pdir: &Path, cl: Cl, pol: CP) -> RRes<Self> {
        let (mods, key) = (cl.modules(), stage_key(tc, cl));
        let pre = |r: &Path| {
            let kp = r.join(&key);
            exists(&kp)
                .then_some(kp)
                .or_else(|| exists(&r.join(MF)).then(|| r.to_path_buf()))
        };
        let proot = match pol {
            CP::ReadOnlyPrebuilt(r) => return Self::load_dir(&pre(&r).unwrap_or(r), tc, cl, false),
            CP::PrebuiltOrCacheRoot {
                prebuilt_root: r,
                cache_root,
            } => {
                if let Some(t) = r.as_deref().and_then(pre) {
                    return Self::load_dir(&t, tc, cl, false);
                }
                cache_root
            }
            CP::CustomCacheRoot(c) => c,
        };
        let kdir = proot.join(&key);
        if exists(&kdir) {
            return Self::load_dir(&kdir, tc, cl, true);
        }
        let (canon, ln) = (per(fs::canonicalize(pdir), E_SM, pdir)?, |m| {
            format!("{m}.lean")
        });
        let in_mem: BTreeMap<_, _> = mods
            .iter()
            .map(|&m| {
                let f = ln(m);
                Ok((f.clone(), read_reg(&canon.join(&f), MAX_OL, E_SM)?))
            })
            .collect::<RRes<_>>()?;
        let mut ch = crate::HashBuf::new(SOURCE_CLOSURE_DOMAIN);
        for (f, b) in &in_mem {
            ch.cstr(f);
            ch.u64(b.len() as u64);
            ch.raw(blake3::hash(b).as_bytes());
        }
        ensure_dn!(
            ch.hex() == cl.pcb(),
            "E_OPTB_BASE_STAGE_SOURCE_CLOSURE_MISMATCH",
            "closure"
        );
        let work = Eph::create("base-build")?;
        let (src_s, out_d) = (
            mk_sub(work.path(), "src_snapshot", 0o700)?,
            mk_sub(work.path(), "build_out", 0o700)?,
        );
        verify_base_stage_permissions(DM, FM).map_err(dbg_io)?;
        sc::validate_staged_lean_path_order(&[Lpk::OutOleanDir]).map_err(dbg_io)?;
        verify_staged_lean_path_order(OI, BI, LN, false).map_err(dbg_io)?;
        write_ro_map(&src_s, &in_mem)?;
        chmod(&src_s, DM)?;
        for &wave in cl.compile_waves() {
            par_map(wave, E_CF, |&m| {
                let mut cmd = Command::new(tc.lean_bin());
                cmd.arg("-R")
                    .arg(&src_s)
                    .arg("-o")
                    .arg(out_d.join(ol_name(m)))
                    .arg(src_s.join(ln(m)));
                let out = run_scrubbed_tool(
                    work.path(),
                    &format!("s_{m}"),
                    cmd,
                    tc,
                    &[out_d.as_path()],
                    300_000,
                    m,
                )?;
                ensure_dn!(
                    out.success && out.exit_code == Some(0),
                    E_CF,
                    "`{m}` ({:?}): {}\n{}",
                    out.exit_code,
                    out.stdout,
                    out.stderr
                );
                Ok(())
            })?;
        }
        let (mut ol, mut osha, mut ob3) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
        for &m in mods {
            let f = ol_name(m);
            let b = read_reg(&out_d.join(&f), MAX_OL, E_CF)?;
            osha.insert(f.clone(), sha256_hex(&b));
            ob3.insert(f.clone(), b3_hex(&b));
            ol.insert(f, b);
        }
        let dm = verify_policy(cl)?.dir_mode();
        let seal = |dir: &Path, manifest: Option<&RawM>| -> RRes<()> {
            write_ro_map(dir, &ol)?;
            if let Some(m) = manifest {
                write_ro(
                    &dir.join(MF),
                    &serde_json::to_vec_pretty(m).map_err(|e| io_e(e.to_string()))?,
                )?;
            }
            chmod(dir, dm)
        };
        per(fs::create_dir_all(&proot), E_IO, &proot)?;
        chmod(&proot, 0o700)?;
        let tmp = mk_sub(
            &proot,
            &format!(
                ".staging-{}-{}",
                std::process::id(),
                PUB_SEQ.fetch_add(1, Ordering::Relaxed)
            ),
            0o700,
        )
        .map_err(|e| io_e(e.message))?;
        if let Err(err) = seal(&tmp, Some(&RawM::v2(&key, tc, cl, &osha, ob3))) {
            rm_tree(&tmp);
            return Err(err);
        }
        if let Err(e) = fs::rename(&tmp, &kdir) {
            rm_tree(&tmp);
            ensure_err!(exists(&kdir), pe(E_IO, &kdir, e));
        }
        let sd = Eph::create("base-stage")?;
        seal(sd.path(), None)?;
        Ok(Self {
            staged_dir: sd,
            closure: cl,
            cache_key: key,
            source: Src::ColdBuilt,
            stage_mode: SM::PrivateCopyFallback,
            olean_sha256: osha,
        })
    }
}
