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
    tcb_parsers::base_olean_stage_core::{
        self as sc, BaseOleanManifestAuditInput as AuditIn, BaseOleanManifestVersion as MVer,
        BaseOleanStageCoreError as CErr, LeanPathEntryKind as Lpk,
    },
};
use serde::{Deserialize, Serialize};
#[cfg(unix)]
use std::os::unix::fs::{MetadataExt as _, OpenOptionsExt as _, PermissionsExt as _};
use std::{
    collections::{BTreeMap as Bm, BTreeSet},
    fmt::{Debug, Display},
    fs,
    io::{Read as _, Write as _},
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    thread,
};
type O<T> = Option<T>;
type V<T> = Vec<T>;
ta!(
    S = String, SS = &'static str, SMap = Bm<S, S>, Tc = PinnedToolchain, Den = ReleaseDenial,
    Eph = EphemeralPrivateDir, Vbos = VerifiedBaseOleanStage, SM = BaseOleanStageMode,
    CP = BaseOleanCachePolicy, Cl = BaseOleanClosure, Src = BaseOleanStageSource
);
cs!(pub
    BASE_OLEAN_STAGE_KEY_DOMAIN = "noble-optb-base-olean-stage/v1",
    BASE_OLEAN_MANIFEST_DIGEST_DOMAIN = "noble-optb-base-olean-manifest/v1",
    BASE_OLEAN_MANIFEST_SCHEMA = "noble-optb-base-olean-stage-manifest/v1",
    BASE_OLEAN_MANIFEST_SCHEMA_V2 = "noble-optb-base-olean-stage-manifest/v2",
    BASE_OLEAN_MANIFEST_FILE = "base-oleans-manifest.json",
    ENV_NOBLE_PCC_BASE_OLEANS_DIR = "NOBLE_PCC_BASE_OLEANS_DIR",
    PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439 =
        "36f1a7d56d035dcf0e936ed7d1f833b848c0907ca4798482883bb31f1c8949c6",
    PINNED_RELEASE_SOURCE_CLOSURE_NOBLE_BASE_DEFS =
        "778434c4bb56558fb3bdb7d8e6be140f3143f198fbf289477b71f9cfe184b952"
);
macro_rules! oe {
    ($s:literal) => {
        concat!("E_OPTB_BASE_STAGE_", $s)
    };
}
const DM: u32 = BASE_STAGE_DIR_MODE;
const FM: u32 = BASE_STAGE_FILE_MODE;
const OI: usize = BASE_STAGE_OUT_OLEAN_IDX;
const BI: usize = BASE_STAGE_STAGED_BASE_IDX;
const LN: usize = BASE_STAGE_LEAN_PATH_ENTRIES;
const MAX_OL: u64 = 256 << 20;
cs!(
    MF = BASE_OLEAN_MANIFEST_FILE,
    E_IO = oe!("IO"),
    E_SYM = oe!("SYMLINK_FORBIDDEN"),
    E_MI = oe!("MANIFEST_INVALID"),
    E_CF = oe!("COMPILE_FAILED"),
    E_SM = oe!("SOURCE_MISSING"),
    E_MS = oe!("MISSING")
);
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
    pub const fn pinned_source_closure_blake3(self) -> SS {
        [
            PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD,
            PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439,
            PINNED_RELEASE_SOURCE_CLOSURE_NOBLE_BASE_DEFS,
        ][self as usize]
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BaseOleanCachePolicy {
    PrebuiltOrCacheRoot {
        prebuilt_root: O<PathBuf>,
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
    schema: S,
    cache_key: S,
    lean_binary_sha256: S,
    libleanshared_sha256: S,
    base_closure_blake3: S,
    olean_sha256: SMap,
    #[serde(skip_serializing_if = "Option::is_none")]
    olean_blake3: O<SMap>,
    manifest_blake3: S,
}
impl RawM {
    fn digest(&self) -> S {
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
        let mut m = Self {
            schema: BASE_OLEAN_MANIFEST_SCHEMA_V2.into(),
            cache_key: k.into(),
            lean_binary_sha256: tc.lean_binary_sha256().into(),
            libleanshared_sha256: tc.libleanshared_sha256().into(),
            base_closure_blake3: cl.pinned_source_closure_blake3().into(),
            olean_sha256: sha.clone(),
            olean_blake3: Some(b3),
            manifest_blake3: S::new(),
        };
        m.manifest_blake3 = m.digest();
        m
    }
}
#[derive(Debug)]
#[doc = "```compile_fail,E0451\nuse std::collections::BTreeMap; use noble_pcc::release::{BaseOleanClosure, BaseOleanStageMode, BaseOleanStageSource, VerifiedBaseOleanStage}; fn forge() -> VerifiedBaseOleanStage { VerifiedBaseOleanStage { staged_dir: todo!(), c: BaseOleanClosure::StoreWorld, k: String::new(), s: BaseOleanStageSource::CacheHit, m: BaseOleanStageMode::ZeroCopyHardlinked, h: BTreeMap::new() } }\n```"]
pub struct VerifiedBaseOleanStage {
    staged_dir: EphemeralPrivateDir,
    c: Cl,
    k: S,
    s: Src,
    m: SM,
    h: SMap,
}
fn dbg_io(e: impl Debug) -> Den {
    dn(E_IO, format!("{e:?}"))
}
fn pe(c: SS, p: &Path, m: impl Display) -> Den {
    dn(c, format!("`{}`: {m}", p.display()))
}
fn per<T, E: Display>(r: Result<T, E>, c: SS, p: &Path) -> RRes<T> {
    r.map_err(|e| pe(c, p, e))
}
fn ex(p: &Path) -> bool {
    fs::symlink_metadata(p).is_ok()
}
fn b3h(b: &[u8]) -> S {
    blake3::hash(b).to_hex().to_string()
}
fn oln(m: &str) -> S {
    format!("{m}.olean")
}
fn ckey(tc: &Tc, cl: Cl) -> S {
    compute_base_olean_stage_cache_key(
        tc.lean_binary_sha256(),
        tc.libleanshared_sha256(),
        cl.pinned_source_closure_blake3(),
    )
}
fn par_map<T: Sync, U: Send>(xs: &[T], code: SS, f: impl Fn(&T) -> RRes<U> + Sync) -> RRes<V<U>> {
    thread::scope(|s| {
        let hs: V<_> = xs.iter().map(|x| s.spawn(|| f(x))).collect();
        hs.into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err(dn(code, "panic"))))
            .collect()
    })
}
fn lstat(p: &Path, c: SS) -> RRes<fs::Metadata> {
    let m = per(fs::symlink_metadata(p), c, p)?;
    ensure_dn!(!m.file_type().is_symlink(), E_SYM, "sym");
    Ok(m)
}
fn write_ro(p: &Path, b: &[u8]) -> RRes<()> {
    let mut o = fs::OpenOptions::new();
    o.write(true).create_new(true);
    #[cfg(unix)]
    o.mode(0o600);
    let mut f = per(o.open(p), E_IO, p)?;
    if let Err(e) = f.write_all(b) {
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
fn read_reg(p: &Path, max: u64, c: SS) -> RRes<V<u8>> {
    lstat(p, c)?;
    let f = per(fs::File::open(p), c, p)?;
    let fm = per(f.metadata(), c, p)?;
    ensure_dn!(fm.file_type().is_file() && fm.len() <= max, c, "bad");
    let mut buf = V::with_capacity(usize::try_from(fm.len()).unwrap_or(0));
    per(f.take(max + 1).read_to_end(&mut buf), c, p)?;
    (buf.len() as u64 <= max)
        .then_some(buf)
        .ok_or_else(|| pe(c, p, "big"))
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
fn stage_one(src: &Path, dst: &Path, esha: &str, eb3: O<&str>) -> RRes<(SM, S)> {
    let chk = |p: &Path, act: &str, exp: &str| {
        ensure_dn!(act == exp, oe!("OLEAN_TAMPERED"), "{}", p.display());
        Ok(())
    };
    let cb = |p: &Path, b: &[u8]| -> RRes<S> {
        let b3 = b3h(b);
        match eb3 {
            Some(e) => chk(p, &b3, e)?,
            None => chk(p, &sha256_hex(b), esha)?,
        }
        Ok(b3)
    };
    if audit_meta(src)? && fs::hard_link(src, dst).is_ok() {
        ensure_err!(audit_meta(dst).unwrap_or(false), pe(E_IO, dst, "a"));
        let b3 = if let Some(exp) = eb3 {
            let mut h = blake3::Hasher::new();
            let n = per(
                std::io::copy(
                    &mut per(fs::File::open(dst), E_IO, dst)?.take(MAX_OL + 1),
                    &mut h,
                ),
                E_IO,
                dst,
            )?;
            ensure_err!(n <= MAX_OL, pe(E_IO, dst, "big"));
            let a = h.finalize().to_hex().to_string();
            chk(dst, &a, exp)?;
            a
        } else {
            cb(dst, &read_reg(dst, MAX_OL, E_IO)?)?
        };
        return Ok((SM::ZeroCopyHardlinked, b3));
    }
    let b = read_reg(src, MAX_OL, E_IO)?;
    let b3 = cb(src, &b)?;
    write_ro(dst, &b)?;
    Ok((SM::PrivateCopyFallback, b3))
}
pub fn compute_base_olean_stage_cache_key(l: &str, ll: &str, c: &str) -> S {
    blake3::Hash::from_bytes(sc::compute_base_olean_stage_cache_key_nostd(
        l.as_bytes(),
        ll.as_bytes(),
        c.as_bytes(),
    ))
    .to_hex()
    .to_string()
}
fn vpol(cl: Cl) -> RRes<u32> {
    Ok(verify_base_stage_policy_witness(
        DM,
        FM,
        OI,
        BI,
        LN,
        false,
        cl.modules().len(),
        decode_hex_32(cl.pinned_source_closure_blake3(), "b")?,
    )
    .map_err(|c| dn(oe!("POLICY_INVALID"), format!("{c}")))?
    .dir_mode())
}
impl Vbos {
    pub fn path(&self) -> &Path {
        self.staged_dir.path()
    }
    getters!(
        copy [closure => c]: Cl;
        str [cache_key => k];
        copy [source => s]: Src;
        copy [stage_mode => m]: SM;
        ref [olean_sha256 => h]: SMap;
    );
    fn load_dir(dir: &Path, tc: &Tc, cl: Cl, up_v1: bool) -> RRes<Self> {
        ensure_dn!(lstat(dir, E_MS)?.is_dir(), E_MS, "dir");
        let (pcb, mods, ekey, mut act) = (
            cl.pinned_source_closure_blake3(),
            cl.modules(),
            ckey(tc, cl),
            BTreeSet::new(),
        );
        let exp: BTreeSet<_> = mods.iter().map(|m| oln(m)).chain([MF.into()]).collect();
        for er in per(fs::read_dir(dir), E_IO, dir)? {
            let ent = per(er, E_IO, dir)?;
            let p = ent.path();
            let nm = lstat(&p, E_IO)?
                .file_type()
                .is_file()
                .then(|| ent.file_name().to_str().map(str::to_string))
                .flatten()
                .ok_or_else(|| pe(oe!("INVALID_ENTRY"), &p, "e"))?;
            ensure_dn!(
                exp.contains(&nm) && act.len() < exp.len(),
                oe!("EXTRA_FILE"),
                "{nm}"
            );
            act.insert(nm);
        }
        sc::validate_enumerated_stage_entries(exp.len(), act.len(), false, false, false)
            .map_err(|_| dn(oe!("MISSING_FILE"), "m"))?;
        let mb = read_reg(&dir.join(MF), 1 << 20, E_MI)?;
        let raw: RawM = parse_strict_json_as(
            std::str::from_utf8(&mb).map_err(|e| dn(E_MI, format!("{e}")))?,
            E_MI,
            E_MI,
            E_MI,
            "m",
            Den::new,
        )?;
        let ver = sc::validate_base_olean_manifest_integrity(&AuditIn {
            is_schema_v1: raw.schema == BASE_OLEAN_MANIFEST_SCHEMA,
            is_schema_v2: raw.schema == BASE_OLEAN_MANIFEST_SCHEMA_V2,
            has_blake3_map: raw.olean_blake3.is_some(),
            expected_module_count: mods.len(),
            sha256_map_len: raw.olean_sha256.len(),
            blake3_map_len: raw.olean_blake3.as_ref().map_or(0, Bm::len),
            lean_sha256_matches: raw.lean_binary_sha256 == tc.lean_binary_sha256(),
            libleanshared_sha256_matches: raw.libleanshared_sha256 == tc.libleanshared_sha256(),
            base_closure_matches: raw.base_closure_blake3 == pcb,
            cache_key_matches: raw.cache_key == ekey,
            manifest_blake3_matches: raw.manifest_blake3 == raw.digest(),
        })
        .map_err(|e| {
            use CErr::*;
            dn(
                match e {
                    InvalidManifestSchema | ModuleCountMismatch => E_MI,
                    ToolchainMismatch => oe!("TOOLCHAIN_MISMATCH"),
                    ClosureMismatch => oe!("CLOSURE_MISMATCH"),
                    CacheKeyMismatch => oe!("KEY_MISMATCH"),
                    _ => oe!("MANIFEST_MISMATCH"),
                },
                format!("{e:?}"),
            )
        })?;
        let sd = dir
            .parent()
            .and_then(|p| Eph::create_in(p, "base-stage").ok())
            .map_or_else(|| Eph::create("base-stage"), Ok)?;
        let (os, ob, mut hl, mut b3m) = (raw.olean_sha256, raw.olean_blake3, true, Bm::new());
        for (f, h, b3) in par_map(mods, E_IO, |&m| {
            let f = oln(m);
            let es = os.get(&f).ok_or_else(|| dn(E_MI, &f))?;
            let eb = ob
                .as_ref()
                .map(|mp| mp.get(&f).map(S::as_str).ok_or_else(|| dn(E_MI, &f)))
                .transpose()?;
            let (mode, b3) = stage_one(&dir.join(&f), &sd.path().join(&f), es, eb)?;
            Ok((f, mode == SM::ZeroCopyHardlinked, b3))
        })? {
            hl &= h;
            b3m.insert(f, b3);
        }
        let dm = vpol(cl)?;
        chmod(sd.path(), dm)?;
        if ver != MVer::V2WithBlake3 && up_v1 {
            let _ = (|| -> O<()> {
                let is_d = || lstat(dir, E_IO).is_ok_and(|x| x.is_dir());
                let j = serde_json::to_vec_pretty(&RawM::v2(&ekey, tc, cl, &os, b3m)).ok()?;
                let td =
                    Eph::create_in(dir.parent().filter(|_| is_d())?, "manifest-upgrade").ok()?;
                let tmp = td.path().join(MF);
                if write_ro(&tmp, &j).is_ok() && is_d() && chmod(dir, 0o700).is_ok() {
                    if fs::rename(&tmp, dir.join(MF)).is_err() {
                        let _ = fs::remove_file(&tmp);
                    }
                    let _ = chmod(dir, dm);
                }
                Some(())
            })();
        }
        Ok(Self {
            staged_dir: sd,
            c: cl,
            k: ekey,
            s: Src::CacheHit,
            m: if hl {
                SM::ZeroCopyHardlinked
            } else {
                SM::PrivateCopyFallback
            },
            h: os,
        })
    }
    pub fn load_or_build(tc: &Tc, pdir: &Path, cl: Cl, pol: CP) -> RRes<Self> {
        let (pcb, mods, key) = (
            cl.pinned_source_closure_blake3(),
            cl.modules(),
            ckey(tc, cl),
        );
        let pre = |r: &Path| {
            let kp = r.join(&key);
            ex(&kp)
                .then_some(kp)
                .or_else(|| ex(&r.join(MF)).then(|| r.to_path_buf()))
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
        if ex(&kdir) {
            return Self::load_dir(&kdir, tc, cl, true);
        }
        let (canon, ln) = (per(fs::canonicalize(pdir), E_SM, pdir)?, |m| {
            format!("{m}.lean")
        });
        let in_mem: Bm<_, _> = mods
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
        ensure_dn!(ch.hex() == pcb, oe!("SOURCE_CLOSURE_MISMATCH"), "c");
        let work = Eph::create("base-build")?;
        let (src_s, out_d) = (
            mk_sub(work.path(), "src_snapshot", 0o700)?,
            mk_sub(work.path(), "build_out", 0o700)?,
        );
        verify_base_stage_permissions(DM, FM).map_err(dbg_io)?;
        sc::validate_staged_lean_path_order(&[Lpk::OutOleanDir]).map_err(dbg_io)?;
        verify_staged_lean_path_order(OI, BI, LN, false).map_err(dbg_io)?;
        let write_map =
            |d: &Path, m: &Bm<S, V<u8>>| m.iter().try_for_each(|(f, b)| write_ro(&d.join(f), b));
        write_map(&src_s, &in_mem)?;
        chmod(&src_s, DM)?;
        for &wave in cl.compile_waves() {
            par_map(wave, E_CF, |&m| {
                let mut cmd = Command::new(tc.lean_bin());
                cmd.arg("-R")
                    .arg(&src_s)
                    .arg("-o")
                    .arg(out_d.join(oln(m)))
                    .arg(src_s.join(ln(m)));
                let o = run_scrubbed_tool(
                    work.path(),
                    &format!("s_{m}"),
                    cmd,
                    tc,
                    &[out_d.as_path()],
                    300_000,
                    m,
                )?;
                ensure_dn!(
                    o.0 && o.1 == Some(0),
                    E_CF,
                    "`{m}` ({:?}): {}\n{}",
                    o.1,
                    o.2,
                    o.3
                );
                Ok(())
            })?;
        }
        let (mut ol, mut osha, mut ob3) = (Bm::new(), Bm::new(), Bm::new());
        for &m in mods {
            let f = oln(m);
            let b = read_reg(&out_d.join(&f), MAX_OL, E_CF)?;
            osha.insert(f.clone(), sha256_hex(&b));
            ob3.insert(f.clone(), b3h(&b));
            ol.insert(f, b);
        }
        let dm = vpol(cl)?;
        let seal = |d: &Path, m: O<&RawM>| -> RRes<()> {
            write_map(d, &ol)?;
            if let Some(m) = m {
                write_ro(
                    &d.join(MF),
                    &serde_json::to_vec_pretty(m).map_err(|e| dn(E_IO, e.to_string()))?,
                )?;
            }
            chmod(d, dm)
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
        .map_err(|e| dn(E_IO, e.message))?;
        seal(&tmp, Some(&RawM::v2(&key, tc, cl, &osha, ob3))).inspect_err(|_| rm_tree(&tmp))?;
        if let Err(e) = fs::rename(&tmp, &kdir) {
            rm_tree(&tmp);
            ensure_err!(ex(&kdir), pe(E_IO, &kdir, e));
        }
        let sd = Eph::create("base-stage")?;
        seal(sd.path(), None)?;
        Ok(Self {
            staged_dir: sd,
            c: cl,
            k: key,
            s: Src::ColdBuilt,
            m: SM::PrivateCopyFallback,
            h: osha,
        })
    }
}
