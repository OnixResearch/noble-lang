use super::{
    custody::{PinnedToolchain as Tc, ReleaseDenial as Den},
    dn,
    option_b_sandbox::{
        create_private_subdir as mk_sub, safe_remove_private_tree as rm_tree,
        set_mode_optb as chmod, EphemeralPrivateDir,
    },
    runner::run_scrubbed_tool,
    RRes,
};
use crate::pcc_elf::sha256_hex;
use noble_pcc_elf_core::tcb_parsers::stmt_stage_core::{StmtStageCoreError as Sce, *};
pub use noble_pcc_elf_core::tcb_parsers::stmt_stage_core::{
    BASE_OLEAN_MANIFEST_DIGEST_DOMAIN, BASE_OLEAN_MANIFEST_FILE, BASE_OLEAN_MANIFEST_SCHEMA,
    BASE_OLEAN_MANIFEST_SCHEMA_V2, BASE_OLEAN_STAGE_KEY_DOMAIN, ENV_NOBLE_PCC_BASE_OLEANS_DIR,
    PINNED_RELEASE_SOURCE_CLOSURE_NOBLE_BASE_DEFS,
    PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_RFC8439,
};
#[cfg(unix)]
use std::os::unix::fs::{MetadataExt as _, OpenOptionsExt as _};
use std::{
    collections::BTreeMap as Bm,
    fmt::Display,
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
    S = String,
    SS = &'static str,
    SMap = Bm<S, S>,
    Eph = EphemeralPrivateDir,
    Vbos = VerifiedBaseOleanStage,
    SM = BaseOleanStageMode,
    CP = BaseOleanCachePolicy,
    Cl = BaseOleanClosure,
    Src = BaseOleanStageSource
);
macro_rules! oe {
    ($s:literal) => {
        concat!("E_OPTB_BASE_STAGE_", $s)
    };
}
const MAX_OL: u64 = STAGE_MAX_OLEAN_BYTES;
cs!(
    MF = BASE_OLEAN_MANIFEST_FILE,
    E_IO = oe!("IO"),
    E_MI = oe!("MANIFEST_INVALID"),
    E_CF = oe!("COMPILE_FAILED"),
    E_SM = oe!("SOURCE_MISSING"),
    E_MS = oe!("MISSING")
);
static PUB_SEQ: AtomicU64 = AtomicU64::new(1);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseOleanClosure {
    StoreWorld,
    StoreWorldRfc8439,
    NobleBaseDefs,
}
impl Cl {
    pub const fn modules(self) -> &'static [&'static str] {
        match self {
            Cl::StoreWorld => &STAGE_STORE_WORLD_MODULES,
            Cl::StoreWorldRfc8439 => &STAGE_RFC8439_MODULES,
            Cl::NobleBaseDefs => &STAGE_BASE_DEFS_MODULES,
        }
    }
    pub const fn compile_waves(self) -> &'static [&'static [&'static str]] {
        match self {
            Cl::StoreWorld => &STAGE_STORE_WORLD_WAVES,
            Cl::StoreWorldRfc8439 => &STAGE_RFC8439_WAVES,
            Cl::NobleBaseDefs => &STAGE_BASE_DEFS_WAVES,
        }
    }
    pub const fn pinned_source_closure_blake3(self) -> SS {
        closure_pinned_source_blake3_by_tag(self as u8)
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
use BaseOleanStageMode::{PrivateCopyFallback as Pcf, ZeroCopyHardlinked as Zc};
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
fn pe(c: SS, p: &Path, m: impl Display) -> Den {
    dn(c, format!("`{}`: {m}", p.display()))
}
fn per<T, E: Display>(r: Result<T, E>, c: SS, p: &Path) -> RRes<T> {
    r.map_err(|e| pe(c, p, e))
}
fn sce(e: Sce) -> Den {
    dn(e.error_code(), format!("{e:?}"))
}
fn ex(p: &Path) -> bool {
    fs::symlink_metadata(p).is_ok()
}
fn oln(m: &str) -> S {
    format!("{m}.olean")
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
    ensure_dn!(!m.file_type().is_symlink(), oe!("SYMLINK_FORBIDDEN"), "s");
    Ok(m)
}
fn write_ro(p: &Path, b: &[u8]) -> RRes<()> {
    let mut o = fs::OpenOptions::new();
    o.write(true).create_new(true);
    #[cfg(unix)]
    o.mode(0o600);
    let mut f = per(o.open(p), E_IO, p)?;
    per(f.write_all(b), E_IO, p).inspect_err(|_| {
        let _ = fs::remove_file(p);
    })?;
    chmod(p, STAGE_FILE_MODE_SEALED)
}
fn read_reg(p: &Path, max: u64, c: SS) -> RRes<V<u8>> {
    lstat(p, c)?;
    let f = per(fs::File::open(p), c, p)?;
    let fm = per(f.metadata(), c, p)?;
    ensure_dn!(fm.is_file() && fm.len() <= max, c, "bad");
    let mut b = V::with_capacity(usize::try_from(fm.len()).unwrap_or(0));
    per(f.take(max + 1).read_to_end(&mut b), c, p)?;
    ensure_err!(b.len() as u64 <= max, pe(c, p, "big"));
    Ok(b)
}
fn audit_meta(p: &Path) -> RRes<bool> {
    let m = per(fs::symlink_metadata(p), E_IO, p)?;
    #[cfg(unix)]
    let mb = m.mode();
    #[cfg(not(unix))]
    let mb = 0u32;
    Ok(
        audit_stage_file_metadata(m.file_type().is_symlink(), m.is_file(), mb, m.len(), MAX_OL)
            .map_err(|e| pe(map_stage_meta_err(e).error_code(), p, format!("{e:?}")))?,
    )
}
fn encode_v2(tc: &Tc, cl: Cl, sh: &[&[u8]], b3: &[&[u8]]) -> RRes<V<u8>> {
    let mut buf = vec![0u8; STAGE_MANIFEST_JSON_BUF_CAP];
    let n = encode_base_olean_manifest_v2_json(
        tc.lean_binary_sha256().as_bytes(),
        tc.libleanshared_sha256().as_bytes(),
        cl as u8,
        sh,
        b3,
        &mut buf,
    )
    .map_err(sce)?;
    buf.truncate(n);
    Ok(buf)
}
fn stage_one(src: &Path, dst: &Path, esha: &str, eb3: O<&str>) -> RRes<(SM, S)> {
    let chk = |a: &str, e: &str| {
        ensure_dn!(a == e, oe!("OLEAN_TAMPERED"), "{}", dst.display());
        Ok(())
    };
    let hl = audit_meta(src)? && fs::hard_link(src, dst).is_ok();
    if hl {
        ensure_err!(audit_meta(dst).unwrap_or(false), pe(E_IO, dst, "a"));
        if let Some(e) = eb3 {
            let mut h = blake3::Hasher::new();
            let mut f = per(fs::File::open(dst), E_IO, dst)?.take(MAX_OL + 1);
            ensure_err!(
                per(std::io::copy(&mut f, &mut h), E_IO, dst)? <= MAX_OL,
                pe(E_IO, dst, "big")
            );
            let a = h.finalize().to_hex().to_string();
            chk(&a, e)?;
            return Ok((Zc, a));
        }
    }
    let b = read_reg(if hl { dst } else { src }, MAX_OL, E_IO)?;
    let b3 = blake3::hash(&b).to_hex().to_string();
    match eb3 {
        Some(e) => chk(&b3, e)?,
        None => chk(&sha256_hex(&b), esha)?,
    }
    if !hl {
        write_ro(dst, &b)?;
    }
    Ok((if hl { Zc } else { Pcf }, b3))
}
pub fn compute_base_olean_stage_cache_key(l: &str, ll: &str, c: &str) -> S {
    blake3::Hash::from(compute_base_olean_stage_cache_key_nostd(
        l.as_bytes(),
        ll.as_bytes(),
        c.as_bytes(),
    ))
    .to_hex()
    .to_string()
}
impl Vbos {
    pub fn path(&self) -> &Path {
        self.staged_dir.path()
    }
    getters!(copy [closure => c]: Cl; str [cache_key => k]; copy [source => s]: Src; copy [stage_mode => m]: SM; ref [olean_sha256 => h]: SMap;);
    fn load_dir(dir: &Path, tc: &Tc, cl: Cl, ekey: S, up_v1: bool) -> RRes<Self> {
        ensure_dn!(lstat(dir, E_MS)?.is_dir(), E_MS, "dir");
        let (mods, mut mask) = (cl.modules(), 0u16);
        for er in per(fs::read_dir(dir), E_IO, dir)? {
            let ent = per(er, E_IO, dir)?;
            let (p, fnm) = (ent.path(), ent.file_name());
            let nm = lstat(&p, E_IO)?
                .is_file()
                .then(|| fnm.to_str())
                .flatten()
                .ok_or_else(|| pe(oe!("INVALID_ENTRY"), &p, "e"))?;
            mask |= classify_stage_dir_entry_bit(nm.as_bytes(), cl as u8).map_err(sce)?;
        }
        validate_stage_dir_entry_mask(mask, cl as u8).map_err(sce)?;
        let mb = read_reg(&dir.join(MF), STAGE_MAX_MANIFEST_BYTES, E_MI)?;
        let (mw, s_sp, b_sp) = parse_and_verify_base_olean_manifest_json(
            &mb,
            cl as u8,
            tc.lean_binary_sha256().as_bytes(),
            tc.libleanshared_sha256().as_bytes(),
        )
        .map_err(sce)?;
        let ms = std::str::from_utf8(&mb).map_err(|e| dn(E_MI, format!("{e}")))?;
        let sd = dir
            .parent()
            .and_then(|p| Eph::create_in(p, "base-stage").ok())
            .map_or_else(|| Eph::create("base-stage"), Ok)?;
        let staged = par_map(&(0..mods.len()).collect::<V<_>>(), E_IO, |&i| {
            let (f, es) = (oln(mods[i]), &ms[s_sp[i].0..s_sp[i].1]);
            let eb = mw.is_v2().then(|| &ms[b_sp[i].0..b_sp[i].1]);
            let (mode, b3) = stage_one(&dir.join(&f), &sd.path().join(&f), es, eb)?;
            Ok((f, es, mode == Zc, b3))
        })?;
        let (mut hl, mut os) = (true, Bm::new());
        for (f, es, h, _) in &staged {
            hl &= *h;
            os.insert(f.clone(), (*es).into());
        }
        let dm = mw.dir_mode();
        chmod(sd.path(), dm)?;
        if !mw.is_v2() && up_v1 {
            let _ = (|| -> O<()> {
                let is_d = || lstat(dir, E_IO).is_ok_and(|x| x.is_dir());
                let sh_v: V<_> = staged.iter().map(|x| x.1.as_bytes()).collect();
                let b3_v: V<_> = staged.iter().map(|x| x.3.as_bytes()).collect();
                let j = encode_v2(tc, cl, &sh_v, &b3_v).ok()?;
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
            m: if hl { Zc } else { Pcf },
            h: os,
        })
    }
    pub fn load_or_build(tc: &Tc, pdir: &Path, cl: Cl, pol: CP) -> RRes<Self> {
        let mods = cl.modules();
        let key = compute_base_olean_stage_cache_key(
            tc.lean_binary_sha256(),
            tc.libleanshared_sha256(),
            cl.pinned_source_closure_blake3(),
        );
        validate_closure_module_names(cl as u8).map_err(sce)?;
        let pre = |r: &Path| {
            let kp = r.join(&key);
            ex(&kp)
                .then_some(kp)
                .or_else(|| ex(&r.join(MF)).then(|| r.to_path_buf()))
        };
        let proot = match pol {
            CP::ReadOnlyPrebuilt(r) => {
                return Self::load_dir(&pre(&r).unwrap_or(r), tc, cl, key, false)
            }
            CP::PrebuiltOrCacheRoot {
                prebuilt_root: r,
                cache_root,
            } => {
                if let Some(t) = r.as_deref().and_then(pre) {
                    return Self::load_dir(&t, tc, cl, key, false);
                }
                cache_root
            }
            CP::CustomCacheRoot(c) => c,
        };
        let kdir = proot.join(&key);
        if ex(&kdir) {
            return Self::load_dir(&kdir, tc, cl, key, true);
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
        let mut ch = BaseOleanSourceClosureHasher::new();
        in_mem.iter().for_each(|(f, b)| {
            ch.update_file(f.as_bytes(), b.len() as u64, blake3::hash(b).as_bytes())
        });
        let dm = verify_stage_cold_build_policy(cl as u8, ch.finalize()).map_err(sce)?;
        let work = Eph::create("base-build")?;
        let (src_s, out_d) = (
            mk_sub(work.path(), "src_snapshot", 0o700)?,
            mk_sub(work.path(), "build_out", 0o700)?,
        );
        let wm =
            |d: &Path, m: &Bm<S, V<u8>>| m.iter().try_for_each(|(f, b)| write_ro(&d.join(f), b));
        wm(&src_s, &in_mem)?;
        chmod(&src_s, dm)?;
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
        let (mut ol, mut osha, mut sh_s, mut b3_s) = (Bm::new(), Bm::new(), V::new(), V::new());
        for &m in mods {
            let f = oln(m);
            let b = read_reg(&out_d.join(&f), MAX_OL, E_CF)?;
            let sh = sha256_hex(&b);
            sh_s.push(sh.clone());
            b3_s.push(blake3::hash(&b).to_hex().to_string());
            osha.insert(f.clone(), sh);
            ol.insert(f, b);
        }
        let sh_v: V<_> = sh_s.iter().map(String::as_bytes).collect();
        let b3_v: V<_> = b3_s.iter().map(String::as_bytes).collect();
        let seal = |d: &Path, mb: O<&[u8]>| -> RRes<()> {
            wm(d, &ol)?;
            if let Some(j) = mb {
                write_ro(&d.join(MF), j)?;
            }
            chmod(d, dm)
        };
        let mj = encode_v2(tc, cl, &sh_v, &b3_v)?;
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
        seal(&tmp, Some(&mj)).inspect_err(|_| rm_tree(&tmp))?;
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
            m: Pcf,
            h: osha,
        })
    }
}
