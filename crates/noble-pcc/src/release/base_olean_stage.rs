use super::{
    chk, chks,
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
use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::stage_api::*;
pub use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::stage_pub::*;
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
static PUB_SEQ: AtomicU64 = AtomicU64::new(1);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseOleanClosure {
    StoreWorld,
    StoreWorldRfc8439,
    NobleBaseDefs,
}
impl Cl {
    pub const fn modules(self) -> &'static [&'static str] {
        [SW_MODS.as_slice(), RFC_MODS.as_slice(), NBD_MODS.as_slice()][self as usize]
    }
    pub const fn compile_waves(self) -> &'static [&'static [&'static str]] {
        [
            SW_WAVES.as_slice(),
            RFC_WAVES.as_slice(),
            NBD_WAVES.as_slice(),
        ][self as usize]
    }
    pub const fn pinned_source_closure_blake3(self) -> SS {
        pin_b3(self as u8)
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
pub type BaseOleanStageMode = CoreBaseOleanStageMode;
use CoreBaseOleanStageMode::{PrivateCopyFallback as Pcf, ZeroCopyHardlinked as Zc};
#[derive(Debug)]
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::{BaseOleanClosure as C, BaseOleanStageMode as M, BaseOleanStageSource as S, VerifiedBaseOleanStage as V}; fn f() -> V { V { staged_dir: todo!(), c: C::StoreWorld, k: String::new(), s: S::CacheHit, m: M::ZeroCopyHardlinked, h: Default::default() } }\n```"]
pub struct VerifiedBaseOleanStage {
    staged_dir: EphemeralPrivateDir,
    c: Cl,
    k: S,
    s: Src,
    m: SM,
    h: SMap,
}
fn pe(c: SS, p: &Path, m: impl Display) -> Den {
    dn(c, format!("{}: {m}", p.display()))
}
fn per<T, E: Display>(r: Result<T, E>, c: SS, p: &Path) -> RRes<T> {
    r.map_err(|e| pe(c, p, e))
}
fn sce(e: Sce) -> Den {
    dn(e.error_code(), e.error_code())
}
fn cce(e: Cce) -> Den {
    dn(e.error_code(), e.error_code())
}
fn ex(p: &Path) -> bool {
    fs::symlink_metadata(p).is_ok()
}
fn b3h(b: &[u8]) -> S {
    blake3::hash(b).to_hex().to_string()
}
fn par_map<T: Sync, U: Send>(xs: &[T], c: SS, f: impl Fn(&T) -> RRes<U> + Sync) -> RRes<V<U>> {
    thread::scope(|s| {
        let hs: V<_> = xs.iter().map(|x| s.spawn(|| f(x))).collect();
        hs.into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err(dn(c, "p"))))
            .collect()
    })
}
fn lstat(p: &Path, c: SS) -> RRes<fs::Metadata> {
    let m = per(fs::symlink_metadata(p), c, p)?;
    v_nosym(m.file_type().is_symlink()).map_err(cce)?;
    Ok(m)
}
fn write_ro(p: &Path, b: &[u8]) -> RRes<()> {
    let mut o = fs::OpenOptions::new();
    o.write(true).create_new(true);
    #[cfg(unix)]
    o.mode(RW_FM);
    let mut f = per(o.open(p), E_IO, p)?;
    per(f.write_all(b), E_IO, p).inspect_err(|_| {
        let _ = fs::remove_file(p);
    })?;
    chmod(p, FM_SEAL)
}
fn read_reg(p: &Path, max: u64, c: SS) -> RRes<V<u8>> {
    lstat(p, c)?;
    let f = per(fs::File::open(p), c, p)?;
    let fm = per(f.metadata(), c, p)?;
    v_reg_f(fm.is_file(), fm.len(), max).map_err(|_| pe(c, p, "b"))?;
    let mut b = V::with_capacity(usize::try_from(fm.len()).unwrap_or(0));
    per(f.take(max + 1).read_to_end(&mut b), c, p)?;
    v_rlen(b.len() as u64, max).map_err(|_| pe(c, p, "l"))?;
    Ok(b)
}
fn audit_meta(p: &Path) -> RRes<bool> {
    let m = per(fs::symlink_metadata(p), E_IO, p)?;
    #[cfg(unix)]
    let mb = m.mode();
    #[cfg(not(unix))]
    let mb = 0;
    audit_stage_file_metadata(m.file_type().is_symlink(), m.is_file(), mb, m.len(), MAX_OL)
        .map_err(|e| pe(map_me(e).error_code(), p, "m"))
}
fn encode_v2(tc: &Tc, cl: Cl, sh: &[&[u8]], b3: &[&[u8]]) -> RRes<V<u8>> {
    let mut buf = vec![0; MAN_CAP];
    let n = enc_v2(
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
    let hl = audit_meta(src)? && fs::hard_link(src, dst).is_ok();
    if hl {
        chk(audit_meta(dst).unwrap_or(false), E_IO)?;
    }
    let b = read_reg(if hl { dst } else { src }, MAX_OL, E_IO)?;
    let (b3, sha) = (
        b3h(&b),
        if eb3.is_none() {
            sha256_hex(&b)
        } else {
            S::new()
        },
    );
    v_hmatch(
        eb3.is_some(),
        b3.as_bytes(),
        eb3.unwrap_or("").as_bytes(),
        sha.as_bytes(),
        esha.as_bytes(),
    )
    .map_err(cce)?;
    if !hl {
        write_ro(dst, &b)?;
    }
    Ok((SM::from_hardlinked(hl), b3))
}
pub fn compute_base_olean_stage_cache_key(l: &str, ll: &str, c: &str) -> S {
    blake3::Hash::from(key_nostd(l.as_bytes(), ll.as_bytes(), c.as_bytes()))
        .to_hex()
        .to_string()
}
impl Vbos {
    pub fn path(&self) -> &Path {
        self.staged_dir.path()
    }
    getters!(copy [closure => c]: Cl; str [cache_key => k]; copy [source => s]: Src; copy [stage_mode => m]: SM; ref [olean_sha256 => h]: SMap;);
    fn load_dir(dir: &Path, tc: &Tc, cl: Cl, k: S, up: bool) -> RRes<Self> {
        v_dir(lstat(dir, E_MS)?.is_dir()).map_err(cce)?;
        let (mods, mut nms) = (cl.modules(), V::new());
        for er in per(fs::read_dir(dir), E_IO, dir)? {
            let e = per(er, E_IO, dir)?;
            let (p, fnm) = (e.path(), e.file_name());
            nms.push(
                lstat(&p, E_IO)?
                    .is_file()
                    .then(|| fnm.to_str().map(str::to_string))
                    .flatten()
                    .ok_or_else(|| pe(E_IE, &p, "e"))?,
            );
        }
        let nb: V<_> = nms.iter().map(S::as_bytes).collect();
        v_dir_ents(&nb, cl as u8).map_err(sce)?;
        let mb = read_reg(&dir.join(MF), MAX_MAN, E_MI)?;
        let (mw, s_sp, b_sp) = parse_man(
            &mb,
            cl as u8,
            tc.lean_binary_sha256().as_bytes(),
            tc.libleanshared_sha256().as_bytes(),
        )
        .map_err(sce)?;
        let ms = std::str::from_utf8(&mb).map_err(|_| dn(E_MI, "u"))?;
        let sd = dir
            .parent()
            .and_then(|p| Eph::create_in(p, "bs").ok())
            .map_or_else(|| Eph::create("bs"), Ok)?;
        let st = par_map(&(0..mods.len()).collect::<V<_>>(), E_IO, |&i| {
            let (f, es) = (format!("{}.olean", mods[i]), &ms[s_sp[i].0..s_sp[i].1]);
            let (mode, b3) = stage_one(
                &dir.join(&f),
                &sd.path().join(&f),
                es,
                mw.is_v2().then(|| &ms[b_sp[i].0..b_sp[i].1]),
            )?;
            Ok((f, es, mode == Zc, b3))
        })?;
        let dm = mw.dir_mode();
        chmod(sd.path(), dm)?;
        if should_up_v1(mw.is_v2(), up) {
            let _ = (|| -> O<()> {
                let is_d = || lstat(dir, E_IO).is_ok_and(|x| x.is_dir());
                let (sv, bv): (V<_>, V<_>) = (
                    st.iter().map(|x| x.1.as_bytes()).collect(),
                    st.iter().map(|x| x.3.as_bytes()).collect(),
                );
                let td = Eph::create_in(dir.parent().filter(|_| is_d())?, "up").ok()?;
                let tmp = td.path().join(MF);
                if write_ro(&tmp, &encode_v2(tc, cl, &sv, &bv).ok()?).is_ok()
                    && is_d()
                    && chmod(dir, RW_DM).is_ok()
                {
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
            k,
            s: Src::CacheHit,
            m: SM::from_hardlinked(st.iter().all(|x| x.2)),
            h: st.into_iter().map(|x| (x.0, x.1.into())).collect(),
        })
    }
    pub fn load_or_build(tc: &Tc, pdir: &Path, cl: Cl, pol: CP) -> RRes<Self> {
        let mods = cl.modules();
        let k = compute_base_olean_stage_cache_key(
            tc.lean_binary_sha256(),
            tc.libleanshared_sha256(),
            cl.pinned_source_closure_blake3(),
        );
        v_mod_nms(cl as u8).map_err(sce)?;
        let pre = |r: &Path| {
            let kp = r.join(&k);
            match pre_tag(ex(&kp), ex(&r.join(MF))) {
                PRE_KEY => Some(kp),
                PRE_ROOT => Some(r.to_path_buf()),
                _ => None,
            }
        };
        let proot = match pol {
            CP::ReadOnlyPrebuilt(r) => {
                return Self::load_dir(&pre(&r).unwrap_or(r), tc, cl, k, false)
            }
            CP::PrebuiltOrCacheRoot {
                prebuilt_root: r,
                cache_root,
            } => {
                if let Some(t) = r.as_deref().and_then(pre) {
                    return Self::load_dir(&t, tc, cl, k, false);
                }
                cache_root
            }
            CP::CustomCacheRoot(c) => c,
        };
        let kdir = proot.join(&k);
        if ex(&kdir) {
            return Self::load_dir(&kdir, tc, cl, k, true);
        }
        let canon = per(fs::canonicalize(pdir), E_SM, pdir)?;
        let in_mem: Bm<_, _> = mods
            .iter()
            .map(|&m| {
                let f = format!("{m}.lean");
                Ok((f.clone(), read_reg(&canon.join(&f), MAX_OL, E_SM)?))
            })
            .collect::<RRes<_>>()?;
        let (ns, ls, hs): (V<_>, V<_>, V<_>) = (
            in_mem.keys().map(S::as_bytes).collect(),
            in_mem.values().map(|b| b.len() as u64).collect(),
            in_mem
                .values()
                .map(|b| *blake3::hash(b).as_bytes())
                .collect(),
        );
        let dm = v_cold_slices(cl as u8, &ns, &ls, &hs).map_err(sce)?;
        let work = Eph::create("bb")?;
        let (src_s, out_d) = (
            mk_sub(work.path(), "src", RW_DM)?,
            mk_sub(work.path(), "out", RW_DM)?,
        );
        let wm =
            |d: &Path, m: &Bm<S, V<u8>>| m.iter().try_for_each(|(f, b)| write_ro(&d.join(f), b));
        wm(&src_s, &in_mem)?;
        chmod(&src_s, dm)?;
        for &wave in cl.compile_waves() {
            par_map(wave, E_CF, |&m| {
                let mut cmd = Command::new(tc.lean_bin());
                cmd.args(["-R"])
                    .arg(&src_s)
                    .arg("-o")
                    .arg(out_d.join(format!("{m}.olean")))
                    .arg(src_s.join(format!("{m}.lean")));
                let o = run_scrubbed_tool(
                    work.path(),
                    &format!("s_{m}"),
                    cmd,
                    tc,
                    &[out_d.as_path()],
                    COMP_MS,
                    m,
                )?;
                v_comp(o.0, o.1).map_err(|_| dn(E_CF, format!("{m}: {}", o.3)))
            })?;
        }
        let (mut ol, mut h, mut ss, mut bs) = (Bm::new(), Bm::new(), V::new(), V::new());
        for &m in mods {
            let f = format!("{m}.olean");
            let b = read_reg(&out_d.join(&f), MAX_OL, E_CF)?;
            let sh = sha256_hex(&b);
            ss.push(sh.clone());
            bs.push(b3h(&b));
            h.insert(f.clone(), sh);
            ol.insert(f, b);
        }
        let (sv, bv): (V<_>, V<_>) = (
            ss.iter().map(S::as_bytes).collect(),
            bs.iter().map(S::as_bytes).collect(),
        );
        let seal = |d: &Path, mb: O<&[u8]>| -> RRes<()> {
            wm(d, &ol)?;
            if let Some(j) = mb {
                write_ro(&d.join(MF), j)?;
            }
            chmod(d, dm)
        };
        let mj = encode_v2(tc, cl, &sv, &bv)?;
        per(fs::create_dir_all(&proot), E_IO, &proot)?;
        chmod(&proot, RW_DM)?;
        let tmp = mk_sub(
            &proot,
            &format!(
                ".s-{}-{}",
                std::process::id(),
                PUB_SEQ.fetch_add(1, Ordering::Relaxed)
            ),
            RW_DM,
        )
        .map_err(|e| dn(E_IO, e.message))?;
        seal(&tmp, Some(&mj)).inspect_err(|_| rm_tree(&tmp))?;
        if fs::rename(&tmp, &kdir).is_err() {
            rm_tree(&tmp);
            chks(&[(ex(&kdir), E_IO)])?;
        }
        let sd = Eph::create("bs")?;
        seal(sd.path(), None)?;
        Ok(Self {
            staged_dir: sd,
            c: cl,
            k,
            s: Src::ColdBuilt,
            m: Pcf,
            h,
        })
    }
}
