use super::{
    chk,
    custody::{PinnedToolchain, ReleaseDenial},
    dn,
    option_b_sandbox::{
        create_ephemeral_dir, create_ephemeral_dir_in, create_private_subdir,
        safe_remove_private_tree, set_mode_optb,
    },
    runner::{decode_cmd_result, prepare_scrubbed_tool},
    RRes,
};
use crate::pcc_elf::{bytes_to_hex, sha256_hex};
use alloc::{borrow::ToOwned, collections::BTreeMap, string::String, vec, vec::Vec};
pub use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::stage_pub::*;
use noble_pcc_elf_core::{
    blake3_core::blake3_hash_256, tcb_parsers::pcc_claim_spec_core::stage_api::*,
};
use noble_verify_core::{
    option_b_dag::decode_utf8_string,
    ports::{
        concat_strs, path_join, path_parent, u64_to_decimal_string, HostCmdSpec, HostIoPort,
        HostPathMeta,
    },
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseOleanClosure {
    StoreWorld,
    StoreWorldRfc8439,
    NobleBaseDefs,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BaseOleanClosure {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn modules(self) -> &'static [&'static str] {
        match self {
            Self::StoreWorld => SW_MODS.as_slice(),
            Self::StoreWorldRfc8439 => RFC_MODS.as_slice(),
            Self::NobleBaseDefs => NBD_MODS.as_slice(),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn compile_wave_count(self) -> usize {
        match self {
            Self::StoreWorld => 7,
            Self::StoreWorldRfc8439 => 8,
            Self::NobleBaseDefs => 1,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn compile_wave(self, idx: usize) -> &'static [&'static str] {
        use noble_pcc_elf_core::tcb_parsers::stmt_stage_core::{
            STAGE_BASE_DEFS_MODULES, STAGE_WAVE_0, STAGE_WAVE_1, STAGE_WAVE_2, STAGE_WAVE_3,
            STAGE_WAVE_4, STAGE_WAVE_5, STAGE_WAVE_6, STAGE_WAVE_7,
        };
        match self {
            Self::NobleBaseDefs => match idx {
                0 => STAGE_BASE_DEFS_MODULES.as_slice(),
                _ => &[],
            },
            Self::StoreWorld => match idx {
                0 => STAGE_WAVE_0.as_slice(),
                1 => STAGE_WAVE_1.as_slice(),
                2 => STAGE_WAVE_2.as_slice(),
                3 => STAGE_WAVE_3.as_slice(),
                4 => STAGE_WAVE_4.as_slice(),
                5 => STAGE_WAVE_5.as_slice(),
                6 => STAGE_WAVE_6.as_slice(),
                _ => &[],
            },
            Self::StoreWorldRfc8439 => match idx {
                0 => STAGE_WAVE_0.as_slice(),
                1 => STAGE_WAVE_1.as_slice(),
                2 => STAGE_WAVE_2.as_slice(),
                3 => STAGE_WAVE_3.as_slice(),
                4 => STAGE_WAVE_4.as_slice(),
                5 => STAGE_WAVE_5.as_slice(),
                6 => STAGE_WAVE_6.as_slice(),
                7 => STAGE_WAVE_7.as_slice(),
                _ => &[],
            },
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn pinned_source_closure_blake3(self) -> &'static str {
        pin_b3(self as u8)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BaseOleanCachePolicy {
    PrebuiltOrCacheRoot {
        prebuilt_root: Option<String>,
        cache_root: String,
    },
    CustomCacheRoot(String),
    ReadOnlyPrebuilt(String),
}

pub type BaseOleanStageMode = CoreBaseOleanStageMode;

#[doc = "```compile_fail,E0451\nuse noble_pcc::release::{BaseOleanClosure as C, BaseOleanStageMode as M, BaseOleanStageSource as S, VerifiedBaseOleanStage as V}; fn f() -> V { V { staged_dir: todo!(), c: C::StoreWorld, k: String::new(), s: S::CacheHit, m: M::ZeroCopyHardlinked, h: Default::default() } }\n```"]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug)]
pub struct VerifiedBaseOleanStage {
    staged_dir: String,
    c: BaseOleanClosure,
    k: String,
    s: BaseOleanStageSource,
    m: BaseOleanStageMode,
    h: BTreeMap<String, String>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn pe(c: &'static str, p: &str, m: &str) -> ReleaseDenial {
    dn(c, concat_strs(&[p, ": ", m]))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn sce(e: Sce) -> ReleaseDenial {
    dn(e.error_code(), e.error_code().to_owned())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn cce(e: Cce) -> ReleaseDenial {
    dn(e.error_code(), e.error_code().to_owned())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ex<P: HostIoPort>(io: &P, p: &str) -> bool {
    io.symlink_metadata(p).is_ok()
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn b3h(b: &[u8]) -> String {
    let d = blake3_hash_256(b);
    bytes_to_hex(&d)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn lstat<P: HostIoPort>(io: &P, p: &str, c: &'static str) -> RRes<HostPathMeta> {
    let m = match io.symlink_metadata(p) {
        Ok(v) => v,
        Err(e) => return Err(pe(c, p, e.message.as_str())),
    };
    match v_nosym(m.is_symlink) {
        Ok(()) => Ok(m),
        Err(e) => Err(cce(e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn write_ro<P: HostIoPort>(io: &P, p: &str, b: &[u8]) -> RRes<()> {
    match io.write_file(p, b, true, Some(RW_FM)) {
        Ok(()) => {}
        Err(e) => return Err(pe(E_IO, p, e.message.as_str())),
    }
    set_mode_optb(io, p, FM_SEAL)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn read_reg<P: HostIoPort>(io: &P, p: &str, max: u64, c: &'static str) -> RRes<Vec<u8>> {
    let _ = lstat(io, p, c)?;
    let fm = match io.metadata(p) {
        Ok(v) => v,
        Err(e) => return Err(pe(c, p, e.message.as_str())),
    };
    match v_reg_f(fm.is_file, fm.len, max) {
        Ok(()) => {}
        Err(_) => return Err(pe(c, p, "b")),
    }
    let b = match io.read_file(p, Some(max)) {
        Ok(v) => v,
        Err(e) => return Err(pe(c, p, e.message.as_str())),
    };
    match v_rlen(b.len() as u64, max) {
        Ok(()) => Ok(b),
        Err(_) => Err(pe(c, p, "l")),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn audit_meta<P: HostIoPort>(io: &P, p: &str) -> RRes<bool> {
    let m = match io.symlink_metadata(p) {
        Ok(v) => v,
        Err(e) => return Err(pe(E_IO, p, e.message.as_str())),
    };
    let mb = if m.has_unix_meta { m.mode } else { 0u32 };
    match audit_stage_file_metadata(m.is_symlink, m.is_file, mb, m.len, MAX_OL) {
        Ok(v) => Ok(v),
        Err(e) => Err(pe(map_me(e).error_code(), p, "m")),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn encode_v2(
    tc: &PinnedToolchain,
    cl: BaseOleanClosure,
    sh: &[&[u8]],
    b3: &[&[u8]],
) -> RRes<Vec<u8>> {
    let mut buf = vec![0u8; MAN_CAP];
    let n = match enc_v2(
        tc.lean_binary_sha256().as_bytes(),
        tc.libleanshared_sha256().as_bytes(),
        cl as u8,
        sh,
        b3,
        buf.as_mut_slice(),
    ) {
        Ok(v) => v,
        Err(e) => return Err(sce(e)),
    };
    buf.truncate(n);
    Ok(buf)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn stage_one<P: HostIoPort>(
    io: &P,
    src: &str,
    dst: &str,
    esha: &str,
    eb3: Option<&str>,
) -> RRes<(BaseOleanStageMode, String)> {
    let hl = audit_meta(io, src)? && io.hard_link(src, dst).is_ok();
    if hl {
        let dst_ok = match audit_meta(io, dst) {
            Ok(v) => v,
            Err(_) => false,
        };
        chk(dst_ok, E_IO)?;
    }
    let read_path = if hl { dst } else { src };
    let b = read_reg(io, read_path, MAX_OL, E_IO)?;
    let b3 = b3h(b.as_slice());
    let sha = if eb3.is_none() {
        sha256_hex(b.as_slice())
    } else {
        String::new()
    };
    let eb3_s = match eb3 {
        Some(v) => v,
        None => "",
    };
    match v_hmatch(
        eb3.is_some(),
        b3.as_str().as_bytes(),
        eb3_s.as_bytes(),
        sha.as_str().as_bytes(),
        esha.as_bytes(),
    ) {
        Ok(()) => {}
        Err(e) => return Err(cce(e)),
    }
    if !hl {
        write_ro(io, dst, b.as_slice())?;
    }
    Ok((BaseOleanStageMode::from_hardlinked(hl), b3))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_base_olean_stage_cache_key(l: &str, ll: &str, c: &str) -> String {
    let d = key_nostd(l.as_bytes(), ll.as_bytes(), c.as_bytes());
    bytes_to_hex(&d)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn str_slice_sub<'a>(s: &'a str, a: usize, b: usize) -> &'a str {
    if a <= b && b <= s.len() && s.is_char_boundary(a) && s.is_char_boundary(b) {
        let (_, tail) = s.split_at(a);
        let len = b - a;
        if len <= tail.len() && tail.is_char_boundary(len) {
            let (mid, _) = tail.split_at(len);
            return mid;
        }
    }
    ""
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn write_files_ro<P: HostIoPort>(io: &P, d: &str, files: &[(String, Vec<u8>)]) -> RRes<()> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= files@.len(), decreases files@.len() - i))]
    while i < files.len() {
        let p = path_join(d, files[i].0.as_str());
        write_ro(io, p.as_str(), files[i].1.as_slice())?;
        i = i + 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn seal_dir<P: HostIoPort>(
    io: &P,
    d: &str,
    files: &[(String, Vec<u8>)],
    mb: Option<&[u8]>,
    dm: u32,
) -> RRes<()> {
    write_files_ro(io, d, files)?;
    if let Some(j) = mb {
        let mp = path_join(d, MF);
        write_ro(io, mp.as_str(), j)?;
    }
    set_mode_optb(io, d, dm)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn pre_path<P: HostIoPort>(io: &P, r: &str, k: &str) -> Option<String> {
    let kp = path_join(r, k);
    let mp = path_join(r, MF);
    let tag = pre_tag(ex(io, kp.as_str()), ex(io, mp.as_str()));
    if tag == PRE_KEY {
        Some(kp)
    } else if tag == PRE_ROOT {
        Some(r.to_owned())
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedBaseOleanStage {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn path(&self) -> &str {
        self.staged_dir.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn cleanup<P: HostIoPort>(&self, io: &P) {
        safe_remove_private_tree(io, self.staged_dir.as_str());
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn closure(&self) -> BaseOleanClosure {
        self.c
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn cache_key(&self) -> &str {
        self.k.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn source(&self) -> BaseOleanStageSource {
        self.s
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn stage_mode(&self) -> BaseOleanStageMode {
        self.m
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn olean_sha256(&self) -> &BTreeMap<String, String> {
        &self.h
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn load_dir<P: HostIoPort>(
        io: &P,
        dir: &str,
        tc: &PinnedToolchain,
        cl: BaseOleanClosure,
        k: String,
        up: bool,
    ) -> RRes<Self> {
        let dm0 = lstat(io, dir, E_MS)?;
        match v_dir(dm0.is_dir) {
            Ok(()) => {}
            Err(e) => return Err(cce(e)),
        }
        let mods = cl.modules();
        let names = match io.read_dir_names(dir) {
            Ok(v) => v,
            Err(e) => return Err(pe(E_IO, dir, e.message.as_str())),
        };
        let mut nms: Vec<String> = Vec::new();
        let mut ni: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant ni <= names@.len(), decreases names@.len() - ni))]
        while ni < names.len() {
            let fnm = names[ni].as_str();
            let p = path_join(dir, fnm);
            let m = lstat(io, p.as_str(), E_IO)?;
            if !m.is_file {
                return Err(pe(E_IE, p.as_str(), "e"));
            }
            nms.push(fnm.to_owned());
            ni = ni + 1;
        }
        let mut nb: Vec<&[u8]> = Vec::new();
        let mut bi: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant bi <= nms@.len(), decreases nms@.len() - bi))]
        while bi < nms.len() {
            nb.push(nms[bi].as_str().as_bytes());
            bi = bi + 1;
        }
        match v_dir_ents(nb.as_slice(), cl as u8) {
            Ok(()) => {}
            Err(e) => return Err(sce(e)),
        }
        let mpath = path_join(dir, MF);
        let mb = read_reg(io, mpath.as_str(), MAX_MAN, E_MI)?;
        let (mw, s_sp, b_sp) = match parse_man(
            mb.as_slice(),
            cl as u8,
            tc.lean_binary_sha256().as_bytes(),
            tc.libleanshared_sha256().as_bytes(),
        ) {
            Ok(v) => v,
            Err(e) => return Err(sce(e)),
        };
        let ms_owned = match decode_utf8_string(mb.as_slice()) {
            Some(s) => s,
            None => return Err(dn(E_MI, "u".to_owned())),
        };
        let ms = ms_owned.as_str();
        let sd = match path_parent(dir) {
            Some(p) if !p.is_empty() => match create_ephemeral_dir_in(io, p, "bs") {
                Ok(d) => d,
                Err(_) => create_ephemeral_dir(io, "bs")?,
            },
            _ => create_ephemeral_dir(io, "bs")?,
        };
        let mut st_f: Vec<String> = Vec::new();
        let mut st_es: Vec<String> = Vec::new();
        let mut st_b3: Vec<String> = Vec::new();
        let mut all_hl = true;
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= mods@.len(),
                st_f@.len() == i,
                st_es@.len() == i,
                st_b3@.len() == i,
            decreases mods@.len() - i,
        ))]
        while i < mods.len() {
            let f = concat_strs(&[mods[i], ".olean"]);
            let es = if i < s_sp.len() {
                str_slice_sub(ms, s_sp[i].0, s_sp[i].1)
            } else {
                ""
            };
            let eb3 = if mw.is_v2() && i < b_sp.len() {
                Some(str_slice_sub(ms, b_sp[i].0, b_sp[i].1))
            } else {
                None
            };
            let src_p = path_join(dir, f.as_str());
            let dst_p = path_join(sd.as_str(), f.as_str());
            let (mode, b3) = match stage_one(io, src_p.as_str(), dst_p.as_str(), es, eb3) {
                Ok(v) => v,
                Err(e) => {
                    safe_remove_private_tree(io, sd.as_str());
                    return Err(e);
                }
            };
            if !matches!(mode, CoreBaseOleanStageMode::ZeroCopyHardlinked) {
                all_hl = false;
            }
            st_f.push(f);
            st_es.push(es.to_owned());
            st_b3.push(b3);
            i = i + 1;
        }
        let dm = mw.dir_mode();
        if let Err(e) = set_mode_optb(io, sd.as_str(), dm) {
            safe_remove_private_tree(io, sd.as_str());
            return Err(e);
        }
        if should_up_v1(mw.is_v2(), up) {
            let dir_ok = match lstat(io, dir, E_IO) {
                Ok(m) => m.is_dir,
                Err(_) => false,
            };
            if dir_ok {
                if let Some(par) = path_parent(dir) {
                    if !par.is_empty() {
                        if let Ok(td) = create_ephemeral_dir_in(io, par, "up") {
                            let mut sv: Vec<&[u8]> = Vec::new();
                            let mut bv: Vec<&[u8]> = Vec::new();
                            let mut j: usize = 0;
                            #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= st_es@.len(), st_es@.len() == st_b3@.len(), decreases st_es@.len() - j))]
                            while j < st_es.len() {
                                sv.push(st_es[j].as_str().as_bytes());
                                bv.push(st_b3[j].as_str().as_bytes());
                                j = j + 1;
                            }
                            if let Ok(enc) = encode_v2(tc, cl, sv.as_slice(), bv.as_slice()) {
                                let tmp = path_join(td.as_str(), MF);
                                if write_ro(io, tmp.as_str(), enc.as_slice()).is_ok()
                                    && set_mode_optb(io, dir, RW_DM).is_ok()
                                {
                                    let dst_m = path_join(dir, MF);
                                    if io.rename(tmp.as_str(), dst_m.as_str()).is_err() {
                                        let _ = io.remove_file(tmp.as_str());
                                    }
                                    let _ = set_mode_optb(io, dir, dm);
                                }
                            }
                            safe_remove_private_tree(io, td.as_str());
                        }
                    }
                }
            }
        }
        let mut h: BTreeMap<String, String> = BTreeMap::new();
        let mut hi: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant hi <= st_f@.len(), st_f@.len() == st_es@.len(), decreases st_f@.len() - hi))]
        while hi < st_f.len() {
            let _old = h.insert(st_f[hi].clone(), st_es[hi].clone());
            hi = hi + 1;
        }
        Ok(Self {
            staged_dir: sd,
            c: cl,
            k,
            s: BaseOleanStageSource::CacheHit,
            m: BaseOleanStageMode::from_hardlinked(all_hl),
            h,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn load_or_build<P: HostIoPort>(
        io: &P,
        tc: &PinnedToolchain,
        pdir: &str,
        cl: BaseOleanClosure,
        pol: BaseOleanCachePolicy,
    ) -> RRes<Self> {
        let mods = cl.modules();
        let k = compute_base_olean_stage_cache_key(
            tc.lean_binary_sha256(),
            tc.libleanshared_sha256(),
            cl.pinned_source_closure_blake3(),
        );
        match v_mod_nms(cl as u8) {
            Ok(()) => {}
            Err(e) => return Err(sce(e)),
        }
        let proot = match pol {
            BaseOleanCachePolicy::ReadOnlyPrebuilt(r) => {
                let target = match pre_path(io, r.as_str(), k.as_str()) {
                    Some(v) => v,
                    None => r,
                };
                return Self::load_dir(io, target.as_str(), tc, cl, k, false);
            }
            BaseOleanCachePolicy::PrebuiltOrCacheRoot {
                prebuilt_root: r,
                cache_root,
            } => {
                if let Some(pr) = r {
                    if let Some(t) = pre_path(io, pr.as_str(), k.as_str()) {
                        return Self::load_dir(io, t.as_str(), tc, cl, k, false);
                    }
                }
                cache_root
            }
            BaseOleanCachePolicy::CustomCacheRoot(c) => c,
        };
        let kdir = path_join(proot.as_str(), k.as_str());
        if ex(io, kdir.as_str()) {
            return Self::load_dir(io, kdir.as_str(), tc, cl, k, true);
        }
        let canon = match io.canonicalize(pdir) {
            Ok(v) => v,
            Err(e) => return Err(pe(E_SM, pdir, e.message.as_str())),
        };
        let mut sorted_names: Vec<String> = Vec::new();
        let mut mi: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant mi <= mods@.len(), decreases mods@.len() - mi))]
        while mi < mods.len() {
            sorted_names.push(concat_strs(&[mods[mi], ".lean"]));
            mi = mi + 1;
        }
        let mut si: usize = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                si <= sorted_names@.len() || sorted_names@.len() == 0,
            decreases if sorted_names@.len() > si { sorted_names@.len() - si } else { 0 },
        ))]
        while si < sorted_names.len() {
            #[cfg(verus_keep_ghost)]
            let n_before = sorted_names.len();
            let key = sorted_names[si].clone();
            let mut sj = si;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    sj <= si < sorted_names@.len(),
                    sorted_names@.len() == n_before,
                decreases sj,
            ))]
            while sj > 0 && key.as_str().as_bytes() < sorted_names[sj - 1].as_str().as_bytes() {
                let prev = sorted_names[sj - 1].clone();
                sorted_names[sj] = prev;
                sj = sj - 1;
            }
            sorted_names[sj] = key;
            si = si + 1;
        }
        let mut in_mem: Vec<(String, Vec<u8>)> = Vec::new();
        let mut ls: Vec<u64> = Vec::new();
        let mut hs: Vec<[u8; 32]> = Vec::new();
        let mut ri: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant ri <= sorted_names@.len(), decreases sorted_names@.len() - ri))]
        while ri < sorted_names.len() {
            let f = sorted_names[ri].as_str();
            let fp = path_join(canon.as_str(), f);
            let bytes = read_reg(io, fp.as_str(), MAX_OL, E_SM)?;
            ls.push(bytes.len() as u64);
            hs.push(blake3_hash_256(bytes.as_slice()));
            in_mem.push((f.to_owned(), bytes));
            ri = ri + 1;
        }
        let mut ns: Vec<&[u8]> = Vec::new();
        let mut nsi: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant nsi <= in_mem@.len(), decreases in_mem@.len() - nsi))]
        while nsi < in_mem.len() {
            ns.push(in_mem[nsi].0.as_str().as_bytes());
            nsi = nsi + 1;
        }
        let dm = match v_cold_slices(cl as u8, ns.as_slice(), ls.as_slice(), hs.as_slice()) {
            Ok(v) => v,
            Err(e) => return Err(sce(e)),
        };
        let work = create_ephemeral_dir(io, "bb")?;
        let res = Self::cold_build_inner(
            io,
            work.as_str(),
            tc,
            cl,
            k,
            proot.as_str(),
            kdir.as_str(),
            in_mem.as_slice(),
            dm,
        );
        safe_remove_private_tree(io, work.as_str());
        res
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn cold_build_inner<P: HostIoPort>(
        io: &P,
        work: &str,
        tc: &PinnedToolchain,
        cl: BaseOleanClosure,
        k: String,
        proot: &str,
        kdir: &str,
        in_mem: &[(String, Vec<u8>)],
        dm: u32,
    ) -> RRes<Self> {
        let src_s = create_private_subdir(io, work, "src", RW_DM)?;
        let out_d = create_private_subdir(io, work, "out", RW_DM)?;
        write_files_ro(io, src_s.as_str(), in_mem)?;
        set_mode_optb(io, src_s.as_str(), dm)?;
        let wave_count = cl.compile_wave_count();
        let mut wi: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant wi <= wave_count, decreases wave_count - wi))]
        while wi < wave_count {
            let wave = cl.compile_wave(wi);
            let mut specs: Vec<HostCmdSpec> = Vec::new();
            let mut j: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= wave@.len(), decreases wave@.len() - j))]
            while j < wave.len() {
                let m = wave[j];
                let mut cmd = HostCmdSpec::new(tc.lean_bin().to_owned());
                cmd.args.push("-R".to_owned());
                cmd.args.push(src_s.clone());
                cmd.args.push("-o".to_owned());
                cmd.args.push(path_join(
                    out_d.as_str(),
                    concat_strs(&[m, ".olean"]).as_str(),
                ));
                cmd.args.push(path_join(
                    src_s.as_str(),
                    concat_strs(&[m, ".lean"]).as_str(),
                ));
                let sub = concat_strs(&["s_", m]);
                let sp = prepare_scrubbed_tool(
                    io,
                    work,
                    sub.as_str(),
                    cmd,
                    tc,
                    &[out_d.as_str()],
                    COMP_MS,
                )?;
                specs.push(sp);
                j = j + 1;
            }
            let outs = io.run_cmds_parallel(specs.as_slice());
            let mut oi: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant oi <= outs@.len(), decreases outs@.len() - oi))]
            while oi < outs.len() {
                let m = if oi < wave.len() { wave[oi] } else { "mod" };
                let o = decode_cmd_result(&outs[oi], m)?;
                match v_comp(o.0, o.1) {
                    Ok(()) => {}
                    Err(_) => return Err(dn(E_CF, concat_strs(&[m, ": ", o.3.as_str()]))),
                }
                oi = oi + 1;
            }
            wi = wi + 1;
        }
        let mods = cl.modules();
        let mut ol: Vec<(String, Vec<u8>)> = Vec::new();
        let mut h: BTreeMap<String, String> = BTreeMap::new();
        let mut ss: Vec<String> = Vec::new();
        let mut bs: Vec<String> = Vec::new();
        let mut mi: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                mi <= mods@.len(),
                ss@.len() == mi,
                bs@.len() == mi,
            decreases mods@.len() - mi,
        ))]
        while mi < mods.len() {
            let f = concat_strs(&[mods[mi], ".olean"]);
            let fp = path_join(out_d.as_str(), f.as_str());
            let b = read_reg(io, fp.as_str(), MAX_OL, E_CF)?;
            let sh = sha256_hex(b.as_slice());
            ss.push(sh.clone());
            bs.push(b3h(b.as_slice()));
            let _old = h.insert(f.clone(), sh);
            ol.push((f, b));
            mi = mi + 1;
        }
        let mut sv: Vec<&[u8]> = Vec::new();
        let mut bv: Vec<&[u8]> = Vec::new();
        let mut ji: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant ji <= ss@.len(), ss@.len() == bs@.len(), decreases ss@.len() - ji))]
        while ji < ss.len() {
            sv.push(ss[ji].as_str().as_bytes());
            bv.push(bs[ji].as_str().as_bytes());
            ji = ji + 1;
        }
        let mj = encode_v2(tc, cl, sv.as_slice(), bv.as_slice())?;
        if let Err(e) = io.create_dir(proot, true, None) {
            return Err(pe(E_IO, proot, e.message.as_str()));
        }
        set_mode_optb(io, proot, RW_DM)?;
        let pid_s = u64_to_decimal_string(io.process_id() as u64);
        let seq_s = u64_to_decimal_string(io.next_temp_seq());
        let tmp_name = concat_strs(&[".s-", pid_s.as_str(), "-", seq_s.as_str()]);
        let tmp = match create_private_subdir(io, proot, tmp_name.as_str(), RW_DM) {
            Ok(v) => v,
            Err(e) => return Err(dn(E_IO, e.message)),
        };
        if let Err(e) = seal_dir(io, tmp.as_str(), ol.as_slice(), Some(mj.as_slice()), dm) {
            safe_remove_private_tree(io, tmp.as_str());
            return Err(e);
        }
        if io.rename(tmp.as_str(), kdir).is_err() {
            safe_remove_private_tree(io, tmp.as_str());
            chk(ex(io, kdir), E_IO)?;
        }
        let sd = create_ephemeral_dir(io, "bs")?;
        if let Err(e) = seal_dir(io, sd.as_str(), ol.as_slice(), None, dm) {
            safe_remove_private_tree(io, sd.as_str());
            return Err(e);
        }
        Ok(Self {
            staged_dir: sd,
            c: cl,
            k,
            s: BaseOleanStageSource::ColdBuilt,
            m: CoreBaseOleanStageMode::PrivateCopyFallback,
            h,
        })
    }
}
