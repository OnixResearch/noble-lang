pub use super::receipt::OptionBStatementAuthority;
use super::{custody::*, dn, er, op, receipt::VerificationDepth, runner::*, RRes};
use crate::pcc_elf::*;
pub use noble_pcc_elf_core::optb_stmt_core::OPTB_BASE_DECL_DIGEST_DOMAIN;
pub use noble_pcc_elf_core::tcb_parsers::pcc_elf_cli_core::optb_api::*;
use noble_pcc_elf_core::tcb_parsers::pcc_elf_cli_core::optb_codes::*;
use noble_verify_core::option_b_dag::{ByteListLayout as Bll, *};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, MetadataExt as _};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Display,
    fs,
    io::{BufRead as _, BufReader, Cursor, Read, Write},
    iter::once,
    path::{Path, PathBuf as Pb},
    process::{Command, Stdio},
    sync::Arc,
    thread,
};
type O<T> = Option<T>;
type V<T> = Vec<T>;
ta!(
    S = String, SS = &'static str, B3 = [u8; 32], Set = BTreeSet<u32>,
    Bnd = OptionBTargetBinding, Voe = VerifiedOptionBExport, Sef = SealedExportFile,
    Sa = OptionBStatementAuthority, Pbc = OptionBPinnedBaseClosure, Vd = VerificationDepth,
    Pol = OptionBSandboxPolicy, Ver = OptionBReplayVerdict, Val = OptionBExpectedDefValue,
    Dk = ExportDeclKind, Eph = EphemeralPrivateDir, Pr = PreflightReport, Dag = ExportDag,
    Ptc = PinnedToolchain, Sse = SealedSandboxExport, Seb = SandboxExportBytes, Ast = OptionBExprAst
);
pub type OptionBSandboxError = ReleaseDenial;
pub type OptionBExprAst = OptionBNoStdExprAst;
pub const PINNED_PERMITTED_AXIOM_MERKLE_PINS: [(SS, SS); 3] = NOSTD_AX_PINS;
pub const E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX: &str = "E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX";
pub_codes!(
    E_OPTB_UNBOUND_NONBASE_CONST,
    E_OPTB_EXPECTED_DEF_VALUE_MISMATCH,
    E_OPTB_TARGET_THEOREM_AST_MISMATCH,
    E_OPTB_SPEC_BINDING_DISCONNECTED,
    E_OPTB_SPEC_VERIFICATION_REQUIRED
);
const E_TM: SS = E_OPTB_TARGET_THEOREM_AST_MISMATCH;
const E_VM: SS = E_OPTB_EXPECTED_DEF_VALUE_MISMATCH;
const PINNED_OPTB_PERMITTED_AXIOM_PINS: [(&str, &str); 3] = [
    (
        "propext",
        "77115c3787d8c188655c50822fc428375203c68a7994b0518b4647d1bda5c3b9",
    ),
    (
        "Classical.choice",
        "f80d0ef30cc631cfc657a812c49d073954afbe264276404b6cba35279cecc59e",
    ),
    (
        "Quot.sound",
        "336782249e69f94a59b8ce5b0764cf5586d2bad7d9e178c273aa0836f04c003c",
    ),
];
fn ms<T, E: Display>(r: Result<T, E>, w: &str) -> RRes<T> {
    er(r, E_SET, w)
}
fn mse(e: Soe, m: impl Into<S>) -> ReleaseDenial {
    dn(e.error_code(), m)
}
fn jn<T>(h: thread::ScopedJoinHandle<'_, RRes<T>>) -> RRes<T> {
    h.join().unwrap_or_else(|_| Err(dn(E_RIO, "j")))
}
pub(super) fn set_mode_optb(p: &Path, m: u32) -> RRes<()> {
    set_mode_checked(p, m).map_err(|e| dn(E_SET, e.message))
}
#[derive(Debug)]
pub(super) struct EphemeralPrivateDir(Pb);
impl Drop for Eph {
    fn drop(&mut self) {
        safe_remove_private_tree(&self.0);
    }
}
impl Eph {
    pub(super) fn create(p: &str) -> RRes<Self> {
        Self::create_in(Path::new("/tmp"), p)
    }
    pub(super) fn create_in(root: &Path, p: &str) -> RRes<Self> {
        let d = create_unique_private_sandbox_root(root, &format!(".noble-optb-{p}"))
            .map_err(|e| dn(E_SET, e.message))?;
        fs::canonicalize(&d).map(Self).map_err(|e| {
            safe_remove_private_tree(&d);
            dn(E_SET, format!("{e}"))
        })
    }
    pub(super) fn path(&self) -> &Path {
        &self.0
    }
}
pub(super) fn safe_remove_private_tree(root: &Path) {
    fn rm(p: &Path, d: u16) {
        let Ok(m) = fs::symlink_metadata(p) else {
            return;
        };
        if !m.is_dir() {
            let _ = fs::remove_file(p);
            return;
        }
        let _ = set_mode_checked(p, 0o700);
        if d < 256 {
            if let Ok(es) = fs::read_dir(p) {
                es.flatten().for_each(|e| rm(&e.path(), d + 1));
            }
        }
        let _ = fs::remove_dir(p);
    }
    rm(root, 0);
}
pub(super) fn create_private_subdir(par: &Path, nm: &str, mode: u32) -> RRes<Pb> {
    let (d, mut b) = (par.join(nm), fs::DirBuilder::new());
    #[cfg(unix)]
    b.mode(mode);
    ms(b.create(&d), "mk")?;
    Ok(d)
}
fn canonicalize_preserving_multicall_name(path: &Path) -> RRes<Pb> {
    let mut c = path.to_path_buf();
    for _ in 0..MC_HOPS {
        if !ms(fs::symlink_metadata(&c), "l")?.file_type().is_symlink() {
            break;
        }
        let n = c
            .parent()
            .unwrap_or(Path::new("/"))
            .join(ms(fs::read_link(&c), "rl")?);
        if n.file_name()
            .and_then(|x| x.to_str())
            .is_some_and(|s| is_mc(s.as_bytes()))
        {
            return Ok(
                ms(fs::canonicalize(op(c.parent(), E_SET, "p")?), "c")?.join(op(
                    c.file_name(),
                    E_SET,
                    "n",
                )?),
            );
        }
        c = n;
    }
    ms(fs::canonicalize(&c), "c")
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::option_b_sandbox::OptionBSandboxPolicy as P; fn f() -> P { P { cpu_seconds_cap: todo!(), wall_timeout_ms: todo!(), max_export_bytes: todo!(), caps: todo!(), diag: todo!(), bins: todo!() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBSandboxPolicy {
    cpu_seconds_cap: u64,
    wall_timeout_ms: u64,
    max_export_bytes: usize,
    caps: [u64; 4],
    diag: usize,
    bins: [Pb; 4],
}
impl Pol {
    pub fn default_hardened() -> RRes<Self> {
        let p = |b| Path::new(SW_BIN).join(b);
        let sw = |b| ms(fs::canonicalize(p(b)), b);
        Ok(Self {
            cpu_seconds_cap: DEF_CPU,
            wall_timeout_ms: DEF_WALL,
            max_export_bytes: DEF_EXP,
            caps: DEF_CAPS,
            diag: DEF_DIAG,
            bins: [
                sw("bwrap")?,
                sw("prlimit")?,
                sw("sh")?,
                canonicalize_preserving_multicall_name(&p("cat"))?,
            ],
        })
    }
    fn upd(&self, f: impl FnOnce(&mut Self)) -> RRes<Self> {
        let mut o = self.clone();
        f(&mut o);
        v_res_lim(
            o.cpu_seconds_cap,
            o.caps,
            o.wall_timeout_ms,
            o.max_export_bytes,
        )
        .map_err(|e| mse(e, "lim"))?;
        Ok(o)
    }
    pub fn with_quotas(&self, cpu: u64, as_b: u64, wall_ms: u64, max_exp: usize) -> RRes<Self> {
        self.upd(|o| {
            (
                o.cpu_seconds_cap,
                o.caps[0],
                o.wall_timeout_ms,
                o.max_export_bytes,
            ) = (cpu, as_b, wall_ms, max_exp)
        })
    }
    pub fn with_hardened_limits(&self, nproc: u64, work: u64, out: u64) -> RRes<Self> {
        self.upd(|o| (o.caps[1], o.caps[2], o.caps[3]) = (nproc, work, out))
    }
}
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct PreflightReport {
    checked_bytes: usize,
    line_count: usize,
    preflight_blake3: S,
    #[serde(skip)]
    preflight_blake3_bytes: B3,
}
impl Pr {
    getters!(copy [checked_bytes, line_count]: usize; str [preflight_blake3_hex => preflight_blake3]; cref [preflight_blake3 => preflight_blake3_bytes]: B3;);
}
fn is_reg(m: &fs::Metadata) -> bool {
    !m.file_type().is_symlink() && m.file_type().is_file()
}
pub fn preflight_check_option_b_lean_source(s: &str) -> RRes<Pr> {
    let (w, d) = v_pre(s.as_bytes()).map_err(|r| {
        let st = || s[r.tok_start..r.tok_end].replace(['«', '»'], "");
        let tok: S = match r.fmt_tag {
            0 => PRE_LBL[r.label_idx].into(),
            1 => format!("{}{}", PRE_LBL[r.label_idx], st()),
            _ => st(),
        };
        dn(
            E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX,
            format!("`{tok}` at line {}, column {}", r.line, r.col),
        )
    })?;
    Ok(Pr {
        checked_bytes: w.checked_bytes(),
        line_count: w.line_count(),
        preflight_blake3: bytes_to_hex(&d),
        preflight_blake3_bytes: d,
    })
}
#[derive(Clone, Debug)]
pub struct SealedExportFile(Arc<Eph>, Pb, B3, u64, O<(u64, u64)>);
impl PartialEq for Sef {
    fn eq(&self, o: &Self) -> bool {
        (self.2, self.3) == (o.2, o.3)
    }
}
impl Eq for Sef {}
impl Sef {
    pub fn path_verified(&self) -> RRes<&Path> {
        let m = er(fs::symlink_metadata(&self.1), E_SEAL, "l")?;
        let (mut oi, mut md) = (true, 0o400u32);
        #[cfg(unix)]
        if let Some((d, i)) = self.4 {
            (oi, md) = (m.dev() == d && m.ino() == i, m.mode());
        }
        v_smeta(
            is_reg(&m),
            self.1.starts_with(self.0.path()),
            m.len(),
            self.3,
            oi,
            md,
            0o400,
        )
        .map_err(|_| dn(E_SEAL, "a"))?;
        Ok(&self.1)
    }
    pub fn open_verified(&self) -> RRes<fs::File> {
        er(fs::File::open(self.path_verified()?), E_SEAL, "o")
    }
    getters!(copy [export_blake3 => 2]: B3; copy [byte_len => 3]: u64;);
    pub(super) fn from_reader<R: Read>(mut r: R, max: usize) -> RRes<Self> {
        let dir = Eph::create("sealed-export")?;
        let path = dir.path().join("export.ndjson");
        let mut f = ms(
            fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&path),
            "s",
        )?;
        let (mut h, mut n, mut buf) = (blake3::Hasher::new(), 0u64, vec![0u8; 64 << 10]);
        loop {
            let k = er(r.read(&mut buf), E_ESC, "s")?;
            if k == 0 {
                break;
            }
            n = n.saturating_add(k as u64);
            ensure_dn!(n <= max as u64, E_QUOTA, ">{max}");
            h.update(&buf[..k]);
            er(f.write_all(&buf[..k]), E_ESC, "s")?;
        }
        drop(f);
        set_mode_optb(&path, 0o400)?;
        set_mode_optb(dir.path(), 0o500)?;
        let m = er(fs::symlink_metadata(&path), E_SEAL, "l")?;
        #[cfg(unix)]
        let (id, mode) = (Some((m.dev(), m.ino())), m.mode());
        #[cfg(not(unix))]
        let (id, mode) = (None, 0o400u32);
        let b3 = *h.finalize().as_bytes();
        let sw: Sow = v_seal(
            [n, max as u64, m.len()],
            [is_reg(&m), path.starts_with(dir.path()), true],
            mode,
            b3,
        )
        .map_err(|e| mse(e, "e"))?;
        Ok(Self(
            Arc::new(dir),
            path,
            sw.export_blake3(),
            sw.byte_len(),
            id,
        ))
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedSandboxExport(Sef);
impl Sse {
    getters!(ref [sealed_export => 0]: Sef; copy [export_blake3 => 0.2]: B3; copy [byte_len => 0.3]: u64;);
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SandboxExportBytes(V<u8>, B3);
impl Seb {
    getters!(slice [raw_ndjson => 0]: u8; copy [export_blake3 => 1]: B3;);
}
fn audit_single_file(d: &Path, exp: &str, max: u64, rlim: bool, l: &str) -> RRes<Pb> {
    let (mut fd, mut cnt) = (None, 0usize);
    for e in er(fs::read_dir(d), E_CROSS, l)? {
        cnt = cnt.saturating_add(1);
        if cnt > 1 {
            break;
        }
        let e = er(e, E_CROSS, l)?;
        let p = e.path();
        let m = er(fs::symlink_metadata(&p), E_CROSS, "l")?;
        fd = Some((p, is_reg(&m), e.file_name().to_str() == Some(exp), m.len()));
    }
    let (p, reg, nm, len) = fd.unwrap_or_else(|| (Pb::new(), false, false, 0));
    let _w: Sow = v_cross(cnt, [reg, nm, false, rlim], len, max, [0; 32]).map_err(|e| mse(e, l))?;
    Ok(p)
}
pub fn validate_crossing_output_dir(d: &Path, max: usize) -> RRes<V<u8>> {
    let (mx, mut raw) = (max as u64, vec![]);
    let p = audit_single_file(d, "export.ndjson", mx, false, "c")?;
    er(
        er(fs::File::open(&p), E_CROSS, "o")?
            .take(mx + 1)
            .read_to_end(&mut raw),
        E_CROSS,
        "r",
    )?;
    let _w: Sow = v_cross(1, [true, true, true, false], raw.len() as u64, mx, [0; 32])
        .map_err(|e| mse(e, "c"))?;
    Ok(raw)
}
fn open_bpf(bpf: &Path) -> RRes<Stdio> {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        if !bpf.exists() {
            ms(fs::write(bpf, seccomp_bpf()), "b")?;
            set_mode_optb(bpf, 0o400)?;
        }
        Ok(Stdio::from(ms(fs::File::open(bpf), "b")?))
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        let _ = bpf;
        Err(dn(E_SECCOMP, "linux x86_64"))
    }
}
fn run_bwrap_stage(
    mut cmd: Command,
    bpf: &Path,
    el: &mut u64,
    wall: u64,
    me: usize,
    cap: O<usize>,
    l: SS,
) -> RRes<O<Sef>> {
    let mut ch = ms(
        cmd.stdin(open_bpf(bpf)?)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn(),
        l,
    )?;
    let (so, se) = (
        op(ch.stdout.take(), E_SET, "o")?,
        op(ch.stderr.take(), E_SET, "e")?,
    );
    let mut oh = Some(thread::spawn(move || -> RRes<(O<Sef>, V<u8>)> {
        if let Some(m) = cap {
            return Ok((Some(Sef::from_reader(so, m)?), vec![]));
        }
        let mut b = vec![];
        er(so.take(me as u64 + 1).read_to_end(&mut b), E_ESC, l)?;
        ensure_dn!(b.len() <= me, E_RLIM, ">{me}");
        Ok((None, b))
    }));
    let mut eh = Some(spawn_bounded_reader(se, me));
    let st = wait_child_bounded(&mut ch, el, wall, E_RLIM, E_ESC, l, || {
        join_opt(&mut oh);
        join_opt(&mut eh);
    })?;
    let eb = join_bounded_pipe(op(eh.take(), E_ESC, "e")?, E_ESC, E_RLIM, l, "e", me)
        .inspect_err(|_| join_opt(&mut oh))?;
    let res = op(oh.take(), E_ESC, "o")?
        .join()
        .map_err(|_| dn(E_ESC, l))?;
    let code = st.code();
    let (hq, ho, dg, b3, bl) = match &res {
        Ok((Some(s), _)) => (false, false, S::from_utf8_lossy(&eb).into_owned(), s.2, s.3),
        Ok((None, ob)) => (
            false,
            false,
            format!("{}\n{}", S::from_utf8_lossy(ob), S::from_utf8_lossy(&eb)),
            [0; 32],
            0,
        ),
        Err(d) => (
            d.code == E_QUOTA,
            d.code != E_QUOTA,
            S::from_utf8_lossy(&eb).into_owned(),
            [0; 32],
            0,
        ),
    };
    let fl = [cap.is_some(), st.success(), hq, ho];
    match (v_exit(fl, code, dg.as_bytes(), b3, bl), res) {
        (Ok(_), Ok((s, _))) => Ok(s),
        (Err(Soe::ExportQuotaExceeded), Err(d)) => Err(d),
        (Err(Soe::SandboxEscapeOrFailed), Err(d)) if st.success() => Err(d),
        (Err(e), _) => Err(mse(e, format!("{l} ({code:?}): {dg}"))),
        (_, Err(d)) => Err(d),
    }
}
pub fn elaborate_and_export_in_sandbox_sealed(
    p: &Pol,
    tc: &Ptc,
    mn: &str,
    src: &str,
    roots: &[&str],
    base: O<&Path>,
) -> RRes<Sse> {
    let pre = preflight_check_option_b_lean_source(src)?;
    for r in roots {
        v_id(r.as_bytes(), true).map_err(|_| dn(E_IID, *r))?;
    }
    let cb = base.map(|d| ms(fs::canonicalize(d), "b")).transpose()?;
    let q = [
        p.cpu_seconds_cap,
        p.wall_timeout_ms,
        p.max_export_bytes as u64,
    ];
    let sp = v_plan(
        mn.as_bytes(),
        [!roots.is_empty(), cb.is_some()],
        seccomp_bpf().len(),
        q,
        p.caps,
        pre.preflight_blake3_bytes,
    )
    .map_err(|e| mse(e, mn))?;
    let (cl, ce) = (
        ms(fs::canonicalize(tc.lean_bin()), "l")?,
        ms(fs::canonicalize(tc.leanexport_bin()), "e")?,
    );
    let (eph, bd) = (Eph::create("sandbox")?, op(cl.parent(), E_SET, "p")?);
    let (sr, ind, wkd) = (
        op(bd.parent(), E_SET, "s")?,
        create_private_subdir(eph.path(), "input", 0o700)?,
        create_private_subdir(eph.path(), "work", 0o700)?,
    );
    let (ml, mo) = (format!("{mn}.lean"), format!("{mn}.olean"));
    let sf = ind.join(&ml);
    ms(fs::write(&sf, src.as_bytes()), "s")?;
    set_mode_optb(&sf, FM)?;
    set_mode_optb(&ind, DM)?;
    let (bpf, mut ems) = (eph.path().join("seccomp.bpf"), 0);
    let mk = |rs: &Path, rd: &str, fsz: u64, rw: O<&Path>, oc: O<u64>| {
        let mut c = Command::new(&p.bins[0]);
        c.env_clear().args(BW_BASE.split_whitespace());
        for (fl, dir, dst) in [
            ("--ro-bind", cb.as_deref(), "/base"),
            ("--bind", rw, "/work"),
            ("--ro-bind", Some(rs), rd),
        ] {
            if let Some(d) = dir {
                c.args([fl]).arg(d).arg(dst);
            }
        }
        c.args(BW_PD)
            .arg(sp.tmp_b.to_string())
            .args(BW_TE)
            .arg(sp.lp);
        for (k, v) in [("PATH", bd), ("LEAN_SYSROOT", sr)] {
            c.args(["--setenv", k]).arg(v);
        }
        if let Some(sz) = oc {
            c.args(["--size", &sz.to_string(), "--tmpfs", "/out"]);
        }
        let pl = format!(
            "--cpu={} --as={} --fsize={fsz} --nproc={} --nofile=256 --",
            sp.cpu, sp.as_b, sp.nproc
        );
        c.arg("--").arg(&p.bins[1]).args(pl.split_whitespace());
        c
    };
    let mut run = |c, t, cap, l| run_bwrap_stage(c, &bpf, &mut ems, t, p.diag, cap, l);
    let mut c1 = mk(&ind, "/in", sp.s1_fsz, Some(&wkd), None);
    c1.arg(&cl)
        .args(format!("-j 1 -R /in -o /work/{mo} /in/{ml}").split_whitespace());
    run(c1, sp.s1_ms, None, "s1")?;
    set_mode_optb(&audit_single_file(&wkd, &mo, sp.s1_fsz, true, "s1")?, FM)?;
    set_mode_optb(&wkd, DM)?;
    let mut c2 = mk(&wkd, "/work", sp.s2_fsz, None, Some(sp.out_b));
    c2.arg(&p.bins[2])
        .args(["-eu", "-c", S2_SH, "e"])
        .args([ce.as_os_str(), p.bins[3].as_os_str()])
        .arg(mn)
        .args(roots);
    Ok(SealedSandboxExport(op(
        run(c2, sp.s2_ms, Some(sp.max_e), "s2")?,
        E_ESC,
        "e",
    )?))
}
pub fn elaborate_and_export_in_sandbox(
    p: &Pol,
    tc: &Ptc,
    mn: &str,
    src: &str,
    roots: &[&str],
    base: O<&Path>,
) -> RRes<Seb> {
    let s = elaborate_and_export_in_sandbox_sealed(p, tc, mn, src, roots, base)?;
    let mut raw = vec![];
    er(s.0.open_verified()?.read_to_end(&mut raw), E_SEAL, "r")?;
    Ok(SandboxExportBytes(raw, s.export_blake3()))
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBExpectedDefValue {
    ExactDefValueAst(Ast),
    ByteListMatchingBlake3 {
        is_chunked_list: bool,
        expected_blake3: B3,
        expected_len: usize,
    },
    CompanionTheoremAst(Ast),
    BehavioralSpecAstDigest {
        expected_ast_blake3: B3,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBExpectedDef {
    pub name: S,
    pub expected: Val,
}
impl OptionBExpectedDef {
    pub fn new(name: impl Into<S>, expected: Val) -> Self {
        Self {
            name: name.into(),
            expected,
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBTargetBinding {
    pub spec_id: B3,
    pub contract_id: B3,
    pub abi_id: B3,
    pub candidate_ssa_blake3: B3,
    pub artifact_blake3: B3,
    pub theorem_name: S,
    pub expected_defs: V<OptionBExpectedDef>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBPinnedBaseClosure(SS, BTreeMap<S, B3>, BTreeMap<S, B3>, V<S>);
impl Pbc {
    pub fn compiled_in_noble_base_defs() -> Self {
        Self::from_pins(NBD_ID, NBD_REQ, NBD_ALW, &["NobleBaseDefs"])
    }
    pub fn compiled_in_store_world() -> Self {
        Self::from_pins(SW_ID, SW_REQ, SW_ALW, &[])
    }
    fn from_pins(id: SS, req: SS, extra: SS, ens: &[&str]) -> Self {
        let parse = |tbl: SS| {
            let (tb, mut cur, mut pf, mut pl, mut kb, mut o) =
                (tbl.as_bytes(), 0, [0; PK_LEN], 0, [0; PK_LEN], vec![]);
            while let Ok(Some(ent)) = next_pin(tb, cur, &mut pf, &mut pl, &mut kb) {
                o.push((
                    S::from_utf8(kb[..ent.key_len].to_vec()).unwrap_or_default(),
                    ent.digest,
                ));
                cur = ent.next_cursor;
            }
            o.into_iter()
        };
        let ax = PINNED_OPTB_PERMITTED_AXIOM_PINS.into_iter().map(|(k, h)| {
            let r = dec_hex32(h.as_bytes());
            assert!(r.is_ok());
            (k.into(), r.unwrap_or([0; 32]))
        });
        let ns: V<S> = PROT_NS
            .into_iter()
            .chain(ens.iter().copied())
            .map(str::to_string)
            .collect();
        assert_eq!(ns.len(), exp_prot_n(ens.len()));
        Self(
            id,
            parse(req).collect(),
            parse(CORE_PR).chain(ax).chain(parse(extra)).collect(),
            ns,
        )
    }
    pub fn closure_blake3(&self) -> B3 {
        let mut h = crate::HashBuf::new(BC_DOM);
        h.cstr(self.0);
        for m in [&self.1, &self.2] {
            h.u64(m.len() as u64);
            h.kv_map(m, false);
        }
        h.u64(self.3.len() as u64);
        self.3.iter().for_each(|p| h.cstr(p));
        h.bytes()
    }
    getters!(copy [closure_id => 0]: SS; slice [protected_namespace_prefixes => 3]: S;);
    pub fn required_decl_count(&self) -> usize {
        self.1.len()
    }
    pub fn allowed_base_decl_count(&self) -> usize {
        self.2.len()
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
struct Meta(V<S>, Bnd, Vd, Sa);
macro_rules! meta_get {
    () => { getters!(slice [axioms => m.0]: S; ref [binding => m.1]: Bnd; copy [verification_depth => m.2]: Vd; copy [statement_authority => m.3]: Sa;); };
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::option_b_sandbox::VerifiedOptionBExport as V; fn f() -> V { V { s: todo!(), base_closure_blake3: todo!(), t: todo!(), c: todo!(), f: todo!(), m: todo!() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedOptionBExport {
    s: SealedExportFile,
    base_closure_blake3: [u8; 32],
    t: B3,
    c: (usize, usize),
    f: S,
    m: Meta,
}
impl Voe {
    meta_get!();
    getters!(
        copy [dag_decl_count => c.0, dag_top_level_decl_count => c.1]: usize;
        ref [sealed_export => s]: Sef;
        copy [export_blake3 => s.2, base_closure_blake3, target_theorem_ast_blake3 => t]: B3;
        str [format_version => f];
    );
}
fn me<T>(r: Result<T, OptionBNoStdError>) -> RRes<T> {
    r.map_err(|e| dn(map_err(e.code), e.message))
}
fn parse_dag<R: Read>(reader: R) -> RRes<Dag> {
    let (mut dag, mut r, mut buf, mut ln, mut any) = (
        Dag::new_empty(),
        BufReader::with_capacity(64 << 10, reader),
        V::with_capacity(4096),
        0,
        false,
    );
    let lim = MAX_OPTB_NDJSON_LINE_BYTES as u64 + 1;
    while {
        buf.clear();
        er((&mut r).take(lim).read_until(b'\n', &mut buf), E_EXP, "l")? > 0
    } {
        ln += 1;
        v_line(buf.len()).map_err(|e| mse(e, format!("L{ln} byte limit")))?;
        any |= me(dag.ingest_ndjson_line(&buf, ln))?;
    }
    v_nonempty(any).map_err(|e| mse(e, "e"))?;
    Ok(dag)
}
fn req_decl<'a>(dag: &'a Dag, nm: &str, want: O<Dk>) -> RRes<(u32, &'a ExportDecl)> {
    let is_t = want == Some(Dk::Thm);
    let hit = dag.names().lookup_dotted(nm).and_then(|k| {
        dag.get_decl(k)
            .filter(|d| want.is_none_or(|w| d.kind == w))
            .map(|d| (k, d))
    });
    let (k, d) = hit.ok_or_else(|| dn(if is_t { E_THM } else { E_BIND }, nm))?;
    v_mono(d.level_params.len(), is_t).map_err(|_| dn(if is_t { E_PTHM } else { E_BIND }, nm))?;
    Ok((k, d))
}
fn req_def<'a>(dag: &'a Dag, nm: &str) -> RRes<(u32, &'a ExportDecl, u64)> {
    let (k, d) = req_decl(dag, nm, Some(Dk::Def))?;
    Ok((k, d, op(d.value_expr, E_BIND, nm)?))
}
fn in_prelude(dag: &Dag, id: u32) -> bool {
    PREL_NS
        .iter()
        .any(|p| dag.names().in_protected_namespace(id, p))
}
fn is_nb(dag: &Dag, d: u32, auth: &Set) -> bool {
    !auth.contains(&d) && (dag.decls().contains_key(&d) || !in_prelude(dag, d))
}
fn edeps(dag: &Dag, root: u64) -> RRes<Set> {
    let mut deps = BTreeSet::new();
    me(dag.collect_expr_deps_public(root, &mut deps))?;
    Ok(deps)
}
pub fn compute_pinned_base_decl_digest(raw: &[u8], nm: &str) -> RRes<B3> {
    me(parse_dag(Cursor::new(raw))?.compute_transitive_decl_digest(nm))
}
fn is_c(e: &Ast, s: &str) -> bool {
    matches!(e, Ast::Const(n) if n == s)
}
fn spine(mut e: &Ast) -> (&Ast, V<&Ast>) {
    let mut a = V::with_capacity(16);
    while let Ast::App(f, x) = e {
        if a.len() >= SPINE_MAX {
            break;
        }
        a.push(&**x);
        e = f;
    }
    a.reverse();
    (e, a)
}
fn eq_sides(mut e: &Ast) -> O<(&Ast, &Ast)> {
    while let Ast::ForallE { ty: _, body } = e {
        e = body;
    }
    let (h, a) = spine(e);
    is_eq_ar(is_c(h, "Eq"), a.len()).then(|| (a[1], a[2]))
}
pub fn optb_all_consts(e: &Ast, mut p: impl FnMut(&str) -> bool) -> bool {
    use OptionBNoStdExprAst::*;
    let mut st = vec![e];
    while let Some(c) = st.pop() {
        match c {
            Const(n) | ConstLevels(n, _) => {
                if !p(n) {
                    return false;
                }
            }
            App(f, a) | Lam { ty: f, body: a } | ForallE { ty: f, body: a } => {
                st.extend([&**f, &**a])
            }
            LetE { ty, val, body } => st.extend([&**ty, &**val, &**body]),
            Proj {
                type_name: n,
                idx: _,
                struct_expr: s,
            } => {
                if !p(n) {
                    return false;
                }
                st.push(s);
            }
            BVar(_) | Sort(_) | NatVal(_) | StrVal(_) => {}
        }
    }
    true
}
fn companion_bound<'a>(ast: &'a Ast, pr: &Ast, d: &Dag, au: &Set) -> Set {
    let (ns, mut o) = (d.names(), BTreeSet::new());
    let ob =
        |e: &Ast| optb_all_consts(e, |n| ns.lookup_dotted(n).is_some_and(|k| !is_nb(d, k, au)));
    let mut rec = |n: &str| o.extend(ns.lookup_dotted(n).filter(|k| !au.contains(k)));
    if let Some((l, r)) = eq_sides(ast) {
        if let Some(Ast::Const(c)) = [(l, r), (r, l)]
            .into_iter()
            .find_map(|(x, y)| ob(y).then_some(x))
        {
            rec(c);
        }
        return o;
    }
    let (h, a) = spine(ast);
    let nl = optb_all_consts(pr, |n| n != SW_INC && n != SW_LC);
    if is_c(h, "And") && a.len() == 2 && nl {
        let nil = Ast::app(Ast::Const("List.nil".into()), Ast::Const(SW_LE.into()));
        let chk = |e: &'a Ast, nm: &str, ar| -> O<(&'a str, &'a Ast)> {
            let (l, r) = eq_sides(e)?;
            let ((lh, la), (rh, ra)) = (spine(l), spine(r));
            let ok = is_sw_eq(
                [
                    is_c(lh, nm),
                    lh == rh,
                    la.get(1) == Some(&&nil),
                    la.get(1..) == ra.get(1..),
                ],
                [la.len(), ra.len(), ar],
            );
            match la.first() {
                Some(Ast::Const(c)) if ok => Some((c, ra[0])),
                _ => None,
            }
        };
        if let (Some((c1, r1)), Some((c2, r2))) = (chk(a[0], SW_EV, 7), chk(a[1], SW_SB, 3)) {
            if v_comp_and(true, 2, nl, c1 == c2, r1 == r2, ob(r1)) {
                rec(c1);
            }
        }
    }
    o
}
fn verify_dag_pins(d: &Dag, pb: &Pbc) -> RRes<ExportDeclDigestCtx> {
    let (ns, ds, z, mut ctx) = (d.names(), d.decls(), [0u8; 32], ExportDeclDigestCtx::new());
    let mut dig = |k| Ok(me(d.compute_transitive_decl_digest_with_detail(k, &mut ctx, 0))?.0);
    for &ax in d.axioms() {
        let nm = ns.display(ax);
        let exp = pb.1.get(&nm).or_else(|| pb.2.get(&nm));
        let act = if exp.is_some() { dig(ax)? } else { z };
        v_ax_pin(
            nm.as_bytes(),
            exp.is_some(),
            &act,
            &exp.copied().unwrap_or(z),
        )
        .map_err(|e| mse(e, &nm))?;
    }
    for (req, m) in [(true, &pb.1), (false, &pb.2)] {
        for (nm, exp) in m {
            let ko = ns.lookup_dotted(nm).filter(|k| ds.contains_key(k));
            v_base_pin(req, ko.is_some(), &ko.map_or(Ok(z), &mut dig)?, exp)
                .map_err(|e| mse(e, nm))?;
        }
    }
    for &k in ds.keys() {
        let ip = pb.3.iter().any(|p| ns.in_protected_namespace(k, p));
        v_prot_ns(ip, ctx.authorized.contains(&k)).map_err(|e| mse(e, ns.display(k)))?;
    }
    Ok(ctx)
}
pub(super) enum Statement<'a> {
    External(&'a Bnd, &'a Ast),
    Consumer(&'a super::option_b_stmt_builder::ConsumerBuiltObligation),
}
fn verify_sealed(s: &Sef, st: Statement<'_>, pb: &Pbc) -> RRes<Voe> {
    use OptionBExpectedDefValue::*;
    let (b, pr, au, dp) = match st {
        Statement::External(b, p) => (b, p, Sa::LegacyCallerSupplied, Vd::StatementChecked),
        Statement::Consumer(c) => (
            c.binding(),
            c.expected_theorem_ast(),
            c.authority(),
            c.depth(),
        ),
    };
    let has_art = b.expected_defs.iter().any(|d| {
        matches!(
            d.expected,
            ByteListMatchingBlake3 { expected_blake3: h, is_chunked_list: _, expected_len: _ } if h == b.artifact_blake3
        )
    });
    validate_artifact_byte_binding(has_art).map_err(|_| dn(E_MAD, "a"))?;
    let d = parse_dag(s.open_verified()?)?;
    let fv: S = op(d.format_version(), E_EXP, "v")?.into();
    let bs = verify_dag_pins(&d, pb)?.authorized;
    let (ns, ds) = (d.names(), d.decls());
    let nb = |id| {
        Ok(edeps(&d, id)?
            .into_iter()
            .filter(|&x| is_nb(&d, x, &bs))
            .collect::<Set>())
    };
    let (cn, ex) = (au == Sa::ConsumerGenerated, |id, a: &Ast| {
        me(d.verify_exact_ast_public(id, a, E_PROP))
    });
    let ax = RELEASE_PERMITTED_AXIOMS
        .iter()
        .filter(|a| ns.lookup_dotted(a).is_some_and(|i| d.axioms().contains(&i)))
        .map(|a| (*a).into())
        .collect();
    let (_, thm) = req_decl(&d, &b.theorem_name, Some(Dk::Thm))?;
    ex(thm.type_expr, pr).map_err(|e| if cn { dn(E_TM, e.message) } else { e })?;
    let tb = me(d.expr_merkle_digest(thm.type_expr))?;
    let cp = |rs: &[u64], l: &str| -> RRes<()> {
        let (mut vi, mut q) = (BTreeSet::new(), rs.to_vec());
        while let Some(id) = q.pop() {
            for p in edeps(&d, id)?
                .into_iter()
                .filter(|x| !bs.contains(x) && ds.contains_key(x))
            {
                v_prel_iso(in_prelude(&d, p))
                    .map_err(|e| mse(e, format!("{} in {l}", ns.display(p))))?;
                for n in once(p).chain(d.inductive_siblings(p).into_iter().flatten().copied()) {
                    if let (true, Some(x)) = (vi.insert(n), ds.get(&n)) {
                        q.push(x.type_expr);
                        q.extend(x.value_expr);
                    }
                }
            }
        }
        Ok(())
    };
    cp(&[thm.type_expr], &b.theorem_name)?;
    for (idn, h) in BIND_DEFS.into_iter().zip([
        &b.spec_id,
        &b.contract_id,
        &b.abi_id,
        &b.candidate_ssa_blake3,
        &b.artifact_blake3,
    ]) {
        let (_, _, vid) = req_def(&d, idn)?;
        let act = match d.get_expr(me(d.strip_mdata_id(vid))?) {
            Some(ExportExpr::Lit(ExportLit::StrVal(a))) => a.as_bytes(),
            _ => b"",
        };
        v_bhex(act, h).map_err(|e| mse(e, idn))?;
    }
    let (mut vb, mut ev, mut sd) = (BTreeSet::new(), vec![], vec![]);
    for OptionBExpectedDef { name, expected } in &b.expected_defs {
        let n = name.as_str();
        let mut add = |k, rs: &[u64], id: O<u64>, co| -> RRes<()> {
            cp(rs, n)?;
            vb.extend(k);
            ev.extend(id.map(|i| (n, i, co)));
            Ok(())
        };
        match expected {
            ExactDefValueAst(a) => {
                let (k, x, v) = req_def(&d, n)?;
                ex(v, a).map_err(|e| dn(E_VM, format!("{n}: {}", e.message)))?;
                add(Some(k), &[x.type_expr, v], Some(v), false)?;
            }
            ByteListMatchingBlake3 {
                is_chunked_list: c,
                expected_blake3: h,
                expected_len: l,
            } => {
                let (k, x, v) = req_def(&d, n)?;
                let lay = if *c { Bll::ChunkedListU8 } else { Bll::FlatU8 };
                let dec = me(d.decode_bytes_def_with_base(n, lay, &bs))?;
                add(Some(k), &[x.type_expr, v], None, false)?;
                v_blist(dec.len() == *l, *blake3::hash(&dec).as_bytes() == *h)
                    .map_err(|_| dn(E_BIND, n))?;
            }
            CompanionTheoremAst(a) => {
                let (k, ct) = req_decl(&d, n, Some(Dk::Thm))?;
                ex(ct.type_expr, a)?;
                add(Some(k), &[ct.type_expr], Some(ct.type_expr), false)?;
                vb.extend(companion_bound(a, pr, &d, &bs));
            }
            BehavioralSpecAstDigest {
                expected_ast_blake3: h,
            } => {
                let (k, x) = req_decl(&d, n, None)?;
                let (tag, has_nb, dig_id) = match (x.kind, x.value_expr) {
                    (Dk::Def, Some(v)) => (
                        0u8,
                        !nb(x.type_expr)?.is_empty() || !nb(v)?.is_empty(),
                        Some(v),
                    ),
                    (Dk::Thm, _) => (1u8, false, Some(x.type_expr)),
                    _ => (2u8, false, None),
                };
                let eq = dig_id.map_or(Ok(false), |id| Ok(me(d.expr_merkle_digest(id))? == *h))?;
                if v_bspec(cn, tag, x.value_expr.is_some(), has_nb, eq).map_err(|e| mse(e, n))? {
                    let v = op(x.value_expr, E_BIND, n)?;
                    add(Some(k), &[x.type_expr, v], Some(v), false)?;
                    ev.push((n, x.type_expr, false));
                    sd.push((n, k));
                } else {
                    add(None, &[x.type_expr], Some(x.type_expr), true)?;
                }
            }
        }
    }
    let tn = nb(thm.type_expr)?;
    let cb = |rf: &Set, ow: &str| {
        rf.iter().try_for_each(|&x| {
            v_nb(vb.contains(&x)).map_err(|e| mse(e, format!("{ow}->{}", ns.display(x))))
        })
    };
    cb(&tn, &b.theorem_name)?;
    for (n, id, co) in ev {
        let r = nb(id)?;
        cb(&r, n)?;
        v_conn(co, r.iter().any(|x| tn.contains(x))).map_err(|e| mse(e, n))?;
    }
    for (sn, sk) in sd {
        v_conn(true, tn.contains(&sk)).map_err(|e| mse(e, sn))?;
    }
    Ok(Voe {
        s: s.clone(),
        base_closure_blake3: pb.closure_blake3(),
        t: tb,
        c: (ds.len(), d.top_level_decl_count()),
        f: fv,
        m: Meta(ax, b.clone(), dp, au),
    })
}
pub fn verify_option_b_export_file(s: &Sef, b: &Bnd, p: &Ast, pb: &Pbc) -> RRes<Voe> {
    verify_sealed(s, Statement::External(b, p), pb)
}
pub fn verify_option_b_export_reader<R: Read>(
    r: R,
    max: usize,
    b: &Bnd,
    p: &Ast,
    pb: &Pbc,
) -> RRes<Voe> {
    verify_sealed(&Sef::from_reader(r, max)?, Statement::External(b, p), pb)
}
pub(super) fn verify_statement(raw: &[u8], stmt: Statement<'_>, pb: &Pbc) -> RRes<Voe> {
    verify_sealed(
        &Sef::from_reader(Cursor::new(raw), raw.len().max(1))?,
        stmt,
        pb,
    )
}
pub fn verify_option_b_export(raw: &[u8], b: &Bnd, p: &Ast, pb: &Pbc) -> RRes<Voe> {
    verify_statement(raw, Statement::External(b, p), pb)
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::option_b_sandbox::OptionBReplayVerdict as V; fn f() -> V { V { export_blake3: todo!(), c: todo!(), nanoda_stack_size_bytes: todo!(), leanchecker_paranoid_passed: todo!(), m: todo!() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBReplayVerdict {
    export_blake3: [u8; 32],
    c: (usize, usize),
    nanoda_stack_size_bytes: u64,
    leanchecker_paranoid_passed: bool,
    m: Meta,
}
impl Ver {
    meta_get!();
    getters!(
        copy [nanoda_declarations_checked => c.0, con_ron_declarations_checked => c.1]: usize;
        copy [export_blake3]: B3;
        copy [nanoda_stack_size_bytes]: u64;
        copy [leanchecker_paranoid_passed]: bool;
    );
    pub const fn trust_model(&self) -> SS {
        RELEASE_TRUST_MODEL
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConRonJobs(u8);
impl ConRonJobs {
    pub const MIN: u8 = CR_MIN;
    pub const MAX: u8 = CR_MAX;
    pub const fn get(self) -> u8 {
        self.0
    }
    pub fn new(j: u8) -> RRes<Self> {
        v_jobs(j).map(Self).map_err(|_| dn(E_POL, format!("{j}")))
    }
    pub fn auto_safe() -> Self {
        Self(safe_jobs(
            thread::available_parallelism().map_or(1, |n| n.get()),
            &fs::read("/proc/self/limits").unwrap_or_default(),
        ))
    }
}
pub fn run_pinned_con_ron_ndjson_bytes(
    raw: &[u8],
    exp: usize,
    bin: &Path,
    ms: u64,
    l: &str,
) -> RRes<(usize, S)> {
    let sha = PINNED_CON_RON_435_SHA256;
    let a = er(
        verify_nix_store_anchored_path(bin, PINNED_LEAN_435_STORE_PREFIX, "c"),
        E_WUK,
        "c",
    )?;
    let (is_f, got_sha) = (
        er(fs::metadata(&a), E_WUK, "m")?.is_file(),
        er(hash_file_sha256_hex(&a), E_WUK, "h")?,
    );
    ensure_dn!(is_f && got_sha == sha, E_WUK, "p");
    let eph = Eph::create("con-ron")?;
    let f = eph.path().join("export.ndjson");
    er(fs::write(&f, raw), E_CRB, l)?;
    set_mode_optb(&f, 0o400)?;
    let mut c = Command::new(&a);
    c.args(CR_ARGS).arg(&f).env_clear();
    let out = run_pinned_cmd_bounded(c, clamp_cr(ms), "c", MAX_DIAG, MAX_DIAG)?;
    let n = classify_con_ron_outcome(&out, l).map_err(|e| dn(E_CRB, e.message))?;
    let b3 = *blake3::hash(raw).as_bytes();
    let bw: Sow = v_cr_out(
        is_f,
        [got_sha.as_bytes(), sha.as_bytes()],
        [n, exp],
        b3,
        raw.len() as u64,
    )
    .map_err(|e| mse(e, format!("{n}!={exp}")))?;
    Ok((bw.con_ron_decls(), sha.into()))
}
pub fn replay_option_b_export_triple_kernel_with_jobs(
    v: &Voe,
    tc: &Ptc,
    ms: u64,
    jobs: ConRonJobs,
) -> RRes<Ver> {
    let ((ed, et), l, eph, ja, pv) = (
        v.c,
        v.m.1.theorem_name.as_str(),
        Eph::create("replay")?,
        format!("--jobs={}", jobs.get()),
        || v.s.path_verified(),
    );
    let cfg = eph.path().join("nanoda_8mb.json");
    write_nanoda_8mb_config(&cfg, pv()?, E_RIO)?;
    let run = |sub, bin: &Path, args: &[&str], p: &Path| {
        let mut c = Command::new(bin);
        c.args(args).arg(p);
        run_scrubbed_tool(eph.path(), sub, c, tc, &[], ms, sub)
    };
    let (no, cc, po) = thread::scope(|s| -> RRes<(SubprocessOutcome, usize, SubprocessOutcome)> {
        let h1 = s.spawn(|| {
            pv()?;
            let o = run("nanoda", tc.nanoda_bin(), &[], &cfg)?;
            ensure_dn!(
                o.0 && o.1 == Some(0) && parse_nanoda_checked_count(&o.2) == Some(ed),
                E_NF,
                "{l}: {}\n{}",
                o.2,
                o.3
            );
            Ok(o)
        });
        let h2 = s.spawn(|| {
            let got = classify_con_ron_outcome(
                &run("con_ron", tc.con_ron_bin(), &["--verified", &ja], pv()?)?,
                l,
            )?;
            ensure_dn!(got == et, E_CRF, "{got}!={et}");
            Ok(got)
        });
        let h3 = s.spawn(|| run("paranoid", tc.leanchecker_paranoid_bin(), &PAR_ARGS, pv()?));
        Ok((jn(h1)?, jn(h2)?, jn(h3)?))
    })?;
    let outs = [no.2.as_bytes(), po.2.as_bytes(), po.3.as_bytes()];
    let rw: Sow = v_tk_out(
        [no.0, po.0, po.1 == Some(0)],
        no.1,
        outs,
        [ed, cc, et],
        jobs.get(),
        [RELEASE_NANODA_STACK_BYTES, v.s.3],
        v.s.2,
    )
    .map_err(|e| mse(e, l))?;
    pv()?;
    Ok(Ver {
        export_blake3: rw.export_blake3(),
        c: (rw.nanoda_decls(), rw.con_ron_decls()),
        nanoda_stack_size_bytes: rw.nanoda_stack_bytes(),
        leanchecker_paranoid_passed: rw.leanchecker_paranoid_passed(),
        m: v.m.clone(),
    })
}
pub fn replay_option_b_export_triple_kernel(v: &Voe, tc: &Ptc, ms: u64) -> RRes<Ver> {
    replay_option_b_export_triple_kernel_with_jobs(v, tc, ms, ConRonJobs::auto_safe())
}
