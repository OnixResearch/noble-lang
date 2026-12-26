pub use super::receipt::OptionBStatementAuthority;
use super::{custody::*, dn, er, op, receipt::VerificationDepth, runner::*, RRes};
use crate::pcc_elf::*;
use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::sbx2_api::*;
pub use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::sbx2_pub::*;
use noble_verify_core::option_b_dag::{
    ByteListLayout as Bll, ExportDag, ExportDecl, ExportDeclDigestCtx, ExportDeclKind, ExportExpr,
    ExportLit, OptionBNoStdError, OptionBNoStdExprAst,
};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, MetadataExt as _};
use std::{
    collections::BTreeSet,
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
pub const E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX: SS = "E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX";
pub_codes!(E_OPTB_TARGET_THEOREM_AST_MISMATCH);
const E_VM: SS = E_OPTB_EXPECTED_DEF_VALUE_MISMATCH;
const PINNED_OPTB_PERMITTED_AXIOM_PINS: [(SS, SS); 3] = [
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
macro_rules! mc {
    ($r:expr, $m:expr) => {
        $r.map_err(|e| dn(e.error_code(), $m))
    };
}
fn ms<T, E: Display>(r: Result<T, E>, w: &str) -> RRes<T> {
    er(r, E_SET, w)
}
fn can(p: &Path) -> RRes<Pb> {
    ms(fs::canonicalize(p), "c")
}
fn lm(p: &Path, c: SS) -> RRes<fs::Metadata> {
    er(fs::symlink_metadata(p), c, "l")
}
fn jn<T>(h: thread::ScopedJoinHandle<'_, RRes<T>>) -> RRes<T> {
    h.join().unwrap_or_else(|_| Err(dn(E_RIO, "j")))
}
fn umeta(m: &fs::Metadata) -> (O<(u64, u64)>, u32) {
    #[cfg(unix)]
    {
        (Some((m.dev(), m.ino())), m.mode())
    }
    #[cfg(not(unix))]
    {
        let _ = m;
        (None, S_FM)
    }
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
        Self::create_in(Path::new(TMP_ROOT), p)
    }
    pub(super) fn create_in(root: &Path, p: &str) -> RRes<Self> {
        let d = create_unique_private_sandbox_root(root, &format!(".noble-optb-{p}"))
            .map_err(|e| dn(E_SET, e.message))?;
        can(&d)
            .map(Self)
            .inspect_err(|_| safe_remove_private_tree(&d))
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
        if d < RM_MAX {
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
        if !lm(&c, E_SET)?.file_type().is_symlink() {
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
            let cp = can(op(c.parent(), E_SET, "p")?)?;
            return Ok(cp.join(op(c.file_name(), E_SET, "n")?));
        }
        c = n;
    }
    can(&c)
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::option_b_sandbox::OptionBSandboxPolicy as P; fn f() -> P { P { cpu_seconds_cap: 0, wall_timeout_ms: 0, max_export_bytes: 0, caps: [0; 4], diag: 0, bins: todo!() } }\n```"]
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
        let p = |i: usize| Path::new(SW_BIN).join(HOST_BINS[i]);
        let bins = [
            can(&p(0))?,
            can(&p(1))?,
            can(&p(2))?,
            canonicalize_preserving_multicall_name(&p(3))?,
        ];
        Ok(Self {
            cpu_seconds_cap: DEF_CPU,
            wall_timeout_ms: DEF_WALL,
            max_export_bytes: DEF_EXP,
            caps: DEF_CAPS,
            diag: DEF_DIAG,
            bins,
        })
    }
    fn upd(&self, f: impl FnOnce(&mut Self)) -> RRes<Self> {
        let mut o = self.clone();
        f(&mut o);
        mc!(
            v_res_lim(
                o.cpu_seconds_cap,
                o.caps,
                o.wall_timeout_ms,
                o.max_export_bytes
            ),
            "lim"
        )?;
        Ok(o)
    }
    pub fn with_quotas(&self, cpu: u64, as_b: u64, wall_ms: u64, max_exp: usize) -> RRes<Self> {
        self.upd(|o| {
            o.cpu_seconds_cap = cpu;
            o.caps[0] = as_b;
            o.wall_timeout_ms = wall_ms;
            o.max_export_bytes = max_exp;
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
    is_reg_ns(m.file_type().is_symlink(), m.file_type().is_file())
}
pub fn preflight_check_option_b_lean_source(s: &str) -> RRes<Pr> {
    let mut buf = [0u8; PRE_DCAP];
    let (checked_bytes, line_count, d) =
        v_pre_diag(s.as_bytes(), &PRE_LBL, &mut buf).map_err(|n| {
            dn(
                E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX,
                S::from_utf8_lossy(&buf[..n]),
            )
        })?;
    Ok(Pr {
        checked_bytes,
        line_count,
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
        let m = lm(&self.1, E_SEAL)?;
        let ((id, md), fl) = (umeta(&m), [is_reg(&m), self.1.starts_with(self.0.path())]);
        mc!(
            v_smeta2(fl, [m.len(), self.3], [self.4, id], [md, S_FM]),
            "a"
        )?;
        Ok(&self.1)
    }
    pub fn open_verified(&self) -> RRes<fs::File> {
        er(fs::File::open(self.path_verified()?), E_SEAL, "o")
    }
    getters!(copy [export_blake3 => 2]: B3; copy [byte_len => 3]: u64;);
    pub(super) fn from_reader<R: Read>(mut r: R, max: usize) -> RRes<Self> {
        let dir = Eph::create("se")?;
        let path = dir.path().join(EXP_FN);
        let mut f = ms(fs::File::create_new(&path), "s")?;
        let (mut h, mut n, mut buf) = (blake3::Hasher::new(), 0u64, vec![0u8; STRM_BUF]);
        while let k @ 1.. = er(r.read(&mut buf), E_ESC, "s")? {
            n = mc!(v_squota(n, k, max as u64), "q")?;
            h.update(&buf[..k]);
            er(f.write_all(&buf[..k]), E_ESC, "s")?;
        }
        drop(f);
        set_mode_optb(&path, S_FM)?;
        set_mode_optb(dir.path(), S_DM)?;
        let m = lm(&path, E_SEAL)?;
        let ((id, mode), b3) = (umeta(&m), *h.finalize().as_bytes());
        let fl = [is_reg(&m), path.starts_with(dir.path()), true];
        let sw: Sow = mc!(v_seal([n, max as u64, m.len()], fl, mode, b3), "e")?;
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
        let (p, m) = (e.path(), lm(&e.path(), E_CROSS)?);
        fd = Some((p, is_reg(&m), e.file_name().to_str() == Some(exp), m.len()));
    }
    let (p, reg, nm, len) = fd.unwrap_or_else(|| (Pb::new(), false, false, 0));
    let _w: Sow = mc!(v_cross(cnt, [reg, nm, false, rlim], len, max, [0; 32]), l)?;
    Ok(p)
}
pub fn validate_crossing_output_dir(d: &Path, max: usize) -> RRes<V<u8>> {
    let (mx, mut raw) = (max as u64, vec![]);
    let p = audit_single_file(d, EXP_FN, mx, false, "c")?;
    let f = er(fs::File::open(&p), E_CROSS, "o")?;
    er(f.take(mx + 1).read_to_end(&mut raw), E_CROSS, "r")?;
    let _w: Sow = mc!(
        v_cross(1, [true, true, true, false], raw.len() as u64, mx, [0; 32]),
        "c"
    )?;
    Ok(raw)
}
fn bpf_stdin(bpf: &Path) -> RRes<Stdio> {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        if !bpf.exists() {
            ms(fs::write(bpf, seccomp_bpf()), "b")?;
            set_mode_optb(bpf, S_FM)?;
        }
        Ok(Stdio::from(ms(fs::File::open(bpf), "b")?))
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        let _ = bpf;
        Err(dn(E_SECCOMP, "linux"))
    }
}
fn run_bwrap_stage(
    mut cmd: Command,
    (bpf, el, me): (&Path, &mut u64, usize),
    (wall, cap, l): (u64, O<usize>, SS),
) -> RRes<O<Sef>> {
    cmd.stdin(bpf_stdin(bpf)?)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut ch = ms(cmd.spawn(), l)?;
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
    let es = S::from_utf8_lossy(&eb);
    let (dg, b3, bl, qe) = match &res {
        Ok((Some(s), _)) => (es.into_owned(), s.2, s.3, false),
        Ok((None, ob)) => (
            format!("{}\n{es}", S::from_utf8_lossy(ob)),
            [0; 32],
            0,
            false,
        ),
        Err(d) => (es.into_owned(), [0; 32], 0, d.code == E_QUOTA),
    };
    let fl = [cap.is_some(), st.success(), res.is_ok(), qe];
    match mc!(cls_stg_a(fl, st.code(), dg.as_bytes(), b3, bl), dg)? {
        SDec::Success => Ok(res?.0),
        SDec::PropagateReaderError => Err(res.err().unwrap_or_else(|| dn(E_ESC, l))),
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
    let (pre, cb, mut bb) = (
        preflight_check_option_b_lean_source(src)?,
        base.map(can).transpose()?,
        [0u8; BNDL2_CAP],
    );
    let q3 = [
        p.cpu_seconds_cap,
        p.wall_timeout_ms,
        p.max_export_bytes as u64,
    ];
    let (sp, bo) = plan_bndl(
        mn.as_bytes(),
        roots,
        cb.is_some(),
        seccomp_bpf().len(),
        q3,
        p.caps,
        pre.preflight_blake3_bytes,
        &mut bb,
    )
    .map_err(|c| dn(c, mn))?;
    let (cl, ce, eph) = (
        can(tc.lean_bin())?,
        can(tc.leanexport_bin())?,
        Eph::create("sb")?,
    );
    let bd = op(cl.parent(), E_SET, "p")?;
    let sr = op(bd.parent(), E_SET, "s")?;
    let (ind, wkd) = (
        create_private_subdir(eph.path(), SUB_IN, 0o700)?,
        create_private_subdir(eph.path(), SUB_WK, 0o700)?,
    );
    let bs = std::str::from_utf8(&bb[..bo[11]]).unwrap_or_default();
    let sf = ind.join(&bs[bo[0]..bo[1]]);
    ms(fs::write(&sf, src.as_bytes()), "s")?;
    let sm = |f: &Path, d: &Path| {
        set_mode_optb(f, FM)?;
        set_mode_optb(d, DM)
    };
    sm(&sf, &ind)?;
    let (bpf, mut ems) = (eph.path().join(BPF_FN), 0);
    let (cb_p, b) = (cb.as_deref().unwrap_or(Path::new("")), &p.bins);
    let ps = [cb_p, &wkd, &ind, bd, sr, &b[1], &cl, &b[2], &ce, &b[3]];
    let mk = |s2| -> RRes<Command> {
        let mut at = [SAtom::Lit(""); ARGV_CAP];
        let n = mc!(
            bld_argv(s2, cb.is_some(), sp.lp, S2_SH, mn.len(), &bo, &mut at),
            mn
        )?;
        let mut c = Command::new(&b[0]);
        c.env_clear();
        for &a in &at[..n] {
            match a {
                SAtom::Lit(s) => c.arg(s),
                SAtom::Buf(x, y) => c.arg(&bs[x..y]),
                SAtom::Path(i) => c.arg(ps[i as usize]),
            };
        }
        Ok(c)
    };
    run_bwrap_stage(mk(false)?, (&bpf, &mut ems, p.diag), (sp.s1_ms, None, "s1"))?;
    sm(
        &audit_single_file(&wkd, &bs[bo[1]..bo[2]], sp.s1_fsz, true, "s1")?,
        &wkd,
    )?;
    let mut c2 = mk(true)?;
    c2.args(roots);
    let s2 = run_bwrap_stage(
        c2,
        (&bpf, &mut ems, p.diag),
        (sp.s2_ms, Some(sp.max_e), "s2"),
    )?;
    Ok(SealedSandboxExport(op(s2, E_ESC, "e")?))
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
st!(#[derive(Clone, Debug, PartialEq, Eq)] pub OptionBExpectedDef { pub name: S; pub expected: Val; });
impl OptionBExpectedDef {
    pub fn new(name: impl Into<S>, expected: Val) -> Self {
        Self {
            name: name.into(),
            expected,
        }
    }
}
st!(#[derive(Clone, Debug, PartialEq, Eq)] pub OptionBTargetBinding {
    pub spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3: B3;
    pub theorem_name: S;
    pub expected_defs: V<OptionBExpectedDef>;
});
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBPinnedBaseClosure(bool, V<S>);
impl Pbc {
    fn mk(sw: bool) -> Self {
        let e: &[SS] = if sw { &[] } else { &NBD_ENS };
        let ns: V<S> = PROT_NS
            .into_iter()
            .chain(e.iter().copied())
            .map(S::from)
            .collect();
        assert_eq!(ns.len(), exp_prot_n(e.len()));
        Self(sw, ns)
    }
    fn tbls(&self) -> [&'static [u8]; 3] {
        let (r, a) = if self.0 {
            (SW_REQ, SW_ALW)
        } else {
            (NBD_REQ, NBD_ALW)
        };
        [r.as_bytes(), CORE_PR.as_bytes(), a.as_bytes()]
    }
    pub fn compiled_in_noble_base_defs() -> Self {
        Self::mk(false)
    }
    pub fn compiled_in_store_world() -> Self {
        Self::mk(true)
    }
    pub fn closure_blake3(&self) -> B3 {
        cls_b3d(self.0, self.tbls(), &PROT_NS)
    }
    pub fn closure_id(&self) -> SS {
        cls_id(self.0)
    }
    getters!(slice [protected_namespace_prefixes => 1]: S;);
    pub fn required_decl_count(&self) -> usize {
        cls_cntd(self.tbls(), true)
    }
    pub fn allowed_base_decl_count(&self) -> usize {
        cls_cntd(self.tbls(), false)
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
struct Meta(V<S>, Bnd, Vd, Sa);
macro_rules! meta_get {
    () => { getters!(slice [axioms => m.0]: S; ref [binding => m.1]: Bnd; copy [verification_depth => m.2]: Vd; copy [statement_authority => m.3]: Sa;); };
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::option_b_sandbox::VerifiedOptionBExport as V; fn f() -> V { V { s: todo!(), base_closure_blake3: [0; 32], t: [0; 32], c: (0, 0), f: String::new(), m: todo!() } }\n```"]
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
        BufReader::with_capacity(STRM_BUF, reader),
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
        mc!(v_line(buf.len()), format!("L{ln} byte limit"))?;
        any |= me(dag.ingest_ndjson_line(&buf, ln))?;
    }
    mc!(v_nonempty(any), "e")?;
    Ok(dag)
}
fn req_decl<'a>(dag: &'a Dag, nm: &str, want: O<Dk>) -> RRes<(u32, &'a ExportDecl)> {
    let is_t = want == Some(Dk::Thm);
    let get = |k| {
        dag.get_decl(k)
            .filter(|d| want.is_none_or(|w| d.kind == w))
            .map(|d| (k, d))
    };
    let (k, d) = dag
        .names()
        .lookup_dotted(nm)
        .and_then(get)
        .ok_or_else(|| dn(rd_miss(is_t), nm))?;
    v_mono(d.level_params.len(), is_t).map_err(|_| dn(rd_poly(is_t), nm))?;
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
    is_nb_decl(
        auth.contains(&d),
        dag.decls().contains_key(&d),
        in_prelude(dag, d),
    )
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
    v_eq_ar(is_c(h, SYM_EQ), a.len()).then(|| (a[1], a[2]))
}
pub fn optb_all_consts(e: &Ast, mut p: impl FnMut(&str) -> bool) -> bool {
    use OptionBNoStdExprAst::*;
    let mut st = vec![e];
    while let Some(c) = st.pop() {
        match c {
            Const(n) | ConstLevels(n, _) if !p(n) => return false,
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
            Const(_) | ConstLevels(_, _) | BVar(_) | Sort(_) | NatVal(_) | StrVal(_) => {}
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
    if is_sw_and(is_c(h, SYM_AND), a.len(), nl) {
        let nil = Ast::app(Ast::Const(LIST_NIL.into()), Ast::Const(SW_LE.into()));
        let chk = |e: &'a Ast, nm: &str, ar| -> O<(&'a str, &'a Ast)> {
            let (l, r) = eq_sides(e)?;
            let ((lh, la), (rh, ra)) = (spine(l), spine(r));
            let b4 = [
                is_c(lh, nm),
                lh == rh,
                la.get(1) == Some(&&nil),
                la.get(1..) == ra.get(1..),
            ];
            let ok = v_sw_arm(b4, [la.len(), ra.len(), ar]);
            match la.first() {
                Some(Ast::Const(c)) if ok => Some((c, ra[0])),
                _ => None,
            }
        };
        if let (Some((c1, r1)), Some((c2, r2))) = (chk(a[0], SW_EV, 7), chk(a[1], SW_SB, 3)) {
            if v_sw_conj(true, 2, nl, c1 == c2, r1 == r2, ob(r1)) {
                rec(c1);
            }
        }
    }
    o
}
fn verify_dag_pins(d: &Dag, pb: &Pbc) -> RRes<ExportDeclDigestCtx> {
    let (ns, ds, z, mut ctx, tb) = (
        d.names(),
        d.decls(),
        [0u8; 32],
        ExportDeclDigestCtx::new(),
        pb.tbls(),
    );
    let mut dig = |k| Ok(me(d.compute_transitive_decl_digest_with_detail(k, &mut ctx, 0))?.0);
    for &ax in d.axioms() {
        let nm = ns.display(ax);
        let exp = cls_anyd(tb, nm.as_bytes());
        let act = if exp.is_some() { dig(ax)? } else { z };
        mc!(
            v_ax_pin(nm.as_bytes(), exp.is_some(), &act, &exp.unwrap_or(z)),
            &nm
        )?;
    }
    for req in [true, false] {
        let (mut cur, mut kb) = (ClsCur::new(), [0u8; PK_LEN]);
        while let Some((kl, exp)) = cls_nextd(tb, req, &mut cur, &mut kb) {
            let nm = std::str::from_utf8(&kb[..kl]).unwrap_or_default();
            let ko = ns.lookup_dotted(nm).filter(|k| ds.contains_key(k));
            mc!(
                v_base_pin(req, ko.is_some(), &ko.map_or(Ok(z), &mut dig)?, &exp),
                nm
            )?;
        }
    }
    for &k in ds.keys() {
        let prot = pb.1.iter().any(|p| ns.in_protected_namespace(k, p));
        mc!(v_prot_ns(prot, ctx.authorized.contains(&k)), ns.display(k))?;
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
    let is_art = |d: &OptionBExpectedDef| match d.expected {
        ByteListMatchingBlake3 {
            expected_blake3: h,
            is_chunked_list: _,
            expected_len: _,
        } => h == b.artifact_blake3,
        ExactDefValueAst(_)
        | CompanionTheoremAst(_)
        | BehavioralSpecAstDigest {
            expected_ast_blake3: _,
        } => false,
    };
    validate_artifact_byte_binding(b.expected_defs.iter().any(is_art))
        .map_err(|_| dn(E_MAD, "a"))?;
    let d = parse_dag(s.open_verified()?)?;
    let (fv, bs) = (
        S::from(op(d.format_version(), E_EXP, "v")?),
        verify_dag_pins(&d, pb)?.authorized,
    );
    let (ns, ds) = (d.names(), d.decls());
    let nb = |id| -> RRes<V<u32>> {
        Ok(edeps(&d, id)?
            .into_iter()
            .filter(|&x| is_nb(&d, x, &bs))
            .collect())
    };
    let (cn, ex) = (au == Sa::ConsumerGenerated, |id, a: &Ast| {
        me(d.verify_exact_ast_public(id, a, E_PROP))
    });
    let ax_p = PINNED_OPTB_PERMITTED_AXIOM_PINS;
    let am =
        ax_mask3(ax_p.map(|(a, _)| ns.lookup_dotted(a).is_some_and(|i| d.axioms().contains(&i))));
    let ax = (0..3)
        .filter(|&i| ax_has(am, i))
        .map(|i| ax_p[i].0.into())
        .collect();
    let (_, thm) = req_decl(&d, &b.theorem_name, Some(Dk::Thm))?;
    ex(thm.type_expr, pr).map_err(|e| dn(thm_mm(cn), e.message))?;
    let tb = me(d.expr_merkle_digest(thm.type_expr))?;
    let cp = |rs: &[u64], l: &str| -> RRes<()> {
        let (mut vi, mut q) = (BTreeSet::new(), rs.to_vec());
        while let Some(id) = q.pop() {
            for p in edeps(&d, id)?
                .into_iter()
                .filter(|x| need_prel(bs.contains(x), ds.contains_key(x)))
            {
                mc!(v_prel_iso(in_prelude(&d, p)), l)?;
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
    let mut ba: [&[u8]; 5] = [b""; 5];
    for (i, idn) in BIND_DEFS.into_iter().enumerate() {
        let (_, _, vid) = req_def(&d, idn)?;
        if let Some(ExportExpr::Lit(ExportLit::StrVal(a))) = d.get_expr(me(d.strip_mdata_id(vid))?)
        {
            ba[i] = a.as_bytes();
        }
    }
    let ex5 = [
        b.spec_id,
        b.contract_id,
        b.abi_id,
        b.candidate_ssa_blake3,
        b.artifact_blake3,
    ];
    v_bind5v(ba, ex5).map_err(|i| dn(E_BIND, BIND_DEFS[i]))?;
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
                ex(v, a).map_err(|e| dn(E_VM, e.message))?;
                add(Some(k), &[x.type_expr, v], Some(v), false)?;
            }
            ByteListMatchingBlake3 {
                is_chunked_list: c,
                expected_blake3: h,
                expected_len: l,
            } => {
                let ((k, x, v), lay) = (
                    req_def(&d, n)?,
                    if *c { Bll::ChunkedListU8 } else { Bll::FlatU8 },
                );
                let dec = me(d.decode_bytes_def_with_base(n, lay, &bs))?;
                add(Some(k), &[x.type_expr, v], None, false)?;
                v_blist_eq(dec.len(), *l, *blake3::hash(&dec).as_bytes(), *h)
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
                let (id, it, hv) = (x.kind == Dk::Def, x.kind == Dk::Thm, x.value_expr.is_some());
                let hnb = id
                    && hv
                    && (!nb(x.type_expr)?.is_empty() || !nb(x.value_expr.unwrap_or(0))?.is_empty());
                let eq = sel_bexpr(id, it, x.value_expr, x.type_expr)
                    .map_or(Ok(false), |ei| Ok(me(d.expr_merkle_digest(ei))? == *h))?;
                match mc!(v_bspec6([cn, id, hv, it, hnb, eq]), n)? {
                    BAct::BindDefAndRecord => {
                        let v = op(x.value_expr, E_BIND, n)?;
                        add(Some(k), &[x.type_expr, v], Some(v), false)?;
                        ev.push((n, x.type_expr, false));
                        sd.push((n, k));
                    }
                    BAct::RecordCompanion => add(None, &[x.type_expr], Some(x.type_expr), true)?,
                }
            }
        }
    }
    let (tn, vbv): (V<u32>, V<u32>) = (nb(thm.type_expr)?, vb.into_iter().collect());
    mc!(v_nb_all(&tn, &vbv), &b.theorem_name)?;
    for (n, id, co) in ev {
        mc!(v_ev_both(co, &nb(id)?, &vbv, &tn), n)?;
    }
    for (sn, sk) in sd {
        mc!(v_sd_conn(sk, &tn), sn)?;
    }
    let cnt = [ds.len(), d.top_level_decl_count(), b.expected_defs.len()];
    let sw: Sbw = mc!(
        v_esum_p(b.theorem_name.as_bytes(), [cn, dp == Vd::SpecVerified], cnt),
        &b.theorem_name
    )?;
    Ok(Voe {
        s: s.clone(),
        base_closure_blake3: pb.closure_blake3(),
        t: tb,
        c: (sw.artifact_len(), sw.max_stack_bytes() as usize),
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
        &Sef::from_reader(Cursor::new(raw), nz_quota(raw.len()))?,
        stmt,
        pb,
    )
}
pub fn verify_option_b_export(raw: &[u8], b: &Bnd, p: &Ast, pb: &Pbc) -> RRes<Voe> {
    verify_statement(raw, Statement::External(b, p), pb)
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::option_b_sandbox::OptionBReplayVerdict as V; fn f() -> V { V { export_blake3: [0; 32], c: (0, 0), nanoda_stack_size_bytes: 0, leanchecker_paranoid_passed: false, m: todo!() } }\n```"]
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
        copy [export_blake3]: B3; copy [nanoda_stack_size_bytes]: u64; copy [leanchecker_paranoid_passed]: bool;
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
        let p = thread::available_parallelism().map_or(1, |n| n.get());
        Self(safe_jobs(
            p,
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
    let (is_f, gs) = (
        er(fs::metadata(&a), E_WUK, "m")?.is_file(),
        er(hash_file_sha256_hex(&a), E_WUK, "h")?,
    );
    mc!(v_cr_pin(is_f, gs.as_bytes(), sha.as_bytes()), "p")?;
    let eph = Eph::create("cr")?;
    let f = eph.path().join(EXP_FN);
    er(fs::write(&f, raw), E_CRB, l)?;
    set_mode_optb(&f, S_FM)?;
    let mut c = Command::new(&a);
    c.args(CR_ARGS).arg(&f).env_clear();
    let out = run_pinned_cmd_bounded(c, clamp_cr(ms), "c", MAX_DIAG, MAX_DIAG)?;
    let n = classify_con_ron_outcome(&out, l).map_err(|e| dn(E_CRB, e.message))?;
    let b3 = *blake3::hash(raw).as_bytes();
    let bw: Sow = mc!(
        v_cr_fin(
            is_f,
            [gs.as_bytes(), sha.as_bytes()],
            [n, exp],
            b3,
            raw.len() as u64
        ),
        l
    )?;
    Ok((bw.con_ron_decls(), sha.into()))
}
pub fn replay_option_b_export_triple_kernel_with_jobs(
    v: &Voe,
    tc: &Ptc,
    ms: u64,
    jobs: ConRonJobs,
) -> RRes<Ver> {
    let ((ed, et), l, eph) = (v.c, v.m.1.theorem_name.as_str(), Eph::create("rp")?);
    let (ja, pv, cfg) = (
        jobs_flag(jobs.get()),
        || v.s.path_verified(),
        eph.path().join(NCFG_FN),
    );
    write_nanoda_8mb_config(&cfg, pv()?, E_RIO)?;
    let run = |sub, bin: &Path, args: &[&str], p: &Path| {
        let mut c = Command::new(bin);
        c.args(args).arg(p);
        run_scrubbed_tool(eph.path(), sub, c, tc, &[], ms, sub)
    };
    let (no, cc, po) = thread::scope(|s| -> RRes<(SubprocessOutcome, usize, SubprocessOutcome)> {
        let h1 = s.spawn(|| {
            pv()?;
            let o = run(STG_NAN, tc.nanoda_bin(), &[], &cfg)?;
            mc!(
                v_nan_step(o.0, o.1, parse_nanoda_checked_count(&o.2), ed),
                &o.3
            )?;
            Ok(o)
        });
        let h2 = s.spawn(|| {
            let o = run(STG_CR, tc.con_ron_bin(), &[CR_VER, ja], pv()?)?;
            let got = classify_con_ron_outcome(&o, l)?;
            mc!(v_cr_step(got, et), l)?;
            Ok(got)
        });
        let h3 = s.spawn(|| run(STG_PAR, tc.leanchecker_paranoid_bin(), &PAR_ARGS, pv()?));
        Ok((jn(h1)?, jn(h2)?, jn(h3)?))
    })?;
    let s3 = [no.2.as_bytes(), po.2.as_bytes(), po.3.as_bytes()];
    let rw: Sow = mc!(
        v_tk_fin(
            [no.0, po.0],
            [no.1, po.1],
            s3,
            [ed, cc, et],
            jobs.get(),
            v.s.3,
            v.s.2
        ),
        l
    )?;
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
