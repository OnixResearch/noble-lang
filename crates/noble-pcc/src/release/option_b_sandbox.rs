pub use super::receipt::OptionBStatementAuthority;
use super::{custody::*, dn, er, hex32, op, receipt::VerificationDepth, runner::*, RRes};
use crate::pcc_elf::*;
pub use noble_pcc_elf_core::optb_stmt_core::OPTB_BASE_DECL_DIGEST_DOMAIN;
use noble_pcc_elf_core::{
    optb_stmt_core::*,
    option_b_base_stage_core::*,
    option_b_sandbox_policy_core::*,
    tcb_parsers::{
        base_olean_stage_core::{validate_sandbox_lean_path_order, LeanPathEntryKind as Lpk},
        export_dag_parse_core::decode_hex32_nostd,
        option_b_custody_core::{CON_RON_JOBS_MAX, CON_RON_JOBS_MIN},
        sandbox_preflight_core::*,
        seccomp_cbpf_core::build_sandbox_denylist_seccomp_cbpf_bytes as seccomp_bpf,
    },
};
use noble_verify_core::option_b_dag::*;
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
pub const OPTB_PREFLIGHT_DIGEST_DOMAIN: SS = "noble-optb-preflight/v1";
pub const MAX_OPTB_NDJSON_LINE_BYTES: usize = 16 << 20;
cs!(pub
    OPTB_BINDING_DEF_SPEC_ID = "noble_optb_spec_id",
    OPTB_BINDING_DEF_CONTRACT_ID = "noble_optb_contract_id",
    OPTB_BINDING_DEF_ABI_ID = "noble_optb_abi_id",
    OPTB_BINDING_DEF_CANDIDATE_SSA = "noble_optb_candidate_ssa_blake3",
    OPTB_BINDING_DEF_ARTIFACT = "noble_optb_artifact_blake3"
);
pub const PINNED_PERMITTED_AXIOM_MERKLE_PINS: [(SS, SS); 3] = NOSTD_PINNED_PERMITTED_AXIOM_PINS;
pub const E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX: &str = "E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX";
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
pub_codes!(
    E_OPTB_UNBOUND_NONBASE_CONST,
    E_OPTB_EXPECTED_DEF_VALUE_MISMATCH,
    E_OPTB_TARGET_THEOREM_AST_MISMATCH,
    E_OPTB_SPEC_BINDING_DISCONNECTED,
    E_OPTB_SPEC_VERIFICATION_REQUIRED
);
macro_rules! oe {
    ($s:literal) => {
        concat!("E_OPTB_", $s)
    };
}
cs!(
    E_SET = oe!("SANDBOX_SETUP_FAILED"),
    E_ESC = oe!("SANDBOX_ESCAPE_OR_FAILED"),
    E_RLIM = oe!("SANDBOX_RESOURCE_LIMIT"),
    E_EXP = oe!("EXPORT_INVALID"),
    E_BIND = oe!("BINDING_MISMATCH"),
    E_UNPIN = oe!("UNPINNED_BASE_DECL"),
    E_SEAL = oe!("SEALED_EXPORT_TAMPERED"),
    E_CROSS = oe!("FORBIDDEN_CROSSING_ARTIFACT"),
    E_POL = oe!("INVALID_POLICY"),
    E_QUOTA = oe!("EXPORT_QUOTA_EXCEEDED"),
    E_PROP = oe!("PROPOSITION_MISMATCH")
);
fn ok(c: bool, e: SS, m: &str) -> RRes<()> {
    c.then_some(()).ok_or_else(|| dn(e, m))
}
fn ms<T, E: Display>(r: Result<T, E>, w: &str) -> RRes<T> {
    er(r, E_SET, w)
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
fn chk_ident(n: &str, dots: bool) -> RRes<()> {
    verify_option_b_identifier(n.as_bytes(), dots).map_err(|_| dn(oe!("INVALID_IDENTIFIER"), n))
}
fn canonicalize_preserving_multicall_name(path: &Path) -> RRes<Pb> {
    let mut c = path.to_path_buf();
    for _ in 0..16 {
        if !ms(fs::symlink_metadata(&c), "l")?.file_type().is_symlink() {
            break;
        }
        let n = c
            .parent()
            .unwrap_or(Path::new("/"))
            .join(ms(fs::read_link(&c), "rl")?);
        if matches!(
            n.file_name().and_then(|x| x.to_str()),
            Some("coreutils" | "busybox")
        ) {
            let par = ms(fs::canonicalize(op(c.parent(), E_SET, "p")?), "c")?;
            return Ok(par.join(op(c.file_name(), E_SET, "n")?));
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
        let p = |b| Path::new("/run/current-system/sw/bin").join(b);
        let sw = |b| ms(fs::canonicalize(p(b)), b);
        let cat = canonicalize_preserving_multicall_name(&p("cat"))?;
        let bins = [sw("bwrap")?, sw("prlimit")?, sw("sh")?, cat];
        Ok(Self {
            cpu_seconds_cap: 60,
            wall_timeout_ms: 60_000,
            max_export_bytes: 128 << 20,
            caps: [8 << 30, 64, 256 << 20, 192 << 20],
            diag: 1 << 20,
            bins,
        })
    }
    fn upd(&self, f: impl FnOnce(&mut Self)) -> RRes<Self> {
        let mut o = self.clone();
        f(&mut o);
        let [a, n, w, u] = o.caps;
        let (c, t, e) = (o.cpu_seconds_cap, o.wall_timeout_ms, o.max_export_bytes);
        verify_sandbox_resource_limits(c, a, n, w, u, t, e)
            .map_err(|x| dn(E_POL, format!("{x}")))?;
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
    getters!(
        copy [checked_bytes, line_count]: usize;
        str [preflight_blake3_hex => preflight_blake3];
        cref [preflight_blake3 => preflight_blake3_bytes]: B3;
    );
}
fn is_reg(m: &fs::Metadata) -> bool {
    let ft = m.file_type();
    !ft.is_symlink() && ft.is_file()
}
pub fn preflight_check_option_b_lean_source(s: &str) -> RRes<Pr> {
    let w = verify_option_b_lean_source_preflight(s.as_bytes()).map_err(|r| {
        let idx = preflight_reject_label_idx(r.kind);
        let st = || s[r.tok_start..r.tok_end].replace(['«', '»'], "");
        let tok: S = match idx {
            0..=7 => OPTB_PREFLIGHT_LABELS[idx].into(),
            8 | 9 => format!("{}{}", OPTB_PREFLIGHT_LABELS[idx], st()),
            _ => st(),
        };
        let p = &s[..r.byte_offset];
        let ln = p.bytes().filter(|&b| b == b'\n').count() + 1;
        let col = p.rsplit('\n').next().map_or(0, |l| l.chars().count()) + 1;
        let msg = format!("`{tok}` at line {ln}, column {col}");
        dn(E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX, msg)
    })?;
    let mut h = crate::HashBuf::new(OPTB_PREFLIGHT_DIGEST_DOMAIN);
    h.lstr(s);
    let d = h.bytes();
    Ok(Pr {
        checked_bytes: w.checked_bytes(),
        line_count: w.line_count(),
        preflight_blake3: hex32(&d),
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
    fn audit_meta(p: &Path, root: &Path, len: u64, id: O<(u64, u64)>) -> RRes<fs::Metadata> {
        let m = er(fs::symlink_metadata(p), E_SEAL, "l")?;
        let mut ok_id = true;
        let mut mode = 0o400u32;
        #[cfg(unix)]
        if let Some((d, i)) = id {
            (ok_id, mode) = (m.dev() == d && m.ino() == i, m.mode());
        }
        let _ = id;
        let (reg, sub) = (is_reg(&m), p.starts_with(root));
        verify_sandbox_sealed_file_metadata(reg, sub, m.len(), len, ok_id, mode, 0o400)
            .map_err(|_| dn(E_SEAL, "a"))?;
        Ok(m)
    }
    pub fn path_verified(&self) -> RRes<&Path> {
        Self::audit_meta(&self.1, self.0.path(), self.3, self.4)?;
        Ok(&self.1)
    }
    pub fn open_verified(&self) -> RRes<fs::File> {
        er(fs::File::open(self.path_verified()?), E_SEAL, "o")
    }
    getters!(copy [export_blake3 => 2]: B3; copy [byte_len => 3]: u64;);
    pub(super) fn from_reader<R: Read>(mut r: R, max: usize) -> RRes<Self> {
        let dir = Eph::create("sealed-export")?;
        let path = dir.path().join("export.ndjson");
        let mut oo = fs::OpenOptions::new();
        let mut f = ms(oo.write(true).create_new(true).open(&path), "s")?;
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
        let mx = max as u64;
        verify_sandbox_crossing_output(1, true, true, n, mx, true).map_err(|_| dn(E_EXP, "e"))?;
        set_mode_optb(&path, 0o400)?;
        set_mode_optb(dir.path(), 0o500)?;
        let _m = Self::audit_meta(&path, dir.path(), n, None)?;
        #[cfg(unix)]
        let id = Some((_m.dev(), _m.ino()));
        #[cfg(not(unix))]
        let id = None;
        Ok(Self(Arc::new(dir), path, *h.finalize().as_bytes(), n, id))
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
fn audit_single_file(d: &Path, exp: &str, max: u64, se: SS, l: &str) -> RRes<Pb> {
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
    let _w =
        verify_sandbox_crossing_output(cnt, reg, nm, len, max, false).map_err(|e| match e {
            SandboxCrossingCoreError::MissingCrossingFile => dn(E_ESC, exp),
            SandboxCrossingCoreError::SizeQuotaExceeded => dn(se, format!(">{max}")),
            _ => dn(E_CROSS, l),
        })?;
    Ok(p)
}
pub fn validate_crossing_output_dir(d: &Path, max: usize) -> RRes<V<u8>> {
    let (mx, mut raw) = (max as u64, vec![]);
    let p = audit_single_file(d, "export.ndjson", mx, E_QUOTA, "c")?;
    let f = er(fs::File::open(&p), E_CROSS, "o")?;
    er(f.take(mx + 1).read_to_end(&mut raw), E_CROSS, "r")?;
    let _w =
        verify_sandbox_crossing_output(1, true, true, raw.len() as u64, mx, true).map_err(|e| {
            match e {
                SandboxCrossingCoreError::SizeQuotaExceeded => dn(E_QUOTA, format!(">{max}")),
                SandboxCrossingCoreError::EmptyOutputForbidden => dn(E_EXP, "e"),
                _ => dn(E_CROSS, "c"),
            }
        })?;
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
        Err(dn(oe!("SECCOMP_UNSUPPORTED"), "linux x86_64"))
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
    let child = cmd
        .stdin(open_bpf(bpf)?)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn();
    let mut ch = ms(child, l)?;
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
    let (u, fail) = (S::from_utf8_lossy, |d: S| {
        let code = st.code();
        let rl = classify_sandbox_exit_is_rlim(code.is_some(), code.unwrap_or(0), d.as_bytes());
        dn(
            if rl { E_RLIM } else { E_ESC },
            format!("{l} ({code:?}): {d}"),
        )
    });
    match (cap.is_some(), st.success(), res) {
        (_, true, Ok((s, _))) => Ok(s),
        (true, _, Err(d)) if d.code == E_QUOTA => Err(d),
        (true, false, _) => Err(fail(u(&eb).into_owned())),
        (false, false, Ok((_, ob))) => Err(fail(format!("{}\n{}", u(&ob), u(&eb)))),
        (_, _, Err(e)) => Err(e),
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
    chk_ident(mn, false)?;
    ok(!roots.is_empty(), oe!("INVALID_IDENTIFIER"), "m")?;
    roots.iter().try_for_each(|r| chk_ident(r, true))?;
    let cl = ms(fs::canonicalize(tc.lean_bin()), "l")?;
    let ce = ms(fs::canonicalize(tc.leanexport_bin()), "e")?;
    let cb = base.map(|d| ms(fs::canonicalize(d), "b")).transpose()?;
    let eph = Eph::create("sandbox")?;
    let bd = op(cl.parent(), E_SET, "p")?;
    let sr = op(bd.parent(), E_SET, "s")?;
    let ind = create_private_subdir(eph.path(), "input", 0o700)?;
    let wkd = create_private_subdir(eph.path(), "work", 0o700)?;
    let (ml, mo, dm, fm) = (
        format!("{mn}.lean"),
        format!("{mn}.olean"),
        BASE_STAGE_DIR_MODE,
        BASE_STAGE_FILE_MODE,
    );
    let sf = ind.join(&ml);
    er(verify_base_stage_permissions(dm, fm), E_SET, "p")?;
    ms(fs::write(&sf, src.as_bytes()), "s")?;
    set_mode_optb(&sf, fm)?;
    set_mode_optb(&ind, dm)?;
    let hb = cb.is_some();
    let (lp, ks): (SS, &[Lpk]) = if hb {
        ("/base:/work", &[Lpk::StagedBaseDir, Lpk::OutOleanDir])
    } else {
        ("/work", &[Lpk::OutOleanDir])
    };
    validate_sandbox_lean_path_order(hb, ks).map_err(|e| dn(E_SET, format!("{e:?}")))?;
    let (bb, bl) = (if hb { SANDBOX_MOUNT_BASE } else { 0 }, seccomp_bpf().len());
    let ([a_c, n_c, w_c, o_c], pf_b) = (p.caps, pre.preflight_blake3_bytes);
    let chk = |ro, rw, stg| {
        let (rm, wm) = (SANDBOX_MOUNT_NIX_STORE | ro | bb, rw | SANDBOX_MOUNT_TMP);
        let (cc, wt, mx) = (p.cpu_seconds_cap, p.wall_timeout_ms, p.max_export_bytes);
        verify_sandbox_policy_witness(
            true, true, true, true, 0, true, bl, rm, wm, hb, cc, a_c, n_c, w_c, o_c, wt, mx, pf_b,
        )
        .map_err(|c| dn(E_POL, format!("{stg} ({c})")))
    };
    let w1 = chk(SANDBOX_MOUNT_IN, SANDBOX_MOUNT_WORK, "s1")?;
    let w2 = chk(SANDBOX_MOUNT_WORK, SANDBOX_MOUNT_OUT, "s2")?;
    let (wc, bpf, mut ems) = (w1.work_tmpfs_bytes_cap(), eph.path().join("seccomp.bpf"), 0);
    let tc_s = wc.clamp(1 << 20, 64 << 20);
    let mk = |rs: &Path, rd: &str, fsz: u64, rw: O<&Path>, oc: O<u64>| {
        let (mut c, sp) = (Command::new(&p.bins[0]), str::split_whitespace);
        c.env_clear().args(sp(OPTB_BWRAP_BASE_ARGS));
        let mounts = [
            ("--ro-bind", cb.as_deref(), "/base"),
            ("--bind", rw, "/work"),
            ("--ro-bind", Some(rs), rd),
        ];
        for (fl, dir, dst) in mounts {
            if let Some(d) = dir {
                c.args([fl]).arg(d).arg(dst);
            }
        }
        c.args(sp(&format!("--proc /proc --dev /dev --size {tc_s} --tmpfs /tmp --chdir /work --setenv HOME /tmp --setenv TMPDIR /tmp --setenv LEAN_PATH {lp}")));
        for (k, v) in [("PATH", bd), ("LEAN_SYSROOT", sr)] {
            c.args(["--setenv", k]).arg(v);
        }
        if let Some(sz) = oc {
            c.args(sp(&format!("--size {sz} --tmpfs /out")));
        }
        let lims = format!(
            "--cpu={} --as={} --fsize={fsz} --nproc={} --nofile=256 --",
            w1.cpu_seconds_cap(),
            w1.address_space_bytes_cap(),
            w1.nproc_cap()
        );
        c.arg("--").arg(&p.bins[1]).args(sp(&lims));
        c
    };
    let mut run = |c, t, cap, l| run_bwrap_stage(c, &bpf, &mut ems, t, p.diag, cap, l);
    let mut c1 = mk(&ind, "/in", wc, Some(&wkd), None);
    let s1_args = format!("-j 1 -R /in -o /work/{mo} /in/{ml}");
    c1.arg(&cl).args(s1_args.split_whitespace());
    run(c1, w1.wall_timeout_ms(), None, "s1")?;
    set_mode_optb(&audit_single_file(&wkd, &mo, wc, E_RLIM, "s1")?, fm)?;
    set_mode_optb(&wkd, dm)?;
    let (w2m, fsz2) = (
        w2.max_export_bytes(),
        (w2.max_export_bytes() as u64)
            .saturating_add(1)
            .max(64 << 20),
    );
    let mut c2 = mk(&wkd, "/work", fsz2, None, Some(w2.out_tmpfs_bytes_cap()));
    let sh_args = ["-eu", "-c", OPTB_STAGE2_SH_SCRIPT, "e"];
    c2.arg(&p.bins[2])
        .args(sh_args)
        .args([ce.as_os_str(), p.bins[3].as_os_str()])
        .arg(mn)
        .args(roots);
    let sealed = op(run(c2, w2.wall_timeout_ms(), Some(w2m), "s2")?, E_ESC, "e")?;
    Ok(SealedSandboxExport(sealed))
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
fn xpin(s: &str) -> S {
    let mut o = s.to_string();
    for (&k, v) in OPTB_PIN_KEYS.iter().rev().zip(OPTB_PIN_VALS.rsplit(' ')) {
        o = o.replace(k as char, v);
    }
    o
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBPinnedBaseClosure(SS, BTreeMap<S, B3>, BTreeMap<S, B3>, V<S>);
impl Pbc {
    pub fn compiled_in_noble_base_defs() -> Self {
        let (r, a) = (OPTB_NBD_REQ_TABLE, OPTB_NBD_ALLOW_TABLE);
        Self::from_pins("compiled-in-noble-base-defs/v1", r, a, &["NobleBaseDefs"])
    }
    pub fn compiled_in_store_world() -> Self {
        let (r, a) = (OPTB_SW_REQ_TABLE, OPTB_SW_ALLOW_TABLE);
        Self::from_pins("compiled-in-store-world/v2", r, a, &[])
    }
    fn from_pins(id: SS, req: SS, extra: SS, ens: &[&str]) -> Self {
        let parse = |tbl: SS| {
            let (mut pfx, mut it, mut o) = (S::new(), tbl.split_whitespace(), vec![]);
            while let Some(t) = it.next() {
                if let Some(ns) = t.strip_prefix('@') {
                    pfx = xpin(ns);
                } else if let Some(d) = it.next() {
                    let (k, r) = (xpin(t), decode_base85_digest32(d.as_bytes()));
                    assert!(r.is_ok());
                    let key = if pfx.is_empty() {
                        k
                    } else {
                        format!("{pfx}.{k}")
                    };
                    o.push((key, r.unwrap_or([0u8; 32])));
                }
            }
            o.into_iter()
        };
        let ax = PINNED_OPTB_PERMITTED_AXIOM_PINS.into_iter().map(|(k, h)| {
            let r = decode_hex32_nostd(h.as_bytes());
            assert!(r.is_ok());
            (k.into(), r.unwrap_or([0u8; 32]))
        });
        let ns_s = xpin(OPTB_NOBLE_NS_TABLE);
        let ns = ns_s
            .split(' ')
            .map(str::to_string)
            .chain(ens.iter().map(|&s| s.into()))
            .collect();
        let allow = parse(OPTB_CORE_PRELUDE_TABLE)
            .chain(ax)
            .chain(parse(extra))
            .collect();
        Self(id, parse(req).collect(), allow, ns)
    }
    pub fn closure_blake3(&self) -> B3 {
        let mut h = crate::HashBuf::new("noble-pcc-optb-base-closure/v2");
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
    () => {
        getters!(
            slice [axioms => m.0]: S;
            ref [binding => m.1]: Bnd;
            copy [verification_depth => m.2]: Vd;
            copy [statement_authority => m.3]: Sa;
        );
    };
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::option_b_sandbox::VerifiedOptionBExport as V; fn f() -> V { V { s: todo!(), base_closure_blake3: todo!(), t: todo!(), c: todo!(), f: todo!(), m: todo!() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedOptionBExport {
    s: SealedExportFile,
    base_closure_blake3: [u8; 32],
    t: B3,
    c: [usize; 2],
    f: S,
    m: Meta,
}
impl Voe {
    pub const fn dag_decl_count(&self) -> usize {
        self.c[0]
    }
    pub const fn dag_top_level_decl_count(&self) -> usize {
        self.c[1]
    }
    meta_get!();
    getters!(
        ref [sealed_export => s]: Sef;
        copy [export_blake3 => s.2, base_closure_blake3, target_theorem_ast_blake3 => t]: B3;
        str [format_version => f];
    );
}
fn me<T>(r: Result<T, OptionBNoStdError>) -> RRes<T> {
    r.map_err(|e| {
        let c = match e.code {
            E_NOSTD_OPTB_PARSE_INVALID | E_NOSTD_OPTB_INVALID_NAT_LIT => E_EXP,
            E_NOSTD_OPTB_BASE_DIGEST_MISMATCH => E_UNPIN,
            E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH => E_BIND,
            E_NOSTD_OPTB_STMT_MISMATCH => E_PROP,
            o => o,
        };
        dn(c, e.message)
    })
}
fn parse_dag<R: Read>(reader: R) -> RRes<Dag> {
    let mut dag = Dag::new_empty();
    let mut r = BufReader::with_capacity(64 << 10, reader);
    let (mut buf, mut ln, mut any) = (V::with_capacity(4096), 0usize, false);
    let lim = MAX_OPTB_NDJSON_LINE_BYTES as u64 + 1;
    while {
        buf.clear();
        er((&mut r).take(lim).read_until(b'\n', &mut buf), E_EXP, "l")? > 0
    } {
        ln += 1;
        ensure_dn!(
            buf.len() <= MAX_OPTB_NDJSON_LINE_BYTES,
            E_EXP,
            "L{ln} byte limit"
        );
        any |= me(dag.ingest_ndjson_line(&buf, ln))?;
    }
    op(any.then_some(dag), E_EXP, "e")
}
fn req_decl<'a>(dag: &'a Dag, nm: &str, want: O<Dk>) -> RRes<(u32, &'a ExportDecl)> {
    let (miss, poly) = if want == Some(Dk::Thm) {
        (oe!("THEOREM_MISSING"), oe!("POLYMORPHIC_THEOREM"))
    } else {
        (E_BIND, E_BIND)
    };
    let hit = dag.names().lookup_dotted(nm).and_then(|k| {
        dag.get_decl(k)
            .filter(|d| want.is_none_or(|w| d.kind == w))
            .map(|d| (k, d))
    });
    let (k, d) = hit.ok_or_else(|| dn(miss, nm))?;
    op(d.level_params.is_empty().then_some((k, d)), poly, nm)
}
fn req_def<'a>(dag: &'a Dag, nm: &str) -> RRes<(u32, &'a ExportDecl, u64)> {
    let (k, d) = req_decl(dag, nm, Some(Dk::Def))?;
    Ok((k, d, op(d.value_expr, E_BIND, nm)?))
}
fn in_prelude(dag: &Dag, id: u32) -> bool {
    let ns = dag.names();
    let core = OPTB_CORE_PRELUDE_TABLE
        .split_whitespace()
        .step_by(2)
        .take_while(|t| !t.starts_with('@'));
    OPTB_EXTRA_PRELUDE_TABLE.split(' ').chain(core).any(|s| {
        xpin(s)
            .split('.')
            .next()
            .is_some_and(|p| ns.in_protected_namespace(id, p))
    })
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
        if a.len() >= 2048 {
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
    (is_c(h, "Eq") && a.len() == 3).then(|| (a[1], a[2]))
}
pub fn optb_all_consts(e: &Ast, mut p: impl FnMut(&str) -> bool) -> bool {
    let mut st = vec![e];
    while let Some(c) = st.pop() {
        match c {
            Ast::Const(n) | Ast::ConstLevels(n, _) => {
                if !p(n) {
                    return false;
                }
            }
            Ast::App(f, a) | Ast::Lam { ty: f, body: a } | Ast::ForallE { ty: f, body: a } => {
                st.extend([&**f, &**a])
            }
            Ast::LetE { ty, val, body } => st.extend([&**ty, &**val, &**body]),
            Ast::Proj {
                type_name: n,
                idx: _,
                struct_expr: s,
            } => {
                if !p(n) {
                    return false;
                }
                st.push(s);
            }
            Ast::BVar(_) | Ast::Sort(_) | Ast::NatVal(_) | Ast::StrVal(_) => {}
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
    let (inc, lc) = (
        "X86_64StoreWorldSem.swInclusiveStepBound",
        "X86_64CallLinkSem.LinkedCallee",
    );
    let no_link = optb_all_consts(pr, |n| n != inc && n != lc);
    if is_c(h, "And") && a.len() == 2 && no_link {
        let nil = Ast::app(
            Ast::Const("List.nil".into()),
            Ast::Const("X86_64CallLinkSem.LinkEntry".into()),
        );
        let chk = |e: &'a Ast, nm: &str, ar| -> O<(&'a str, &'a Ast)> {
            let (l, r) = eq_sides(e)?;
            let ((lh, la), (rh, ra)) = (spine(l), spine(r));
            let ok_eq = is_c(lh, nm)
                && lh == rh
                && la.len() == ar
                && ra.len() == ar
                && la[1] == &nil
                && la[1..] == ra[1..];
            match la.first() {
                Some(Ast::Const(c)) if ok_eq => Some((c, ra[0])),
                _ => None,
            }
        };
        let (p0, p1) = (
            chk(a[0], "X86_64StoreWorldSem.evalStoreWorldProg", 7),
            chk(a[1], "X86_64StoreWorldSem.swStepBound", 3),
        );
        if let (Some((c1, r1)), Some((c2, r2))) = (p0, p1) {
            if c1 == c2 && r1 == r2 && ob(r1) {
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
        let (act, ev) = (
            if exp.is_some() { dig(ax)? } else { z },
            exp.copied().unwrap_or(z),
        );
        validate_permitted_axiom_and_pin(nm.as_bytes(), exp.is_some(), &act, &ev).map_err(|e| {
            match e {
                OptBStmtCoreError::ForbiddenAxiom => dn(oe!("FORBIDDEN_AXIOM"), nm),
                _ => dn(E_UNPIN, format!("axiom `{nm}` Merkle digest: {e:?}")),
            }
        })?;
    }
    for (req, m) in [(true, &pb.1), (false, &pb.2)] {
        for (nm, exp) in m {
            let ko = ns.lookup_dotted(nm).filter(|k| ds.contains_key(k));
            let act = ko.map_or(Ok(z), &mut dig)?;
            validate_pinned_base_decl_digest(req, ko.is_some(), &act, exp)
                .map_err(|e| dn(E_UNPIN, format!("{nm}: {e:?}")))?;
        }
    }
    for &k in ds.keys() {
        let (ip, au) = (
            pb.3.iter().any(|p| ns.in_protected_namespace(k, p)),
            ctx.authorized.contains(&k),
        );
        validate_protected_namespace_membership(ip, au).map_err(|_| dn(E_UNPIN, ns.display(k)))?;
        verify_protected_namespace_isolation(ip, au, false, true)
            .map_err(|_| dn(E_UNPIN, ns.display(k)))?;
    }
    Ok(ctx)
}
fn ensure_art_def(b: &Bnd) -> RRes<()> {
    let has = b.expected_defs.iter().any(|d| {
        matches!(
            d.expected,
            Val::ByteListMatchingBlake3 { is_chunked_list: _, expected_blake3: h, expected_len: _ } if h == b.artifact_blake3
        )
    });
    validate_artifact_byte_binding(has)
        .map(|_| ())
        .map_err(|_| dn(oe!("MISSING_ARTIFACT_BYTE_DEF"), "a"))
}
pub(super) enum Statement<'a> {
    External(&'a Bnd, &'a Ast),
    Consumer(&'a super::option_b_stmt_builder::ConsumerBuiltObligation),
}
fn verify_sealed(s: &Sef, st: Statement<'_>, pb: &Pbc) -> RRes<Voe> {
    let (b, pr, au, dp) = match st {
        Statement::External(b, p) => (b, p, Sa::LegacyCallerSupplied, Vd::StatementChecked),
        Statement::Consumer(c) => (
            c.binding(),
            c.expected_theorem_ast(),
            c.authority(),
            c.depth(),
        ),
    };
    ensure_art_def(b)?;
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
    let cn = au == Sa::ConsumerGenerated;
    let ex = |id, a: &Ast| me(d.verify_exact_ast_public(id, a, E_PROP));
    let (edv, etm) = (
        E_OPTB_EXPECTED_DEF_VALUE_MISMATCH,
        E_OPTB_TARGET_THEOREM_AST_MISMATCH,
    );
    let ax = RELEASE_PERMITTED_AXIOMS
        .iter()
        .filter(|a| ns.lookup_dotted(a).is_some_and(|i| d.axioms().contains(&i)))
        .map(|a| (*a).into())
        .collect();
    let (_, thm) = req_decl(&d, &b.theorem_name, Some(Dk::Thm))?;
    ex(thm.type_expr, pr).map_err(|e| if cn { dn(etm, e.message) } else { e })?;
    let tb = me(d.expr_merkle_digest(thm.type_expr))?;
    let cp = |rs: &[u64], l: &str| -> RRes<()> {
        let (mut vi, mut q) = (BTreeSet::new(), rs.to_vec());
        while let Some(id) = q.pop() {
            for p in edeps(&d, id)?
                .into_iter()
                .filter(|x| !bs.contains(x) && ds.contains_key(x))
            {
                verify_protected_namespace_isolation(false, false, in_prelude(&d, p), true)
                    .map_err(|_| dn(E_UNPIN, format!("{} in {l}", ns.display(p))))?;
                for n in once(p).chain(d.inductive_siblings(p).into_iter().flatten().copied()) {
                    if vi.insert(n) {
                        if let Some(x) = ds.get(&n) {
                            q.push(x.type_expr);
                            q.extend(x.value_expr);
                        }
                    }
                }
            }
        }
        Ok(())
    };
    cp(&[thm.type_expr], &b.theorem_name)?;
    let bind_defs = [
        (OPTB_BINDING_DEF_SPEC_ID, &b.spec_id),
        (OPTB_BINDING_DEF_CONTRACT_ID, &b.contract_id),
        (OPTB_BINDING_DEF_ABI_ID, &b.abi_id),
        (OPTB_BINDING_DEF_CANDIDATE_SSA, &b.candidate_ssa_blake3),
        (OPTB_BINDING_DEF_ARTIFACT, &b.artifact_blake3),
    ];
    for (idn, h) in bind_defs {
        let (_, _, vid) = req_def(&d, idn)?;
        let lit = d.get_expr(me(d.strip_mdata_id(vid))?);
        let matched = matches!(lit, Some(ExportExpr::Lit(ExportLit::StrVal(a))) if *a == hex32(h));
        ok(matched, E_BIND, idn)?;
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
            Val::ExactDefValueAst(a) => {
                let (k, x, v) = req_def(&d, n)?;
                ex(v, a).map_err(|e| dn(edv, format!("{n}: {}", e.message)))?;
                add(Some(k), &[x.type_expr, v], Some(v), false)?;
            }
            Val::ByteListMatchingBlake3 {
                is_chunked_list: c,
                expected_blake3: h,
                expected_len: l,
            } => {
                let (k, x, v) = req_def(&d, n)?;
                use ByteListLayout as Bll;
                let dec = me(d.decode_bytes_def_with_base(
                    n,
                    if *c { Bll::ChunkedListU8 } else { Bll::FlatU8 },
                    &bs,
                ))?;
                add(Some(k), &[x.type_expr, v], None, false)?;
                let h_ok = *blake3::hash(&dec).as_bytes() == *h;
                verify_byte_list_binding(dec.len() == *l, h_ok).map_err(|_| dn(E_BIND, n))?;
            }
            Val::CompanionTheoremAst(a) => {
                let (k, ct) = req_decl(&d, n, Some(Dk::Thm))?;
                ex(ct.type_expr, a)?;
                add(Some(k), &[ct.type_expr], Some(ct.type_expr), false)?;
                vb.extend(companion_bound(a, pr, &d, &bs));
            }
            Val::BehavioralSpecAstDigest {
                expected_ast_blake3: h,
            } => {
                let (k, x) = req_decl(&d, n, None)?;
                let cd = |id| ok(me(d.expr_merkle_digest(id))? == *h, edv, n);
                let eb = |_| dn(E_BIND, n);
                match (x.kind, x.value_expr) {
                    (Dk::Def, Some(v)) => {
                        let has_nb = !nb(x.type_expr)?.is_empty() || !nb(v)?.is_empty();
                        verify_behavioral_spec_def_policy(cn, false, has_nb).map_err(eb)?;
                        add(Some(k), &[x.type_expr, v], Some(v), false)?;
                        cd(v)?;
                        ev.push((n, x.type_expr, false));
                        sd.push((n, k));
                    }
                    (Dk::Thm, _) => {
                        verify_behavioral_spec_def_policy(cn, true, false).map_err(eb)?;
                        add(None, &[x.type_expr], Some(x.type_expr), true)?;
                        cd(x.type_expr)?;
                    }
                    _ => return Err(dn(E_BIND, n)),
                }
            }
        }
    }
    let (tn, eu, edc) = (
        nb(thm.type_expr)?,
        E_OPTB_UNBOUND_NONBASE_CONST,
        E_OPTB_SPEC_BINDING_DISCONNECTED,
    );
    let cb = |rf: &Set, ow: &str| {
        rf.iter().try_for_each(|&x| {
            verify_nonbase_const_bound(vb.contains(&x))
                .map_err(|_| dn(eu, format!("{ow}->{}", ns.display(x))))
        })
    };
    cb(&tn, &b.theorem_name)?;
    for (n, id, co) in ev {
        let r = nb(id)?;
        cb(&r, n)?;
        let conn = !co || r.iter().any(|x| tn.contains(x));
        verify_spec_binding_connected(conn).map_err(|_| dn(edc, n))?;
    }
    for (sn, sk) in sd {
        verify_spec_binding_connected(tn.contains(&sk)).map_err(|_| dn(edc, sn))?;
    }
    Ok(Voe {
        s: s.clone(),
        base_closure_blake3: pb.closure_blake3(),
        t: tb,
        c: [ds.len(), d.top_level_decl_count()],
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
    let sef = Sef::from_reader(Cursor::new(raw), raw.len().max(1))?;
    verify_sealed(&sef, stmt, pb)
}
pub fn verify_option_b_export(raw: &[u8], b: &Bnd, p: &Ast, pb: &Pbc) -> RRes<Voe> {
    verify_statement(raw, Statement::External(b, p), pb)
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::option_b_sandbox::OptionBReplayVerdict as V; fn f() -> V { V { export_blake3: todo!(), c: todo!(), nanoda_stack_size_bytes: todo!(), leanchecker_paranoid_passed: todo!(), m: todo!() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBReplayVerdict {
    export_blake3: [u8; 32],
    c: [usize; 2],
    nanoda_stack_size_bytes: u64,
    leanchecker_paranoid_passed: bool,
    m: Meta,
}
impl Ver {
    pub const fn nanoda_declarations_checked(&self) -> usize {
        self.c[0]
    }
    pub const fn con_ron_declarations_checked(&self) -> usize {
        self.c[1]
    }
    meta_get!();
    getters!(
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
    pub const MIN: u8 = CON_RON_JOBS_MIN;
    pub const MAX: u8 = CON_RON_JOBS_MAX;
    pub const fn get(self) -> u8 {
        self.0
    }
    pub fn new(j: u8) -> RRes<Self> {
        verify_sandbox_con_ron_jobs(j)
            .map(Self)
            .map_err(|_| dn(E_POL, format!("{j}")))
    }
    pub fn auto_safe() -> Self {
        let cpus = thread::available_parallelism().map_or(1, |n| n.get());
        let lim = fs::read("/proc/self/limits").unwrap_or_default();
        Self(compute_safe_con_ron_jobs_from_limits(cpus, &lim))
    }
}
pub fn run_pinned_con_ron_ndjson_bytes(
    raw: &[u8],
    exp: usize,
    bin: &Path,
    ms: u64,
    l: &str,
) -> RRes<(usize, S)> {
    let (ec, eu, sha) = (
        "E_CON_RON_BACKSTOP_REJECTED",
        "E_WITNESS_UNPINNED_KERNEL",
        PINNED_CON_RON_435_SHA256,
    );
    let a = er(
        verify_nix_store_anchored_path(bin, PINNED_LEAN_435_STORE_PREFIX, "c"),
        eu,
        "c",
    )?;
    let pin_ok =
        er(fs::metadata(&a), eu, "m")?.is_file() && er(hash_file_sha256_hex(&a), eu, "h")? == sha;
    ok(pin_ok, eu, "p")?;
    let eph = Eph::create("con-ron")?;
    let f = eph.path().join("export.ndjson");
    er(fs::write(&f, raw), ec, l)?;
    set_mode_optb(&f, 0o400)?;
    let mut c = Command::new(&a);
    c.args(["--verified", "--jobs=1"]).arg(&f).env_clear();
    let out = run_pinned_cmd_bounded(c, ms.max(1_000), "c", MAX_DIAG, MAX_DIAG)?;
    let n = classify_con_ron_outcome(&out, l).map_err(|e| dn(ec, e.message))?;
    ensure_dn!(n == exp, ec, "{n}!={exp}");
    Ok((n, sha.into()))
}
pub fn replay_option_b_export_triple_kernel_with_jobs(
    v: &Voe,
    tc: &Ptc,
    ms: u64,
    jobs: ConRonJobs,
) -> RRes<Ver> {
    let (en, erio, l) = (
        oe!("NANODA_FAILED"),
        oe!("REPLAY_IO"),
        v.m.1.theorem_name.as_str(),
    );
    let ([ed, et], eph, ja, pv) = (
        v.c,
        Eph::create("replay")?,
        format!("--jobs={}", jobs.get()),
        || v.s.path_verified(),
    );
    let cfg = eph.path().join("nanoda_8mb.json");
    write_nanoda_8mb_config(&cfg, pv()?, erio)?;
    let chk = |g: usize, e: usize, c: SS| {
        ensure_dn!(g == e, c, "{g}!={e}");
        Ok(g)
    };
    let run = |sub, bin: &Path, args: &[&str], p: &Path| {
        let mut c = Command::new(bin);
        c.args(args).arg(p);
        run_scrubbed_tool(eph.path(), sub, c, tc, &[], ms, sub)
    };
    let pf = ["--fresh", "--from-export", "--verbose"];
    let [nc, cc, _] = thread::scope(|s| -> RRes<[usize; 3]> {
        let hs = [
            s.spawn(|| {
                pv()?;
                let o = run("nanoda", tc.nanoda_bin(), &[], &cfg)?;
                ensure_dn!(o.0 && o.1 == Some(0), en, "{l}: {}\n{}", o.2, o.3);
                chk(op(parse_nanoda_checked_count(&o.2), en, "s")?, ed, en)
            }),
            s.spawn(|| {
                let o = run("con_ron", tc.con_ron_bin(), &["--verified", &ja], pv()?)?;
                chk(classify_con_ron_outcome(&o, l)?, et, oe!("CON_RON_FAILED"))
            }),
            s.spawn(|| {
                let o = run("paranoid", tc.leanchecker_paranoid_bin(), &pf, pv()?)?;
                verify_paranoid_stdout_stderr(o.0, o.1 == Some(0), o.2.as_bytes(), o.3.as_bytes())
                    .map_err(|_| dn(oe!("PARANOID_FAILED"), l))?;
                Ok(0)
            }),
        ];
        let mut out = [0usize; 3];
        for (slot, h) in out.iter_mut().zip(hs) {
            *slot = h.join().unwrap_or_else(|_| Err(dn(erio, "j")))?;
        }
        Ok(out)
    })?;
    let rw = verify_replay_counts_witness(RELEASE_NANODA_STACK_BYTES, nc, ed, jobs.get(), cc, et)
        .map_err(|e| dn("E_RELEASE_OPTB_REPLAY_INCOMPLETE", format!("{e:?}")))?;
    pv()?;
    Ok(Ver {
        export_blake3: v.s.2,
        c: [rw.nanoda_decls(), rw.con_ron_decls()],
        nanoda_stack_size_bytes: rw.nanoda_stack_size_bytes(),
        leanchecker_paranoid_passed: rw.leanchecker_paranoid_passed(),
        m: v.m.clone(),
    })
}
pub fn replay_option_b_export_triple_kernel(v: &Voe, tc: &Ptc, ms: u64) -> RRes<Ver> {
    replay_option_b_export_triple_kernel_with_jobs(v, tc, ms, ConRonJobs::auto_safe())
}
