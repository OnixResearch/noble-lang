pub use super::receipt::OptionBStatementAuthority;
use super::{custody::*, dn, hex32, receipt::VerificationDepth, runner::*, RRes};
use crate::pcc_elf::*;
pub use noble_pcc_elf_core::optb_stmt_core::OPTB_BASE_DECL_DIGEST_DOMAIN;
use noble_pcc_elf_core::{
    optb_stmt_core::*,
    option_b_base_stage_core::*,
    option_b_sandbox_policy_core::*,
    tcb_parsers::{
        base_olean_stage_core::{validate_sandbox_lean_path_order, LeanPathEntryKind as Lpk},
        export_dag_parse_core::decode_hex32_nostd,
        option_b_custody_core::*,
        release_checker_core::*,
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
    io::{BufRead as _, BufReader, BufWriter, Cursor, Read, Write},
    iter::once,
    mem::replace,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::Arc,
    thread,
};
type S = String;
type B3 = [u8; 32];
type Set = BTreeSet<u32>;
type Bnd = OptionBTargetBinding;
type Voe = VerifiedOptionBExport;
type Sef = SealedExportFile;
type Sa = OptionBStatementAuthority;
type Pbc = OptionBPinnedBaseClosure;
type Vd = VerificationDepth;
type Pol = OptionBSandboxPolicy;
type Ver = OptionBReplayVerdict;
type Val = OptionBExpectedDefValue;
type Dk = ExportDeclKind;
type Eph = EphemeralPrivateDir;
type Pr = PreflightReport;
type Dag = ExportDag;
type Ptc = PinnedToolchain;
type Sse = SealedSandboxExport;
type Seb = SandboxExportBytes;
type Ast = OptionBExprAst;
pub type OptionBSandboxError = ReleaseDenial;
pub type OptionBExprAst = OptionBNoStdExprAst;
pub const OPTB_PREFLIGHT_DIGEST_DOMAIN: &str = "noble-optb-preflight/v1";
pub const MAX_OPTB_NDJSON_LINE_BYTES: usize = 16 << 20;
macro_rules! bdef {
    ($($n:ident = $s:literal),+ $(,)?) => { $(pub const $n: &str = concat!("noble_optb_", $s);)+ };
}
bdef!(
    OPTB_BINDING_DEF_SPEC_ID = "spec_id",
    OPTB_BINDING_DEF_CONTRACT_ID = "contract_id",
    OPTB_BINDING_DEF_ABI_ID = "abi_id",
    OPTB_BINDING_DEF_CANDIDATE_SSA = "candidate_ssa_blake3",
    OPTB_BINDING_DEF_ARTIFACT = "artifact_blake3"
);
pub const PINNED_PERMITTED_AXIOM_MERKLE_PINS: [(&str, &str); 3] = NOSTD_PINNED_PERMITTED_AXIOM_PINS;
pub const E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX: &str = "E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX";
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
const E_SET: &str = oe!("SANDBOX_SETUP_FAILED");
const E_ESC: &str = oe!("SANDBOX_ESCAPE_OR_FAILED");
const E_RLIM: &str = oe!("SANDBOX_RESOURCE_LIMIT");
const E_EXP: &str = oe!("EXPORT_INVALID");
const E_BIND: &str = oe!("BINDING_MISMATCH");
const E_UNPIN: &str = oe!("UNPINNED_BASE_DECL");
const E_SEAL: &str = oe!("SEALED_EXPORT_TAMPERED");
const E_CROSS: &str = oe!("FORBIDDEN_CROSSING_ARTIFACT");
const E_POL: &str = oe!("INVALID_POLICY");
const E_QUOTA: &str = oe!("EXPORT_QUOTA_EXCEEDED");
const E_PROP: &str = oe!("PROPOSITION_MISMATCH");
macro_rules! ob_get {
    (c [$($n:ident),+]: $t:ty; $($r:tt)*) => { $(pub const fn $n(&self) -> $t { self.$n })+ ob_get!($($r)*); };
    (r [$($n:ident),+]: $t:ty; $($r:tt)*) => { $(pub fn $n(&self) -> &$t { &self.$n })+ ob_get!($($r)*); };
    () => {};
}
fn has_w(l: &str, w: &str) -> bool {
    l.split(' ').any(|x| x == w)
}
fn ok(c: bool, e: &'static str, m: &str) -> RRes<()> {
    c.then_some(()).ok_or_else(|| dn(e, m))
}
fn er<T, E: Display>(r: Result<T, E>, c: &'static str, w: &str) -> RRes<T> {
    r.map_err(|e| dn(c, format!("{w}: {e}")))
}
fn ms<T, E: Display>(r: Result<T, E>, w: &str) -> RRes<T> {
    er(r, E_SET, w)
}
fn op<T>(o: Option<T>, c: &'static str, w: &str) -> RRes<T> {
    o.ok_or_else(|| dn(c, w))
}
pub(super) fn set_mode_optb(p: &Path, m: u32) -> RRes<()> {
    set_mode_checked(p, m).map_err(|e| dn(E_SET, e.message))
}
#[derive(Debug)]
pub(super) struct EphemeralPrivateDir(PathBuf);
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
            dn(E_SET, format!("canon: {e}"))
        })
    }
    pub(super) fn path(&self) -> &Path {
        &self.0
    }
}
pub(super) fn safe_remove_private_tree(root: &Path) {
    fn rm(p: &Path, d: u16) {
        if let Ok(m) = fs::symlink_metadata(p) {
            if !m.is_dir() {
                let _ = fs::remove_file(p);
            } else {
                let _ = set_mode_checked(p, 0o700);
                if d < 256 {
                    if let Ok(es) = fs::read_dir(p) {
                        es.flatten().for_each(|e| rm(&e.path(), d + 1));
                    }
                }
                let _ = fs::remove_dir(p);
            }
        }
    }
    rm(root, 0);
}
pub(super) fn create_private_subdir(parent: &Path, name: &str, mode: u32) -> RRes<PathBuf> {
    let (d, mut b) = (parent.join(name), fs::DirBuilder::new());
    #[cfg(unix)]
    b.mode(mode);
    ms(b.create(&d), "mkdir")?;
    Ok(d)
}
fn chk_ident(n: &str) -> RRes<()> {
    ok(
        !n.is_empty()
            && n.bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.'))
            && !n.starts_with('.')
            && !n.ends_with('.')
            && !n.contains(".."),
        oe!("INVALID_IDENTIFIER"),
        n,
    )
}
fn canonicalize_preserving_multicall_name(path: &Path) -> RRes<PathBuf> {
    let mut c = path.to_path_buf();
    for _ in 0..16 {
        if !ms(fs::symlink_metadata(&c), "lstat")?
            .file_type()
            .is_symlink()
        {
            break;
        }
        let n = c
            .parent()
            .unwrap_or(Path::new("/"))
            .join(ms(fs::read_link(&c), "readlink")?);
        if matches!(
            n.file_name().and_then(|x| x.to_str()),
            Some("coreutils" | "busybox")
        ) {
            return Ok(
                ms(fs::canonicalize(op(c.parent(), E_SET, "parent")?), "canon")?.join(op(
                    c.file_name(),
                    E_SET,
                    "name",
                )?),
            );
        }
        c = n;
    }
    ms(fs::canonicalize(&c), "canon")
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::option_b_sandbox::OptionBSandboxPolicy as P; fn f() -> P { P { cpu_seconds_cap: todo!(), wall_timeout_ms: todo!(), max_export_bytes: todo!(), caps: todo!(), diag: todo!(), bins: todo!() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBSandboxPolicy {
    cpu_seconds_cap: u64,
    wall_timeout_ms: u64,
    max_export_bytes: usize,
    caps: [u64; 4],
    diag: usize,
    bins: [PathBuf; 4],
}
impl Pol {
    pub fn default_hardened() -> RRes<Self> {
        let p = |b| Path::new("/run/current-system/sw/bin").join(b);
        let sw = |b| ms(fs::canonicalize(p(b)), b);
        Ok(Self {
            cpu_seconds_cap: 60,
            wall_timeout_ms: 60_000,
            max_export_bytes: 128 << 20,
            caps: [8 << 30, 64, 256 << 20, 192 << 20],
            diag: 1 << 20,
            bins: [
                sw("bwrap")?,
                sw("prlimit")?,
                sw("sh")?,
                canonicalize_preserving_multicall_name(&p("cat"))?,
            ],
        })
    }
    fn chk(self) -> RRes<Self> {
        verify_sandbox_resource_limits(
            self.cpu_seconds_cap,
            self.caps[0],
            self.caps[1],
            self.caps[2],
            self.caps[3],
            self.wall_timeout_ms,
            self.max_export_bytes,
        )
        .map_err(|c| dn(E_POL, format!("limits ({c})")))?;
        Ok(self)
    }
    pub fn with_quotas(&self, cpu: u64, as_b: u64, wall_ms: u64, max_exp: usize) -> RRes<Self> {
        let mut o = self.clone();
        (
            o.cpu_seconds_cap,
            o.caps[0],
            o.wall_timeout_ms,
            o.max_export_bytes,
        ) = (cpu, as_b, wall_ms, max_exp);
        o.chk()
    }
    pub fn with_hardened_limits(&self, nproc: u64, work: u64, out: u64) -> RRes<Self> {
        let mut o = self.clone();
        (o.caps[1], o.caps[2], o.caps[3]) = (nproc, work, out);
        o.chk()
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
    ob_get!(c [checked_bytes, line_count]: usize;);
    pub fn preflight_blake3_hex(&self) -> &str {
        &self.preflight_blake3
    }
    pub const fn preflight_blake3(&self) -> &B3 {
        &self.preflight_blake3_bytes
    }
}
#[derive(Clone, Copy)]
enum Ctx {
    No,
    Opt((usize, usize)),
    Imp,
    Open(bool),
}
struct Sc<'a>(&'a str, usize, usize, usize);
fn rej(t: &str, (l, c): (usize, usize)) -> OptionBSandboxError {
    dn(
        E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX,
        format!("`{t}` at line {l}, column {c}"),
    )
}
impl<'a> Sc<'a> {
    fn t(&self) -> &'a str {
        &self.0[self.1..]
    }
    fn p(&self) -> (usize, usize) {
        (self.2, self.3)
    }
    fn n(&mut self) -> Option<char> {
        let ch = self.t().chars().next()?;
        self.1 += ch.len_utf8();
        if ch == '\n' {
            (self.2, self.3) = (self.2 + 1, 1);
        } else {
            self.3 += 1;
        }
        Some(ch)
    }
    fn a(&mut self, n: usize) {
        let e = self.1 + n;
        while self.1 < e {
            self.n();
        }
    }
    fn e(&mut self, p: &[u8]) -> bool {
        self.t()
            .as_bytes()
            .starts_with(p)
            .then(|| self.a(p.len()))
            .is_some()
    }
    fn id(&self, i: usize, st: bool) -> bool {
        self.0
            .get(i..)
            .and_then(|s| s.chars().next())
            .is_some_and(|c| match c {
                '«' => st,
                '_' => true,
                '\'' | '?' => !st,
                '!' => !st && self.0.as_bytes().get(i + 1) != Some(&b'"'),
                _ if st => c.is_alphabetic(),
                _ => c.is_alphanumeric(),
            })
    }
    fn ss(&mut self, i: bool) -> RRes<bool> {
        let p = self.p();
        while let Some(c) = self.n() {
            if c == '"' {
                return Ok(false);
            }
            if i && c == '{' {
                return Ok(true);
            }
            if c == '\\' && self.n().is_none() {
                break;
            }
        }
        Err(rej("\"", p))
    }
    fn rs(&mut self) -> RRes<bool> {
        let r = &self.t()[1..];
        let h = r.bytes().take_while(|&b| b == b'#').count();
        if r.as_bytes().get(h) != Some(&b'"') {
            return Ok(false);
        }
        let (p, end) = (self.p(), format!("\"{}", "#".repeat(h)));
        self.a(h + 2);
        let i = self.t().find(&end).ok_or_else(|| rej("r\"", p))?;
        self.a(i + end.len());
        Ok(true)
    }
    fn ch(&mut self) -> bool {
        let mut cs = self.t()[1..].chars();
        match cs.next() {
            Some('\\') => cs.next().and_then(|e| {
                let s = cs.as_str();
                let k = s
                    .bytes()
                    .take(match e {
                        'x' => 2,
                        'u' => 4,
                        _ => 0,
                    })
                    .take_while(u8::is_ascii_hexdigit)
                    .count();
                (s.as_bytes().get(k) == Some(&b'\'')).then_some(3 + e.len_utf8() + k)
            }),
            Some(f) if !matches!(f, '\n' | '\'') && cs.next() == Some('\'') => {
                Some(2 + f.len_utf8())
            }
            _ => None,
        }
        .inspect(|&k| self.a(k))
        .is_some()
    }
    fn sg(&mut self) -> RRes<&'a str> {
        if self.t().starts_with('«') {
            let p = self.p();
            self.n();
            let s = self.1;
            let rel = self.t().find('»').ok_or_else(|| rej("«", p))?;
            self.a(rel + '»'.len_utf8());
            return Ok(&self.0[s..s + rel]);
        }
        let s = self.1;
        self.n();
        while self.id(self.1, false) {
            self.n();
        }
        Ok(&self.0[s..self.1])
    }
}
pub fn preflight_check_option_b_lean_source(s: &str) -> RRes<Pr> {
    let (mut x, mut ea, mut ad, mut ctx, mut ib, mut sg) =
        (Sc(s, 0, 1, 1), false, 0usize, Ctx::No, vec![], vec![]);
    macro_rules! rf {
        ($b:expr, $t:expr, $p:expr) => {
            if $b {
                return Err(rej(&$t, $p));
            }
        };
    }
    while let Some(&ch) = x.t().as_bytes().first() {
        let p = x.p();
        if ch.is_ascii_whitespace() {
            x.n();
        } else if x.e(b"--") {
            while x.n().is_some_and(|c| c != '\n') {}
        } else if x.e(b"/-") {
            let mut d = 1usize;
            while x.1 < x.0.len() && d > 0 {
                if x.e(b"/-") {
                    d += 1;
                } else if x.e(b"-/") {
                    d -= 1;
                } else {
                    x.n();
                }
            }
            rf!(d != 0, "/-", p);
        } else if (ch == b'"' && {
            x.n();
            x.ss(false)?;
            true
        }) || (ch == b'r' && x.rs()?)
            || (ch == b'\'' && x.ch())
        {
            (ea, ctx) = (false, Ctx::No);
        } else if matches!(ch, b'#' | b'+') {
            x.n();
            (ea, ctx) = (false, Ctx::No);
            if x.id(x.1, true) {
                let (sv, g) = ((x.1, x.2, x.3), x.sg()?);
                rf!(
                    ch == b'#' && matches!(g, "eval" | "check_failure"),
                    format!("#{g}"),
                    p
                );
                if ch == b'+' {
                    rf!(g == "native", "+native", p);
                    (x.1, x.2, x.3) = sv;
                }
            }
        } else if matches!(ch, b'@' | b'[' | b']' | b'{' | b'}') {
            x.n();
            ctx = Ctx::No;
            let w = replace(&mut ea, ch == b'@');
            match ch {
                b'[' => ad = if w { 1 } else { ad + (ad > 0) as usize },
                b']' => ad = ad.saturating_sub(1),
                b'{' => {
                    if let Some(t) = ib.last_mut() {
                        *t += 1;
                    }
                }
                b'}' => match ib.last_mut() {
                    Some(0) => {
                        ib.pop();
                        if x.ss(true)? {
                            ib.push(0);
                        }
                    }
                    Some(t) => *t -= 1,
                    None => {}
                },
                _ => {}
            }
        } else if x.id(x.1, true) {
            sg.clear();
            sg.push(x.sg()?);
            while x.t().starts_with('.') && x.id(x.1 + 1, true) {
                x.n();
                sg.push(x.sg()?);
            }
            let (td, rs) = (
                x.t().starts_with('.'),
                sg.iter().take_while(|&&z| z == "_root_").count(),
            );
            let (nm, j) = (&sg[rs..], || sg.join("."));
            let bn = matches!(nm, ["Lean" | "IO", ..] | ["System", "IO", ..]);
            match ctx {
                Ctx::Opt(op) => {
                    ctx = Ctx::No;
                    rf!(
                        matches!(nm, ["debug", ..]),
                        format!("set_option {}", j()),
                        op
                    );
                }
                Ctx::Open(_) if matches!(nm, [w] if has_w("in def theorem lemma private protected structure inductive class instance abbrev namespace section end set_option attribute example import variable universe mutual noncomputable open where deriving", w)) => {
                    ctx = Ctx::No
                }
                Ctx::Imp if !matches!(nm, ["public" | "private" | "all" | "meta"]) => {
                    ctx = Ctx::No;
                    rf!(bn, j(), p);
                }
                Ctx::Open(f) if !(f && nm == ["scoped"]) => {
                    ctx = Ctx::Open(false);
                    rf!(bn, j(), p);
                }
                _ => {}
            }
            if let Some(&la) = nm.last() {
                let z = la.strip_prefix("builtin_").unwrap_or(la);
                rf!(
                    (ad > 0 && has_w("extern csimp command_elab term_elab macro tactic simproc elab app_unexpander delab", z))
                        || has_w("sorry sorryAx admit native_decide bv_decide implemented_by ofReduceBool ofReduceNat trustCompiler run_cmd run_tac initialize", z),
                    j(),
                    p
                );
            }
            ea = false;
            match nm {
                [w] => {
                    rf!(
                        (*w == "IO" && (td || rs > 0))
                            || has_w("axiom unsafe partial opaque macro macro_rules elab elab_rules syntax declare_syntax_cat", w),
                        if rs == 0 && *w == "IO" { "IO.".into() } else { j() },
                        p
                    );
                    if rs == 0 {
                        ea = *w == "attribute";
                        ctx = match *w {
                            "set_option" => Ctx::Opt(p),
                            "import" => Ctx::Imp,
                            "open" => Ctx::Open(true),
                            _ => ctx,
                        };
                    }
                }
                _ => rf!(
                    matches!(
                        nm,
                        ["IO", _, ..]
                            | ["System", "IO", ..]
                            | ["Lean", "Meta" | "Elab" | "Core", ..]
                    ),
                    j(),
                    p
                ),
            }
            if x.e(b"!\"") && x.ss(true)? {
                ib.push(0);
            }
        } else {
            let c = x.n();
            ea = false;
            if !(matches!(c, Some('(' | ')' | ',' | '→' | '-' | '>'))
                && matches!(ctx, Ctx::Open(_)))
            {
                ctx = Ctx::No;
            }
        }
    }
    rf!(!ib.is_empty(), "s!\"", x.p());
    let mut h = crate::HashBuf::new(OPTB_PREFLIGHT_DIGEST_DOMAIN);
    h.lstr(s);
    let d = h.bytes();
    Ok(Pr {
        checked_bytes: s.len(),
        line_count: s.lines().count(),
        preflight_blake3: hex32(&d),
        preflight_blake3_bytes: d,
    })
}
#[derive(Clone, Debug)]
pub struct SealedExportFile {
    _dir: Arc<Eph>,
    path: PathBuf,
    export_blake3: B3,
    byte_len: u64,
    id: Option<(u64, u64)>,
}
impl PartialEq for Sef {
    fn eq(&self, o: &Self) -> bool {
        self.export_blake3 == o.export_blake3 && self.byte_len == o.byte_len
    }
}
impl Eq for Sef {}
impl Sef {
    fn audit_meta(p: &Path, len: u64, id: Option<(u64, u64)>) -> RRes<fs::Metadata> {
        let m = er(fs::symlink_metadata(p), E_SEAL, "lstat")?;
        let ft = m.file_type();
        let mut ok = !ft.is_symlink() && ft.is_file() && m.len() == len;
        #[cfg(unix)]
        if let Some((d, i)) = id {
            ok = ok && m.dev() == d && m.ino() == i && (m.mode() & 0o777) == 0o400;
        }
        #[cfg(not(unix))]
        let _ = id;
        op(ok.then_some(m), E_SEAL, "audit")
    }
    pub fn path_verified(&self) -> RRes<&Path> {
        Self::audit_meta(&self.path, self.byte_len, self.id)?;
        Ok(&self.path)
    }
    pub fn open_verified(&self) -> RRes<fs::File> {
        er(fs::File::open(self.path_verified()?), E_SEAL, "open")
    }
    ob_get!(c [export_blake3]: B3; c [byte_len]: u64;);
    pub(super) fn from_reader<R: Read>(mut r: R, max: usize) -> RRes<Self> {
        let dir = Eph::create("sealed-export")?;
        let path = dir.path().join("export.ndjson");
        let f = ms(
            fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&path),
            "sealed",
        )?;
        let (mut w, mut h, mut n, mut buf) = (
            BufWriter::with_capacity(64 << 10, f),
            blake3::Hasher::new(),
            0u64,
            vec![0u8; 64 << 10],
        );
        loop {
            let k = er(r.read(&mut buf), E_ESC, "stream")?;
            if k == 0 {
                break;
            }
            n = n.saturating_add(k as u64);
            ensure_dn!(n <= max as u64, E_QUOTA, ">{max}B");
            h.update(&buf[..k]);
            er(w.write_all(&buf[..k]), E_ESC, "stream")?;
        }
        ms(w.flush(), "flush")?;
        drop(w);
        ok(n != 0, E_EXP, "empty")?;
        set_mode_optb(&path, 0o400)?;
        set_mode_optb(dir.path(), 0o500)?;
        let _m = Self::audit_meta(&path, n, None)?;
        #[cfg(unix)]
        let id = Some((_m.dev(), _m.ino()));
        #[cfg(not(unix))]
        let id = None;
        Ok(Self {
            _dir: Arc::new(dir),
            path,
            export_blake3: *h.finalize().as_bytes(),
            byte_len: n,
            id,
        })
    }
}
macro_rules! sef_del {
    () => {
        pub fn sealed_export(&self) -> &Sef {
            &self.sealed
        }
        pub fn export_blake3(&self) -> B3 {
            self.sealed.export_blake3
        }
    };
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedSandboxExport {
    sealed: Sef,
}
impl Sse {
    sef_del!();
    pub fn byte_len(&self) -> u64 {
        self.sealed.byte_len
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SandboxExportBytes {
    raw_ndjson: Vec<u8>,
    export_blake3: B3,
}
impl Seb {
    ob_get!(r [raw_ndjson]: [u8]; c [export_blake3]: B3;);
}
fn audit_single_file(d: &Path, exp: &str, max: u64, se: &'static str, l: &str) -> RRes<PathBuf> {
    let mut fd = None;
    for e in er(fs::read_dir(d), E_CROSS, l)? {
        ok(fd.is_none(), E_CROSS, l)?;
        let e = er(e, E_CROSS, l)?;
        let p = e.path();
        let m = er(fs::symlink_metadata(&p), E_CROSS, "lstat")?;
        let ft = m.file_type();
        ok(
            !ft.is_symlink() && ft.is_file() && e.file_name().to_str() == Some(exp),
            E_CROSS,
            l,
        )?;
        ensure_dn!(m.len() <= max, se, ">{max}");
        fd = Some(p);
    }
    fd.ok_or_else(|| dn(E_ESC, format!("{l} missing `{exp}`")))
}
pub fn validate_crossing_output_dir(d: &Path, max: usize) -> RRes<Vec<u8>> {
    let (p, mut raw) = (
        audit_single_file(d, "export.ndjson", max as u64, E_QUOTA, "crossing")?,
        vec![],
    );
    er(
        er(fs::File::open(&p), E_CROSS, "open")?
            .take(max as u64 + 1)
            .read_to_end(&mut raw),
        E_CROSS,
        "read",
    )?;
    ensure_dn!(raw.len() <= max, E_QUOTA, ">{max}");
    op((!raw.is_empty()).then_some(raw), E_EXP, "empty")
}
fn is_rlim(ec: Option<i32>, d: &str) -> bool {
    matches!(ec, Some(134 | 137 | 139 | 152 | 153)) || {
        let l = d.to_ascii_lowercase();
        "out of memory|cannot allocate memory|std::bad_alloc|memory allocation|cpu time limit|\
file size limit|maximum recursion depth|deterministic timeout|no space left on device|\
too many open files|resource temporarily unavailable|cannot fork|pthread_create|\
failed to create thread|killed"
            .split('|')
            .any(|k| l.contains(k))
    }
}
fn open_bpf(bpf: &Path) -> RRes<Stdio> {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        if !bpf.exists() {
            ms(fs::write(bpf, seccomp_bpf()), "bpf")?;
            set_mode_optb(bpf, 0o400)?;
        }
        Ok(Stdio::from(ms(fs::File::open(bpf), "bpf")?))
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        let _ = bpf;
        Err(dn(oe!("SECCOMP_UNSUPPORTED"), "linux x86_64 required"))
    }
}
fn jopt<T>(h: &mut Option<thread::JoinHandle<T>>) {
    if let Some(x) = h.take() {
        let _ = x.join();
    }
}
fn run_bwrap_stage(
    mut cmd: Command,
    bpf: &Path,
    el: &mut u64,
    wall: u64,
    me: usize,
    cap: Option<usize>,
    l: &'static str,
) -> RRes<Option<Sef>> {
    let mut ch = ms(
        cmd.stdin(open_bpf(bpf)?)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn(),
        l,
    )?;
    let (so, se) = (
        op(ch.stdout.take(), E_SET, "stdout")?,
        op(ch.stderr.take(), E_SET, "stderr")?,
    );
    let mut oh = Some(thread::spawn(move || -> RRes<(Option<Sef>, Vec<u8>)> {
        if let Some(m) = cap {
            return Ok((Some(Sef::from_reader(so, m)?), vec![]));
        }
        let mut b = vec![];
        er(so.take(me as u64 + 1).read_to_end(&mut b), E_ESC, l)?;
        ensure_dn!(b.len() <= me, E_RLIM, "{l} >{me}");
        Ok((None, b))
    }));
    let mut eh = Some(spawn_bounded_reader(se, me));
    let st = wait_child_bounded(&mut ch, el, wall, E_RLIM, E_ESC, l, || {
        jopt(&mut oh);
        jopt(&mut eh);
    })?;
    let eb = join_bounded_pipe(
        op(eh.take(), E_ESC, "stderr")?,
        E_ESC,
        E_RLIM,
        l,
        "stderr",
        me,
    )
    .inspect_err(|_| jopt(&mut oh))?;
    let res = op(oh.take(), E_ESC, "stdout")?
        .join()
        .map_err(|_| dn(E_ESC, l))?;
    let u = String::from_utf8_lossy;
    let fail = |d: S| {
        dn(
            if is_rlim(st.code(), &d) {
                E_RLIM
            } else {
                E_ESC
            },
            format!("{l} ({:?}): {d}", st.code()),
        )
    };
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
    base: Option<&Path>,
) -> RRes<Sse> {
    let pre = preflight_check_option_b_lean_source(src)?;
    chk_ident(mn)?;
    ok(
        !mn.contains('.') && !roots.is_empty(),
        oe!("INVALID_IDENTIFIER"),
        "mod/roots",
    )?;
    roots.iter().try_for_each(|r| chk_ident(r))?;
    let (cl, ce, cb, eph) = (
        ms(fs::canonicalize(tc.lean_bin()), "lean")?,
        ms(fs::canonicalize(tc.leanexport_bin()), "leanexport")?,
        base.map(|d| ms(fs::canonicalize(d), "base")).transpose()?,
        Eph::create("sandbox")?,
    );
    let (bd, ind, wkd) = (
        op(cl.parent(), E_SET, "parent")?,
        create_private_subdir(eph.path(), "input", 0o700)?,
        create_private_subdir(eph.path(), "work", 0o700)?,
    );
    let (sr, ml, mo, dm, fm) = (
        op(bd.parent(), E_SET, "sysroot")?,
        format!("{mn}.lean"),
        format!("{mn}.olean"),
        BASE_STAGE_DIR_MODE,
        BASE_STAGE_FILE_MODE,
    );
    let sf = ind.join(&ml);
    er(verify_base_stage_permissions(dm, fm), E_SET, "perms")?;
    ms(fs::write(&sf, src.as_bytes()), "stage")?;
    set_mode_optb(&sf, fm)?;
    set_mode_optb(&ind, dm)?;
    let hb = cb.is_some();
    let (lp, ks): (&str, &[Lpk]) = if hb {
        ("/base:/work", &[Lpk::StagedBaseDir, Lpk::OutOleanDir])
    } else {
        ("/work", &[Lpk::OutOleanDir])
    };
    validate_sandbox_lean_path_order(hb, ks).map_err(|e| dn(E_SET, format!("{e:?}")))?;
    let (bb, bl) = (if hb { SANDBOX_MOUNT_BASE } else { 0 }, seccomp_bpf().len());
    let chk = |ro, rw, stg| {
        verify_sandbox_policy_witness(
            true,
            true,
            true,
            true,
            0,
            true,
            bl,
            SANDBOX_MOUNT_NIX_STORE | ro | bb,
            rw | SANDBOX_MOUNT_TMP,
            hb,
            p.cpu_seconds_cap,
            p.caps[0],
            p.caps[1],
            p.caps[2],
            p.caps[3],
            p.wall_timeout_ms,
            p.max_export_bytes,
            pre.preflight_blake3_bytes,
        )
        .map_err(|c| dn(E_POL, format!("{stg} ({c})")))
    };
    let (w1, w2) = (
        chk(SANDBOX_MOUNT_IN, SANDBOX_MOUNT_WORK, "s1")?,
        chk(SANDBOX_MOUNT_WORK, SANDBOX_MOUNT_OUT, "s2")?,
    );
    let wc = w1.work_tmpfs_bytes_cap();
    let (bpf, tc_s, mut ems) = (
        eph.path().join("seccomp.bpf"),
        wc.clamp(1 << 20, 64 << 20).to_string(),
        0,
    );
    let mk = |rs: &Path, rd: &str, fsz: u64, rw: Option<&Path>, oc: Option<u64>| {
        let (mut c, sp) = (Command::new(&p.bins[0]), str::split_whitespace);
        c.env_clear().args(sp(
            "--unshare-all --unshare-user --disable-userns --assert-userns-disabled --cap-drop ALL \
--die-with-parent --new-session --seccomp 0 --ro-bind /nix/store /nix/store",
        ));
        for (fl, dir, dst) in [
            ("--ro-bind", cb.as_deref(), "/base"),
            ("--bind", rw, "/work"),
        ] {
            if let Some(d) = dir {
                c.arg(fl).arg(d).arg(dst);
            }
        }
        c.args(sp("--proc /proc --dev /dev --size"))
            .arg(&tc_s)
            .args(sp(
                "--tmpfs /tmp --chdir /work --setenv HOME /tmp --setenv TMPDIR /tmp --setenv PATH",
            ))
            .arg(bd)
            .args(["--setenv", "LEAN_SYSROOT"])
            .arg(sr)
            .args(["--setenv", "LEAN_PATH", lp, "--ro-bind"])
            .arg(rs)
            .arg(rd);
        if let Some(sz) = oc {
            c.args(["--size", &sz.to_string(), "--tmpfs", "/out"]);
        }
        let f = |k, v| format!("--{k}={v}");
        c.arg("--").arg(&p.bins[1]).args([
            f("cpu", w1.cpu_seconds_cap()),
            f("as", w1.address_space_bytes_cap()),
            f("fsize", fsz),
            f("nproc", w1.nproc_cap()),
            "--nofile=256".into(),
            "--".into(),
        ]);
        c
    };
    let mut run = |c, t, cap, l| run_bwrap_stage(c, &bpf, &mut ems, t, p.diag, cap, l);
    let mut c1 = mk(&ind, "/in", wc, Some(&wkd), None);
    c1.arg(&cl).args([
        "-j",
        "1",
        "-R",
        "/in",
        "-o",
        &format!("/work/{mo}"),
        &format!("/in/{ml}"),
    ]);
    run(c1, w1.wall_timeout_ms(), None, "stage-1")?;
    set_mode_optb(&audit_single_file(&wkd, &mo, wc, E_RLIM, "stage-1")?, fm)?;
    set_mode_optb(&wkd, dm)?;
    let w2m = w2.max_export_bytes();
    let mut c2 = mk(
        &wkd,
        "/work",
        (w2m as u64).saturating_add(1).max(64 << 20),
        None,
        Some(w2.out_tmpfs_bytes_cap()),
    );
    c2.arg(&p.bins[2])
        .args([
            "-eu",
            "-c",
            "exec </dev/null; e=$1; c=$2; m=$3; shift 3; \
\"$e\" \"$m\" -- \"$@\" >/out/export.ndjson; \"$c\" /out/export.ndjson",
            "optb-export",
        ])
        .arg(&ce)
        .arg(&p.bins[3])
        .arg(mn)
        .args(roots);
    Ok(Sse {
        sealed: op(
            run(c2, w2.wall_timeout_ms(), Some(w2m), "stage-2")?,
            E_ESC,
            "no export",
        )?,
    })
}
pub fn elaborate_and_export_in_sandbox(
    p: &Pol,
    tc: &Ptc,
    mn: &str,
    src: &str,
    roots: &[&str],
    base: Option<&Path>,
) -> RRes<Seb> {
    let s = elaborate_and_export_in_sandbox_sealed(p, tc, mn, src, roots, base)?;
    let mut raw_ndjson =
        Vec::with_capacity(usize::try_from(s.byte_len()).map_err(|_| dn(E_SEAL, "ovf"))?);
    er(
        s.sealed.open_verified()?.read_to_end(&mut raw_ndjson),
        E_SEAL,
        "read",
    )?;
    Ok(Seb {
        raw_ndjson,
        export_blake3: s.export_blake3(),
    })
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
    pub expected_defs: Vec<OptionBExpectedDef>,
}
const PK: &[u8] = b"!#$%&'()*+,-/:;<=>?[]^`{|}~JYZ";
const PV: &str = "StoreWorld X86_64 inst _sound Sem EntryPreSat Noble Nat _frame_preserving \
Obligation Decidable Link _resource% ppend arch64Blake3 Mem Int allee check!Safe te Stmt Shift \
valida[!-ed resp_index_lf_avx512 $Of) ec Call- #RegAlloc Pro Sta";
fn xpin(s: &str) -> S {
    let mut o = s.to_string();
    for (&k, v) in PK.iter().rev().zip(PV.rsplit(' ')) {
        o = o.replace(k as char, v);
    }
    o
}
const NOBLE_NS: &str = "(<& #<& #LoopInv #Avx2& #Fnv1a& #<Eq& #Cksum& #RespIndex& #~& \
#ContractSwap& #!& J& J-ed& JSuperopt& #Hardening& (Rfc8439& (Authority=erface& \
(ComposedNvmeAuthE2E (NvmeQueueRefl}tive& (OptionBTactics";
const EXTRA_PRE: &str = "AndOp Classical ,Eq GetElem HAnd HEq HOr HPow H^Left H^Right HXor ISize \
Inhabi[d Init = =16 =32 =64 =8 Lean Neg OrOp PEmpty PLift PYd PSigma PSum Pow Quotient ^Left \
^Right Sigma Std Sum ULift USize XorOp $Add) $,EqBitV} $HAnd $HOr $HPow $H^Left $H^Right $HXor \
$LE= $LT= $Neg= | |BitV} propext";
const SW_REQ: &str = "
#<&.<AbiInitZ[ E-?:jr=#Mg71qD35?+_W.`O?%_VC^MdKhZRJ/D4#
@(<&
< eQ7:olK&oJANh8Am9(FAO[(.K4DFo<,l8'VbnIYA
<Range DP'rBrC^Yl/;(%:Zbp2i[:(.rFU?p]H'hMwiUDNc
memFramePreserved -)]#BC35P3sq`xAcn&'2Ifo+LDR@]C9`-CQ9qLcK
@#~&
~Z[ t3FYq`2`.QY7e#K$#^,uLp=.^Xn?I/>Zs&BBZL&P
CallerSavedHavoc '0()f7eD$S2bhSk:fOcx6:NKIZN)rCuZSPqo,xh&
-edC> bK*9hGZ6db8v*8c(3-&.(+nC(;V-V6R)K4^UeG?N
Zck<Disjoint N/lix`W3sK9J3bW0iPlqN:Ha(.SUwL;8OT0Z:O;9
init~Z[ ^X>Pn])rRvAG<6r+*d<wT/D;QZe(qrkLD;JYN^sw
@#!&
SW' YJD0L6eSc_^HY$0mSccJcZw@[^8DJ+'=Zfj;M8pt
!EntryPre G1KvDS(=#c;MVRFqN5TR52)qrm`tk1+:O(7W#%wq
!Yg V7(LJ8v^,MFc)E`g9$#ZRbGxfr8Pt+'NB&;:>KPB
!] UT8U#m$hrpXW9;Q)I7-:ISI,rMV1RI-UXC*?]BmR
eval!Yg 8Qo^70LhWGX)Nep9D`?ISfc8)<(cqCsc`Ob:/xKt
swS[pBound <C.h>0*b[OR''5ep*M6x)q.UQb8`/.Ud35LIS0>B
";
const SW_ALLOW: &str = "
#<&.empty< .+6xug.&D=2D#V;>Jd2/]$]DYOl)8B9^1@Rr58ov
@(OptionBTactics
(NonVacuous `cd2?%_iefuH>U-77QKpqhR]eQ:7jkoh=lEi'epF
noble_nonvacuous_of_witness )#q0m4B%K)t)`Cq*OoRpDZV):iNm(Ae4LTf],B9#
@(Rfc8439&
chacha20Block @PjfC:ddahFRLCSR,?VHD=6uNlC;n^k_9,C(vNTI
rfc232Exp}[dBlock -M'xegW=h#[c6ju6[f?3ctul[5.'-V<<5GD#$H-,
rfc232Key ]u.$$5i#bXDX=>6;Fj(%%wT)4c,xqs$iw-(<Ah;a
rfc232Nonce j%3+q3^MJpj%<(j5;xsPuW&990m$8S[SR$`FI`)`
rfc8439_2_3_2_chacha20_block_v}tor M'PEKF(lhft1@O2`*]a(q1t)XW_-Rul=(@B>?f&U
@#~&
by[sEq* $=%5@qj(HPGZP)9M2*fp;eVfK7K[V`T0penZ&16d
by[s_eq_avx512_c>% jLeG/m)w8'e61..fk*#R<_drvpt.qTV?:$ukY,Vt
by[s_eq_avx512/ YH<IvN,IP3s==OdXHV7GJOR-)-c$wuO-'g*mix[N
fnv1a* 2-=A9Vv^=`C*-;O@A<o&o?R<CKs6*`SaU*i0ulvF
fnv1a_hash_u8_c>% Ik5kO*00mRW/%j@6/3h7*lR2i/=6wKI+=X2-12_`
fnv1a_hash_u8/ gO]II&t)jkLjvK93ER,u<-7g^:GXdmZl2-E(L,rk
{_c>% WTR%DC]/.Rc$F>Rn(3q)ItdTf0=i^L1iUn5JWF[b
{/ quW:Fga%LPm7mlRHKVwE[?X7s?4tv8[OE<SB$B7g
rfc1071_cksum_u8_c>% BYJ`oUYTLamDcG-;cS2?I'd<372BQjFX2FWuiaTY
rfc1071_cksum_u8/ bo+^F)pM?'fJEgNJ<EH/dbM17oO=DHNnL*gKxtBw
rfc1071* '96FG7KVPCBT+%(s.s)WKdN:]Z#kSm#HJd1W)l=_
@#ContractSwap&
by[ClassScannerContract r8vF64sYk[&&g2@TZ*ZL%ru`c<Hdk`fd[p^[HXF<
by[ClassScanner* ,D_)]lQO#tX,aI$)2A.=f98KIAL#v=Df]w,anZP8
ex}K1Avx2C> G/erQ1Q`^Rk($^Si4K40N4bMVZN@Yccd<:R?HQ?C
ex}K1Avx2PeakZck l*>=;'?s#2+c?_QM])@?b?LHqJbg>IeAg;DsD@`m
k1_avx2_c>% *x+JwZ`o1%i7Y.$(QLtIXFU/w$Il<+(/(w6_Rtc%
k1_avx2/ c(fGoEvnc4t@[J#Hw+#7@h=bRFL=JsIs`7`+EcKm
@#!&
Ex}!-ed ^NE],>Gg-gDEfm6:&sT%V9s$rOGm)s`p_o9,6(<6
Ex}!-edWithRes l&>QboWmaDi>/TG>,We@f17C[eWwD_bQqcNqwS31
SWYgSafe `gS>m=ft2.3v,^t67e@]hITZf7'TuFMt:10'atS9
SW]Safe lhGCAi'=qc,e2kZK80?OWqUH6p#k*^Qk4R_<pL[W
ch}kSW' oBF6uLne)>3wWEana%6w_kqBeEPhv6iN7<GgGoBd
ch}kSW'% 3<mdN:KwaenEs`]q)_7cnm8H?X[8fwgsX]gVh41M
ch}kSW'%_full EX.d3+wf)_'-WWjYnQSDqx7umd8+=,O2U7%>LLX/
? ,QlAX(MaXJ_v;h_^8tiBcIPFpjSR*((9i*x*uI+)
?WithC>s Y<G-g9q]wD[:Y8f-]O3ZF0[-5jn<1+KX7k%np+G*
?WithC>s% lEGC@BF.(cgr8x+#ICkiL$'lJjH_=d9[gox#M%6q
?% Xq/]j,^)7utha8THD'FA4G.+Of'6M51j=p8c8tWi
eval!]_preserves_unwrit[n W$'XejRt@$@glOm6Ot5[8JA%%biepx;s4`J;`Gq)
swInclusiveS[pBound r$P`/[K.dR310j]C[YrW9<7@u`&#]ThZKh8btxs&
swZticZckBound t2%4k4rPN^tDB9ceqK2KlOvJg5m-jJ-HM0n>?b8_
` dRGpX``F*<nd9UcR[=jk=ksr7OqE-;34Smf3c<JX
`_inclusive% T-<1)K[cYP3oV5kIw?)PSx$_52Pm'$RWgLFeT9C0
`% pcPsm_=9SM*/YnsqAL<5W;m:e^KX92VekChlldmB
@#!&.SW]Safe
eq_11 UH8:b-p*v+bcO^])1mbH(LgpW[<'rTNDhOSrcS&?
eq_13 LJ^k+Qm(,K7v`vlA2p4niR_D;].SD0<p=Rm,hccD
@#!&.eval!]
eq_11 UEYV(1JXiluBE''S04ursZx_[1^5[@WonpF1@OVv
eq_13 Z7k<;>VmvSW?mw)CU:D$F)Y$8&[w?VCs4xZbPSww
";
const CORE_PRE: &str = "
Add d;tI'X4m+:A;e&3V?68:2udfs[m]K<Jg8.F5;hNr
And ,x%mXr#u)vXKUA-ku5W)76luKa'-wR^V,pS,8UUf
A: /sBEC:RhFCWQbtE1PNd&=A-@ZjMukp&B=dpCC5,b
A:.a: WTBiE9$9h@</S8&&-,>']`DTB8iC)sTNF>P&X99Z
Array M888jrKQYU@*LZX`%A^t5dA?TLX*VvRVgWc-Ycjf
BEq 7](EBC]jmA8lZ@DQd=<f4=@_$NwG7:+`daQTk#E<
BEq.beq GLKW8YSmFOnDZx=^@SdV?7)o`D<.KoOW5b*4-8>`
BitV} avdVfZ3@4su>>_=AECw>D#;Lcr+m0Vf3<;AAuv;9
Bool =%]uv+>Ql#ZoUUa+,om'[WlVdc<*4UGrm01K:fVP
By[Array +CavOK>W=pQdJs%E#7rFh5hnPP=?0Ri#iXZdh/m0
Char oOJkCOq0W19NFCda5wY,Yfem3oI+'2F23%A2DAe8
, KsM+khZRX@5-Qm&ZC^nhOCaniR8wX9`r]pUecg7t
Div /Vpj'AhH^35Mo&[G0*AYu7>U%urY8v<p<4>t$Cm9
Empty `fY`dH6MkZq=PmZ(aaQx6d['NAb<M@nPetFZt%xQ
Eq R^.'2IaoJ/ra=2*ECRW]i2]2=%BhuWoNH]I1c@AL
Exists %MAC4GveipeUhH3Pf_WC`VStWno6QqS+M/,8W`hv
False 3KNC&;]B_%rDf-O1P7[mFQ[PM-kd.^[2v`K9]0s$
Fin p*?WTRHi0mrS-hv.jB.5L2La]^/WlaRpBx-OL1$T
GE.ge 3:)B;mxM(vku$)G[sb:TbrPt2nD-.V>H:l6Kd1oY
GT.gt bDuQ/lvP'^O&aB)YwG-44@el1Y(bI;;5_?[`N=-$
HAdd.hAdd #JrOY[i*/nZ0aPp_:uZc?X3eE^X*&Z_JYPo9?3#<
HA: W,^1..s7>k<'ltL^ZQ'4$^FSnk&S?[e$xV,2,FIW
HA:.hA: )X_Ja&NX(R.R0`&=q86.+m,6F;`D>/mVBj&*YxLc
HDiv WA_d2&&(3Z0iFRm*Bi.9Q4It<54Qq^&;+P[JX70b
HDiv.hDiv 9'fICP<tr3F$pw+m3EA@N'`0AJ82C4:#56._@:fk
HMod.hMod +`)Lh5*)]7g#a%v97JkrP2l2b?$0Zq)p,)1>n-nS
HMul 48a>OfVI5ldm.jw0,f,Y]9oU/:IgvDJ_gQL0g`vH
HMul.hMul FIQW$/BWOf6JA`c^3]`oQYJ;4F)&Ej]=r;CDAdXf
HSub uwSP#dchG<'QQ?GbZSTV=/n)/-[;sBpQ9.%DXXcK
HSub.hSub EkoENAIk_=TKlXjB*=JRi3u_7:-@(<IqJr?01'``
Iff oVSMx/DUb>)L86p&`RTElNM'e&<6^&f3;NMW8Dg9
LE /1th.R,EdMI27)a8Ac)(T9Om4Sh;sF*r@R&DM3';
LE.le K-kimNR0^(]Kj*)Z7=^a9_*rb[9S:9h(RT;QcH)S
LT ;h,f;^4Li6DuX^3p];&mIDWmsq4vRhU%ZwD3Y-+t
LT.lt ^`>ldXcFP7-F4);<DAu-o]+lo#[Soe=&4MHbFkhZ
List _HET6)KD_TeCOTI-bQs/J0k6_ZFxqLf:Qr]-m:T'
<bership e]sZujp+w+6DbgO)_N#pNk>DHu`rYV7K92E.R;xk
Mod FeP#@W1CC6PZbk/9J%>MAD/<n>HO1*Q)DP]?0jl&
Mul p':u]C/q$'EGRRgnXHWEiBoDe+C0$9_n@,l_wBY9
) a:GgN`I/b_G3o,q)Qq)O>>1?1]&pi*CX00eN@lM=
Ne Fw/ie0>pSYWvJGTpt$kM2N*4q%pXxG2Otvbt41&?
Nonempty ,8%A2M<DJwq1DcUaPe7mK89x=I-R943.YJ7/0CL:
Not rt8_iAhOE'Pf3F*0<K;6#ew-^$RY^RKd]</^f]wx
Of) Kw(O-_pcwOP=@6s>-nEkm7rGLks_d=U<`ZAiUOpC
Of).of) kln*7+/*GRGZ9cg^ITQT-Hb^JGk2eFVM_ZCVl;)e
Option 8L[cPS.`aG4I#XWN]Aep>AUnQLIir?t`NIZH+$2U
Or 8xCC8N:)u4[Fi7@`:luUn1A_xIr%L=n7np<<o$6?
PUnit 7A[TMrVQ0(3Y+[>Gb?Dmls/#w+J*ve^7[T<<IA^D
Yd >87Vk>ME1i-_UKg1vY[1$e6[H`.8MG/fVYGs&2'm
Quot ZjgKa5F^IvRG:`3ZOY_J[h[v`32T?A&Ll2)GfOrG
String )[3`7Pq'%5jwDb9(f_*9Hb)m824<J*YS>2H=HMVl
Sub ]lq&gBB9s[*<1I@6d7p()6xGUSRa/I8pa^`ZB63t
Sub.sub #cK*TN&fis%M2*kL$xX7[b.$6Ru91b^,b4rp0C/V
Subtype '&ftvQ:>CYc1GD7DXFDli&;[p5xX:D=kvlmgMbFs
True O&<;t9wY,>`L4/M#0B2F8i.J6CQJP%4x`(vU,0gj
U=16 ]Q<KU[X$pBU``-K[ek4V5FsO(qV-1]rmV8kC4$A$
U=32 &33BP2;V7$Q&6m)hVC$V$=m3Ir_`o1&1:'I8cbFc
U=64 TU0F3,`#tB4ZPKYHjq`$'aw/[CctX/(axx&2O:gt
U=8 `8_:-he;8-K`@8Lj2pf3Zpg.[HJkpb`fpvJ[0AG[
Unit A(ltUqB[bP3lbR<L[^W[G$7YZ[89Zes8VbfZHva-
$BEqOf,Eq AKU`=^sSKT3q_bQ3b9QBBjpP[CN$Il7HYK#-tp$]
$,EqBool 9PljFK#0tY&q%[j8?K/aANI*Y'4:rZ;8Nc7c`ehx
$,Eq) LZ;mZaRT=Rb<5a`Y7i=i-0Ysx@;<-4Kdr'CgC[.H
$HAdd mQ+8$p-Qplbf[8la/q4xi3dFYMU2:^R]u;tQ9Tt5
$HA:OfA: D_PAQdq4q71FApR`4JIF([s8*1TSRUL]M@%#<9Ld
$HDiv -uFa]VFc4SN&)ge^3',hT`cn]qP/gxRBdUZH_$Y;
$HMod +7G-a$FnZC,C?`MW1=v?1](4gm&0t^6P`4JZWO'Y
$HMul nfQOvK5PFPF`7:]rLj/pW]72#.%CV_=%NH7lf,xg
$HSub R_I;bigkIIWTascL4e1@jkd>q%XmBX/x+TTZ+wJA
$LE) e(]>I@3V3b8r.aH;3Z1&bC@6h*ud1j;ISVfQducb
$LT) p2fJIPnVab6F4C:27r+K'[Lh>JOt5d?gR^-IR'iI
$Mul) .hZD$b/UcY2d.7#TgHhAcPL_eRY1(QZ:i+BkSOb$
|) A)r8oT(i&Ogd^X9EhKsK5p`uY'FFm)sE)=PD#)qq
$Sub) #<$8hFU:n,+Prh_05OFT<(Z#B8RR+B.afex0p;F;
@BitV}
$Add CdBLY=k3wqf7bdKcW9bM2,72_<(e4eQqAI]j*6,D
of) 8(h=muA90jtmpUbMEql6Ucw?qG;1Lk)g`+BmYMLZ
to) sloV@]0@$:Xn6VM,.W_Ev8e:vlgmdW#oKMT<$p:_
@List
a: ,A+6K%Yfu>&gH4WFJ^3l3Qi)XaqX$qKLJ#@*3dUd
flat[n np:*%$2rTCBO<<1H_Dlc7eo11UrusI2D9m-9ej=w
$A: d$X.5mkdpT*LQ)M-CkS]ij[ZC^p/'uXY`wh9gBh<
@)
add 2*O9+#*HfG[PV:joH.+r`v#@kO7=nV;]FJg1?ULo
div MH&YnE%<-S1R0=HFHg:sF%P&J6mZETt&]-=l4_ph
$Div qhtC^$A+nfS/s(s<Wnc&.bNaZrC4rtg4EH/-5CEF
$Mod Fd%@(>.-.mUAKGicVdEbWm>NM./A<CE(>.*@3Irq
mul a@B$ibPkGKB9TrgCQQ:s.TSx7m09uw3qi6N<?8;,
sub qAh[>Ogfkt*V<g=LFP0#p8(&R[qi5.RO4U.)lVFx
@U=16
| V>w<IU,CVgJ<WIlq0wD@<iIqB^VOxZb*YbO]&c'Y
of) d&AK$QDWq.E,oR__?;0Y&>rSe*=xbm+7@x'WH.'-
@U=32
| 2,LRO1PY9b/^J:hq=]M]nrD)+RkDSsi1vXVY6LNr
of) [6[oK/bABHhSu>X7tw[JZP1&jC)8=EZBKYbUKKlM
@U=64
| J/9;<p[u&cT8NxI@uW-vDnH4=QaF_$Lx=b7imcGl
of) DcAc->Q2,0qT]EU1_fU=]xsCdc7G2fcIx,t<v[3`
@U=8
| 5+-v+7(T(3K)[m%Hjd=/8_v1=AGjxx0nFj7BF%X/
of) [b&c7/VZoM(#4DHXPlX#D:Sb[H%]0-ADvV.OV]89
";
const NBD_REQ: &str = "
@(BaseDefs
CtLeakEvent Kh'<Qv5BoN0bP>`lYxcnVpbv.MWq4Ilg;=OgdX@K
CtS}retIndependent *jYHY8udECQw4f8s1,ncNKdt#-]B8P4m@dM,#[3=
CtTrace q:k<uN_u.C0;gwFa*7jpSKa22LD99?,G_jWjXNCb
' (6PNF.q>s45669_g.mpEsdZLqS?a,.>8>Vj_[%N8
< 35HCN7@NrKjq-M<r0Kv&[?eG9UNq.>?g;qOEo7b<
<AbiInitZ[ ABs*Qv'j4R^#<4Damm=daD:s;@TJnUK75NBl)2Hm
<Range ,vK8pY.<mwGS0p2v-_L6PFOT$PwlYf;x%3LAvmi+
SW' 'mXYCRj^1(2/j-/&8l4PlEIB<Nlo5inn&@9:)oH=
Zck<Disjoint K*6<GC6tSInm`69)'6dAo?T[hdcVV2_dV0%YWKkK
!EntryPre BP:xU.'6H>'eB]pQq?SFVSK<><K/ktF::=AaTisK
!Yg [dlMN5(o_jE+=BN$KJp&nojujA4;_6)XkII]i>oh
!] jUvJOZUTH?GpJ>'<YQ4qHSYnQUap`wiYTaY/lgBs
cond< <;ec72*aP%Mjd`T'd#'gT/Ql(Q8.7-6X#-Y=8^k8
eval!Yg HYfrS2L@cf_Nqojldr49@'_xhRZq.;DFVx32fx[F
linkTableWellFormed %KFlf<vv_ZG1Q#2MqAwCUl1I.ea;suks]t?af/Pk
memFramePreserved @SrIA(Kg^2*5OL.hu^t2>H[/Y7)igMYT,C?nH-o+
mk-Env iS%.0c&cVY]g%2Y1]n2134&/Y]3_^9cA`eo<3`91
readU64 G>m#u;W%KC)t03I3#fc0]^FFr-?kqE=ORhE^(+JD
seqSW]s M^2SQUYv>t@ItqC$82c,bS]g-7*aPjf7.VT^'n8)
spanAuthorized al]Y$[f1Ms;)+NN9.>:^o&Si>F.3)aqmBro=dljs
wri[U64 KIjgd0m'8TV+gs=4i)2q1Us,*g^k,@2<7[0#-Nw(
";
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
const NBD_ALLOW: &str = "
(BaseDefs.eval!].eq_13 kX#/RLu&Yc&t7pa5:D,0EKVlgSvpoP0H1X;p>JF4
@A;By[Yof
a;Ct+ gAPQD;`E457KHcIsOmkdYx+Xs/0w5=E3q+tA5:EY
a;Op1+ U=dH#dx;gLDHcof^TPbMXewoOVHU=,Q=9L]qsqie
a;Op2+ /#>6qdaAG/`bxoCb=2YJHvxnU/X-p?Q5wta@I:??
@(Refl}tiveParseBy[Yof
parseGa[1Ex}+ cL[UAdt1DUhGAHF+J)w)V++>AG;$*'`*B+uJFlDn
parseGa[2Ex}+ v/7FgEDvjF3J=mV^%0T:?:v+'cO<4xTKnY_8`M/+
parseGa[sCt+ 2NWMq3.rFP41`Ws/?&R[,*lv+70D@_:c[)YMB@YM
";
fn dec85(s: &str) -> B3 {
    let (b, mut out) = (s.as_bytes(), [0u8; 32]);
    assert!(b.len() == 40);
    for (i, ch) in b.chunks_exact(5).enumerate() {
        let mut v = 0u64;
        for &c in ch {
            assert!((b'#'..=b'x').contains(&c) && c != b'\\');
            v = v * 85 + u64::from(c - b'#' - u8::from(c > b'\\'));
        }
        assert!(v <= u64::from(u32::MAX));
        out[i * 4..i * 4 + 4].copy_from_slice(&(v as u32).to_be_bytes());
    }
    out
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBPinnedBaseClosure {
    id: &'static str,
    req: BTreeMap<S, B3>,
    allow: BTreeMap<S, B3>,
    ns: Vec<S>,
}
impl Pbc {
    pub fn compiled_in_noble_base_defs() -> Self {
        Self::from_pins(
            "compiled-in-noble-base-defs/v1",
            NBD_REQ,
            NBD_ALLOW,
            &["NobleBaseDefs"],
        )
    }
    pub fn compiled_in_store_world() -> Self {
        Self::from_pins("compiled-in-store-world/v2", SW_REQ, SW_ALLOW, &[])
    }
    fn from_pins(id: &'static str, req: &'static str, extra: &'static str, ens: &[&str]) -> Self {
        let parse = |tbl: &'static str| {
            let mut pfx = S::new();
            tbl.lines().filter(|l| !l.is_empty()).filter_map(move |l| {
                if let Some(ns) = l.strip_prefix('@') {
                    pfx = xpin(ns);
                    return None;
                }
                let (k, d) = l.split_once(' ')?;
                let k = xpin(k);
                Some((
                    if pfx.is_empty() {
                        k
                    } else {
                        format!("{pfx}.{k}")
                    },
                    dec85(d),
                ))
            })
        };
        Self {
            id,
            req: parse(req).collect(),
            allow: parse(CORE_PRE)
                .chain(PINNED_OPTB_PERMITTED_AXIOM_PINS.into_iter().map(|(k, h)| {
                    let r = decode_hex32_nostd(h.as_bytes());
                    assert!(r.is_ok());
                    (k.into(), r.unwrap_or([0u8; 32]))
                }))
                .chain(parse(extra))
                .collect(),
            ns: xpin(NOBLE_NS)
                .split(' ')
                .map(str::to_string)
                .chain(ens.iter().map(|&s| s.into()))
                .collect(),
        }
    }
    pub fn closure_blake3(&self) -> B3 {
        let mut h = crate::HashBuf::new("noble-pcc-optb-base-closure/v2");
        h.cstr(self.id);
        for m in [&self.req, &self.allow] {
            h.u64(m.len() as u64);
            h.kv_map(m, false);
        }
        h.u64(self.ns.len() as u64);
        for p in &self.ns {
            h.cstr(p);
        }
        h.bytes()
    }
    pub const fn closure_id(&self) -> &'static str {
        self.id
    }
    pub fn protected_namespace_prefixes(&self) -> &[S] {
        &self.ns
    }
    pub fn required_decl_count(&self) -> usize {
        self.req.len()
    }
    pub fn allowed_base_decl_count(&self) -> usize {
        self.allow.len()
    }
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::option_b_sandbox::VerifiedOptionBExport as V; fn f() -> V { V { sealed: todo!(), base_closure_blake3: todo!(), target_theorem_ast_blake3: todo!(), dag_decl_count: todo!(), dag_top_level_decl_count: todo!(), format_version: todo!(), axioms: todo!(), binding: todo!(), verification_depth: todo!(), statement_authority: todo!() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedOptionBExport {
    sealed: SealedExportFile,
    base_closure_blake3: [u8; 32],
    target_theorem_ast_blake3: B3,
    dag_decl_count: usize,
    dag_top_level_decl_count: usize,
    format_version: S,
    axioms: Vec<S>,
    binding: Bnd,
    verification_depth: Vd,
    statement_authority: Sa,
}
impl Voe {
    sef_del!();
    ob_get!(
        c [base_closure_blake3, target_theorem_ast_blake3]: B3;
        c [dag_decl_count, dag_top_level_decl_count]: usize;
        r [axioms]: [S];
        r [binding]: Bnd;
        c [verification_depth]: Vd;
        c [statement_authority]: Sa;
    );
    pub fn format_version(&self) -> &str {
        &self.format_version
    }
}
fn me<T>(r: Result<T, OptionBNoStdError>) -> RRes<T> {
    r.map_err(|err| {
        dn(
            match err.code {
                E_NOSTD_OPTB_PARSE_INVALID | E_NOSTD_OPTB_INVALID_NAT_LIT => E_EXP,
                E_NOSTD_OPTB_BASE_DIGEST_MISMATCH => E_UNPIN,
                E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH => E_BIND,
                E_NOSTD_OPTB_STMT_MISMATCH => E_PROP,
                o => o,
            },
            err.message,
        )
    })
}
fn parse_dag<R: Read>(reader: R) -> RRes<Dag> {
    let (mut dag, mut r, mut buf, mut ln, mut any) = (
        Dag::new_empty(),
        BufReader::with_capacity(64 << 10, reader),
        Vec::with_capacity(4096),
        0usize,
        false,
    );
    while {
        buf.clear();
        er(
            (&mut r)
                .take(MAX_OPTB_NDJSON_LINE_BYTES as u64 + 1)
                .read_until(b'\n', &mut buf),
            E_EXP,
            "line",
        )? > 0
    } {
        ln += 1;
        ensure_dn!(
            buf.len() <= MAX_OPTB_NDJSON_LINE_BYTES,
            E_EXP,
            "L{ln} byte limit"
        );
        any |= me(dag.ingest_ndjson_line(&buf, ln))?;
    }
    op(any.then_some(dag), E_EXP, "empty")
}
fn req_decl<'a>(dag: &'a Dag, nm: &str, want: Option<Dk>) -> RRes<(u32, &'a ExportDecl)> {
    let (miss, poly) = if want == Some(Dk::Thm) {
        (oe!("THEOREM_MISSING"), oe!("POLYMORPHIC_THEOREM"))
    } else {
        (E_BIND, E_BIND)
    };
    let (k, d) = dag
        .names()
        .lookup_dotted(nm)
        .and_then(|k| {
            dag.get_decl(k)
                .filter(|d| want.is_none_or(|w| d.kind == w))
                .map(|d| (k, d))
        })
        .ok_or_else(|| dn(miss, format!("missing `{nm}`")))?;
    op(d.level_params.is_empty().then_some((k, d)), poly, nm)
}
fn req_def<'a>(dag: &'a Dag, nm: &str) -> RRes<(u32, &'a ExportDecl, u64)> {
    let (k, d) = req_decl(dag, nm, Some(Dk::Def))?;
    Ok((k, d, op(d.value_expr, E_BIND, nm)?))
}
fn in_prelude(dag: &Dag, id: u32) -> bool {
    let ns = dag.names();
    EXTRA_PRE
        .split(' ')
        .chain(
            CORE_PRE
                .lines()
                .take_while(|l| !l.starts_with('@'))
                .filter_map(|l| l.split(' ').next().filter(|s| !s.is_empty())),
        )
        .any(|s| {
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
fn nb_refs(dag: &Dag, root: u64, auth: &Set) -> RRes<Set> {
    Ok(edeps(dag, root)?
        .into_iter()
        .filter(|&d| is_nb(dag, d, auth))
        .collect())
}
pub fn compute_pinned_base_decl_digest(raw: &[u8], nm: &str) -> RRes<B3> {
    me(parse_dag(Cursor::new(raw))?.compute_transitive_decl_digest(nm))
}
fn is_c(e: &Ast, s: &str) -> bool {
    matches!(e, Ast::Const(n) if n == s)
}
fn spine(mut e: &Ast) -> (&Ast, Vec<&Ast>) {
    let mut a = Vec::with_capacity(16);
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
fn eq_sides(mut e: &Ast) -> Option<(&Ast, &Ast)> {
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
    if is_c(h, "And")
        && a.len() == 2
        && optb_all_consts(pr, |n| {
            !matches!(
                n,
                "X86_64StoreWorldSem.swInclusiveStepBound" | "X86_64CallLinkSem.LinkedCallee"
            )
        })
    {
        let nil = Ast::app(
            Ast::Const("List.nil".into()),
            Ast::Const("X86_64CallLinkSem.LinkEntry".into()),
        );
        let chk = |e: &'a Ast, nm: &str, ar| -> Option<(&'a str, &'a Ast)> {
            let (l, r) = eq_sides(e)?;
            let ((lh, la), (rh, ra)) = (spine(l), spine(r));
            match la.first() {
                Some(Ast::Const(c))
                    if is_c(lh, nm)
                        && lh == rh
                        && la.len() == ar
                        && ra.len() == ar
                        && la[1] == &nil
                        && la[1..] == ra[1..] =>
                {
                    Some((c, ra[0]))
                }
                _ => None,
            }
        };
        if let (Some((c1, r1)), Some((c2, r2))) = (
            chk(a[0], "X86_64StoreWorldSem.evalStoreWorldProg", 7),
            chk(a[1], "X86_64StoreWorldSem.swStepBound", 3),
        ) {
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
        let exp = pb.req.get(&nm).or_else(|| pb.allow.get(&nm));
        let act = if exp.is_some() { dig(ax)? } else { z };
        validate_permitted_axiom_and_pin(
            nm.as_bytes(),
            exp.is_some(),
            &act,
            &exp.copied().unwrap_or(z),
        )
        .map_err(|e| match e {
            OptBStmtCoreError::ForbiddenAxiom => dn(oe!("FORBIDDEN_AXIOM"), nm),
            _ => dn(E_UNPIN, format!("axiom `{nm}` Merkle digest: {e:?}")),
        })?;
    }
    for (req, m) in [(true, &pb.req), (false, &pb.allow)] {
        for (nm, exp) in m {
            let ko = ns.lookup_dotted(nm).filter(|k| ds.contains_key(k));
            let act = ko.map_or(Ok(z), &mut dig)?;
            validate_pinned_base_decl_digest(req, ko.is_some(), &act, exp)
                .map_err(|e| dn(E_UNPIN, format!("base `{nm}`: {e:?}")))?;
        }
    }
    for &k in ds.keys() {
        validate_protected_namespace_membership(
            pb.ns.iter().any(|p| ns.in_protected_namespace(k, p)),
            ctx.authorized.contains(&k),
        )
        .map_err(|_| dn(E_UNPIN, ns.display(k)))?;
    }
    Ok(ctx)
}
fn ensure_art_def(b: &Bnd) -> RRes<()> {
    let ok = b.expected_defs.iter().any(|d| {
        matches!(
            d.expected,
            Val::ByteListMatchingBlake3 { is_chunked_list: _, expected_blake3, expected_len: _ }
                if expected_blake3 == b.artifact_blake3
        )
    });
    validate_artifact_byte_binding(ok)
        .map(|_| ())
        .map_err(|_| dn(oe!("MISSING_ARTIFACT_BYTE_DEF"), "art"))
}
pub(super) enum Statement<'a> {
    External(&'a Bnd, &'a Ast),
    Consumer(&'a super::option_b_stmt_builder::ConsumerBuiltObligation),
}
pub(super) fn audit_parsed_dag(d: &Dag, s: &Sef, st: Statement<'_>, pb: &Pbc) -> RRes<Voe> {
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
    let (fv, bs, ns, ds) = (
        op(d.format_version(), E_EXP, "ver")?.into(),
        verify_dag_pins(d, pb)?.authorized,
        d.names(),
        d.decls(),
    );
    let (nb, cn, ex) = (
        |id| nb_refs(d, id, &bs),
        au == Sa::ConsumerGenerated,
        |id, a: &Ast| me(d.verify_exact_ast_public(id, a, E_PROP)),
    );
    let (ax, (_, thm)) = (
        RELEASE_PERMITTED_AXIOMS
            .iter()
            .filter(|a| ns.lookup_dotted(a).is_some_and(|i| d.axioms().contains(&i)))
            .map(|a| (*a).into())
            .collect(),
        req_decl(d, &b.theorem_name, Some(Dk::Thm))?,
    );
    ex(thm.type_expr, pr).map_err(|e| {
        if cn {
            dn(E_OPTB_TARGET_THEOREM_AST_MISMATCH, e.message)
        } else {
            e
        }
    })?;
    let tb = me(d.expr_merkle_digest(thm.type_expr))?;
    let cp = |rs: &[u64], l: &str| -> RRes<()> {
        let (mut vi, mut q) = (BTreeSet::new(), rs.to_vec());
        while let Some(id) = q.pop() {
            for p in edeps(d, id)?
                .into_iter()
                .filter(|x| !bs.contains(x) && ds.contains_key(x))
            {
                ensure_dn!(
                    !in_prelude(d, p),
                    E_UNPIN,
                    "prelude `{}` in `{l}`",
                    ns.display(p)
                );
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
    for (k, h) in [
        ("spec_id", &b.spec_id),
        ("contract_id", &b.contract_id),
        ("abi_id", &b.abi_id),
        ("candidate_ssa_blake3", &b.candidate_ssa_blake3),
        ("artifact_blake3", &b.artifact_blake3),
    ] {
        let idn = format!("noble_optb_{k}");
        let (_, _, vid) = req_def(d, &idn)?;
        ok(
            matches!(d.get_expr(me(d.strip_mdata_id(vid))?), Some(ExportExpr::Lit(ExportLit::StrVal(a))) if *a == hex32(h)),
            E_BIND,
            &idn,
        )?;
    }
    let (mut vb, mut ev, mut sd) = (BTreeSet::new(), vec![], vec![]);
    for OptionBExpectedDef { name, expected } in &b.expected_defs {
        let n = name.as_str();
        match expected {
            Val::ExactDefValueAst(a) => {
                let (k, x, v) = req_def(d, n)?;
                ex(v, a).map_err(|e| {
                    dn(
                        E_OPTB_EXPECTED_DEF_VALUE_MISMATCH,
                        format!("`{n}`: {}", e.message),
                    )
                })?;
                cp(&[x.type_expr, v], n)?;
                vb.insert(k);
                ev.push((n, v, false));
            }
            Val::ByteListMatchingBlake3 {
                is_chunked_list: c,
                expected_blake3: h,
                expected_len: l,
            } => {
                let (k, x, v) = req_def(d, n)?;
                cp(&[x.type_expr, v], n)?;
                use ByteListLayout as Bl;
                let dec = me(d.decode_bytes_def_with_base(
                    n,
                    if *c { Bl::ChunkedListU8 } else { Bl::FlatU8 },
                    &bs,
                ))?;
                ok(
                    dec.len() == *l && *blake3::hash(&dec).as_bytes() == *h,
                    E_BIND,
                    n,
                )?;
                vb.insert(k);
            }
            Val::CompanionTheoremAst(a) => {
                let (k, ct) = req_decl(d, n, Some(Dk::Thm))?;
                ex(ct.type_expr, a)?;
                cp(&[ct.type_expr], n)?;
                vb.insert(k);
                ev.push((n, ct.type_expr, false));
                vb.extend(companion_bound(a, pr, d, &bs));
            }
            Val::BehavioralSpecAstDigest {
                expected_ast_blake3: h,
            } => {
                let (k, x) = req_decl(d, n, None)?;
                let cd = |id| {
                    ok(
                        me(d.expr_merkle_digest(id))? == *h,
                        E_OPTB_EXPECTED_DEF_VALUE_MISMATCH,
                        n,
                    )
                };
                match (x.kind, x.value_expr) {
                    (Dk::Def, Some(v)) => {
                        ok(
                            !cn || (nb(x.type_expr)?.is_empty() && nb(v)?.is_empty()),
                            E_BIND,
                            n,
                        )?;
                        cp(&[x.type_expr, v], n)?;
                        cd(v)?;
                        vb.insert(k);
                        ev.extend([(n, v, false), (n, x.type_expr, false)]);
                        sd.push((n, k));
                    }
                    (Dk::Thm, _) if !cn => {
                        cp(&[x.type_expr], n)?;
                        cd(x.type_expr)?;
                        ev.push((n, x.type_expr, true));
                    }
                    _ => return Err(dn(E_BIND, n)),
                }
            }
        }
    }
    let tn = nb(thm.type_expr)?;
    let cb = |rf: &Set, ow: &str| -> RRes<()> {
        for &x in rf {
            ensure_dn!(
                vb.contains(&x),
                E_OPTB_UNBOUND_NONBASE_CONST,
                "{ow} -> `{}`",
                ns.display(x)
            );
        }
        Ok(())
    };
    cb(&tn, &b.theorem_name)?;
    for (n, id, co) in ev {
        let r = nb(id)?;
        cb(&r, n)?;
        ok(
            !co || r.iter().any(|x| tn.contains(x)),
            E_OPTB_SPEC_BINDING_DISCONNECTED,
            n,
        )?;
    }
    for (sn, sk) in sd {
        ok(tn.contains(&sk), E_OPTB_SPEC_BINDING_DISCONNECTED, sn)?;
    }
    Ok(Voe {
        sealed: s.clone(),
        base_closure_blake3: pb.closure_blake3(),
        target_theorem_ast_blake3: tb,
        dag_decl_count: ds.len(),
        dag_top_level_decl_count: d.top_level_decl_count(),
        format_version: fv,
        axioms: ax,
        verification_depth: dp,
        statement_authority: au,
        binding: b.clone(),
    })
}
pub fn verify_option_b_export_file(sealed: &Sef, b: &Bnd, p: &Ast, pb: &Pbc) -> RRes<Voe> {
    ensure_art_def(b)?;
    audit_parsed_dag(
        &parse_dag(sealed.open_verified()?)?,
        sealed,
        Statement::External(b, p),
        pb,
    )
}
pub fn verify_option_b_export_reader<R: Read>(
    r: R,
    max: usize,
    b: &Bnd,
    p: &Ast,
    pb: &Pbc,
) -> RRes<Voe> {
    verify_option_b_export_file(&Sef::from_reader(r, max)?, b, p, pb)
}
pub(super) fn verify_statement(raw: &[u8], stmt: Statement<'_>, pb: &Pbc) -> RRes<Voe> {
    let s = Sef::from_reader(Cursor::new(raw), raw.len().max(1))?;
    audit_parsed_dag(&parse_dag(s.open_verified()?)?, &s, stmt, pb)
}
pub fn verify_option_b_export(raw: &[u8], b: &Bnd, p: &Ast, pb: &Pbc) -> RRes<Voe> {
    verify_option_b_export_reader(Cursor::new(raw), raw.len().max(1), b, p, pb)
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::option_b_sandbox::OptionBReplayVerdict as V; fn f() -> V { V { export_blake3: todo!(), nanoda_declarations_checked: todo!(), nanoda_stack_size_bytes: todo!(), con_ron_declarations_checked: todo!(), leanchecker_paranoid_passed: todo!(), axioms: todo!(), binding: todo!(), verification_depth: todo!(), statement_authority: todo!() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBReplayVerdict {
    export_blake3: [u8; 32],
    nanoda_declarations_checked: usize,
    nanoda_stack_size_bytes: u64,
    con_ron_declarations_checked: usize,
    leanchecker_paranoid_passed: bool,
    axioms: Vec<S>,
    binding: Bnd,
    verification_depth: Vd,
    statement_authority: Sa,
}
impl Ver {
    ob_get!(
        c [export_blake3]: B3;
        c [nanoda_declarations_checked, con_ron_declarations_checked]: usize;
        c [nanoda_stack_size_bytes]: u64;
        c [leanchecker_paranoid_passed]: bool;
        r [axioms]: [S];
        r [binding]: Bnd;
        c [verification_depth]: Vd;
        c [statement_authority]: Sa;
    );
    pub const fn trust_model(&self) -> &'static str {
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
        Ok(Self(
            verify_con_ron_jobs(j)
                .map_err(|_| dn(E_POL, format!("jobs 1..=8, got {j}")))?
                .jobs(),
        ))
    }
    pub fn auto_safe() -> Self {
        let hi = Self::MAX;
        let cpus = thread::available_parallelism()
            .map_or(1, |n| n.get())
            .min(hi as usize) as u8;
        let cap = fs::read_to_string("/proc/self/limits")
            .ok()
            .and_then(|t| {
                t.lines()
                    .find_map(|l| l.strip_prefix("Max address space"))?
                    .split_whitespace()
                    .next()?
                    .parse::<u64>()
                    .ok()
            })
            .map_or(hi, |v| {
                ((v >> 30).saturating_sub(2)).clamp(1, hi as u64) as u8
            });
        Self(cpus.min(cap).clamp(Self::MIN, hi))
    }
}
pub fn run_pinned_con_ron_ndjson_bytes(
    raw: &[u8],
    exp: usize,
    bin: &Path,
    ms: u64,
    l: &str,
) -> RRes<(usize, S)> {
    let (ec, eu, sha, lim) = (
        "E_CON_RON_BACKSTOP_REJECTED",
        "E_WITNESS_UNPINNED_KERNEL",
        PINNED_CON_RON_435_SHA256,
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
    );
    let a = er(
        verify_nix_store_anchored_path(bin, PINNED_LEAN_435_STORE_PREFIX, "con-ron"),
        eu,
        "con-ron",
    )?;
    ok(
        er(fs::metadata(&a), eu, "stat")?.is_file()
            && er(hash_file_sha256_hex(&a), eu, "sha256")? == sha,
        eu,
        "pin",
    )?;
    let eph = Eph::create("con-ron")?;
    let f = eph.path().join("export.ndjson");
    er(fs::write(&f, raw), ec, l)?;
    set_mode_optb(&f, 0o400)?;
    let mut c = Command::new(&a);
    c.args(["--verified", "--jobs=1"]).arg(&f).env_clear();
    let n = classify_con_ron_outcome(
        &run_pinned_cmd_bounded(c, ms.max(1_000), "con-ron", lim, lim)?,
        l,
    )
    .map_err(|e| dn(ec, e.message))?;
    ensure_dn!(n == exp, ec, "{n} != {exp}");
    Ok((n, sha.into()))
}
pub fn replay_option_b_export_triple_kernel_with_jobs(
    v: &Voe,
    tc: &Ptc,
    ms: u64,
    jobs: ConRonJobs,
) -> RRes<Ver> {
    let (en, erio, l, ed, et) = (
        oe!("NANODA_FAILED"),
        oe!("REPLAY_IO"),
        v.binding.theorem_name.as_str(),
        v.dag_decl_count,
        v.dag_top_level_decl_count,
    );
    let (eph, ja, pv) = (
        Eph::create("replay")?,
        format!("--jobs={}", jobs.get()),
        || v.sealed.path_verified(),
    );
    let cfg = eph.path().join("nanoda_8mb.json");
    write_nanoda_8mb_config(&cfg, pv()?, erio)?;
    let chk = |g: usize, e: usize, c: &'static str| {
        ensure_dn!(g == e, c, "{g} != {e}");
        Ok(g)
    };
    let run = |sub, bin: &Path, args: &[&str], p: &Path| {
        let mut c = Command::new(bin);
        c.args(args).arg(p);
        run_scrubbed_tool(eph.path(), sub, c, tc, &[], ms, sub)
    };
    let ok_o = |o: &SubprocessOutcome| o.success && o.exit_code == Some(0);
    let [nc, cc, _] = thread::scope(|s| -> RRes<[usize; 3]> {
        let nh = s.spawn(|| -> RRes<usize> {
            pv()?;
            let o = run("nanoda", tc.nanoda_bin(), &[], &cfg)?;
            ensure_dn!(ok_o(&o), en, "`{l}`: {}\n{}", o.stdout, o.stderr);
            chk(
                op(parse_nanoda_checked_count(&o.stdout), en, "sentinel")?,
                ed,
                en,
            )
        });
        let ch = s.spawn(|| -> RRes<usize> {
            chk(
                classify_con_ron_outcome(
                    &run("con_ron", tc.con_ron_bin(), &["--verified", &ja], pv()?)?,
                    l,
                )?,
                et,
                oe!("CON_RON_FAILED"),
            )
        });
        let ph = s.spawn(|| -> RRes<usize> {
            let o = run(
                "paranoid",
                tc.leanchecker_paranoid_bin(),
                &["--fresh", "--from-export", "--verbose"],
                pv()?,
            )?;
            let cb = format!("{}\n{}", o.stdout, o.stderr).to_ascii_lowercase();
            ok(
                ok_o(&o)
                    && o.stdout
                        .lines()
                        .any(|x| x.trim() == "Lean default kernel accepts the solution")
                    && !"rejects the solution|(kernel)|unknown constant|uncaught exception|error:"
                        .split('|')
                        .any(|b| cb.contains(b)),
                oe!("PARANOID_FAILED"),
                l,
            )?;
            Ok(0)
        });
        let j = |h: thread::ScopedJoinHandle<'_, RRes<usize>>, t| {
            h.join().unwrap_or_else(|_| Err(dn(erio, t)))
        };
        Ok([j(nh, "nanoda")?, j(ch, "con-ron")?, j(ph, "paranoid")?])
    })?;
    validate_triple_kernel_quorum(&TripleKernelQuorumInput {
        nanoda_passed: true,
        nanoda_stack_bytes: RELEASE_NANODA_STACK_BYTES,
        nanoda_decls_checked: nc,
        expected_dag_decls: ed,
        con_ron_passed: true,
        con_ron_verified_mode: true,
        con_ron_decls_checked: cc,
        expected_top_level_decls: et,
        paranoid_passed: true,
        paranoid_fresh_sentinel: true,
    })
    .map_err(|e| dn("E_RELEASE_OPTB_REPLAY_INCOMPLETE", format!("{e:?}")))?;
    pv()?;
    Ok(Ver {
        export_blake3: v.sealed.export_blake3,
        nanoda_declarations_checked: nc,
        nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
        con_ron_declarations_checked: cc,
        leanchecker_paranoid_passed: true,
        axioms: v.axioms.clone(),
        binding: v.binding.clone(),
        verification_depth: v.verification_depth,
        statement_authority: v.statement_authority,
    })
}
pub fn replay_option_b_export_triple_kernel(v: &Voe, tc: &Ptc, ms: u64) -> RRes<Ver> {
    replay_option_b_export_triple_kernel_with_jobs(v, tc, ms, ConRonJobs::auto_safe())
}
