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
type Bnd = OptionBTargetBinding;
type Voe = VerifiedOptionBExport;
type Sef = SealedExportFile;
type Sa = OptionBStatementAuthority;
type Pbc = OptionBPinnedBaseClosure;
type Vd = VerificationDepth;
type Pol = OptionBSandboxPolicy;
type Ver = OptionBReplayVerdict;
type Def = OptionBExpectedDef;
type Val = OptionBExpectedDefValue;
type Dk = ExportDeclKind;
type Eph = EphemeralPrivateDir;
type Pr = PreflightReport;
type Dag = ExportDag;
type Den = ReleaseDenial;
type Ptc = PinnedToolchain;
type Sse = SealedSandboxExport;
type Seb = SandboxExportBytes;
pub const E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX: &str = "E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX";
pub type OptionBSandboxError = ReleaseDenial;
pub type OptionBExprAst = OptionBNoStdExprAst;
pub const OPTB_PREFLIGHT_DIGEST_DOMAIN: &str = "noble-optb-preflight/v1";
pub const MAX_OPTB_NDJSON_LINE_BYTES: usize = 16 << 20;
pub const OPTB_BINDING_DEF_SPEC_ID: &str = "noble_optb_spec_id";
pub const OPTB_BINDING_DEF_CONTRACT_ID: &str = "noble_optb_contract_id";
pub const OPTB_BINDING_DEF_ABI_ID: &str = "noble_optb_abi_id";
pub const OPTB_BINDING_DEF_CANDIDATE_SSA: &str = "noble_optb_candidate_ssa_blake3";
pub const OPTB_BINDING_DEF_ARTIFACT: &str = "noble_optb_artifact_blake3";
pub const PINNED_PERMITTED_AXIOM_MERKLE_PINS: [(&str, &str); 3] = NOSTD_PINNED_PERMITTED_AXIOM_PINS;
pub_codes!(
    E_OPTB_UNBOUND_NONBASE_CONST,
    E_OPTB_EXPECTED_DEF_VALUE_MISMATCH,
    E_OPTB_TARGET_THEOREM_AST_MISMATCH,
    E_OPTB_SPEC_BINDING_DISCONNECTED,
    E_OPTB_SPEC_VERIFICATION_REQUIRED
);
const E_SET: &str = "E_OPTB_SANDBOX_SETUP_FAILED";
const E_ESC: &str = "E_OPTB_SANDBOX_ESCAPE_OR_FAILED";
const E_RLIM: &str = "E_OPTB_SANDBOX_RESOURCE_LIMIT";
const E_EXP: &str = "E_OPTB_EXPORT_INVALID";
const E_BIND: &str = "E_OPTB_BINDING_MISMATCH";
const E_UNPIN: &str = "E_OPTB_UNPINNED_BASE_DECL";
const E_SEAL: &str = "E_OPTB_SEALED_EXPORT_TAMPERED";
const E_CROSS: &str = "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT";
const E_POL: &str = "E_OPTB_INVALID_POLICY";
const E_ID: &str = "E_OPTB_INVALID_IDENTIFIER";
const E_QUOTA: &str = "E_OPTB_EXPORT_QUOTA_EXCEEDED";
const E_PROP: &str = "E_OPTB_PROPOSITION_MISMATCH";
const KW_OPEN_END: &str =
    "in def theorem lemma private protected structure inductive class instance \
abbrev namespace section end set_option attribute example import variable universe mutual \
noncomputable open where deriving";
const KW_ATTR_FORBID: &str =
    "extern csimp implemented_by command_elab term_elab macro tactic simproc \
builtin_simproc builtin_command_elab builtin_term_elab builtin_macro builtin_tactic elab \
app_unexpander delab";
const KW_ANY_FORBID: &str =
    "sorry sorryAx admit native_decide bv_decide implemented_by ofReduceBool \
ofReduceNat trustCompiler run_cmd run_tac initialize builtin_initialize";
const KW_SOLO_FORBID: &str =
    "axiom unsafe partial opaque macro macro_rules elab elab_rules syntax declare_syntax_cat";
fn has_word(list: &str, w: &str) -> bool {
    list.split(' ').any(|x| x == w)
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
pub(super) struct EphemeralPrivateDir {
    path: PathBuf,
}
impl Drop for Eph {
    fn drop(&mut self) {
        safe_remove_private_tree(&self.path);
    }
}
impl Eph {
    pub(super) fn create(p: &str) -> RRes<Self> {
        Self::create_in(Path::new("/tmp"), p)
    }
    pub(super) fn create_in(root: &Path, p: &str) -> RRes<Self> {
        let d = create_unique_private_sandbox_root(root, &format!(".noble-optb-{p}"))
            .map_err(|e| dn(E_SET, e.message))?;
        fs::canonicalize(&d).map(|path| Self { path }).map_err(|e| {
            safe_remove_private_tree(&d);
            dn(E_SET, format!("canon: {e}"))
        })
    }
    pub(super) fn path(&self) -> &Path {
        &self.path
    }
}
pub(super) fn safe_remove_private_tree(root: &Path) {
    let mut st = vec![(root.to_path_buf(), 0usize, false)];
    while let Some((p, d, r)) = st.pop() {
        if r {
            let _ = fs::remove_dir(&p);
        } else if let Ok(m) = fs::symlink_metadata(&p) {
            if !m.is_dir() {
                let _ = fs::remove_file(&p);
            } else {
                let _ = set_mode_checked(&p, 0o700);
                st.push((p.clone(), d, true));
                if d < 256 {
                    if let Ok(es) = fs::read_dir(&p) {
                        st.extend(es.flatten().map(|e| (e.path(), d + 1, false)));
                    }
                }
            }
        }
    }
}
pub(super) fn create_private_subdir(parent: &Path, name: &str, mode: u32) -> RRes<PathBuf> {
    let (dir, mut b) = (parent.join(name), fs::DirBuilder::new());
    #[cfg(unix)]
    b.mode(mode);
    ms(b.create(&dir), "mkdir")?;
    Ok(dir)
}
fn chk_ident(n: &str) -> RRes<()> {
    ensure_dn!(
        !n.is_empty()
            && n.bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.'))
            && !n.starts_with('.')
            && !n.ends_with('.')
            && !n.contains(".."),
        E_ID,
        "bad ident `{n}`"
    );
    Ok(())
}
fn canonicalize_preserving_multicall_name(path: &Path) -> RRes<PathBuf> {
    let mut cur = path.to_path_buf();
    for _ in 0..16 {
        if !ms(fs::symlink_metadata(&cur), "lstat")?
            .file_type()
            .is_symlink()
        {
            break;
        }
        let next = cur
            .parent()
            .unwrap_or(Path::new("/"))
            .join(ms(fs::read_link(&cur), "readlink")?);
        if matches!(
            next.file_name().and_then(|n| n.to_str()),
            Some("coreutils" | "busybox")
        ) {
            return Ok(ms(
                fs::canonicalize(op(cur.parent(), E_SET, "parent")?),
                "canon",
            )?
            .join(op(cur.file_name(), E_SET, "name")?));
        }
        cur = next;
    }
    ms(fs::canonicalize(&cur), "canon")
}
#[doc = "```compile_fail,E0451\nuse std::path::PathBuf; use noble_pcc::release::option_b_sandbox::OptionBSandboxPolicy; fn forge() -> OptionBSandboxPolicy { OptionBSandboxPolicy { cpu_seconds_cap: 60, address_space_bytes_cap: 8 << 30, nproc_cap: 64, work_tmpfs_bytes_cap: 256 << 20, out_tmpfs_bytes_cap: 192 << 20, wall_timeout_ms: 60_000, max_export_bytes: 128 << 20, max_diag_bytes: 1 << 20, bwrap_bin: PathBuf::new(), prlimit_bin: PathBuf::new(), shell_bin: PathBuf::new(), cat_bin: PathBuf::new() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBSandboxPolicy {
    cpu_seconds_cap: u64,
    address_space_bytes_cap: u64,
    nproc_cap: u64,
    work_tmpfs_bytes_cap: u64,
    out_tmpfs_bytes_cap: u64,
    wall_timeout_ms: u64,
    max_export_bytes: usize,
    max_diag_bytes: usize,
    bwrap_bin: PathBuf,
    prlimit_bin: PathBuf,
    shell_bin: PathBuf,
    cat_bin: PathBuf,
}
impl Pol {
    pub fn default_hardened() -> RRes<Self> {
        let p = |b| Path::new("/run/current-system/sw/bin").join(b);
        let sw = |b| ms(fs::canonicalize(p(b)), b);
        Ok(Self {
            cpu_seconds_cap: 60,
            address_space_bytes_cap: 8 << 30,
            nproc_cap: 64,
            work_tmpfs_bytes_cap: 256 << 20,
            out_tmpfs_bytes_cap: 192 << 20,
            wall_timeout_ms: 60_000,
            max_export_bytes: 128 << 20,
            max_diag_bytes: 1 << 20,
            bwrap_bin: sw("bwrap")?,
            prlimit_bin: sw("prlimit")?,
            shell_bin: sw("sh")?,
            cat_bin: canonicalize_preserving_multicall_name(&p("cat"))?,
        })
    }
    fn chk(self) -> RRes<Self> {
        verify_sandbox_resource_limits(
            self.cpu_seconds_cap,
            self.address_space_bytes_cap,
            self.nproc_cap,
            self.work_tmpfs_bytes_cap,
            self.out_tmpfs_bytes_cap,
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
            o.address_space_bytes_cap,
            o.wall_timeout_ms,
            o.max_export_bytes,
        ) = (cpu, as_b, wall_ms, max_exp);
        o.chk()
    }
    pub fn with_hardened_limits(&self, nproc: u64, work: u64, out: u64) -> RRes<Self> {
        let mut o = self.clone();
        (o.nproc_cap, o.work_tmpfs_bytes_cap, o.out_tmpfs_bytes_cap) = (nproc, work, out);
        o.chk()
    }
    getters!(copy max_export_bytes: usize; copy nproc_cap: u64; copy work_tmpfs_bytes_cap: u64; copy out_tmpfs_bytes_cap: u64;);
}
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct PreflightReport {
    checked_bytes: usize,
    line_count: usize,
    preflight_blake3: String,
    #[serde(skip)]
    preflight_blake3_bytes: [u8; 32],
}
impl Pr {
    getters!(copy checked_bytes: usize; copy line_count: usize; str preflight_blake3_hex => preflight_blake3: &str;);
    pub const fn preflight_blake3(&self) -> &[u8; 32] {
        &self.preflight_blake3_bytes
    }
}
struct Scan<'a> {
    s: &'a str,
    p: usize,
    l: usize,
    c: usize,
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ctx {
    No,
    Opt(usize, usize),
    Imp,
    Open(bool),
}
fn rej_pf(t: &str, l: usize, c: usize) -> Den {
    dn(
        E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX,
        format!("`{t}` at line {l}, column {c}"),
    )
}
macro_rules! rej_if {
    ($cond:expr, $t:expr, $l:expr, $c:expr) => {
        if $cond {
            return Err(rej_pf($t, $l, $c));
        }
    };
}
impl<'a> Scan<'a> {
    fn pk(&self, o: usize) -> Option<u8> {
        self.s.as_bytes().get(self.p + o).copied()
    }
    fn bump(&mut self) -> Option<char> {
        let ch = self.s[self.p..].chars().next()?;
        self.p += ch.len_utf8();
        if ch == '\n' {
            (self.l, self.c) = (self.l + 1, 1);
        } else {
            self.c += 1;
        }
        Some(ch)
    }
    fn adv_b(&mut self, n: usize) {
        let e = self.p + n;
        while self.p < e {
            self.bump();
        }
    }
    fn idc(&self, i: usize, st: bool) -> bool {
        self.s
            .get(i..)
            .and_then(|s| s.chars().next())
            .is_some_and(|c| match c {
                _ if c.is_ascii() => {
                    c.is_ascii_alphabetic()
                        || c == '_'
                        || (!st
                            && (c.is_ascii_digit()
                                || matches!(c, '\'' | '?')
                                || (c == '!' && self.s.as_bytes().get(i + 1) != Some(&b'"'))))
                }
                '«' => st,
                '»' => false,
                _ => {
                    if st {
                        c.is_alphabetic()
                    } else {
                        c.is_alphanumeric()
                    }
                }
            })
    }
    fn sstr(&mut self, interp: bool) -> RRes<bool> {
        let (sl, sc) = (self.l, self.c);
        while let Some(c) = self.bump() {
            if c == '"' {
                return Ok(false);
            }
            if interp && c == '{' {
                return Ok(true);
            }
            rej_if!(c == '\\' && self.bump().is_none(), "\"", sl, sc);
        }
        Err(rej_pf("\"", sl, sc))
    }
    fn raw_str(&mut self) -> RRes<bool> {
        let r = &self.s[self.p + 1..];
        let h = r.bytes().take_while(|&b| b == b'#').count();
        if r.as_bytes().get(h) != Some(&b'"') {
            return Ok(false);
        }
        let (sl, cl) = (self.l, self.c);
        self.adv_b(h + 2);
        let end = format!("\"{}", "#".repeat(h));
        let i = self.s[self.p..]
            .find(&end)
            .ok_or_else(|| rej_pf("r\"", sl, cl))?;
        self.adv_b(i + end.len());
        Ok(true)
    }
    fn char_lit(&mut self) -> bool {
        let mut cs = self.s[self.p + 1..].chars();
        let n = match cs.next() {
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
        };
        n.inspect(|&k| self.adv_b(k)).is_some()
    }
    fn seg(&mut self) -> RRes<&'a str> {
        if self.s[self.p..].starts_with('«') {
            let (sl, sc) = (self.l, self.c);
            self.bump();
            let s = self.p;
            let rel = self.s[s..].find('»').ok_or_else(|| rej_pf("«", sl, sc))?;
            self.adv_b(rel + '»'.len_utf8());
            return Ok(&self.s[s..s + rel]);
        }
        let s = self.p;
        self.bump();
        while self.idc(self.p, false) {
            self.bump();
        }
        Ok(&self.s[s..self.p])
    }
}
pub fn preflight_check_option_b_lean_source(source: &str) -> Result<Pr, OptionBSandboxError> {
    let mut sc = Scan {
        s: source,
        p: 0,
        l: 1,
        c: 1,
    };
    let (mut ea, mut ad, mut ctx, mut ib, mut segs) = (
        false,
        0usize,
        Ctx::No,
        Vec::with_capacity(16),
        Vec::with_capacity(4),
    );
    while let Some(ch) = sc.pk(0) {
        if ch.is_ascii_whitespace() {
            sc.bump();
        } else if ch == b'-' && sc.pk(1) == Some(b'-') {
            while sc.bump().is_some_and(|c| c != '\n') {}
        } else if ch == b'/' && sc.pk(1) == Some(b'-') {
            let (sl, cl, mut d) = (sc.l, sc.c, 1usize);
            sc.adv_b(2);
            while sc.p < sc.s.len() && d > 0 {
                match (sc.pk(0), sc.pk(1)) {
                    (Some(b'/'), Some(b'-')) => {
                        sc.adv_b(2);
                        d += 1;
                    }
                    (Some(b'-'), Some(b'/')) => {
                        sc.adv_b(2);
                        d -= 1;
                    }
                    _ => {
                        sc.bump();
                    }
                }
            }
            rej_if!(d != 0, "/-", sl, cl);
        } else if (ch == b'"' && {
            sc.bump();
            sc.sstr(false)?;
            true
        }) || (ch == b'r' && sc.raw_str()?)
            || (ch == b'\'' && sc.char_lit())
        {
            (ea, ctx) = (false, Ctx::No);
        } else if matches!(ch, b'#' | b'+') {
            let (sl, cc) = (sc.l, sc.c);
            sc.bump();
            (ea, ctx) = (false, Ctx::No);
            if sc.idc(sc.p, true) {
                let sv = (sc.p, sc.l, sc.c);
                let g = sc.seg()?;
                rej_if!(
                    ch == b'#' && matches!(g, "eval" | "check_failure"),
                    &format!("#{g}"),
                    sl,
                    cc
                );
                if ch == b'+' {
                    rej_if!(g == "native", "+native", sl, cc);
                    (sc.p, sc.l, sc.c) = sv;
                }
            }
        } else if matches!(ch, b'@' | b'[' | b']' | b'{' | b'}') {
            sc.bump();
            ctx = Ctx::No;
            let was = replace(&mut ea, ch == b'@');
            match ch {
                b'[' => ad = if was { 1 } else { ad + usize::from(ad > 0) },
                b']' => ad = ad.saturating_sub(1),
                b'{' => {
                    if let Some(t) = ib.last_mut() {
                        *t += 1;
                    }
                }
                b'}' => match ib.last_mut() {
                    Some(t) if *t == 0 => {
                        ib.pop();
                        if sc.sstr(true)? {
                            ib.push(0);
                        }
                    }
                    Some(t) => *t -= 1,
                    None => {}
                },
                _ => {}
            }
        } else if sc.idc(sc.p, true) {
            let (tl, tc) = (sc.l, sc.c);
            segs.clear();
            segs.push(sc.seg()?);
            while sc.pk(0) == Some(b'.') && sc.idc(sc.p + 1, true) {
                sc.bump();
                segs.push(sc.seg()?);
            }
            let (tdot, rs) = (
                sc.pk(0) == Some(b'.'),
                segs.iter().take_while(|&&s| s == "_root_").count(),
            );
            let (norm, j) = (&segs[rs..], || segs.join("."));
            let full = |fb: &str| {
                if rs > 0 || norm.len() > 1 {
                    j()
                } else {
                    fb.into()
                }
            };
            let bad_ns = matches!(norm.first(), Some(&"Lean" | &"IO"))
                || norm.starts_with(&["System", "IO"]);
            match ctx {
                Ctx::Opt(ol, oc) => {
                    ctx = Ctx::No;
                    rej_if!(
                        norm.first() == Some(&"debug"),
                        &format!("set_option {}", j()),
                        ol,
                        oc
                    );
                }
                Ctx::Open(_) if matches!(norm, [w] if has_word(KW_OPEN_END, w)) => ctx = Ctx::No,
                Ctx::Imp if !matches!(norm, ["public" | "private" | "all" | "meta"]) => {
                    ctx = Ctx::No;
                    rej_if!(bad_ns, &j(), tl, tc);
                }
                Ctx::Open(f) if !(f && norm == ["scoped"]) => {
                    ctx = Ctx::Open(false);
                    rej_if!(bad_ns, &j(), tl, tc);
                }
                Ctx::No | Ctx::Imp | Ctx::Open(_) => {}
            }
            if let Some(&last) = norm.last() {
                rej_if!(
                    (ad > 0 && has_word(KW_ATTR_FORBID, last)) || has_word(KW_ANY_FORBID, last),
                    &full(last),
                    tl,
                    tc
                );
            }
            match norm {
                [w] => {
                    rej_if!(
                        (*w == "IO" && (tdot || rs > 0)) || has_word(KW_SOLO_FORBID, w),
                        &full(if *w == "IO" { "IO." } else { w }),
                        tl,
                        tc
                    );
                    ea = rs == 0 && *w == "attribute";
                    if rs == 0 {
                        ctx = match *w {
                            "set_option" => Ctx::Opt(tl, tc),
                            "import" => Ctx::Imp,
                            "open" => Ctx::Open(true),
                            _ => ctx,
                        };
                    }
                }
                [a, b, ..] => {
                    ea = false;
                    rej_if!(
                        *a == "IO"
                            || (*a == "System" && *b == "IO")
                            || (*a == "Lean" && matches!(*b, "Meta" | "Elab" | "Core")),
                        &j(),
                        tl,
                        tc
                    );
                }
                [] => ea = false,
            }
            if sc.pk(0) == Some(b'!') && sc.pk(1) == Some(b'"') {
                sc.adv_b(2);
                if sc.sstr(true)? {
                    ib.push(0);
                }
            }
        } else {
            let c = sc.bump();
            ea = false;
            if !(matches!(c, Some('(' | ')' | ',' | '→' | '-' | '>'))
                && matches!(ctx, Ctx::Open(_)))
            {
                ctx = Ctx::No;
            }
        }
    }
    rej_if!(!ib.is_empty(), "s!\"", sc.l, sc.c);
    let mut h = crate::HashBuf::new(OPTB_PREFLIGHT_DIGEST_DOMAIN);
    h.lstr(source);
    let d = h.bytes();
    Ok(Pr {
        checked_bytes: source.len(),
        line_count: source.lines().count(),
        preflight_blake3: hex32(&d),
        preflight_blake3_bytes: d,
    })
}
#[derive(Clone, Debug)]
pub struct SealedExportFile {
    _dir: Arc<Eph>,
    path: PathBuf,
    export_blake3: [u8; 32],
    byte_len: u64,
    #[cfg(unix)]
    dev: u64,
    #[cfg(unix)]
    ino: u64,
}
impl PartialEq for Sef {
    fn eq(&self, o: &Self) -> bool {
        self.export_blake3 == o.export_blake3 && self.byte_len == o.byte_len
    }
}
impl Eq for Sef {}
impl Sef {
    fn audit_meta(p: &Path, len: u64, strict: Option<(u64, u64)>) -> RRes<fs::Metadata> {
        let m = er(fs::symlink_metadata(p), E_SEAL, "lstat")?;
        let ft = m.file_type();
        let mut ok = !ft.is_symlink() && ft.is_file() && m.len() == len;
        #[cfg(unix)]
        if let Some((dev, ino)) = strict {
            ok = ok && m.dev() == dev && m.ino() == ino && (m.mode() & 0o777) == 0o400;
        }
        #[cfg(not(unix))]
        let _ = strict;
        op(ok.then_some(m), E_SEAL, "audit")
    }
    pub fn path_verified(&self) -> RRes<&Path> {
        #[cfg(unix)]
        let s = Some((self.dev, self.ino));
        #[cfg(not(unix))]
        let s = None;
        Self::audit_meta(&self.path, self.byte_len, s)?;
        Ok(&self.path)
    }
    pub fn open_verified(&self) -> RRes<fs::File> {
        er(fs::File::open(self.path_verified()?), E_SEAL, "open")
    }
    getters!(copy export_blake3: [u8; 32]; copy byte_len: u64;);
    pub(super) fn from_reader<R: Read>(mut reader: R, max: usize) -> RRes<Self> {
        let dir = Eph::create("sealed-export")?;
        let path = dir.path().join("export.ndjson");
        let f = ms(
            fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&path),
            "sealed",
        )?;
        let (mut w, mut h, mut byte_len, mut buf) = (
            BufWriter::with_capacity(64 << 10, f),
            blake3::Hasher::new(),
            0u64,
            vec![0u8; 64 << 10],
        );
        loop {
            let k = er(reader.read(&mut buf), E_ESC, "stream")?;
            if k == 0 {
                break;
            }
            byte_len = byte_len.saturating_add(k as u64);
            ensure_dn!(byte_len <= max as u64, E_QUOTA, ">{max}B");
            h.update(&buf[..k]);
            er(w.write_all(&buf[..k]), E_ESC, "stream")?;
        }
        ms(w.flush(), "flush")?;
        let export_blake3 = *h.finalize().as_bytes();
        drop(w);
        ensure_dn!(byte_len != 0, E_EXP, "empty");
        set_mode_optb(&path, 0o400)?;
        set_mode_optb(dir.path(), 0o500)?;
        let m = Self::audit_meta(&path, byte_len, None)?;
        Ok(Self {
            _dir: Arc::new(dir),
            path,
            export_blake3,
            byte_len,
            #[cfg(unix)]
            dev: m.dev(),
            #[cfg(unix)]
            ino: m.ino(),
        })
    }
}
macro_rules! sealed_export_delegates {
    ($len_fn:ident) => {
        pub fn sealed_export(&self) -> &Sef {
            &self.sealed
        }
        pub fn export_blake3(&self) -> [u8; 32] {
            self.sealed.export_blake3()
        }
        pub fn $len_fn(&self) -> u64 {
            self.sealed.byte_len()
        }
    };
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedSandboxExport {
    sealed: Sef,
    elapsed_ms: u64,
    preflight: Pr,
}
impl Sse {
    sealed_export_delegates!(byte_len);
    getters!(copy elapsed_ms: u64; ref preflight: Pr;);
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SandboxExportBytes {
    raw_ndjson: Vec<u8>,
    export_blake3: [u8; 32],
    elapsed_ms: u64,
    preflight: Pr,
}
impl Seb {
    getters!(slice raw_ndjson: u8; copy export_blake3: [u8; 32]; copy elapsed_ms: u64; ref preflight: Pr;);
}
fn audit_single_file(
    dir: &Path,
    exp: &str,
    max: u64,
    sz_e: &'static str,
    lbl: &str,
) -> RRes<PathBuf> {
    let mut found = None;
    for ent in er(fs::read_dir(dir), E_CROSS, lbl)? {
        ensure_dn!(found.is_none(), E_CROSS, "{lbl} >1");
        let ent = er(ent, E_CROSS, lbl)?;
        let p = ent.path();
        let m = er(fs::symlink_metadata(&p), E_CROSS, "lstat")?;
        let ft = m.file_type();
        ensure_dn!(
            !ft.is_symlink() && ft.is_file() && ent.file_name().to_str() == Some(exp),
            E_CROSS,
            "{lbl}"
        );
        ensure_dn!(m.len() <= max, sz_e, ">{max}");
        found = Some(p);
    }
    found.ok_or_else(|| dn(E_ESC, format!("{lbl} missing `{exp}`")))
}
pub fn validate_crossing_output_dir(dir: &Path, max: usize) -> RRes<Vec<u8>> {
    let (p, mut raw) = (
        audit_single_file(dir, "export.ndjson", max as u64, E_QUOTA, "crossing")?,
        Vec::new(),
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
fn is_rlim_exit(ec: Option<i32>, diag: &str) -> bool {
    matches!(ec, Some(134 | 137 | 139 | 152 | 153)) || {
        let l = diag.to_ascii_lowercase();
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
        Err(dn("E_OPTB_SECCOMP_UNSUPPORTED", "linux x86_64 required"))
    }
}
fn join_opt<T>(h: &mut Option<thread::JoinHandle<T>>) {
    if let Some(x) = h.take() {
        let _ = x.join();
    }
}
fn run_bwrap_stage(
    mut cmd: Command,
    bpf: &Path,
    elapsed: &mut u64,
    wall: u64,
    max_e: usize,
    exp_cap: Option<usize>,
    lbl: &'static str,
) -> RRes<Option<Sef>> {
    let mut ch = ms(
        cmd.stdin(open_bpf(bpf)?)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn(),
        lbl,
    )?;
    let (so, se) = (
        op(ch.stdout.take(), E_SET, "stdout")?,
        op(ch.stderr.take(), E_SET, "stderr")?,
    );
    let mut oh = Some(thread::spawn(move || -> RRes<(Option<Sef>, Vec<u8>)> {
        if let Some(m) = exp_cap {
            return Ok((Some(Sef::from_reader(so, m)?), Vec::new()));
        }
        let mut b = Vec::new();
        er(so.take(max_e as u64 + 1).read_to_end(&mut b), E_ESC, lbl)?;
        ensure_dn!(b.len() <= max_e, E_RLIM, "{lbl} >{max_e}");
        Ok((None, b))
    }));
    let mut eh = Some(spawn_bounded_reader(se, max_e));
    let st = wait_child_bounded(&mut ch, elapsed, wall, E_RLIM, E_ESC, lbl, || {
        join_opt(&mut oh);
        join_opt(&mut eh);
    })?;
    let eb = join_bounded_pipe(
        op(eh.take(), E_ESC, "stderr")?,
        E_ESC,
        E_RLIM,
        lbl,
        "stderr",
        max_e,
    )
    .inspect_err(|_| join_opt(&mut oh))?;
    let res = op(oh.take(), E_ESC, "stdout")?
        .join()
        .map_err(|_| dn(E_ESC, lbl))?;
    let lossy = String::from_utf8_lossy;
    let fail = |d: String| {
        dn(
            if is_rlim_exit(st.code(), &d) {
                E_RLIM
            } else {
                E_ESC
            },
            format!("{lbl} ({:?}): {d}", st.code()),
        )
    };
    let (sealed, _) = match (exp_cap.is_some(), st.success(), res) {
        (_, true, Ok(v)) => v,
        (true, _, Err(d)) if d.code == E_QUOTA => return Err(d),
        (true, false, _) => return Err(fail(lossy(&eb).into_owned())),
        (false, false, Ok((_, ob))) => return Err(fail(format!("{}\n{}", lossy(&ob), lossy(&eb)))),
        (_, _, Err(e)) => return Err(e),
    };
    Ok(sealed)
}
pub fn elaborate_and_export_in_sandbox_sealed(
    p: &Pol,
    tc: &Ptc,
    mod_name: &str,
    src: &str,
    roots: &[&str],
    base: Option<&Path>,
) -> RRes<Sse> {
    let preflight = preflight_check_option_b_lean_source(src)?;
    let md = p.max_diag_bytes;
    chk_ident(mod_name)?;
    ensure_dn!(
        !mod_name.contains('.') && !roots.is_empty(),
        E_ID,
        "mod/roots"
    );
    for r in roots {
        chk_ident(r)?;
    }
    let (c_lean, c_exp, c_base, eph) = (
        ms(fs::canonicalize(tc.lean_bin()), "lean")?,
        ms(fs::canonicalize(tc.leanexport_bin()), "leanexport")?,
        base.map(|d| ms(fs::canonicalize(d), "base")).transpose()?,
        Eph::create("sandbox")?,
    );
    let (bin_d, in_d, wk_d) = (
        op(c_lean.parent(), E_SET, "parent")?,
        create_private_subdir(eph.path(), "input", 0o700)?,
        create_private_subdir(eph.path(), "work", 0o700)?,
    );
    let (sysr, ml, mo, dm, fm) = (
        op(bin_d.parent(), E_SET, "sysroot")?,
        format!("{mod_name}.lean"),
        format!("{mod_name}.olean"),
        BASE_STAGE_DIR_MODE,
        BASE_STAGE_FILE_MODE,
    );
    let sf = in_d.join(&ml);
    er(verify_base_stage_permissions(dm, fm), E_SET, "perms")?;
    ms(fs::write(&sf, src.as_bytes()), "stage")?;
    set_mode_optb(&sf, fm)?;
    set_mode_optb(&in_d, dm)?;
    let hb = c_base.is_some();
    let (lp, kinds): (&str, &[Lpk]) = if hb {
        ("/base:/work", &[Lpk::StagedBaseDir, Lpk::OutOleanDir])
    } else {
        ("/work", &[Lpk::OutOleanDir])
    };
    validate_sandbox_lean_path_order(hb, kinds).map_err(|e| dn(E_SET, format!("{e:?}")))?;
    let (bbit, blen) = (if hb { SANDBOX_MOUNT_BASE } else { 0 }, seccomp_bpf().len());
    let chk = |ro, rw, stg| {
        verify_sandbox_policy_witness(
            true,
            true,
            true,
            true,
            0,
            true,
            blen,
            SANDBOX_MOUNT_NIX_STORE | ro | bbit,
            rw | SANDBOX_MOUNT_TMP,
            hb,
            p.cpu_seconds_cap,
            p.address_space_bytes_cap,
            p.nproc_cap,
            p.work_tmpfs_bytes_cap,
            p.out_tmpfs_bytes_cap,
            p.wall_timeout_ms,
            p.max_export_bytes,
            *preflight.preflight_blake3(),
        )
        .map_err(|c| dn(E_POL, format!("{stg} ({c})")))
    };
    let (w1, w2) = (
        chk(SANDBOX_MOUNT_IN, SANDBOX_MOUNT_WORK, "s1")?,
        chk(SANDBOX_MOUNT_WORK, SANDBOX_MOUNT_OUT, "s2")?,
    );
    let wcap = w1.work_tmpfs_bytes_cap();
    let (bpf, tcap, mut elapsed_ms) = (
        eph.path().join("seccomp.bpf"),
        wcap.clamp(1 << 20, 64 << 20),
        0u64,
    );
    let mk = |ro_src: &Path, ro_dst: &str, fsz: u64, rw: Option<&Path>, out_cap: Option<u64>| {
        let mut c = Command::new(&p.bwrap_bin);
        c.env_clear().args(
            "--unshare-all --unshare-user --disable-userns --assert-userns-disabled --cap-drop ALL \
--die-with-parent --new-session --seccomp 0 --ro-bind /nix/store /nix/store"
                .split(' '),
        );
        for (fl, dir, dst) in [
            ("--ro-bind", c_base.as_deref(), "/base"),
            ("--bind", rw, "/work"),
        ] {
            if let Some(d) = dir {
                c.arg(fl).arg(d).arg(dst);
            }
        }
        c.args("--proc /proc --dev /dev --size".split(' '))
            .arg(tcap.to_string())
            .args(
                "--tmpfs /tmp --chdir /work --setenv HOME /tmp --setenv TMPDIR /tmp --setenv PATH"
                    .split(' '),
            )
            .arg(bin_d)
            .args(["--setenv", "LEAN_SYSROOT"])
            .arg(sysr)
            .args(["--setenv", "LEAN_PATH", lp, "--ro-bind"])
            .arg(ro_src)
            .arg(ro_dst);
        if let Some(sz) = out_cap {
            c.args(["--size", &sz.to_string(), "--tmpfs", "/out"]);
        }
        let f = |k, v| format!("--{k}={v}");
        c.arg("--").arg(&p.prlimit_bin).args([
            f("cpu", w1.cpu_seconds_cap()),
            f("as", w1.address_space_bytes_cap()),
            f("fsize", fsz),
            f("nproc", w1.nproc_cap()),
            "--nofile=256".into(),
            "--".into(),
        ]);
        c
    };
    let mut c1 = mk(&in_d, "/in", wcap, Some(&wk_d), None);
    c1.arg(&c_lean).args([
        "-j",
        "1",
        "-R",
        "/in",
        "-o",
        &format!("/work/{mo}"),
        &format!("/in/{ml}"),
    ]);
    run_bwrap_stage(
        c1,
        &bpf,
        &mut elapsed_ms,
        w1.wall_timeout_ms(),
        md,
        None,
        "stage-1",
    )?;
    let ol = audit_single_file(&wk_d, &mo, wcap, E_RLIM, "stage-1")?;
    set_mode_optb(&ol, fm)?;
    set_mode_optb(&wk_d, dm)?;
    let w2m = w2.max_export_bytes();
    let fsz = (w2m as u64).saturating_add(1).max(64 << 20);
    let scr = "exec </dev/null; e=$1; c=$2; m=$3; shift 3; \
\"$e\" \"$m\" -- \"$@\" >/out/export.ndjson; \"$c\" /out/export.ndjson";
    let mut c2 = mk(&wk_d, "/work", fsz, None, Some(w2.out_tmpfs_bytes_cap()));
    c2.arg(&p.shell_bin)
        .args(["-eu", "-c", scr, "optb-export"])
        .arg(&c_exp)
        .arg(&p.cat_bin)
        .arg(mod_name)
        .args(roots);
    Ok(Sse {
        sealed: op(
            run_bwrap_stage(
                c2,
                &bpf,
                &mut elapsed_ms,
                w2.wall_timeout_ms(),
                md,
                Some(w2m),
                "stage-2",
            )?,
            E_ESC,
            "no export",
        )?,
        elapsed_ms,
        preflight,
    })
}
pub fn elaborate_and_export_in_sandbox(
    policy: &Pol,
    tc: &Ptc,
    mod_name: &str,
    src: &str,
    roots: &[&str],
    base: Option<&Path>,
) -> RRes<Seb> {
    let s = elaborate_and_export_in_sandbox_sealed(policy, tc, mod_name, src, roots, base)?;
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
        elapsed_ms: s.elapsed_ms,
        preflight: s.preflight,
    })
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBExpectedDefValue {
    ExactDefValueAst(OptionBExprAst),
    ByteListMatchingBlake3 {
        is_chunked_list: bool,
        expected_blake3: [u8; 32],
        expected_len: usize,
    },
    CompanionTheoremAst(OptionBExprAst),
    BehavioralSpecAstDigest {
        expected_ast_blake3: [u8; 32],
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBExpectedDef {
    pub name: String,
    pub expected: OptionBExpectedDefValue,
}
impl Def {
    pub fn new(name: impl Into<String>, expected: Val) -> Self {
        Self {
            name: name.into(),
            expected,
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBTargetBinding {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub candidate_ssa_blake3: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub theorem_name: String,
    pub expected_defs: Vec<OptionBExpectedDef>,
}
const NOBLE_NS: &str =
    "NobleMemSem X86_64MemSem X86_64LoopInv X86_64Avx2Sem X86_64Fnv1aSem X86_64MemEqSem \
X86_64CksumSem X86_64RespIndexSem X86_64CallLinkSem X86_64ContractSwapSem \
X86_64StoreWorldSem X86_64RegAllocSem X86_64RegAllocLinkedSem X86_64RegAllocSuperoptSem \
X86_64HardeningSem NobleRfc8439Sem NobleAuthorityInterfaceSem NobleComposedNvmeAuthE2E \
NobleNvmeQueueReflectiveSem NobleOptionBTactics";
const EXTRA_PRE: &str =
    "AndOp Classical DecidableEq GetElem HAnd HEq HOr HPow HShiftLeft HShiftRight HXor ISize \
Inhabited Init Int Int16 Int32 Int64 Int8 Lean Neg OrOp PEmpty PLift PProd PSigma PSum Pow \
Quotient ShiftLeft ShiftRight Sigma Std Sum ULift USize XorOp instAddNat instDecidableEqBitVec \
instHAnd instHOr instHPow instHShiftLeft instHShiftRight instHXor instLEInt instLTInt instNegInt \
instOfNat instOfNatBitVec propext";
const SW_REQ: &str = "
X86_64MemSem.MemAbiInitState E-?:jr=#Mg71qD35?+_W.`O?%_VC^MdKhZRJ/D4#
@NobleMemSem
Mem eQ7:olK&oJANh8Am9(FAO[(.K4DFo<,l8'VbnIYA
MemRange DP'rBrC^Yl/;(%:Zbp2i[:(.rFU?p]H'hMwiUDNc
memFramePreserved -)]#BC35P3sq`xAcn&'2Ifo+LDR@]C9`-CQ9qLcK
@X86_64CallLinkSem
CallLinkState t3FYq`2`.QY7e#K$#^,uLp=.^Xn?I/>Zs&BBZL&P
CallerSavedHavoc '0()f7eD$S2bhSk:fOcx6:NKIZN)rCuZSPqo,xh&
LinkedCallee bK*9hGZ6db8v*8c(3-&.(+nC(;V-V6R)K4^UeG?N
StackMemDisjoint N/lix`W3sK9J3bW0iPlqN:Ha(.SUwL;8OT0Z:O;9
initCallLinkState ^X>Pn])rRvAG<6r+*d<wT/D;QZe(qrkLD;JYN^sw
@X86_64StoreWorldSem
SWEntryPreSat YJD0L6eSc_^HY$0mSccJcZw@[^8DJ+'=Zfj;M8pt
StoreWorldEntryPre G1KvDS(=#c;MVRFqN5TR52)qrm`tk1+:O(7W#%wq
StoreWorldProg V7(LJ8v^,MFc)E`g9$#ZRbGxfr8Pt+'NB&;:>KPB
StoreWorldStmt UT8U#m$hrpXW9;Q)I7-:ISI,rMV1RI-UXC*?]BmR
evalStoreWorldProg 8Qo^70LhWGX)Nep9D`?ISfc8)<(cqCsc`Ob:/xKt
swStepBound <C.h>0*b[OR''5ep*M6x)q.UQb8`/.Ud35LIS0>B
";
const SW_ALLOW: &str = "
X86_64MemSem.emptyMem .+6xug.&D=2D#V;>Jd2/]$]DYOl)8B9^1@Rr58ov
@NobleOptionBTactics
NobleNonVacuous `cd2?%_iefuH>U-77QKpqhR]eQ:7jkoh=lEi'epF
noble_nonvacuous_of_witness )#q0m4B%K)t)`Cq*OoRpDZV):iNm(Ae4LTf],B9#
@NobleRfc8439Sem
chacha20Block @PjfC:ddahFRLCSR,?VHD=6uNlC;n^k_9,C(vNTI
rfc232ExpectedBlock -M'xegW=h#[c6ju6[f?3ctul[5.'-V<<5GD#$H-,
rfc232Key ]u.$$5i#bXDX=>6;Fj(%%wT)4c,xqs$iw-(<Ah;a
rfc232Nonce j%3+q3^MJpj%<(j5;xsPuW&990m$8S[SR$`FI`)`
rfc8439_2_3_2_chacha20_block_vector M'PEKF(lhft1@O2`*]a(q1t)XW_-Rul=(@B>?f&U
@X86_64CallLinkSem
bytesEq_frame_preserving $=%5@qj(HPGZP)9M2*fp;eVfK7K[V`T0penZ&16d
bytes_eq_avx512_callee_sound jLeG/m)w8'e61..fk*#R<_drvpt.qTV?:$ukY,Vt
bytes_eq_avx512_resource_sound YH<IvN,IP3s==OdXHV7GJOR-)-c$wuO-'g*mix[N
fnv1a_frame_preserving 2-=A9Vv^=`C*-;O@A<o&o?R<CKs6*`SaU*i0ulvF
fnv1a_hash_u8_callee_sound Ik5kO*00mRW/%j@6/3h7*lR2i/=6wKI+=X2-12_`
fnv1a_hash_u8_resource_sound gO]II&t)jkLjvK93ER,u<-7g^:GXdmZl2-E(L,rk
resp_index_lf_avx512_callee_sound WTR%DC]/.Rc$F>Rn(3q)ItdTf0=i^L1iUn5JWF[b
resp_index_lf_avx512_resource_sound quW:Fga%LPm7mlRHKVwE[?X7s?4tv8[OE<SB$B7g
rfc1071_cksum_u8_callee_sound BYJ`oUYTLamDcG-;cS2?I'd<372BQjFX2FWuiaTY
rfc1071_cksum_u8_resource_sound bo+^F)pM?'fJEgNJ<EH/dbM17oO=DHNnL*gKxtBw
rfc1071_frame_preserving '96FG7KVPCBT+%(s.s)WKdN:]Z#kSm#HJd1W)l=_
@X86_64ContractSwapSem
byteClassScannerContract r8vF64sYk[&&g2@TZ*ZL%ru`c<Hdk`fd[p^[HXF<
byteClassScanner_frame_preserving ,D_)]lQO#tX,aI$)2A.=f98KIAL#v=Df]w,anZP8
execK1Avx2Callee G/erQ1Q`^Rk($^Si4K40N4bMVZN@Yccd<:R?HQ?C
execK1Avx2PeakStack l*>=;'?s#2+c?_QM])@?b?LHqJbg>IeAg;DsD@`m
k1_avx2_callee_sound *x+JwZ`o1%i7Y.$(QLtIXFU/w$Il<+(/(w6_Rtc%
k1_avx2_resource_sound c(fGoEvnc4t@[J#Hw+#7@h=bRFL=JsIs`7`+EcKm
@X86_64StoreWorldSem
ExecStoreWorldLinked ^NE],>Gg-gDEfm6:&sT%V9s$rOGm)s`p_o9,6(<6
ExecStoreWorldLinkedWithRes l&>QboWmaDi>/TG>,We@f17C[eWwD_bQqcNqwS31
SWProgSafe `gS>m=ft2.3v,^t67e@]hITZf7'TuFMt:10'atS9
SWStmtSafe lhGCAi'=qc,e2kZK80?OWqUH6p#k*^Qk4R_<pL[W
checkSWEntryPreSat oBF6uLne)>3wWEana%6w_kqBeEPhv6iN7<GgGoBd
checkSWEntryPreSat_sound 3<mdN:KwaenEs`]q)_7cnm8H?X[8fwgsX]gVh41M
checkSWEntryPreSat_sound_full EX.d3+wf)_'-WWjYnQSDqx7umd8+=,O2U7%>LLX/
checkStoreWorldSafe ,QlAX(MaXJ_v;h_^8tiBcIPFpjSR*((9i*x*uI+)
checkStoreWorldSafeWithCallees Y<G-g9q]wD[:Y8f-]O3ZF0[-5jn<1+KX7k%np+G*
checkStoreWorldSafeWithCallees_sound lEGC@BF.(cgr8x+#ICkiL$'lJjH_=d9[gox#M%6q
checkStoreWorldSafe_sound Xq/]j,^)7utha8THD'FA4G.+Of'6M51j=p8c8tWi
evalStoreWorldStmt_preserves_unwritten W$'XejRt@$@glOm6Ot5[8JA%%biepx;s4`J;`Gq)
swInclusiveStepBound r$P`/[K.dR310j]C[YrW9<7@u`&#]ThZKh8btxs&
swStaticStackBound t2%4k4rPN^tDB9ceqK2KlOvJg5m-jJ-HM0n>?b8_
validateStoreWorldLinked dRGpX``F*<nd9UcR[=jk=ksr7OqE-;34Smf3c<JX
validateStoreWorldLinked_inclusive_sound T-<1)K[cYP3oV5kIw?)PSx$_52Pm'$RWgLFeT9C0
validateStoreWorldLinked_sound pcPsm_=9SM*/YnsqAL<5W;m:e^KX92VekChlldmB
@X86_64StoreWorldSem.SWStmtSafe
eq_11 UH8:b-p*v+bcO^])1mbH(LgpW[<'rTNDhOSrcS&?
eq_13 LJ^k+Qm(,K7v`vlA2p4niR_D;].SD0<p=Rm,hccD
@X86_64StoreWorldSem.evalStoreWorldStmt
eq_11 UEYV(1JXiluBE''S04ursZx_[1^5[@WonpF1@OVv
eq_13 Z7k<;>VmvSW?mw)CU:D$F)Y$8&[w?VCs4xZbPSww
";
const CORE_PRE: &str = "
Add d;tI'X4m+:A;e&3V?68:2udfs[m]K<Jg8.F5;hNr
And ,x%mXr#u)vXKUA-ku5W)76luKa'-wR^V,pS,8UUf
Append /sBEC:RhFCWQbtE1PNd&=A-@ZjMukp&B=dpCC5,b
Append.append WTBiE9$9h@</S8&&-,>']`DTB8iC)sTNF>P&X99Z
Array M888jrKQYU@*LZX`%A^t5dA?TLX*VvRVgWc-Ycjf
BEq 7](EBC]jmA8lZ@DQd=<f4=@_$NwG7:+`daQTk#E<
BEq.beq GLKW8YSmFOnDZx=^@SdV?7)o`D<.KoOW5b*4-8>`
BitVec avdVfZ3@4su>>_=AECw>D#;Lcr+m0Vf3<;AAuv;9
Bool =%]uv+>Ql#ZoUUa+,om'[WlVdc<*4UGrm01K:fVP
ByteArray +CavOK>W=pQdJs%E#7rFh5hnPP=?0Ri#iXZdh/m0
Char oOJkCOq0W19NFCda5wY,Yfem3oI+'2F23%A2DAe8
Decidable KsM+khZRX@5-Qm&ZC^nhOCaniR8wX9`r]pUecg7t
Div /Vpj'AhH^35Mo&[G0*AYu7>U%urY8v<p<4>t$Cm9
Empty `fY`dH6MkZq=PmZ(aaQx6d['NAb<M@nPetFZt%xQ
Eq R^.'2IaoJ/ra=2*ECRW]i2]2=%BhuWoNH]I1c@AL
Exists %MAC4GveipeUhH3Pf_WC`VStWno6QqS+M/,8W`hv
False 3KNC&;]B_%rDf-O1P7[mFQ[PM-kd.^[2v`K9]0s$
Fin p*?WTRHi0mrS-hv.jB.5L2La]^/WlaRpBx-OL1$T
GE.ge 3:)B;mxM(vku$)G[sb:TbrPt2nD-.V>H:l6Kd1oY
GT.gt bDuQ/lvP'^O&aB)YwG-44@el1Y(bI;;5_?[`N=-$
HAdd.hAdd #JrOY[i*/nZ0aPp_:uZc?X3eE^X*&Z_JYPo9?3#<
HAppend W,^1..s7>k<'ltL^ZQ'4$^FSnk&S?[e$xV,2,FIW
HAppend.hAppend )X_Ja&NX(R.R0`&=q86.+m,6F;`D>/mVBj&*YxLc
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
Membership e]sZujp+w+6DbgO)_N#pNk>DHu`rYV7K92E.R;xk
Mod FeP#@W1CC6PZbk/9J%>MAD/<n>HO1*Q)DP]?0jl&
Mul p':u]C/q$'EGRRgnXHWEiBoDe+C0$9_n@,l_wBY9
Nat a:GgN`I/b_G3o,q)Qq)O>>1?1]&pi*CX00eN@lM=
Ne Fw/ie0>pSYWvJGTpt$kM2N*4q%pXxG2Otvbt41&?
Nonempty ,8%A2M<DJwq1DcUaPe7mK89x=I-R943.YJ7/0CL:
Not rt8_iAhOE'Pf3F*0<K;6#ew-^$RY^RKd]</^f]wx
OfNat Kw(O-_pcwOP=@6s>-nEkm7rGLks_d=U<`ZAiUOpC
OfNat.ofNat kln*7+/*GRGZ9cg^ITQT-Hb^JGk2eFVM_ZCVl;)e
Option 8L[cPS.`aG4I#XWN]Aep>AUnQLIir?t`NIZH+$2U
Or 8xCC8N:)u4[Fi7@`:luUn1A_xIr%L=n7np<<o$6?
PUnit 7A[TMrVQ0(3Y+[>Gb?Dmls/#w+J*ve^7[T<<IA^D
Prod >87Vk>ME1i-_UKg1vY[1$e6[H`.8MG/fVYGs&2'm
Quot ZjgKa5F^IvRG:`3ZOY_J[h[v`32T?A&Ll2)GfOrG
String )[3`7Pq'%5jwDb9(f_*9Hb)m824<J*YS>2H=HMVl
Sub ]lq&gBB9s[*<1I@6d7p()6xGUSRa/I8pa^`ZB63t
Sub.sub #cK*TN&fis%M2*kL$xX7[b.$6Ru91b^,b4rp0C/V
Subtype '&ftvQ:>CYc1GD7DXFDli&;[p5xX:D=kvlmgMbFs
True O&<;t9wY,>`L4/M#0B2F8i.J6CQJP%4x`(vU,0gj
UInt16 ]Q<KU[X$pBU``-K[ek4V5FsO(qV-1]rmV8kC4$A$
UInt32 &33BP2;V7$Q&6m)hVC$V$=m3Ir_`o1&1:'I8cbFc
UInt64 TU0F3,`#tB4ZPKYHjq`$'aw/[CctX/(axx&2O:gt
UInt8 `8_:-he;8-K`@8Lj2pf3Zpg.[HJkpb`fpvJ[0AG[
Unit A(ltUqB[bP3lbR<L[^W[G$7YZ[89Zes8VbfZHva-
instBEqOfDecidableEq AKU`=^sSKT3q_bQ3b9QBBjpP[CN$Il7HYK#-tp$]
instDecidableEqBool 9PljFK#0tY&q%[j8?K/aANI*Y'4:rZ;8Nc7c`ehx
instDecidableEqNat LZ;mZaRT=Rb<5a`Y7i=i-0Ysx@;<-4Kdr'CgC[.H
instHAdd mQ+8$p-Qplbf[8la/q4xi3dFYMU2:^R]u;tQ9Tt5
instHAppendOfAppend D_PAQdq4q71FApR`4JIF([s8*1TSRUL]M@%#<9Ld
instHDiv -uFa]VFc4SN&)ge^3',hT`cn]qP/gxRBdUZH_$Y;
instHMod +7G-a$FnZC,C?`MW1=v?1](4gm&0t^6P`4JZWO'Y
instHMul nfQOvK5PFPF`7:]rLj/pW]72#.%CV_=%NH7lf,xg
instHSub R_I;bigkIIWTascL4e1@jkd>q%XmBX/x+TTZ+wJA
instLENat e(]>I@3V3b8r.aH;3Z1&bC@6h*ud1j;ISVfQducb
instLTNat p2fJIPnVab6F4C:27r+K'[Lh>JOt5d?gR^-IR'iI
instMulNat .hZD$b/UcY2d.7#TgHhAcPL_eRY1(QZ:i+BkSOb$
instOfNatNat A)r8oT(i&Ogd^X9EhKsK5p`uY'FFm)sE)=PD#)qq
instSubNat #<$8hFU:n,+Prh_05OFT<(Z#B8RR+B.afex0p;F;
@BitVec
instAdd CdBLY=k3wqf7bdKcW9bM2,72_<(e4eQqAI]j*6,D
ofNat 8(h=muA90jtmpUbMEql6Ucw?qG;1Lk)g`+BmYMLZ
toNat sloV@]0@$:Xn6VM,.W_Ev8e:vlgmdW#oKMT<$p:_
@List
append ,A+6K%Yfu>&gH4WFJ^3l3Qi)XaqX$qKLJ#@*3dUd
flatten np:*%$2rTCBO<<1H_Dlc7eo11UrusI2D9m-9ej=w
instAppend d$X.5mkdpT*LQ)M-CkS]ij[ZC^p/'uXY`wh9gBh<
@Nat
add 2*O9+#*HfG[PV:joH.+r`v#@kO7=nV;]FJg1?ULo
div MH&YnE%<-S1R0=HFHg:sF%P&J6mZETt&]-=l4_ph
instDiv qhtC^$A+nfS/s(s<Wnc&.bNaZrC4rtg4EH/-5CEF
instMod Fd%@(>.-.mUAKGicVdEbWm>NM./A<CE(>.*@3Irq
mul a@B$ibPkGKB9TrgCQQ:s.TSx7m09uw3qi6N<?8;,
sub qAh[>Ogfkt*V<g=LFP0#p8(&R[qi5.RO4U.)lVFx
@UInt16
instOfNat V>w<IU,CVgJ<WIlq0wD@<iIqB^VOxZb*YbO]&c'Y
ofNat d&AK$QDWq.E,oR__?;0Y&>rSe*=xbm+7@x'WH.'-
@UInt32
instOfNat 2,LRO1PY9b/^J:hq=]M]nrD)+RkDSsi1vXVY6LNr
ofNat [6[oK/bABHhSu>X7tw[JZP1&jC)8=EZBKYbUKKlM
@UInt64
instOfNat J/9;<p[u&cT8NxI@uW-vDnH4=QaF_$Lx=b7imcGl
ofNat DcAc->Q2,0qT]EU1_fU=]xsCdc7G2fcIx,t<v[3`
@UInt8
instOfNat 5+-v+7(T(3K)[m%Hjd=/8_v1=AGjxx0nFj7BF%X/
ofNat [b&c7/VZoM(#4DHXPlX#D:Sb[H%]0-ADvV.OV]89
";
const NBD_REQ: &str = "
@NobleBaseDefs
CtLeakEvent Kh'<Qv5BoN0bP>`lYxcnVpbv.MWq4Ilg;=OgdX@K
CtSecretIndependent *jYHY8udECQw4f8s1,ncNKdt#-]B8P4m@dM,#[3=
CtTrace q:k<uN_u.C0;gwFa*7jpSKa22LD99?,G_jWjXNCb
EntryPreSat (6PNF.q>s45669_g.mpEsdZLqS?a,.>8>Vj_[%N8
Mem 35HCN7@NrKjq-M<r0Kv&[?eG9UNq.>?g;qOEo7b<
MemAbiInitState ABs*Qv'j4R^#<4Damm=daD:s;@TJnUK75NBl)2Hm
MemRange ,vK8pY.<mwGS0p2v-_L6PFOT$PwlYf;x%3LAvmi+
SWEntryPreSat 'mXYCRj^1(2/j-/&8l4PlEIB<Nlo5inn&@9:)oH=
StackMemDisjoint K*6<GC6tSInm`69)'6dAo?T[hdcVV2_dV0%YWKkK
StoreWorldEntryPre BP:xU.'6H>'eB]pQq?SFVSK<><K/ktF::=AaTisK
StoreWorldProg [dlMN5(o_jE+=BN$KJp&nojujA4;_6)XkII]i>oh
StoreWorldStmt jUvJOZUTH?GpJ>'<YQ4qHSYnQUap`wiYTaY/lgBs
condMem <;ec72*aP%Mjd`T'd#'gT/Ql(Q8.7-6X#-Y=8^k8
evalStoreWorldProg HYfrS2L@cf_Nqojldr49@'_xhRZq.;DFVx32fx[F
linkTableWellFormed %KFlf<vv_ZG1Q#2MqAwCUl1I.ea;suks]t?af/Pk
memFramePreserved @SrIA(Kg^2*5OL.hu^t2>H[/Y7)igMYT,C?nH-o+
mkLinkEnv iS%.0c&cVY]g%2Y1]n2134&/Y]3_^9cA`eo<3`91
readU64 G>m#u;W%KC)t03I3#fc0]^FFr-?kqE=ORhE^(+JD
seqSWStmts M^2SQUYv>t@ItqC$82c,bS]g-7*aPjf7.VT^'n8)
spanAuthorized al]Y$[f1Ms;)+NN9.>:^o&Si>F.3)aqmBro=dljs
writeU64 KIjgd0m'8TV+gs=4i)2q1Us,*g^k,@2<7[0#-Nw(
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
NobleBaseDefs.evalStoreWorldStmt.eq_13 kX#/RLu&Yc&t7pa5:D,0EKVlgSvpoP0H1X;p>JF4
@Aarch64Blake3ByteProof
aarch64Blake3CtObligation gAPQD;`E457KHcIsOmkdYx+Xs/0w5=E3q+tA5:EY
aarch64Blake3Op1Obligation U=dH#dx;gLDHcof^TPbMXewoOVHU=,Q=9L]qsqie
aarch64Blake3Op2Obligation /#>6qdaAG/`bxoCb=2YJHvxnU/X-p?Q5wta@I:??
@NobleReflectiveParseByteProof
parseGate1ExecObligation cL[UAdt1DUhGAHF+J)w)V++>AG;$*'`*B+uJFlDn
parseGate2ExecObligation v/7FgEDvjF3J=mV^%0T:?:v+'cO<4xTKnY_8`M/+
parseGatesCtObligation 2NWMq3.rFP41`Ws/?&R[,*lv+70D@_:c[)YMB@YM
";
fn dec85(s: &str) -> [u8; 32] {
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
    req: BTreeMap<String, [u8; 32]>,
    allow: BTreeMap<String, [u8; 32]>,
    ns: Vec<String>,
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
            let mut pfx = "";
            tbl.lines().filter(|l| !l.is_empty()).filter_map(move |l| {
                if let Some(ns) = l.strip_prefix('@') {
                    pfx = ns;
                    return None;
                }
                let (k, d) = l.split_once(' ')?;
                Some((
                    if pfx.is_empty() {
                        k.into()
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
            ns: NOBLE_NS
                .split(' ')
                .chain(ens.iter().copied())
                .map(str::to_string)
                .collect(),
        }
    }
    pub fn closure_blake3(&self) -> [u8; 32] {
        let Self {
            id,
            ref req,
            ref allow,
            ref ns,
        } = *self;
        let mut h = crate::HashBuf::new("noble-pcc-optb-base-closure/v2");
        h.cstr(id);
        for m in [req, allow] {
            h.u64(m.len() as u64);
            h.kv_map(m, false);
        }
        h.u64(ns.len() as u64);
        for p in ns {
            h.cstr(p);
        }
        h.bytes()
    }
    pub const fn closure_id(&self) -> &'static str {
        self.id
    }
    pub fn protected_namespace_prefixes(&self) -> &[String] {
        &self.ns
    }
    pub fn required_decl_count(&self) -> usize {
        self.req.len()
    }
    pub fn allowed_base_decl_count(&self) -> usize {
        self.allow.len()
    }
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::{option_b_sandbox::{OptionBStatementAuthority, OptionBTargetBinding, SealedExportFile, VerifiedOptionBExport}, VerificationDepth}; fn forge(sealed: SealedExportFile, binding: OptionBTargetBinding) -> VerifiedOptionBExport { VerifiedOptionBExport { sealed, base_closure_blake3: [0u8; 32], target_theorem_ast_blake3: [0u8; 32], dag_decl_count: 1, dag_top_level_decl_count: 1, format_version: String::new(), axioms: Vec::new(), binding, verification_depth: VerificationDepth::SpecVerified, statement_authority: OptionBStatementAuthority::ConsumerGenerated } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedOptionBExport {
    sealed: SealedExportFile,
    base_closure_blake3: [u8; 32],
    target_theorem_ast_blake3: [u8; 32],
    dag_decl_count: usize,
    dag_top_level_decl_count: usize,
    format_version: String,
    axioms: Vec<String>,
    binding: OptionBTargetBinding,
    verification_depth: VerificationDepth,
    statement_authority: OptionBStatementAuthority,
}
impl Voe {
    sealed_export_delegates!(export_byte_len);
    getters!(
        copy base_closure_blake3: [u8; 32];
        copy target_theorem_ast_blake3: [u8; 32];
        copy dag_decl_count: usize;
        copy dag_top_level_decl_count: usize;
        str format_version: &str;
        slice axioms: String;
        ref binding: Bnd;
        copy verification_depth: Vd;
        copy statement_authority: Sa;
    );
}
fn map_dag_err(err: OptionBNoStdError) -> Den {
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
}
fn me<T>(r: Result<T, OptionBNoStdError>) -> RRes<T> {
    r.map_err(map_dag_err)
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
fn req_decl<'a>(dag: &'a Dag, nm: &str, want: Dk) -> RRes<(u32, &'a ExportDecl)> {
    let (miss, poly) = if want == Dk::Thm {
        ("E_OPTB_THEOREM_MISSING", "E_OPTB_POLYMORPHIC_THEOREM")
    } else {
        (E_BIND, E_BIND)
    };
    let (k, d) = dag
        .names()
        .lookup_dotted(nm)
        .and_then(|k| dag.get_decl(k).filter(|d| d.kind == want).map(|d| (k, d)))
        .ok_or_else(|| dn(miss, format!("missing `{nm}`")))?;
    op(d.level_params.is_empty().then_some((k, d)), poly, nm)
}
fn req_def<'a>(dag: &'a Dag, nm: &str) -> RRes<(u32, &'a ExportDecl, u64)> {
    let (k, d) = req_decl(dag, nm, Dk::Def)?;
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
                .filter_map(|l| l.split([' ', '.']).next().filter(|s| !s.is_empty())),
        )
        .any(|p| ns.in_protected_namespace(id, p))
}
fn is_nonbase(dag: &Dag, d: u32, auth: &BTreeSet<u32>) -> bool {
    !auth.contains(&d) && (dag.decls().contains_key(&d) || !in_prelude(dag, d))
}
fn edeps(dag: &Dag, root: u64) -> RRes<BTreeSet<u32>> {
    let mut deps = BTreeSet::new();
    me(dag.collect_expr_deps_public(root, &mut deps))?;
    Ok(deps)
}
fn nb_refs(dag: &Dag, root: u64, auth: &BTreeSet<u32>) -> RRes<BTreeSet<u32>> {
    Ok(edeps(dag, root)?
        .into_iter()
        .filter(|&d| is_nonbase(dag, d, auth))
        .collect())
}
pub fn compute_pinned_base_decl_digest(raw: &[u8], nm: &str) -> RRes<[u8; 32]> {
    let dag = parse_dag(Cursor::new(raw))?;
    let k = op(dag.names().lookup_dotted(nm), E_UNPIN, nm)?;
    Ok(
        me(dag.compute_transitive_decl_digest_with_detail(k, &mut ExportDeclDigestCtx::new(), 0))?
            .0,
    )
}
type Ast = OptionBExprAst;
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
        e = &**f;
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
pub fn optb_all_consts(expr: &Ast, mut pred: impl FnMut(&str) -> bool) -> bool {
    let mut st = vec![expr];
    while let Some(cur) = st.pop() {
        match cur {
            Ast::Const(n) | Ast::ConstLevels(n, _) => {
                if !pred(n) {
                    return false;
                }
            }
            Ast::App(f, a) | Ast::Lam { ty: f, body: a } | Ast::ForallE { ty: f, body: a } => {
                st.extend([&**f, &**a])
            }
            Ast::LetE { ty, val, body } => st.extend([&**ty, &**val, &**body]),
            Ast::Proj {
                type_name,
                idx: _,
                struct_expr,
            } => {
                if !pred(type_name) {
                    return false;
                }
                st.push(struct_expr);
            }
            Ast::BVar(_) | Ast::Sort(_) | Ast::NatVal(_) | Ast::StrVal(_) => {}
        }
    }
    true
}
fn companion_bound<'a>(ast: &'a Ast, prop: &Ast, dag: &Dag, auth: &BTreeSet<u32>) -> BTreeSet<u32> {
    let (ns, mut bound) = (dag.names(), BTreeSet::new());
    let only_base = |e: &Ast| {
        optb_all_consts(e, |n| {
            ns.lookup_dotted(n)
                .is_some_and(|k| !is_nonbase(dag, k, auth))
        })
    };
    let mut rec = |n: &str| bound.extend(ns.lookup_dotted(n).filter(|k| !auth.contains(k)));
    if let Some((l, r)) = eq_sides(ast) {
        for (x, y) in [(l, r), (r, l)] {
            if let Ast::Const(c) = x {
                if only_base(y) {
                    rec(c);
                    break;
                }
            }
        }
        return bound;
    }
    let (h, a) = spine(ast);
    if is_c(h, "And")
        && a.len() == 2
        && optb_all_consts(prop, |n| {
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
        let chk = |e: &'a Ast, nm: &str, ar: usize| -> Option<(&'a str, &'a Ast)> {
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
            if c1 == c2 && r1 == r2 && only_base(r1) {
                rec(c1);
            }
        }
    }
    bound
}
fn verify_dag_pins(dag: &Dag, pb: &Pbc) -> RRes<ExportDeclDigestCtx> {
    let Pbc {
        id: _,
        ref req,
        ref allow,
        ref ns,
    } = *pb;
    let (names, decls, nz, mut ctx) = (
        dag.names(),
        dag.decls(),
        [0u8; 32],
        ExportDeclDigestCtx::new(),
    );
    let mut dig = |k| -> RRes<[u8; 32]> {
        Ok(me(dag.compute_transitive_decl_digest_with_detail(k, &mut ctx, 0))?.0)
    };
    for &ax in dag.axioms() {
        let nm = names.display(ax);
        let exp = req.get(&nm).or_else(|| allow.get(&nm));
        let act = if exp.is_some() { dig(ax)? } else { nz };
        validate_permitted_axiom_and_pin(
            nm.as_bytes(),
            exp.is_some(),
            &act,
            &exp.copied().unwrap_or(nz),
        )
        .map_err(|e| match e {
            OptBStmtCoreError::ForbiddenAxiom => {
                dn("E_OPTB_FORBIDDEN_AXIOM", format!("forbidden axiom `{nm}`"))
            }
            _ => dn(E_UNPIN, format!("axiom `{nm}` Merkle digest: {e:?}")),
        })?;
    }
    for (is_req, map) in [(true, req), (false, allow)] {
        for (nm, exp) in map {
            let ko = names.lookup_dotted(nm).filter(|k| decls.contains_key(k));
            let act = ko.map_or(Ok(nz), &mut dig)?;
            validate_pinned_base_decl_digest(is_req, ko.is_some(), &act, exp)
                .map_err(|e| dn(E_UNPIN, format!("base `{nm}`: {e:?}")))?;
        }
    }
    for &k in decls.keys() {
        validate_protected_namespace_membership(
            ns.iter().any(|p| names.in_protected_namespace(k, p)),
            ctx.authorized.contains(&k),
        )
        .map_err(|_| dn(E_UNPIN, format!("unpinned `{}`", names.display(k))))?;
    }
    Ok(ctx)
}
fn ensure_art_def(b: &Bnd) -> RRes<()> {
    let ok = b.expected_defs.iter().any(|d| {
        matches!(
            d.expected,
            Val::ByteListMatchingBlake3 {
                is_chunked_list: _,
                expected_blake3,
                expected_len: _,
            } if expected_blake3 == b.artifact_blake3
        )
    });
    validate_artifact_byte_binding(ok)
        .map(|_| ())
        .map_err(|_| dn("E_OPTB_MISSING_ARTIFACT_BYTE_DEF", "missing artifact def"))
}
pub(super) enum Statement<'a> {
    External(&'a Bnd, &'a Ast),
    Consumer(&'a super::option_b_stmt_builder::ConsumerBuiltObligation),
}
pub(super) fn audit_parsed_dag(
    dag: &Dag,
    sealed: &Sef,
    stmt: Statement<'_>,
    pb: &Pbc,
) -> RRes<Voe> {
    let (binding, prop, auth, depth) = match stmt {
        Statement::External(b, p) => (b, p, Sa::LegacyCallerSupplied, Vd::StatementChecked),
        Statement::Consumer(b) => (
            b.binding(),
            b.expected_theorem_ast(),
            b.authority(),
            b.depth(),
        ),
    };
    ensure_art_def(binding)?;
    let Bnd {
        spec_id: si,
        contract_id: ci,
        abi_id: ai,
        candidate_ssa_blake3: cs,
        artifact_blake3: ar,
        theorem_name: ref thm_n,
        expected_defs: ref defs,
    } = *binding;
    let (
        fv,
        ExportDeclDigestCtx {
            visiting: _,
            decl_memo: _,
            authorized: base,
        },
    ) = (
        op(dag.format_version(), E_EXP, "no version")?.into(),
        verify_dag_pins(dag, pb)?,
    );
    let (names, decls, nb) = (dag.names(), dag.decls(), |eid| nb_refs(dag, eid, &base));
    let (axioms, (_, thm)) = (
        RELEASE_PERMITTED_AXIOMS
            .iter()
            .filter(|a| {
                names
                    .lookup_dotted(a)
                    .is_some_and(|id| dag.axioms().contains(&id))
            })
            .map(|a| (*a).into())
            .collect(),
        req_decl(dag, thm_n, Dk::Thm)?,
    );
    let (cons, exact) = (auth == Sa::ConsumerGenerated, |id, ast: &Ast| {
        me(dag.verify_exact_ast_public(id, ast, E_PROP))
    });
    if let Err(err) = exact(thm.type_expr, prop) {
        return Err(if cons {
            dn(E_OPTB_TARGET_THEOREM_AST_MISMATCH, err.message)
        } else {
            err
        });
    }
    let thm_b3 = me(dag.expr_merkle_digest(thm.type_expr))?;
    let chk_pre = |roots: &[u64], lbl: &str| -> RRes<()> {
        let (mut vis, mut q) = (BTreeSet::new(), roots.to_vec());
        while let Some(eid) = q.pop() {
            for dep in edeps(dag, eid)?
                .into_iter()
                .filter(|d| !base.contains(d) && decls.contains_key(d))
            {
                ensure_dn!(
                    !in_prelude(dag, dep),
                    E_UNPIN,
                    "prelude `{}` in `{lbl}`",
                    names.display(dep)
                );
                for nm in
                    once(dep).chain(dag.inductive_siblings(dep).into_iter().flatten().copied())
                {
                    if vis.insert(nm) {
                        if let Some(d) = decls.get(&nm) {
                            q.push(d.type_expr);
                            q.extend(d.value_expr);
                        }
                    }
                }
            }
        }
        Ok(())
    };
    chk_pre(&[thm.type_expr], thm_n)?;
    for (idn, hash) in [
        (OPTB_BINDING_DEF_SPEC_ID, &si),
        (OPTB_BINDING_DEF_CONTRACT_ID, &ci),
        (OPTB_BINDING_DEF_ABI_ID, &ai),
        (OPTB_BINDING_DEF_CANDIDATE_SSA, &cs),
        (OPTB_BINDING_DEF_ARTIFACT, &ar),
    ] {
        let (_, _, vid) = req_def(dag, idn)?;
        ensure_dn!(
            matches!(
                dag.get_expr(me(dag.strip_mdata_id(vid))?),
                Some(ExportExpr::Lit(ExportLit::StrVal(a))) if *a == hex32(hash)
            ),
            E_BIND,
            "`{idn}`"
        );
    }
    let (mut vb, mut evals, mut sdefs, mut sthms) =
        (BTreeSet::new(), Vec::new(), Vec::new(), Vec::new());
    let (e_edv, e_sd, list) = (
        E_OPTB_EXPECTED_DEF_VALUE_MISMATCH,
        E_OPTB_SPEC_BINDING_DISCONNECTED,
        |x| Ast::app(Ast::Const("List".into()), x),
    );
    for Def { name, expected } in defs {
        let nm = name.as_str();
        match expected {
            Val::ExactDefValueAst(ast) => {
                let (k, d, vid) = req_def(dag, nm)?;
                exact(vid, ast).map_err(|e| dn(e_edv, format!("`{nm}`: {}", e.message)))?;
                chk_pre(&[d.type_expr, vid], nm)?;
                vb.insert(k);
                evals.push((nm, vid));
            }
            Val::ByteListMatchingBlake3 {
                is_chunked_list: ch,
                expected_blake3: eb3,
                expected_len: elen,
            } => {
                let (k, d, vid) = req_def(dag, nm)?;
                let lu8 = list(Ast::Const("UInt8".into()));
                exact(d.type_expr, &if *ch { list(lu8) } else { lu8 })?;
                for sym in ["List", "UInt8"] {
                    ensure_dn!(
                        names.lookup_dotted(sym).is_some_and(|s| base.contains(&s)),
                        E_UNPIN,
                        "{sym}"
                    );
                }
                chk_pre(&[d.type_expr, vid], nm)?;
                use ByteListLayout as Bl;
                let dec = me(dag.decode_bytes_expr_public(
                    vid,
                    if *ch { Bl::ChunkedListU8 } else { Bl::FlatU8 },
                    &base,
                ))?;
                ensure_dn!(
                    dec.len() == *elen && *blake3::hash(&dec).as_bytes() == *eb3,
                    E_BIND,
                    "`{nm}`"
                );
                vb.insert(k);
            }
            Val::CompanionTheoremAst(ast) => {
                let (k, ct) = req_decl(dag, nm, Dk::Thm)?;
                exact(ct.type_expr, ast)?;
                chk_pre(&[ct.type_expr], nm)?;
                vb.insert(k);
                evals.push((nm, ct.type_expr));
                vb.extend(companion_bound(ast, prop, dag, &base));
            }
            Val::BehavioralSpecAstDigest {
                expected_ast_blake3: eb3,
            } => {
                let k = op(names.lookup_dotted(nm), E_BIND, nm)?;
                let chk_d = |eid| {
                    ensure_dn!(me(dag.expr_merkle_digest(eid))? == *eb3, e_edv, "`{nm}`");
                    Ok(())
                };
                match dag.get_decl(k).map(|d| d.kind) {
                    Some(Dk::Def) => {
                        let (_, d, vid) = req_def(dag, nm)?;
                        ensure_dn!(
                            !cons || (nb(d.type_expr)?.is_empty() && nb(vid)?.is_empty()),
                            E_BIND,
                            "`{nm}` deps"
                        );
                        chk_pre(&[d.type_expr, vid], nm)?;
                        chk_d(vid)?;
                        vb.insert(k);
                        evals.extend([(nm, vid), (nm, d.type_expr)]);
                        sdefs.push((nm, k));
                    }
                    Some(Dk::Thm) if !cons => {
                        let (_, ct) = req_decl(dag, nm, Dk::Thm)?;
                        chk_pre(&[ct.type_expr], nm)?;
                        chk_d(ct.type_expr)?;
                        sthms.push((nm, ct.type_expr));
                    }
                    _ => return Err(dn(E_BIND, nm)),
                }
            }
        }
    }
    let t_nb = nb(thm.type_expr)?;
    let chk_b = |refs: &BTreeSet<u32>, own: &str| -> RRes<()> {
        for &d in refs {
            ensure_dn!(
                vb.contains(&d),
                E_OPTB_UNBOUND_NONBASE_CONST,
                "{own} -> `{}`",
                names.display(d)
            );
        }
        Ok(())
    };
    chk_b(&t_nb, thm_n)?;
    for (n, vid) in evals {
        chk_b(&nb(vid)?, n)?;
    }
    for (sn, sk) in sdefs {
        ensure_dn!(t_nb.contains(&sk), e_sd, "{sn}");
    }
    for (sn, stid) in sthms {
        let refs = nb(stid)?;
        chk_b(&refs, sn)?;
        ensure_dn!(refs.iter().any(|d| t_nb.contains(d)), e_sd, "{sn}");
    }
    Ok(Voe {
        sealed: sealed.clone(),
        base_closure_blake3: pb.closure_blake3(),
        target_theorem_ast_blake3: thm_b3,
        dag_decl_count: decls.len(),
        dag_top_level_decl_count: dag.top_level_decl_count(),
        format_version: fv,
        axioms,
        verification_depth: depth,
        statement_authority: auth,
        binding: binding.clone(),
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
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::{option_b_sandbox::{OptionBReplayVerdict, OptionBStatementAuthority, OptionBTargetBinding}, VerificationDepth}; fn forge(binding: OptionBTargetBinding) -> OptionBReplayVerdict { OptionBReplayVerdict { export_blake3: [0u8; 32], nanoda_declarations_checked: 1, nanoda_stack_size_bytes: 8_388_608, con_ron_declarations_checked: 1, leanchecker_paranoid_passed: true, trust_model: \"\", axioms: Vec::new(), binding, verification_depth: VerificationDepth::SpecVerified, statement_authority: OptionBStatementAuthority::ConsumerGenerated } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBReplayVerdict {
    export_blake3: [u8; 32],
    nanoda_declarations_checked: usize,
    nanoda_stack_size_bytes: u64,
    con_ron_declarations_checked: usize,
    leanchecker_paranoid_passed: bool,
    trust_model: &'static str,
    axioms: Vec<String>,
    binding: OptionBTargetBinding,
    verification_depth: VerificationDepth,
    statement_authority: OptionBStatementAuthority,
}
impl Ver {
    getters!(
        copy export_blake3: [u8; 32];
        copy nanoda_declarations_checked: usize;
        copy nanoda_stack_size_bytes: u64;
        copy con_ron_declarations_checked: usize;
        copy leanchecker_paranoid_passed: bool;
        copy trust_model: &'static str;
        slice axioms: String;
        ref binding: Bnd;
        copy verification_depth: Vd;
        copy statement_authority: Sa;
    );
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConRonJobs(u8);
impl ConRonJobs {
    pub const MIN: u8 = CON_RON_JOBS_MIN;
    pub const MAX: u8 = CON_RON_JOBS_MAX;
    pub const fn get(self) -> u8 {
        self.0
    }
    pub fn new(jobs: u8) -> RRes<Self> {
        Ok(Self(
            verify_con_ron_jobs(jobs)
                .map_err(|_| dn(E_POL, format!("jobs 1..=8, got {jobs}")))?
                .jobs(),
        ))
    }
    pub fn auto_safe() -> Self {
        let (lo, hi) = (Self::MIN, Self::MAX);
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
                ((v >> 30).saturating_sub(2)).clamp(1, u64::from(hi)) as u8
            });
        Self(cpus.min(cap).clamp(lo, hi))
    }
}
pub fn run_pinned_con_ron_ndjson_bytes(
    raw: &[u8],
    expected: usize,
    bin: &Path,
    timeout_ms: u64,
    lbl: &str,
) -> RRes<(usize, String)> {
    const E_CR: &str = "E_CON_RON_BACKSTOP_REJECTED";
    const E_UK: &str = "E_WITNESS_UNPINNED_KERNEL";
    let (sha, lim) = (PINNED_CON_RON_435_SHA256, MAX_RELEASE_DIAG_OUTPUT_BYTES);
    let anch = er(
        verify_nix_store_anchored_path(bin, PINNED_LEAN_435_STORE_PREFIX, "con-ron"),
        E_UK,
        "con-ron",
    )?;
    ensure_dn!(
        er(fs::metadata(&anch), E_UK, "stat")?.is_file()
            && er(hash_file_sha256_hex(&anch), E_UK, "sha256")? == sha,
        E_UK,
        "con-ron pin"
    );
    let eph = Eph::create("con-ron")?;
    let exp = eph.path().join("export.ndjson");
    er(fs::write(&exp, raw), E_CR, lbl)?;
    set_mode_optb(&exp, 0o400)?;
    let mut cmd = Command::new(&anch);
    cmd.args(["--verified", "--jobs=1"]).arg(&exp).env_clear();
    let checked = classify_con_ron_outcome(
        &run_pinned_cmd_bounded(cmd, timeout_ms.max(1_000), "con-ron", lim, lim)?,
        lbl,
    )
    .map_err(|e| dn(E_CR, e.message))?;
    ensure_dn!(checked == expected, E_CR, "{checked} != {expected}");
    Ok((checked, sha.into()))
}
pub(super) fn replay_sealed_export_triple_kernel_raw(
    sealed: &Sef,
    label: &str,
    exp_dag: usize,
    exp_top: usize,
    tc: &Ptc,
    timeout_ms: u64,
    jobs: ConRonJobs,
) -> RRes<(usize, usize)> {
    const E_NAN: &str = "E_OPTB_NANODA_FAILED";
    const E_RIO: &str = "E_OPTB_REPLAY_IO";
    let (eph, ep) = (
        Eph::create("replay")?,
        sealed.path_verified()?.to_path_buf(),
    );
    let cfg = eph.path().join("nanoda_8mb.json");
    write_nanoda_8mb_config(&cfg, &ep, E_RIO)?;
    let (ja, pv) = (format!("--jobs={}", jobs.get()), || sealed.path_verified());
    let chk = |g: usize, e: usize, c: &'static str| {
        ensure_dn!(g == e, c, "{g} != {e}");
        Ok(g)
    };
    let run = |sub, bin: &Path, args: &[&str], p: &Path| {
        let mut c = Command::new(bin);
        c.args(args).arg(p);
        run_scrubbed_tool(eph.path(), sub, c, tc, &[], timeout_ms, sub)
    };
    let ok_o = |o: &SubprocessOutcome| o.success && o.exit_code == Some(0);
    let [nc, cc, _] = thread::scope(|s| -> RRes<[usize; 3]> {
        let nh = s.spawn(|| -> RRes<usize> {
            pv()?;
            let o = run("nanoda", tc.nanoda_bin(), &[], &cfg)?;
            ensure_dn!(ok_o(&o), E_NAN, "`{label}`: {}\n{}", o.stdout, o.stderr);
            chk(
                op(parse_nanoda_checked_count(&o.stdout), E_NAN, "sentinel")?,
                exp_dag,
                E_NAN,
            )
        });
        let ch = s.spawn(|| -> RRes<usize> {
            chk(
                classify_con_ron_outcome(
                    &run("con_ron", tc.con_ron_bin(), &["--verified", &ja], pv()?)?,
                    label,
                )?,
                exp_top,
                "E_OPTB_CON_RON_FAILED",
            )
        });
        let ph = s.spawn(|| -> RRes<usize> {
            let o = run(
                "paranoid",
                tc.leanchecker_paranoid_bin(),
                &["--fresh", "--from-export", "--verbose"],
                pv()?,
            )?;
            let comb = format!("{}\n{}", o.stdout, o.stderr).to_ascii_lowercase();
            ensure_dn!(
                ok_o(&o)
                    && o.stdout
                        .lines()
                        .any(|l| l.trim() == "Lean default kernel accepts the solution")
                    && !"rejects the solution|(kernel)|unknown constant|uncaught exception|error:"
                        .split('|')
                        .any(|b| comb.contains(b)),
                "E_OPTB_PARANOID_FAILED",
                "`{label}`"
            );
            Ok(0)
        });
        let j = |h: thread::ScopedJoinHandle<'_, RRes<usize>>, t| {
            h.join().unwrap_or_else(|_| Err(dn(E_RIO, t)))
        };
        Ok([j(nh, "nanoda")?, j(ch, "con-ron")?, j(ph, "paranoid")?])
    })?;
    validate_triple_kernel_quorum(&TripleKernelQuorumInput {
        nanoda_passed: true,
        nanoda_stack_bytes: RELEASE_NANODA_STACK_BYTES,
        nanoda_decls_checked: nc,
        expected_dag_decls: exp_dag,
        con_ron_passed: true,
        con_ron_verified_mode: true,
        con_ron_decls_checked: cc,
        expected_top_level_decls: exp_top,
        paranoid_passed: true,
        paranoid_fresh_sentinel: true,
    })
    .map_err(|e| dn("E_RELEASE_OPTB_REPLAY_INCOMPLETE", format!("{e:?}")))?;
    pv()?;
    Ok((nc, cc))
}
pub fn replay_option_b_export_triple_kernel_with_jobs(
    v: &Voe,
    tc: &Ptc,
    timeout_ms: u64,
    jobs: ConRonJobs,
) -> RRes<Ver> {
    let (nc, cc) = replay_sealed_export_triple_kernel_raw(
        v.sealed_export(),
        &v.binding().theorem_name,
        v.dag_decl_count(),
        v.dag_top_level_decl_count(),
        tc,
        timeout_ms,
        jobs,
    )?;
    Ok(Ver {
        export_blake3: v.export_blake3(),
        nanoda_declarations_checked: nc,
        nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
        con_ron_declarations_checked: cc,
        leanchecker_paranoid_passed: true,
        trust_model: RELEASE_TRUST_MODEL,
        axioms: v.axioms().to_vec(),
        binding: v.binding().clone(),
        verification_depth: v.verification_depth(),
        statement_authority: v.statement_authority(),
    })
}
pub fn replay_option_b_export_triple_kernel(v: &Voe, tc: &Ptc, timeout_ms: u64) -> RRes<Ver> {
    replay_option_b_export_triple_kernel_with_jobs(v, tc, timeout_ms, ConRonJobs::auto_safe())
}
