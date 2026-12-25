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
        option_b_custody_core::{verify_con_ron_jobs, CON_RON_JOBS_MAX, CON_RON_JOBS_MIN},
        release_checker_core::{validate_triple_kernel_quorum, TripleKernelQuorumInput},
        seccomp_cbpf_core::build_sandbox_denylist_seccomp_cbpf_bytes,
    },
};
use noble_verify_core::option_b_dag::*;
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, MetadataExt as _};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{BufRead as _, BufReader, BufWriter, Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::Arc,
    thread,
};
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
fn setup_err(msg: impl Into<String>) -> ReleaseDenial {
    dn("E_OPTB_SANDBOX_SETUP_FAILED", msg)
}
fn map_setup<T, E: std::fmt::Display>(r: Result<T, E>, w: &str) -> RRes<T> {
    r.map_err(|e| setup_err(format!("{w}: {e}")))
}
pub(super) fn set_mode_optb(p: &Path, m: u32) -> RRes<()> {
    set_mode_checked(p, m).map_err(|e| setup_err(e.message))
}
#[derive(Debug)]
pub(super) struct EphemeralPrivateDir {
    path: PathBuf,
}
impl Drop for EphemeralPrivateDir {
    fn drop(&mut self) {
        safe_remove_private_tree(&self.path);
    }
}
impl EphemeralPrivateDir {
    pub(super) fn create(p: &str) -> RRes<Self> {
        Self::create_in(Path::new("/tmp"), p)
    }
    pub(super) fn create_in(root: &Path, p: &str) -> RRes<Self> {
        let d = create_unique_private_sandbox_root(root, &format!(".noble-optb-{p}"))
            .map_err(|e| setup_err(e.message))?;
        fs::canonicalize(&d).map(|path| Self { path }).map_err(|e| {
            safe_remove_private_tree(&d);
            setup_err(format!("canonicalize: {e}"))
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
            continue;
        }
        let Ok(m) = fs::symlink_metadata(&p) else {
            continue;
        };
        if m.file_type().is_symlink() || !m.file_type().is_dir() {
            let _ = fs::remove_file(&p);
            continue;
        }
        let _ = set_mode_checked(&p, 0o700);
        st.push((p.clone(), d, true));
        if d < 256 {
            if let Ok(es) = fs::read_dir(&p) {
                st.extend(es.flatten().map(|e| (e.path(), d + 1, false)));
            }
        }
    }
}
pub(super) fn create_private_subdir(parent: &Path, name: &str, mode: u32) -> RRes<PathBuf> {
    let (dir, mut b) = (parent.join(name), fs::DirBuilder::new());
    #[cfg(unix)]
    b.mode(mode);
    map_setup(b.create(&dir), "mkdir")?;
    Ok(dir)
}
fn validate_safe_lean_ident(n: &str, lbl: &str) -> RRes<()> {
    ensure_dn!(
        !n.is_empty()
            && n.bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.'))
            && !n.starts_with('.')
            && !n.ends_with('.')
            && !n.contains(".."),
        E_ID,
        "invalid Lean {lbl} `{n}`"
    );
    Ok(())
}
fn canonicalize_preserving_multicall_name(path: &Path) -> RRes<PathBuf> {
    let mut cur = path.to_path_buf();
    for _ in 0..16 {
        if !map_setup(fs::symlink_metadata(&cur), "lstat")?
            .file_type()
            .is_symlink()
        {
            break;
        }
        let t = map_setup(fs::read_link(&cur), "readlink")?;
        let next = if t.is_absolute() {
            t
        } else {
            cur.parent().unwrap_or(Path::new("/")).join(t)
        };
        if matches!(
            next.file_name().and_then(|n| n.to_str()),
            Some("coreutils" | "busybox")
        ) {
            return Ok(map_setup(
                fs::canonicalize(cur.parent().ok_or_else(|| setup_err("no parent"))?),
                "canon",
            )?
            .join(cur.file_name().ok_or_else(|| setup_err("no name"))?));
        }
        cur = next;
    }
    map_setup(fs::canonicalize(&cur), "canon")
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
impl OptionBSandboxPolicy {
    pub fn default_hardened() -> RRes<Self> {
        let sw = |b| {
            map_setup(
                fs::canonicalize(Path::new("/run/current-system/sw/bin").join(b)),
                b,
            )
        };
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
            cat_bin: canonicalize_preserving_multicall_name(Path::new(
                "/run/current-system/sw/bin/cat",
            ))?,
        })
    }
    fn validate_limits(self) -> RRes<Self> {
        verify_sandbox_resource_limits(
            self.cpu_seconds_cap,
            self.address_space_bytes_cap,
            self.nproc_cap,
            self.work_tmpfs_bytes_cap,
            self.out_tmpfs_bytes_cap,
            self.wall_timeout_ms,
            self.max_export_bytes,
        )
        .map_err(|c| dn(E_POL, format!("limits rejected ({c})")))?;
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
        o.validate_limits()
    }
    pub fn with_hardened_limits(&self, nproc: u64, work: u64, out: u64) -> RRes<Self> {
        let mut o = self.clone();
        (o.nproc_cap, o.work_tmpfs_bytes_cap, o.out_tmpfs_bytes_cap) = (nproc, work, out);
        o.validate_limits()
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
impl PreflightReport {
    getters!(copy checked_bytes: usize; copy line_count: usize; str preflight_blake3_hex => preflight_blake3: &str;);
    pub const fn preflight_blake3(&self) -> &[u8; 32] {
        &self.preflight_blake3_bytes
    }
}
struct LeanScan<'a> {
    src: &'a str,
    b: &'a [u8],
    pos: usize,
    line: usize,
    col: usize,
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum StmtCtx {
    None,
    SetOpt(usize, usize),
    Import,
    Open(bool),
}
impl<'a> LeanScan<'a> {
    fn peek(&self, o: usize) -> Option<u8> {
        self.b.get(self.pos + o).copied()
    }
    fn bump(&mut self) -> Option<char> {
        let c = self.src[self.pos..].chars().next()?;
        self.pos += c.len_utf8();
        if c == '\n' {
            (self.line, self.col) = (self.line + 1, 1);
        } else {
            self.col += 1;
        }
        Some(c)
    }
    fn bump_n(&mut self, n: usize) {
        for _ in 0..n {
            self.bump();
        }
    }
    fn rej(t: &str, l: usize, c: usize, w: &str) -> ReleaseDenial {
        dn(
            E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX,
            format!("`{t}` at line {l}, column {c} ({w})"),
        )
    }
    fn id_ch(&self, i: usize, st: bool) -> bool {
        let Some(&b) = self.b.get(i) else {
            return false;
        };
        if b < 0x80 {
            if st {
                b.is_ascii_alphabetic() || b == b'_'
            } else {
                b.is_ascii_alphanumeric()
                    || matches!(b, b'_' | b'\'' | b'?')
                    || (b == b'!' && self.b.get(i + 1) != Some(&b'"'))
            }
        } else {
            self.src[i..].chars().next().is_some_and(|c| {
                if st {
                    c == '«' || c.is_alphabetic()
                } else {
                    c.is_alphanumeric() && !matches!(c, '«' | '»')
                }
            })
        }
    }
    fn skip_block(&mut self) -> RRes<()> {
        let (sl, sc, mut d) = (self.line, self.col, 1usize);
        self.bump_n(2);
        while self.pos < self.b.len() && d > 0 {
            let (n, dd) = match (self.peek(0), self.peek(1)) {
                (Some(b'/'), Some(b'-')) => (2, 1isize),
                (Some(b'-'), Some(b'/')) => (2, -1),
                _ => (1, 0),
            };
            self.bump_n(n);
            d = d.wrapping_add_signed(dd);
        }
        (d == 0)
            .then_some(())
            .ok_or_else(|| Self::rej("/-", sl, sc, "unterminated block comment"))
    }
    fn scan_str(&mut self, interp: bool) -> RRes<bool> {
        let (sl, sc) = (self.line, self.col);
        while let Some(c) = self.bump() {
            if c == '"' {
                return Ok(false);
            }
            if interp && c == '{' {
                return Ok(true);
            }
            ensure_err!(
                c != '\\' || self.bump().is_some(),
                Self::rej("\"", sl, sc, "unterminated escape")
            );
        }
        Err(Self::rej("\"", sl, sc, "unterminated string"))
    }
    fn try_raw_str(&mut self) -> RRes<bool> {
        let mut off = 1;
        while self.peek(off) == Some(b'#') {
            off += 1;
        }
        if self.peek(off) != Some(b'"') {
            return Ok(false);
        }
        let (h, sl, sc) = (off - 1, self.line, self.col);
        self.bump_n(off + 1);
        while let Some(c) = self.bump() {
            if c == '"' && (0..h).all(|k| self.peek(k) == Some(b'#')) {
                self.bump_n(h);
                return Ok(true);
            }
        }
        Err(Self::rej("r\"", sl, sc, "unterminated raw string"))
    }
    fn try_char_lit(&mut self) -> bool {
        let mut cs = self.src[self.pos + 1..].chars();
        let n = match cs.next() {
            Some('\\') => {
                let cap = match cs.next() {
                    Some('x') => 2,
                    Some('u') => 4,
                    Some(_) => 0,
                    None => return false,
                };
                let mut k = 0;
                while k < cap && cs.clone().next().is_some_and(|c| c.is_ascii_hexdigit()) {
                    cs.next();
                    k += 1;
                }
                if cs.next() != Some('\'') {
                    return false;
                }
                4 + k
            }
            Some(f) if !matches!(f, '\n' | '\'') && cs.next() == Some('\'') => 3,
            _ => return false,
        };
        self.bump_n(n);
        true
    }
    fn read_seg(&mut self) -> RRes<&'a str> {
        if self.src[self.pos..].starts_with('«') {
            let (sl, sc) = (self.line, self.col);
            self.bump();
            let s = self.pos;
            let rel = self.src[s..]
                .find('»')
                .ok_or_else(|| Self::rej("«", sl, sc, "unterminated guillemet"))?;
            while self.pos < s + rel {
                self.bump();
            }
            self.bump();
            return Ok(&self.src[s..s + rel]);
        }
        let s = self.pos;
        self.bump();
        while self.id_ch(self.pos, false) {
            self.bump();
        }
        Ok(&self.src[s..self.pos])
    }
}
pub fn preflight_check_option_b_lean_source(
    source: &str,
) -> Result<PreflightReport, OptionBSandboxError> {
    let mut sc = LeanScan {
        src: source,
        b: source.as_bytes(),
        pos: 0,
        line: 1,
        col: 1,
    };
    let (mut exp_attr, mut attr_d, mut ctx, mut ib, mut segs) = (
        false,
        0usize,
        StmtCtx::None,
        Vec::<usize>::with_capacity(16),
        Vec::<&str>::with_capacity(4),
    );
    while sc.pos < sc.b.len() {
        let ch = sc.b[sc.pos];
        if ch.is_ascii_whitespace() {
            sc.bump();
            continue;
        }
        if ch == b'-' && sc.peek(1) == Some(b'-') {
            while sc.pos < sc.b.len() && sc.b[sc.pos] != b'\n' {
                sc.bump();
            }
            continue;
        }
        if ch == b'/' && sc.peek(1) == Some(b'-') {
            sc.skip_block()?;
            continue;
        }
        if (ch == b'r' && sc.try_raw_str()?)
            || (ch == b'\'' && sc.try_char_lit())
            || (ch == b'"' && {
                sc.bump();
                sc.scan_str(false)?;
                true
            })
        {
            (exp_attr, ctx) = (false, StmtCtx::None);
            continue;
        }
        if matches!(ch, b'#' | b'+') {
            let (sl, cc) = (sc.line, sc.col);
            sc.bump();
            (exp_attr, ctx) = (false, StmtCtx::None);
            if sc.id_ch(sc.pos, true) {
                let saved = (sc.pos, sc.line, sc.col);
                let seg = sc.read_seg()?;
                ensure_err!(
                    !(ch == b'#' && matches!(seg, "eval" | "check_failure")),
                    LeanScan::rej(&format!("#{seg}"), sl, cc, "meta/IO")
                );
                if ch == b'+' {
                    ensure_err!(
                        seg != "native",
                        LeanScan::rej("+native", sl, cc, "native_decide")
                    );
                    (sc.pos, sc.line, sc.col) = saved;
                }
            }
            continue;
        }
        if matches!(ch, b'@' | b'[' | b']' | b'{' | b'}') {
            sc.bump();
            ctx = StmtCtx::None;
            let was = std::mem::replace(&mut exp_attr, ch == b'@');
            match ch {
                b'[' => {
                    attr_d = if was {
                        1
                    } else if attr_d > 0 {
                        attr_d + 1
                    } else {
                        0
                    }
                }
                b']' => attr_d = attr_d.saturating_sub(1),
                b'{' => {
                    if let Some(top) = ib.last_mut() {
                        *top += 1;
                    }
                }
                b'}' => match ib.last_mut() {
                    Some(top) if *top == 0 => {
                        ib.pop();
                        if sc.scan_str(true)? {
                            ib.push(0);
                        }
                    }
                    Some(top) => *top -= 1,
                    None => {}
                },
                _ => {}
            }
            continue;
        }
        if sc.id_ch(sc.pos, true) {
            let (tl, tc) = (sc.line, sc.col);
            segs.clear();
            segs.push(sc.read_seg()?);
            while sc.peek(0) == Some(b'.') && sc.id_ch(sc.pos + 1, true) {
                sc.bump();
                segs.push(sc.read_seg()?);
            }
            let tdot = sc.peek(0) == Some(b'.');
            let rskip = segs.iter().take_while(|&&s| s == "_root_").count();
            let norm = &segs[rskip..];
            let full = |fb: &str| {
                if rskip > 0 || norm.len() > 1 {
                    segs.join(".")
                } else {
                    fb.into()
                }
            };
            match ctx {
                StmtCtx::SetOpt(ol, oc) => {
                    ctx = StmtCtx::None;
                    ensure_err!(
                        norm.first() != Some(&"debug"),
                        LeanScan::rej(&format!("set_option {}", segs.join(".")), ol, oc, "debug")
                    );
                }
                StmtCtx::Open(_) if norm.len() == 1 && has_word(KW_OPEN_END, norm[0]) => {
                    ctx = StmtCtx::None;
                }
                StmtCtx::Import | StmtCtx::Open(_) => {
                    let chk = match ctx {
                        StmtCtx::Import
                            if !(norm.len() == 1
                                && matches!(norm[0], "public" | "private" | "all" | "meta")) =>
                        {
                            ctx = StmtCtx::None;
                            true
                        }
                        StmtCtx::Open(first) if !(first && norm == ["scoped"]) => {
                            ctx = StmtCtx::Open(false);
                            true
                        }
                        _ => false,
                    };
                    ensure_err!(
                        !(chk
                            && (matches!(norm.first(), Some(&"Lean" | &"IO"))
                                || norm.starts_with(&["System", "IO"]))),
                        LeanScan::rej(&segs.join("."), tl, tc, "forbidden ns")
                    );
                }
                _ => {}
            }
            if let Some(&last) = norm.last() {
                ensure_err!(
                    !((attr_d > 0 && has_word(KW_ATTR_FORBID, last))
                        || has_word(KW_ANY_FORBID, last)),
                    LeanScan::rej(&full(last), tl, tc, "forbidden")
                );
            }
            if norm.len() == 1 {
                let w = norm[0];
                ensure_err!(
                    !((w == "IO" && (tdot || rskip > 0)) || has_word(KW_SOLO_FORBID, w)),
                    LeanScan::rej(
                        &full(if w == "IO" { "IO." } else { w }),
                        tl,
                        tc,
                        "forbidden"
                    )
                );
                exp_attr = rskip == 0 && w == "attribute";
                if rskip == 0 {
                    ctx = match w {
                        "set_option" => StmtCtx::SetOpt(tl, tc),
                        "import" => StmtCtx::Import,
                        "open" => StmtCtx::Open(true),
                        _ => ctx,
                    };
                }
            } else {
                exp_attr = false;
                ensure_err!(
                    !(norm.len() >= 2
                        && (norm[0] == "IO"
                            || norm.starts_with(&["System", "IO"])
                            || (norm[0] == "Lean" && matches!(norm[1], "Meta" | "Elab" | "Core")))),
                    LeanScan::rej(&segs.join("."), tl, tc, "IO/Lean escape")
                );
            }
            if sc.peek(0) == Some(b'!') && sc.peek(1) == Some(b'"') {
                sc.bump_n(2);
                if sc.scan_str(true)? {
                    ib.push(0);
                }
            }
            continue;
        }
        let c = sc.bump();
        exp_attr = false;
        if !(matches!(c, Some('(' | ')' | ',' | '→' | '-' | '>'))
            && matches!(ctx, StmtCtx::Open(_)))
        {
            ctx = StmtCtx::None;
        }
    }
    ensure_err!(
        ib.is_empty(),
        LeanScan::rej("s!\"", sc.line, sc.col, "unterminated interp")
    );
    let mut h = crate::HashBuf::new(OPTB_PREFLIGHT_DIGEST_DOMAIN);
    h.lstr(source);
    let digest = h.bytes();
    Ok(PreflightReport {
        checked_bytes: source.len(),
        line_count: source.lines().count(),
        preflight_blake3: hex32(&digest),
        preflight_blake3_bytes: digest,
    })
}
struct TeeHash<W> {
    w: W,
    h: blake3::Hasher,
    n: u64,
    max: u64,
    over: bool,
}
impl<W: Write> Write for TeeHash<W> {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.n = self.n.saturating_add(buf.len() as u64);
        if self.n > self.max {
            self.over = true;
            return Err(std::io::Error::other("quota"));
        }
        self.h.update(buf);
        self.w.write_all(buf)?;
        Ok(buf.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        self.w.flush()
    }
}
#[derive(Clone, Debug)]
pub struct SealedExportFile {
    _dir: Arc<EphemeralPrivateDir>,
    path: PathBuf,
    export_blake3: [u8; 32],
    byte_len: u64,
    #[cfg(unix)]
    dev: u64,
    #[cfg(unix)]
    ino: u64,
}
impl PartialEq for SealedExportFile {
    fn eq(&self, o: &Self) -> bool {
        self.export_blake3 == o.export_blake3 && self.byte_len == o.byte_len
    }
}
impl Eq for SealedExportFile {}
impl SealedExportFile {
    fn audit_meta(p: &Path, len: u64, strict_unix: Option<(u64, u64)>) -> RRes<fs::Metadata> {
        let m = fs::symlink_metadata(p).map_err(|e| dn(E_SEAL, format!("lstat: {e}")))?;
        let mut ok = !m.file_type().is_symlink() && m.file_type().is_file() && m.len() == len;
        #[cfg(unix)]
        if let Some((dev, ino)) = strict_unix {
            ok = ok && m.dev() == dev && m.ino() == ino && (m.mode() & 0o777) == 0o400;
        }
        #[cfg(not(unix))]
        let _ = strict_unix;
        ok.then_some(m)
            .ok_or_else(|| dn(E_SEAL, "sealed audit failed"))
    }
    pub fn path_verified(&self) -> RRes<&Path> {
        #[cfg(unix)]
        let s = Some((self.dev, self.ino));
        #[cfg(not(unix))]
        let s = None;
        let _ = Self::audit_meta(&self.path, self.byte_len, s)?;
        Ok(&self.path)
    }
    pub fn open_verified(&self) -> RRes<fs::File> {
        fs::File::open(self.path_verified()?).map_err(|e| dn(E_SEAL, format!("open: {e}")))
    }
    getters!(copy export_blake3: [u8; 32]; copy byte_len: u64;);
    pub(super) fn from_reader<R: Read>(mut reader: R, max_bytes: usize) -> RRes<Self> {
        let dir = EphemeralPrivateDir::create("sealed-export")?;
        let path = dir.path().join("export.ndjson");
        let f = map_setup(
            fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&path),
            "create sealed",
        )?;
        let mut tee = TeeHash {
            w: BufWriter::with_capacity(64 << 10, f),
            h: blake3::Hasher::new(),
            n: 0,
            max: max_bytes as u64,
            over: false,
        };
        if let Err(e) = std::io::copy(&mut reader, &mut tee) {
            return Err(if tee.over {
                dn(E_QUOTA, format!("export > {max_bytes} B"))
            } else {
                dn(E_ESC, format!("stream export: {e}"))
            });
        }
        map_setup(tee.flush(), "flush")?;
        let (byte_len, export_blake3) = (tee.n, *tee.h.finalize().as_bytes());
        drop(tee);
        ensure_dn!(byte_len != 0, E_EXP, "empty NDJSON");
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
        pub fn sealed_export(&self) -> &SealedExportFile {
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
    sealed: SealedExportFile,
    elapsed_ms: u64,
    preflight: PreflightReport,
}
impl SealedSandboxExport {
    sealed_export_delegates!(byte_len);
    getters!(copy elapsed_ms: u64; ref preflight: PreflightReport;);
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SandboxExportBytes {
    raw_ndjson: Vec<u8>,
    export_blake3: [u8; 32],
    elapsed_ms: u64,
    preflight: PreflightReport,
}
impl SandboxExportBytes {
    getters!(slice raw_ndjson: u8; copy export_blake3: [u8; 32]; copy elapsed_ms: u64; ref preflight: PreflightReport;);
}
fn audit_single_regular_file_dir(
    dir: &Path,
    expected: &str,
    max_bytes: u64,
    size_err: &'static str,
    lbl: &str,
) -> RRes<PathBuf> {
    let mut found = None;
    for er in fs::read_dir(dir).map_err(|e| dn(E_CROSS, format!("read {lbl}: {e}")))? {
        ensure_dn!(found.is_none(), E_CROSS, "{lbl} > 1 file");
        let entry = er.map_err(|e| dn(E_CROSS, format!("iter {lbl}: {e}")))?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path).map_err(|e| dn(E_CROSS, format!("lstat: {e}")))?;
        ensure_dn!(
            !meta.file_type().is_symlink()
                && meta.file_type().is_file()
                && entry.file_name().to_str() == Some(expected),
            E_CROSS,
            "forbidden entry in {lbl}"
        );
        ensure_dn!(
            meta.len() <= max_bytes,
            size_err,
            "`{expected}` > {max_bytes}"
        );
        found = Some(path);
    }
    found.ok_or_else(|| dn(E_ESC, format!("{lbl} missing `{expected}`")))
}
pub fn validate_crossing_output_dir(crossing_dir: &Path, max_export_bytes: usize) -> RRes<Vec<u8>> {
    let (p, mut raw) = (
        audit_single_regular_file_dir(
            crossing_dir,
            "export.ndjson",
            max_export_bytes as u64,
            E_QUOTA,
            "crossing dir",
        )?,
        Vec::new(),
    );
    fs::File::open(&p)
        .map_err(|e| dn(E_CROSS, format!("open: {e}")))?
        .take(max_export_bytes as u64 + 1)
        .read_to_end(&mut raw)
        .map_err(|e| dn(E_CROSS, format!("read: {e}")))?;
    ensure_dn!(
        raw.len() <= max_export_bytes,
        E_QUOTA,
        "export > {max_export_bytes}"
    );
    (!raw.is_empty())
        .then_some(raw)
        .ok_or_else(|| dn(E_EXP, "empty export.ndjson"))
}
fn is_resource_limit_exit(ec: Option<i32>, diag: &str) -> bool {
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
fn open_seccomp_bpf_stdio(bpf: &Path) -> RRes<Stdio> {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        if !bpf.exists() {
            map_setup(
                fs::write(bpf, build_sandbox_denylist_seccomp_cbpf_bytes()),
                "write bpf",
            )?;
            set_mode_optb(bpf, 0o400)?;
        }
        Ok(Stdio::from(map_setup(fs::File::open(bpf), "open bpf")?))
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        let _ = bpf;
        Err(dn(
            "E_OPTB_SECCOMP_UNSUPPORTED",
            "Linux x86_64 seccomp required",
        ))
    }
}
fn run_bwrap_stage(
    mut cmd: Command,
    bpf: &Path,
    elapsed: &mut u64,
    wall_ms: u64,
    max_out: usize,
    max_err: usize,
    export_stdout: bool,
    lbl: &'static str,
) -> RRes<Option<SealedExportFile>> {
    let mut child = map_setup(
        cmd.stdin(open_seccomp_bpf_stdio(bpf)?)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn(),
        lbl,
    )?;
    let (so, se) = (
        child.stdout.take().ok_or_else(|| setup_err("no stdout"))?,
        child.stderr.take().ok_or_else(|| setup_err("no stderr"))?,
    );
    let mut out_h = Some(thread::spawn(
        move || -> RRes<(Option<SealedExportFile>, Vec<u8>)> {
            if export_stdout {
                return Ok((
                    Some(SealedExportFile::from_reader(so, max_out)?),
                    Vec::new(),
                ));
            }
            let mut buf = Vec::new();
            so.take(max_out as u64 + 1)
                .read_to_end(&mut buf)
                .map_err(|e| dn(E_ESC, format!("{lbl} stdout: {e}")))?;
            ensure_dn!(buf.len() <= max_out, E_RLIM, "{lbl} stdout > {max_out}");
            Ok((None, buf))
        },
    ));
    let mut err_h = Some(spawn_bounded_reader(se, max_err));
    let status = wait_child_bounded(
        &mut child,
        elapsed,
        wall_ms,
        E_RLIM,
        E_ESC,
        &format!("Option B {lbl}"),
        || {
            for done in [
                out_h.take().map(|h| {
                    let _ = h.join();
                }),
                err_h.take().map(|h| {
                    let _ = h.join();
                }),
            ] {
                let _ = done;
            }
        },
    )?;
    let err_b = join_bounded_pipe(
        err_h.take().ok_or_else(|| dn(E_ESC, "no stderr"))?,
        E_ESC,
        E_RLIM,
        lbl,
        "stderr",
        max_err,
    )
    .inspect_err(|_| {
        if let Some(h) = out_h.take() {
            let _ = h.join();
        }
    })?;
    let res = out_h
        .take()
        .ok_or_else(|| dn(E_ESC, "no stdout"))?
        .join()
        .map_err(|_| dn(E_ESC, format!("{lbl} panicked")))?;
    if export_stdout {
        if let Err(ref d) = res {
            if d.code == E_QUOTA {
                return Err(d.clone());
            }
        }
    }
    let fail_exit = |d: String| {
        let c = if is_resource_limit_exit(status.code(), &d) {
            E_RLIM
        } else {
            E_ESC
        };
        dn(c, format!("{lbl} ({:?}): {d}", status.code()))
    };
    let (sealed, _) = match (export_stdout, status.success(), res) {
        (_, true, Ok(v)) => v,
        (true, false, _) => return Err(fail_exit(String::from_utf8_lossy(&err_b).into_owned())),
        (false, false, Ok((_, ob))) => {
            return Err(fail_exit(format!(
                "{}\n{}",
                String::from_utf8_lossy(&ob),
                String::from_utf8_lossy(&err_b)
            )));
        }
        (_, _, Err(e)) => return Err(e),
    };
    Ok(sealed)
}
pub fn elaborate_and_export_in_sandbox_sealed(
    policy: &OptionBSandboxPolicy,
    tc: &PinnedToolchain,
    mod_name: &str,
    src: &str,
    roots: &[&str],
    base: Option<&Path>,
) -> RRes<SealedSandboxExport> {
    let preflight = preflight_check_option_b_lean_source(src)?;
    let OptionBSandboxPolicy {
        cpu_seconds_cap: cpu,
        address_space_bytes_cap: as_b,
        nproc_cap: nproc,
        work_tmpfs_bytes_cap: work_b,
        out_tmpfs_bytes_cap: out_b,
        wall_timeout_ms: wall,
        max_export_bytes: max_exp,
        max_diag_bytes: max_d,
        ref bwrap_bin,
        ref prlimit_bin,
        ref shell_bin,
        ref cat_bin,
    } = *policy;
    validate_safe_lean_ident(mod_name, "module")?;
    ensure_dn!(
        !mod_name.contains('.') && !roots.is_empty(),
        E_ID,
        "bad module/roots"
    );
    for r in roots {
        validate_safe_lean_ident(r, "root")?;
    }
    let (c_lean, c_exp, c_base, eph) = (
        map_setup(fs::canonicalize(tc.lean_bin()), "lean")?,
        map_setup(fs::canonicalize(tc.leanexport_bin()), "leanexport")?,
        base.map(|d| map_setup(fs::canonicalize(d), "base"))
            .transpose()?,
        EphemeralPrivateDir::create("sandbox")?,
    );
    let (bin_dir, in_dir, work_dir) = (
        c_lean.parent().ok_or_else(|| setup_err("no parent"))?,
        create_private_subdir(eph.path(), "input", 0o700)?,
        create_private_subdir(eph.path(), "work", 0o700)?,
    );
    let (sysroot, src_file) = (
        bin_dir.parent().ok_or_else(|| setup_err("no sysroot"))?,
        in_dir.join(format!("{mod_name}.lean")),
    );
    verify_base_stage_permissions(BASE_STAGE_DIR_MODE, BASE_STAGE_FILE_MODE)
        .map_err(|c| setup_err(format!("base stage perms ({c})")))?;
    map_setup(fs::write(&src_file, src.as_bytes()), "stage lean")?;
    set_mode_optb(&src_file, BASE_STAGE_FILE_MODE)?;
    set_mode_optb(&in_dir, BASE_STAGE_DIR_MODE)?;
    let has_base = c_base.is_some();
    let (lp, kinds): (&str, &[Lpk]) = if has_base {
        ("/base:/work", &[Lpk::StagedBaseDir, Lpk::OutOleanDir])
    } else {
        ("/work", &[Lpk::OutOleanDir])
    };
    validate_sandbox_lean_path_order(has_base, kinds)
        .map_err(|e| setup_err(format!("LEAN_PATH: {e:?}")))?;
    let (base_bit, bpf_len) = (
        if has_base { SANDBOX_MOUNT_BASE } else { 0 },
        build_sandbox_denylist_seccomp_cbpf_bytes().len(),
    );
    let chk_stg = |ro, rw, stg: &str| {
        verify_sandbox_policy_witness(
            true,
            true,
            true,
            true,
            0,
            true,
            bpf_len,
            ro,
            rw,
            has_base,
            cpu,
            as_b,
            nproc,
            work_b,
            out_b,
            wall,
            max_exp,
            *preflight.preflight_blake3(),
        )
        .map_err(|c| dn(E_POL, format!("{stg} policy ({c})")))
    };
    let w1 = chk_stg(
        SANDBOX_MOUNT_NIX_STORE | SANDBOX_MOUNT_IN | base_bit,
        SANDBOX_MOUNT_WORK | SANDBOX_MOUNT_TMP,
        "stage-1",
    )?;
    let w2 = chk_stg(
        SANDBOX_MOUNT_NIX_STORE | SANDBOX_MOUNT_WORK | base_bit,
        SANDBOX_MOUNT_OUT | SANDBOX_MOUNT_TMP,
        "stage-2",
    )?;
    let (bpf, tmp_cap, mut elapsed_ms) = (
        eph.path().join("seccomp.bpf"),
        w1.work_tmpfs_bytes_cap().clamp(1 << 20, 64 << 20),
        0u64,
    );
    let prl = |fsz: u64| {
        [
            format!("--cpu={}", w1.cpu_seconds_cap()),
            format!("--as={}", w1.address_space_bytes_cap()),
            format!("--fsize={fsz}"),
            format!("--nproc={}", w1.nproc_cap()),
            "--nofile=256".into(),
            "--".into(),
        ]
    };
    let mk_bwrap = || {
        let mut cmd = Command::new(bwrap_bin);
        cmd.env_clear().args([
            "--unshare-all",
            "--unshare-user",
            "--disable-userns",
            "--assert-userns-disabled",
            "--cap-drop",
            "ALL",
            "--die-with-parent",
            "--new-session",
            "--seccomp",
            "0",
            "--ro-bind",
            "/nix/store",
            "/nix/store",
        ]);
        if let Some(ref d) = c_base {
            cmd.arg("--ro-bind").arg(d).arg("/base");
        }
        cmd.args(["--proc", "/proc", "--dev", "/dev", "--size"])
            .arg(tmp_cap.to_string())
            .args([
                "--tmpfs", "/tmp", "--chdir", "/work", "--setenv", "HOME", "/tmp", "--setenv",
                "TMPDIR", "/tmp", "--setenv", "PATH",
            ])
            .arg(bin_dir)
            .args(["--setenv", "LEAN_SYSROOT"])
            .arg(sysroot)
            .args(["--setenv", "LEAN_PATH", lp]);
        cmd
    };
    let mut cmd1 = mk_bwrap();
    cmd1.arg("--ro-bind")
        .arg(&in_dir)
        .args(["/in", "--bind"])
        .arg(&work_dir)
        .args(["/work", "--"])
        .arg(prlimit_bin)
        .args(prl(w1.work_tmpfs_bytes_cap()))
        .arg(&c_lean)
        .args([
            "-j",
            "1",
            "-R",
            "/in",
            "-o",
            &format!("/work/{mod_name}.olean"),
            &format!("/in/{mod_name}.lean"),
        ]);
    let _ = run_bwrap_stage(
        cmd1,
        &bpf,
        &mut elapsed_ms,
        w1.wall_timeout_ms(),
        max_d,
        max_d,
        false,
        "stage-1 untrusted lean",
    )?;
    let olean_path = audit_single_regular_file_dir(
        &work_dir,
        &format!("{mod_name}.olean"),
        w1.work_tmpfs_bytes_cap(),
        E_RLIM,
        "stage-1 work dir",
    )?;
    set_mode_optb(&olean_path, BASE_STAGE_FILE_MODE)?;
    set_mode_optb(&work_dir, BASE_STAGE_DIR_MODE)?;
    let mut cmd2 = mk_bwrap();
    let fsize_cap = (w2.max_export_bytes() as u64)
        .saturating_add(1)
        .max(64 << 20);
    let script = "exec </dev/null; exp=\"$1\"; cat=\"$2\"; mod=\"$3\"; shift 3; \
        \"$exp\" \"$mod\" -- \"$@\" > /out/export.ndjson; \"$cat\" /out/export.ndjson";
    cmd2.arg("--ro-bind")
        .arg(&work_dir)
        .args([
            "/work",
            "--size",
            &w2.out_tmpfs_bytes_cap().to_string(),
            "--tmpfs",
            "/out",
            "--",
        ])
        .arg(prlimit_bin)
        .args(prl(fsize_cap))
        .arg(shell_bin)
        .args(["-eu", "-c", script, "optb-export"])
        .arg(&c_exp)
        .arg(cat_bin)
        .arg(mod_name)
        .args(roots);
    Ok(SealedSandboxExport {
        sealed: run_bwrap_stage(
            cmd2,
            &bpf,
            &mut elapsed_ms,
            w2.wall_timeout_ms(),
            w2.max_export_bytes(),
            max_d,
            true,
            "stage-2 pinned leanexport",
        )?
        .ok_or_else(|| dn(E_ESC, "stage-2 missing export"))?,
        elapsed_ms,
        preflight,
    })
}
pub fn elaborate_and_export_in_sandbox(
    policy: &OptionBSandboxPolicy,
    tc: &PinnedToolchain,
    mod_name: &str,
    src: &str,
    roots: &[&str],
    base: Option<&Path>,
) -> RRes<SandboxExportBytes> {
    let SealedSandboxExport {
        sealed,
        elapsed_ms,
        preflight,
    } = elaborate_and_export_in_sandbox_sealed(policy, tc, mod_name, src, roots, base)?;
    let (export_blake3, mut raw_ndjson) = (
        sealed.export_blake3(),
        Vec::with_capacity(usize::try_from(sealed.byte_len()).map_err(|_| dn(E_SEAL, "ovf"))?),
    );
    sealed
        .open_verified()?
        .read_to_end(&mut raw_ndjson)
        .map_err(|e| dn(E_SEAL, format!("read: {e}")))?;
    Ok(SandboxExportBytes {
        raw_ndjson,
        export_blake3,
        elapsed_ms,
        preflight,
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
const OPTB_PROTECTED_NOBLE_NAMESPACES: &str =
    "NobleMemSem X86_64MemSem X86_64LoopInv X86_64Avx2Sem X86_64Fnv1aSem X86_64MemEqSem \
X86_64CksumSem X86_64RespIndexSem X86_64CallLinkSem X86_64ContractSwapSem \
X86_64StoreWorldSem X86_64RegAllocSem X86_64RegAllocLinkedSem X86_64RegAllocSuperoptSem \
X86_64HardeningSem NobleRfc8439Sem NobleAuthorityInterfaceSem NobleComposedNvmeAuthE2E \
NobleNvmeQueueReflectiveSem NobleOptionBTactics";
const OPTB_PROTECTED_PRELUDE_NAMESPACES: &str =
    "Init Std Lean Eq Nat Bool And Exists False True Iff LE LT GT GE Decidable BEq BitVec UInt8 \
UInt16 UInt32 UInt64 Fin List Array Prod String Option Char ByteArray Subtype Membership \
Unit PUnit Empty Add Sub Mul Div Mod HAdd HSub HMul HDiv HMod Append HAppend OfNat Not Or \
Ne instLENat instLTNat instHAdd instHSub instHMul instHDiv instHMod instSubNat instMulNat \
instHAppendOfAppend List.instAppend UInt8.instOfNat instOfNatNat instDecidableEqNat \
instDecidableEqBool instBEqOfDecidableEq propext Classical Nonempty Quot Quotient Int \
USize ISize Int8 Int16 Int32 Int64 HEq PProd Sigma PSigma Sum GetElem ShiftLeft HShiftLeft \
ShiftRight HShiftRight AndOp HAnd OrOp HOr XorOp HXor Pow HPow Neg DecidableEq instAddNat \
instOfNat instHShiftLeft instHShiftRight instHAnd instHOr instHXor instHPow instNegInt \
instLEInt instLTInt instDecidableEqBitVec instOfNatBitVec Inhabited PLift ULift PSum \
PEmpty";
const PINNED_OPTB_STORE_WORLD_REQUIRED_DECLS: &str = "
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
const PINNED_OPTB_STORE_WORLD_ALLOWED_DECLS: &str = "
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
const PINNED_OPTB_LEAN435_CORE_PRELUDE_DECLS: &str = "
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
const PINNED_OPTB_NOBLE_BASE_DEFS_REQUIRED_DECLS: &str = "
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
const PINNED_OPTB_NOBLE_BASE_DEFS_ALLOWED_DECLS: &str = "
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
    let b = s.as_bytes();
    assert!(b.len() == 40, "pin digest len");
    let mut out = [0u8; 32];
    for (i, ch) in b.chunks_exact(5).enumerate() {
        let mut v = 0u64;
        for &c in ch {
            assert!((b'#'..=b'x').contains(&c) && c != b'\\', "pin char");
            v = v * 85 + u64::from(c - b'#' - u8::from(c > b'\\'));
        }
        assert!(v <= u64::from(u32::MAX), "pin ovf");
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
impl OptionBPinnedBaseClosure {
    pub fn compiled_in_noble_base_defs() -> Self {
        Self::from_pins(
            "compiled-in-noble-base-defs/v1",
            PINNED_OPTB_NOBLE_BASE_DEFS_REQUIRED_DECLS,
            PINNED_OPTB_NOBLE_BASE_DEFS_ALLOWED_DECLS,
            &["NobleBaseDefs"],
        )
    }
    pub fn compiled_in_store_world() -> Self {
        Self::from_pins(
            "compiled-in-store-world/v2",
            PINNED_OPTB_STORE_WORLD_REQUIRED_DECLS,
            PINNED_OPTB_STORE_WORLD_ALLOWED_DECLS,
            &[],
        )
    }
    fn from_pins(id: &'static str, req: &str, extra: &str, extra_ns: &[&str]) -> Self {
        let parse = |tbl: &str| {
            let (mut out, mut pfx) = (Vec::new(), "");
            for line in tbl.lines().filter(|l| !l.is_empty()) {
                if let Some(ns) = line.strip_prefix('@') {
                    pfx = ns;
                    continue;
                }
                let Some((k, d)) = line.split_once(' ') else {
                    unreachable!("pin format");
                };
                let name = if pfx.is_empty() {
                    k.into()
                } else {
                    format!("{pfx}.{k}")
                };
                out.push((name, dec85(d)));
            }
            out
        };
        Self {
            id,
            req: parse(req).into_iter().collect(),
            allow: parse(PINNED_OPTB_LEAN435_CORE_PRELUDE_DECLS)
                .into_iter()
                .chain(PINNED_OPTB_PERMITTED_AXIOM_PINS.into_iter().map(|(k, h)| {
                    let r = decode_hex32_nostd(h.as_bytes());
                    assert!(r.is_ok(), "axiom pin hex");
                    (k.into(), r.unwrap_or([0u8; 32]))
                }))
                .chain(parse(extra))
                .collect(),
            ns: OPTB_PROTECTED_NOBLE_NAMESPACES
                .split(' ')
                .chain(extra_ns.iter().copied())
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
        for map in [req, allow] {
            h.u64(map.len() as u64);
            h.kv_map(map, false);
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
impl VerifiedOptionBExport {
    sealed_export_delegates!(export_byte_len);
    getters!(
        copy base_closure_blake3: [u8; 32];
        copy target_theorem_ast_blake3: [u8; 32];
        copy dag_decl_count: usize;
        copy dag_top_level_decl_count: usize;
        str format_version: &str;
        slice axioms: String;
        ref binding: OptionBTargetBinding;
        copy verification_depth: VerificationDepth;
        copy statement_authority: OptionBStatementAuthority;
    );
}
fn map_dag_err(err: OptionBNoStdError) -> ReleaseDenial {
    dn(
        match err.code {
            E_NOSTD_OPTB_PARSE_INVALID | E_NOSTD_OPTB_INVALID_NAT_LIT => E_EXP,
            E_NOSTD_OPTB_BASE_DIGEST_MISMATCH => E_UNPIN,
            E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH => E_BIND,
            E_NOSTD_OPTB_STMT_MISMATCH => "E_OPTB_PROPOSITION_MISMATCH",
            other => other,
        },
        err.message,
    )
}
fn parse_dag_reader<R: Read>(reader: R) -> RRes<ExportDag> {
    let (mut dag, mut r, mut buf, mut ln, mut any) = (
        ExportDag::new_empty(),
        BufReader::with_capacity(64 << 10, reader),
        Vec::with_capacity(4096),
        0usize,
        false,
    );
    while {
        buf.clear();
        (&mut r)
            .take(MAX_OPTB_NDJSON_LINE_BYTES as u64 + 1)
            .read_until(b'\n', &mut buf)
            .map_err(|e| dn(E_EXP, format!("L{}: {e}", ln + 1)))?
            > 0
    } {
        ln += 1;
        ensure_dn!(
            buf.len() <= MAX_OPTB_NDJSON_LINE_BYTES,
            E_EXP,
            "L{ln} exceeds {MAX_OPTB_NDJSON_LINE_BYTES} byte limit"
        );
        any |= dag.ingest_ndjson_line(&buf, ln).map_err(map_dag_err)?;
    }
    any.then_some(dag).ok_or_else(|| dn(E_EXP, "empty NDJSON"))
}
fn require_mono_decl<'a>(
    dag: &'a ExportDag,
    name: &str,
    want: ExportDeclKind,
    role: &str,
) -> RRes<(u32, &'a ExportDecl)> {
    let (miss, poly) = if want == ExportDeclKind::Thm {
        ("E_OPTB_THEOREM_MISSING", "E_OPTB_POLYMORPHIC_THEOREM")
    } else {
        (E_BIND, E_BIND)
    };
    let (key, decl) = dag
        .names()
        .lookup_dotted(name)
        .and_then(|k| dag.get_decl(k).filter(|d| d.kind == want).map(|d| (k, d)))
        .ok_or_else(|| dn(miss, format!("missing {role} `{name}`")))?;
    decl.level_params
        .is_empty()
        .then_some((key, decl))
        .ok_or_else(|| dn(poly, format!("{role} `{name}` poly")))
}
fn require_mono_def<'a>(
    dag: &'a ExportDag,
    name: &str,
    role: &str,
) -> RRes<(u32, &'a ExportDecl, u64)> {
    let (k, d) = require_mono_decl(dag, name, ExportDeclKind::Def, role)?;
    Ok((
        k,
        d,
        d.value_expr
            .ok_or_else(|| dn(E_BIND, format!("{role} `{name}` no val")))?,
    ))
}
fn in_protected_prelude(dag: &ExportDag, id: u32) -> bool {
    OPTB_PROTECTED_PRELUDE_NAMESPACES
        .split(' ')
        .any(|p| dag.names().in_protected_namespace(id, p))
}
fn is_unpinned_nonbase(dag: &ExportDag, d: u32, auth_base: &BTreeSet<u32>) -> bool {
    !auth_base.contains(&d) && (dag.decls().contains_key(&d) || !in_protected_prelude(dag, d))
}
fn expr_deps(dag: &ExportDag, root: u64) -> RRes<BTreeSet<u32>> {
    let mut deps = BTreeSet::new();
    dag.collect_expr_deps_public(root, &mut deps)
        .map_err(map_dag_err)?;
    Ok(deps)
}
fn collect_nonbase_refs(dag: &ExportDag, root: u64, auth: &BTreeSet<u32>) -> RRes<BTreeSet<u32>> {
    Ok(expr_deps(dag, root)?
        .into_iter()
        .filter(|&d| is_unpinned_nonbase(dag, d, auth))
        .collect())
}
pub fn compute_pinned_base_decl_digest(raw_ndjson: &[u8], decl_name: &str) -> RRes<[u8; 32]> {
    let dag = parse_dag_reader(std::io::Cursor::new(raw_ndjson))?;
    let key = dag
        .names()
        .lookup_dotted(decl_name)
        .ok_or_else(|| dn(E_UNPIN, format!("`{decl_name}` absent")))?;
    Ok(dag
        .compute_transitive_decl_digest_with_detail(key, &mut ExportDeclDigestCtx::new(), 0)
        .map_err(map_dag_err)?
        .0)
}
type Ast = OptionBExprAst;
fn optb_app_spine(mut e: &Ast) -> (&Ast, Vec<&Ast>) {
    let mut args = Vec::with_capacity(16);
    while let Ast::App(f, a) = e {
        if args.len() >= 2048 {
            break;
        }
        args.push(a.as_ref());
        e = f.as_ref();
    }
    args.reverse();
    (e, args)
}
fn optb_eq_sides(mut e: &Ast) -> Option<(&Ast, &Ast)> {
    while let Ast::ForallE { ty: _, body } = e {
        e = body;
    }
    let (h, a) = optb_app_spine(e);
    (matches!(h, Ast::Const(n) if n == "Eq") && a.len() == 3).then(|| (a[1], a[2]))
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
                st.extend([f.as_ref(), a.as_ref()])
            }
            Ast::LetE { ty, val, body } => st.extend([ty.as_ref(), val.as_ref(), body.as_ref()]),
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
fn extract_companion_value_bound_consts<'a>(
    ast: &'a Ast,
    expected_prop: &Ast,
    dag: &ExportDag,
    auth: &BTreeSet<u32>,
) -> BTreeSet<u32> {
    let (mut bound, only_base) = (BTreeSet::new(), |e: &Ast| {
        optb_all_consts(e, |n| {
            dag.names()
                .lookup_dotted(n)
                .is_some_and(|k| !is_unpinned_nonbase(dag, k, auth))
        })
    });
    let mut rec = |n: &str| {
        bound.extend(dag.names().lookup_dotted(n).filter(|k| !auth.contains(k)));
    };
    if let Some((l, r)) = optb_eq_sides(ast) {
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
    if optb_all_consts(expected_prop, |n| {
        !matches!(
            n,
            "X86_64StoreWorldSem.swInclusiveStepBound" | "X86_64CallLinkSem.LinkedCallee"
        )
    }) {
        let (nil, (h, a)) = (
            Ast::app(
                Ast::Const("List.nil".into()),
                Ast::Const("X86_64CallLinkSem.LinkEntry".into()),
            ),
            optb_app_spine(ast),
        );
        let chk = |e: &'a Ast, nm: &str, ar: usize| -> Option<(&'a str, &'a Ast)> {
            let (l, r) = optb_eq_sides(e)?;
            let ((lh, la), (rh, ra)) = (optb_app_spine(l), optb_app_spine(r));
            if matches!(lh, Ast::Const(n) if n == nm)
                && lh == rh
                && la.len() == ar
                && ra.len() == ar
                && la[1] == &nil
                && la[1..] == ra[1..]
            {
                if let Ast::Const(c) = la[0] {
                    return Some((c, ra[0]));
                }
            }
            None
        };
        if matches!(h, Ast::Const(n) if n == "And") && a.len() == 2 {
            if let (Some((c1, r1)), Some((c2, r2))) = (
                chk(a[0], "X86_64StoreWorldSem.evalStoreWorldProg", 7),
                chk(a[1], "X86_64StoreWorldSem.swStepBound", 3),
            ) {
                if c1 == c2 && r1 == r2 && only_base(r1) {
                    rec(c1);
                }
            }
        }
    }
    bound
}
fn verify_dag_axioms_pins_and_namespaces(
    dag: &ExportDag,
    pb: &OptionBPinnedBaseClosure,
) -> RRes<ExportDeclDigestCtx> {
    let OptionBPinnedBaseClosure {
        id: _,
        ref req,
        ref allow,
        ref ns,
    } = *pb;
    let mut ctx = ExportDeclDigestCtx::new();
    let mut dig = |k| -> RRes<[u8; 32]> {
        Ok(dag
            .compute_transitive_decl_digest_with_detail(k, &mut ctx, 0)
            .map_err(map_dag_err)?
            .0)
    };
    for &ax in dag.axioms() {
        let nm = dag.names().display(ax);
        let exp = req.get(&nm).or_else(|| allow.get(&nm));
        let act = if exp.is_some() { dig(ax)? } else { [0u8; 32] };
        validate_permitted_axiom_and_pin(
            nm.as_bytes(),
            exp.is_some(),
            &act,
            &exp.copied().unwrap_or([0u8; 32]),
        )
        .map_err(|err| match err {
            OptBStmtCoreError::ForbiddenAxiom => {
                dn("E_OPTB_FORBIDDEN_AXIOM", format!("forbidden axiom `{nm}`"))
            }
            _ => dn(
                E_UNPIN,
                format!("axiom `{nm}` Merkle digest mismatch: {err:?}"),
            ),
        })?;
    }
    for (is_req, map) in [(true, req), (false, allow)] {
        for (nm, exp) in map {
            let ko = dag
                .names()
                .lookup_dotted(nm)
                .filter(|k| dag.decls().contains_key(k));
            let act = match ko {
                Some(k) => dig(k)?,
                None => [0u8; 32],
            };
            validate_pinned_base_decl_digest(is_req, ko.is_some(), &act, exp)
                .map_err(|err| dn(E_UNPIN, format!("base `{nm}`: {err:?}")))?;
        }
    }
    for &k in dag.decls().keys() {
        validate_protected_namespace_membership(
            ns.iter().any(|p| dag.names().in_protected_namespace(k, p)),
            ctx.authorized.contains(&k),
        )
        .map_err(|_| dn(E_UNPIN, format!("unpinned `{}`", dag.names().display(k))))?;
    }
    Ok(ctx)
}
fn ensure_has_artifact_byte_binding(b: &OptionBTargetBinding) -> RRes<()> {
    let ok = b.expected_defs.iter().any(|d| {
        matches!(
            d.expected,
            OptionBExpectedDefValue::ByteListMatchingBlake3 {
                is_chunked_list: _,
                expected_blake3,
                expected_len: _,
            } if expected_blake3 == b.artifact_blake3
        )
    });
    validate_artifact_byte_binding(ok).map(|_| ()).map_err(|_| {
        dn(
            "E_OPTB_MISSING_ARTIFACT_BYTE_DEF",
            "missing artifact byte def",
        )
    })
}
pub(super) enum Statement<'a> {
    External(&'a OptionBTargetBinding, &'a Ast),
    Consumer(&'a super::option_b_stmt_builder::ConsumerBuiltObligation),
}
pub(super) fn audit_parsed_dag(
    dag: &ExportDag,
    sealed: &SealedExportFile,
    stmt: Statement<'_>,
    pb: &OptionBPinnedBaseClosure,
) -> RRes<VerifiedOptionBExport> {
    use OptionBExpectedDefValue as V;
    use OptionBStatementAuthority as SA;
    let (binding, expected_prop, authority, verification_depth) = match stmt {
        Statement::External(b, p) => (
            b,
            p,
            SA::LegacyCallerSupplied,
            VerificationDepth::StatementChecked,
        ),
        Statement::Consumer(b) => (
            b.binding(),
            b.expected_theorem_ast(),
            b.authority(),
            b.depth(),
        ),
    };
    ensure_has_artifact_byte_binding(binding)?;
    let OptionBTargetBinding {
        spec_id,
        contract_id,
        abi_id,
        candidate_ssa_blake3,
        artifact_blake3,
        ref theorem_name,
        ref expected_defs,
    } = *binding;
    let (
        format_version,
        ExportDeclDigestCtx {
            visiting: _,
            decl_memo: _,
            authorized: base,
        },
    ) = (
        dag.format_version()
            .map(str::to_owned)
            .ok_or_else(|| dn(E_EXP, "missing format version"))?,
        verify_dag_axioms_pins_and_namespaces(dag, pb)?,
    );
    let (names, nb) = (dag.names(), |eid| collect_nonbase_refs(dag, eid, &base));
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
        require_mono_decl(dag, theorem_name, ExportDeclKind::Thm, "target theorem")?,
    );
    let exact = |id, ast: &Ast| {
        dag.verify_exact_ast_public(id, ast, "E_OPTB_PROPOSITION_MISMATCH")
            .map_err(map_dag_err)
    };
    if let Err(err) = exact(thm.type_expr, expected_prop) {
        return Err(if authority == SA::ConsumerGenerated {
            dn(E_OPTB_TARGET_THEOREM_AST_MISMATCH, err.message)
        } else {
            err
        });
    }
    let target_theorem_ast_blake3 = dag.expr_merkle_digest(thm.type_expr).map_err(map_dag_err)?;
    let check_prelude = |roots: &[u64], lbl: &str| -> RRes<()> {
        let (mut vis, mut q) = (BTreeSet::new(), roots.to_vec());
        while let Some(eid) = q.pop() {
            for dep in expr_deps(dag, eid)?
                .into_iter()
                .filter(|d| !base.contains(d) && dag.decls().contains_key(d))
            {
                ensure_dn!(
                    !in_protected_prelude(dag, dep),
                    E_UNPIN,
                    "unpinned prelude `{}` in `{lbl}`",
                    names.display(dep)
                );
                for nm in std::iter::once(dep)
                    .chain(dag.inductive_siblings(dep).into_iter().flatten().copied())
                {
                    if vis.insert(nm) {
                        if let Some(d) = dag.decls().get(&nm) {
                            q.push(d.type_expr);
                            q.extend(d.value_expr);
                        }
                    }
                }
            }
        }
        Ok(())
    };
    check_prelude(&[thm.type_expr], theorem_name)?;
    for (idn, hash) in [
        (OPTB_BINDING_DEF_SPEC_ID, &spec_id),
        (OPTB_BINDING_DEF_CONTRACT_ID, &contract_id),
        (OPTB_BINDING_DEF_ABI_ID, &abi_id),
        (OPTB_BINDING_DEF_CANDIDATE_SSA, &candidate_ssa_blake3),
        (OPTB_BINDING_DEF_ARTIFACT, &artifact_blake3),
    ] {
        let (_, _, vid) = require_mono_def(dag, idn, "binding")?;
        ensure_dn!(
            matches!(
                dag.get_expr(dag.strip_mdata_id(vid).map_err(map_dag_err)?),
                Some(ExportExpr::Lit(ExportLit::StrVal(a))) if *a == hex32(hash)
            ),
            E_BIND,
            "binding `{idn}` mismatch"
        );
    }
    let (mut vbound, mut evals, mut sdefs, mut sthms) =
        (BTreeSet::new(), Vec::new(), Vec::new(), Vec::new());
    for OptionBExpectedDef { name, expected } in expected_defs {
        match expected {
            V::ExactDefValueAst(ast) => {
                let (k, d, vid) = require_mono_def(dag, name, "def")?;
                exact(vid, ast).map_err(|e| {
                    dn(
                        E_OPTB_EXPECTED_DEF_VALUE_MISMATCH,
                        format!("`{name}`: {}", e.message),
                    )
                })?;
                check_prelude(&[d.type_expr, vid], name)?;
                vbound.insert(k);
                evals.push((name.clone(), vid));
            }
            V::ByteListMatchingBlake3 {
                is_chunked_list,
                expected_blake3,
                expected_len,
            } => {
                let (k, d, vid) = require_mono_def(dag, name, "byte-list")?;
                let lu8 = Ast::app(Ast::Const("List".into()), Ast::Const("UInt8".into()));
                exact(
                    d.type_expr,
                    &if *is_chunked_list {
                        Ast::app(Ast::Const("List".into()), lu8)
                    } else {
                        lu8
                    },
                )?;
                for sym in ["List", "UInt8"] {
                    let sid = names
                        .lookup_dotted(sym)
                        .ok_or_else(|| dn(E_UNPIN, format!("unpinned `{sym}`")))?;
                    dag.require_authorized_prelude_public(sid, &base, sym)
                        .map_err(map_dag_err)?;
                }
                check_prelude(&[d.type_expr, vid], name)?;
                let lay = if *is_chunked_list {
                    ByteListLayout::ChunkedListU8
                } else {
                    ByteListLayout::FlatU8
                };
                let dec = dag
                    .decode_bytes_expr_public(vid, lay, &base)
                    .map_err(map_dag_err)?;
                ensure_dn!(
                    dec.len() == *expected_len
                        && *blake3::hash(&dec).as_bytes() == *expected_blake3,
                    E_BIND,
                    "byte-list `{name}` mismatch"
                );
                vbound.insert(k);
            }
            V::CompanionTheoremAst(ast) => {
                let (k, ct) = require_mono_decl(dag, name, ExportDeclKind::Thm, "companion")?;
                exact(ct.type_expr, ast)?;
                check_prelude(&[ct.type_expr], name)?;
                vbound.insert(k);
                evals.push((name.clone(), ct.type_expr));
                vbound.extend(extract_companion_value_bound_consts(
                    ast,
                    expected_prop,
                    dag,
                    &base,
                ));
            }
            V::BehavioralSpecAstDigest {
                expected_ast_blake3,
            } => {
                let k = names
                    .lookup_dotted(name)
                    .ok_or_else(|| dn(E_BIND, format!("missing spec `{name}`")))?;
                let chk_dig = |eid| {
                    ensure_dn!(
                        dag.expr_merkle_digest(eid).map_err(map_dag_err)? == *expected_ast_blake3,
                        E_OPTB_EXPECTED_DEF_VALUE_MISMATCH,
                        "spec `{name}` mismatch"
                    );
                    Ok(())
                };
                match dag.get_decl(k).map(|d| d.kind) {
                    Some(ExportDeclKind::Def) => {
                        let (_, d, vid) = require_mono_def(dag, name, "spec def")?;
                        ensure_dn!(
                            authority != SA::ConsumerGenerated
                                || (nb(d.type_expr)?.is_empty() && nb(vid)?.is_empty()),
                            E_BIND,
                            "spec `{name}` unpinned deps"
                        );
                        check_prelude(&[d.type_expr, vid], name)?;
                        chk_dig(vid)?;
                        vbound.insert(k);
                        evals.extend([(name.clone(), vid), (format!("{name}:type"), d.type_expr)]);
                        sdefs.push((name.clone(), k));
                    }
                    Some(ExportDeclKind::Thm) if authority != SA::ConsumerGenerated => {
                        let (_, ct) =
                            require_mono_decl(dag, name, ExportDeclKind::Thm, "spec thm")?;
                        check_prelude(&[ct.type_expr], name)?;
                        chk_dig(ct.type_expr)?;
                        sthms.push((name.clone(), ct.type_expr));
                    }
                    _ => return Err(dn(E_BIND, format!("bad spec `{name}`"))),
                }
            }
        }
    }
    let t_nb = nb(thm.type_expr)?;
    let chk_b = |refs: &BTreeSet<u32>, own: &str| -> RRes<()> {
        for &d in refs {
            ensure_dn!(
                vbound.contains(&d),
                E_OPTB_UNBOUND_NONBASE_CONST,
                "{own} -> unbound `{}`",
                names.display(d)
            );
        }
        Ok(())
    };
    chk_b(&t_nb, theorem_name)?;
    for (n, vid) in &evals {
        chk_b(&nb(*vid)?, n)?;
    }
    for (sn, sk) in &sdefs {
        ensure_dn!(
            t_nb.contains(sk),
            E_OPTB_SPEC_BINDING_DISCONNECTED,
            "spec `{sn}` disconnected"
        );
    }
    for (sn, stid) in &sthms {
        let refs = nb(*stid)?;
        chk_b(&refs, sn)?;
        ensure_dn!(
            refs.iter().any(|d| t_nb.contains(d)),
            E_OPTB_SPEC_BINDING_DISCONNECTED,
            "spec `{sn}` disconnected"
        );
    }
    Ok(VerifiedOptionBExport {
        sealed: sealed.clone(),
        base_closure_blake3: pb.closure_blake3(),
        target_theorem_ast_blake3,
        dag_decl_count: dag.decls().len(),
        dag_top_level_decl_count: dag.top_level_decl_count(),
        format_version,
        axioms,
        verification_depth,
        statement_authority: authority,
        binding: OptionBTargetBinding {
            spec_id,
            contract_id,
            abi_id,
            candidate_ssa_blake3,
            artifact_blake3,
            theorem_name: theorem_name.clone(),
            expected_defs: expected_defs.clone(),
        },
    })
}
pub fn verify_option_b_export_file(
    sealed: &SealedExportFile,
    b: &OptionBTargetBinding,
    p: &Ast,
    pb: &OptionBPinnedBaseClosure,
) -> RRes<VerifiedOptionBExport> {
    ensure_has_artifact_byte_binding(b)?;
    audit_parsed_dag(
        &parse_dag_reader(sealed.open_verified()?)?,
        sealed,
        Statement::External(b, p),
        pb,
    )
}
pub fn verify_option_b_export_reader<R: Read>(
    r: R,
    max: usize,
    b: &OptionBTargetBinding,
    p: &Ast,
    pb: &OptionBPinnedBaseClosure,
) -> RRes<VerifiedOptionBExport> {
    verify_option_b_export_file(&SealedExportFile::from_reader(r, max)?, b, p, pb)
}
pub(super) fn verify_statement(
    raw: &[u8],
    stmt: Statement<'_>,
    pb: &OptionBPinnedBaseClosure,
) -> RRes<VerifiedOptionBExport> {
    let s = SealedExportFile::from_reader(std::io::Cursor::new(raw), raw.len().max(1))?;
    audit_parsed_dag(&parse_dag_reader(s.open_verified()?)?, &s, stmt, pb)
}
pub fn verify_option_b_export(
    raw: &[u8],
    b: &OptionBTargetBinding,
    p: &Ast,
    pb: &OptionBPinnedBaseClosure,
) -> RRes<VerifiedOptionBExport> {
    verify_option_b_export_reader(std::io::Cursor::new(raw), raw.len().max(1), b, p, pb)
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
impl OptionBReplayVerdict {
    getters!(
        copy export_blake3: [u8; 32];
        copy nanoda_declarations_checked: usize;
        copy nanoda_stack_size_bytes: u64;
        copy con_ron_declarations_checked: usize;
        copy leanchecker_paranoid_passed: bool;
        copy trust_model: &'static str;
        slice axioms: String;
        ref binding: OptionBTargetBinding;
        copy verification_depth: VerificationDepth;
        copy statement_authority: OptionBStatementAuthority;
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
        let w = verify_con_ron_jobs(jobs)
            .map_err(|_| dn(E_POL, format!("con-ron --jobs 1..=8, got {jobs}")))?;
        Ok(Self(w.jobs()))
    }
    pub fn auto_safe() -> Self {
        let cpus = thread::available_parallelism()
            .map_or(1, |n| n.get())
            .min(Self::MAX as usize) as u8;
        let as_cap = fs::read_to_string("/proc/self/limits")
            .ok()
            .and_then(|t| {
                let s = t
                    .lines()
                    .find_map(|l| l.strip_prefix("Max address space"))?
                    .split_whitespace()
                    .next()?;
                Some(s.parse::<u64>().ok().map_or(Self::MAX, |v| {
                    ((v >> 30).saturating_sub(2)).clamp(1, u64::from(Self::MAX)) as u8
                }))
            })
            .unwrap_or(Self::MAX);
        Self(cpus.min(as_cap).clamp(Self::MIN, Self::MAX))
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
    let uk = |m: String| dn("E_WITNESS_UNPINNED_KERNEL", m);
    let anch = verify_nix_store_anchored_path(bin, PINNED_LEAN_435_STORE_PREFIX, "con-ron")
        .map_err(|e| uk(format!("con-ron: {e}")))?;
    ensure_err!(
        fs::metadata(&anch)
            .map_err(|e| uk(format!("stat: {e}")))?
            .is_file()
            && hash_file_sha256_hex(&anch).map_err(|e| uk(format!("sha256: {e}")))?
                == PINNED_CON_RON_435_SHA256,
        uk("con-ron pin mismatch".into())
    );
    let eph = EphemeralPrivateDir::create("con-ron")?;
    let exp = eph.path().join("export.ndjson");
    fs::write(&exp, raw).map_err(|e| dn(E_CR, format!("write `{lbl}`: {e}")))?;
    set_mode_optb(&exp, 0o400)?;
    let mut cmd = Command::new(&anch);
    cmd.args(["--verified", "--jobs=1"]).arg(&exp).env_clear();
    let checked = classify_con_ron_outcome(
        &run_pinned_cmd_bounded(
            cmd,
            timeout_ms.max(1_000),
            "con-ron --verified --jobs=1",
            MAX_RELEASE_DIAG_OUTPUT_BYTES,
            MAX_RELEASE_DIAG_OUTPUT_BYTES,
        )?,
        lbl,
    )
    .map_err(|e| dn(E_CR, e.message))?;
    ensure_dn!(checked == expected, E_CR, "con-ron {checked} != {expected}");
    Ok((checked, PINNED_CON_RON_435_SHA256.into()))
}
pub(super) fn replay_sealed_export_triple_kernel_raw(
    sealed: &SealedExportFile,
    label: &str,
    exp_dag: usize,
    exp_top: usize,
    tc: &PinnedToolchain,
    timeout_ms: u64,
    jobs: ConRonJobs,
) -> RRes<(usize, usize)> {
    const E_NAN: &str = "E_OPTB_NANODA_FAILED";
    const E_RIO: &str = "E_OPTB_REPLAY_IO";
    let (eph, ep) = (
        EphemeralPrivateDir::create("replay")?,
        sealed.path_verified()?.to_path_buf(),
    );
    let cfg = eph.path().join("nanoda_8mb.json");
    write_nanoda_8mb_config(&cfg, &ep, E_RIO)?;
    let (ja, crl) = (
        format!("--jobs={}", jobs.get()),
        format!("optb con-ron --verified --jobs={}", jobs.get()),
    );
    let chk = |got: usize, exp: usize, code: &'static str, t: &str| {
        ensure_dn!(got == exp, code, "{t} {got} != {exp}");
        Ok(got)
    };
    let run = |sub, bin: &Path, args: &[&str], p: &Path, l: &str| {
        let mut c = Command::new(bin);
        c.args(args).arg(p);
        run_scrubbed_tool(eph.path(), sub, c, tc, &[], timeout_ms, l)
    };
    let (nr, cr, pr) = thread::scope(|s| {
        let nh = s.spawn(|| -> RRes<usize> {
            let _ = sealed.path_verified()?;
            let o = run("nanoda", tc.nanoda_bin(), &[], &cfg, "optb nanoda_bin")?;
            ensure_dn!(
                o.success && o.exit_code == Some(0),
                E_NAN,
                "nanoda `{label}`: {}\n{}",
                o.stdout,
                o.stderr
            );
            chk(
                parse_nanoda_checked_count(&o.stdout)
                    .ok_or_else(|| dn(E_NAN, "missing sentinel"))?,
                exp_dag,
                E_NAN,
                "nanoda",
            )
        });
        let ch = s.spawn(|| -> RRes<usize> {
            chk(
                classify_con_ron_outcome(
                    &run(
                        "con_ron",
                        tc.con_ron_bin(),
                        &["--verified", ja.as_str()],
                        sealed.path_verified()?,
                        &crl,
                    )?,
                    label,
                )?,
                exp_top,
                "E_OPTB_CON_RON_FAILED",
                "con-ron",
            )
        });
        let ph = s.spawn(|| -> RRes<()> {
            let o = run(
                "paranoid",
                tc.leanchecker_paranoid_bin(),
                &["--fresh", "--from-export", "--verbose"],
                sealed.path_verified()?,
                "optb paranoid",
            )?;
            let comb = format!("{}\n{}", o.stdout, o.stderr).to_ascii_lowercase();
            ensure_dn!(
                o.success
                    && o.exit_code == Some(0)
                    && o.stdout
                        .lines()
                        .any(|l| l.trim() == "Lean default kernel accepts the solution")
                    && ![
                        "rejects the solution",
                        "(kernel)",
                        "unknown constant",
                        "uncaught exception",
                        "error:",
                    ]
                    .iter()
                    .any(|b| comb.contains(b)),
                "E_OPTB_PARANOID_FAILED",
                "paranoid rejected `{label}`"
            );
            Ok(())
        });
        let j = |t| dn(E_RIO, format!("{t} panicked"));
        (
            nh.join().unwrap_or_else(|_| Err(j("nanoda"))),
            ch.join().unwrap_or_else(|_| Err(j("con-ron"))),
            ph.join().unwrap_or_else(|_| Err(j("paranoid"))),
        )
    });
    let (nc, cc) = (nr?, cr?);
    pr?;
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
    .map_err(|e| dn("E_RELEASE_OPTB_REPLAY_INCOMPLETE", format!("quorum: {e:?}")))?;
    let _ = sealed.path_verified()?;
    Ok((nc, cc))
}
pub fn replay_option_b_export_triple_kernel_with_jobs(
    v: &VerifiedOptionBExport,
    tc: &PinnedToolchain,
    timeout_ms: u64,
    jobs: ConRonJobs,
) -> RRes<OptionBReplayVerdict> {
    let (nanoda_declarations_checked, con_ron_declarations_checked) =
        replay_sealed_export_triple_kernel_raw(
            v.sealed_export(),
            &v.binding().theorem_name,
            v.dag_decl_count(),
            v.dag_top_level_decl_count(),
            tc,
            timeout_ms,
            jobs,
        )?;
    Ok(OptionBReplayVerdict {
        export_blake3: v.export_blake3(),
        nanoda_declarations_checked,
        nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
        con_ron_declarations_checked,
        leanchecker_paranoid_passed: true,
        trust_model: RELEASE_TRUST_MODEL,
        axioms: v.axioms().to_vec(),
        binding: v.binding().clone(),
        verification_depth: v.verification_depth(),
        statement_authority: v.statement_authority(),
    })
}
pub fn replay_option_b_export_triple_kernel(
    v: &VerifiedOptionBExport,
    tc: &PinnedToolchain,
    timeout_ms: u64,
) -> RRes<OptionBReplayVerdict> {
    replay_option_b_export_triple_kernel_with_jobs(v, tc, timeout_ms, ConRonJobs::auto_safe())
}
