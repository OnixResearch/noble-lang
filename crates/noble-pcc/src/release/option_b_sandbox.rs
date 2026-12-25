pub use super::receipt::OptionBStatementAuthority;
use super::{
    custody::{
        PinnedToolchain, ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS,
        RELEASE_TRUST_MODEL,
    },
    dn as deny, hex32 as encode_hex32,
    receipt::VerificationDepth,
    runner::{
        classify_con_ron_outcome, join_bounded_pipe, parse_nanoda_checked_count,
        run_pinned_cmd_bounded, run_scrubbed_tool, spawn_bounded_reader, wait_child_bounded,
        write_nanoda_8mb_config, MAX_RELEASE_DIAG_OUTPUT_BYTES,
    },
};
use crate::pcc_elf::{
    create_unique_private_sandbox_root, hash_file_sha256_hex, set_mode_checked,
    verify_nix_store_anchored_path, PINNED_CON_RON_435_SHA256, PINNED_LEAN_435_STORE_PREFIX,
};
pub use noble_pcc_elf_core::optb_stmt_core::OPTB_BASE_DECL_DIGEST_DOMAIN;
use noble_pcc_elf_core::{
    optb_stmt_core::{
        validate_artifact_byte_binding, validate_permitted_axiom_and_pin,
        validate_pinned_base_decl_digest, validate_protected_namespace_membership,
        OptBStmtCoreError,
    },
    option_b_base_stage_core::{
        verify_base_stage_permissions, BASE_STAGE_DIR_MODE, BASE_STAGE_FILE_MODE,
    },
    option_b_sandbox_policy_core::{
        verify_sandbox_policy_witness, verify_sandbox_resource_limits, SANDBOX_MOUNT_BASE,
        SANDBOX_MOUNT_IN, SANDBOX_MOUNT_NIX_STORE, SANDBOX_MOUNT_OUT, SANDBOX_MOUNT_TMP,
        SANDBOX_MOUNT_WORK,
    },
};
use noble_verify_core::option_b_dag::{
    ByteListLayout, ExportDag, ExportDecl, ExportDeclDigestCtx, ExportDeclKind, ExportExpr,
    ExportLit, OptionBNoStdError, OptionBNoStdExprAst, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
    E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, E_NOSTD_OPTB_INVALID_NAT_LIT, E_NOSTD_OPTB_PARSE_INVALID,
    E_NOSTD_OPTB_STMT_MISMATCH, NOSTD_PINNED_PERMITTED_AXIOM_PINS,
};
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
fn setup_err(msg: String) -> ReleaseDenial {
    deny("E_OPTB_SANDBOX_SETUP_FAILED", msg)
}
pub(super) fn set_mode_optb(p: &Path, m: u32) -> Result<(), ReleaseDenial> {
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
    pub(super) fn create(p: &str) -> Result<Self, ReleaseDenial> {
        Self::create_in(Path::new("/tmp"), p)
    }
    pub(super) fn create_in(root: &Path, p: &str) -> Result<Self, ReleaseDenial> {
        let d = create_unique_private_sandbox_root(root, &format!(".noble-optb-{p}"))
            .map_err(|e| setup_err(e.message))?;
        fs::canonicalize(&d).map(|path| Self { path }).map_err(|e| {
            safe_remove_private_tree(&d);
            setup_err(format!("canonicalize `{}`: {e}", d.display()))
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
pub(super) fn create_private_subdir(
    parent: &Path,
    name: &str,
    mode: u32,
) -> Result<PathBuf, ReleaseDenial> {
    let (dir, mut b) = (parent.join(name), fs::DirBuilder::new());
    #[cfg(unix)]
    b.mode(mode);
    b.create(&dir)
        .map_err(|e| setup_err(format!("create subdir `{}`: {e}", dir.display())))?;
    Ok(dir)
}
fn validate_safe_lean_ident(n: &str, lbl: &str) -> Result<(), ReleaseDenial> {
    ensure_err!(
        !n.is_empty()
            && n.bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.')
            && !n.starts_with('.')
            && !n.ends_with('.')
            && !n.contains(".."),
        deny(
            "E_OPTB_INVALID_IDENTIFIER",
            format!("invalid Lean {lbl} `{n}`")
        )
    );
    Ok(())
}
fn canonicalize_preserving_multicall_name(path: &Path) -> Result<PathBuf, ReleaseDenial> {
    let mut cur = path.to_path_buf();
    for _ in 0..16 {
        if !fs::symlink_metadata(&cur)
            .map_err(|e| setup_err(format!("lstat `{}`: {e}", cur.display())))?
            .file_type()
            .is_symlink()
        {
            break;
        }
        let t = fs::read_link(&cur)
            .map_err(|e| setup_err(format!("readlink `{}`: {e}", cur.display())))?;
        let next = if t.is_absolute() {
            t
        } else {
            cur.parent().unwrap_or(Path::new("/")).join(t)
        };
        if matches!(
            next.file_name().and_then(|n| n.to_str()),
            Some("coreutils" | "busybox")
        ) {
            return Ok(fs::canonicalize(
                cur.parent().ok_or_else(|| setup_err("no parent".into()))?,
            )
            .map_err(|e| setup_err(format!("canonicalize: {e}")))?
            .join(
                cur.file_name()
                    .ok_or_else(|| setup_err("no filename".into()))?,
            ));
        }
        cur = next;
    }
    fs::canonicalize(&cur).map_err(|e| setup_err(format!("canonicalize `{}`: {e}", cur.display())))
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
    pub fn default_hardened() -> Result<Self, ReleaseDenial> {
        let sw = |b| {
            fs::canonicalize(PathBuf::from("/run/current-system/sw/bin").join(b))
                .map_err(|e| setup_err(format!("canonicalize {b}: {e}")))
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
    pub fn with_quotas(
        &self,
        cpu: u64,
        as_b: u64,
        wall_ms: u64,
        max_exp: usize,
    ) -> Result<Self, ReleaseDenial> {
        let mut o = self.clone();
        (
            o.cpu_seconds_cap,
            o.address_space_bytes_cap,
            o.wall_timeout_ms,
            o.max_export_bytes,
        ) = (cpu, as_b, wall_ms, max_exp);
        verify_sandbox_resource_limits(
            o.cpu_seconds_cap,
            o.address_space_bytes_cap,
            o.nproc_cap,
            o.work_tmpfs_bytes_cap,
            o.out_tmpfs_bytes_cap,
            o.wall_timeout_ms,
            o.max_export_bytes,
        )
        .map_err(|c| {
            deny(
                "E_OPTB_INVALID_POLICY",
                format!("Verus sandbox limits rejected (code {c})"),
            )
        })?;
        Ok(o)
    }
    pub fn with_hardened_limits(
        &self,
        nproc: u64,
        work: u64,
        out: u64,
    ) -> Result<Self, ReleaseDenial> {
        let mut o = self.clone();
        (o.nproc_cap, o.work_tmpfs_bytes_cap, o.out_tmpfs_bytes_cap) = (nproc, work, out);
        verify_sandbox_resource_limits(
            o.cpu_seconds_cap,
            o.address_space_bytes_cap,
            o.nproc_cap,
            o.work_tmpfs_bytes_cap,
            o.out_tmpfs_bytes_cap,
            o.wall_timeout_ms,
            o.max_export_bytes,
        )
        .map_err(|c| {
            deny(
                "E_OPTB_INVALID_POLICY",
                format!("Verus sandbox limits rejected (code {c})"),
            )
        })?;
        Ok(o)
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
            self.line += 1;
            self.col = 1;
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
        deny(
            E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX,
            format!("Option B Lean pre-flight rejected `{t}` at line {l}, column {c} ({w})"),
        )
    }
    fn id_ch(&self, i: usize, st: bool) -> bool {
        self.b.get(i).is_some_and(|&b| {
            if b < 0x80 {
                if st {
                    b.is_ascii_alphabetic() || b == b'_'
                } else if b == b'!' {
                    self.b.get(i + 1) != Some(&b'"')
                } else {
                    b.is_ascii_alphanumeric() || matches!(b, b'_' | b'\'' | b'?')
                }
            } else {
                self.src[i..].chars().next().is_some_and(|c| {
                    if st {
                        c == '«' || c.is_alphabetic()
                    } else {
                        c.is_alphanumeric() && c != '«' && c != '»'
                    }
                })
            }
        })
    }
    fn skip_block(&mut self) -> Result<(), ReleaseDenial> {
        let (sl, sc, mut d) = (self.line, self.col, 1usize);
        self.bump_n(2);
        while self.pos < self.b.len() && d > 0 {
            match (self.peek(0), self.peek(1)) {
                (Some(b'/'), Some(b'-')) => {
                    self.bump_n(2);
                    d += 1;
                }
                (Some(b'-'), Some(b'/')) => {
                    self.bump_n(2);
                    d -= 1;
                }
                _ => {
                    self.bump();
                }
            }
        }
        (d == 0)
            .then_some(())
            .ok_or_else(|| Self::rej("/-", sl, sc, "unterminated block comment"))
    }
    fn scan_str(&mut self, interp: bool) -> Result<bool, ReleaseDenial> {
        let (sl, sc) = (self.line, self.col);
        while let Some(c) = self.bump() {
            match c {
                '\\' if self.bump().is_none() => {
                    return Err(Self::rej("\"", sl, sc, "unterminated escape"))
                }
                '"' => return Ok(false),
                '{' if interp => return Ok(true),
                _ => {}
            }
        }
        Err(Self::rej("\"", sl, sc, "unterminated string"))
    }
    fn try_raw_str(&mut self) -> Result<bool, ReleaseDenial> {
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
        let Some(f) = cs.next() else { return false };
        let n = if f == '\\' {
            let Some(e) = cs.next() else { return false };
            let cap = match e {
                'x' => 2usize,
                'u' => 4,
                _ => 0,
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
        } else if f != '\n' && f != '\'' && cs.next() == Some('\'') {
            3
        } else {
            return false;
        };
        self.bump_n(n);
        true
    }
    fn read_seg(&mut self) -> Result<&'a str, ReleaseDenial> {
        if self.src[self.pos..].starts_with('«') {
            let (sl, sc) = (self.line, self.col);
            self.bump();
            let s = self.pos;
            while let Some(c) = self.bump() {
                if c == '»' {
                    return Ok(&self.src[s..self.pos - c.len_utf8()]);
                }
            }
            return Err(Self::rej("«", sl, sc, "unterminated guillemet"));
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
    let (mut sc, mut exp_attr, mut attr_d, mut ctx, mut ib, mut segs) = (
        LeanScan {
            src: source,
            b: source.as_bytes(),
            pos: 0,
            line: 1,
            col: 1,
        },
        false,
        0usize,
        StmtCtx::None,
        Vec::<usize>::with_capacity(16),
        Vec::<&str>::with_capacity(4),
    );
    let chk_ns = |norm: &[&str], segs: &[&str], l, c, v| -> Result<(), ReleaseDenial> {
        ensure_err!(
            !(matches!(norm.first(), Some(&"Lean" | &"IO"))
                || (norm.len() >= 2 && norm[0] == "System" && norm[1] == "IO")),
            LeanScan::rej(&segs.join("."), l, c, v)
        );
        Ok(())
    };
    while sc.pos < sc.b.len() {
        let ch = sc.b[sc.pos];
        if ch.is_ascii_whitespace() {
            sc.bump();
            continue;
        } else if ch == b'-' && sc.peek(1) == Some(b'-') {
            while sc.pos < sc.b.len() && sc.b[sc.pos] != b'\n' {
                sc.bump();
            }
            continue;
        } else if ch == b'/' && sc.peek(1) == Some(b'-') {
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
                    LeanScan::rej(&format!("#{seg}"), sl, cc, "meta/IO command")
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
            match ch {
                b'@' => exp_attr = true,
                b'[' => {
                    if exp_attr {
                        exp_attr = false;
                        attr_d = 1;
                    } else if attr_d > 0 {
                        attr_d += 1;
                    }
                }
                b']' => {
                    attr_d = attr_d.saturating_sub(1);
                    exp_attr = false;
                }
                b'{' => {
                    exp_attr = false;
                    if let Some(top) = ib.last_mut() {
                        *top += 1;
                    }
                }
                _ => {
                    exp_attr = false;
                    if let Some(top) = ib.last_mut() {
                        if *top == 0 {
                            ib.pop();
                            if sc.scan_str(true)? {
                                ib.push(0);
                            }
                        } else {
                            *top -= 1;
                        }
                    }
                }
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
            let (tdot, rskip) = (
                sc.peek(0) == Some(b'.'),
                segs.iter().take_while(|&&s| s == "_root_").count(),
            );
            let (norm, full) = (&segs[rskip..], |fb: &str| {
                if rskip > 0 || segs.len() - rskip > 1 {
                    segs.join(".")
                } else {
                    fb.to_string()
                }
            });
            match ctx {
                StmtCtx::SetOpt(ol, oc) => {
                    ctx = StmtCtx::None;
                    ensure_err!(
                        norm.first() != Some(&"debug"),
                        LeanScan::rej(
                            &format!("set_option {}", segs.join(".")),
                            ol,
                            oc,
                            "debug option"
                        )
                    );
                }
                StmtCtx::Import
                    if !(norm.len() == 1
                        && matches!(norm[0], "public" | "private" | "all" | "meta")) =>
                {
                    ctx = StmtCtx::None;
                    chk_ns(norm, &segs, tl, tc, "forbidden namespace import")?;
                }
                StmtCtx::Open(_)
                    if norm.len() == 1
                        && matches!(
                            norm[0],
                            "in" | "def"
                                | "theorem"
                                | "lemma"
                                | "private"
                                | "protected"
                                | "structure"
                                | "inductive"
                                | "class"
                                | "instance"
                                | "abbrev"
                                | "namespace"
                                | "section"
                                | "end"
                                | "set_option"
                                | "attribute"
                                | "example"
                                | "import"
                                | "variable"
                                | "universe"
                                | "mutual"
                                | "noncomputable"
                                | "open"
                                | "where"
                                | "deriving"
                        ) =>
                {
                    ctx = StmtCtx::None
                }
                StmtCtx::Open(first) if !(first && norm == ["scoped"]) => {
                    ctx = StmtCtx::Open(false);
                    chk_ns(norm, &segs, tl, tc, "forbidden namespace open")?;
                }
                _ => {}
            }
            if let Some(&last) = norm.last() {
                ensure_err!(
                    !((attr_d > 0
                        && matches!(
                            last,
                            "extern"
                                | "csimp"
                                | "implemented_by"
                                | "command_elab"
                                | "term_elab"
                                | "macro"
                                | "tactic"
                                | "simproc"
                                | "builtin_simproc"
                                | "builtin_command_elab"
                                | "builtin_term_elab"
                                | "builtin_macro"
                                | "builtin_tactic"
                                | "elab"
                                | "app_unexpander"
                                | "delab"
                        ))
                        || matches!(
                            last,
                            "sorry"
                                | "sorryAx"
                                | "admit"
                                | "native_decide"
                                | "bv_decide"
                                | "implemented_by"
                                | "ofReduceBool"
                                | "ofReduceNat"
                                | "trustCompiler"
                                | "run_cmd"
                                | "run_tac"
                                | "initialize"
                                | "builtin_initialize"
                        )),
                    LeanScan::rej(&full(last), tl, tc, "forbidden attribute/construct")
                );
            }
            if norm.len() == 1 {
                let w = norm[0];
                ensure_err!(
                    !((w == "IO" && (tdot || rskip > 0))
                        || matches!(
                            w,
                            "axiom"
                                | "unsafe"
                                | "partial"
                                | "opaque"
                                | "macro"
                                | "macro_rules"
                                | "elab"
                                | "elab_rules"
                                | "syntax"
                                | "declare_syntax_cat"
                        )),
                    LeanScan::rej(
                        &full(if w == "IO" { "IO." } else { w }),
                        tl,
                        tc,
                        "forbidden construct"
                    )
                );
                exp_attr = rskip == 0 && w == "attribute";
                if rskip == 0 {
                    match w {
                        "set_option" => ctx = StmtCtx::SetOpt(tl, tc),
                        "import" => ctx = StmtCtx::Import,
                        "open" => ctx = StmtCtx::Open(true),
                        _ => {}
                    }
                }
            } else {
                exp_attr = false;
                ensure_err!(
                    !(norm.len() >= 2
                        && (norm[0] == "IO"
                            || (norm[0] == "System" && norm[1] == "IO")
                            || (norm[0] == "Lean" && matches!(norm[1], "Meta" | "Elab" | "Core")))),
                    LeanScan::rej(&segs.join("."), tl, tc, "forbidden IO/Lean escape")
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
        LeanScan::rej("s!\"", sc.line, sc.col, "unterminated interpolated string")
    );
    let mut h = blake3::Hasher::new();
    h.update(OPTB_PREFLIGHT_DIGEST_DOMAIN.as_bytes());
    h.update(&[0]);
    h.update(&(source.len() as u64).to_le_bytes());
    h.update(source.as_bytes());
    let digest = *h.finalize().as_bytes();
    Ok(PreflightReport {
        checked_bytes: source.len(),
        line_count: source.lines().count(),
        preflight_blake3: encode_hex32(&digest),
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
    fn audit_meta(
        p: &Path,
        len: u64,
        strict_unix: Option<(u64, u64)>,
    ) -> Result<fs::Metadata, ReleaseDenial> {
        let m = fs::symlink_metadata(p)
            .map_err(|e| deny("E_OPTB_SEALED_EXPORT_TAMPERED", format!("lstat: {e}")))?;
        let mut ok = !m.file_type().is_symlink() && m.file_type().is_file() && m.len() == len;
        #[cfg(unix)]
        if let Some((dev, ino)) = strict_unix {
            ok = ok && m.dev() == dev && m.ino() == ino && (m.mode() & 0o777) == 0o400;
        }
        #[cfg(not(unix))]
        let _ = strict_unix;
        ok.then_some(m).ok_or_else(|| {
            deny(
                "E_OPTB_SEALED_EXPORT_TAMPERED",
                "sealed export audit failed",
            )
        })
    }
    pub fn path_verified(&self) -> Result<&Path, ReleaseDenial> {
        #[cfg(unix)]
        let s = Some((self.dev, self.ino));
        #[cfg(not(unix))]
        let s = None;
        let _ = Self::audit_meta(&self.path, self.byte_len, s)?;
        Ok(&self.path)
    }
    pub fn open_verified(&self) -> Result<fs::File, ReleaseDenial> {
        fs::File::open(self.path_verified()?)
            .map_err(|e| deny("E_OPTB_SEALED_EXPORT_TAMPERED", format!("open: {e}")))
    }
    getters!(copy export_blake3: [u8; 32]; copy byte_len: u64;);
    pub(super) fn from_reader<R: Read>(
        mut reader: R,
        max_bytes: usize,
    ) -> Result<Self, ReleaseDenial> {
        let dir = EphemeralPrivateDir::create("sealed-export")?;
        let path = dir.path().join("export.ndjson");
        let mut tee = TeeHash {
            w: BufWriter::with_capacity(
                64 << 10,
                fs::OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(&path)
                    .map_err(|e| setup_err(format!("create sealed export: {e}")))?,
            ),
            h: blake3::Hasher::new(),
            n: 0,
            max: max_bytes as u64,
            over: false,
        };
        if let Err(e) = std::io::copy(&mut reader, &mut tee) {
            return Err(if tee.over {
                deny(
                    "E_OPTB_EXPORT_QUOTA_EXCEEDED",
                    format!("export stream exceeded {max_bytes} bytes"),
                )
            } else {
                deny(
                    "E_OPTB_SANDBOX_ESCAPE_OR_FAILED",
                    format!("stream export: {e}"),
                )
            });
        }
        tee.flush().map_err(|e| setup_err(format!("flush: {e}")))?;
        let (byte_len, export_blake3) = (tee.n, *tee.h.finalize().as_bytes());
        drop(tee);
        ensure_err!(
            byte_len != 0,
            deny("E_OPTB_EXPORT_INVALID", "Option B export NDJSON is empty")
        );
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
    expected_name: &str,
    max_bytes: u64,
    size_err: &'static str,
    lbl: &str,
) -> Result<PathBuf, ReleaseDenial> {
    let (cross, mut found) = (
        |m: String| deny("E_OPTB_FORBIDDEN_CROSSING_ARTIFACT", m),
        None,
    );
    for er in fs::read_dir(dir).map_err(|e| cross(format!("read {lbl}: {e}")))? {
        ensure_err!(found.is_none(), cross(format!("{lbl} > 1 file")));
        let entry = er.map_err(|e| cross(format!("iter {lbl}: {e}")))?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)
            .map_err(|e| cross(format!("lstat `{}`: {e}", path.display())))?;
        ensure_err!(
            !meta.file_type().is_symlink()
                && meta.file_type().is_file()
                && entry.file_name().to_str() == Some(expected_name),
            cross(format!("forbidden entry in {lbl}"))
        );
        ensure_err!(
            meta.len() <= max_bytes,
            deny(size_err, format!("`{expected_name}` > {max_bytes}"))
        );
        found = Some(path);
    }
    found.ok_or_else(|| {
        deny(
            "E_OPTB_SANDBOX_ESCAPE_OR_FAILED",
            format!("{lbl} missing `{expected_name}`"),
        )
    })
}
pub fn validate_crossing_output_dir(
    crossing_dir: &Path,
    max_export_bytes: usize,
) -> Result<Vec<u8>, ReleaseDenial> {
    let (p, mut raw) = (
        audit_single_regular_file_dir(
            crossing_dir,
            "export.ndjson",
            max_export_bytes as u64,
            "E_OPTB_EXPORT_QUOTA_EXCEEDED",
            "sandbox crossing dir",
        )?,
        Vec::new(),
    );
    fs::File::open(&p)
        .map_err(|e| deny("E_OPTB_FORBIDDEN_CROSSING_ARTIFACT", format!("open: {e}")))?
        .take(max_export_bytes as u64 + 1)
        .read_to_end(&mut raw)
        .map_err(|e| deny("E_OPTB_FORBIDDEN_CROSSING_ARTIFACT", format!("read: {e}")))?;
    ensure_err!(
        raw.len() <= max_export_bytes,
        deny(
            "E_OPTB_EXPORT_QUOTA_EXCEEDED",
            format!("export.ndjson > {max_export_bytes} B")
        )
    );
    (!raw.is_empty())
        .then_some(raw)
        .ok_or_else(|| deny("E_OPTB_EXPORT_INVALID", "empty export.ndjson"))
}
fn is_resource_limit_exit(ec: Option<i32>, diag: &str) -> bool {
    matches!(ec, Some(134 | 137 | 139 | 152 | 153)) || {
        let l = diag.to_ascii_lowercase();
        [
            "out of memory",
            "cannot allocate memory",
            "std::bad_alloc",
            "memory allocation",
            "cpu time limit",
            "file size limit",
            "maximum recursion depth",
            "deterministic timeout",
            "no space left on device",
            "too many open files",
            "resource temporarily unavailable",
            "cannot fork",
            "pthread_create",
            "failed to create thread",
            "killed",
        ]
        .iter()
        .any(|k| l.contains(k))
    }
}
fn open_seccomp_bpf_stdio(bpf: &Path) -> Result<Stdio, ReleaseDenial> {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        if !bpf.exists() {
            let cbpf = noble_pcc_elf_core::tcb_parsers::seccomp_cbpf_core::
                build_sandbox_denylist_seccomp_cbpf_bytes();
            fs::write(bpf, cbpf).map_err(|e| setup_err(format!("write bpf: {e}")))?;
            set_mode_optb(bpf, 0o400)?;
        }
        Ok(Stdio::from(
            fs::File::open(bpf).map_err(|e| setup_err(format!("open bpf: {e}")))?,
        ))
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        let _ = bpf;
        Err(deny(
            "E_OPTB_SECCOMP_UNSUPPORTED",
            "Linux x86_64 cBPF seccomp required",
        ))
    }
}
fn run_bwrap_stage(
    mut cmd: Command,
    bpf_path: &Path,
    elapsed: &mut u64,
    wall_ms: u64,
    max_out: usize,
    max_err: usize,
    export_stdout: bool,
    lbl: &str,
) -> Result<Option<SealedExportFile>, ReleaseDenial> {
    enum OutH {
        Exp(thread::JoinHandle<Result<SealedExportFile, ReleaseDenial>>),
        Diag(thread::JoinHandle<Result<(Vec<u8>, bool), std::io::Error>>),
    }
    let (drain, fail, mut child) = (
        |o: &mut Option<OutH>| match o.take() {
            Some(OutH::Exp(h)) => {
                let _ = h.join();
            }
            Some(OutH::Diag(h)) => {
                let _ = h.join();
            }
            None => {}
        },
        |m: String| deny("E_OPTB_SANDBOX_ESCAPE_OR_FAILED", m),
        cmd.stdin(open_seccomp_bpf_stdio(bpf_path)?)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| setup_err(format!("spawn {lbl}: {e}")))?,
    );
    let (so, se) = (
        child
            .stdout
            .take()
            .ok_or_else(|| setup_err("no stdout".into()))?,
        child
            .stderr
            .take()
            .ok_or_else(|| setup_err("no stderr".into()))?,
    );
    let (mut out_h, mut err_h) = (
        Some(if export_stdout {
            OutH::Exp(thread::spawn(move || {
                SealedExportFile::from_reader(so, max_out)
            }))
        } else {
            OutH::Diag(spawn_bounded_reader(so, max_out))
        }),
        Some(spawn_bounded_reader(se, max_err)),
    );
    let status = wait_child_bounded(
        &mut child,
        elapsed,
        wall_ms,
        "E_OPTB_SANDBOX_RESOURCE_LIMIT",
        "E_OPTB_SANDBOX_ESCAPE_OR_FAILED",
        &format!("Option B {lbl}"),
        || {
            drain(&mut out_h);
            if let Some(h) = err_h.take() {
                let _ = h.join();
            }
        },
    )?;
    let (err_b, classify) = (
        join_bounded_pipe(
            err_h.take().ok_or_else(|| fail("no stderr".into()))?,
            "E_OPTB_SANDBOX_ESCAPE_OR_FAILED",
            "E_OPTB_SANDBOX_RESOURCE_LIMIT",
            lbl,
            "stderr",
            max_err,
        )
        .inspect_err(|_| drain(&mut out_h))?,
        |d: String| {
            deny(
                if is_resource_limit_exit(status.code(), &d) {
                    "E_OPTB_SANDBOX_RESOURCE_LIMIT"
                } else {
                    "E_OPTB_SANDBOX_ESCAPE_OR_FAILED"
                },
                format!("Option B {lbl} failed (exit {:?}): {d}", status.code()),
            )
        },
    );
    match out_h.take().ok_or_else(|| fail("no stdout".into()))? {
        OutH::Exp(h) => {
            let res = h.join().map_err(|_| fail(format!("{lbl} panicked")))?;
            if let Err(ref d) = res {
                if d.code == "E_OPTB_EXPORT_QUOTA_EXCEEDED" {
                    return Err(d.clone());
                }
            }
            if !status.success() {
                Err(classify(String::from_utf8_lossy(&err_b).into_owned()))
            } else {
                Ok(Some(res?))
            }
        }
        OutH::Diag(h) => {
            let out_b = join_bounded_pipe(
                h,
                "E_OPTB_SANDBOX_ESCAPE_OR_FAILED",
                "E_OPTB_SANDBOX_RESOURCE_LIMIT",
                lbl,
                "stdout",
                max_out,
            )?;
            ensure_err!(
                status.success(),
                classify(format!(
                    "{}\n{}",
                    String::from_utf8_lossy(&out_b),
                    String::from_utf8_lossy(&err_b)
                ))
            );
            Ok(None)
        }
    }
}
pub fn elaborate_and_export_in_sandbox_sealed(
    policy: &OptionBSandboxPolicy,
    tc: &PinnedToolchain,
    mod_name: &str,
    src: &str,
    roots: &[&str],
    base: Option<&Path>,
) -> Result<SealedSandboxExport, ReleaseDenial> {
    let preflight = preflight_check_option_b_lean_source(src)?;
    let OptionBSandboxPolicy {
        cpu_seconds_cap,
        address_space_bytes_cap,
        nproc_cap,
        work_tmpfs_bytes_cap,
        out_tmpfs_bytes_cap,
        wall_timeout_ms,
        max_export_bytes,
        max_diag_bytes,
        ref bwrap_bin,
        ref prlimit_bin,
        ref shell_bin,
        ref cat_bin,
    } = *policy;
    validate_safe_lean_ident(mod_name, "module name")?;
    ensure_err!(
        !mod_name.contains('.') && !roots.is_empty(),
        deny(
            "E_OPTB_INVALID_IDENTIFIER",
            "invalid module name or empty export_roots"
        )
    );
    for r in roots {
        validate_safe_lean_ident(r, "export root")?;
    }
    let canon = |p: &Path, l: &str| {
        fs::canonicalize(p)
            .map_err(|e| setup_err(format!("canonicalize {l} `{}`: {e}", p.display())))
    };
    let (c_lean, c_exp, c_base, eph) = (
        canon(tc.lean_bin(), "lean")?,
        canon(tc.leanexport_bin(), "leanexport")?,
        base.map(|d| canon(d, "base olean")).transpose()?,
        EphemeralPrivateDir::create("sandbox")?,
    );
    let (bin_dir, in_dir, work_dir) = (
        c_lean
            .parent()
            .ok_or_else(|| setup_err("lean no parent".into()))?,
        create_private_subdir(eph.path(), "input", 0o700)?,
        create_private_subdir(eph.path(), "work", 0o700)?,
    );
    let (sysroot, src_file) = (
        bin_dir
            .parent()
            .ok_or_else(|| setup_err("lean no sysroot".into()))?,
        in_dir.join(format!("{mod_name}.lean")),
    );
    verify_base_stage_permissions(BASE_STAGE_DIR_MODE, BASE_STAGE_FILE_MODE)
        .map_err(|c| setup_err(format!("Verus base stage perms (code {c})")))?;
    fs::write(&src_file, src.as_bytes()).map_err(|e| setup_err(format!("stage lean: {e}")))?;
    set_mode_optb(&src_file, BASE_STAGE_FILE_MODE)?;
    set_mode_optb(&in_dir, BASE_STAGE_DIR_MODE)?;
    use noble_pcc_elf_core::tcb_parsers::base_olean_stage_core::{
        validate_sandbox_lean_path_order, LeanPathEntryKind as K,
    };
    let (lp, kinds): (&str, &[K]) = if c_base.is_some() {
        ("/base:/work", &[K::StagedBaseDir, K::OutOleanDir])
    } else {
        ("/work", &[K::OutOleanDir])
    };
    validate_sandbox_lean_path_order(c_base.is_some(), kinds)
        .map_err(|e| setup_err(format!("LEAN_PATH: {e:?}")))?;
    let base_bit = if c_base.is_some() {
        SANDBOX_MOUNT_BASE
    } else {
        0u32
    };
    let bpf_len = noble_pcc_elf_core::tcb_parsers::seccomp_cbpf_core::
        build_sandbox_denylist_seccomp_cbpf_bytes()
    .len();
    let w1 = verify_sandbox_policy_witness(
        true,
        true,
        true,
        true,
        0,
        true,
        bpf_len,
        SANDBOX_MOUNT_NIX_STORE | SANDBOX_MOUNT_IN | base_bit,
        SANDBOX_MOUNT_WORK | SANDBOX_MOUNT_TMP,
        c_base.is_some(),
        cpu_seconds_cap,
        address_space_bytes_cap,
        nproc_cap,
        work_tmpfs_bytes_cap,
        out_tmpfs_bytes_cap,
        wall_timeout_ms,
        max_export_bytes,
        *preflight.preflight_blake3(),
    )
    .map_err(|c| {
        deny(
            "E_OPTB_INVALID_POLICY",
            format!("Verus stage-1 sandbox policy rejected (code {c})"),
        )
    })?;
    let w2 = verify_sandbox_policy_witness(
        true,
        true,
        true,
        true,
        0,
        true,
        bpf_len,
        SANDBOX_MOUNT_NIX_STORE | SANDBOX_MOUNT_WORK | base_bit,
        SANDBOX_MOUNT_OUT | SANDBOX_MOUNT_TMP,
        c_base.is_some(),
        w1.cpu_seconds_cap(),
        w1.address_space_bytes_cap(),
        w1.nproc_cap(),
        w1.work_tmpfs_bytes_cap(),
        w1.out_tmpfs_bytes_cap(),
        w1.wall_timeout_ms(),
        w1.max_export_bytes(),
        w1.custody_blake3(),
    )
    .map_err(|c| {
        deny(
            "E_OPTB_INVALID_POLICY",
            format!("Verus stage-2 sandbox policy rejected (code {c})"),
        )
    })?;
    let (bpf, tmp_cap, mut elapsed_ms, prl) = (
        eph.path().join("seccomp.bpf"),
        w1.work_tmpfs_bytes_cap().clamp(1 << 20, 64 << 20),
        0u64,
        |fsz: u64| {
            [
                format!("--cpu={}", w1.cpu_seconds_cap()),
                format!("--as={}", w1.address_space_bytes_cap()),
                format!("--fsize={fsz}"),
                format!("--nproc={}", w1.nproc_cap()),
                "--nofile=256".into(),
                "--".into(),
            ]
        },
    );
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
        .arg("/in")
        .arg("--bind")
        .arg(&work_dir)
        .arg("/work")
        .arg("--")
        .arg(prlimit_bin)
        .args(prl(w1.work_tmpfs_bytes_cap()))
        .arg(&c_lean)
        .args(["-j", "1", "-R", "/in", "-o"])
        .arg(format!("/work/{mod_name}.olean"))
        .arg(format!("/in/{mod_name}.lean"));
    let _ = run_bwrap_stage(
        cmd1,
        &bpf,
        &mut elapsed_ms,
        w1.wall_timeout_ms(),
        max_diag_bytes,
        max_diag_bytes,
        false,
        "stage-1 untrusted lean",
    )?;
    let olean_path = audit_single_regular_file_dir(
        &work_dir,
        &format!("{mod_name}.olean"),
        w1.work_tmpfs_bytes_cap(),
        "E_OPTB_SANDBOX_RESOURCE_LIMIT",
        "stage-1 work dir",
    )?;
    set_mode_optb(&olean_path, BASE_STAGE_FILE_MODE)?;
    set_mode_optb(&work_dir, BASE_STAGE_DIR_MODE)?;
    let mut cmd2 = mk_bwrap();
    let fsize_cap = (w2.max_export_bytes() as u64)
        .saturating_add(1)
        .max(64 << 20);
    let export_script = concat!(
        "exec </dev/null; exp_bin=\"$1\"; cat_bin=\"$2\"; mod=\"$3\"; shift 3; ",
        "\"$exp_bin\" \"$mod\" -- \"$@\" > /out/export.ndjson; ",
        "\"$cat_bin\" /out/export.ndjson",
    );
    cmd2.arg("--ro-bind")
        .arg(&work_dir)
        .arg("/work")
        .arg("--size")
        .arg(w2.out_tmpfs_bytes_cap().to_string())
        .args(["--tmpfs", "/out", "--"])
        .arg(prlimit_bin)
        .args(prl(fsize_cap))
        .arg(shell_bin)
        .args(["-eu", "-c", export_script, "optb-export"])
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
            max_diag_bytes,
            true,
            "stage-2 pinned leanexport",
        )?
        .ok_or_else(|| {
            deny(
                "E_OPTB_SANDBOX_ESCAPE_OR_FAILED",
                "stage-2 unexpected stdout",
            )
        })?,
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
) -> Result<SandboxExportBytes, ReleaseDenial> {
    let SealedSandboxExport {
        sealed,
        elapsed_ms,
        preflight,
    } = elaborate_and_export_in_sandbox_sealed(policy, tc, mod_name, src, roots, base)?;
    let (export_blake3, mut raw_ndjson) = (
        sealed.export_blake3(),
        Vec::with_capacity(
            usize::try_from(sealed.byte_len())
                .map_err(|_| deny("E_OPTB_SEALED_EXPORT_TAMPERED", "size ovf"))?,
        ),
    );
    sealed
        .open_verified()?
        .read_to_end(&mut raw_ndjson)
        .map_err(|e| deny("E_OPTB_SEALED_EXPORT_TAMPERED", format!("read: {e}")))?;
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
const OPTB_PROTECTED_NOBLE_NAMESPACES: &[&str] = &[
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64MemEqSem",
    "X86_64CksumSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64ContractSwapSem",
    "X86_64StoreWorldSem",
    "X86_64RegAllocSem",
    "X86_64RegAllocLinkedSem",
    "X86_64RegAllocSuperoptSem",
    "X86_64HardeningSem",
    "NobleRfc8439Sem",
    "NobleAuthorityInterfaceSem",
    "NobleComposedNvmeAuthE2E",
    "NobleNvmeQueueReflectiveSem",
    "NobleOptionBTactics",
];
const OPTB_PROTECTED_PRELUDE_NAMESPACES: &[&str] = &[
    "Init",
    "Std",
    "Lean",
    "Eq",
    "Nat",
    "Bool",
    "And",
    "Exists",
    "False",
    "True",
    "Iff",
    "LE",
    "LT",
    "GT",
    "GE",
    "Decidable",
    "BEq",
    "BitVec",
    "UInt8",
    "UInt16",
    "UInt32",
    "UInt64",
    "Fin",
    "List",
    "Array",
    "Prod",
    "String",
    "Option",
    "Char",
    "ByteArray",
    "Subtype",
    "Membership",
    "Unit",
    "PUnit",
    "Empty",
    "Add",
    "Sub",
    "Mul",
    "Div",
    "Mod",
    "HAdd",
    "HSub",
    "HMul",
    "HDiv",
    "HMod",
    "Append",
    "HAppend",
    "OfNat",
    "Not",
    "Or",
    "Ne",
    "instLENat",
    "instLTNat",
    "instHAdd",
    "instHSub",
    "instHMul",
    "instHDiv",
    "instHMod",
    "instSubNat",
    "instMulNat",
    "instHAppendOfAppend",
    "List.instAppend",
    "UInt8.instOfNat",
    "instOfNatNat",
    "instDecidableEqNat",
    "instDecidableEqBool",
    "instBEqOfDecidableEq",
    "propext",
    "Classical",
    "Nonempty",
    "Quot",
    "Quotient",
    "Int",
    "USize",
    "ISize",
    "Int8",
    "Int16",
    "Int32",
    "Int64",
    "HEq",
    "PProd",
    "Sigma",
    "PSigma",
    "Sum",
    "GetElem",
    "ShiftLeft",
    "HShiftLeft",
    "ShiftRight",
    "HShiftRight",
    "AndOp",
    "HAnd",
    "OrOp",
    "HOr",
    "XorOp",
    "HXor",
    "Pow",
    "HPow",
    "Neg",
    "DecidableEq",
    "instAddNat",
    "instOfNat",
    "instHShiftLeft",
    "instHShiftRight",
    "instHAnd",
    "instHOr",
    "instHXor",
    "instHPow",
    "instNegInt",
    "instLEInt",
    "instLTInt",
    "instDecidableEqBitVec",
    "instOfNatBitVec",
    "Inhabited",
    "PLift",
    "ULift",
    "PSum",
    "PEmpty",
];
const PINNED_OPTB_STORE_WORLD_REQUIRED_DECLS: &[(&str, &str)] = &[
    (
        "X86_64StoreWorldSem.StoreWorldProg",
        "9f6a74a8445db2806f353562d144ff2194856e0ff37a47fc0e087091489166de",
    ),
    (
        "X86_64StoreWorldSem.StoreWorldStmt",
        "9d5f7736e332cebca6d135d514116b317801b277848d492020f79ba859382974",
    ),
    (
        "X86_64StoreWorldSem.StoreWorldEntryPre",
        "708a5e1d958a99da4c3bb293f128e782388ea78ae55cff7619c0885ca1cb4842",
    ),
    (
        "X86_64StoreWorldSem.SWEntryPreSat",
        "a9751b443d845326b5d6bcc3e4eaaa02c6113cceb53e89df0d6bdd454c386db3",
    ),
    (
        "X86_64StoreWorldSem.evalStoreWorldProg",
        "430e492429fa817ea52485a745af4a9197ca53504dfedba2f821fb284809af4f",
    ),
    (
        "X86_64StoreWorldSem.swStepBound",
        "4ef6200b28bb3e0a92624f52ecbda504157df0aac1b38db29deb6f8577fef6b1",
    ),
    (
        "X86_64CallLinkSem.CallLinkState",
        "f9835426bb424a90a8c6927b0322ece9825c5060a7a00c0d560e1a4b627bfca7",
    ),
    (
        "X86_64CallLinkSem.LinkedCallee",
        "c25fc50772083b88445817361025a1890fe1c1fc4c8b850b927904d49df7063a",
    ),
    (
        "X86_64CallLinkSem.initCallLinkState",
        "b669c069b19a6e425eabae40192cd4e398e9847cad824330de6cac84a99d6e9d",
    ),
    (
        "X86_64CallLinkSem.CallerSavedHavoc",
        "0cec742a409f1bdf30f8532049ff540c3bfa2b6facb43732fe0ebadae9b88f7b",
    ),
    (
        "X86_64CallLinkSem.StackMemDisjoint",
        "8642c41cbc983f9345e2b5ab2afe611886a5f98924011ee54b762427abfceb2c",
    ),
    (
        "X86_64MemSem.MemAbiInitState",
        "6a2a72e9f3a420353ec616f43908abf12470d641b974188ec89f92de79cc5311",
    ),
    (
        "NobleMemSem.memFramePreserved",
        "1f5bb14864288ff3f8a53946c6ba6e1f78ae72e46868cdd646a6cbca47498eb3",
    ),
    (
        "NobleMemSem.MemRange",
        "68535563f3e2c2ae2637ac62ad6de599af151f156ebdde2e734c36b2d887ffde",
    ),
    (
        "NobleMemSem.Mem",
        "cbeefbe9e17c94895ef204c8e3f097b18af42330361e01191ea5af15c3a1d5e2",
    ),
];
const PINNED_OPTB_STORE_WORLD_ALLOWED_DECLS: &[(&str, &str)] = &[
    (
        "X86_64StoreWorldSem.validateStoreWorldLinked",
        "c8ddab38bce5373fe8989429944c15a653879d468bbc1eb1326cfbfc3419761c",
    ),
    (
        "X86_64StoreWorldSem.validateStoreWorldLinked_sound",
        "eecad168b888b5dd163e20daf0b19683a2b3ee51b5f2c44ca1176823e2af2b0c",
    ),
    (
        "X86_64StoreWorldSem.ExecStoreWorldLinked",
        "b60cd471555abe7f67f3154d47b4ce8c9f854ddb8a40364ebd7de1f81cb34b4d",
    ),
    (
        "X86_64StoreWorldSem.ExecStoreWorldLinkedWithRes",
        "e0247816eb4a48a2d7ae29c9545c2646cddfa5e4cc2e2ac0c29fc3aff2a30022",
    ),
    (
        "X86_64StoreWorldSem.swInclusiveStepBound",
        "f2bed6d8afb527a2324d026265a36818455feac1bacb4961d59b2380c3df29e0",
    ),
    (
        "X86_64StoreWorldSem.validateStoreWorldLinked_inclusive_sound",
        "98d5e1607e8883a2348cc01b79489184986c36d63059839e942b154ecc0b53e1",
    ),
    (
        "X86_64CallLinkSem.rfc1071_cksum_u8_callee_sound",
        "627278539d916553e45e110b4d001cb2766844973eca682a6ed87e6efe935bf2",
    ),
    (
        "X86_64CallLinkSem.rfc1071_cksum_u8_resource_sound",
        "c3a7e77a1577f52ccecb81b97a464803c96acfbaeafa197b888441f47f90bdda",
    ),
    (
        "X86_64CallLinkSem.rfc1071_frame_preserving",
        "0d425f203fb6e14862401f43f63cbe977ed13c57ab28660f015f1a3ea20b2667",
    ),
    (
        "X86_64CallLinkSem.fnv1a_hash_u8_callee_sound",
        "78d719c21642fa31a23bb6dd3b902677186f8736264c1050768999201fa21b0a",
    ),
    (
        "X86_64CallLinkSem.fnv1a_hash_u8_resource_sound",
        "d21960840c43f8fe822a4cc7330c184f4e28f57848e73291adc4df7a110fe398",
    ),
    (
        "X86_64CallLinkSem.fnv1a_frame_preserving",
        "2f0c6377a1b544f563d350f95b57024eea6678ab7f5b2195979a05632b71d15f",
    ),
    (
        "X86_64CallLinkSem.bytes_eq_avx512_callee_sound",
        "db53b2d4e3633d7fcaf14b58cff44f1b4ff8fe60ef665ed19fb75af4dee3e255",
    ),
    (
        "X86_64CallLinkSem.bytes_eq_avx512_resource_sound",
        "a96184188622df87f6c38357a647d7097af9b982216bc35689450ad8e5b1c1d1",
    ),
    (
        "X86_64CallLinkSem.bytesEq_frame_preserving",
        "0410674cf224779e720b05e8833b30b24d1340323fb7707f98f7aeb5ab3e307b",
    ),
    (
        "X86_64CallLinkSem.resp_index_lf_avx512_callee_sound",
        "a39b4e9365a80f67c411eb6de66f12f279307b1d296e0fd72e1b73557b436dbc",
    ),
    (
        "X86_64CallLinkSem.resp_index_lf_avx512_resource_sound",
        "f290b594d2b29f08e3e56555749bbda9af49476457c6be38afdd1f836080e22a",
    ),
    (
        "X86_64ContractSwapSem.byteClassScannerContract",
        "f37e4d5337cf26b5097912dd9a79a2c7091cf7cc4f2ad399cfb836d0af9da27e",
    ),
    (
        "X86_64ContractSwapSem.byteClassScanner_frame_preserving",
        "1d3c6a20e1b93a7aa542952e133afe78ce2abc1b5ed7dc07691df834c0872df4",
    ),
    (
        "X86_64ContractSwapSem.execK1Avx2Callee",
        "707a608d2d450111dd17d763d753800c86707b6bacb6b878c65f2c32587e5747",
    ),
    (
        "X86_64ContractSwapSem.execK1Avx2PeakStack",
        "e049ed000d812a561b35abdc84c49ae2c1f316817ba4a065cb5e3bbbf70575d6",
    ),
    (
        "X86_64ContractSwapSem.k1_avx2_callee_sound",
        "18dbb5a9ad5b0aeed77125e7114245e2a634fa7d0488943c0fffb350b953e90b",
    ),
    (
        "X86_64ContractSwapSem.k1_avx2_resource_sound",
        "c43ad5216cd244e2f9ff71947629d6485cbb31906e6943347926a1a51a29c09a",
    ),
    (
        "X86_64StoreWorldSem.checkStoreWorldSafe",
        "1db7b302111ef5acba95b8dcb543c263c56dc0addb9345a510645dd718c2dcf8",
    ),
    (
        "X86_64StoreWorldSem.checkStoreWorldSafe_sound",
        "a7ba6bcd1e20dc36fb6d6f037454e6c33637625ccd81d7952e222d97c4d25459",
    ),
    (
        "X86_64StoreWorldSem.checkStoreWorldSafeWithCallees",
        "a8f23e14474b58e0af1a8944213831026d662618dc847f277e67aec2e9077749",
    ),
    (
        "X86_64StoreWorldSem.checkStoreWorldSafeWithCallees_sound",
        "e147f00361bd4431d35413220167b6267f9b2839db2d8aac4687a7340189d1f0",
    ),
    (
        "X86_64StoreWorldSem.swStaticStackBound",
        "f976459137c4c07dfa222651cd13ac45e1aab9fc3aae97a6207c8d20550f3d99",
    ),
    (
        "X86_64StoreWorldSem.checkSWEntryPreSat",
        "ea8140f9824ddd6d34d7d902e87a38b7ba3470376b76e99cd844f269d1d062e5",
    ),
    (
        "X86_64StoreWorldSem.checkSWEntryPreSat_sound",
        "32bab1e1490ffbece785c060efd2aad1e8ecc9d1a6f6a367d360f073a12d8ad0",
    ),
    (
        "X86_64StoreWorldSem.checkSWEntryPreSat_sound_full",
        "6bbb92561bf5354a0cd59524aabe9027f2a95ea3c7e6e0248978e8175586c966",
    ),
    (
        "X86_64StoreWorldSem.SWProgSafe",
        "bd2845735358c9ea34c9c48d3be077fad4fccfa03e655b79859dfcec0eb69313",
    ),
    (
        "X86_64StoreWorldSem.SWStmtSafe",
        "e2868b7ed6d837031e6383877d3afd76a4a210bbec7f3ae891bb1b285095bb92",
    ),
    (
        "X86_64StoreWorldSem.SWStmtSafe.eq_11",
        "9ceefb6121e63e17c33b6c7813366e18111647c5af27d6d887071438f504160c",
    ),
    (
        "X86_64StoreWorldSem.SWStmtSafe.eq_13",
        "810532f991cc79a541417e9c5dec837cd86ebd68b1c5f54a509411531e84e840",
    ),
    (
        "X86_64StoreWorldSem.evalStoreWorldStmt.eq_11",
        "9cd68b062d02a6c7fd2c3b9e95d4ae35f7d9ae0d2db0d217a492053c2ca3ed94",
    ),
    (
        "X86_64StoreWorldSem.evalStoreWorldStmt.eq_13",
        "abe3c8bf55e80f8da2d97db66567b47f6d2452310b6b81e56676dd27c2933919",
    ),
    (
        "X86_64StoreWorldSem.evalStoreWorldStmt_preserves_unwritten",
        "a1d4d59fdb8d915b5cb6df013cc301e142c7a7fac375fcc84d92af974ce2c1bf",
    ),
    (
        "NobleRfc8439Sem.chacha20Block",
        "5be8855649eec9ec6ea321a79293da2467a2f22ee133ed8cdf141db91293cd5d",
    ),
    (
        "NobleRfc8439Sem.rfc232Key",
        "b451cb2f3a87ff1e68a0a8b64bfc244009483931c4625a7805ac44644ee99c68",
    ),
    (
        "NobleRfc8439Sem.rfc232Nonce",
        "d9e0ccc533ec7b5bd9e1c9c038eb97c6fdeda0342b1ef1f4b00402306e50daf7",
    ),
    (
        "NobleRfc8439Sem.rfc232ExpectedBlock",
        "20a74ed5d260f6d5b08d92d53d31ed09c6fb57c83868dd0a4eb54285000d7685",
    ),
    (
        "NobleRfc8439Sem.rfc8439_2_3_2_chacha20_block_vector",
        "82d842356d1d05b2f96fe966baf70eeef01fee36a3f4feb9e0f98cb7550fa87a",
    ),
    (
        "NobleOptionBTactics.NobleNonVacuous",
        "bd04892608699b35fd63bee93efae82af21661d68ff9ab12ebdb0ca3d6dc8341",
    ),
    (
        "NobleOptionBTactics.noble_nonvacuous_of_witness",
        "12b39de536079434f9285927176c462d68b6212cd84ac38ccae19456b1b153f3",
    ),
    (
        "X86_64MemSem.emptyMem",
        "2286df73d0de2e3c2fe113f35576880db1693e328b8a318246947dd6f35b847e",
    ),
];
const PINNED_OPTB_LEAN435_CORE_PRELUDE_DECLS: &[(&str, &str)] = &[
    (
        "Eq",
        "945d1607787fa271f4eeef336afabd16d742a15e07632252eaf1f8fa2de0da95",
    ),
    (
        "Nat",
        "bea733e6bc14982770a0dfb11462aa0b55009622b17e200c6582b0a886e208a8",
    ),
    (
        "Nat.add",
        "2ef23ffc0045c2c6afe85da5eab6d185bdaf8b4e89a52f7f4cc67c5e2c9b34a4",
    ),
    (
        "Bool",
        "50fe9bbc19e652adade4e56f1940d8d1b02c5013c4efb81a72e5a5ba7d539ac1",
    ),
    (
        "And",
        "1f1420e1f2b95e47a663dacfdfe1e3603ef47480bdf24fd9b65510be1ccb07a8",
    ),
    (
        "Exists",
        "07c5f5a3730a527ccc19c6b88e745ebebc926827e8ff526795a87df74344deeb",
    ),
    (
        "False",
        "3343e84e4cc611ddf3ecf4ab2d3738ac6e9b6e5c21bd94c6aed2b4f1468b131c",
    ),
    (
        "True",
        "8905b50c4783252bbc313160007d420e43debbdf6544005837fe94dc9be7c651",
    ),
    (
        "LE",
        "25e251b1929487d076ca78d84276f6559948805997d8d7da18a5cf20683872af",
    ),
    (
        "LE.le",
        "7cda5beb8784396ab2d81a60abdeddd4469d2788af10817fd3c7587991724a8c",
    ),
    (
        "BitVec",
        "c0d32588abb9a940fd060cb45e99cb0266afce05f303761bcdf2ee196057a80b",
    ),
    (
        "UInt8",
        "bb7a6bbdd5f7058c7eaa34cbda614f2fadf0172d749490f9bd220ee3aeba339b",
    ),
    (
        "List",
        "b8f11cf61425a84fcb6e78c8216758d579d9e359ac71d8dcce36e94a21cbd9e7",
    ),
    (
        "Prod",
        "54c90dc6558f560a214ba0362e95b044057fc9d6bb188c6e27c662d3f5eab85a",
    ),
    (
        "String",
        "14b9b78e8ed55206dcd9c74211ff941b7564eca32f4de2a7a9c8c8e95244e4cc",
    ),
    (
        "List.flatten",
        "e90914fa03b1be5762132c17754bc9b440a3c1689e75df322fe3881946dc41ee",
    ),
    (
        "OfNat.ofNat",
        "df93aaa019556a5672088fe3b5df9da8207ed062729db9aea03e95aba153c982",
    ),
    (
        "instOfNatNat",
        "5d9866ee98abdd0ad2d4ec2c6c4b59c13ad03b450dbe0139f70c403e66adde05",
    ),
    (
        "UInt8.instOfNat",
        "384d81563e6ea1177cb339ed75b639514388d2265eb0b9e02b2c209c61bc55ed",
    ),
    (
        "instLENat",
        "ca72dd605ad69bc6443319944b487450c217398618c5bd004c15e3a791809640",
    ),
    (
        "HAdd.hAdd",
        "01761e4bb0c4666eaba11ce2b8731ca1591103b4b6677df0b9060e28457b8ccb",
    ),
    (
        "instHAdd",
        "e4d1cdd1ecda4590c358cfb1be449467d74ccc9a8483fe88945b75958ff381b7",
    ),
    (
        "BitVec.instAdd",
        "65ebca1a5380ad21ce1c8b5cc5ee71592f02565e4dff004991f4c09cda0ffc3a",
    ),
    (
        "BitVec.ofNat",
        "418d4535fd218d44fb9dfaa983f4f5a49de976f970e5281e15259450e5208ba5",
    ),
    (
        "BitVec.toNat",
        "f877fb06b1d69053a79f127b1c6d8db5ffee7c91e2814b8402c3467a4ddabd00",
    ),
    (
        "HMod.hMod",
        "1b171c4b3843a944d07d74e44533364a8c97d841572963be15744a8f56b8a229",
    ),
    (
        "instHMod",
        "19a38b9f046cb9f51d2fb22ba2511e0a2da5f778e33f7cef3cca2bf4ad0ca581",
    ),
    (
        "Nat.instMod",
        "6f3e218b546a31049caf7f79c5e9aa8ea47a0dfd22ad7dd269fb77d45ad54186",
    ),
    (
        "HAppend.hAppend",
        "14a2518a0aee598723f3a3f253b95e4a1b913b904ce25c80e50341d817caf765",
    ),
    (
        "instHAppendOfAppend",
        "68dafb99c9f4b2f72cdaa42ebb52c0a911a417e42d5fc78881ac0e1b00ecbfe8",
    ),
    (
        "List.instAppend",
        "c73066b3e5c251e1174ce9322050f082d945f75eb73f92c7a6e837d246eac0d1",
    ),
    (
        "Not",
        "f5a07c875fd9a8cc8e6f9b6d29617315026a443404daf9ab7ed2c7f2b6e6edc8",
    ),
    (
        "Or",
        "446d9a1e86a29552af8ca33dbb8eabe6e6c4eeb97916e4a5e702077d5087e75c",
    ),
    (
        "Ne",
        "6ff154e02978310ea4cfb4b2ef654292303f83af09072b9330510463f98a5146",
    ),
    (
        "Iff",
        "eb3e220826910cac142da7630b8d0c7de19ce6860a41feb8cdf2d83ba2937713",
    ),
    (
        "LT",
        "4d2abb8fb519f9f469aa0eedee902df17776c2f3f03c511b9baad45b33c36e40",
    ),
    (
        "LT.lt",
        "b6ab61d1a739bfc820670b304f019b73eb71fc9b021227b0510384a1c23807df",
    ),
    (
        "GT.gt",
        "c2265cc6e30ab1458909af19ab11bf9435fbd309a839ba7b4b5ba7e9bc44ec68",
    ),
    (
        "GE.ge",
        "32a08614e6399f92dfdff46fb1282f7dc3c81fb8e774b5cb555f58067ece1b23",
    ),
    (
        "Decidable",
        "7f5dab14d59be41c38643432ac52dd678a197e78930a5e1abd9067d1cc937723",
    ),
    (
        "BEq",
        "4051191f65ae88d643ffaf2e917a796735dbb9e088d80f511b1d87c39b0ec4ff",
    ),
    (
        "BEq.beq",
        "7187571aa9cde1d2e779c3f4b58b311657dab0596798a3fc8ad0272f3544dee3",
    ),
    (
        "Sub",
        "b404bc786199177b16b37dd53d77e2181366769797180c6a4425ddf4ac451e95",
    ),
    (
        "Sub.sub",
        "0252c7bf85edc46c07c446357fa3f3a7b0833af99535d746b4d14230ecf4c1e4",
    ),
    (
        "HSub",
        "ff151c79c97713c40e263d08c2f0e2f1515e179a212cb274ee28e3b168a3aec2",
    ),
    (
        "HSub.hSub",
        "6c6b43655ec38b6c99f43cd060b894d6d74eb43947f0d5607911a64028f672ff",
    ),
    (
        "HMul",
        "35b05beacf3c5591c9ce8bd928ce5d37b230092048fb815b7b8889f02aed4dbf",
    ),
    (
        "HMul.hMul",
        "6e4f5ee4267e81713c8eb217b5125bd2911e32846d1ebdfcb255d0f167cd5ab2",
    ),
    (
        "HDiv",
        "a2eaaa2c09723d7e2afd3e8d16f1bea48fc370aa38a5ce380a37653c7b4b170b",
    ),
    (
        "HDiv.hDiv",
        "44a0365a8cf684086cf7ffa3e3bb8eee85f6673a7a1eb2704791ee43b8a4f4f4",
    ),
    (
        "Subtype",
        "0c95911f8ffa63f2c48bdb9268a1a8ead6ce98b83b1a59c75387f028d2072ef1",
    ),
    (
        "Membership",
        "cc5c9be1dc9574213c5a01e914d8baa48866a293fe40e70c3fb3a4df23f4e2a1",
    ),
    (
        "Unit",
        "5d8e7229f0bca92b3471e33a81a47a97700e4e6aaf044f93f6977043ac8458d5",
    ),
    (
        "PUnit",
        "3f59ba81f4936db933c34589724ac7c4e2eaefea1a527cadb537b7744f306e88",
    ),
    (
        "Empty",
        "bd1f9ac873d5f250f08c9bc811d0ff1d3d7bc25a5f9f59c4e7eb4fffae0e809b",
    ),
    (
        "UInt16",
        "b30b690ab02de35d9dcacaf4b0a5fa8c39521311f172f18df562261e64300a0d",
    ),
    (
        "UInt32",
        "09ed4aeb2f9252978f3e2513d574afe304183a7af4e004de09db49a243ac2084",
    ),
    (
        "UInt64",
        "9a4b6abf1e33047436ed382f75b7b3750eb6dbec65e7d5e811d39489304ab6c9",
    ),
    (
        "Fin",
        "ecbc24b8939eb4b7f4736b7e24cd1709802269d7b4ec56ef950811b08a688e05",
    ),
    (
        "Array",
        "8374e667f42c67545a813821bac539963a5c67dd8182be3a9421ba24211e3e6f",
    ),
    (
        "Option",
        "42dd580a95c6a7203648f8bc87e3d10f5520ba5380fd0ce6fb208144736a4663",
    ),
    (
        "Char",
        "eafb94f98bb9dbec460a3fb0be7d8349aa75b936eabfda346d74786e2fe46744",
    ),
    (
        "ByteArray",
        "1a16d8237d778329917bf9fa69cbedffd44383918cfa11ebd6b770e2c99fce2a",
    ),
    (
        "Append",
        "283df9c0494fe44da380f30a2d39c42d51ffbdd2db5ee1300a7b001c64be72fd",
    ),
    (
        "Append.append",
        "a399a143447f49ba4e3eba1109b44a51b38f7eb243e101d39a0c3c9f0b48a98f",
    ),
    (
        "HAppend",
        "a225b3e425203c704df67bbeb67e88a8053ff268dd0a3e12ca50638a2f040551",
    ),
    (
        "OfNat",
        "7f7f1e42ba61d0e98cfa30425467e7f8e3e5e678dfd3aeb79c82df74d8894127",
    ),
    (
        "List.append",
        "1d1ab23e083a71120bcd80306e5a04d0337ef736c0a303e57df93c691664aec1",
    ),
    (
        "UInt8.ofNat",
        "b0826dc8273a4ad30f908258a69529ef678a019a7338387b5e95e4878acb0763",
    ),
    (
        "UInt16.ofNat",
        "c740a4fe905ae98b6a264a60b89ba0960a5b3aa116c49c7c19a2de69a326e406",
    ),
    (
        "UInt32.ofNat",
        "aef557d6279e8ed0d55e02a94131411eacc7be1363cb291fac477bce9d0d4094",
    ),
    (
        "UInt64.ofNat",
        "68fedac755b2b7a2f16568c72dbf79b3b47571a4c4c40f54c57204be50cf8f37",
    ),
    (
        "UInt16.instOfNat",
        "9fb4a1309be9d9397a484496f016ecd35053d550b658ef38c12fc421b17c9bc1",
    ),
    (
        "UInt32.instOfNat",
        "2f04b19c2d3aece9277a0e94f08de42be91cecbf94d963d2d73c10b9a8ba9ca3",
    ),
    (
        "UInt64.instOfNat",
        "79cb1f0aee8d17ab993f08ef5d37d0426966a54f915f65aa82a75891d962d38d",
    ),
    (
        "Nat.sub",
        "f0b49ada8b62050817a861f880de3516ed3cbc48b116356393da9da915537a1c",
    ),
    (
        "Nat.mul",
        "bedeca87c295b2726147badf6544bee6240a45a0e39e30a034a17a304ed1afe3",
    ),
    (
        "Nat.div",
        "8408e42e69df226f2d4926dd6e4847516cfdd9383dd00672f90be034e0ab3a28",
    ),
    (
        "instLTNat",
        "ed0b483a8ebe77793c67be0a2f6fcd110e83726c7afd5fbd59979d2677f4a7bc",
    ),
    (
        "instHSub",
        "946975cad92b7c4fa39cf3608037bd52dc6cb3a50831c734286a504eab74acfb",
    ),
    (
        "instHMul",
        "e8adf5707d226a236f1aa00ff4385dc1a3e35028225009bf50fd01c4e270e50a",
    ),
    (
        "instHDiv",
        "2218282c9ffd618685e72658b50c730f9aaeb03ff13b02259365fa4375483c73",
    ),
    (
        "instSubNat",
        "00ea689b6ebd50371a92855e29204f434dfde04843148146247caeaf2b3d9c68",
    ),
    (
        "instMulNat",
        "24bd05c4c15e2e3d3104beb69aed68d7c5aef0319437ef72abffa776deaf87ea",
    ),
    (
        "Nat.instDiv",
        "f219fcdb04369f1395d20bdb4fb87ad52483830cf3de458dd119d3f71fc96e21",
    ),
    (
        "Add",
        "c80af0eaa58ed5625e3f9e7e9fb6f07a31a9f3d5b0ef6e5f7bce637538e9c863",
    ),
    (
        "Mul",
        "ec9f847d640986ba6b20372be83327ded7da92511a117278ba4b3b07ba9fd88d",
    ),
    (
        "Div",
        "273c99b15fd8eb4139932d3e707d4aa8fcc47124fee6e3885093eaf6f8f675b0",
    ),
    (
        "Mod",
        "6f4c3482a251b6bd8e0da57545e11ee45e8e248e556195658f5bc3df57a024e6",
    ),
    (
        "instDecidableEqNat",
        "81976310bf897b6ac1d47882a8c70c1e1f9d0f885b1eb3397ed511bad1a8c837",
    ),
    (
        "instDecidableEqBool",
        "46211e487c7645530c2766ac4261b1925eeeb18c0d1403bd4b760c9bc63e287c",
    ),
    (
        "instBEqOfDecidableEq",
        "5ed3f8eeb75fb36634a06e40340fc4c1630c76526523b10e3f9b176322133a74",
    ),
    (
        "propext",
        "77115c3787d8c188655c50822fc428375203c68a7994b0518b4647d1bda5c3b9",
    ),
    (
        "Classical.choice",
        "f80d0ef30cc631cfc657a812c49d073954afbe264276404b6cba35279cecc59e",
    ),
    (
        "Nonempty",
        "1cc5b621839bbacef01ad2a9bf787f3c7d3c0dfd769e9d5e3235604c25d39f29",
    ),
    (
        "Quot.sound",
        "336782249e69f94a59b8ce5b0764cf5586d2bad7d9e178c273aa0836f04c003c",
    ),
    (
        "Quot",
        "adb7e745394fc0b3939052eeacc2da87b0c0859a325a4b460addb711727215d4",
    ),
];
const PINNED_OPTB_NOBLE_BASE_DEFS_REQUIRED_DECLS: &[(&str, &str)] = &[
    (
        "NobleBaseDefs.Mem",
        "327516c23f4ef64edc9efdf4f32ec41caf4a9f279d2d5d4859951a786c8ab814",
    ),
    (
        "NobleBaseDefs.MemRange",
        "1f058250a86deba671c5fd84ff86c4c78d5037968f151c2c4dbfd447606017da",
    ),
    (
        "NobleBaseDefs.memFramePreserved",
        "5c057a97110ce2b9167534f5d690c78a5562e7963e7a4928a9d03170e79a4694",
    ),
    (
        "NobleBaseDefs.readU64",
        "7107b8754c93fe96159a3a9131cfa6bab37cf4d3202b7e5852870fe3b4a5d997",
    ),
    (
        "NobleBaseDefs.writeU64",
        "7de0a0eb2b1f46a09f00e3eb376c14402d6c8493d29e12ee2f98529d00628e69",
    ),
    (
        "NobleBaseDefs.StoreWorldStmt",
        "dba9ea11acfa7f9f72cf2cea4fc8137774e706cb9dd5fe36d8af451328005879",
    ),
    (
        "NobleBaseDefs.StoreWorldProg",
        "b09cc01d383887a36a177f2a0497bfa7e904fd5a5df9937d14a3a3cab3e33478",
    ),
    (
        "NobleBaseDefs.evalStoreWorldProg",
        "7520945b302f41f6b92e1cece265ac215a67210c9448424e67fad087311f94e8",
    ),
    (
        "NobleBaseDefs.StoreWorldEntryPre",
        "621c664d226153ee0ed6ab1191f48b66a074ad034f4134e06dc03d5dbf9e7f4a",
    ),
    (
        "NobleBaseDefs.SWEntryPreSat",
        "0f240e3494d2bae22f23f46f0a224d5ee148281c88754755e8f42a0e47d0768b",
    ),
    (
        "NobleBaseDefs.MemAbiInitState",
        "5e82c389ff4fb9d0b478d771c07fc4e5bf037e2c5c0a98dd7d323094e03f3f3f",
    ),
    (
        "NobleBaseDefs.EntryPreSat",
        "1045a77b250e553338b57fcdd0e5f421f82acc089665ffb954c9d354b99f9f71",
    ),
    (
        "NobleBaseDefs.StackMemDisjoint",
        "7cb874cf644b839de8f1108012d2c573ea66bb8cc97538ecb9eff3b9a9efc61d",
    ),
    (
        "NobleBaseDefs.linkTableWellFormed",
        "07b3d25f50d27b43708aec278582bcb09e363501cc7c0f4edfd37b97c037792b",
    ),
    (
        "NobleBaseDefs.mkLinkEnv",
        "d871cc4bc427c782b3cda1132dad91f63267f1aab1f60eb4c5247a914e6588d1",
    ),
    (
        "NobleBaseDefs.seqSWStmts",
        "84cefe319d9504195ba80abc03e30a6dc2b04e483e82bf1bce16e7b9b4a3bb47",
    ),
    (
        "NobleBaseDefs.condMem",
        "4eb11af92ef427628544dc350ec9cf9b98eb03288fe5de603d0e83bc51b0bffd",
    ),
    (
        "NobleBaseDefs.spanAuthorized",
        "c074ab75b0a919314ae59a6044dd7d45e97c5e566d4efe2df2437fea53453ccf",
    ),
    (
        "NobleBaseDefs.CtLeakEvent",
        "7ef26bfbffceb1552abcb99be208afafa17d8eb2849d901ee27bd7f5d2d45729",
    ),
    (
        "NobleBaseDefs.CtTrace",
        "f0734cf587fc1c2a295b21d2be0f82a696d674d780c8f1361d589c22dbc1b7e8",
    ),
    (
        "NobleBaseDefs.CtSecretIndependent",
        "185d962a4455052c922b946df6513a67874847932136c3bc379429351c06dc1b",
    ),
];
const PINNED_OPTB_NOBLE_BASE_DEFS_ALLOWED_DECLS: &[(&str, &str)] = &[
    (
        "NobleBaseDefs.evalStoreWorldStmt.eq_13",
        "ded978538288b02e0c45861038dc82206b462c109861c31a29cf120ded78bfea",
    ),
    (
        "NobleReflectiveParseByteProof.parseGate1ExecObligation",
        "c58b18b4ca106c95d4e7f3721a52608e9efa518870e3adacbaf41fd77aa82ca5",
    ),
    (
        "NobleReflectiveParseByteProof.parseGate2ExecObligation",
        "ff9534246b07fdb23338b765b48a4d3557ff1795c5a3bfd599f4758c438dc76f",
    ),
    (
        "NobleReflectiveParseByteProof.parseGatesCtObligation",
        "3044820132380469356eafa6265cfeb61c4a4dfe3eb7dd1249e476e683d3884a",
    ),
    (
        "Aarch64Blake3ByteProof.aarch64Blake3Op1Obligation",
        "9c8ca92dca370dc4680ede42b646463ca751d260a00eb3519015f69cf280c8af",
    ),
    (
        "Aarch64Blake3ByteProof.aarch64Blake3Op2Obligation",
        "255938ebc9602567bcfd729dc1dd805c7628f0f7274812ef8fd1c5c05ba1b1c2",
    ),
    (
        "Aarch64Blake3ByteProof.aarch64Blake3CtObligation",
        "d194df854ce2756d3fb55c2af771676fab1816ca25d936e46a680e6f5e02ce07",
    ),
];
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBPinnedBaseClosure {
    closure_id: &'static str,
    required_decl_digests: BTreeMap<String, [u8; 32]>,
    allowed_base_decl_digests: BTreeMap<String, [u8; 32]>,
    protected_namespace_prefixes: Vec<String>,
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
    fn from_pins(
        closure_id: &'static str,
        req: &[(&str, &str)],
        extra: &[(&str, &str)],
        extra_ns: &[&str],
    ) -> Self {
        let dec = |it: &[(&str, &str)]| {
            it.iter()
                .map(|&(n, h)| {
                    let r =
                        noble_pcc_elf_core::tcb_parsers::export_dag_parse_core::decode_hex32_nostd(
                            h.as_bytes(),
                        );
                    assert!(r.is_ok(), "compiled-in Option B pin must be 64 hex chars");
                    (n.to_string(), r.unwrap_or([0u8; 32]))
                })
                .collect::<Vec<_>>()
        };
        Self {
            closure_id,
            required_decl_digests: dec(req).into_iter().collect(),
            allowed_base_decl_digests: dec(PINNED_OPTB_LEAN435_CORE_PRELUDE_DECLS)
                .into_iter()
                .chain(dec(extra))
                .collect(),
            protected_namespace_prefixes: OPTB_PROTECTED_NOBLE_NAMESPACES
                .iter()
                .chain(extra_ns)
                .map(|&s| s.to_string())
                .collect(),
        }
    }
    pub fn closure_blake3(&self) -> [u8; 32] {
        let Self {
            closure_id,
            ref required_decl_digests,
            ref allowed_base_decl_digests,
            ref protected_namespace_prefixes,
        } = *self;
        let mut h = blake3::Hasher::new();
        h.update(b"noble-pcc-optb-base-closure/v2\0");
        h.update(closure_id.as_bytes());
        h.update(&[0]);
        for map in [required_decl_digests, allowed_base_decl_digests] {
            h.update(&(map.len() as u64).to_le_bytes());
            for (k, v) in map {
                h.update(k.as_bytes());
                h.update(&[0]);
                h.update(v);
            }
        }
        h.update(&(protected_namespace_prefixes.len() as u64).to_le_bytes());
        for p in protected_namespace_prefixes {
            h.update(p.as_bytes());
            h.update(&[0]);
        }
        *h.finalize().as_bytes()
    }
    getters!(copy closure_id: &'static str; slice protected_namespace_prefixes: String;);
    pub fn required_decl_count(&self) -> usize {
        self.required_decl_digests.len()
    }
    pub fn allowed_base_decl_count(&self) -> usize {
        self.allowed_base_decl_digests.len()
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
    deny(
        match err.code {
            E_NOSTD_OPTB_PARSE_INVALID | E_NOSTD_OPTB_INVALID_NAT_LIT => "E_OPTB_EXPORT_INVALID",
            E_NOSTD_OPTB_BASE_DIGEST_MISMATCH => "E_OPTB_UNPINNED_BASE_DECL",
            E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH => "E_OPTB_BINDING_MISMATCH",
            E_NOSTD_OPTB_STMT_MISMATCH => "E_OPTB_PROPOSITION_MISMATCH",
            other => other,
        },
        err.message,
    )
}
fn parse_dag_reader<R: Read>(reader: R) -> Result<ExportDag, ReleaseDenial> {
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
            .map_err(|e| deny("E_OPTB_EXPORT_INVALID", format!("NDJSON L{}: {e}", ln + 1)))?
            > 0
    } {
        ln += 1;
        ensure_err!(
            buf.len() <= MAX_OPTB_NDJSON_LINE_BYTES,
            deny(
                "E_OPTB_EXPORT_INVALID",
                format!("NDJSON L{ln} exceeds {MAX_OPTB_NDJSON_LINE_BYTES} byte limit")
            )
        );
        any |= dag.ingest_ndjson_line(&buf, ln).map_err(map_dag_err)?;
    }
    any.then_some(dag)
        .ok_or_else(|| deny("E_OPTB_EXPORT_INVALID", "Option B export NDJSON is empty"))
}
fn require_mono_decl<'a>(
    dag: &'a ExportDag,
    name: &str,
    want: ExportDeclKind,
    role: &str,
) -> Result<(u32, &'a ExportDecl), ReleaseDenial> {
    let (miss, poly) = if want == ExportDeclKind::Thm {
        ("E_OPTB_THEOREM_MISSING", "E_OPTB_POLYMORPHIC_THEOREM")
    } else {
        ("E_OPTB_BINDING_MISMATCH", "E_OPTB_BINDING_MISMATCH")
    };
    let key = dag
        .names()
        .lookup_dotted(name)
        .ok_or_else(|| deny(miss, format!("missing {role} `{name}`")))?;
    let decl = dag
        .get_decl(key)
        .filter(|d| d.kind == want)
        .ok_or_else(|| deny(miss, format!("missing {role} `{name}`")))?;
    decl.level_params
        .is_empty()
        .then_some((key, decl))
        .ok_or_else(|| deny(poly, format!("{role} `{name}` polymorphic")))
}
fn require_mono_def<'a>(
    dag: &'a ExportDag,
    name: &str,
    role: &str,
) -> Result<(u32, &'a ExportDecl, u64), ReleaseDenial> {
    let (k, d) = require_mono_decl(dag, name, ExportDeclKind::Def, role)?;
    Ok((
        k,
        d,
        d.value_expr.ok_or_else(|| {
            deny(
                "E_OPTB_BINDING_MISMATCH",
                format!("{role} `{name}` no value"),
            )
        })?,
    ))
}
fn is_unpinned_nonbase(dag: &ExportDag, d: u32, auth_base: &BTreeSet<u32>) -> bool {
    !auth_base.contains(&d)
        && (dag.decls().contains_key(&d)
            || !OPTB_PROTECTED_PRELUDE_NAMESPACES
                .iter()
                .any(|p| dag.names().in_protected_namespace(d, p)))
}
fn collect_nonbase_refs(
    dag: &ExportDag,
    root: u64,
    auth_base: &BTreeSet<u32>,
) -> Result<BTreeSet<u32>, ReleaseDenial> {
    let mut deps = BTreeSet::new();
    dag.collect_expr_deps_public(root, &mut deps)
        .map_err(map_dag_err)?;
    Ok(deps
        .into_iter()
        .filter(|&d| is_unpinned_nonbase(dag, d, auth_base))
        .collect())
}
pub fn compute_pinned_base_decl_digest(
    raw_ndjson: &[u8],
    decl_name: &str,
) -> Result<[u8; 32], ReleaseDenial> {
    let dag = parse_dag_reader(std::io::Cursor::new(raw_ndjson))?;
    let key = dag
        .names()
        .lookup_dotted(decl_name)
        .ok_or_else(|| deny("E_OPTB_UNPINNED_BASE_DECL", format!("`{decl_name}` absent")))?;
    Ok(dag
        .compute_transitive_decl_digest_with_detail(key, &mut ExportDeclDigestCtx::new(), 0)
        .map_err(map_dag_err)?
        .0)
}
fn optb_app_spine(mut e: &OptionBExprAst) -> (&OptionBExprAst, Vec<&OptionBExprAst>) {
    let mut args = Vec::with_capacity(16);
    while let OptionBExprAst::App(f, a) = e {
        if args.len() >= 2048 {
            break;
        }
        args.push(a.as_ref());
        e = f.as_ref();
    }
    args.reverse();
    (e, args)
}
fn optb_eq_sides(mut e: &OptionBExprAst) -> Option<(&OptionBExprAst, &OptionBExprAst)> {
    while let OptionBExprAst::ForallE { ty: _, body } = e {
        e = body;
    }
    let (h, a) = optb_app_spine(e);
    (matches!(h, OptionBExprAst::Const(n) if n == "Eq") && a.len() == 3).then(|| (a[1], a[2]))
}
pub fn optb_all_consts(expr: &OptionBExprAst, mut pred: impl FnMut(&str) -> bool) -> bool {
    let mut st = vec![expr];
    while let Some(cur) = st.pop() {
        match cur {
            OptionBExprAst::Const(n) | OptionBExprAst::ConstLevels(n, _) => {
                if !pred(n) {
                    return false;
                }
            }
            OptionBExprAst::App(f, a)
            | OptionBExprAst::Lam { ty: f, body: a }
            | OptionBExprAst::ForallE { ty: f, body: a } => st.extend([f.as_ref(), a.as_ref()]),
            OptionBExprAst::LetE { ty, val, body } => {
                st.extend([ty.as_ref(), val.as_ref(), body.as_ref()])
            }
            OptionBExprAst::Proj {
                type_name,
                idx: _,
                struct_expr,
            } => {
                if !pred(type_name) {
                    return false;
                }
                st.push(struct_expr);
            }
            OptionBExprAst::BVar(_)
            | OptionBExprAst::Sort(_)
            | OptionBExprAst::NatVal(_)
            | OptionBExprAst::StrVal(_) => {}
        }
    }
    true
}
fn extract_companion_value_bound_consts(
    ast: &OptionBExprAst,
    expected_prop: &OptionBExprAst,
    dag: &ExportDag,
    auth_base: &BTreeSet<u32>,
) -> BTreeSet<u32> {
    let (mut bound, only_base) = (BTreeSet::new(), |e: &OptionBExprAst| {
        optb_all_consts(e, |n| {
            dag.names()
                .lookup_dotted(n)
                .is_some_and(|k| !is_unpinned_nonbase(dag, k, auth_base))
        })
    });
    let mut rec = |n: &str| {
        bound.extend(
            dag.names()
                .lookup_dotted(n)
                .filter(|k| !auth_base.contains(k)),
        )
    };
    if let Some((l, r)) = optb_eq_sides(ast) {
        if let OptionBExprAst::Const(c) = l {
            if only_base(r) {
                rec(c);
            }
        } else if let OptionBExprAst::Const(c) = r {
            if only_base(l) {
                rec(c);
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
            OptionBExprAst::app(
                OptionBExprAst::Const("List.nil".into()),
                OptionBExprAst::Const("X86_64CallLinkSem.LinkEntry".into()),
            ),
            optb_app_spine(ast),
        );
        if let (true, Some((el, er)), Some((sl, sr))) = (
            matches!(h, OptionBExprAst::Const(n) if n == "And") && a.len() == 2,
            a.first().and_then(|x| optb_eq_sides(x)),
            a.get(1).and_then(|x| optb_eq_sides(x)),
        ) {
            let ((elh, ela), (erh, era), (slh, sla), (srh, sra)) = (
                optb_app_spine(el),
                optb_app_spine(er),
                optb_app_spine(sl),
                optb_app_spine(sr),
            );
            if matches!(elh, OptionBExprAst::Const(n) if n == "X86_64StoreWorldSem.evalStoreWorldProg")
                && elh == erh
                && ela.len() == 7
                && era.len() == 7
                && ela[1] == &nil
                && ela[1..] == era[1..]
                && matches!(slh, OptionBExprAst::Const(n) if n == "X86_64StoreWorldSem.swStepBound")
                && slh == srh
                && sla.len() == 3
                && sra.len() == 3
                && sla[1] == &nil
                && sla[1..] == sra[1..]
            {
                if let (OptionBExprAst::Const(c1), OptionBExprAst::Const(c2)) = (ela[0], sla[0]) {
                    if c1 == c2 && era[0] == sra[0] && only_base(era[0]) {
                        rec(c1);
                    }
                }
            }
        }
    }
    bound
}
fn verify_dag_axioms_pins_and_namespaces(
    dag: &ExportDag,
    pinned_base: &OptionBPinnedBaseClosure,
) -> Result<ExportDeclDigestCtx, ReleaseDenial> {
    let OptionBPinnedBaseClosure {
        closure_id: _,
        ref required_decl_digests,
        ref allowed_base_decl_digests,
        ref protected_namespace_prefixes,
    } = *pinned_base;
    let mut ctx = ExportDeclDigestCtx::new();
    for &ax in dag.axioms() {
        let nm = dag.names().display(ax);
        let exp = required_decl_digests
            .get(&nm)
            .or_else(|| allowed_base_decl_digests.get(&nm));
        let act = if exp.is_some() {
            dag.compute_transitive_decl_digest_with_detail(ax, &mut ctx, 0)
                .map_err(map_dag_err)?
                .0
        } else {
            [0u8; 32]
        };
        validate_permitted_axiom_and_pin(
            nm.as_bytes(),
            exp.is_some(),
            &act,
            &exp.copied().unwrap_or([0u8; 32]),
        )
        .map_err(|err| {
            if err == OptBStmtCoreError::ForbiddenAxiom {
                deny("E_OPTB_FORBIDDEN_AXIOM", format!("forbidden axiom `{nm}`"))
            } else {
                deny(
                    "E_OPTB_UNPINNED_BASE_DECL",
                    format!("permitted axiom `{nm}` Merkle digest mismatch: {err:?}"),
                )
            }
        })?;
    }
    for (req, map) in [
        (true, required_decl_digests),
        (false, allowed_base_decl_digests),
    ] {
        for (nm, exp) in map {
            let ko = dag
                .names()
                .lookup_dotted(nm)
                .filter(|k| dag.decls().contains_key(k));
            let act = match ko {
                Some(k) => {
                    dag.compute_transitive_decl_digest_with_detail(k, &mut ctx, 0)
                        .map_err(map_dag_err)?
                        .0
                }
                None => [0u8; 32],
            };
            validate_pinned_base_decl_digest(req, ko.is_some(), &act, exp).map_err(|err| {
                deny(
                    "E_OPTB_UNPINNED_BASE_DECL",
                    format!("base decl `{nm}`: {err:?}"),
                )
            })?;
        }
    }
    for &dn in dag.decls().keys() {
        validate_protected_namespace_membership(
            protected_namespace_prefixes
                .iter()
                .any(|p| dag.names().in_protected_namespace(dn, p)),
            ctx.authorized.contains(&dn),
        )
        .map_err(|_| {
            deny(
                "E_OPTB_UNPINNED_BASE_DECL",
                format!("unpinned `{}` in protected ns", dag.names().display(dn)),
            )
        })?;
    }
    Ok(ctx)
}
fn ensure_has_artifact_byte_binding(b: &OptionBTargetBinding) -> Result<(), ReleaseDenial> {
    let has_matching_def = b.expected_defs.iter().any(|d| {
        matches!(
            d.expected,
            OptionBExpectedDefValue::ByteListMatchingBlake3 {
                is_chunked_list: _,
                expected_blake3,
                expected_len: _,
            } if expected_blake3 == b.artifact_blake3
        )
    });
    validate_artifact_byte_binding(has_matching_def)
        .map(|_| ())
        .map_err(|_| {
            deny(
                "E_OPTB_MISSING_ARTIFACT_BYTE_DEF",
                "missing ByteListMatchingBlake3 matching artifact_blake3",
            )
        })
}
pub(super) enum Statement<'a> {
    External(&'a OptionBTargetBinding, &'a OptionBExprAst),
    Consumer(&'a super::option_b_stmt_builder::ConsumerBuiltObligation),
}
pub(super) fn audit_parsed_dag(
    dag: &ExportDag,
    sealed: &SealedExportFile,
    stmt: Statement<'_>,
    pinned_base: &OptionBPinnedBaseClosure,
) -> Result<VerifiedOptionBExport, ReleaseDenial> {
    let (binding, expected_prop, authority, verification_depth) = match stmt {
        Statement::External(b, p) => (
            b,
            p,
            OptionBStatementAuthority::LegacyCallerSupplied,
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
            authorized: auth_base,
        },
    ) = (
        dag.format_version()
            .map(str::to_owned)
            .ok_or_else(|| deny("E_OPTB_EXPORT_INVALID", "missing meta.format.version"))?,
        verify_dag_axioms_pins_and_namespaces(dag, pinned_base)?,
    );
    let (axioms, (_, thm)) = (
        RELEASE_PERMITTED_AXIOMS
            .iter()
            .filter(|a| {
                dag.names()
                    .lookup_dotted(a)
                    .is_some_and(|id| dag.axioms().contains(&id))
            })
            .map(|a| (*a).into())
            .collect(),
        require_mono_decl(dag, theorem_name, ExportDeclKind::Thm, "target theorem")?,
    );
    let exact = |id, ast: &OptionBExprAst| {
        dag.verify_exact_ast_public(id, ast, "E_OPTB_PROPOSITION_MISMATCH")
            .map_err(map_dag_err)
    };
    if let Err(err) = exact(thm.type_expr, expected_prop) {
        return Err(
            if authority == OptionBStatementAuthority::ConsumerGenerated {
                deny(E_OPTB_TARGET_THEOREM_AST_MISMATCH, err.message)
            } else {
                err
            },
        );
    }
    let (target_theorem_ast_blake3, check_prelude) = (
        dag.expr_merkle_digest(thm.type_expr).map_err(map_dag_err)?,
        |roots: &[u64], lbl: &str| -> Result<(), ReleaseDenial> {
            let (mut vis, mut q) = (BTreeSet::new(), roots.to_vec());
            while let Some(eid) = q.pop() {
                let mut deps = BTreeSet::new();
                dag.collect_expr_deps_public(eid, &mut deps)
                    .map_err(map_dag_err)?;
                for dep in deps
                    .into_iter()
                    .filter(|d| !auth_base.contains(d) && dag.decls().contains_key(d))
                {
                    ensure_err!(
                        !OPTB_PROTECTED_PRELUDE_NAMESPACES
                            .iter()
                            .any(|p| dag.names().in_protected_namespace(dep, p)),
                        deny(
                            "E_OPTB_UNPINNED_BASE_DECL",
                            format!("unpinned prelude `{}` in `{lbl}`", dag.names().display(dep))
                        )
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
        },
    );
    check_prelude(&[thm.type_expr], theorem_name)?;
    for (dn, hash) in [
        (OPTB_BINDING_DEF_SPEC_ID, &spec_id),
        (OPTB_BINDING_DEF_CONTRACT_ID, &contract_id),
        (OPTB_BINDING_DEF_ABI_ID, &abi_id),
        (OPTB_BINDING_DEF_CANDIDATE_SSA, &candidate_ssa_blake3),
        (OPTB_BINDING_DEF_ARTIFACT, &artifact_blake3),
    ] {
        let (_, _, vid) = require_mono_def(dag, dn, "identity binding")?;
        ensure_err!(
            matches!(dag.get_expr(dag.strip_mdata_id(vid).map_err(map_dag_err)?), Some(ExportExpr::Lit(ExportLit::StrVal(a))) if *a == encode_hex32(hash)),
            deny(
                "E_OPTB_BINDING_MISMATCH",
                format!("identity `{dn}` mismatch")
            )
        );
    }
    let (mut vbound, mut evals, mut sdefs, mut sthms) =
        (BTreeSet::new(), Vec::new(), Vec::new(), Vec::new());
    for OptionBExpectedDef { name, expected } in expected_defs {
        match expected {
            OptionBExpectedDefValue::ExactDefValueAst(ast) => {
                let (k, d, vid) = require_mono_def(dag, name, "bound def")?;
                exact(vid, ast).map_err(|e| {
                    deny(
                        E_OPTB_EXPECTED_DEF_VALUE_MISMATCH,
                        format!("`{name}`: {}", e.message),
                    )
                })?;
                check_prelude(&[d.type_expr, vid], name)?;
                vbound.insert(k);
                evals.push((name.clone(), vid));
            }
            OptionBExpectedDefValue::ByteListMatchingBlake3 {
                is_chunked_list,
                expected_blake3,
                expected_len,
            } => {
                let (k, d, vid) = require_mono_def(dag, name, "byte-list def")?;
                let lu8 = OptionBExprAst::app(
                    OptionBExprAst::Const("List".into()),
                    OptionBExprAst::Const("UInt8".into()),
                );
                exact(
                    d.type_expr,
                    &if *is_chunked_list {
                        OptionBExprAst::app(OptionBExprAst::Const("List".into()), lu8)
                    } else {
                        lu8
                    },
                )?;
                for sym in ["List", "UInt8"] {
                    dag.require_authorized_prelude_public(
                        dag.names().lookup_dotted(sym).ok_or_else(|| {
                            deny("E_OPTB_UNPINNED_BASE_DECL", format!("unpinned `{sym}`"))
                        })?,
                        &auth_base,
                        sym,
                    )
                    .map_err(map_dag_err)?;
                }
                check_prelude(&[d.type_expr, vid], name)?;
                let dec = dag
                    .decode_bytes_expr_public(
                        vid,
                        if *is_chunked_list {
                            ByteListLayout::ChunkedListU8
                        } else {
                            ByteListLayout::FlatU8
                        },
                        &auth_base,
                    )
                    .map_err(map_dag_err)?;
                ensure_err!(
                    dec.len() == *expected_len
                        && *blake3::hash(&dec).as_bytes() == *expected_blake3,
                    deny(
                        "E_OPTB_BINDING_MISMATCH",
                        format!("byte-list `{name}` mismatch")
                    )
                );
                vbound.insert(k);
            }
            OptionBExpectedDefValue::CompanionTheoremAst(ast) => {
                let (k, ct) =
                    require_mono_decl(dag, name, ExportDeclKind::Thm, "companion theorem")?;
                exact(ct.type_expr, ast)?;
                check_prelude(&[ct.type_expr], name)?;
                vbound.insert(k);
                evals.push((name.clone(), ct.type_expr));
                vbound.extend(extract_companion_value_bound_consts(
                    ast,
                    expected_prop,
                    dag,
                    &auth_base,
                ));
            }
            OptionBExpectedDefValue::BehavioralSpecAstDigest {
                expected_ast_blake3,
            } => {
                let k = dag.names().lookup_dotted(name).ok_or_else(|| {
                    deny("E_OPTB_BINDING_MISMATCH", format!("missing spec `{name}`"))
                })?;
                let chk_dig = |eid| {
                    (dag.expr_merkle_digest(eid).map_err(map_dag_err)? == *expected_ast_blake3)
                        .then_some(())
                        .ok_or_else(|| {
                            deny(
                                E_OPTB_EXPECTED_DEF_VALUE_MISMATCH,
                                format!("spec `{name}` digest mismatch"),
                            )
                        })
                };
                match dag.get_decl(k).map(|d| d.kind) {
                    Some(ExportDeclKind::Def) => {
                        let (_, d, vid) = require_mono_def(dag, name, "spec def")?;
                        ensure_err!(
                            authority != OptionBStatementAuthority::ConsumerGenerated
                                || (collect_nonbase_refs(dag, d.type_expr, &auth_base)?.is_empty()
                                    && collect_nonbase_refs(dag, vid, &auth_base)?.is_empty()),
                            deny(
                                "E_OPTB_BINDING_MISMATCH",
                                format!("frozen spec `{name}` uses unpinned deps")
                            )
                        );
                        check_prelude(&[d.type_expr, vid], name)?;
                        chk_dig(vid)?;
                        vbound.insert(k);
                        evals.extend([(name.clone(), vid), (format!("{name}:type"), d.type_expr)]);
                        sdefs.push((name.clone(), k));
                    }
                    Some(ExportDeclKind::Thm)
                        if authority != OptionBStatementAuthority::ConsumerGenerated =>
                    {
                        let (_, ct) =
                            require_mono_decl(dag, name, ExportDeclKind::Thm, "spec thm")?;
                        check_prelude(&[ct.type_expr], name)?;
                        chk_dig(ct.type_expr)?;
                        sthms.push((name.clone(), ct.type_expr));
                    }
                    _ => {
                        return Err(deny(
                            "E_OPTB_BINDING_MISMATCH",
                            format!("invalid behavioral spec `{name}`"),
                        ))
                    }
                }
            }
        }
    }
    let (chk_b, t_nb) = (
        |refs: &BTreeSet<u32>, own: &str| {
            refs.iter().try_for_each(|d| {
                vbound.contains(d).then_some(()).ok_or_else(|| {
                    deny(
                        E_OPTB_UNBOUND_NONBASE_CONST,
                        format!("{own} references unbound `{}`", dag.names().display(*d)),
                    )
                })
            })
        },
        collect_nonbase_refs(dag, thm.type_expr, &auth_base)?,
    );
    chk_b(&t_nb, theorem_name)?;
    for (dn, vid) in &evals {
        chk_b(&collect_nonbase_refs(dag, *vid, &auth_base)?, dn)?;
    }
    for (sn, sk) in &sdefs {
        ensure_err!(
            t_nb.contains(sk),
            deny(
                E_OPTB_SPEC_BINDING_DISCONNECTED,
                format!("spec def `{sn}` disconnected")
            )
        );
    }
    for (sn, stid) in &sthms {
        let refs = collect_nonbase_refs(dag, *stid, &auth_base)?;
        chk_b(&refs, sn)?;
        ensure_err!(
            refs.iter().any(|d| t_nb.contains(d)),
            deny(
                E_OPTB_SPEC_BINDING_DISCONNECTED,
                format!("spec thm `{sn}` disconnected")
            )
        );
    }
    Ok(VerifiedOptionBExport {
        sealed: sealed.clone(),
        base_closure_blake3: pinned_base.closure_blake3(),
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
    p: &OptionBExprAst,
    pb: &OptionBPinnedBaseClosure,
) -> Result<VerifiedOptionBExport, ReleaseDenial> {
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
    p: &OptionBExprAst,
    pb: &OptionBPinnedBaseClosure,
) -> Result<VerifiedOptionBExport, ReleaseDenial> {
    verify_option_b_export_file(&SealedExportFile::from_reader(r, max)?, b, p, pb)
}
pub(super) fn verify_statement(
    raw: &[u8],
    stmt: Statement<'_>,
    pb: &OptionBPinnedBaseClosure,
) -> Result<VerifiedOptionBExport, ReleaseDenial> {
    let s = SealedExportFile::from_reader(std::io::Cursor::new(raw), raw.len().max(1))?;
    audit_parsed_dag(&parse_dag_reader(s.open_verified()?)?, &s, stmt, pb)
}
pub fn verify_option_b_export(
    raw: &[u8],
    b: &OptionBTargetBinding,
    p: &OptionBExprAst,
    pb: &OptionBPinnedBaseClosure,
) -> Result<VerifiedOptionBExport, ReleaseDenial> {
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
    pub const MIN: u8 = 1;
    pub const MAX: u8 = 8;
    pub const fn get(self) -> u8 {
        self.0
    }
    pub fn new(jobs: u8) -> Result<Self, ReleaseDenial> {
        (Self::MIN..=Self::MAX)
            .contains(&jobs)
            .then_some(Self(jobs))
            .ok_or_else(|| {
                deny(
                    "E_OPTB_INVALID_POLICY",
                    format!("con-ron --jobs must be 1..=8, got {jobs}"),
                )
            })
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
                Some(if s == "unlimited" {
                    Self::MAX
                } else {
                    ((s.parse::<u64>().ok()? >> 30).saturating_sub(2))
                        .clamp(1, u64::from(Self::MAX)) as u8
                })
            })
            .unwrap_or(Self::MAX);
        Self(cpus.min(as_cap).clamp(Self::MIN, Self::MAX))
    }
}
pub fn run_pinned_con_ron_ndjson_bytes(
    raw: &[u8],
    expected_decls: usize,
    bin: &Path,
    timeout_ms: u64,
    lbl: &str,
) -> Result<(usize, String), ReleaseDenial> {
    let uk = |m: String| deny("E_WITNESS_UNPINNED_KERNEL", m);
    let anch = verify_nix_store_anchored_path(bin, PINNED_LEAN_435_STORE_PREFIX, "con-ron")
        .map_err(|e| uk(format!("con-ron: {e}")))?;
    ensure_err!(
        fs::metadata(&anch)
            .map_err(|e| uk(format!("stat: {e}")))?
            .is_file()
            && hash_file_sha256_hex(&anch).map_err(|e| uk(format!("sha256: {e}")))?
                == PINNED_CON_RON_435_SHA256,
        uk("con-ron not regular/SHA-256 mismatch".into())
    );
    let eph = EphemeralPrivateDir::create("con-ron")?;
    let exp = eph.path().join("export.ndjson");
    fs::write(&exp, raw).map_err(|e| {
        deny(
            "E_CON_RON_BACKSTOP_REJECTED",
            format!("write NDJSON `{lbl}`: {e}"),
        )
    })?;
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
    .map_err(|e| deny("E_CON_RON_BACKSTOP_REJECTED", e.message))?;
    ensure_err!(
        checked == expected_decls,
        deny(
            "E_CON_RON_BACKSTOP_REJECTED",
            format!("con-ron checked {checked} != {expected_decls} for `{lbl}`")
        )
    );
    Ok((checked, PINNED_CON_RON_435_SHA256.into()))
}
pub(super) fn replay_sealed_export_triple_kernel_raw(
    sealed: &SealedExportFile,
    label: &str,
    expected_dag_decls: usize,
    expected_top_level_decls: usize,
    tc: &PinnedToolchain,
    timeout_ms: u64,
    con_ron_jobs: ConRonJobs,
) -> Result<(usize, usize), ReleaseDenial> {
    let (eph, export_path) = (
        EphemeralPrivateDir::create("replay")?,
        sealed.path_verified()?.to_path_buf(),
    );
    let cfg = eph.path().join("nanoda_8mb.json");
    write_nanoda_8mb_config(&cfg, &export_path, "E_OPTB_REPLAY_IO")?;
    let (jobs_arg, cr_lbl, chk_cnt, run) = (
        format!("--jobs={}", con_ron_jobs.get()),
        format!("optb con-ron --verified --jobs={}", con_ron_jobs.get()),
        |got: usize, exp: usize, code: &'static str, tool: &str| {
            (got == exp)
                .then_some(got)
                .ok_or_else(|| deny(code, format!("{tool} checked {got} != {exp}")))
        },
        |sub: &str, bin: &Path, args: &[&str], path: &Path, lbl: &str| {
            let mut c = Command::new(bin);
            c.args(args).arg(path);
            run_scrubbed_tool(eph.path(), sub, c, tc, &[], timeout_ms, lbl)
        },
    );
    let (nan_res, cr_res, par_res) = thread::scope(|scope| {
        let nan_h = scope.spawn(|| -> Result<usize, ReleaseDenial> {
            let _ = sealed.path_verified()?;
            let out = run("nanoda", tc.nanoda_bin(), &[], &cfg, "optb nanoda_bin")?;
            ensure_err!(
                out.success && out.exit_code == Some(0),
                deny(
                    "E_OPTB_NANODA_FAILED",
                    format!("nanoda `{label}`: {}\n{}", out.stdout, out.stderr)
                )
            );
            chk_cnt(
                parse_nanoda_checked_count(&out.stdout)
                    .ok_or_else(|| deny("E_OPTB_NANODA_FAILED", "missing nanoda sentinel"))?,
                expected_dag_decls,
                "E_OPTB_NANODA_FAILED",
                "nanoda",
            )
        });
        let cr_h = scope.spawn(|| -> Result<usize, ReleaseDenial> {
            chk_cnt(
                classify_con_ron_outcome(
                    &run(
                        "con_ron",
                        tc.con_ron_bin(),
                        &["--verified", jobs_arg.as_str()],
                        sealed.path_verified()?,
                        &cr_lbl,
                    )?,
                    label,
                )?,
                expected_top_level_decls,
                "E_OPTB_CON_RON_FAILED",
                "con-ron",
            )
        });
        let par_h = scope.spawn(|| -> Result<(), ReleaseDenial> {
            let out = run(
                "paranoid",
                tc.leanchecker_paranoid_bin(),
                &["--fresh", "--from-export", "--verbose"],
                sealed.path_verified()?,
                "optb paranoid",
            )?;
            let comb = format!("{}\n{}", out.stdout, out.stderr).to_ascii_lowercase();
            ensure_err!(
                out.success
                    && out.exit_code == Some(0)
                    && out
                        .stdout
                        .lines()
                        .any(|l| l.trim() == "Lean default kernel accepts the solution")
                    && ![
                        "rejects the solution",
                        "(kernel)",
                        "unknown constant",
                        "uncaught exception",
                        "error:"
                    ]
                    .iter()
                    .any(|b| comb.contains(b)),
                deny(
                    "E_OPTB_PARANOID_FAILED",
                    format!("paranoid rejected `{label}`")
                )
            );
            Ok(())
        });
        let j = |t| deny("E_OPTB_REPLAY_IO", format!("{t} panicked"));
        (
            nan_h.join().unwrap_or_else(|_| Err(j("nanoda"))),
            cr_h.join().unwrap_or_else(|_| Err(j("con-ron"))),
            par_h.join().unwrap_or_else(|_| Err(j("paranoid"))),
        )
    });
    let (nan_checked, cr_checked) = (nan_res?, cr_res?);
    par_res?;
    noble_pcc_elf_core::tcb_parsers::release_checker_core::validate_triple_kernel_quorum(
        &noble_pcc_elf_core::tcb_parsers::release_checker_core::TripleKernelQuorumInput {
            nanoda_passed: true,
            nanoda_stack_bytes: RELEASE_NANODA_STACK_BYTES,
            nanoda_decls_checked: nan_checked,
            expected_dag_decls,
            con_ron_passed: true,
            con_ron_verified_mode: true,
            con_ron_decls_checked: cr_checked,
            expected_top_level_decls,
            paranoid_passed: true,
            paranoid_fresh_sentinel: true,
        },
    )
    .map_err(|e| {
        deny(
            "E_RELEASE_OPTB_REPLAY_INCOMPLETE",
            format!("quorum denied: {e:?}"),
        )
    })?;
    let _ = sealed.path_verified()?;
    Ok((nan_checked, cr_checked))
}
pub fn replay_option_b_export_triple_kernel_with_jobs(
    v: &VerifiedOptionBExport,
    tc: &PinnedToolchain,
    timeout_ms: u64,
    jobs: ConRonJobs,
) -> Result<OptionBReplayVerdict, ReleaseDenial> {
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
) -> Result<OptionBReplayVerdict, ReleaseDenial> {
    replay_option_b_export_triple_kernel_with_jobs(v, tc, timeout_ms, ConRonJobs::auto_safe())
}
