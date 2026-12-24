#![forbid(unsafe_code)]
//! Option B OS-Sandboxed Untrusted Proof-Object Confinement & Pre-Enablement Kill Suite
//! (`docs/vault/05-nssa2b-direction-and-open-boundaries.adoc §9.2`).
//!
//! Two disposable `bwrap`+`prlimit`+cBPF seccomp containers (Stage 1 untrusted `lean`, Stage 2
//! pinned `leanexport` with `/work` `--ro-bind`), clean external `ExportDag` AST/Merkle verifier,
//! and parallel triple independent kernel replay (`nanoda_bin` 8 MiB, `con-ron --verified`,
//! `leanchecker-paranoid --fresh --from-export`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead as _, BufReader, BufWriter, Read as _, Write as _};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, MetadataExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;

use noble_pcc_elf_core::optb_stmt_core::{
    validate_artifact_byte_binding, validate_permitted_axiom_and_pin,
    validate_pinned_base_decl_digest, validate_protected_namespace_membership, OptBStmtCoreError,
};
pub use noble_pcc_elf_core::optb_stmt_core::OPTB_BASE_DECL_DIGEST_DOMAIN;
use serde::Serialize;

use crate::pcc_elf::apply_scrubbed_lean_env_with_paths;

use super::custody::{
    PinnedToolchain, ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS,
    RELEASE_TRUST_MODEL,
};
use super::receipt::VerificationDepth;
use super::runner::{
    classify_con_ron_outcome, join_bounded_pipe, parse_nanoda_checked_count,
    run_pinned_cmd_bounded, spawn_bounded_reader, wait_child_bounded, write_nanoda_8mb_config,
    MAX_RELEASE_DIAG_OUTPUT_BYTES,
};

pub type OptionBSandboxError = ReleaseDenial;
pub const E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX: &str = "E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX";
pub const OPTB_PREFLIGHT_DIGEST_DOMAIN: &str = "noble-optb-preflight/v1";
pub const PINNED_PERMITTED_AXIOM_MERKLE_PINS: [(&str, &str); 3] = [
    ("propext", "77115c3787d8c188655c50822fc428375203c68a7994b0518b4647d1bda5c3b9"),
    ("Classical.choice", "f80d0ef30cc631cfc657a812c49d073954afbe264276404b6cba35279cecc59e"),
    ("Quot.sound", "336782249e69f94a59b8ce5b0764cf5586d2bad7d9e178c273aa0836f04c003c"),
];
pub const E_OPTB_UNBOUND_NONBASE_CONST: &str = "E_OPTB_UNBOUND_NONBASE_CONST";
pub const E_OPTB_EXPECTED_DEF_VALUE_MISMATCH: &str = "E_OPTB_EXPECTED_DEF_VALUE_MISMATCH";
pub const E_OPTB_TARGET_THEOREM_AST_MISMATCH: &str = "E_OPTB_TARGET_THEOREM_AST_MISMATCH";
pub const E_OPTB_SPEC_BINDING_DISCONNECTED: &str = "E_OPTB_SPEC_BINDING_DISCONNECTED";
pub const E_OPTB_SPEC_VERIFICATION_REQUIRED: &str = "E_OPTB_SPEC_VERIFICATION_REQUIRED";
pub const OPTB_BINDING_DEF_SPEC_ID: &str = "noble_optb_spec_id";
pub const OPTB_BINDING_DEF_CONTRACT_ID: &str = "noble_optb_contract_id";
pub const OPTB_BINDING_DEF_ABI_ID: &str = "noble_optb_abi_id";
pub const OPTB_BINDING_DEF_CANDIDATE_SSA: &str = "noble_optb_candidate_ssa_blake3";
pub const OPTB_BINDING_DEF_ARTIFACT: &str = "noble_optb_artifact_blake3";
pub const MAX_OPTB_NDJSON_LINE_BYTES: usize = 16 * 1024 * 1024;

const MAX_OPTB_EXPR_DEPTH: usize = 2048;
const MIN_SANDBOX_FSIZE_BYTES: u64 = 64 * 1024 * 1024;
const OPTB_SANDBOX_NOFILE_CAP: u64 = 256;
const MAX_OPTB_CROSSING_DIR_ENTRIES: usize = 1;
const MAX_PRIVATE_TREE_CLEANUP_DEPTH: usize = 256;
const DEFAULT_BWRAP_PATH: &str = "/run/current-system/sw/bin/bwrap";
const DEFAULT_PRLIMIT_PATH: &str = "/run/current-system/sw/bin/prlimit";
const DEFAULT_SHELL_PATH: &str = "/run/current-system/sw/bin/sh";
const DEFAULT_CAT_PATH: &str = "/run/current-system/sw/bin/cat";

static SANDBOX_SEQ: AtomicU64 = AtomicU64::new(1);

#[derive(Debug)]
pub(super) struct EphemeralPrivateDir { path: PathBuf }

impl EphemeralPrivateDir {
    pub(super) fn create(prefix: &str) -> Result<Self, ReleaseDenial> { Self::create_in(Path::new("/tmp"), prefix) }
    pub(super) fn create_in(root: &Path, prefix: &str) -> Result<Self, ReleaseDenial> {
        let pid = std::process::id();
        for attempt in 0u64..8 {
            let seq = SANDBOX_SEQ.fetch_add(1, Ordering::Relaxed);
            let mut h = blake3::Hasher::new();
            h.update(b"noble-optb-ephemeral-dir/v1\0");
            h.update(prefix.as_bytes());
            h.update(&pid.to_le_bytes()); h.update(&seq.to_le_bytes()); h.update(&attempt.to_le_bytes());
            let dir = root.join(format!(".noble-optb-{prefix}-{pid}-{}", &h.finalize().to_hex()[..16]));
            let mut b = fs::DirBuilder::new();
            b.recursive(false);
            #[cfg(unix)]
            b.mode(0o700);
            match b.create(&dir) {
                Ok(()) => return fs::canonicalize(&dir).map(|path| Self { path }).map_err(|e| {
                    safe_remove_private_tree(&dir);
                    setup_err(format!("canonicalize ephemeral dir `{}`: {e}", dir.display()))
                }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(setup_err(format!("create ephemeral dir `{}`: {e}", dir.display()))),
            }
        }
        Err(setup_err(format!("exhausted ephemeral dir attempts for `{prefix}`")))
    }
    pub(super) fn path(&self) -> &Path { &self.path }
}

pub(super) fn safe_remove_private_tree(root: &Path) {
    let mut stack = vec![(root.to_path_buf(), 0usize, false)];
    while let Some((path, depth, ready)) = stack.pop() {
        if ready { let _ = fs::remove_dir(&path).is_err(); continue; }
        let Ok(meta) = fs::symlink_metadata(&path) else { continue; };
        if meta.file_type().is_symlink() || !meta.file_type().is_dir() { let _ = fs::remove_file(&path).is_err(); continue; }
        #[cfg(unix)]
        { let _ = fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).is_err(); }
        stack.push((path.clone(), depth, true));
        if depth < MAX_PRIVATE_TREE_CLEANUP_DEPTH {
            if let Ok(entries) = fs::read_dir(&path) {
                for entry in entries.flatten() { stack.push((entry.path(), depth.saturating_add(1), false)); }
            }
        }
    }
}

impl Drop for EphemeralPrivateDir {
    fn drop(&mut self) { safe_remove_private_tree(&self.path); }
}

pub(super) fn create_private_subdir(parent: &Path, name: &str, mode: u32) -> Result<PathBuf, ReleaseDenial> {
    let dir = parent.join(name);
    let mut b = fs::DirBuilder::new();
    #[cfg(unix)]
    b.mode(mode);
    b.create(&dir).map_err(|e| setup_err(format!("create subdir `{}`: {e}", dir.display())))?;
    Ok(dir)
}

#[cfg(unix)]
pub(super) fn set_mode_optb(path: &Path, mode: u32) -> Result<(), ReleaseDenial> {
    fs::set_permissions(path, fs::Permissions::from_mode(mode))
        .map_err(|e| setup_err(format!("chmod 0o{mode:o} `{}`: {e}", path.display())))
}
#[cfg(not(unix))]
pub(super) fn set_mode_optb(_path: &Path, _mode: u32) -> Result<(), ReleaseDenial> { Ok(()) }

fn validate_safe_lean_ident(name: &str, label: &str) -> Result<(), ReleaseDenial> {
    if name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.')
        || name.starts_with('.') || name.ends_with('.') || name.contains("..")
    {
        return Err(ReleaseDenial::new("E_OPTB_INVALID_IDENTIFIER", format!("invalid Lean {label} `{name}`")));
    }
    Ok(())
}

pub(super) fn encode_hex32(bytes: &[u8; 32]) -> String { crate::pqc_lms::encode_hex(bytes) }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OptionBSandboxQuotas {
    pub cpu_seconds_cap: u64, pub address_space_bytes_cap: u64, pub nproc_cap: u64,
    pub work_tmpfs_bytes_cap: u64, pub out_tmpfs_bytes_cap: u64, pub wall_timeout_ms: u64,
    pub max_export_bytes: usize, pub max_diag_bytes: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBSandboxTools {
    pub bwrap_bin: PathBuf, pub prlimit_bin: PathBuf, pub shell_bin: PathBuf, pub cat_bin: PathBuf,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBSandboxPolicy {
    cpu_seconds_cap: u64, address_space_bytes_cap: u64, nproc_cap: u64, work_tmpfs_bytes_cap: u64,
    out_tmpfs_bytes_cap: u64, wall_timeout_ms: u64, max_export_bytes: usize, max_diag_bytes: usize,
    bwrap_bin: PathBuf, prlimit_bin: PathBuf, shell_bin: PathBuf, cat_bin: PathBuf,
}

fn setup_err(msg: String) -> ReleaseDenial { ReleaseDenial::new("E_OPTB_SANDBOX_SETUP_FAILED", msg) }

fn canonicalize_preserving_multicall_name(path: &Path) -> Result<PathBuf, ReleaseDenial> {
    let mut cur = path.to_path_buf();
    for _ in 0..16 {
        let meta = fs::symlink_metadata(&cur).map_err(|e| setup_err(format!("lstat `{}`: {e}", cur.display())))?;
        if !meta.file_type().is_symlink() {
            return fs::canonicalize(&cur).map_err(|e| setup_err(format!("canonicalize `{}`: {e}", cur.display())));
        }
        let target = fs::read_link(&cur).map_err(|e| setup_err(format!("readlink `{}`: {e}", cur.display())))?;
        let next = if target.is_absolute() { target } else { cur.parent().unwrap_or_else(|| Path::new("/")).join(target) };
        if next.file_name().and_then(|n| n.to_str()).is_some_and(|n| n == "coreutils" || n == "busybox") {
            let parent = cur.parent().ok_or_else(|| setup_err(format!("no parent for `{}`", cur.display())))?;
            let fname = cur.file_name().ok_or_else(|| setup_err(format!("no file name for `{}`", cur.display())))?;
            return Ok(fs::canonicalize(parent).map_err(|e| setup_err(format!("canonicalize `{}`: {e}", parent.display())))?.join(fname));
        }
        cur = next;
    }
    fs::canonicalize(&cur).map_err(|e| setup_err(format!("canonicalize `{}`: {e}", cur.display())))
}

impl OptionBSandboxPolicy {
    pub fn new(quotas: OptionBSandboxQuotas, tools: &OptionBSandboxTools) -> Result<Self, ReleaseDenial> {
        let OptionBSandboxQuotas {
            cpu_seconds_cap, address_space_bytes_cap, nproc_cap, work_tmpfs_bytes_cap,
            out_tmpfs_bytes_cap, wall_timeout_ms, max_export_bytes, max_diag_bytes,
        } = quotas;
        let OptionBSandboxTools { ref bwrap_bin, ref prlimit_bin, ref shell_bin, ref cat_bin } = *tools;
        if [cpu_seconds_cap, address_space_bytes_cap, nproc_cap, work_tmpfs_bytes_cap, out_tmpfs_bytes_cap, wall_timeout_ms, max_export_bytes as u64, max_diag_bytes as u64].contains(&0) {
            return Err(ReleaseDenial::new("E_OPTB_INVALID_POLICY", "all Option B sandbox resource caps must be > 0"));
        }
        let canon = |p: &Path, lbl: &str| fs::canonicalize(p).map_err(|e| setup_err(format!("canonicalize {lbl} `{}`: {e}", p.display())));
        Ok(Self {
            cpu_seconds_cap, address_space_bytes_cap, nproc_cap, work_tmpfs_bytes_cap, out_tmpfs_bytes_cap,
            wall_timeout_ms, max_export_bytes, max_diag_bytes,
            bwrap_bin: canon(bwrap_bin, "bwrap")?, prlimit_bin: canon(prlimit_bin, "prlimit")?,
            shell_bin: canon(shell_bin, "shell")?, cat_bin: canonicalize_preserving_multicall_name(cat_bin)?,
        })
    }

    pub fn default_hardened() -> Result<Self, ReleaseDenial> {
        Self::new(
            OptionBSandboxQuotas {
                cpu_seconds_cap: 60, address_space_bytes_cap: 8 * 1024 * 1024 * 1024, nproc_cap: 64,
                work_tmpfs_bytes_cap: 256 * 1024 * 1024, out_tmpfs_bytes_cap: 192 * 1024 * 1024,
                wall_timeout_ms: 60_000, max_export_bytes: 128 * 1024 * 1024, max_diag_bytes: 1024 * 1024,
            },
            &OptionBSandboxTools {
                bwrap_bin: PathBuf::from(DEFAULT_BWRAP_PATH), prlimit_bin: PathBuf::from(DEFAULT_PRLIMIT_PATH),
                shell_bin: PathBuf::from(DEFAULT_SHELL_PATH), cat_bin: PathBuf::from(DEFAULT_CAT_PATH),
            },
        )
    }

    pub fn with_quotas(&self, cpu_seconds_cap: u64, address_space_bytes_cap: u64, wall_timeout_ms: u64, max_export_bytes: usize) -> Result<Self, ReleaseDenial> {
        if [cpu_seconds_cap, address_space_bytes_cap, wall_timeout_ms, max_export_bytes as u64].contains(&0) {
            return Err(ReleaseDenial::new("E_OPTB_INVALID_POLICY", "all Option B sandbox resource caps must be > 0"));
        }
        let mut out = self.clone();
        out.cpu_seconds_cap = cpu_seconds_cap; out.address_space_bytes_cap = address_space_bytes_cap;
        out.wall_timeout_ms = wall_timeout_ms; out.max_export_bytes = max_export_bytes;
        Ok(out)
    }

    pub fn with_hardened_limits(&self, nproc_cap: u64, work_tmpfs_bytes_cap: u64, out_tmpfs_bytes_cap: u64) -> Result<Self, ReleaseDenial> {
        if [nproc_cap, work_tmpfs_bytes_cap, out_tmpfs_bytes_cap].contains(&0) {
            return Err(ReleaseDenial::new("E_OPTB_INVALID_POLICY", "Option B nproc and tmpfs caps must be > 0"));
        }
        let mut out = self.clone();
        out.nproc_cap = nproc_cap; out.work_tmpfs_bytes_cap = work_tmpfs_bytes_cap; out.out_tmpfs_bytes_cap = out_tmpfs_bytes_cap;
        Ok(out)
    }

    pub fn max_export_bytes(&self) -> usize { self.max_export_bytes }
    pub fn nproc_cap(&self) -> u64 { self.nproc_cap }
    pub fn work_tmpfs_bytes_cap(&self) -> u64 { self.work_tmpfs_bytes_cap }
    pub fn out_tmpfs_bytes_cap(&self) -> u64 { self.out_tmpfs_bytes_cap }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn build_x86_64_seccomp_bpf() -> Vec<u8> {
    noble_pcc_elf_core::tcb_parsers::seccomp_cbpf_core::build_sandbox_denylist_seccomp_cbpf_bytes().to_vec()
}

/// Sealed pre-flight syntactic audit report minted ONLY by [`preflight_check_option_b_lean_source`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PreflightReport {
    checked_bytes: usize, line_count: usize, preflight_blake3: String,
    #[serde(skip)] preflight_blake3_bytes: [u8; 32],
}
impl PreflightReport {
    pub const fn checked_bytes(&self) -> usize { self.checked_bytes }
    pub const fn line_count(&self) -> usize { self.line_count }
    pub const fn preflight_blake3(&self) -> &[u8; 32] { &self.preflight_blake3_bytes }
    pub fn preflight_blake3_hex(&self) -> &str { &self.preflight_blake3 }
}

struct LeanPreflightScanner<'a> { src: &'a str, bytes: &'a [u8], pos: usize, line: usize, col: usize }
impl<'a> LeanPreflightScanner<'a> {
    fn new(src: &'a str) -> Self { Self { src, bytes: src.as_bytes(), pos: 0, line: 1, col: 1 } }
    fn is_eof(&self) -> bool { self.pos >= self.bytes.len() }
    fn peek_at(&self, off: usize) -> Option<u8> { self.bytes.get(self.pos.saturating_add(off)).copied() }
    fn peek_char(&self) -> Option<char> { self.src[self.pos..].chars().next() }

    fn bump_char(&mut self) -> Option<char> {
        let &b = self.bytes.get(self.pos)?;
        if b < 0x80 {
            self.pos = self.pos.saturating_add(1);
            if b == b'\n' { self.line = self.line.saturating_add(1); self.col = 1; } else { self.col = self.col.saturating_add(1); }
            return Some(b as char);
        }
        let ch = self.src[self.pos..].chars().next()?;
        self.pos = self.pos.saturating_add(ch.len_utf8()); self.col = self.col.saturating_add(1);
        Some(ch)
    }

    fn is_ident_start_at(&self, idx: usize) -> bool {
        let Some(&b) = self.bytes.get(idx) else { return false };
        if b < 0x80 { b.is_ascii_alphabetic() || b == b'_' }
        else { self.src[idx..].chars().next().is_some_and(|c| c == '«' || c.is_alphabetic()) }
    }

    fn is_ident_cont_at(&self, idx: usize) -> bool {
        let Some(&b) = self.bytes.get(idx) else { return false };
        if b < 0x80 {
            if b == b'!' { return self.bytes.get(idx.saturating_add(1)) != Some(&b'"'); }
            b.is_ascii_alphanumeric() || matches!(b, b'_' | b'\'' | b'?')
        } else { self.src[idx..].chars().next().is_some_and(|c| c.is_alphanumeric() && c != '«' && c != '»') }
    }

    fn reject(token: &str, line: usize, col: usize, reason: &str) -> OptionBSandboxError {
        ReleaseDenial::new(E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX, format!("Option B Lean pre-flight rejected `{token}` at line {line}, column {col} ({reason})"))
    }

    fn skip_block_comment(&mut self) -> Result<(), OptionBSandboxError> {
        let (sl, sc) = (self.line, self.col);
        self.bump_char(); self.bump_char();
        let mut depth = 1usize;
        while !self.is_eof() && depth > 0 {
            match (self.peek_at(0), self.peek_at(1)) {
                (Some(b'/'), Some(b'-')) => { self.bump_char(); self.bump_char(); depth = depth.saturating_add(1); }
                (Some(b'-'), Some(b'/')) => { self.bump_char(); self.bump_char(); depth = depth.saturating_sub(1); }
                _ => { self.bump_char(); }
            }
        }
        if depth > 0 { Err(Self::reject("/-", sl, sc, "unterminated nested block comment")) } else { Ok(()) }
    }

    fn scan_string_body(&mut self, interpolated: bool) -> Result<bool, OptionBSandboxError> {
        let (sl, sc) = (self.line, self.col);
        while let Some(ch) = self.bump_char() {
            match ch {
                '\\' if self.bump_char().is_none() => return Err(Self::reject("\"", sl, sc, "unterminated string escape")),
                '"' => return Ok(false),
                '{' if interpolated => return Ok(true),
                _ => {}
            }
        }
        Err(Self::reject("\"", sl, sc, "unterminated string literal"))
    }

    fn try_skip_raw_string(&mut self) -> Result<bool, OptionBSandboxError> {
        if self.peek_at(0) != Some(b'r') { return Ok(false); }
        let mut off = 1usize;
        while self.peek_at(off) == Some(b'#') { off = off.saturating_add(1); }
        if self.peek_at(off) != Some(b'"') { return Ok(false); }
        let (hashes, sl, sc) = (off.saturating_sub(1), self.line, self.col);
        for _ in 0..=off { self.bump_char(); }
        while let Some(ch) = self.bump_char() {
            if ch == '"' && (0..hashes).all(|k| self.peek_at(k) == Some(b'#')) {
                for _ in 0..hashes { self.bump_char(); }
                return Ok(true);
            }
        }
        Err(Self::reject("r\"", sl, sc, "unterminated raw string literal"))
    }

    fn try_skip_char_literal(&mut self) -> bool {
        if self.peek_at(0) != Some(b'\'') { return false; }
        let mut chars = self.src[self.pos.saturating_add(1)..].chars();
        let Some(first) = chars.next() else { return false };
        let consume = if first == '\\' {
            let Some(esc) = chars.next() else { return false };
            let cap = match esc { 'x' => 2usize, 'u' => 4, _ => 0 };
            let mut n = 0usize;
            while n < cap && chars.clone().next().is_some_and(|c| c.is_ascii_hexdigit()) { chars.next(); n = n.saturating_add(1); }
            if chars.next() != Some('\'') { return false; }
            4usize.saturating_add(n)
        } else if first != '\n' && first != '\'' && chars.next() == Some('\'') { 3 } else { return false; };
        for _ in 0..consume { self.bump_char(); }
        true
    }

    fn read_ident_segment(&mut self) -> Result<&'a str, OptionBSandboxError> {
        if self.peek_char() == Some('«') {
            let (sl, sc) = (self.line, self.col);
            self.bump_char();
            let start = self.pos;
            while let Some(ch) = self.peek_char() {
                if ch == '»' { let end = self.pos; self.bump_char(); return Ok(&self.src[start..end]); }
                self.bump_char();
            }
            return Err(Self::reject("«", sl, sc, "unterminated guillemet identifier"));
        }
        let start = self.pos;
        self.bump_char();
        while self.is_ident_cont_at(self.pos) { self.bump_char(); }
        Ok(&self.src[start..self.pos])
    }
}

fn classify_standalone_forbidden(ident: &str) -> Option<&'static str> {
    match ident {
        "sorry" | "sorryAx" | "admit" | "axiom" | "native_decide" | "bv_decide"
        | "ofReduceBool" | "ofReduceNat" | "trustCompiler" => Some("proof/axiom cheat"),
        "unsafe" | "partial" | "implemented_by" | "opaque" | "initialize"
        | "builtin_initialize" => Some("kernel/runtime bypass"),
        "macro" | "macro_rules" | "elab" | "elab_rules" | "syntax" | "declare_syntax_cat"
        | "run_cmd" | "run_tac" => Some("metaprogramming/tactic escape hatch"),
        _ => None,
    }
}

fn is_forbidden_attr(ident: &str) -> bool {
    matches!(ident, "extern" | "csimp" | "implemented_by" | "command_elab" | "term_elab" | "macro"
        | "tactic" | "simproc" | "builtin_simproc" | "builtin_command_elab" | "builtin_term_elab"
        | "builtin_macro" | "builtin_tactic" | "elab" | "app_unexpander" | "delab")
}

fn check_forbidden_root_ns(norm: &[&str], segs: &[&str], tl: usize, tc: usize, verb: &str) -> Result<(), OptionBSandboxError> {
    if norm.first() == Some(&"Lean") { return Err(LeanPreflightScanner::reject(&segs.join("."), tl, tc, &format!("forbidden Lean {verb}"))); }
    if norm.first() == Some(&"IO") { return Err(LeanPreflightScanner::reject(&segs.join("."), tl, tc, &format!("forbidden IO {verb}"))); }
    if norm.len() >= 2 && norm[0] == "System" && norm[1] == "IO" { return Err(LeanPreflightScanner::reject(&segs.join("."), tl, tc, "System.IO escape hatch")); }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ImportState { None, AwaitingModule }
#[derive(Clone, Copy, PartialEq, Eq)]
enum OpenState { None, AwaitingFirst, Active }

pub fn preflight_check_option_b_lean_source(source: &str) -> Result<PreflightReport, OptionBSandboxError> {
    let mut sc = LeanPreflightScanner::new(source);
    let (mut exp_attr, mut attr_depth) = (false, 0usize);
    let (mut set_opt, mut imp_st, mut open_st) = (None::<(usize, usize)>, ImportState::None, OpenState::None);
    let (mut interp_braces, mut segs) = (Vec::<usize>::with_capacity(16), Vec::<&str>::with_capacity(4));
    let rej = LeanPreflightScanner::reject;
    macro_rules! clear_stmt { () => { (exp_attr, set_opt, imp_st, open_st) = (false, None, ImportState::None, OpenState::None); }; }

    while !sc.is_eof() {
        let b = sc.bytes[sc.pos];
        if b.is_ascii_whitespace() {
            if b == b'\n' { sc.line = sc.line.saturating_add(1); sc.col = 1; } else { sc.col = sc.col.saturating_add(1); }
            sc.pos = sc.pos.saturating_add(1);
            continue;
        }
        if b == b'-' && sc.peek_at(1) == Some(b'-') { while !sc.is_eof() && sc.bytes[sc.pos] != b'\n' { sc.bump_char(); } continue; }
        if b == b'/' && sc.peek_at(1) == Some(b'-') { sc.skip_block_comment()?; continue; }
        if (b == b'r' && sc.try_skip_raw_string()?) || (b == b'\'' && sc.try_skip_char_literal()) { clear_stmt!(); continue; }
        if b == b'"' { sc.bump_char(); let _ = sc.scan_string_body(false)?; clear_stmt!(); continue; }
        if b == b'#' || b == b'+' {
            let (sl, cc) = (sc.line, sc.col);
            sc.bump_char(); clear_stmt!();
            if sc.is_ident_start_at(sc.pos) {
                let saved = (sc.pos, sc.line, sc.col);
                let seg = sc.read_ident_segment()?;
                if b == b'#' && matches!(seg, "eval" | "check_failure") { return Err(rej(&format!("#{seg}"), sl, cc, "metaprogramming/IO command")); }
                if b == b'+' {
                    if seg == "native" { return Err(rej("+native", sl, cc, "native_decide tactic option")); }
                    (sc.pos, sc.line, sc.col) = saved;
                }
            }
            continue;
        }
        if matches!(b, b'@' | b'[' | b']' | b'{' | b'}') {
            sc.bump_char(); (set_opt, imp_st, open_st) = (None, ImportState::None, OpenState::None);
            match b {
                b'@' => exp_attr = true,
                b'[' => { if exp_attr { exp_attr = false; attr_depth = 1; } else if attr_depth > 0 { attr_depth = attr_depth.saturating_add(1); } }
                b']' => { attr_depth = attr_depth.saturating_sub(1); exp_attr = false; }
                b'{' => { exp_attr = false; if let Some(top) = interp_braces.last_mut() { *top = top.saturating_add(1); } }
                _ => {
                    exp_attr = false;
                    if let Some(top) = interp_braces.last_mut() {
                        if *top == 0 { interp_braces.pop(); if sc.scan_string_body(true)? { interp_braces.push(0); } }
                        else { *top = top.saturating_sub(1); }
                    }
                }
            }
            continue;
        }
        if sc.is_ident_start_at(sc.pos) {
            let (tl, tc) = (sc.line, sc.col);
            segs.clear(); segs.push(sc.read_ident_segment()?);
            while sc.peek_at(0) == Some(b'.') && sc.is_ident_start_at(sc.pos.saturating_add(1)) { sc.bump_char(); segs.push(sc.read_ident_segment()?); }
            let trailing_dot = sc.peek_at(0) == Some(b'.');
            let root_skip = segs.iter().take_while(|&&s| s == "_root_").count();
            let norm = &segs[root_skip..];

            if let Some((ol, oc)) = set_opt.take() {
                if norm.first() == Some(&"debug") { return Err(rej(&format!("set_option {}", segs.join(".")), ol, oc, "forbidden debug option")); }
            }
            if imp_st == ImportState::AwaitingModule && !(norm.len() == 1 && matches!(norm[0], "public" | "private" | "all" | "meta")) {
                imp_st = ImportState::None;
                check_forbidden_root_ns(norm, &segs, tl, tc, "import")?;
            }
            if open_st != OpenState::None {
                let ends_open = norm.len() == 1 && matches!(norm[0],
                    "in" | "def" | "theorem" | "lemma" | "private" | "protected" | "structure" | "inductive" | "class"
                    | "instance" | "abbrev" | "namespace" | "section" | "end" | "set_option" | "attribute" | "example"
                    | "import" | "variable" | "universe" | "mutual" | "noncomputable" | "open" | "where" | "deriving"
                );
                if ends_open { open_st = OpenState::None; }
                else if !(open_st == OpenState::AwaitingFirst && norm == ["scoped"]) {
                    open_st = OpenState::Active;
                    check_forbidden_root_ns(norm, &segs, tl, tc, "open")?;
                }
            }
            if norm.len() == 1 {
                let w = norm[0];
                let tok = |fb: &str| if root_skip > 0 { segs.join(".") } else { fb.to_string() };
                if w == "IO" && (trailing_dot || root_skip > 0) { return Err(rej(&tok("IO."), tl, tc, "IO escape hatch")); }
                if let Some(reason) = classify_standalone_forbidden(w) { return Err(rej(&tok(w), tl, tc, reason)); }
                if attr_depth > 0 && is_forbidden_attr(w) { return Err(rej(&tok(w), tl, tc, "forbidden kernel/runtime attribute")); }
                if root_skip == 0 {
                    match w {
                        "set_option" => { set_opt = Some((tl, tc)); exp_attr = false; }
                        "import" => { imp_st = ImportState::AwaitingModule; exp_attr = false; }
                        "open" => { open_st = OpenState::AwaitingFirst; exp_attr = false; }
                        _ => exp_attr = w == "attribute",
                    }
                } else { exp_attr = false; }
            } else if norm.len() >= 2 {
                exp_attr = false;
                if norm[0] == "IO" { return Err(rej(&segs.join("."), tl, tc, "IO escape hatch")); }
                if norm[0] == "System" && norm[1] == "IO" { return Err(rej(&segs.join("."), tl, tc, "System.IO escape hatch")); }
                if norm[0] == "Lean" && matches!(norm[1], "Meta" | "Elab" | "Core") { return Err(rej(&segs.join("."), tl, tc, "Lean metaprogramming escape hatch")); }
                if let Some(&last) = norm.last() {
                    if matches!(last, "sorry" | "sorryAx" | "admit" | "native_decide" | "bv_decide" | "implemented_by" | "ofReduceBool" | "ofReduceNat" | "trustCompiler" | "run_cmd" | "run_tac" | "initialize" | "builtin_initialize") {
                        return Err(rej(&segs.join("."), tl, tc, "qualified forbidden construct"));
                    }
                    if attr_depth > 0 && is_forbidden_attr(last) { return Err(rej(&segs.join("."), tl, tc, "forbidden kernel/runtime attribute")); }
                }
            } else { exp_attr = false; }

            if sc.peek_at(0) == Some(b'!') && sc.peek_at(1) == Some(b'"') {
                sc.bump_char(); sc.bump_char();
                if sc.scan_string_body(true)? { interp_braces.push(0); }
            }
            continue;
        }
        let ch = sc.bump_char();
        (exp_attr, set_opt, imp_st) = (false, None, ImportState::None);
        if !matches!(ch, Some('(' | ')' | ',' | '→' | '-' | '>')) { open_st = OpenState::None; }
    }

    if !interp_braces.is_empty() { return Err(rej("s!\"", sc.line, sc.col, "unterminated interpolated string literal")); }
    let mut h = blake3::Hasher::new();
    h.update(OPTB_PREFLIGHT_DIGEST_DOMAIN.as_bytes()); h.update(&[0u8]);
    h.update(&(source.len() as u64).to_le_bytes()); h.update(source.as_bytes());
    let digest = *h.finalize().as_bytes();
    Ok(PreflightReport { checked_bytes: source.len(), line_count: source.lines().count(), preflight_blake3: encode_hex32(&digest), preflight_blake3_bytes: digest })
}

#[derive(Clone, Debug)]
pub struct SealedExportFile {
    _dir: Arc<EphemeralPrivateDir>, path: PathBuf, export_blake3: [u8; 32], byte_len: u64,
    #[cfg(unix)] dev: u64, #[cfg(unix)] ino: u64,
}
impl PartialEq for SealedExportFile {
    fn eq(&self, other: &Self) -> bool { self.export_blake3 == other.export_blake3 && self.byte_len == other.byte_len }
}
impl Eq for SealedExportFile {}

impl SealedExportFile {
    pub(super) fn from_reader<R: std::io::Read>(mut reader: R, max_bytes: usize) -> Result<Self, ReleaseDenial> {
        let dir = EphemeralPrivateDir::create("sealed-export")?;
        let path = dir.path().join("export.ndjson");
        let file = fs::OpenOptions::new().write(true).create_new(true).open(&path)
            .map_err(|e| setup_err(format!("create sealed export: {e}")))?;
        let (mut writer, mut hasher, mut buf, mut byte_len, max_u64) = (BufWriter::with_capacity(64 * 1024, file), blake3::Hasher::new(), vec![0u8; 64 * 1024], 0u64, max_bytes as u64);
        loop {
            let n = reader.read(&mut buf).map_err(|e| ReleaseDenial::new("E_OPTB_SANDBOX_ESCAPE_OR_FAILED", format!("read export stream: {e}")))?;
            if n == 0 { break; }
            byte_len = byte_len.saturating_add(n as u64);
            if byte_len > max_u64 { return Err(ReleaseDenial::new("E_OPTB_EXPORT_QUOTA_EXCEEDED", format!("export stream exceeded {max_bytes} bytes"))); }
            hasher.update(&buf[..n]);
            writer.write_all(&buf[..n]).map_err(|e| setup_err(format!("write sealed export: {e}")))?;
        }
        writer.flush().map_err(|e| setup_err(format!("flush sealed export: {e}")))?;
        drop(writer);
        if byte_len == 0 { return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "Option B export NDJSON is empty")); }
        set_mode_optb(&path, 0o400)?; set_mode_optb(dir.path(), 0o500)?;
        let meta = fs::symlink_metadata(&path).map_err(|e| setup_err(format!("lstat sealed export: {e}")))?;
        if meta.file_type().is_symlink() || !meta.file_type().is_file() || meta.len() != byte_len {
            return Err(ReleaseDenial::new("E_OPTB_SEALED_EXPORT_TAMPERED", "sealed export failed post-seal audit"));
        }
        Ok(Self { _dir: Arc::new(dir), path, export_blake3: *hasher.finalize().as_bytes(), byte_len, #[cfg(unix)] dev: meta.dev(), #[cfg(unix)] ino: meta.ino() })
    }

    pub fn path_verified(&self) -> Result<&Path, ReleaseDenial> {
        let meta = fs::symlink_metadata(&self.path).map_err(|e| ReleaseDenial::new("E_OPTB_SEALED_EXPORT_TAMPERED", format!("lstat sealed export: {e}")))?;
        let ft = meta.file_type();
        let intact = !ft.is_symlink() && ft.is_file() && meta.len() == self.byte_len;
        #[cfg(unix)]
        let intact = intact && meta.dev() == self.dev && meta.ino() == self.ino && (meta.mode() & 0o777) == 0o400;
        if !intact { return Err(ReleaseDenial::new("E_OPTB_SEALED_EXPORT_TAMPERED", "sealed export metadata mismatch")); }
        Ok(&self.path)
    }

    pub fn open_verified(&self) -> Result<fs::File, ReleaseDenial> {
        fs::File::open(self.path_verified()?).map_err(|e| ReleaseDenial::new("E_OPTB_SEALED_EXPORT_TAMPERED", format!("open sealed export: {e}")))
    }
    pub fn export_blake3(&self) -> [u8; 32] { self.export_blake3 }
    pub fn byte_len(&self) -> u64 { self.byte_len }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedSandboxExport { sealed: SealedExportFile, elapsed_ms: u64, preflight: PreflightReport }
impl SealedSandboxExport {
    pub fn sealed_export(&self) -> &SealedExportFile { &self.sealed }
    pub fn export_blake3(&self) -> [u8; 32] { self.sealed.export_blake3() }
    pub fn byte_len(&self) -> u64 { self.sealed.byte_len() }
    pub fn elapsed_ms(&self) -> u64 { self.elapsed_ms }
    pub fn preflight(&self) -> &PreflightReport { &self.preflight }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SandboxExportBytes { raw_ndjson: Vec<u8>, export_blake3: [u8; 32], elapsed_ms: u64, preflight: PreflightReport }
impl SandboxExportBytes {
    pub fn raw_ndjson(&self) -> &[u8] { &self.raw_ndjson }
    pub fn export_blake3(&self) -> [u8; 32] { self.export_blake3 }
    pub fn elapsed_ms(&self) -> u64 { self.elapsed_ms }
    pub fn preflight(&self) -> &PreflightReport { &self.preflight }
}

fn audit_single_regular_file_dir(
    dir: &Path, expected_name: &str, max_bytes: u64, size_err_code: &'static str, dir_label: &str,
) -> Result<PathBuf, ReleaseDenial> {
    let cross_err = |msg: String| ReleaseDenial::new("E_OPTB_FORBIDDEN_CROSSING_ARTIFACT", msg);
    let entries = fs::read_dir(dir).map_err(|e| cross_err(format!("read {dir_label} `{}`: {e}", dir.display())))?;
    let (mut found, mut count) = (None, 0usize);
    for entry_res in entries {
        count = count.saturating_add(1);
        if count > MAX_OPTB_CROSSING_DIR_ENTRIES { return Err(cross_err(format!("{dir_label} exceeded file-count cap ({MAX_OPTB_CROSSING_DIR_ENTRIES})"))); }
        let entry = entry_res.map_err(|e| cross_err(format!("iterate {dir_label}: {e}")))?;
        let (path, fname) = (entry.path(), entry.file_name());
        let name = fname.to_str().ok_or_else(|| cross_err(format!("non-UTF-8 filename in {dir_label}")))?;
        let meta = fs::symlink_metadata(&path).map_err(|e| cross_err(format!("lstat `{}`: {e}", path.display())))?;
        let ft = meta.file_type();
        if ft.is_symlink() || !ft.is_file() || name != expected_name {
            return Err(cross_err(format!("forbidden artifact `{name}` in {dir_label} (expected sole regular `{expected_name}`)")));
        }
        if meta.len() > max_bytes { return Err(ReleaseDenial::new(size_err_code, format!("`{name}` size {} exceeds cap {max_bytes}", meta.len()))); }
        found = Some(path);
    }
    found.ok_or_else(|| ReleaseDenial::new("E_OPTB_SANDBOX_ESCAPE_OR_FAILED", format!("{dir_label} missing expected `{expected_name}`")))
}

pub fn validate_crossing_output_dir(crossing_dir: &Path, max_export_bytes: usize) -> Result<Vec<u8>, ReleaseDenial> {
    let export_path = audit_single_regular_file_dir(crossing_dir, "export.ndjson", max_export_bytes as u64, "E_OPTB_EXPORT_QUOTA_EXCEEDED", "sandbox crossing dir")?;
    let file = fs::File::open(&export_path).map_err(|e| ReleaseDenial::new("E_OPTB_FORBIDDEN_CROSSING_ARTIFACT", format!("open `export.ndjson`: {e}")))?;
    let mut raw = Vec::new();
    file.take((max_export_bytes as u64).saturating_add(1)).read_to_end(&mut raw)
        .map_err(|e| ReleaseDenial::new("E_OPTB_FORBIDDEN_CROSSING_ARTIFACT", format!("read `export.ndjson`: {e}")))?;
    if raw.len() > max_export_bytes { return Err(ReleaseDenial::new("E_OPTB_EXPORT_QUOTA_EXCEEDED", format!("export.ndjson exceeded {max_export_bytes} bytes"))); }
    if raw.is_empty() { return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "sandbox produced empty export.ndjson")); }
    Ok(raw)
}

fn is_resource_limit_exit(exit_code: Option<i32>, diag: &str) -> bool {
    if matches!(exit_code, Some(134 | 137 | 139 | 152 | 153)) { return true; }
    let lower = diag.to_ascii_lowercase();
    [
        "out of memory", "cannot allocate memory", "std::bad_alloc", "memory allocation",
        "cpu time limit", "file size limit", "maximum recursion depth", "deterministic timeout",
        "no space left on device", "too many open files", "resource temporarily unavailable",
        "cannot fork", "pthread_create", "failed to create thread", "killed",
    ].iter().any(|k| lower.contains(k))
}

fn open_seccomp_bpf_stdio(bpf_path: &Path) -> Result<Stdio, ReleaseDenial> {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        if !bpf_path.exists() {
            fs::write(bpf_path, build_x86_64_seccomp_bpf()).map_err(|e| setup_err(format!("write seccomp BPF: {e}")))?;
            set_mode_optb(bpf_path, 0o400)?;
        }
        Ok(Stdio::from(fs::File::open(bpf_path).map_err(|e| setup_err(format!("open seccomp BPF: {e}")))?))
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        let _ = bpf_path;
        Err(ReleaseDenial::new("E_OPTB_SECCOMP_UNSUPPORTED", "Linux x86_64 cBPF seccomp enforcement required"))
    }
}

enum StageStdoutSink {
    Diag(thread::JoinHandle<Result<(Vec<u8>, bool), std::io::Error>>),
    SealedExport(thread::JoinHandle<Result<SealedExportFile, ReleaseDenial>>),
}
enum StageStdoutOut { Diag, SealedExport(SealedExportFile) }

struct BwrapStageConfig<'a> {
    elapsed_ms: &'a mut u64, wall_timeout_ms: u64, max_stdout_bytes: usize,
    max_stderr_bytes: usize, stdout_is_export: bool, stage_label: &'a str,
}

fn run_bwrap_stage(mut cmd: Command, seccomp_stdin: Stdio, cfg: BwrapStageConfig<'_>) -> Result<StageStdoutOut, ReleaseDenial> {
    let BwrapStageConfig { elapsed_ms, wall_timeout_ms, max_stdout_bytes, max_stderr_bytes, stdout_is_export, stage_label } = cfg;
    let fail = |msg: String| ReleaseDenial::new("E_OPTB_SANDBOX_ESCAPE_OR_FAILED", msg);
    cmd.stdin(seccomp_stdin).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn().map_err(|e| setup_err(format!("spawn bwrap {stage_label}: {e}")))?;
    let stdout_pipe = child.stdout.take().ok_or_else(|| setup_err(format!("missing stdout for {stage_label}")))?;
    let stderr_pipe = child.stderr.take().ok_or_else(|| setup_err(format!("missing stderr for {stage_label}")))?;
    let mut stdout_sink = Some(if stdout_is_export {
        StageStdoutSink::SealedExport(thread::spawn(move || SealedExportFile::from_reader(stdout_pipe, max_stdout_bytes)))
    } else {
        StageStdoutSink::Diag(spawn_bounded_reader(stdout_pipe, max_stdout_bytes))
    });
    let mut stderr_handle = Some(spawn_bounded_reader(stderr_pipe, max_stderr_bytes));
    let drop_sink = |opt: Option<StageStdoutSink>| match opt {
        Some(StageStdoutSink::Diag(h)) => { let _ = h.join().is_err(); }
        Some(StageStdoutSink::SealedExport(h)) => { let _ = h.join().is_err(); }
        None => {}
    };
    let status = wait_child_bounded(
        &mut child, elapsed_ms, wall_timeout_ms,
        "E_OPTB_SANDBOX_RESOURCE_LIMIT", "E_OPTB_SANDBOX_ESCAPE_OR_FAILED", &format!("Option B {stage_label}"),
        || { drop_sink(stdout_sink.take()); if let Some(h) = stderr_handle.take() { let _ = h.join().is_err(); } },
    )?;
    let stderr_bytes = match join_bounded_pipe(
        stderr_handle.take().ok_or_else(|| fail("stderr handle consumed".into()))?,
        "E_OPTB_SANDBOX_ESCAPE_OR_FAILED", "E_OPTB_SANDBOX_RESOURCE_LIMIT", stage_label, "stderr", max_stderr_bytes,
    ) {
        Ok(b) => b,
        Err(e) => { drop_sink(stdout_sink.take()); return Err(e); }
    };
    let classify_fail = |diag: String| {
        let code = if is_resource_limit_exit(status.code(), &diag) { "E_OPTB_SANDBOX_RESOURCE_LIMIT" } else { "E_OPTB_SANDBOX_ESCAPE_OR_FAILED" };
        ReleaseDenial::new(code, format!("Option B {stage_label} failed (exit {:?}): {diag}", status.code()))
    };
    match stdout_sink.take().ok_or_else(|| fail("stdout sink consumed".into()))? {
        StageStdoutSink::Diag(h) => {
            let out_b = join_bounded_pipe(h, "E_OPTB_SANDBOX_ESCAPE_OR_FAILED", "E_OPTB_SANDBOX_RESOURCE_LIMIT", stage_label, "stdout", max_stdout_bytes)?;
            if !status.success() { return Err(classify_fail(format!("{}\n{}", String::from_utf8_lossy(&out_b), String::from_utf8_lossy(&stderr_bytes)))); }
            Ok(StageStdoutOut::Diag)
        }
        StageStdoutSink::SealedExport(h) => {
            let sealed_res = h.join().map_err(|_| fail(format!("{stage_label} stdout reader panicked")))?;
            if let Err(ref d) = sealed_res { if d.code == "E_OPTB_EXPORT_QUOTA_EXCEEDED" { return Err(d.clone()); } }
            if !status.success() { return Err(classify_fail(String::from_utf8_lossy(&stderr_bytes).into_owned())); }
            Ok(StageStdoutOut::SealedExport(sealed_res?))
        }
    }
}

fn new_hardened_bwrap_cmd(
    bwrap_bin: &Path, lean_bin_dir: &Path, lean_sysroot: &Path, lean_path_inside: &str,
    tmp_cap: u64, canonical_base_dir: Option<&Path>,
) -> Command {
    let mut cmd = Command::new(bwrap_bin);
    cmd.env_clear().args(["--unshare-all", "--unshare-user", "--disable-userns", "--assert-userns-disabled", "--cap-drop", "ALL", "--die-with-parent", "--new-session", "--seccomp", "0", "--ro-bind", "/nix/store", "/nix/store"]);
    if let Some(base_dir) = canonical_base_dir { cmd.arg("--ro-bind").arg(base_dir).arg("/base"); }
    cmd.args(["--proc", "/proc", "--dev", "/dev", "--size"]).arg(tmp_cap.to_string())
        .args(["--tmpfs", "/tmp", "--chdir", "/work", "--setenv", "HOME", "/tmp", "--setenv", "TMPDIR", "/tmp", "--setenv", "PATH"]).arg(lean_bin_dir)
        .args(["--setenv", "LEAN_SYSROOT"]).arg(lean_sysroot).args(["--setenv", "LEAN_PATH", lean_path_inside]);
    cmd
}

pub fn elaborate_and_export_in_sandbox_sealed(
    policy: &OptionBSandboxPolicy, toolchain: &PinnedToolchain, mod_name: &str,
    untrusted_lean_source: &str, export_roots: &[&str], read_only_base_olean_dir: Option<&Path>,
) -> Result<SealedSandboxExport, ReleaseDenial> {
    let preflight = preflight_check_option_b_lean_source(untrusted_lean_source)?;
    let OptionBSandboxPolicy {
        cpu_seconds_cap, address_space_bytes_cap, nproc_cap, work_tmpfs_bytes_cap,
        out_tmpfs_bytes_cap, wall_timeout_ms, max_export_bytes, max_diag_bytes,
        ref bwrap_bin, ref prlimit_bin, ref shell_bin, ref cat_bin,
    } = *policy;

    validate_safe_lean_ident(mod_name, "module name")?;
    if mod_name.contains('.') { return Err(ReleaseDenial::new("E_OPTB_INVALID_IDENTIFIER", format!("module `{mod_name}` must be a single segment"))); }
    if export_roots.is_empty() { return Err(ReleaseDenial::new("E_OPTB_INVALID_IDENTIFIER", "export_roots must be non-empty")); }
    for root in export_roots { validate_safe_lean_ident(root, "export root")?; }

    let canon = |p: &Path, lbl: &str| fs::canonicalize(p).map_err(|e| setup_err(format!("canonicalize {lbl} `{}`: {e}", p.display())));
    let canonical_lean = canon(toolchain.lean_bin(), "lean")?;
    let canonical_leanexport = canon(toolchain.leanexport_bin(), "leanexport")?;
    let lean_bin_dir = canonical_lean.parent().ok_or_else(|| setup_err("lean has no parent bin dir".into()))?;
    let lean_sysroot = lean_bin_dir.parent().ok_or_else(|| setup_err("lean bin has no parent sysroot".into()))?;
    let canonical_base_dir = read_only_base_olean_dir.map(|d| canon(d, "base olean dir")).transpose()?;

    let ephemeral = EphemeralPrivateDir::create("sandbox")?;
    let input_dir = create_private_subdir(ephemeral.path(), "input", 0o700)?;
    let stage1_work = create_private_subdir(ephemeral.path(), "work", 0o700)?;
    let src_file = input_dir.join(format!("{mod_name}.lean"));
    fs::write(&src_file, untrusted_lean_source.as_bytes()).map_err(|e| setup_err(format!("stage lean input: {e}")))?;
    set_mode_optb(&src_file, 0o400)?; set_mode_optb(&input_dir, 0o500)?;

    let bpf_path = ephemeral.path().join("seccomp.bpf");
    let stage1_seccomp = open_seccomp_bpf_stdio(&bpf_path)?;
    let tmp_cap = work_tmpfs_bytes_cap.clamp(1024 * 1024, 64 * 1024 * 1024);
    use noble_pcc_elf_core::tcb_parsers::base_olean_stage_core::{validate_sandbox_lean_path_order, LeanPathEntryKind};
    let (lean_path_inside, lp_kinds): (&str, &[LeanPathEntryKind]) = if canonical_base_dir.is_some() {
        ("/base:/work", &[LeanPathEntryKind::StagedBaseDir, LeanPathEntryKind::OutOleanDir])
    } else {
        ("/work", &[LeanPathEntryKind::OutOleanDir])
    };
    validate_sandbox_lean_path_order(canonical_base_dir.is_some(), lp_kinds).map_err(|e| setup_err(format!("invalid sandbox LEAN_PATH order: {e:?}")))?;
    let mut elapsed_ms = 0u64;
    let prlimit_args = |fsize: u64| [
        format!("--cpu={cpu_seconds_cap}"), format!("--as={address_space_bytes_cap}"),
        format!("--fsize={fsize}"), format!("--nproc={nproc_cap}"),
        format!("--nofile={OPTB_SANDBOX_NOFILE_CAP}"), "--".to_string(),
    ];

    let mut cmd1 = new_hardened_bwrap_cmd(bwrap_bin, lean_bin_dir, lean_sysroot, lean_path_inside, tmp_cap, canonical_base_dir.as_deref());
    cmd1.arg("--ro-bind").arg(&input_dir).arg("/in").arg("--bind").arg(&stage1_work).arg("/work").arg("--")
        .arg(prlimit_bin).args(prlimit_args(work_tmpfs_bytes_cap))
        .arg(&canonical_lean).args(["-j", "1", "-R", "/in", "-o"]).arg(format!("/work/{mod_name}.olean")).arg(format!("/in/{mod_name}.lean"));
    let _ = run_bwrap_stage(cmd1, stage1_seccomp, BwrapStageConfig {
        elapsed_ms: &mut elapsed_ms, wall_timeout_ms, max_stdout_bytes: max_diag_bytes,
        max_stderr_bytes: max_diag_bytes, stdout_is_export: false, stage_label: "stage-1 untrusted lean",
    })?;

    let olean_path = audit_single_regular_file_dir(&stage1_work, &format!("{mod_name}.olean"), work_tmpfs_bytes_cap, "E_OPTB_SANDBOX_RESOURCE_LIMIT", "stage-1 work dir")?;
    set_mode_optb(&olean_path, 0o400)?; set_mode_optb(&stage1_work, 0o500)?;

    let stage2_seccomp = open_seccomp_bpf_stdio(&bpf_path)?;
    let fsize_cap = (max_export_bytes as u64).saturating_add(1).max(MIN_SANDBOX_FSIZE_BYTES);
    let mut cmd2 = new_hardened_bwrap_cmd(bwrap_bin, lean_bin_dir, lean_sysroot, lean_path_inside, tmp_cap, canonical_base_dir.as_deref());
    cmd2.arg("--ro-bind").arg(&stage1_work).arg("/work").arg("--size").arg(out_tmpfs_bytes_cap.to_string()).args(["--tmpfs", "/out", "--"])
        .arg(prlimit_bin).args(prlimit_args(fsize_cap))
        .arg(shell_bin).args(["-eu", "-c", "exec </dev/null; exp_bin=\"$1\"; cat_bin=\"$2\"; mod=\"$3\"; shift 3; \"$exp_bin\" \"$mod\" -- \"$@\" > /out/export.ndjson; \"$cat_bin\" /out/export.ndjson", "optb-export"])
        .arg(&canonical_leanexport).arg(cat_bin).arg(mod_name);
    for root in export_roots { cmd2.arg(root); }
    let StageStdoutOut::SealedExport(sealed) = run_bwrap_stage(cmd2, stage2_seccomp, BwrapStageConfig {
        elapsed_ms: &mut elapsed_ms, wall_timeout_ms, max_stdout_bytes: max_export_bytes,
        max_stderr_bytes: max_diag_bytes, stdout_is_export: true, stage_label: "stage-2 pinned leanexport",
    })? else {
        return Err(ReleaseDenial::new("E_OPTB_SANDBOX_ESCAPE_OR_FAILED", "stage-2 returned unexpected stdout variant"));
    };
    Ok(SealedSandboxExport { sealed, elapsed_ms, preflight })
}

pub fn elaborate_and_export_in_sandbox(
    policy: &OptionBSandboxPolicy, toolchain: &PinnedToolchain, mod_name: &str,
    untrusted_lean_source: &str, export_roots: &[&str], read_only_base_olean_dir: Option<&Path>,
) -> Result<SandboxExportBytes, ReleaseDenial> {
    let SealedSandboxExport { sealed, elapsed_ms, preflight } = elaborate_and_export_in_sandbox_sealed(
        policy, toolchain, mod_name, untrusted_lean_source, export_roots, read_only_base_olean_dir,
    )?;
    let export_blake3 = sealed.export_blake3();
    let cap = usize::try_from(sealed.byte_len()).map_err(|_| ReleaseDenial::new("E_OPTB_SEALED_EXPORT_TAMPERED", "export size overflow"))?;
    let mut raw_ndjson = Vec::with_capacity(cap);
    sealed.open_verified()?.read_to_end(&mut raw_ndjson)
        .map_err(|e| ReleaseDenial::new("E_OPTB_SEALED_EXPORT_TAMPERED", format!("read sealed export: {e}")))?;
    Ok(SandboxExportBytes { raw_ndjson, export_blake3, elapsed_ms, preflight })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBExprAst {
    BVar(u64), Sort(u64), Const(String), App(Box<OptionBExprAst>, Box<OptionBExprAst>),
    Lam { ty: Box<OptionBExprAst>, body: Box<OptionBExprAst> },
    ForallE { ty: Box<OptionBExprAst>, body: Box<OptionBExprAst> },
    LetE { ty: Box<OptionBExprAst>, val: Box<OptionBExprAst>, body: Box<OptionBExprAst> },
    Proj { type_name: String, idx: u64, struct_expr: Box<OptionBExprAst> },
    NatVal(String), StrVal(String),
}
impl OptionBExprAst {
    pub fn app(func: Self, arg: Self) -> Self { Self::App(Box::new(func), Box::new(arg)) }
    pub fn app_chain(head: Self, args: Vec<Self>) -> Self { args.into_iter().fold(head, Self::app) }
}

pub use super::receipt::OptionBStatementAuthority;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBExpectedDefValue {
    ExactDefValueAst(OptionBExprAst),
    ByteListMatchingBlake3 { is_chunked_list: bool, expected_blake3: [u8; 32], expected_len: usize },
    CompanionTheoremAst(OptionBExprAst),
    BehavioralSpecAstDigest { expected_ast_blake3: [u8; 32] },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBExpectedDef { pub name: String, pub expected: OptionBExpectedDefValue }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBTargetBinding {
    pub spec_id: [u8; 32], pub contract_id: [u8; 32], pub abi_id: [u8; 32],
    pub candidate_ssa_blake3: [u8; 32], pub artifact_blake3: [u8; 32],
    pub theorem_name: String, pub expected_defs: Vec<OptionBExpectedDef>,
}

/// Protected Noble semantics namespace prefixes owned exclusively by compiled-in base closures
/// (ZERO unpinned declarations allowed anywhere in the export DAG under these namespaces).
const OPTB_PROTECTED_NOBLE_NAMESPACES: &[&str] = &[
    "NobleMemSem", "X86_64MemSem", "X86_64LoopInv", "X86_64Avx2Sem", "X86_64Fnv1aSem",
    "X86_64MemEqSem", "X86_64CksumSem", "X86_64RespIndexSem", "X86_64CallLinkSem",
    "X86_64ContractSwapSem", "X86_64StoreWorldSem", "X86_64RegAllocSem", "X86_64RegAllocLinkedSem",
    "X86_64RegAllocSuperoptSem", "X86_64HardeningSem", "NobleRfc8439Sem",
    "NobleAuthorityInterfaceSem", "NobleComposedNvmeAuthE2E", "NobleNvmeQueueReflectiveSem",
    "NobleOptionBTactics",
];

const OPTB_PROTECTED_PRELUDE_NAMESPACES: &[&str] = &[
    "Init", "Std", "Lean", "Eq", "Nat", "Bool", "And", "Exists", "False", "True", "Iff",
    "LE", "LT", "GT", "GE", "Decidable", "BEq", "BitVec", "UInt8", "UInt16", "UInt32", "UInt64",
    "Fin", "List", "Array", "Prod", "String", "Option", "Char", "ByteArray", "Subtype",
    "Membership", "Unit", "PUnit", "Empty", "Add", "Sub", "Mul", "Div", "Mod", "HAdd", "HSub",
    "HMul", "HDiv", "HMod", "Append", "HAppend", "OfNat", "Not", "Or", "Ne", "instLENat",
    "instLTNat", "instHAdd", "instHSub", "instHMul", "instHDiv", "instHMod", "instSubNat",
    "instMulNat", "instHAppendOfAppend", "List.instAppend", "UInt8.instOfNat", "instOfNatNat",
    "instDecidableEqNat", "instDecidableEqBool", "instBEqOfDecidableEq",
    // Wave-3 P1-2: remaining Lean 4.35 core prelude axioms & root namespaces.
    "propext", "Classical", "Nonempty", "Quot", "Quotient", "Int", "USize", "ISize", "Int8",
    "Int16", "Int32", "Int64", "HEq", "PProd", "Sigma", "PSigma", "Sum", "GetElem", "ShiftLeft",
    "HShiftLeft", "ShiftRight", "HShiftRight", "AndOp", "HAnd", "OrOp", "HOr", "XorOp", "HXor",
    "Pow", "HPow", "Neg", "DecidableEq", "instAddNat", "instOfNat",
    // Wave-4 P2-3: remaining root Lean 4.35 prelude instances & types.
    "instHShiftLeft", "instHShiftRight", "instHAnd", "instHOr", "instHXor", "instHPow",
    "instNegInt", "instLEInt", "instLTInt", "instDecidableEqBitVec", "instOfNatBitVec",
    "Inhabited", "PLift", "ULift", "PSum", "PEmpty",
];

/// Compiled-in pinned base declaration closure for Option B `ExportDag` verification.
///
/// Private fields, NO `Deserialize`, NO `Default` — production callers MUST use compiled-in
/// constructors (`compiled_in_minimal()` / `compiled_in_store_world()`) rather than supplying
/// unreviewed base declaration maps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBPinnedBaseClosure {
    closure_id: &'static str,
    /// Required anchor `(decl_name -> canonical structural BLAKE3 digest)` pins that MUST appear
    /// in the export DAG and match bit-for-bit.
    required_decl_digests: BTreeMap<String, [u8; 32]>,
    /// Complete compiled-in table of allowed base declarations `(decl_name -> structural BLAKE3)`
    /// under `protected_namespace_prefixes`. Any declaration in the export DAG under a protected
    /// prefix MUST exist in `required_decl_digests` or `allowed_base_decl_digests` AND match its
    /// exact compiled-in digest.
    allowed_base_decl_digests: BTreeMap<String, [u8; 32]>,
    /// Namespace prefixes owned exclusively by the pinned base closure (any unpinned declaration
    /// under these prefixes is rejected as an injected/shadowed base declaration).
    protected_namespace_prefixes: Vec<String>,
}

fn decode_hex32_const(hex: &str) -> [u8; 32] {
    let bytes = hex.as_bytes();
    assert!(bytes.len() == 64, "compiled-in Option B pin must be 64 hex chars");
    let mut out = [0u8; 32];
    let nibble = |b: u8| -> u8 {
        assert!(b.is_ascii_hexdigit(), "invalid hex digit in compiled-in Option B pin");
        match b {
            b'0'..=b'9' => b.saturating_sub(b'0'),
            b'a'..=b'f' => (b.saturating_sub(b'a')).saturating_add(10),
            _ => (b.saturating_sub(b'A')).saturating_add(10),
        }
    };
    let mut i = 0;
    while i < 32 {
        out[i] = (nibble(bytes[usize::saturating_mul(2, i)]) << 4) | nibble(bytes[(usize::saturating_mul(2, i)).saturating_add(1)]);
        i = i.saturating_add(1);
    }
    out
}

/// Compiled-in StoreWorld anchor declaration structural digests (`OPTB_BASE_DECL_DIGEST_DOMAIN`).
/// Populated from the pinned Lean 4.35 `X86_64StoreWorldSem` export closure (each inductive root
/// cryptographically commits to all of its constructors and recursors).
const PINNED_OPTB_STORE_WORLD_REQUIRED_DECLS: &[(&str, &str)] = &[
    ("X86_64StoreWorldSem.StoreWorldProg", "9f6a74a8445db2806f353562d144ff2194856e0ff37a47fc0e087091489166de"),
    ("X86_64StoreWorldSem.StoreWorldStmt", "9d5f7736e332cebca6d135d514116b317801b277848d492020f79ba859382974"),
    ("X86_64StoreWorldSem.StoreWorldEntryPre", "708a5e1d958a99da4c3bb293f128e782388ea78ae55cff7619c0885ca1cb4842"),
    ("X86_64StoreWorldSem.SWEntryPreSat", "a9751b443d845326b5d6bcc3e4eaaa02c6113cceb53e89df0d6bdd454c386db3"),
    ("X86_64StoreWorldSem.evalStoreWorldProg", "430e492429fa817ea52485a745af4a9197ca53504dfedba2f821fb284809af4f"),
    ("X86_64StoreWorldSem.swStepBound", "4ef6200b28bb3e0a92624f52ecbda504157df0aac1b38db29deb6f8577fef6b1"),
    ("X86_64CallLinkSem.CallLinkState", "f9835426bb424a90a8c6927b0322ece9825c5060a7a00c0d560e1a4b627bfca7"),
    ("X86_64CallLinkSem.LinkedCallee", "c25fc50772083b88445817361025a1890fe1c1fc4c8b850b927904d49df7063a"),
    ("X86_64CallLinkSem.initCallLinkState", "b669c069b19a6e425eabae40192cd4e398e9847cad824330de6cac84a99d6e9d"),
    ("X86_64CallLinkSem.CallerSavedHavoc", "0cec742a409f1bdf30f8532049ff540c3bfa2b6facb43732fe0ebadae9b88f7b"),
    ("X86_64CallLinkSem.StackMemDisjoint", "8642c41cbc983f9345e2b5ab2afe611886a5f98924011ee54b762427abfceb2c"),
    ("X86_64MemSem.MemAbiInitState", "6a2a72e9f3a420353ec616f43908abf12470d641b974188ec89f92de79cc5311"),
    ("NobleMemSem.memFramePreserved", "1f5bb14864288ff3f8a53946c6ba6e1f78ae72e46868cdd646a6cbca47498eb3"),
    ("NobleMemSem.MemRange", "68535563f3e2c2ae2637ac62ad6de599af151f156ebdde2e734c36b2d887ffde"),
    ("NobleMemSem.Mem", "cbeefbe9e17c94895ef204c8e3f097b18af42330361e01191ea5af15c3a1d5e2"),
];

/// Compiled-in StoreWorld + RFC 8439 + NonVacuous allowed transitive base declaration digests.
const PINNED_OPTB_STORE_WORLD_ALLOWED_DECLS: &[(&str, &str)] = &[
    ("X86_64StoreWorldSem.validateStoreWorldLinked", "c8ddab38bce5373fe8989429944c15a653879d468bbc1eb1326cfbfc3419761c"),
    ("X86_64StoreWorldSem.validateStoreWorldLinked_sound", "eecad168b888b5dd163e20daf0b19683a2b3ee51b5f2c44ca1176823e2af2b0c"),
    ("X86_64StoreWorldSem.ExecStoreWorldLinked", "b60cd471555abe7f67f3154d47b4ce8c9f854ddb8a40364ebd7de1f81cb34b4d"),
    ("X86_64StoreWorldSem.ExecStoreWorldLinkedWithRes", "e0247816eb4a48a2d7ae29c9545c2646cddfa5e4cc2e2ac0c29fc3aff2a30022"),
    ("X86_64StoreWorldSem.swInclusiveStepBound", "f2bed6d8afb527a2324d026265a36818455feac1bacb4961d59b2380c3df29e0"),
    ("X86_64StoreWorldSem.validateStoreWorldLinked_inclusive_sound", "98d5e1607e8883a2348cc01b79489184986c36d63059839e942b154ecc0b53e1"),
    ("X86_64CallLinkSem.rfc1071_cksum_u8_callee_sound", "627278539d916553e45e110b4d001cb2766844973eca682a6ed87e6efe935bf2"),
    ("X86_64CallLinkSem.rfc1071_cksum_u8_resource_sound", "c3a7e77a1577f52ccecb81b97a464803c96acfbaeafa197b888441f47f90bdda"),
    ("X86_64CallLinkSem.rfc1071_frame_preserving", "0d425f203fb6e14862401f43f63cbe977ed13c57ab28660f015f1a3ea20b2667"),
    ("X86_64CallLinkSem.fnv1a_hash_u8_callee_sound", "78d719c21642fa31a23bb6dd3b902677186f8736264c1050768999201fa21b0a"),
    ("X86_64CallLinkSem.fnv1a_hash_u8_resource_sound", "d21960840c43f8fe822a4cc7330c184f4e28f57848e73291adc4df7a110fe398"),
    ("X86_64CallLinkSem.fnv1a_frame_preserving", "2f0c6377a1b544f563d350f95b57024eea6678ab7f5b2195979a05632b71d15f"),
    ("X86_64CallLinkSem.bytes_eq_avx512_callee_sound", "db53b2d4e3633d7fcaf14b58cff44f1b4ff8fe60ef665ed19fb75af4dee3e255"),
    ("X86_64CallLinkSem.bytes_eq_avx512_resource_sound", "a96184188622df87f6c38357a647d7097af9b982216bc35689450ad8e5b1c1d1"),
    ("X86_64CallLinkSem.bytesEq_frame_preserving", "0410674cf224779e720b05e8833b30b24d1340323fb7707f98f7aeb5ab3e307b"),
    ("X86_64CallLinkSem.resp_index_lf_avx512_callee_sound", "a39b4e9365a80f67c411eb6de66f12f279307b1d296e0fd72e1b73557b436dbc"),
    ("X86_64CallLinkSem.resp_index_lf_avx512_resource_sound", "f290b594d2b29f08e3e56555749bbda9af49476457c6be38afdd1f836080e22a"),
    ("X86_64ContractSwapSem.byteClassScannerContract", "f37e4d5337cf26b5097912dd9a79a2c7091cf7cc4f2ad399cfb836d0af9da27e"),
    ("X86_64ContractSwapSem.byteClassScanner_frame_preserving", "1d3c6a20e1b93a7aa542952e133afe78ce2abc1b5ed7dc07691df834c0872df4"),
    ("X86_64ContractSwapSem.execK1Avx2Callee", "707a608d2d450111dd17d763d753800c86707b6bacb6b878c65f2c32587e5747"),
    ("X86_64ContractSwapSem.execK1Avx2PeakStack", "e049ed000d812a561b35abdc84c49ae2c1f316817ba4a065cb5e3bbbf70575d6"),
    ("X86_64ContractSwapSem.k1_avx2_callee_sound", "18dbb5a9ad5b0aeed77125e7114245e2a634fa7d0488943c0fffb350b953e90b"),
    ("X86_64ContractSwapSem.k1_avx2_resource_sound", "c43ad5216cd244e2f9ff71947629d6485cbb31906e6943347926a1a51a29c09a"),
    ("X86_64StoreWorldSem.checkStoreWorldSafe", "1db7b302111ef5acba95b8dcb543c263c56dc0addb9345a510645dd718c2dcf8"),
    ("X86_64StoreWorldSem.checkStoreWorldSafe_sound", "a7ba6bcd1e20dc36fb6d6f037454e6c33637625ccd81d7952e222d97c4d25459"),
    ("X86_64StoreWorldSem.checkStoreWorldSafeWithCallees", "a8f23e14474b58e0af1a8944213831026d662618dc847f277e67aec2e9077749"),
    ("X86_64StoreWorldSem.checkStoreWorldSafeWithCallees_sound", "e147f00361bd4431d35413220167b6267f9b2839db2d8aac4687a7340189d1f0"),
    ("X86_64StoreWorldSem.swStaticStackBound", "f976459137c4c07dfa222651cd13ac45e1aab9fc3aae97a6207c8d20550f3d99"),
    ("X86_64StoreWorldSem.checkSWEntryPreSat", "ea8140f9824ddd6d34d7d902e87a38b7ba3470376b76e99cd844f269d1d062e5"),
    ("X86_64StoreWorldSem.checkSWEntryPreSat_sound", "32bab1e1490ffbece785c060efd2aad1e8ecc9d1a6f6a367d360f073a12d8ad0"),
    // A stack-bound witness imports the full theorem directly, without the weaker wrapper.
    ("X86_64StoreWorldSem.checkSWEntryPreSat_sound_full", "6bbb92561bf5354a0cd59524aabe9027f2a95ea3c7e6e0248978e8175586c966"),
    ("X86_64StoreWorldSem.SWProgSafe", "bd2845735358c9ea34c9c48d3be077fad4fccfa03e655b79859dfcec0eb69313"),
    ("X86_64StoreWorldSem.SWStmtSafe", "e2868b7ed6d837031e6383877d3afd76a4a210bbec7f3ae891bb1b285095bb92"),
    ("X86_64StoreWorldSem.SWStmtSafe.eq_11", "9ceefb6121e63e17c33b6c7813366e18111647c5af27d6d887071438f504160c"),
    ("X86_64StoreWorldSem.SWStmtSafe.eq_13", "810532f991cc79a541417e9c5dec837cd86ebd68b1c5f54a509411531e84e840"),
    ("X86_64StoreWorldSem.evalStoreWorldStmt.eq_11", "9cd68b062d02a6c7fd2c3b9e95d4ae35f7d9ae0d2db0d217a492053c2ca3ed94"),
    ("X86_64StoreWorldSem.evalStoreWorldStmt.eq_13", "abe3c8bf55e80f8da2d97db66567b47f6d2452310b6b81e56676dd27c2933919"),
    ("X86_64StoreWorldSem.evalStoreWorldStmt_preserves_unwritten", "a1d4d59fdb8d915b5cb6df013cc301e142c7a7fac375fcc84d92af974ce2c1bf"),
    ("NobleRfc8439Sem.chacha20Block", "5be8855649eec9ec6ea321a79293da2467a2f22ee133ed8cdf141db91293cd5d"),
    ("NobleRfc8439Sem.rfc232Key", "b451cb2f3a87ff1e68a0a8b64bfc244009483931c4625a7805ac44644ee99c68"),
    ("NobleRfc8439Sem.rfc232Nonce", "d9e0ccc533ec7b5bd9e1c9c038eb97c6fdeda0342b1ef1f4b00402306e50daf7"),
    ("NobleRfc8439Sem.rfc232ExpectedBlock", "20a74ed5d260f6d5b08d92d53d31ed09c6fb57c83868dd0a4eb54285000d7685"),
    ("NobleRfc8439Sem.rfc8439_2_3_2_chacha20_block_vector", "82d842356d1d05b2f96fe966baf70eeef01fee36a3f4feb9e0f98cb7550fa87a"),
    ("NobleOptionBTactics.NobleNonVacuous", "bd04892608699b35fd63bee93efae82af21661d68ff9ab12ebdb0ca3d6dc8341"),
    ("NobleOptionBTactics.noble_nonvacuous_of_witness", "12b39de536079434f9285927176c462d68b6212cd84ac38ccae19456b1b153f3"),
    ("X86_64MemSem.emptyMem", "2286df73d0de2e3c2fe113f35576880db1693e328b8a318246947dd6f35b847e"),
];

/// Compiled-in Lean 4.35 core prelude allowed declaration structural digests (closes P0-2 prelude
/// forgery: any `Eq`/`Nat`/`Bool`/`And`/`Exists`/`False`/`True`/`LE`/`BitVec`/`UInt8`/`List`/`Prod`/
/// `String`/arithmetic/logic declaration appearing in an Option B export MUST match Lean 4.35).
const PINNED_OPTB_LEAN435_CORE_PRELUDE_DECLS: &[(&str, &str)] = &[
    ("Eq", "945d1607787fa271f4eeef336afabd16d742a15e07632252eaf1f8fa2de0da95"),
    ("Nat", "bea733e6bc14982770a0dfb11462aa0b55009622b17e200c6582b0a886e208a8"),
    ("Nat.add", "2ef23ffc0045c2c6afe85da5eab6d185bdaf8b4e89a52f7f4cc67c5e2c9b34a4"),
    ("Bool", "50fe9bbc19e652adade4e56f1940d8d1b02c5013c4efb81a72e5a5ba7d539ac1"),
    ("And", "1f1420e1f2b95e47a663dacfdfe1e3603ef47480bdf24fd9b65510be1ccb07a8"),
    ("Exists", "07c5f5a3730a527ccc19c6b88e745ebebc926827e8ff526795a87df74344deeb"),
    ("False", "3343e84e4cc611ddf3ecf4ab2d3738ac6e9b6e5c21bd94c6aed2b4f1468b131c"),
    ("True", "8905b50c4783252bbc313160007d420e43debbdf6544005837fe94dc9be7c651"),
    ("LE", "25e251b1929487d076ca78d84276f6559948805997d8d7da18a5cf20683872af"),
    ("LE.le", "7cda5beb8784396ab2d81a60abdeddd4469d2788af10817fd3c7587991724a8c"),
    ("BitVec", "c0d32588abb9a940fd060cb45e99cb0266afce05f303761bcdf2ee196057a80b"),
    ("UInt8", "bb7a6bbdd5f7058c7eaa34cbda614f2fadf0172d749490f9bd220ee3aeba339b"),
    ("List", "b8f11cf61425a84fcb6e78c8216758d579d9e359ac71d8dcce36e94a21cbd9e7"),
    ("Prod", "54c90dc6558f560a214ba0362e95b044057fc9d6bb188c6e27c662d3f5eab85a"),
    ("String", "14b9b78e8ed55206dcd9c74211ff941b7564eca32f4de2a7a9c8c8e95244e4cc"),
    ("List.flatten", "e90914fa03b1be5762132c17754bc9b440a3c1689e75df322fe3881946dc41ee"),
    ("OfNat.ofNat", "df93aaa019556a5672088fe3b5df9da8207ed062729db9aea03e95aba153c982"),
    ("instOfNatNat", "5d9866ee98abdd0ad2d4ec2c6c4b59c13ad03b450dbe0139f70c403e66adde05"),
    ("UInt8.instOfNat", "384d81563e6ea1177cb339ed75b639514388d2265eb0b9e02b2c209c61bc55ed"),
    ("instLENat", "ca72dd605ad69bc6443319944b487450c217398618c5bd004c15e3a791809640"),
    ("HAdd.hAdd", "01761e4bb0c4666eaba11ce2b8731ca1591103b4b6677df0b9060e28457b8ccb"),
    ("instHAdd", "e4d1cdd1ecda4590c358cfb1be449467d74ccc9a8483fe88945b75958ff381b7"),
    ("BitVec.instAdd", "65ebca1a5380ad21ce1c8b5cc5ee71592f02565e4dff004991f4c09cda0ffc3a"),
    ("BitVec.ofNat", "418d4535fd218d44fb9dfaa983f4f5a49de976f970e5281e15259450e5208ba5"),
    ("BitVec.toNat", "f877fb06b1d69053a79f127b1c6d8db5ffee7c91e2814b8402c3467a4ddabd00"),
    ("HMod.hMod", "1b171c4b3843a944d07d74e44533364a8c97d841572963be15744a8f56b8a229"),
    ("instHMod", "19a38b9f046cb9f51d2fb22ba2511e0a2da5f778e33f7cef3cca2bf4ad0ca581"),
    ("Nat.instMod", "6f3e218b546a31049caf7f79c5e9aa8ea47a0dfd22ad7dd269fb77d45ad54186"),
    ("HAppend.hAppend", "14a2518a0aee598723f3a3f253b95e4a1b913b904ce25c80e50341d817caf765"),
    ("instHAppendOfAppend", "68dafb99c9f4b2f72cdaa42ebb52c0a911a417e42d5fc78881ac0e1b00ecbfe8"),
    ("List.instAppend", "c73066b3e5c251e1174ce9322050f082d945f75eb73f92c7a6e837d246eac0d1"),
    ("Not", "f5a07c875fd9a8cc8e6f9b6d29617315026a443404daf9ab7ed2c7f2b6e6edc8"),
    ("Or", "446d9a1e86a29552af8ca33dbb8eabe6e6c4eeb97916e4a5e702077d5087e75c"),
    ("Ne", "6ff154e02978310ea4cfb4b2ef654292303f83af09072b9330510463f98a5146"),
    ("Iff", "eb3e220826910cac142da7630b8d0c7de19ce6860a41feb8cdf2d83ba2937713"),
    ("LT", "4d2abb8fb519f9f469aa0eedee902df17776c2f3f03c511b9baad45b33c36e40"),
    ("LT.lt", "b6ab61d1a739bfc820670b304f019b73eb71fc9b021227b0510384a1c23807df"),
    ("GT.gt", "c2265cc6e30ab1458909af19ab11bf9435fbd309a839ba7b4b5ba7e9bc44ec68"),
    ("GE.ge", "32a08614e6399f92dfdff46fb1282f7dc3c81fb8e774b5cb555f58067ece1b23"),
    ("Decidable", "7f5dab14d59be41c38643432ac52dd678a197e78930a5e1abd9067d1cc937723"),
    ("BEq", "4051191f65ae88d643ffaf2e917a796735dbb9e088d80f511b1d87c39b0ec4ff"),
    ("BEq.beq", "7187571aa9cde1d2e779c3f4b58b311657dab0596798a3fc8ad0272f3544dee3"),
    ("Sub", "b404bc786199177b16b37dd53d77e2181366769797180c6a4425ddf4ac451e95"),
    ("Sub.sub", "0252c7bf85edc46c07c446357fa3f3a7b0833af99535d746b4d14230ecf4c1e4"),
    ("HSub", "ff151c79c97713c40e263d08c2f0e2f1515e179a212cb274ee28e3b168a3aec2"),
    ("HSub.hSub", "6c6b43655ec38b6c99f43cd060b894d6d74eb43947f0d5607911a64028f672ff"),
    ("HMul", "35b05beacf3c5591c9ce8bd928ce5d37b230092048fb815b7b8889f02aed4dbf"),
    ("HMul.hMul", "6e4f5ee4267e81713c8eb217b5125bd2911e32846d1ebdfcb255d0f167cd5ab2"),
    ("HDiv", "a2eaaa2c09723d7e2afd3e8d16f1bea48fc370aa38a5ce380a37653c7b4b170b"),
    ("HDiv.hDiv", "44a0365a8cf684086cf7ffa3e3bb8eee85f6673a7a1eb2704791ee43b8a4f4f4"),
    ("Subtype", "0c95911f8ffa63f2c48bdb9268a1a8ead6ce98b83b1a59c75387f028d2072ef1"),
    ("Membership", "cc5c9be1dc9574213c5a01e914d8baa48866a293fe40e70c3fb3a4df23f4e2a1"),
    ("Unit", "5d8e7229f0bca92b3471e33a81a47a97700e4e6aaf044f93f6977043ac8458d5"),
    ("PUnit", "3f59ba81f4936db933c34589724ac7c4e2eaefea1a527cadb537b7744f306e88"),
    ("Empty", "bd1f9ac873d5f250f08c9bc811d0ff1d3d7bc25a5f9f59c4e7eb4fffae0e809b"),
    ("UInt16", "b30b690ab02de35d9dcacaf4b0a5fa8c39521311f172f18df562261e64300a0d"),
    ("UInt32", "09ed4aeb2f9252978f3e2513d574afe304183a7af4e004de09db49a243ac2084"),
    ("UInt64", "9a4b6abf1e33047436ed382f75b7b3750eb6dbec65e7d5e811d39489304ab6c9"),
    ("Fin", "ecbc24b8939eb4b7f4736b7e24cd1709802269d7b4ec56ef950811b08a688e05"),
    ("Array", "8374e667f42c67545a813821bac539963a5c67dd8182be3a9421ba24211e3e6f"),
    ("Option", "42dd580a95c6a7203648f8bc87e3d10f5520ba5380fd0ce6fb208144736a4663"),
    ("Char", "eafb94f98bb9dbec460a3fb0be7d8349aa75b936eabfda346d74786e2fe46744"),
    ("ByteArray", "1a16d8237d778329917bf9fa69cbedffd44383918cfa11ebd6b770e2c99fce2a"),
    ("Append", "283df9c0494fe44da380f30a2d39c42d51ffbdd2db5ee1300a7b001c64be72fd"),
    ("Append.append", "a399a143447f49ba4e3eba1109b44a51b38f7eb243e101d39a0c3c9f0b48a98f"),
    ("HAppend", "a225b3e425203c704df67bbeb67e88a8053ff268dd0a3e12ca50638a2f040551"),
    ("OfNat", "7f7f1e42ba61d0e98cfa30425467e7f8e3e5e678dfd3aeb79c82df74d8894127"),
    ("List.append", "1d1ab23e083a71120bcd80306e5a04d0337ef736c0a303e57df93c691664aec1"),
    ("UInt8.ofNat", "b0826dc8273a4ad30f908258a69529ef678a019a7338387b5e95e4878acb0763"),
    ("UInt16.ofNat", "c740a4fe905ae98b6a264a60b89ba0960a5b3aa116c49c7c19a2de69a326e406"),
    ("UInt32.ofNat", "aef557d6279e8ed0d55e02a94131411eacc7be1363cb291fac477bce9d0d4094"),
    ("UInt64.ofNat", "68fedac755b2b7a2f16568c72dbf79b3b47571a4c4c40f54c57204be50cf8f37"),
    ("UInt16.instOfNat", "9fb4a1309be9d9397a484496f016ecd35053d550b658ef38c12fc421b17c9bc1"),
    ("UInt32.instOfNat", "2f04b19c2d3aece9277a0e94f08de42be91cecbf94d963d2d73c10b9a8ba9ca3"),
    ("UInt64.instOfNat", "79cb1f0aee8d17ab993f08ef5d37d0426966a54f915f65aa82a75891d962d38d"),
    ("Nat.sub", "f0b49ada8b62050817a861f880de3516ed3cbc48b116356393da9da915537a1c"),
    ("Nat.mul", "bedeca87c295b2726147badf6544bee6240a45a0e39e30a034a17a304ed1afe3"),
    ("Nat.div", "8408e42e69df226f2d4926dd6e4847516cfdd9383dd00672f90be034e0ab3a28"),
    ("instLTNat", "ed0b483a8ebe77793c67be0a2f6fcd110e83726c7afd5fbd59979d2677f4a7bc"),
    ("instHSub", "946975cad92b7c4fa39cf3608037bd52dc6cb3a50831c734286a504eab74acfb"),
    ("instHMul", "e8adf5707d226a236f1aa00ff4385dc1a3e35028225009bf50fd01c4e270e50a"),
    ("instHDiv", "2218282c9ffd618685e72658b50c730f9aaeb03ff13b02259365fa4375483c73"),
    ("instSubNat", "00ea689b6ebd50371a92855e29204f434dfde04843148146247caeaf2b3d9c68"),
    ("instMulNat", "24bd05c4c15e2e3d3104beb69aed68d7c5aef0319437ef72abffa776deaf87ea"),
    ("Nat.instDiv", "f219fcdb04369f1395d20bdb4fb87ad52483830cf3de458dd119d3f71fc96e21"),
    ("Add", "c80af0eaa58ed5625e3f9e7e9fb6f07a31a9f3d5b0ef6e5f7bce637538e9c863"),
    ("Mul", "ec9f847d640986ba6b20372be83327ded7da92511a117278ba4b3b07ba9fd88d"),
    ("Div", "273c99b15fd8eb4139932d3e707d4aa8fcc47124fee6e3885093eaf6f8f675b0"),
    ("Mod", "6f4c3482a251b6bd8e0da57545e11ee45e8e248e556195658f5bc3df57a024e6"),
    ("instDecidableEqNat", "81976310bf897b6ac1d47882a8c70c1e1f9d0f885b1eb3397ed511bad1a8c837"),
    ("instDecidableEqBool", "46211e487c7645530c2766ac4261b1925eeeb18c0d1403bd4b760c9bc63e287c"),
    ("instBEqOfDecidableEq", "5ed3f8eeb75fb36634a06e40340fc4c1630c76526523b10e3f9b176322133a74"),
    // Wave-3 P1-2: exact Lean 4.35 Merkle digests for the 3 permitted axioms & transitive types.
    ("propext", "77115c3787d8c188655c50822fc428375203c68a7994b0518b4647d1bda5c3b9"),
    ("Classical.choice", "f80d0ef30cc631cfc657a812c49d073954afbe264276404b6cba35279cecc59e"),
    ("Nonempty", "1cc5b621839bbacef01ad2a9bf787f3c7d3c0dfd769e9d5e3235604c25d39f29"),
    ("Quot.sound", "336782249e69f94a59b8ce5b0764cf5586d2bad7d9e178c273aa0836f04c003c"),
    ("Quot", "adb7e745394fc0b3939052eeacc2da87b0c0859a325a4b460addb711727215d4"),
];

/// Compiled-in `NobleBaseDefs` minimal-definition anchor declaration digests (`OPTB_BASE_DECL_DIGEST_DOMAIN`).
const PINNED_OPTB_NOBLE_BASE_DEFS_REQUIRED_DECLS: &[(&str, &str)] = &[
    ("NobleBaseDefs.Mem", "327516c23f4ef64edc9efdf4f32ec41caf4a9f279d2d5d4859951a786c8ab814"),
    ("NobleBaseDefs.MemRange", "1f058250a86deba671c5fd84ff86c4c78d5037968f151c2c4dbfd447606017da"),
    ("NobleBaseDefs.memFramePreserved", "5c057a97110ce2b9167534f5d690c78a5562e7963e7a4928a9d03170e79a4694"),
    ("NobleBaseDefs.readU64", "7107b8754c93fe96159a3a9131cfa6bab37cf4d3202b7e5852870fe3b4a5d997"),
    ("NobleBaseDefs.writeU64", "7de0a0eb2b1f46a09f00e3eb376c14402d6c8493d29e12ee2f98529d00628e69"),
    ("NobleBaseDefs.StoreWorldStmt", "dba9ea11acfa7f9f72cf2cea4fc8137774e706cb9dd5fe36d8af451328005879"),
    ("NobleBaseDefs.StoreWorldProg", "b09cc01d383887a36a177f2a0497bfa7e904fd5a5df9937d14a3a3cab3e33478"),
    ("NobleBaseDefs.evalStoreWorldProg", "7520945b302f41f6b92e1cece265ac215a67210c9448424e67fad087311f94e8"),
    ("NobleBaseDefs.StoreWorldEntryPre", "621c664d226153ee0ed6ab1191f48b66a074ad034f4134e06dc03d5dbf9e7f4a"),
    ("NobleBaseDefs.SWEntryPreSat", "0f240e3494d2bae22f23f46f0a224d5ee148281c88754755e8f42a0e47d0768b"),
    ("NobleBaseDefs.MemAbiInitState", "5e82c389ff4fb9d0b478d771c07fc4e5bf037e2c5c0a98dd7d323094e03f3f3f"),
    ("NobleBaseDefs.EntryPreSat", "1045a77b250e553338b57fcdd0e5f421f82acc089665ffb954c9d354b99f9f71"),
    ("NobleBaseDefs.StackMemDisjoint", "7cb874cf644b839de8f1108012d2c573ea66bb8cc97538ecb9eff3b9a9efc61d"),
    ("NobleBaseDefs.linkTableWellFormed", "07b3d25f50d27b43708aec278582bcb09e363501cc7c0f4edfd37b97c037792b"),
    ("NobleBaseDefs.mkLinkEnv", "d871cc4bc427c782b3cda1132dad91f63267f1aab1f60eb4c5247a914e6588d1"),
    ("NobleBaseDefs.seqSWStmts", "84cefe319d9504195ba80abc03e30a6dc2b04e483e82bf1bce16e7b9b4a3bb47"),
    ("NobleBaseDefs.condMem", "4eb11af92ef427628544dc350ec9cf9b98eb03288fe5de603d0e83bc51b0bffd"),
    ("NobleBaseDefs.spanAuthorized", "c074ab75b0a919314ae59a6044dd7d45e97c5e566d4efe2df2437fea53453ccf"),
    ("NobleBaseDefs.CtLeakEvent", "7ef26bfbffceb1552abcb99be208afafa17d8eb2849d901ee27bd7f5d2d45729"),
    ("NobleBaseDefs.CtTrace", "f0734cf587fc1c2a295b21d2be0f82a696d674d780c8f1361d589c22dbc1b7e8"),
    ("NobleBaseDefs.CtSecretIndependent", "185d962a4455052c922b946df6513a67874847932136c3bc379429351c06dc1b"),
];

const PINNED_OPTB_NOBLE_BASE_DEFS_ALLOWED_DECLS: &[(&str, &str)] = &[
    ("NobleBaseDefs.evalStoreWorldStmt.eq_13", "ded978538288b02e0c45861038dc82206b462c109861c31a29cf120ded78bfea"),
    // Optional to unrelated exports, required by the exact execution/trace roots.
    // Transitive declaration digests cover both proposition bodies and their dependencies.
    ("NobleReflectiveParseByteProof.parseGate1ExecObligation", "c58b18b4ca106c95d4e7f3721a52608e9efa518870e3adacbaf41fd77aa82ca5"),
    ("NobleReflectiveParseByteProof.parseGate2ExecObligation", "ff9534246b07fdb23338b765b48a4d3557ff1795c5a3bfd599f4758c438dc76f"),
    ("NobleReflectiveParseByteProof.parseGatesCtObligation", "3044820132380469356eafa6265cfeb61c4a4dfe3eb7dd1249e476e683d3884a"),
    ("Aarch64Blake3ByteProof.aarch64Blake3Op1Obligation", "9c8ca92dca370dc4680ede42b646463ca751d260a00eb3519015f69cf280c8af"),
    ("Aarch64Blake3ByteProof.aarch64Blake3Op2Obligation", "255938ebc9602567bcfd729dc1dd805c7628f0f7274812ef8fd1c5c05ba1b1c2"),
    ("Aarch64Blake3ByteProof.aarch64Blake3CtObligation", "d194df854ce2756d3fb55c2af771676fab1816ca25d936e46a680e6f5e02ce07"),
];

impl OptionBPinnedBaseClosure {
    pub fn compiled_in_noble_base_defs() -> Self {
        let mut protected: Vec<String> = OPTB_PROTECTED_NOBLE_NAMESPACES.iter().map(|s| (*s).to_string()).collect();
        protected.push("NobleBaseDefs".to_string());
        Self::from_pin_slices("compiled-in-noble-base-defs/v1", PINNED_OPTB_NOBLE_BASE_DEFS_REQUIRED_DECLS, PINNED_OPTB_NOBLE_BASE_DEFS_ALLOWED_DECLS, protected)
    }

    pub fn compiled_in_store_world() -> Self {
        Self::from_pin_slices("compiled-in-store-world/v2", PINNED_OPTB_STORE_WORLD_REQUIRED_DECLS, PINNED_OPTB_STORE_WORLD_ALLOWED_DECLS, OPTB_PROTECTED_NOBLE_NAMESPACES.iter().map(|s| (*s).to_string()).collect())
    }

    fn from_pin_slices(closure_id: &'static str, req: &[(&str, &str)], extra_allowed: &[(&str, &str)], protected: Vec<String>) -> Self {
        fn decode_pins<'a>(it: &'a [(&'a str, &'a str)]) -> impl Iterator<Item = (String, [u8; 32])> + 'a {
            it.iter().map(|&(n, h)| (n.to_string(), decode_hex32_const(h)))
        }
        Self {
            closure_id,
            required_decl_digests: decode_pins(req).collect(),
            allowed_base_decl_digests: decode_pins(PINNED_OPTB_LEAN435_CORE_PRELUDE_DECLS).chain(decode_pins(extra_allowed)).collect(),
            protected_namespace_prefixes: protected,
        }
    }

    pub fn closure_blake3(&self) -> [u8; 32] {
        let Self { closure_id, ref required_decl_digests, ref allowed_base_decl_digests, ref protected_namespace_prefixes } = *self;
        let mut h = blake3::Hasher::new();
        h.update(b"noble-pcc-optb-base-closure/v2\0");
        h.update(closure_id.as_bytes()); h.update(&[0u8]);
        for map in [required_decl_digests, allowed_base_decl_digests] {
            h.update(&(map.len() as u64).to_le_bytes());
            for (k, v) in map { h.update(k.as_bytes()); h.update(&[0u8]); h.update(v); }
        }
        h.update(&(protected_namespace_prefixes.len() as u64).to_le_bytes());
        for p in protected_namespace_prefixes { h.update(p.as_bytes()); h.update(&[0u8]); }
        *h.finalize().as_bytes()
    }

    pub fn closure_id(&self) -> &'static str { self.closure_id }
    pub fn required_decl_count(&self) -> usize { self.required_decl_digests.len() }
    pub fn allowed_base_decl_count(&self) -> usize { self.allowed_base_decl_digests.len() }
    pub fn protected_namespace_prefixes(&self) -> &[String] { &self.protected_namespace_prefixes }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedOptionBExport {
    sealed: SealedExportFile, base_closure_blake3: [u8; 32], target_theorem_ast_blake3: [u8; 32],
    dag_decl_count: usize, dag_top_level_decl_count: usize, format_version: String,
    axioms: Vec<String>, binding: OptionBTargetBinding, verification_depth: VerificationDepth,
    statement_authority: OptionBStatementAuthority,
}
impl VerifiedOptionBExport {
    pub fn sealed_export(&self) -> &SealedExportFile { &self.sealed }
    pub fn export_blake3(&self) -> [u8; 32] { self.sealed.export_blake3() }
    pub fn export_byte_len(&self) -> u64 { self.sealed.byte_len() }
    pub fn base_closure_blake3(&self) -> [u8; 32] { self.base_closure_blake3 }
    pub fn target_theorem_ast_blake3(&self) -> [u8; 32] { self.target_theorem_ast_blake3 }
    pub fn dag_decl_count(&self) -> usize { self.dag_decl_count }
    pub fn dag_top_level_decl_count(&self) -> usize { self.dag_top_level_decl_count }
    pub fn format_version(&self) -> &str { &self.format_version }
    pub fn axioms(&self) -> &[String] { &self.axioms }
    pub fn binding(&self) -> &OptionBTargetBinding { &self.binding }
    pub const fn verification_depth(&self) -> VerificationDepth { self.verification_depth }
    pub const fn statement_authority(&self) -> OptionBStatementAuthority { self.statement_authority }
}

use noble_verify_core::option_b_dag::{
    ByteListLayout, ExportDag, ExportDecl, ExportDeclDigestCtx, ExportDeclKind, ExportExpr,
    ExportLit, ExportNameArena, OptionBNoStdError, OptionBNoStdExprAst,
    E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
    E_NOSTD_OPTB_INVALID_NAT_LIT, E_NOSTD_OPTB_PARSE_INVALID, E_NOSTD_OPTB_STMT_MISMATCH,
};

fn map_dag_err(err: OptionBNoStdError) -> ReleaseDenial {
    let code = match err.code {
        E_NOSTD_OPTB_PARSE_INVALID | E_NOSTD_OPTB_INVALID_NAT_LIT => "E_OPTB_EXPORT_INVALID",
        E_NOSTD_OPTB_BASE_DIGEST_MISMATCH => "E_OPTB_UNPINNED_BASE_DECL",
        E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH => "E_OPTB_BINDING_MISMATCH",
        E_NOSTD_OPTB_STMT_MISMATCH => "E_OPTB_PROPOSITION_MISMATCH",
        other => other,
    };
    ReleaseDenial::new(code, err.message)
}

fn to_nostd_expr_ast(ast: &OptionBExprAst) -> OptionBNoStdExprAst {
    match ast {
        OptionBExprAst::BVar(v) => OptionBNoStdExprAst::BVar(*v),
        OptionBExprAst::Sort(l) => OptionBNoStdExprAst::Sort(*l),
        OptionBExprAst::Const(n) => OptionBNoStdExprAst::Const(n.clone()),
        OptionBExprAst::App(f, a) => OptionBNoStdExprAst::app(to_nostd_expr_ast(f), to_nostd_expr_ast(a)),
        OptionBExprAst::Lam { ty, body } => OptionBNoStdExprAst::Lam { ty: Box::new(to_nostd_expr_ast(ty)), body: Box::new(to_nostd_expr_ast(body)) },
        OptionBExprAst::ForallE { ty, body } => OptionBNoStdExprAst::ForallE { ty: Box::new(to_nostd_expr_ast(ty)), body: Box::new(to_nostd_expr_ast(body)) },
        OptionBExprAst::LetE { ty, val, body } => OptionBNoStdExprAst::LetE { ty: Box::new(to_nostd_expr_ast(ty)), val: Box::new(to_nostd_expr_ast(val)), body: Box::new(to_nostd_expr_ast(body)) },
        OptionBExprAst::Proj { type_name, idx, struct_expr } => OptionBNoStdExprAst::Proj { type_name: type_name.clone(), idx: *idx, struct_expr: Box::new(to_nostd_expr_ast(struct_expr)) },
        OptionBExprAst::NatVal(s) => OptionBNoStdExprAst::NatVal(s.clone()),
        OptionBExprAst::StrVal(s) => OptionBNoStdExprAst::StrVal(s.clone()),
    }
}

pub(super) struct OptionBExportDag { dag: ExportDag }

impl OptionBExportDag {
    fn names(&self) -> &ExportNameArena { self.dag.names() }
    fn decls(&self) -> &BTreeMap<u32, ExportDecl> { self.dag.decls() }
    fn get_def(&self, name: u32) -> Option<&ExportDecl> { self.dag.get_decl(name).filter(|d| d.kind == ExportDeclKind::Def) }
    fn get_thm(&self, name: u32) -> Option<&ExportDecl> { self.dag.get_decl(name).filter(|d| d.kind == ExportDeclKind::Thm) }

    fn parse_reader<R: std::io::Read>(reader: R) -> Result<Self, ReleaseDenial> {
        let mut dag = ExportDag::new_empty();
        let (mut r, mut buf, mut line_no, mut any) = (BufReader::with_capacity(64 * 1024, reader), Vec::with_capacity(4096), 0usize, false);
        loop {
            buf.clear();
            let n = (&mut r).take((MAX_OPTB_NDJSON_LINE_BYTES as u64).saturating_add(1)).read_until(b'\n', &mut buf)
                .map_err(|e| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("NDJSON read error at line {}: {e}", line_no.saturating_add(1))))?;
            if n == 0 { break; }
            line_no = line_no.saturating_add(1);
            if buf.len() > MAX_OPTB_NDJSON_LINE_BYTES { return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("Option B NDJSON line {line_no} exceeded {MAX_OPTB_NDJSON_LINE_BYTES}-byte limit"))); }
            if dag.ingest_ndjson_line(&buf, line_no).map_err(map_dag_err)? { any = true; }
        }
        if !any { return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "Option B export NDJSON is empty")); }
        Ok(Self { dag })
    }

    fn verify_exact_ast(&self, expr_id: u64, expected: &OptionBExprAst) -> Result<(), ReleaseDenial> {
        self.dag.verify_exact_ast_public(expr_id, &to_nostd_expr_ast(expected), "E_OPTB_PROPOSITION_MISMATCH").map_err(map_dag_err)
    }

    fn require_mono_def(&self, name: &str, role: &str) -> Result<(u32, &ExportDecl, u64), ReleaseDenial> {
        let bind = |m: String| ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", m);
        let key = self.names().lookup_dotted(name).ok_or_else(|| bind(format!("export DAG omits required {role} `{name}`")))?;
        let def = self.get_def(key).ok_or_else(|| bind(format!("export DAG omits required {role} `{name}`")))?;
        if !def.level_params.is_empty() { return Err(bind(format!("{role} `{name}` has non-empty levelParams"))); }
        let val = def.value_expr.ok_or_else(|| bind(format!("{role} `{name}` has no value expression")))?;
        Ok((key, def, val))
    }

    fn require_mono_thm(&self, name: &str, role: &str) -> Result<(u32, &ExportDecl), ReleaseDenial> {
        let key = self.names().lookup_dotted(name).ok_or_else(|| ReleaseDenial::new("E_OPTB_THEOREM_MISSING", format!("missing {role} `{name}`")))?;
        let thm = self.get_thm(key).ok_or_else(|| ReleaseDenial::new("E_OPTB_THEOREM_MISSING", format!("missing {role} `{name}`")))?;
        if !thm.level_params.is_empty() { return Err(ReleaseDenial::new("E_OPTB_POLYMORPHIC_THEOREM", format!("{role} `{name}` has non-empty levelParams"))); }
        Ok((key, thm))
    }

    fn collect_nonbase_const_refs(&self, root_expr_id: u64, auth_base: &BTreeSet<u32>) -> Result<BTreeSet<u32>, ReleaseDenial> {
        let mut deps = BTreeSet::new();
        self.dag.collect_expr_deps_public(root_expr_id, &mut deps).map_err(map_dag_err)?;
        Ok(deps.into_iter().filter(|&dep| {
            !auth_base.contains(&dep)
                && (self.decls().contains_key(&dep) || !OPTB_PROTECTED_PRELUDE_NAMESPACES.iter().any(|p| self.names().in_protected_namespace(dep, p)))
        }).collect())
    }

    fn verify_bound_string_def(&self, def_name: &str, expected_str: &str) -> Result<(), ReleaseDenial> {
        let (_, _, val_id) = self.require_mono_def(def_name, "identity binding def")?;
        let stripped = self.dag.strip_mdata_id(val_id).map_err(map_dag_err)?;
        match self.dag.get_expr(stripped) {
            Some(ExportExpr::Lit(ExportLit::StrVal(actual))) if actual == expected_str => Ok(()),
            other => Err(ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", format!("identity binding `{def_name}` `{other:?}` != `{expected_str}`"))),
        }
    }
}

pub fn compute_pinned_base_decl_digest(raw_ndjson: &[u8], decl_name: &str) -> Result<[u8; 32], ReleaseDenial> {
    let dag = OptionBExportDag::parse_reader(std::io::Cursor::new(raw_ndjson))?;
    let key = dag.names().lookup_dotted(decl_name)
        .ok_or_else(|| ReleaseDenial::new("E_OPTB_UNPINNED_BASE_DECL", format!("declaration `{decl_name}` absent")))?;
    let mut ctx = ExportDeclDigestCtx::new();
    Ok(dag.dag.compute_transitive_decl_digest_with_detail(key, &mut ctx, 0).map_err(map_dag_err)?.0)
}

fn optb_app_spine(mut expr: &OptionBExprAst) -> (&OptionBExprAst, Vec<&OptionBExprAst>) {
    let mut args = Vec::with_capacity(16);
    while let OptionBExprAst::App(f, a) = expr {
        if args.len() >= MAX_OPTB_EXPR_DEPTH { break; }
        args.push(a.as_ref()); expr = f.as_ref();
    }
    args.reverse(); (expr, args)
}

fn optb_extract_eq_sides(mut expr: &OptionBExprAst) -> Option<(&OptionBExprAst, &OptionBExprAst)> {
    while let OptionBExprAst::ForallE { ty: _, body } = expr { expr = body; }
    let (head, args) = optb_app_spine(expr);
    (matches!(head, OptionBExprAst::Const(n) if n == "Eq") && args.len() == 3).then(|| (args[1], args[2]))
}

fn optb_ast_all_consts(expr: &OptionBExprAst, mut pred: impl FnMut(&str) -> bool) -> bool {
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            OptionBExprAst::Const(n) => if !pred(n) { return false; },
            OptionBExprAst::App(f, a) => { stack.push(f); stack.push(a); }
            OptionBExprAst::Lam { ty, body } | OptionBExprAst::ForallE { ty, body } => { stack.push(ty); stack.push(body); }
            OptionBExprAst::LetE { ty, val, body } => { stack.push(ty); stack.push(val); stack.push(body); }
            OptionBExprAst::Proj { type_name, idx: _, struct_expr } => { if !pred(type_name) { return false; } stack.push(struct_expr); }
            OptionBExprAst::BVar(_) | OptionBExprAst::Sort(_) | OptionBExprAst::NatVal(_) | OptionBExprAst::StrVal(_) => {}
        }
    }
    true
}

fn extract_companion_value_bound_consts(ast: &OptionBExprAst, expected_prop: &OptionBExprAst, dag: &OptionBExportDag, auth_base: &BTreeSet<u32>) -> BTreeSet<u32> {
    let mut bound = BTreeSet::new();
    let only_base = |e: &OptionBExprAst| optb_ast_all_consts(e, |name| {
        dag.names().lookup_dotted(name).is_some_and(|k| auth_base.contains(&k) || (!dag.decls().contains_key(&k) && OPTB_PROTECTED_PRELUDE_NAMESPACES.iter().any(|p| dag.names().in_protected_namespace(k, p))))
    });
    let mut record = |name: &str| { if let Some(k) = dag.names().lookup_dotted(name) { if !auth_base.contains(&k) { bound.insert(k); } } };
    if let Some((lhs, rhs)) = optb_extract_eq_sides(ast) {
        if let OptionBExprAst::Const(c) = lhs { if only_base(rhs) { record(c); } }
        else if let OptionBExprAst::Const(c) = rhs { if only_base(lhs) { record(c); } }
        return bound;
    }
    if !optb_ast_all_consts(expected_prop, |n| !matches!(n, "X86_64StoreWorldSem.swInclusiveStepBound" | "X86_64CallLinkSem.LinkedCallee")) {
        return bound;
    }
    let nil_link = OptionBExprAst::app(OptionBExprAst::Const("List.nil".into()), OptionBExprAst::Const("X86_64CallLinkSem.LinkEntry".into()));
    let (head, args) = optb_app_spine(ast);
    if matches!(head, OptionBExprAst::Const(n) if n == "And") && args.len() == 2 {
        if let (Some((el, er)), Some((sl, sr))) = (optb_extract_eq_sides(args[0]), optb_extract_eq_sides(args[1])) {
            let ((elh, ela), (erh, era), (slh, sla), (srh, sra)) = (optb_app_spine(el), optb_app_spine(er), optb_app_spine(sl), optb_app_spine(sr));
            let is_eval = matches!(elh, OptionBExprAst::Const(n) if n == "X86_64StoreWorldSem.evalStoreWorldProg") && elh == erh && ela.len() == 7 && era.len() == 7 && ela[1] == &nil_link && ela[1..] == era[1..];
            let is_step = matches!(slh, OptionBExprAst::Const(n) if n == "X86_64StoreWorldSem.swStepBound") && slh == srh && sla.len() == 3 && sra.len() == 3 && sla[1] == &nil_link && sla[1..] == sra[1..];
            if is_eval && is_step {
                if let (OptionBExprAst::Const(c1), OptionBExprAst::Const(c2)) = (ela[0], sla[0]) {
                    if c1 == c2 && era[0] == sra[0] && only_base(era[0]) { record(c1); }
                }
            }
        }
    }
    bound
}

fn verify_dag_axioms_pins_and_namespaces(dag: &OptionBExportDag, pinned_base: &OptionBPinnedBaseClosure) -> Result<ExportDeclDigestCtx, ReleaseDenial> {
    let OptionBPinnedBaseClosure { closure_id: _, ref required_decl_digests, ref allowed_base_decl_digests, ref protected_namespace_prefixes } = *pinned_base;
    let unpinned = |msg: String| ReleaseDenial::new("E_OPTB_UNPINNED_BASE_DECL", msg);
    let mut ctx = ExportDeclDigestCtx::new();
    for &ax in dag.dag.axioms() {
        let ax_name = dag.names().display(ax);
        let expected_opt = required_decl_digests.get(&ax_name).or_else(|| allowed_base_decl_digests.get(&ax_name));
        let actual = if expected_opt.is_some() { dag.dag.compute_transitive_decl_digest_with_detail(ax, &mut ctx, 0).map_err(map_dag_err)?.0 } else { [0u8; 32] };
        let expected = expected_opt.copied().unwrap_or([0u8; 32]);
        if let Err(err) = validate_permitted_axiom_and_pin(ax_name.as_bytes(), expected_opt.is_some(), &actual, &expected) {
            return Err(if err == OptBStmtCoreError::ForbiddenAxiom {
                ReleaseDenial::new("E_OPTB_FORBIDDEN_AXIOM", format!("forbidden axiom `{ax_name}`"))
            } else if err == OptBStmtCoreError::MissingAxiomPin {
                unpinned(format!("permitted axiom `{ax_name}` missing Merkle pin"))
            } else {
                unpinned(format!("permitted axiom `{ax_name}` Merkle digest `{}` != `{}`", encode_hex32(&actual), encode_hex32(&expected)))
            });
        }
    }
    for (label, required, map) in [("pinned", true, required_decl_digests), ("allowed", false, allowed_base_decl_digests)] {
        for (name, expected) in map {
            let key_opt = dag.names().lookup_dotted(name).filter(|k| dag.decls().contains_key(k));
            let actual = match key_opt { Some(k) => dag.dag.compute_transitive_decl_digest_with_detail(k, &mut ctx, 0).map_err(map_dag_err)?.0, None => [0u8; 32] };
            if let Err(err) = validate_pinned_base_decl_digest(required, key_opt.is_some(), &actual, expected) {
                return Err(if err == OptBStmtCoreError::MissingRequiredBaseDecl {
                    unpinned(format!("required base decl `{name}` missing"))
                } else {
                    unpinned(format!("{label} base decl `{name}` Merkle digest `{}` != `{}`", encode_hex32(&actual), encode_hex32(expected)))
                });
            }
        }
    }
    for &decl_name in dag.decls().keys() {
        let in_prot = protected_namespace_prefixes.iter().any(|p| dag.names().in_protected_namespace(decl_name, p));
        if validate_protected_namespace_membership(in_prot, ctx.authorized.contains(&decl_name)).is_err() {
            return Err(unpinned(format!("unpinned declaration `{}` inside protected namespace", dag.names().display(decl_name))));
        }
    }
    Ok(ctx)
}

fn ensure_has_artifact_byte_binding(binding: &OptionBTargetBinding) -> Result<(), ReleaseDenial> {
    let has = binding.expected_defs.iter().any(|d| {
        matches!(d.expected, OptionBExpectedDefValue::ByteListMatchingBlake3 { is_chunked_list: _, expected_blake3, expected_len: _ } if expected_blake3 == binding.artifact_blake3)
    });
    if validate_artifact_byte_binding(has).is_err() {
        return Err(ReleaseDenial::new("E_OPTB_MISSING_ARTIFACT_BYTE_DEF", "OptionBTargetBinding requires a ByteListMatchingBlake3 matching artifact_blake3"));
    }
    Ok(())
}

pub(super) enum Statement<'a> {
    External(&'a OptionBTargetBinding, &'a OptionBExprAst),
    Consumer(&'a super::option_b_stmt_builder::ConsumerBuiltObligation),
}

pub(super) fn audit_parsed_dag(
    dag: &OptionBExportDag, sealed: &SealedExportFile, statement: Statement<'_>, pinned_base: &OptionBPinnedBaseClosure,
) -> Result<VerifiedOptionBExport, ReleaseDenial> {
    let (binding, expected_prop, authority, verification_depth) = match statement {
        Statement::External(b, p) => (b, p, OptionBStatementAuthority::LegacyCallerSupplied, VerificationDepth::StatementChecked),
        Statement::Consumer(b) => (b.binding(), b.expected_theorem_ast(), b.authority(), b.depth()),
    };
    ensure_has_artifact_byte_binding(binding)?;
    let OptionBTargetBinding { spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3, ref theorem_name, ref expected_defs } = *binding;
    let format_version = dag.dag.format_version().map(str::to_owned)
        .ok_or_else(|| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "Option B NDJSON missing meta.format.version"))?;
    let unpinned_err = |msg: String| ReleaseDenial::new("E_OPTB_UNPINNED_BASE_DECL", msg);
    let ExportDeclDigestCtx { visiting: _, decl_memo: _, authorized: auth_base } = verify_dag_axioms_pins_and_namespaces(dag, pinned_base)?;
    let ordered_axioms: Vec<String> = RELEASE_PERMITTED_AXIOMS.iter()
        .filter(|a| dag.names().lookup_dotted(a).is_some_and(|id| dag.dag.axioms().contains(&id))).map(|a| (*a).to_string()).collect();

    let (_, thm) = dag.require_mono_thm(theorem_name, "target theorem")?;
    if let Err(err) = dag.verify_exact_ast(thm.type_expr, expected_prop) {
        return Err(match authority {
            OptionBStatementAuthority::ConsumerGenerated => ReleaseDenial::new(E_OPTB_TARGET_THEOREM_AST_MISMATCH, err.message),
            OptionBStatementAuthority::LegacyCallerSupplied => err,
        });
    }
    let target_theorem_ast_blake3 = dag.dag.expr_merkle_digest(thm.type_expr).map_err(map_dag_err)?;

    let check_prelude_deps = |root_expr_id: u64, label: &str| -> Result<(), ReleaseDenial> {
        let (mut visited, mut queue) = (BTreeSet::new(), vec![root_expr_id]);
        while let Some(eid) = queue.pop() {
            let mut deps = BTreeSet::new();
            dag.dag.collect_expr_deps_public(eid, &mut deps).map_err(map_dag_err)?;
            for dep in deps {
                if auth_base.contains(&dep) || !dag.decls().contains_key(&dep) { continue; }
                if OPTB_PROTECTED_PRELUDE_NAMESPACES.iter().any(|p| dag.names().in_protected_namespace(dep, p)) {
                    return Err(unpinned_err(format!("unpinned Lean prelude `{}` referenced by `{label}`", dag.names().display(dep))));
                }
                let mut enq = |nm: u32| {
                    if visited.insert(nm) {
                        if let Some(d) = dag.decls().get(&nm) { queue.push(d.type_expr); if let Some(v) = d.value_expr { queue.push(v); } }
                    }
                };
                enq(dep);
                if let Some(sibs) = dag.dag.inductive_siblings(dep) { for &s in sibs { enq(s); } }
            }
        }
        Ok(())
    };
    check_prelude_deps(thm.type_expr, theorem_name)?;

    for (def_name, hash) in [
        (OPTB_BINDING_DEF_SPEC_ID, &spec_id), (OPTB_BINDING_DEF_CONTRACT_ID, &contract_id),
        (OPTB_BINDING_DEF_ABI_ID, &abi_id), (OPTB_BINDING_DEF_CANDIDATE_SSA, &candidate_ssa_blake3),
        (OPTB_BINDING_DEF_ARTIFACT, &artifact_blake3),
    ] { dag.verify_bound_string_def(def_name, &encode_hex32(hash))?; }

    let bind_err = |msg: String| ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", msg);
    let (mut value_bound, mut exact_vals, mut spec_defs, mut spec_thms) = (BTreeSet::new(), Vec::new(), Vec::new(), Vec::new());

    for OptionBExpectedDef { name, expected } in expected_defs {
        match expected {
            OptionBExpectedDefValue::ExactDefValueAst(ast) => {
                let (key, def, val_id) = dag.require_mono_def(name, "consumer-bound def")?;
                dag.verify_exact_ast(val_id, ast).map_err(|e| ReleaseDenial::new(E_OPTB_EXPECTED_DEF_VALUE_MISMATCH, format!("bound def `{name}` mismatch: {}", e.message)))?;
                check_prelude_deps(def.type_expr, name)?; check_prelude_deps(val_id, name)?;
                value_bound.insert(key); exact_vals.push((name.clone(), val_id));
            }
            OptionBExpectedDefValue::ByteListMatchingBlake3 { is_chunked_list, expected_blake3, expected_len } => {
                let (key, def, val_id) = dag.require_mono_def(name, "artifact byte-list def")?;
                let list_u8 = OptionBExprAst::app(OptionBExprAst::Const("List".into()), OptionBExprAst::Const("UInt8".into()));
                let exp_ty = if *is_chunked_list { OptionBExprAst::app(OptionBExprAst::Const("List".into()), list_u8) } else { list_u8 };
                dag.verify_exact_ast(def.type_expr, &exp_ty)?;
                for (sym, role) in [("List", "ByteListMatchingBlake3 type List"), ("UInt8", "ByteListMatchingBlake3 type UInt8")] {
                    let id = dag.names().lookup_dotted(sym).ok_or_else(|| unpinned_err(format!("unpinned prelude `{sym}`")))?;
                    dag.dag.require_authorized_prelude_public(id, &auth_base, role).map_err(map_dag_err)?;
                }
                check_prelude_deps(def.type_expr, name)?; check_prelude_deps(val_id, name)?;
                let layout = if *is_chunked_list { ByteListLayout::ChunkedListU8 } else { ByteListLayout::FlatU8 };
                let decoded = dag.dag.decode_bytes_expr_public(val_id, layout, &auth_base).map_err(map_dag_err)?;
                let actual_b3 = *blake3::hash(&decoded).as_bytes();
                if decoded.len() != *expected_len || actual_b3 != *expected_blake3 {
                    return Err(bind_err(format!("byte-list `{name}` decoded {}B (`{}`), expected {expected_len}B (`{}`)", decoded.len(), encode_hex32(&actual_b3), encode_hex32(expected_blake3))));
                }
                value_bound.insert(key);
            }
            OptionBExpectedDefValue::CompanionTheoremAst(ast) => {
                let (key, cthm) = dag.require_mono_thm(name, "companion theorem")?;
                dag.verify_exact_ast(cthm.type_expr, ast)?; check_prelude_deps(cthm.type_expr, name)?;
                value_bound.insert(key); exact_vals.push((name.clone(), cthm.type_expr));
                value_bound.extend(extract_companion_value_bound_consts(ast, expected_prop, dag, &auth_base));
            }
            OptionBExpectedDefValue::BehavioralSpecAstDigest { expected_ast_blake3 } => {
                let key = dag.names().lookup_dotted(name).ok_or_else(|| bind_err(format!("missing behavioral spec `{name}`")))?;
                if dag.get_def(key).is_some() {
                    let (_, def, val_id) = dag.require_mono_def(name, "behavioral spec def")?;
                    if authority == OptionBStatementAuthority::ConsumerGenerated {
                        for id in [def.type_expr, val_id] {
                            if !dag.collect_nonbase_const_refs(id, &auth_base)?.is_empty() {
                                return Err(bind_err(format!("frozen specification `{name}` must depend only on pinned semantics")));
                            }
                        }
                    }
                    check_prelude_deps(def.type_expr, name)?; check_prelude_deps(val_id, name)?;
                    let actual_b3 = dag.dag.expr_merkle_digest(val_id).map_err(map_dag_err)?;
                    if actual_b3 != *expected_ast_blake3 {
                        return Err(ReleaseDenial::new(E_OPTB_EXPECTED_DEF_VALUE_MISMATCH, format!("spec def `{name}` digest `{}` != `{}`", encode_hex32(&actual_b3), encode_hex32(expected_ast_blake3))));
                    }
                    value_bound.insert(key);
                    exact_vals.push((name.clone(), val_id)); exact_vals.push((format!("{name}:type"), def.type_expr));
                    spec_defs.push((name.clone(), key));
                } else if dag.get_thm(key).is_some() {
                    if authority == OptionBStatementAuthority::ConsumerGenerated { return Err(bind_err(format!("frozen spec `{name}` must be a definition"))); }
                    let (_, cthm) = dag.require_mono_thm(name, "behavioral spec theorem")?;
                    check_prelude_deps(cthm.type_expr, name)?;
                    let actual_b3 = dag.dag.expr_merkle_digest(cthm.type_expr).map_err(map_dag_err)?;
                    if actual_b3 != *expected_ast_blake3 {
                        return Err(ReleaseDenial::new(E_OPTB_EXPECTED_DEF_VALUE_MISMATCH, format!("spec thm `{name}` digest `{}` != `{}`", encode_hex32(&actual_b3), encode_hex32(expected_ast_blake3))));
                    }
                    spec_thms.push((name.clone(), cthm.type_expr));
                } else {
                    return Err(bind_err(format!("behavioral spec `{name}` must be a monomorphic def or thm")));
                }
            }
        }
    }

    let check_bound = |refs: &BTreeSet<u32>, owner: &str| -> Result<(), ReleaseDenial> {
        for &dep in refs {
            if !value_bound.contains(&dep) {
                return Err(ReleaseDenial::new(E_OPTB_UNBOUND_NONBASE_CONST, format!("{owner} references unbound non-base constant `{}`", dag.names().display(dep))));
            }
        }
        Ok(())
    };
    let target_nonbase = dag.collect_nonbase_const_refs(thm.type_expr, &auth_base)?;
    check_bound(&target_nonbase, &format!("target theorem `{theorem_name}`"))?;
    for (def_name, val_id) in &exact_vals {
        check_bound(&dag.collect_nonbase_const_refs(*val_id, &auth_base)?, &format!("consumer-bound def `{def_name}`"))?;
    }
    for (spec_name, spec_key) in &spec_defs {
        if !target_nonbase.contains(spec_key) { return Err(ReleaseDenial::new(E_OPTB_SPEC_BINDING_DISCONNECTED, format!("spec def `{spec_name}` not referenced by `{theorem_name}`"))); }
    }
    for (spec_name, spec_ty_id) in &spec_thms {
        let refs = dag.collect_nonbase_const_refs(*spec_ty_id, &auth_base)?;
        check_bound(&refs, &format!("behavioral spec theorem `{spec_name}`"))?;
        if !refs.iter().any(|d| target_nonbase.contains(d)) {
            return Err(ReleaseDenial::new(E_OPTB_SPEC_BINDING_DISCONNECTED, format!("spec thm `{spec_name}` shares no value-bound constant with `{theorem_name}`")));
        }
    }
    Ok(VerifiedOptionBExport {
        sealed: sealed.clone(), base_closure_blake3: pinned_base.closure_blake3(), target_theorem_ast_blake3,
        dag_decl_count: dag.decls().len(), dag_top_level_decl_count: dag.dag.top_level_decl_count(), format_version,
        axioms: ordered_axioms, verification_depth, statement_authority: authority,
        binding: OptionBTargetBinding { spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3, theorem_name: theorem_name.clone(), expected_defs: expected_defs.clone() },
    })
}

pub fn verify_option_b_export_file(
    sealed: &SealedExportFile, binding: &OptionBTargetBinding, expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure,
) -> Result<VerifiedOptionBExport, ReleaseDenial> {
    ensure_has_artifact_byte_binding(binding)?;
    let dag = OptionBExportDag::parse_reader(sealed.open_verified()?)?;
    audit_parsed_dag(&dag, sealed, Statement::External(binding, expected_prop), pinned_base)
}

pub fn verify_option_b_export_reader<R: std::io::Read>(
    reader: R, max_export_bytes: usize, binding: &OptionBTargetBinding, expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure,
) -> Result<VerifiedOptionBExport, ReleaseDenial> {
    let sealed = SealedExportFile::from_reader(reader, max_export_bytes)?;
    verify_option_b_export_file(&sealed, binding, expected_prop, pinned_base)
}

pub(super) fn verify_statement(raw_ndjson: &[u8], statement: Statement<'_>, pinned_base: &OptionBPinnedBaseClosure) -> Result<VerifiedOptionBExport, ReleaseDenial> {
    let sealed = SealedExportFile::from_reader(std::io::Cursor::new(raw_ndjson), raw_ndjson.len().max(1))?;
    let dag = OptionBExportDag::parse_reader(sealed.open_verified()?)?;
    audit_parsed_dag(&dag, &sealed, statement, pinned_base)
}

pub fn verify_option_b_export(
    raw_ndjson: &[u8], binding: &OptionBTargetBinding, expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure,
) -> Result<VerifiedOptionBExport, ReleaseDenial> {
    verify_option_b_export_reader(std::io::Cursor::new(raw_ndjson), raw_ndjson.len().max(1), binding, expected_prop, pinned_base)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBReplayVerdict {
    export_blake3: [u8; 32], nanoda_declarations_checked: usize, nanoda_stack_size_bytes: u64,
    con_ron_declarations_checked: usize, leanchecker_paranoid_passed: bool, trust_model: &'static str,
    axioms: Vec<String>, binding: OptionBTargetBinding, verification_depth: VerificationDepth,
    statement_authority: OptionBStatementAuthority,
}
impl OptionBReplayVerdict {
    pub fn export_blake3(&self) -> [u8; 32] { self.export_blake3 }
    pub fn nanoda_declarations_checked(&self) -> usize { self.nanoda_declarations_checked }
    pub fn nanoda_stack_size_bytes(&self) -> u64 { self.nanoda_stack_size_bytes }
    pub fn con_ron_declarations_checked(&self) -> usize { self.con_ron_declarations_checked }
    pub fn leanchecker_paranoid_passed(&self) -> bool { self.leanchecker_paranoid_passed }
    pub fn trust_model(&self) -> &'static str { self.trust_model }
    pub fn axioms(&self) -> &[String] { &self.axioms }
    pub fn binding(&self) -> &OptionBTargetBinding { &self.binding }
    pub const fn verification_depth(&self) -> VerificationDepth { self.verification_depth }
    pub const fn statement_authority(&self) -> OptionBStatementAuthority { self.statement_authority }
}

fn validate_paranoid_from_export_output(stdout: &str, stderr: &str) -> Result<(), String> {
    let sentinel = "Lean default kernel accepts the solution";
    if !stdout.lines().any(|l| l.trim() == sentinel) { return Err(format!("missing required sentinel `{sentinel}`")); }
    let combined = format!("{stdout}\n{stderr}").to_ascii_lowercase();
    for bad in ["rejects the solution", "(kernel)", "unknown constant", "uncaught exception", "error:"] {
        if combined.contains(bad) { return Err(format!("unexpected diagnostic `{bad}`")); }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConRonJobs(u8);
impl ConRonJobs {
    pub const MIN: u8 = 1;
    pub const MAX: u8 = 8;
    pub fn new(jobs: u8) -> Result<Self, ReleaseDenial> {
        if !(Self::MIN..=Self::MAX).contains(&jobs) {
            return Err(ReleaseDenial::new("E_OPTB_INVALID_POLICY", format!("con-ron --jobs must be {}..={}, got {jobs}", Self::MIN, Self::MAX)));
        }
        Ok(Self(jobs))
    }
    pub fn auto_safe() -> Self {
        let cpus = thread::available_parallelism().map_or(1, |n| n.get()).min(Self::MAX as usize) as u8;
        let as_cap = fs::read_to_string("/proc/self/limits").ok().and_then(|txt| {
            let soft = txt.lines().find_map(|l| l.strip_prefix("Max address space"))?.split_whitespace().next()?;
            if soft == "unlimited" { Some(Self::MAX) } else { Some(((soft.parse::<u64>().ok()? >> 30).saturating_sub(2)).clamp(1, u64::from(Self::MAX)) as u8) }
        }).unwrap_or(Self::MAX);
        Self(cpus.min(as_cap).clamp(Self::MIN, Self::MAX))
    }
    pub const fn get(self) -> u8 { self.0 }
}

fn run_replay_tool(
    parent: &Path, sub: &str, mut cmd: Command, toolchain: &PinnedToolchain, timeout_ms: u64, cmd_label: &str,
) -> Result<super::runner::SubprocessOutcome, ReleaseDenial> {
    let root = create_private_subdir(parent, sub, 0o700)?;
    let (cwd, home, tmp) = (create_private_subdir(&root, "cwd", 0o700)?, create_private_subdir(&root, "home", 0o700)?, create_private_subdir(&root, "tmp", 0o700)?);
    apply_scrubbed_lean_env_with_paths(&mut cmd, toolchain.lean_bin(), &cwd, &home, &tmp, &[]);
    run_pinned_cmd_bounded(cmd, timeout_ms, cmd_label, MAX_RELEASE_DIAG_OUTPUT_BYTES, MAX_RELEASE_DIAG_OUTPUT_BYTES)
}

pub(super) fn replay_sealed_export_triple_kernel_raw(
    sealed: &SealedExportFile, label: &str, expected_dag_decls: usize, expected_top_level_decls: usize,
    toolchain: &PinnedToolchain, timeout_ms: u64, con_ron_jobs: ConRonJobs,
) -> Result<(usize, usize), ReleaseDenial> {
    let ephemeral = EphemeralPrivateDir::create("replay")?;
    let export_path = sealed.path_verified()?.to_path_buf();
    let cfg_path = ephemeral.path().join("nanoda_8mb.json");
    write_nanoda_8mb_config(&cfg_path, &export_path, "E_OPTB_REPLAY_IO")?;
    let jobs_arg = format!("--jobs={}", con_ron_jobs.get());
    let cr_label = format!("optb con-ron --verified {jobs_arg}");

    let (nan_res, con_ron_res, par_res) = thread::scope(|scope| {
        let nan_h = scope.spawn(|| -> Result<usize, ReleaseDenial> {
            let _ = sealed.path_verified()?;
            let mut cmd = Command::new(toolchain.nanoda_bin()); cmd.arg(&cfg_path);
            let out = run_replay_tool(ephemeral.path(), "nanoda", cmd, toolchain, timeout_ms, "optb nanoda_bin (8 MiB stack)")?;
            if !out.success || out.exit_code != Some(0) {
                return Err(ReleaseDenial::new("E_OPTB_NANODA_FAILED", format!("nanoda_bin rejected `{label}` (exit {:?}): {}\n{}", out.exit_code, out.stdout, out.stderr)));
            }
            let checked = parse_nanoda_checked_count(&out.stdout).ok_or_else(|| ReleaseDenial::new("E_OPTB_NANODA_FAILED", "nanoda_bin missing positive checked sentinel"))?;
            if checked != expected_dag_decls { return Err(ReleaseDenial::new("E_OPTB_NANODA_FAILED", format!("nanoda checked {checked} != {expected_dag_decls}"))); }
            Ok(checked)
        });
        let cr_h = scope.spawn(|| -> Result<usize, ReleaseDenial> {
            let p = sealed.path_verified()?.to_path_buf();
            let mut cmd = Command::new(toolchain.con_ron_bin()); cmd.args(["--verified", jobs_arg.as_str()]).arg(&p);
            let out = run_replay_tool(ephemeral.path(), "con_ron", cmd, toolchain, timeout_ms, &cr_label)?;
            let checked = classify_con_ron_outcome(&out, label)?;
            if checked != expected_top_level_decls { return Err(ReleaseDenial::new("E_OPTB_CON_RON_FAILED", format!("con-ron checked {checked} != {expected_top_level_decls}"))); }
            Ok(checked)
        });
        let par_h = scope.spawn(|| -> Result<(), ReleaseDenial> {
            let p = sealed.path_verified()?.to_path_buf();
            let mut cmd = Command::new(toolchain.leanchecker_paranoid_bin()); cmd.args(["--fresh", "--from-export", "--verbose"]).arg(&p);
            let out = run_replay_tool(ephemeral.path(), "paranoid", cmd, toolchain, timeout_ms, "optb leanchecker-paranoid --fresh --from-export")?;
            if !out.success || out.exit_code != Some(0) {
                return Err(ReleaseDenial::new("E_OPTB_PARANOID_FAILED", format!("paranoid rejected `{label}` (exit {:?}): {}\n{}", out.exit_code, out.stdout, out.stderr)));
            }
            validate_paranoid_from_export_output(&out.stdout, &out.stderr)
                .map_err(|r| ReleaseDenial::new("E_OPTB_PARANOID_FAILED", format!("paranoid sentinel failed for `{label}`: {r}")))
        });
        (
            nan_h.join().unwrap_or_else(|_| Err(ReleaseDenial::new("E_OPTB_REPLAY_IO", "nanoda_bin thread panicked"))),
            cr_h.join().unwrap_or_else(|_| Err(ReleaseDenial::new("E_OPTB_REPLAY_IO", "con-ron thread panicked"))),
            par_h.join().unwrap_or_else(|_| Err(ReleaseDenial::new("E_OPTB_REPLAY_IO", "leanchecker-paranoid thread panicked"))),
        )
    });
    let (nan_checked, cr_checked) = (nan_res?, con_ron_res?);
    par_res?;
    noble_pcc_elf_core::tcb_parsers::release_checker_core::validate_triple_kernel_quorum(
        &noble_pcc_elf_core::tcb_parsers::release_checker_core::TripleKernelQuorumInput {
            nanoda_passed: true, nanoda_stack_bytes: RELEASE_NANODA_STACK_BYTES, nanoda_decls_checked: nan_checked, expected_dag_decls,
            con_ron_passed: true, con_ron_verified_mode: true, con_ron_decls_checked: cr_checked, expected_top_level_decls,
            paranoid_passed: true, paranoid_fresh_sentinel: true,
        },
    ).map_err(|e| ReleaseDenial::new("E_RELEASE_OPTB_REPLAY_INCOMPLETE", format!("triple-kernel quorum denied: {e:?}")))?;
    let _ = sealed.path_verified()?;
    Ok((nan_checked, cr_checked))
}

pub fn replay_option_b_export_triple_kernel_with_jobs(
    verified: &VerifiedOptionBExport, toolchain: &PinnedToolchain, timeout_ms: u64, con_ron_jobs: ConRonJobs,
) -> Result<OptionBReplayVerdict, ReleaseDenial> {
    let (nanoda_declarations_checked, con_ron_declarations_checked) = replay_sealed_export_triple_kernel_raw(
        verified.sealed_export(), verified.binding().theorem_name.as_str(),
        verified.dag_decl_count(), verified.dag_top_level_decl_count(), toolchain, timeout_ms, con_ron_jobs,
    )?;
    Ok(OptionBReplayVerdict {
        export_blake3: verified.export_blake3(), nanoda_declarations_checked, nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
        con_ron_declarations_checked, leanchecker_paranoid_passed: true, trust_model: RELEASE_TRUST_MODEL,
        axioms: verified.axioms().to_vec(), binding: verified.binding().clone(),
        verification_depth: verified.verification_depth(), statement_authority: verified.statement_authority(),
    })
}

pub fn replay_option_b_export_triple_kernel(
    verified: &VerifiedOptionBExport, toolchain: &PinnedToolchain, timeout_ms: u64,
) -> Result<OptionBReplayVerdict, ReleaseDenial> {
    replay_option_b_export_triple_kernel_with_jobs(verified, toolchain, timeout_ms, ConRonJobs::auto_safe())
}

