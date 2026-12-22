#![forbid(unsafe_code)]
//! Option B OS-Sandboxed Untrusted Proof-Object Confinement & Pre-Enablement Kill Suite
//! (`docs/vault/05-nssa2b-direction-and-open-boundaries.adoc §9.2`).
//!
//! ## TCB Boundary & Isolation Guarantees
//! - **Explicitly opt-in & NOT wired into shipping `ReleaseChecker::certify`:** Option A
//!   (consumer-owned pinned reflective custody) remains the default shipping path.
//! - **Zero untrusted `.lean` elaboration inside `release/runner.rs`:** All untrusted `.lean`
//!   elaboration and `leanexport` execution happens strictly across TWO disposable OS-isolated
//!   `bwrap` containers (`--unshare-all`, `--unshare-user`, `--disable-userns`,
//!   `--assert-userns-disabled`, `--cap-drop ALL`, `--die-with-parent`, `--new-session`,
//!   kernel cBPF `--seccomp 0` syscall filter, read-only `/nix/store` + optional read-only pinned
//!   base `.olean` closure, scrubbed `env_clear()`, kernel `prlimit` CPU/AS/FSIZE/NPROC/NOFILE
//!   caps, and Rust wall-clock timeout):
//!   - **Stage 1 (untrusted `lean` only):** Mounts an ephemeral private host directory (`0o700`,
//!     wiped on drop) via `--bind ... /work` (capped by `--fsize`, `--nofile=256`, CPU/AS/wall
//!     timeout) and `--size ... --tmpfs /tmp`, with ZERO `/out` mount and ZERO export pipe.
//!     After PID-namespace reap, host `validate_and_seal_stage1_olean_dir` audits `/work` via
//!     `symlink_metadata` (enforcing `<= 1` entry: sole regular `<mod>.olean` only) and seals it
//!     `0o400`/`0o500`.
//!   - **Stage 2 (pinned `leanexport` only, ZERO untrusted code):** Fresh container mounting
//!     `/work` strictly `--ro-bind`, writing strictly to `--size ... --tmpfs /out`, and streaming
//!     `export.ndjson` over a bounded stdout pipe.
//! - **Zero untrusted `.olean` import:** Stage 1's ephemeral `<mod>.olean` is never imported by
//!   the host and vanishes on drop. The ONLY artifact permitted to cross out of Stage 2 is raw
//!   `export.ndjson` bytes, bounded on `/out` tmpfs AND bounded on the host pipe read (with
//!   `validate_crossing_output_dir` enforcing `<= 1` entry and `symlink_metadata` auditing for
//!   any crossing directory).
//! - **Clean consumer-owned external `ExportDag` verifier (`VerifiedOptionBExport`):** Parses
//!   the raw NDJSON from scratch outside the sandbox and enforces:
//!   1. Zero unauthorized axioms (`⊆ ["propext", "Classical.choice", "Quot.sound"]`),
//!   2. Compiled-in `OptionBPinnedBaseClosure` base declaration closure digests + protected
//!      namespace anti-injection,
//!   3. Monomorphic target theorem (`levelParams == []`),
//!   4. Exact structural AST equality against a consumer-supplied `OptionBExprAst`,
//!   5. Exact 4-layer BLAKE3 identity binding (`spec_id`, `contract_id`, `abi_id`,
//!      `candidate_ssa_blake3`, `artifact_blake3` — zero filename/symbol coupling).
//! - **Triple independent kernel replay (`replay_option_b_export_triple_kernel`):** Replays the
//!   exact immutable `VerifiedOptionBExport` bytes through:
//!   1. pinned `nanoda_bin` (strict `8_388_608`-byte stack, `unpermitted_axiom_hard_error: true`,
//!      `unsafe_permit_all_axioms: false`),
//!   2. pinned `con-ron --verified --jobs=1`, AND
//!   3. pinned `leanchecker-paranoid --fresh --from-export --verbose` (zero `.olean` loading!),
//!      in a scrubbed environment, emitting `RELEASE_TRUST_MODEL` inside a private-constructor
//!      `OptionBReplayVerdict` (zero `Deserialize`) ONLY when ALL THREE kernels pass.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead as _, BufReader, BufWriter, Read as _, Write as _};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, FileExt as _, MetadataExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Duration;

use noble_pcc_elf_core::optb_stmt_core::{
    check_optb_dag_visit_step, validate_artifact_byte_binding, validate_permitted_axiom_and_pin,
    validate_pinned_base_decl_digest, validate_protected_namespace_membership, OptBDagVisitAction,
    OptBDagVisitState, OptBStmtCoreError,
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
    classify_con_ron_outcome, parse_nanoda_checked_count, run_pinned_cmd_bounded,
    write_nanoda_8mb_config, MAX_RELEASE_DIAG_OUTPUT_BYTES,
};

/// Structured fail-closed error returned by the Option B pre-flight scanner and OS sandbox.
pub type OptionBSandboxError = ReleaseDenial;

/// Fail-closed error code emitted by [`preflight_check_option_b_lean_source`] when untrusted
/// Lean source contains any forbidden cheat, kernel bypass, or metaprogramming escape hatch.
pub const E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX: &str = "E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX";

/// Domain separation tag for [`PreflightReport::preflight_blake3`].
pub const OPTB_PREFLIGHT_DIGEST_DOMAIN: &str = "noble-optb-preflight/v1";

/// Compiled-in Lean 4.35 Merkle structural digests for the exact 3 permitted kernel axioms.
pub const PINNED_PERMITTED_AXIOM_MERKLE_PINS: [(&str, &str); 3] = [
    ("propext", "77115c3787d8c188655c50822fc428375203c68a7994b0518b4647d1bda5c3b9"),
    ("Classical.choice", "f80d0ef30cc631cfc657a812c49d073954afbe264276404b6cba35279cecc59e"),
    ("Quot.sound", "336782249e69f94a59b8ce5b0764cf5586d2bad7d9e178c273aa0836f04c003c"),
];

/// Domain separation tag for deterministic delta-closure Merkle hashing.
pub const OPTB_DELTA_CLOSURE_DIGEST_DOMAIN: &str = "noble-pcc-optb-delta-closure/v1";

/// Domain separation tag for deterministic admitted-base-cache root hashing.
pub const OPTB_DELTA_CACHE_ROOT_DOMAIN: &str = "noble-pcc-optb-delta-cache-root/v1";

/// Fail-closed error code when a candidate export redefines a cached base declaration with a
/// mismatched transitive Merkle digest (e.g. forged `axiom propext : False` or mutated base lemma).
pub const E_OPTB_DELTA_BASE_DIGEST_MISMATCH: &str = "E_OPTB_DELTA_BASE_DIGEST_MISMATCH";

/// Fail-closed error code when the target theorem type references a non-base constant that is NOT
/// pinned by value in `OptionBTargetBinding::expected_defs` (closes Soundness Audit C1).
pub const E_OPTB_UNBOUND_NONBASE_CONST: &str = "E_OPTB_UNBOUND_NONBASE_CONST";

/// Fail-closed error code when a consumer-bound definition value AST or behavioral spec digest
/// disagrees with the exported DAG (closes Soundness Audit C1 / H1).
pub const E_OPTB_EXPECTED_DEF_VALUE_MISMATCH: &str = "E_OPTB_EXPECTED_DEF_VALUE_MISMATCH";

/// Fail-closed error code when the exported target theorem AST disagrees with the consumer-owned
/// statement builder AST (closes Soundness Audit C2).
pub const E_OPTB_TARGET_THEOREM_AST_MISMATCH: &str = "E_OPTB_TARGET_THEOREM_AST_MISMATCH";

/// Fail-closed error code when a behavioral spec binding is disconnected from the target theorem's
/// verified artifact/program constants (closes Soundness Audit H1).
pub const E_OPTB_SPEC_BINDING_DISCONNECTED: &str = "E_OPTB_SPEC_BINDING_DISCONNECTED";

/// Fail-closed error code when a caller requires `VerificationDepth::SpecVerified` without a
/// verified behavioral specification binding (closes Soundness Audit H1).
pub const E_OPTB_SPEC_VERIFICATION_REQUIRED: &str = "E_OPTB_SPEC_VERIFICATION_REQUIRED";

/// Hard upper bound on entries in a single in-memory [`AdmittedBaseDeclCache`].
pub const MAX_OPTB_DELTA_CACHE_ENTRIES: usize = 500_000;

/// Standard consumer-bound 4-layer hash-addressed `String` definition names expected inside
/// an Option B export DAG (zero filename/symbol coupling).
pub const OPTB_BINDING_DEF_SPEC_ID: &str = "noble_optb_spec_id";
pub const OPTB_BINDING_DEF_CONTRACT_ID: &str = "noble_optb_contract_id";
pub const OPTB_BINDING_DEF_ABI_ID: &str = "noble_optb_abi_id";
pub const OPTB_BINDING_DEF_CANDIDATE_SSA: &str = "noble_optb_candidate_ssa_blake3";
pub const OPTB_BINDING_DEF_ARTIFACT: &str = "noble_optb_artifact_blake3";

/// Maximum expression DAG traversal depth when verifying exported ASTs or hashing base decls.
const MAX_OPTB_EXPR_DEPTH: usize = 2048;

/// Maximum permitted byte length of any single NDJSON line in an Option B export (16 MiB).
pub const MAX_OPTB_NDJSON_LINE_BYTES: usize = 16 * 1024 * 1024;

/// Maximum JSON object/array nesting depth inside a single NDJSON line.
const MAX_OPTB_JSON_DEPTH: usize = 64;

/// Hard cap on the fixed direct-mapped `ExprSlab` RAM cache (`262_144 * 64 B = 16 MiB`).
const EXPR_SLAB_CACHE_MAX_SLOTS: usize = 262_144;

/// Maximum concrete bytes decoded from an exported `List UInt8` / `List (List UInt8)` artifact `def`.
const MAX_OPTB_DECODED_ARTIFACT_BYTES: usize = 1024 * 1024;

/// Hard floor for `RLIMIT_FSIZE` inside the disposable sandbox so temporary `.olean` compilation
/// succeeds while preventing unbounded disk/tmpfs exhaustion (64 MiB).
const MIN_SANDBOX_FSIZE_BYTES: u64 = 64 * 1024 * 1024;

/// Explicit `RLIMIT_NOFILE` cap (`--nofile=256`) enforced on both Stage 1 and Stage 2 `prlimit`
/// wrappers (closes P2-1 file-descriptor / file-spray exhaustion).
const OPTB_SANDBOX_NOFILE_CAP: u64 = 256;

/// Maximum permitted host directory entries in any Option B crossing or Stage 1 work directory.
const MAX_OPTB_CROSSING_DIR_ENTRIES: usize = 1;

/// Default canonical host paths for OS-level sandboxing tools on Linux / NixOS.
const DEFAULT_BWRAP_PATH: &str = "/run/current-system/sw/bin/bwrap";
const DEFAULT_PRLIMIT_PATH: &str = "/run/current-system/sw/bin/prlimit";
const DEFAULT_SHELL_PATH: &str = "/run/current-system/sw/bin/sh";
const DEFAULT_CAT_PATH: &str = "/run/current-system/sw/bin/cat";

static SANDBOX_SEQ: AtomicU64 = AtomicU64::new(1);

// ============================================================================
// Ephemeral Private Directory Guard (Unconditional Wipe on Drop)
// ============================================================================

#[derive(Debug)]
pub(super) struct EphemeralPrivateDir {
    path: PathBuf,
}

const MAX_PRIVATE_TREE_CLEANUP_DEPTH: usize = 256;

impl EphemeralPrivateDir {
    pub(super) fn create(prefix: &str) -> Result<Self, ReleaseDenial> {
        Self::create_in(Path::new("/tmp"), prefix)
    }

    pub(super) fn create_in(root: &Path, prefix: &str) -> Result<Self, ReleaseDenial> {
        let pid = std::process::id();
        for attempt in 0u64..8 {
            let seq = SANDBOX_SEQ.fetch_add(1, Ordering::Relaxed);
            let mut h = blake3::Hasher::new();
            h.update(b"noble-optb-ephemeral-dir/v1\0");
            h.update(prefix.as_bytes());
            h.update(&pid.to_le_bytes());
            h.update(&seq.to_le_bytes());
            h.update(&attempt.to_le_bytes());
            let nonce_hex = h.finalize().to_hex();
            let dir = root.join(format!(".noble-optb-{prefix}-{pid}-{}", &nonce_hex[..16]));
            let mut builder = fs::DirBuilder::new();
            builder.recursive(false);
            #[cfg(unix)]
            builder.mode(0o700);
            match builder.create(&dir) {
                Ok(()) => {
                    let canonical = fs::canonicalize(&dir).map_err(|e| {
                        safe_remove_private_tree(&dir);
                        ReleaseDenial::new("E_OPTB_SANDBOX_SETUP_FAILED", format!("failed canonicalizing ephemeral dir `{}`: {e}", dir.display()))
                    })?;
                    return Ok(Self { path: canonical });
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(ReleaseDenial::new("E_OPTB_SANDBOX_SETUP_FAILED", format!("failed creating ephemeral dir `{}`: {e}", dir.display()))),
            }
        }
        Err(ReleaseDenial::new("E_OPTB_SANDBOX_SETUP_FAILED", format!("exhausted non-colliding ephemeral dir attempts for `{prefix}`")))
    }

    pub(super) fn path(&self) -> &Path { &self.path }
}

pub(super) fn safe_remove_private_tree(root: &Path) {
    // P1-1 + Wave-4 P2-1: Iterative heap worklist with explicit depth cap (zero native-stack
    // recursion), using `symlink_metadata` ONLY so symlinks are unlinked directly without
    // traversal or host chmod side-effects.
    let mut stack: Vec<(PathBuf, usize, bool)> = vec![(root.to_path_buf(), 0, false)];
    while let Some((path, depth, ready_to_remove_dir)) = stack.pop() {
        if ready_to_remove_dir {
            let _ = fs::remove_dir(&path).is_err();
            continue;
        }
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        let ft = meta.file_type();
        if ft.is_symlink() || !ft.is_dir() {
            let _ = fs::remove_file(&path).is_err();
            continue;
        }
        #[cfg(unix)]
        {
            let _ = fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).is_err();
        }
        stack.push((path.clone(), depth, true));
        if depth >= MAX_PRIVATE_TREE_CLEANUP_DEPTH {
            continue;
        }
        if let Ok(entries) = fs::read_dir(&path) {
            for entry in entries.flatten() {
                stack.push((entry.path(), depth.saturating_add(1), false));
            }
        }
    }
}

impl Drop for EphemeralPrivateDir {
    fn drop(&mut self) {
        // P1-1: Recursively traverse using `symlink_metadata` ONLY (never following symlinks),
        // unlinking symlinks directly via `remove_file` and restoring `0o700` strictly on real
        // directories so nested `0o000` subdirs clean up cleanly with zero host symlink side-effects.
        safe_remove_private_tree(&self.path);
    }
}

pub(super) fn create_private_subdir(parent: &Path, name: &str, mode: u32) -> Result<PathBuf, ReleaseDenial> {
    let dir = parent.join(name);
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    builder.mode(mode);
    builder.create(&dir).map_err(|e| {
        ReleaseDenial::new(
            "E_OPTB_SANDBOX_SETUP_FAILED",
            format!("failed creating subdir `{}`: {e}", dir.display()),
        )
    })?;
    Ok(dir)
}

#[cfg(unix)]
pub(super) fn set_mode_optb(path: &Path, mode: u32) -> Result<(), ReleaseDenial> {
    fs::set_permissions(path, fs::Permissions::from_mode(mode)).map_err(|e| {
        ReleaseDenial::new(
            "E_OPTB_SANDBOX_SETUP_FAILED",
            format!("failed setting mode 0o{mode:o} on `{}`: {e}", path.display()),
        )
    })
}

#[cfg(not(unix))]
pub(super) fn set_mode_optb(_path: &Path, _mode: u32) -> Result<(), ReleaseDenial> {
    Ok(())
}

fn validate_safe_lean_ident(name: &str, label: &str) -> Result<(), ReleaseDenial> {
    if name.is_empty()
        || !name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.')
        || name.starts_with('.')
        || name.ends_with('.')
        || name.contains("..")
    {
        return Err(ReleaseDenial::new(
            "E_OPTB_INVALID_IDENTIFIER",
            format!("invalid Lean {label} `{name}`"),
        ));
    }
    Ok(())
}

pub(super) fn encode_hex32(bytes: &[u8; 32]) -> String {
    crate::pqc_lms::encode_hex(bytes)
}

// ============================================================================
// 1. Disposable OS-Level Sandbox Policy & Execution
// ============================================================================

/// Strict resource quotas enforced inside the disposable Option B OS sandbox.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OptionBSandboxQuotas {
    pub cpu_seconds_cap: u64,
    pub address_space_bytes_cap: u64,
    pub nproc_cap: u64,
    pub work_tmpfs_bytes_cap: u64,
    pub out_tmpfs_bytes_cap: u64,
    pub wall_timeout_ms: u64,
    pub max_export_bytes: usize,
    pub max_diag_bytes: usize,
}

/// Host paths to the OS isolation primitives (`bwrap`, `prlimit`, POSIX shell, `cat`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBSandboxTools {
    pub bwrap_bin: PathBuf,
    pub prlimit_bin: PathBuf,
    pub shell_bin: PathBuf,
    pub cat_bin: PathBuf,
}

/// Hardened OS-level confinement policy for disposable untrusted Lean elaboration & export.
///
/// Private fields, no `Deserialize`, no `Default`.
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

fn setup_err(msg: String) -> ReleaseDenial { ReleaseDenial::new("E_OPTB_SANDBOX_SETUP_FAILED", msg) }

fn canonicalize_preserving_multicall_name(path: &Path) -> Result<PathBuf, ReleaseDenial> {
    let mut cur = path.to_path_buf();
    for _ in 0..16 {
        let meta = fs::symlink_metadata(&cur).map_err(|e| setup_err(format!("failed lstat on sandbox tool `{}`: {e}", cur.display())))?;
        if !meta.file_type().is_symlink() {
            return fs::canonicalize(&cur).map_err(|e| setup_err(format!("failed canonicalizing sandbox tool `{}`: {e}", cur.display())));
        }
        let target = fs::read_link(&cur).map_err(|e| setup_err(format!("failed readlink on sandbox tool `{}`: {e}", cur.display())))?;
        let next = if target.is_absolute() { target } else { cur.parent().unwrap_or_else(|| Path::new("/")).join(target) };
        if next.file_name().and_then(|n| n.to_str()).is_some_and(|n| n == "coreutils" || n == "busybox") {
            let parent = cur.parent().ok_or_else(|| setup_err(format!("sandbox tool `{}` has no parent directory", cur.display())))?;
            let fname = cur.file_name().ok_or_else(|| setup_err(format!("sandbox tool `{}` has no file name", cur.display())))?;
            let canon_parent = fs::canonicalize(parent).map_err(|e| setup_err(format!("failed canonicalizing sandbox tool parent `{}`: {e}", parent.display())))?;
            return Ok(canon_parent.join(fname));
        }
        cur = next;
    }
    fs::canonicalize(&cur).map_err(|e| setup_err(format!("failed canonicalizing sandbox tool `{}`: {e}", cur.display())))
}

impl OptionBSandboxPolicy {
    /// Construct a validated policy, canonicalizing sandbox tool binaries up front.
    pub fn new(quotas: OptionBSandboxQuotas, tools: &OptionBSandboxTools) -> Result<Self, ReleaseDenial> {
        let OptionBSandboxQuotas {
            cpu_seconds_cap, address_space_bytes_cap, nproc_cap, work_tmpfs_bytes_cap,
            out_tmpfs_bytes_cap, wall_timeout_ms, max_export_bytes, max_diag_bytes,
        } = quotas;
        let OptionBSandboxTools { ref bwrap_bin, ref prlimit_bin, ref shell_bin, ref cat_bin } = *tools;
        if cpu_seconds_cap == 0 || address_space_bytes_cap == 0 || nproc_cap == 0 || work_tmpfs_bytes_cap == 0
            || out_tmpfs_bytes_cap == 0 || wall_timeout_ms == 0 || max_export_bytes == 0 || max_diag_bytes == 0
        {
            return Err(ReleaseDenial::new("E_OPTB_INVALID_POLICY", "all Option B sandbox resource caps must be strictly positive"));
        }
        let canon = |p: &Path, lbl: &str| fs::canonicalize(p).map_err(|e| setup_err(format!("failed canonicalizing {lbl} binary `{}`: {e}", p.display())));
        Ok(Self {
            cpu_seconds_cap, address_space_bytes_cap, nproc_cap, work_tmpfs_bytes_cap,
            out_tmpfs_bytes_cap, wall_timeout_ms, max_export_bytes, max_diag_bytes,
            bwrap_bin: canon(bwrap_bin, "bwrap")?, prlimit_bin: canon(prlimit_bin, "prlimit")?,
            shell_bin: canon(shell_bin, "shell")?, cat_bin: canonicalize_preserving_multicall_name(cat_bin)?,
        })
    }

    /// Default hardened policy for Linux / NixOS hosts.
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

    /// Return a copy of this policy with tightened resource quotas (validated nonzero).
    pub fn with_quotas(&self, cpu_seconds_cap: u64, address_space_bytes_cap: u64, wall_timeout_ms: u64, max_export_bytes: usize) -> Result<Self, ReleaseDenial> {
        if cpu_seconds_cap == 0 || address_space_bytes_cap == 0 || wall_timeout_ms == 0 || max_export_bytes == 0 {
            return Err(ReleaseDenial::new("E_OPTB_INVALID_POLICY", "all Option B sandbox resource caps must be strictly positive"));
        }
        Ok(Self {
            cpu_seconds_cap, address_space_bytes_cap, nproc_cap: self.nproc_cap,
            work_tmpfs_bytes_cap: self.work_tmpfs_bytes_cap, out_tmpfs_bytes_cap: self.out_tmpfs_bytes_cap,
            wall_timeout_ms, max_export_bytes, max_diag_bytes: self.max_diag_bytes,
            bwrap_bin: self.bwrap_bin.clone(), prlimit_bin: self.prlimit_bin.clone(),
            shell_bin: self.shell_bin.clone(), cat_bin: self.cat_bin.clone(),
        })
    }

    /// Return a copy of this policy with customized `RLIMIT_NPROC`, `/work` tmpfs, and `/out`
    /// tmpfs size caps (validated strictly positive).
    pub fn with_hardened_limits(&self, nproc_cap: u64, work_tmpfs_bytes_cap: u64, out_tmpfs_bytes_cap: u64) -> Result<Self, ReleaseDenial> {
        if nproc_cap == 0 || work_tmpfs_bytes_cap == 0 || out_tmpfs_bytes_cap == 0 {
            return Err(ReleaseDenial::new("E_OPTB_INVALID_POLICY", "Option B nproc and tmpfs size caps must be strictly positive"));
        }
        Ok(Self {
            cpu_seconds_cap: self.cpu_seconds_cap, address_space_bytes_cap: self.address_space_bytes_cap,
            nproc_cap, work_tmpfs_bytes_cap, out_tmpfs_bytes_cap, wall_timeout_ms: self.wall_timeout_ms,
            max_export_bytes: self.max_export_bytes, max_diag_bytes: self.max_diag_bytes,
            bwrap_bin: self.bwrap_bin.clone(), prlimit_bin: self.prlimit_bin.clone(),
            shell_bin: self.shell_bin.clone(), cat_bin: self.cat_bin.clone(),
        })
    }

    pub fn max_export_bytes(&self) -> usize { self.max_export_bytes }
    pub fn nproc_cap(&self) -> u64 { self.nproc_cap }
    pub fn work_tmpfs_bytes_cap(&self) -> u64 { self.work_tmpfs_bytes_cap }
    pub fn out_tmpfs_bytes_cap(&self) -> u64 { self.out_tmpfs_bytes_cap }
}

/// Build a Verus-verified Linux x86_64 cBPF seccomp-bpf program (`struct sock_filter` array)
/// delegating directly to `noble_pcc_elf_core::tcb_parsers::seccomp_cbpf_core`.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn build_x86_64_seccomp_bpf() -> Vec<u8> {
    noble_pcc_elf_core::tcb_parsers::seccomp_cbpf_core::build_sandbox_denylist_seccomp_cbpf_bytes().to_vec()
}

/// Sealed pre-flight syntactic audit report minted ONLY by [`preflight_check_option_b_lean_source`].
///
/// Private fields, `Serialize` ONLY (**ZERO `Deserialize`**, **ZERO `Default`**).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PreflightReport {
    checked_bytes: usize,
    line_count: usize,
    preflight_blake3: String,
    #[serde(skip)]
    preflight_blake3_bytes: [u8; 32],
}

impl PreflightReport {
    pub const fn checked_bytes(&self) -> usize { self.checked_bytes }
    pub const fn line_count(&self) -> usize { self.line_count }
    pub const fn preflight_blake3(&self) -> &[u8; 32] { &self.preflight_blake3_bytes }
    pub fn preflight_blake3_hex(&self) -> &str { &self.preflight_blake3 }
}

fn compute_preflight_blake3(source: &str) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(OPTB_PREFLIGHT_DIGEST_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(&(source.len() as u64).to_le_bytes());
    hasher.update(source.as_bytes());
    *hasher.finalize().as_bytes()
}

struct LeanPreflightScanner<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line: usize,
    col: usize,
}

impl<'a> LeanPreflightScanner<'a> {
    fn new(src: &'a str) -> Self {
        Self { src, bytes: src.as_bytes(), pos: 0, line: 1, col: 1 }
    }

    #[inline]
    fn is_eof(&self) -> bool { self.pos >= self.bytes.len() }

    #[inline]
    fn peek_byte(&self) -> Option<u8> { self.bytes.get(self.pos).copied() }

    #[inline]
    fn peek_byte_at(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos.saturating_add(offset)).copied()
    }

    #[inline]
    fn peek_char(&self) -> Option<char> { self.src[self.pos..].chars().next() }

    #[inline]
    fn bump_char(&mut self) -> Option<char> {
        let &b = self.bytes.get(self.pos)?;
        if b < 0x80 {
            self.pos = self.pos.saturating_add(1);
            if b == b'\n' { self.line = self.line.saturating_add(1); self.col = 1; } else { self.col = self.col.saturating_add(1); }
            return Some(b as char);
        }
        let ch = self.src[self.pos..].chars().next()?;
        self.pos = self.pos.saturating_add(ch.len_utf8());
        self.col = self.col.saturating_add(1);
        Some(ch)
    }

    #[inline]
    fn is_ident_start_at(&self, idx: usize) -> bool {
        let Some(&b) = self.bytes.get(idx) else { return false };
        if b < 0x80 {
            b.is_ascii_alphabetic() || b == b'_'
        } else {
            self.src[idx..].chars().next().is_some_and(|c| c == '«' || c.is_alphabetic())
        }
    }

    #[inline]
    fn is_ident_cont_at(&self, idx: usize) -> bool {
        let Some(&b) = self.bytes.get(idx) else { return false };
        if b < 0x80 {
            if b == b'!' { return self.bytes.get(idx.saturating_add(1)) != Some(&b'"'); }
            b.is_ascii_alphanumeric() || b == b'_' || b == b'\'' || b == b'?'
        } else {
            self.src[idx..].chars().next().is_some_and(|c| c.is_alphanumeric() && c != '«' && c != '»')
        }
    }

    fn reject(token: &str, line: usize, col: usize, reason: &str) -> OptionBSandboxError {
        ReleaseDenial::new(
            E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX,
            format!("Option B Lean pre-flight rejected forbidden syntax `{token}` at line {line}, column {col} ({reason})"),
        )
    }

    fn skip_block_comment(&mut self) -> Result<(), OptionBSandboxError> {
        let (sl, sc) = (self.line, self.col);
        self.bump_char();
        self.bump_char();
        let mut depth: usize = 1;
        while !self.is_eof() && depth > 0 {
            if self.peek_byte() == Some(b'/') && self.peek_byte_at(1) == Some(b'-') {
                self.bump_char();
                self.bump_char();
                depth = depth.saturating_add(1);
            } else if self.peek_byte() == Some(b'-') && self.peek_byte_at(1) == Some(b'/') {
                self.bump_char();
                self.bump_char();
                depth = depth.saturating_sub(1);
            } else {
                self.bump_char();
            }
        }
        if depth > 0 {
            return Err(Self::reject("/-", sl, sc, "unterminated nested block comment"));
        }
        Ok(())
    }

    fn scan_string_body(&mut self, interpolated: bool) -> Result<bool, OptionBSandboxError> {
        let (sl, sc) = (self.line, self.col);
        while let Some(ch) = self.bump_char() {
            match ch {
                '\\' if self.bump_char().is_none() => {
                    return Err(Self::reject("\"", sl, sc, "unterminated string escape"));
                }
                '"' => return Ok(false),
                '{' if interpolated => return Ok(true),
                _ => {}
            }
        }
        Err(Self::reject("\"", sl, sc, "unterminated string literal"))
    }

    fn try_skip_raw_string(&mut self) -> Result<bool, OptionBSandboxError> {
        if self.peek_byte() != Some(b'r') { return Ok(false); }
        let mut off = 1usize;
        while self.peek_byte_at(off) == Some(b'#') { off = off.saturating_add(1); }
        if self.peek_byte_at(off) != Some(b'"') { return Ok(false); }
        let hashes = off.saturating_sub(1);
        let (sl, sc) = (self.line, self.col);
        for _ in 0..=off { self.bump_char(); }
        while let Some(ch) = self.bump_char() {
            if ch == '"' {
                let mut matched = 0usize;
                while matched < hashes && self.peek_byte_at(matched) == Some(b'#') { matched = matched.saturating_add(1); }
                if matched == hashes {
                    for _ in 0..hashes { self.bump_char(); }
                    return Ok(true);
                }
            }
        }
        Err(Self::reject("r\"", sl, sc, "unterminated raw string literal"))
    }

    fn try_skip_char_literal(&mut self) -> bool {
        if self.peek_byte() != Some(b'\'') { return false; }
        let mut chars = self.src[self.pos.saturating_add(1)..].chars();
        let Some(first) = chars.next() else { return false };
        let consume = if first == '\\' {
            let Some(esc) = chars.next() else { return false };
            let extra = match esc {
                'x' | 'u' => {
                    let cap = if esc == 'x' { 2 } else { 4 };
                    let mut n = 0usize;
                    while n < cap && chars.clone().next().is_some_and(|c| c.is_ascii_hexdigit()) {
                        chars.next();
                        n = n.saturating_add(1);
                    }
                    n
                }
                _ => 0,
            };
            if chars.next() != Some('\'') { return false; }
            usize::saturating_add(4, extra)
        } else if first != '\n' && first != '\'' && chars.next() == Some('\'') {
            3
        } else {
            return false;
        };
        for _ in 0..consume { self.bump_char(); }
        true
    }

    fn read_ident_segment(&mut self) -> Result<&'a str, OptionBSandboxError> {
        if self.peek_char() == Some('«') {
            let (sl, sc) = (self.line, self.col);
            self.bump_char();
            let inner_start = self.pos;
            while let Some(ch) = self.peek_char() {
                if ch == '»' {
                    let inner_end = self.pos;
                    self.bump_char();
                    return Ok(&self.src[inner_start..inner_end]);
                }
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
    matches!(
        ident,
        "extern" | "csimp" | "implemented_by" | "command_elab" | "term_elab" | "macro"
            | "tactic" | "simproc" | "builtin_simproc" | "builtin_command_elab"
            | "builtin_term_elab" | "builtin_macro" | "builtin_tactic" | "elab"
            | "app_unexpander" | "delab"
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ImportState { None, AwaitingModule }

#[derive(Clone, Copy, PartialEq, Eq)]
enum OpenState { None, AwaitingFirst, Active }

/// Default-deny syntactic pre-flight gate for untrusted Option B Lean 4 source.
///
/// Deterministically scans `source` in a single pass with Lean line-comment (`-- ...`), nested
/// block-comment (`/- ... -/`), char-literal (`'...'`), raw-string (`r#"..."#`), string-literal
/// (`"..."`), guillemet-identifier (`«...»`), and interpolated-string (`s!"...{...}..."`)
/// awareness — rejecting forbidden proof cheats, kernel/runtime bypasses, attributes, and
/// metaprogramming/IO escape hatches in `< 1 ms` with [`E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX`]
/// BEFORE creating any temporary directory or spawning `bwrap`/Lean 4.35.
pub fn preflight_check_option_b_lean_source(source: &str) -> Result<PreflightReport, OptionBSandboxError> {
    let mut sc = LeanPreflightScanner::new(source);
    let (mut expecting_attr_lbracket, mut attr_bracket_depth) = (false, 0usize);
    let (mut pending_set_option, mut import_state, mut open_state) = (None::<(usize, usize)>, ImportState::None, OpenState::None);
    let (mut interp_brace_stack, mut segs) = (Vec::<usize>::with_capacity(16), Vec::<&str>::with_capacity(4));
    let rej = LeanPreflightScanner::reject;

    while !sc.is_eof() {
        let b = sc.bytes[sc.pos];
        if b.is_ascii_whitespace() {
            if b == b'\n' { sc.line = sc.line.saturating_add(1); sc.col = 1; } else { sc.col = sc.col.saturating_add(1); }
            sc.pos = sc.pos.saturating_add(1);
            continue;
        }
        if b == b'-' && sc.peek_byte_at(1) == Some(b'-') { while !sc.is_eof() && sc.bytes[sc.pos] != b'\n' { sc.bump_char(); } continue; }
        if b == b'/' && sc.peek_byte_at(1) == Some(b'-') { sc.skip_block_comment()?; continue; }
        if (b == b'r' && sc.try_skip_raw_string()?) || (b == b'\'' && sc.try_skip_char_literal()) {
            (expecting_attr_lbracket, pending_set_option, import_state, open_state) = (false, None, ImportState::None, OpenState::None);
            continue;
        }
        if b == b'"' {
            sc.bump_char();
            let _ = sc.scan_string_body(false)?;
            (expecting_attr_lbracket, pending_set_option, import_state, open_state) = (false, None, ImportState::None, OpenState::None);
            continue;
        }
        if b == b'#' {
            let (cl, cc) = (sc.line, sc.col);
            sc.bump_char();
            (expecting_attr_lbracket, pending_set_option, import_state, open_state) = (false, None, ImportState::None, OpenState::None);
            if sc.is_ident_start_at(sc.pos) {
                let seg = sc.read_ident_segment()?;
                if matches!(seg, "eval" | "check_failure") { return Err(rej(&format!("#{seg}"), cl, cc, "metaprogramming/IO command")); }
            }
            continue;
        }
        if b == b'+' {
            let (pl, pc) = (sc.line, sc.col);
            sc.bump_char();
            (expecting_attr_lbracket, pending_set_option, import_state, open_state) = (false, None, ImportState::None, OpenState::None);
            if sc.is_ident_start_at(sc.pos) {
                let saved = (sc.pos, sc.line, sc.col);
                if sc.read_ident_segment()? == "native" { return Err(rej("+native", pl, pc, "native_decide tactic option")); }
                (sc.pos, sc.line, sc.col) = saved;
            }
            continue;
        }
        if matches!(b, b'@' | b'[' | b']' | b'{' | b'}') {
            sc.bump_char();
            (pending_set_option, import_state, open_state) = (None, ImportState::None, OpenState::None);
            match b {
                b'@' => expecting_attr_lbracket = true,
                b'[' => {
                    if expecting_attr_lbracket { expecting_attr_lbracket = false; attr_bracket_depth = 1; }
                    else if attr_bracket_depth > 0 { attr_bracket_depth = attr_bracket_depth.saturating_add(1); }
                }
                b']' => { attr_bracket_depth = attr_bracket_depth.saturating_sub(1); expecting_attr_lbracket = false; }
                b'{' => { expecting_attr_lbracket = false; if let Some(top) = interp_brace_stack.last_mut() { *top = (*top).saturating_add(1); } }
                _ => {
                    expecting_attr_lbracket = false;
                    if let Some(top) = interp_brace_stack.last_mut() {
                        if *top == 0 { interp_brace_stack.pop(); if sc.scan_string_body(true)? { interp_brace_stack.push(0); } }
                        else { *top = (*top).saturating_sub(1); }
                    }
                }
            }
            continue;
        }

        if sc.is_ident_start_at(sc.pos) {
            let (tl, tc) = (sc.line, sc.col);
            segs.clear();
            segs.push(sc.read_ident_segment()?);
            while sc.peek_byte() == Some(b'.') && sc.is_ident_start_at(sc.pos.saturating_add(1)) { sc.bump_char(); segs.push(sc.read_ident_segment()?); }
            let trailing_dot = sc.peek_byte() == Some(b'.');
            let root_skip = segs.iter().take_while(|&&s| s == "_root_").count();
            let norm = &segs[root_skip..];

            if let Some((ol, oc)) = pending_set_option.take() {
                if norm.first() == Some(&"debug") { return Err(rej(&format!("set_option {}", segs.join(".")), ol, oc, "forbidden debug option")); }
            }
            if import_state == ImportState::AwaitingModule && !(norm.len() == 1 && matches!(norm[0], "public" | "private" | "all" | "meta")) {
                import_state = ImportState::None;
                if norm.first() == Some(&"Lean") { return Err(rej(&segs.join("."), tl, tc, "forbidden Lean compiler import")); }
                if norm.first() == Some(&"IO") { return Err(rej(&segs.join("."), tl, tc, "forbidden IO import")); }
                if norm.len() >= 2 && norm[0] == "System" && norm[1] == "IO" { return Err(rej(&segs.join("."), tl, tc, "System.IO escape hatch")); }
            }
            if open_state != OpenState::None {
                let ends_open = norm.len() == 1 && matches!(norm[0],
                    "in" | "def" | "theorem" | "lemma" | "private" | "protected" | "structure" | "inductive" | "class"
                    | "instance" | "abbrev" | "namespace" | "section" | "end" | "set_option" | "attribute" | "example"
                    | "import" | "variable" | "universe" | "mutual" | "noncomputable" | "open" | "where" | "deriving"
                );
                if ends_open { open_state = OpenState::None; }
                else if !(open_state == OpenState::AwaitingFirst && norm == ["scoped"]) {
                    open_state = OpenState::Active;
                    if norm.first() == Some(&"IO") { return Err(rej(&segs.join("."), tl, tc, "forbidden IO open")); }
                    if norm.len() >= 2 && norm[0] == "System" && norm[1] == "IO" { return Err(rej(&segs.join("."), tl, tc, "System.IO escape hatch")); }
                    if norm.first() == Some(&"Lean") { return Err(rej(&segs.join("."), tl, tc, "forbidden Lean open")); }
                }
            }
            if norm.len() == 1 {
                let w = norm[0];
                let tok = |fallback: &str| if root_skip > 0 { segs.join(".") } else { fallback.to_string() };
                if w == "IO" && (trailing_dot || root_skip > 0) { return Err(rej(&tok("IO."), tl, tc, "IO escape hatch")); }
                if let Some(reason) = classify_standalone_forbidden(w) { return Err(rej(&tok(w), tl, tc, reason)); }
                if attr_bracket_depth > 0 && is_forbidden_attr(w) { return Err(rej(&tok(w), tl, tc, "forbidden kernel/runtime attribute")); }
                if root_skip == 0 {
                    match w {
                        "set_option" => { pending_set_option = Some((tl, tc)); expecting_attr_lbracket = false; }
                        "import" => { import_state = ImportState::AwaitingModule; expecting_attr_lbracket = false; }
                        "open" => { open_state = OpenState::AwaitingFirst; expecting_attr_lbracket = false; }
                        _ => expecting_attr_lbracket = w == "attribute",
                    }
                } else { expecting_attr_lbracket = false; }
            } else if norm.len() >= 2 {
                expecting_attr_lbracket = false;
                if norm[0] == "IO" { return Err(rej(&segs.join("."), tl, tc, "IO escape hatch")); }
                if norm[0] == "System" && norm[1] == "IO" { return Err(rej(&segs.join("."), tl, tc, "System.IO escape hatch")); }
                if norm[0] == "Lean" && matches!(norm[1], "Meta" | "Elab" | "Core") { return Err(rej(&segs.join("."), tl, tc, "Lean metaprogramming escape hatch")); }
                if let Some(&last) = norm.last() {
                    if matches!(last, "sorry" | "sorryAx" | "admit" | "native_decide" | "bv_decide" | "implemented_by" | "ofReduceBool" | "ofReduceNat" | "trustCompiler" | "run_cmd" | "run_tac" | "initialize" | "builtin_initialize") {
                        return Err(rej(&segs.join("."), tl, tc, "qualified forbidden construct"));
                    }
                    if attr_bracket_depth > 0 && is_forbidden_attr(last) { return Err(rej(&segs.join("."), tl, tc, "forbidden kernel/runtime attribute")); }
                }
            } else { expecting_attr_lbracket = false; }

            if sc.peek_byte() == Some(b'!') && sc.peek_byte_at(1) == Some(b'"') {
                sc.bump_char(); sc.bump_char();
                if sc.scan_string_body(true)? { interp_brace_stack.push(0); }
            }
            continue;
        }

        let ch = sc.bump_char();
        (expecting_attr_lbracket, pending_set_option, import_state) = (false, None, ImportState::None);
        if !matches!(ch, Some('(' | ')' | ',' | '→' | '-' | '>')) { open_state = OpenState::None; }
    }

    if !interp_brace_stack.is_empty() { return Err(rej("s!\"", sc.line, sc.col, "unterminated interpolated string literal")); }
    let digest = compute_preflight_blake3(source);
    Ok(PreflightReport { checked_bytes: source.len(), line_count: source.lines().count(), preflight_blake3: encode_hex32(&digest), preflight_blake3_bytes: digest })
}

/// Raw NDJSON export bytes that crossed out of the disposable OS sandbox after passing the
/// pre-flight syntactic gate and crossing-artifact boundary check (still UNVERIFIED semantically
/// until parsed into `VerifiedOptionBExport`).
///
/// Consumer-owned, `0o400` sealed NDJSON export file backed by an ephemeral private directory.
/// Private fields, private constructors, NO `Deserialize`, NO `Default`.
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
    fn eq(&self, other: &Self) -> bool {
        self.export_blake3 == other.export_blake3 && self.byte_len == other.byte_len
    }
}
impl Eq for SealedExportFile {}

impl SealedExportFile {
    pub(super) fn from_reader<R: std::io::Read>(mut reader: R, max_bytes: usize) -> Result<Self, ReleaseDenial> {
        let dir = EphemeralPrivateDir::create("sealed-export")?;
        let path = dir.path().join("export.ndjson");
        let setup_err = |msg: String| ReleaseDenial::new("E_OPTB_SANDBOX_SETUP_FAILED", msg);
        let file = fs::OpenOptions::new().write(true).create_new(true).open(&path)
            .map_err(|e| setup_err(format!("failed creating sealed export file: {e}")))?;
        let mut writer = BufWriter::with_capacity(64 * 1024, file);
        let mut hasher = blake3::Hasher::new();
        let mut buf = vec![0u8; 64 * 1024];
        let (mut byte_len, max_u64) = (0u64, max_bytes as u64);
        loop {
            let n = reader.read(&mut buf).map_err(|e| {
                ReleaseDenial::new("E_OPTB_SANDBOX_ESCAPE_OR_FAILED", format!("failed reading Option B export stream: {e}"))
            })?;
            if n == 0 { break; }
            byte_len = byte_len.saturating_add(n as u64);
            if byte_len > max_u64 {
                return Err(ReleaseDenial::new("E_OPTB_EXPORT_QUOTA_EXCEEDED", format!("sandbox export.ndjson stream exceeded strict quota of {max_bytes} bytes")));
            }
            hasher.update(&buf[..n]);
            writer.write_all(&buf[..n]).map_err(|e| setup_err(format!("failed writing sealed export file: {e}")))?;
        }
        writer.flush().map_err(|e| setup_err(format!("failed flushing sealed export file: {e}")))?;
        drop(writer);
        if byte_len == 0 {
            return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "Option B export NDJSON is empty"));
        }
        set_mode_optb(&path, 0o400)?;
        set_mode_optb(dir.path(), 0o500)?;
        let meta = fs::symlink_metadata(&path).map_err(|e| setup_err(format!("failed lstat on sealed export file: {e}")))?;
        if meta.file_type().is_symlink() || !meta.file_type().is_file() || meta.len() != byte_len {
            return Err(ReleaseDenial::new("E_OPTB_SEALED_EXPORT_TAMPERED", "sealed export file failed post-seal regular-file/length audit"));
        }
        Ok(Self {
            _dir: Arc::new(dir),
            path,
            export_blake3: *hasher.finalize().as_bytes(),
            byte_len,
            #[cfg(unix)]
            dev: meta.dev(),
            #[cfg(unix)]
            ino: meta.ino(),
        })
    }

    pub fn path_verified(&self) -> Result<&Path, ReleaseDenial> {
        let meta = fs::symlink_metadata(&self.path).map_err(|e| {
            ReleaseDenial::new("E_OPTB_SEALED_EXPORT_TAMPERED", format!("failed lstat on sealed export: {e}"))
        })?;
        let ft = meta.file_type();
        let intact = !ft.is_symlink() && ft.is_file() && meta.len() == self.byte_len;
        #[cfg(unix)]
        let intact = intact && meta.dev() == self.dev && meta.ino() == self.ino && (meta.mode() & 0o777) == 0o400;
        if !intact {
            return Err(ReleaseDenial::new("E_OPTB_SEALED_EXPORT_TAMPERED", "sealed Option B export file metadata mismatch (possible TOCTOU or symlink swap)"));
        }
        Ok(&self.path)
    }

    pub fn open_verified(&self) -> Result<fs::File, ReleaseDenial> {
        fs::File::open(self.path_verified()?).map_err(|e| {
            ReleaseDenial::new("E_OPTB_SEALED_EXPORT_TAMPERED", format!("failed opening sealed export: {e}"))
        })
    }

    pub fn export_blake3(&self) -> [u8; 32] { self.export_blake3 }
    pub fn byte_len(&self) -> u64 { self.byte_len }
}

/// Sealed disk-backed export output from Stage 2 (`leanexport`), zero in-memory `Vec<u8>` copy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedSandboxExport {
    sealed: SealedExportFile,
    elapsed_ms: u64,
    preflight: PreflightReport,
}

impl SealedSandboxExport {
    pub fn sealed_export(&self) -> &SealedExportFile { &self.sealed }
    pub fn export_blake3(&self) -> [u8; 32] { self.sealed.export_blake3() }
    pub fn byte_len(&self) -> u64 { self.sealed.byte_len() }
    pub fn elapsed_ms(&self) -> u64 { self.elapsed_ms }
    pub fn preflight(&self) -> &PreflightReport { &self.preflight }
}

/// Private fields, no `Deserialize`, no `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SandboxExportBytes {
    raw_ndjson: Vec<u8>,
    export_blake3: [u8; 32],
    elapsed_ms: u64,
    preflight: PreflightReport,
}

impl SandboxExportBytes {
    pub fn raw_ndjson(&self) -> &[u8] { &self.raw_ndjson }
    pub fn export_blake3(&self) -> [u8; 32] { self.export_blake3 }
    pub fn elapsed_ms(&self) -> u64 { self.elapsed_ms }
    pub fn preflight(&self) -> &PreflightReport { &self.preflight }
}

/// Fail-closed audit of the sandbox crossing directory.
///
/// Enforces §9.2 item 3:
/// - Reject ANY symlink (`symlink_metadata`, never following links)
/// - Reject ANY `.olean` file escaping the sandbox
/// - Reject ANY non-regular file (dir, fifo, socket, device)
/// - Reject ANY unexpected filename other than `export.ndjson`
/// - Reject missing `export.ndjson` or oversized file (`> max_export_bytes`)
pub fn validate_crossing_output_dir(
    crossing_dir: &Path,
    max_export_bytes: usize,
) -> Result<Vec<u8>, ReleaseDenial> {
    let cross_err = |msg: String| ReleaseDenial::new("E_OPTB_FORBIDDEN_CROSSING_ARTIFACT", msg);
    let entries = fs::read_dir(crossing_dir)
        .map_err(|e| cross_err(format!("failed reading sandbox crossing dir `{}`: {e}", crossing_dir.display())))?;
    let mut export_file_path: Option<PathBuf> = None;
    let mut entry_count: usize = 0;

    for entry_res in entries {
        entry_count = entry_count.saturating_add(1);
        if entry_count > MAX_OPTB_CROSSING_DIR_ENTRIES {
            return Err(cross_err(format!("sandbox crossing dir exceeded strict file-count cap ({MAX_OPTB_CROSSING_DIR_ENTRIES})")));
        }
        let entry = entry_res.map_err(|e| cross_err(format!("failed iterating sandbox crossing dir: {e}")))?;
        let path = entry.path();
        let file_name = entry.file_name();
        let name_str = file_name.to_str().ok_or_else(|| cross_err("non-UTF-8 filename attempted to cross sandbox boundary".into()))?;
        // CRITICAL: use `symlink_metadata` (lstat) — NEVER follow symlinks!
        let meta = fs::symlink_metadata(&path)
            .map_err(|e| cross_err(format!("failed lstat on crossing artifact `{}`: {e}", path.display())))?;
        let ft = meta.file_type();
        if ft.is_symlink() { return Err(cross_err(format!("symlink `{name_str}` forbidden from crossing Option B sandbox boundary"))); }
        if name_str.ends_with(".olean") { return Err(cross_err(format!("untrusted .olean artifact `{name_str}` forbidden from crossing Option B sandbox boundary"))); }
        if !ft.is_file() { return Err(cross_err(format!("non-regular file `{name_str}` forbidden from crossing Option B sandbox boundary"))); }
        if name_str != "export.ndjson" { return Err(cross_err(format!("unexpected artifact `{name_str}` forbidden from crossing Option B sandbox boundary"))); }
        if meta.len() > max_export_bytes as u64 {
            return Err(ReleaseDenial::new("E_OPTB_EXPORT_QUOTA_EXCEEDED", format!("sandbox export.ndjson size {} exceeds strict quota of {max_export_bytes} bytes", meta.len())));
        }
        export_file_path = Some(path);
    }

    let Some(export_path) = export_file_path else {
        return Err(ReleaseDenial::new("E_OPTB_SANDBOX_ESCAPE_OR_FAILED", "sandbox exited without producing crossing artifact `export.ndjson`"));
    };
    let file = fs::File::open(&export_path).map_err(|e| cross_err(format!("failed opening crossing `export.ndjson`: {e}")))?;
    let mut raw = Vec::new();
    file.take((max_export_bytes as u64).saturating_add(1))
        .read_to_end(&mut raw)
        .map_err(|e| cross_err(format!("failed reading crossing `export.ndjson`: {e}")))?;
    if raw.len() > max_export_bytes {
        return Err(ReleaseDenial::new("E_OPTB_EXPORT_QUOTA_EXCEEDED", format!("sandbox export.ndjson stream exceeded strict quota of {max_export_bytes} bytes")));
    }
    if raw.is_empty() {
        return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "sandbox produced empty export.ndjson"));
    }
    Ok(raw)
}

fn spawn_bounded_pipe_reader<R: std::io::Read + Send + 'static>(
    reader: R,
    max_bytes: usize,
) -> thread::JoinHandle<Result<(Vec<u8>, bool), std::io::Error>> {
    thread::spawn(move || {
        let mut out = Vec::new();
        let mut limited = reader.take((max_bytes as u64).saturating_add(1));
        limited.read_to_end(&mut out)?;
        if out.len() > max_bytes {
            out.truncate(max_bytes);
            Ok((out, true))
        } else {
            Ok((out, false))
        }
    })
}

fn is_resource_limit_exit(exit_code: Option<i32>, combined_diag: &str) -> bool {
    if matches!(exit_code, Some(134 | 137 | 139 | 152 | 153)) { return true; }
    let lower = combined_diag.to_ascii_lowercase();
    [
        "out of memory", "cannot allocate memory", "std::bad_alloc", "memory allocation",
        "cpu time limit", "file size limit", "maximum recursion depth", "deterministic timeout",
        "no space left on device", "too many open files", "resource temporarily unavailable",
        "cannot fork", "pthread_create", "failed to create thread", "killed",
    ].iter().any(|k| lower.contains(k))
}

/// Fail-closed host audit of the Stage 1 ephemeral work directory after the untrusted `lean`
/// container has completely exited and been reaped:
/// - Rejects ANY symlink (`symlink_metadata`), non-regular file, or filename other than
///   `<mod_name>.olean` (`E_OPTB_FORBIDDEN_CROSSING_ARTIFACT`).
/// - Rejects oversized `.olean` (`> max_olean_bytes`, `E_OPTB_SANDBOX_RESOURCE_LIMIT`).
/// - Seals `<mod_name>.olean` (`0o400`) and `work_dir` (`0o500`) read-only before Stage 2.
fn validate_and_seal_stage1_olean_dir(
    work_dir: &Path,
    mod_name: &str,
    max_olean_bytes: u64,
) -> Result<(), ReleaseDenial> {
    let cross_err = |msg: String| ReleaseDenial::new("E_OPTB_FORBIDDEN_CROSSING_ARTIFACT", msg);
    let expected_name = format!("{mod_name}.olean");
    let mut found_path: Option<PathBuf> = None;
    let mut entry_count: usize = 0;
    let entries = fs::read_dir(work_dir)
        .map_err(|e| cross_err(format!("failed reading stage-1 work dir `{}`: {e}", work_dir.display())))?;
    for entry_res in entries {
        entry_count = entry_count.saturating_add(1);
        if entry_count > MAX_OPTB_CROSSING_DIR_ENTRIES {
            return Err(cross_err(format!("stage-1 work dir exceeded strict file-count cap ({MAX_OPTB_CROSSING_DIR_ENTRIES})")));
        }
        let entry = entry_res.map_err(|e| cross_err(format!("failed iterating stage-1 work dir: {e}")))?;
        let path = entry.path();
        let file_name = entry.file_name();
        let name_str = file_name.to_str().ok_or_else(|| cross_err("non-UTF-8 filename created in stage-1 work dir".into()))?;
        let meta = fs::symlink_metadata(&path)
            .map_err(|e| cross_err(format!("failed lstat on stage-1 artifact `{}`: {e}", path.display())))?;
        let ft = meta.file_type();
        if ft.is_symlink() || !ft.is_file() || name_str != expected_name {
            return Err(cross_err(format!("stage-1 untrusted elaboration planted forbidden artifact `{name_str}` (expected sole regular file `{expected_name}`)")));
        }
        if meta.len() > max_olean_bytes {
            return Err(ReleaseDenial::new("E_OPTB_SANDBOX_RESOURCE_LIMIT", format!("stage-1 `.olean` size {} exceeds cap {max_olean_bytes}", meta.len())));
        }
        found_path = Some(path);
    }
    let Some(olean_path) = found_path else {
        return Err(ReleaseDenial::new("E_OPTB_SANDBOX_ESCAPE_OR_FAILED", format!("stage-1 elaboration exited without producing `{expected_name}`")));
    };
    set_mode_optb(&olean_path, 0o400)?;
    set_mode_optb(work_dir, 0o500)?;
    Ok(())
}

fn open_seccomp_bpf_stdio(bpf_path: &Path) -> Result<Stdio, ReleaseDenial> {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let setup_err = |msg: String| ReleaseDenial::new("E_OPTB_SANDBOX_SETUP_FAILED", msg);
        if !bpf_path.exists() {
            fs::write(bpf_path, build_x86_64_seccomp_bpf())
                .map_err(|e| setup_err(format!("failed writing Option B seccomp BPF filter: {e}")))?;
            set_mode_optb(bpf_path, 0o400)?;
        }
        let bpf_file = fs::File::open(bpf_path)
            .map_err(|e| setup_err(format!("failed opening Option B seccomp BPF filter: {e}")))?;
        Ok(Stdio::from(bpf_file))
    }
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    {
        let _ = bpf_path;
        Err(ReleaseDenial::new("E_OPTB_SECCOMP_UNSUPPORTED", "Option B sandbox fails closed: Linux x86_64 cBPF seccomp enforcement is required"))
    }
}

enum StageStdoutSink {
    Diag(thread::JoinHandle<Result<(Vec<u8>, bool), std::io::Error>>),
    SealedExport(thread::JoinHandle<Result<SealedExportFile, ReleaseDenial>>),
}

enum StageStdoutOut {
    Diag,
    SealedExport(SealedExportFile),
}

struct BwrapStageConfig<'a> {
    elapsed_ms: &'a mut u64,
    wall_timeout_ms: u64,
    max_stdout_bytes: usize,
    max_stderr_bytes: usize,
    stdout_is_export: bool,
    stage_label: &'a str,
}

fn run_bwrap_stage(mut cmd: Command, seccomp_stdin: Stdio, cfg: BwrapStageConfig<'_>) -> Result<StageStdoutOut, ReleaseDenial> {
    let BwrapStageConfig { elapsed_ms, wall_timeout_ms, max_stdout_bytes, max_stderr_bytes, stdout_is_export, stage_label } = cfg;
    let setup_err = |msg: String| ReleaseDenial::new("E_OPTB_SANDBOX_SETUP_FAILED", msg);
    let fail_err = |msg: String| ReleaseDenial::new("E_OPTB_SANDBOX_ESCAPE_OR_FAILED", msg);
    cmd.stdin(seccomp_stdin).stdout(Stdio::piped()).stderr(Stdio::piped());

    let mut child = cmd.spawn().map_err(|e| setup_err(format!("failed spawning bwrap Option B {stage_label}: {e}")))?;
    let stdout_pipe = child.stdout.take().ok_or_else(|| setup_err(format!("missing stdout pipe for bwrap Option B {stage_label}")))?;
    let stderr_pipe = child.stderr.take().ok_or_else(|| setup_err(format!("missing stderr pipe for bwrap Option B {stage_label}")))?;
    let stdout_sink = if stdout_is_export {
        StageStdoutSink::SealedExport(thread::spawn(move || SealedExportFile::from_reader(stdout_pipe, max_stdout_bytes)))
    } else {
        StageStdoutSink::Diag(spawn_bounded_pipe_reader(stdout_pipe, max_stdout_bytes))
    };
    let stderr_handle = spawn_bounded_pipe_reader(stderr_pipe, max_stderr_bytes);

    let join_sink_ignore = |s: StageStdoutSink| match s {
        StageStdoutSink::Diag(h) => { let _ = h.join().is_err(); }
        StageStdoutSink::SealedExport(h) => { let _ = h.join().is_err(); }
    };
    const POLL_INTERVAL_MS: u64 = 10;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if *elapsed_ms >= wall_timeout_ms {
                    let _ = child.kill().is_err();
                    let _ = child.wait().is_err();
                    join_sink_ignore(stdout_sink);
                    let _ = stderr_handle.join().is_err();
                    return Err(ReleaseDenial::new("E_OPTB_SANDBOX_RESOURCE_LIMIT", format!("Option B {stage_label} exceeded wall-clock timeout of {wall_timeout_ms} ms")));
                }
                thread::sleep(Duration::from_millis(POLL_INTERVAL_MS));
                *elapsed_ms = (*elapsed_ms).saturating_add(POLL_INTERVAL_MS);
            }
            Err(e) => {
                let _ = child.kill().is_err();
                let _ = child.wait().is_err();
                join_sink_ignore(stdout_sink);
                let _ = stderr_handle.join().is_err();
                return Err(fail_err(format!("failed waiting on Option B {stage_label}: {e}")));
            }
        }
    };

    let (stderr_bytes, stderr_truncated) = stderr_handle.join()
        .map_err(|_| fail_err(format!("Option B {stage_label} stderr reader panicked")))?
        .map_err(|e| fail_err(format!("failed reading Option B {stage_label} stderr: {e}")))?;
    if stderr_truncated {
        join_sink_ignore(stdout_sink);
        return Err(ReleaseDenial::new("E_OPTB_SANDBOX_RESOURCE_LIMIT", format!("Option B {stage_label} diagnostic output exceeded strict bound of {max_stderr_bytes} bytes")));
    }

    match stdout_sink {
        StageStdoutSink::Diag(h) => {
            let (stdout_bytes, stdout_truncated) = h.join()
                .map_err(|_| fail_err(format!("Option B {stage_label} stdout reader panicked")))?
                .map_err(|e| fail_err(format!("failed reading Option B {stage_label} stdout: {e}")))?;
            if stdout_truncated {
                return Err(ReleaseDenial::new("E_OPTB_SANDBOX_RESOURCE_LIMIT", format!("Option B {stage_label} diagnostic output exceeded strict bound of {max_stdout_bytes} bytes")));
            }
            if !status.success() {
                let diag = format!("{}\n{}", String::from_utf8_lossy(&stdout_bytes), String::from_utf8_lossy(&stderr_bytes));
                let code = if is_resource_limit_exit(status.code(), &diag) { "E_OPTB_SANDBOX_RESOURCE_LIMIT" } else { "E_OPTB_SANDBOX_ESCAPE_OR_FAILED" };
                return Err(ReleaseDenial::new(code, format!("Option B {stage_label} failed (exit {:?}): {diag}", status.code())));
            }
            Ok(StageStdoutOut::Diag)
        }
        StageStdoutSink::SealedExport(h) => {
            let sealed_res = h.join().map_err(|_| fail_err(format!("Option B {stage_label} stdout reader panicked")))?;
            if let Err(ref denial) = sealed_res {
                if denial.code == "E_OPTB_EXPORT_QUOTA_EXCEEDED" { return Err(denial.clone()); }
            }
            if !status.success() {
                let diag = String::from_utf8_lossy(&stderr_bytes).into_owned();
                let code = if is_resource_limit_exit(status.code(), &diag) { "E_OPTB_SANDBOX_RESOURCE_LIMIT" } else { "E_OPTB_SANDBOX_ESCAPE_OR_FAILED" };
                return Err(ReleaseDenial::new(code, format!("Option B {stage_label} failed (exit {:?}): {diag}", status.code())));
            }
            Ok(StageStdoutOut::SealedExport(sealed_res?))
        }
    }
}

fn new_hardened_bwrap_cmd(
    bwrap_bin: &Path, lean_bin_dir: &Path, lean_sysroot: &Path,
    lean_path_inside: &str, tmp_tmpfs_bytes_cap: u64, canonical_base_dir: Option<&Path>,
) -> Command {
    let mut cmd = Command::new(bwrap_bin);
    cmd.env_clear();
    cmd.args(["--unshare-all", "--unshare-user", "--disable-userns", "--assert-userns-disabled", "--cap-drop", "ALL", "--die-with-parent", "--new-session", "--seccomp", "0", "--ro-bind", "/nix/store", "/nix/store"]);
    if let Some(base_dir) = canonical_base_dir { cmd.arg("--ro-bind").arg(base_dir).arg("/base"); }
    cmd.args(["--proc", "/proc", "--dev", "/dev", "--size"]).arg(tmp_tmpfs_bytes_cap.to_string())
        .args(["--tmpfs", "/tmp", "--chdir", "/work", "--setenv", "HOME", "/tmp", "--setenv", "TMPDIR", "/tmp", "--setenv", "PATH"]).arg(lean_bin_dir)
        .args(["--setenv", "LEAN_SYSROOT"]).arg(lean_sysroot)
        .args(["--setenv", "LEAN_PATH", lean_path_inside]);
    cmd
}

/// Elaborate untrusted producer `.lean` source and stream raw kernel NDJSON `ExportDag` bytes
/// directly into a private `0o400` [`SealedExportFile`] (zero in-memory `Vec<u8>` copy) across
/// TWO disposable OS-isolated `bwrap` + `prlimit` + cBPF seccomp containers.
pub fn elaborate_and_export_in_sandbox_sealed(
    policy: &OptionBSandboxPolicy, toolchain: &PinnedToolchain, mod_name: &str,
    untrusted_lean_source: &str, export_roots: &[&str], read_only_base_olean_dir: Option<&Path>,
) -> Result<SealedSandboxExport, ReleaseDenial> {
    let preflight = preflight_check_option_b_lean_source(untrusted_lean_source)?;
    elaborate_and_export_in_sandbox_inner(policy, toolchain, mod_name, untrusted_lean_source, export_roots, read_only_base_olean_dir, preflight)
}

fn sealed_to_sandbox_export_bytes(sealed_export: SealedSandboxExport) -> Result<SandboxExportBytes, ReleaseDenial> {
    let SealedSandboxExport { sealed, elapsed_ms, preflight } = sealed_export;
    let export_blake3 = sealed.export_blake3();
    let cap = usize::try_from(sealed.byte_len()).map_err(|_| ReleaseDenial::new("E_OPTB_SEALED_EXPORT_TAMPERED", "sealed export size overflows usize"))?;
    let mut raw_ndjson = Vec::with_capacity(cap);
    sealed.open_verified()?.read_to_end(&mut raw_ndjson)
        .map_err(|e| ReleaseDenial::new("E_OPTB_SEALED_EXPORT_TAMPERED", format!("failed reading sealed export bytes: {e}")))?;
    Ok(SandboxExportBytes { raw_ndjson, export_blake3, elapsed_ms, preflight })
}

/// Compatibility wrapper around [`elaborate_and_export_in_sandbox_sealed`] returning an in-memory
/// [`SandboxExportBytes`] buffer for callers/tests inspecting raw NDJSON slices directly.
pub fn elaborate_and_export_in_sandbox(
    policy: &OptionBSandboxPolicy, toolchain: &PinnedToolchain, mod_name: &str,
    untrusted_lean_source: &str, export_roots: &[&str], read_only_base_olean_dir: Option<&Path>,
) -> Result<SandboxExportBytes, ReleaseDenial> {
    sealed_to_sandbox_export_bytes(elaborate_and_export_in_sandbox_sealed(policy, toolchain, mod_name, untrusted_lean_source, export_roots, read_only_base_olean_dir)?)
}

#[cfg(test)]
fn elaborate_and_export_in_sandbox_bypass_preflight_for_test(
    policy: &OptionBSandboxPolicy, toolchain: &PinnedToolchain, mod_name: &str,
    untrusted_lean_source: &str, export_roots: &[&str], read_only_base_olean_dir: Option<&Path>,
) -> Result<SandboxExportBytes, ReleaseDenial> {
    let digest = compute_preflight_blake3(untrusted_lean_source);
    let synthetic = PreflightReport {
        checked_bytes: untrusted_lean_source.len(), line_count: untrusted_lean_source.lines().count(),
        preflight_blake3: encode_hex32(&digest), preflight_blake3_bytes: digest,
    };
    sealed_to_sandbox_export_bytes(elaborate_and_export_in_sandbox_inner(policy, toolchain, mod_name, untrusted_lean_source, export_roots, read_only_base_olean_dir, synthetic)?)
}

fn elaborate_and_export_in_sandbox_inner(
    policy: &OptionBSandboxPolicy, toolchain: &PinnedToolchain, mod_name: &str,
    untrusted_lean_source: &str, export_roots: &[&str], read_only_base_olean_dir: Option<&Path>,
    preflight: PreflightReport,
) -> Result<SealedSandboxExport, ReleaseDenial> {
    let OptionBSandboxPolicy {
        cpu_seconds_cap, address_space_bytes_cap, nproc_cap, work_tmpfs_bytes_cap,
        out_tmpfs_bytes_cap, wall_timeout_ms, max_export_bytes, max_diag_bytes,
        ref bwrap_bin, ref prlimit_bin, ref shell_bin, ref cat_bin,
    } = *policy;

    validate_safe_lean_ident(mod_name, "module name")?;
    if mod_name.contains('.') {
        return Err(ReleaseDenial::new("E_OPTB_INVALID_IDENTIFIER", format!("Option B top-level sandbox module `{mod_name}` must be a single segment")));
    }
    if export_roots.is_empty() {
        return Err(ReleaseDenial::new("E_OPTB_INVALID_IDENTIFIER", "export_roots must contain at least one target declaration"));
    }
    for root in export_roots { validate_safe_lean_ident(root, "export root")?; }

    // Canonicalize all host paths BEFORE entering the sandbox (Invariant #4).
    let canonical_lean = fs::canonicalize(toolchain.lean_bin()).map_err(|e| setup_err(format!("failed canonicalizing lean binary `{}`: {e}", toolchain.lean_bin().display())))?;
    let canonical_leanexport = fs::canonicalize(toolchain.leanexport_bin()).map_err(|e| setup_err(format!("failed canonicalizing leanexport binary `{}`: {e}", toolchain.leanexport_bin().display())))?;
    let lean_bin_dir = canonical_lean.parent().ok_or_else(|| setup_err("canonical lean binary has no parent bin directory".to_string()))?;
    let lean_sysroot = lean_bin_dir.parent().ok_or_else(|| setup_err("canonical lean bin directory has no parent sysroot".to_string()))?;
    let canonical_base_dir = match read_only_base_olean_dir {
        Some(dir) => Some(fs::canonicalize(dir).map_err(|e| setup_err(format!("failed canonicalizing base olean dir `{}`: {e}", dir.display())))?),
        None => None,
    };

    let ephemeral = EphemeralPrivateDir::create("sandbox")?;
    let input_dir = create_private_subdir(ephemeral.path(), "input", 0o700)?;
    let stage1_work = create_private_subdir(ephemeral.path(), "work", 0o700)?;
    let src_file = input_dir.join(format!("{mod_name}.lean"));
    fs::write(&src_file, untrusted_lean_source.as_bytes()).map_err(|e| setup_err(format!("failed staging untrusted lean input: {e}")))?;
    set_mode_optb(&src_file, 0o400)?;
    set_mode_optb(&input_dir, 0o500)?;

    let bpf_path = ephemeral.path().join("seccomp.bpf");
    let stage1_seccomp = open_seccomp_bpf_stdio(&bpf_path)?;
    let tmp_tmpfs_bytes_cap = work_tmpfs_bytes_cap.clamp(1024 * 1024, 64 * 1024 * 1024);
    // CRITICAL (P0-2): Verus-verified `/base` strictly BEFORE `/work` so untrusted `.olean`s cannot shadow base modules.
    use noble_pcc_elf_core::tcb_parsers::base_olean_stage_core::{validate_sandbox_lean_path_order, LeanPathEntryKind};
    let (lean_path_inside, lp_kinds): (&str, &[LeanPathEntryKind]) = if canonical_base_dir.is_some() {
        ("/base:/work", &[LeanPathEntryKind::StagedBaseDir, LeanPathEntryKind::OutOleanDir])
    } else {
        ("/work", &[LeanPathEntryKind::OutOleanDir])
    };
    validate_sandbox_lean_path_order(canonical_base_dir.is_some(), lp_kinds)
        .map_err(|e| setup_err(format!("invalid sandbox LEAN_PATH order: {e:?}")))?;
    let mut elapsed_ms = 0u64;

    // Stage 1: Untrusted `lean` elaboration ONLY (NO `/out`, NO export stdout pipe, direct exec).
    let mut cmd1 = new_hardened_bwrap_cmd(bwrap_bin, lean_bin_dir, lean_sysroot, lean_path_inside, tmp_tmpfs_bytes_cap, canonical_base_dir.as_deref());
    cmd1.arg("--ro-bind").arg(&input_dir).arg("/in").arg("--bind").arg(&stage1_work).arg("/work").arg("--")
        .arg(prlimit_bin)
        .args([format!("--cpu={cpu_seconds_cap}"), format!("--as={address_space_bytes_cap}"), format!("--fsize={work_tmpfs_bytes_cap}"), format!("--nproc={nproc_cap}"), format!("--nofile={OPTB_SANDBOX_NOFILE_CAP}"), "--".to_string()])
        .arg(&canonical_lean).args(["-j", "1", "-R", "/in", "-o"]).arg(format!("/work/{mod_name}.olean")).arg(format!("/in/{mod_name}.lean"));
    let _ = run_bwrap_stage(cmd1, stage1_seccomp, BwrapStageConfig {
        elapsed_ms: &mut elapsed_ms, wall_timeout_ms, max_stdout_bytes: max_diag_bytes,
        max_stderr_bytes: max_diag_bytes, stdout_is_export: false, stage_label: "stage-1 untrusted lean",
    })?;

    // Host lstat-audits `stage1_work` (sole regular `<mod>.olean` only) and seals it `0o400`/`0o500`.
    validate_and_seal_stage1_olean_dir(&stage1_work, mod_name, work_tmpfs_bytes_cap)?;

    // Stage 2: Fresh disposable `bwrap`+`seccomp` container running ONLY pinned `leanexport`
    // with `/work` strictly `--ro-bind` (ZERO untrusted code executes in Stage 2).
    let stage2_seccomp = open_seccomp_bpf_stdio(&bpf_path)?;
    let fsize_cap = (max_export_bytes as u64).saturating_add(1).max(MIN_SANDBOX_FSIZE_BYTES);
    let mut cmd2 = new_hardened_bwrap_cmd(bwrap_bin, lean_bin_dir, lean_sysroot, lean_path_inside, tmp_tmpfs_bytes_cap, canonical_base_dir.as_deref());
    cmd2.arg("--ro-bind").arg(&stage1_work).arg("/work").arg("--size").arg(out_tmpfs_bytes_cap.to_string()).args(["--tmpfs", "/out", "--"])
        .arg(prlimit_bin)
        .args([format!("--cpu={cpu_seconds_cap}"), format!("--as={address_space_bytes_cap}"), format!("--fsize={fsize_cap}"), format!("--nproc={nproc_cap}"), format!("--nofile={OPTB_SANDBOX_NOFILE_CAP}"), "--".to_string()])
        .arg(shell_bin).args(["-eu", "-c", "exec </dev/null; exp_bin=\"$1\"; cat_bin=\"$2\"; mod=\"$3\"; shift 3; \"$exp_bin\" \"$mod\" -- \"$@\" > /out/export.ndjson; \"$cat_bin\" /out/export.ndjson", "optb-export"])
        .arg(&canonical_leanexport).arg(cat_bin).arg(mod_name);
    for root in export_roots { cmd2.arg(root); }
    let StageStdoutOut::SealedExport(sealed) = run_bwrap_stage(cmd2, stage2_seccomp, BwrapStageConfig {
        elapsed_ms: &mut elapsed_ms, wall_timeout_ms, max_stdout_bytes: max_export_bytes,
        max_stderr_bytes: max_diag_bytes, stdout_is_export: true, stage_label: "stage-2 pinned leanexport",
    })? else {
        return Err(ReleaseDenial::new("E_OPTB_SANDBOX_ESCAPE_OR_FAILED", "stage-2 export returned unexpected diagnostic stdout variant"));
    };
    Ok(SealedSandboxExport { sealed, elapsed_ms, preflight })
}

// ============================================================================
// 2. Clean Consumer-Owned External ExportDag Verifier (`VerifiedOptionBExport`)
// ============================================================================

/// Exact structural Lean kernel expression AST supplied by the trusted consumer.
///
/// Every node is matched structurally against the exported theorem/def DAG (after stripping
/// transparent `MData` wrappers), including universe `Sort` level, `Lam.ty`, and `LetE.ty`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBExprAst {
    BVar(u64),
    Sort(u64),
    Const(String),
    App(Box<OptionBExprAst>, Box<OptionBExprAst>),
    Lam {
        ty: Box<OptionBExprAst>,
        body: Box<OptionBExprAst>,
    },
    ForallE {
        ty: Box<OptionBExprAst>,
        body: Box<OptionBExprAst>,
    },
    LetE {
        ty: Box<OptionBExprAst>,
        val: Box<OptionBExprAst>,
        body: Box<OptionBExprAst>,
    },
    Proj {
        type_name: String,
        idx: u64,
        struct_expr: Box<OptionBExprAst>,
    },
    NatVal(String),
    StrVal(String),
}

impl OptionBExprAst {
    pub fn app(func: Self, arg: Self) -> Self {
        Self::App(Box::new(func), Box::new(arg))
    }

    pub fn app_chain(head: Self, args: Vec<Self>) -> Self {
        let mut cur = head;
        for arg in args {
            cur = Self::app(cur, arg);
        }
        cur
    }
}

/// Closed authority enum distinguishing consumer-generated theorem statements (Soundness Audit C2)
pub use super::receipt::OptionBStatementAuthority;

/// Consumer-derived binding check enforced on a named declaration inside an Option B `ExportDag`
/// (closes P0-1, C1, and H1: prevents detached hex strings, unbound `prog`/`entryPre`, and fake
/// behavioral spec claims).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBExpectedDefValue {
    /// Exact structural Lean kernel AST match on a monomorphic `def`'s value expression
    /// (e.g. consumer-derived `StoreWorldProg` or `StoreWorldEntryPre` from parsed `.nssa`).
    ExactDefValueAst(OptionBExprAst),
    /// Evaluate a concrete `List UInt8` (`is_chunked_list = false`) or `List (List UInt8)`
    /// (`is_chunked_list = true`) `def` value directly from the exported DAG into raw bytes and
    /// enforce exact byte length and BLAKE3 digest equality.
    ByteListMatchingBlake3 {
        is_chunked_list: bool,
        expected_blake3: [u8; 32],
        expected_len: usize,
    },
    /// Exact structural Lean kernel AST match on a companion monomorphic `thm` type
    /// (e.g. a constructive `NobleNonVacuous` witness or `prog_eq` equivalence theorem).
    CompanionTheoremAst(OptionBExprAst),
    /// Consumer-pinned behavioral specification binding tying a named monomorphic `def` value AST
    /// (referenced by the target theorem) or behavioral spec `thm` type AST (referencing a bound
    /// artifact/program constant from the target theorem) to its frozen `expected_ast_blake3`.
    ///
    /// A declaration pin is not a behavioral relation and never elevates generic exports.
    BehavioralSpecAstDigest {
        expected_ast_blake3: [u8; 32],
    },
}

/// Named consumer-derived declaration requirement bound into [`OptionBTargetBinding`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBExpectedDef {
    pub name: String,
    pub expected: OptionBExpectedDefValue,
}

/// Consumer-supplied 4-layer hash-addressed binding tying an Option B proof export to an exact
/// `(spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3)` identity tuple,
/// target theorem name, AND consumer-derived `expected_defs` (including at least one concrete
/// `ByteListMatchingBlake3` binding `artifact_blake3` directly in the exported kernel DAG).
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
    /// Compiled-in minimal-definition `NobleBaseDefs` + Lean 4.35 core prelude base closure
    /// (`1,385` base decls vs `5,500+` full `X86_64StoreWorldSem` decls).
    pub fn compiled_in_noble_base_defs() -> Self {
        let required: BTreeMap<String, [u8; 32]> = PINNED_OPTB_NOBLE_BASE_DEFS_REQUIRED_DECLS
            .iter().map(|&(name, hex)| (name.to_string(), decode_hex32_const(hex))).collect();
        let allowed: BTreeMap<String, [u8; 32]> = PINNED_OPTB_LEAN435_CORE_PRELUDE_DECLS
            .iter().chain(PINNED_OPTB_NOBLE_BASE_DEFS_ALLOWED_DECLS.iter())
            .map(|&(name, hex)| (name.to_string(), decode_hex32_const(hex))).collect();
        let mut protected: Vec<String> = OPTB_PROTECTED_NOBLE_NAMESPACES.iter().map(|s| (*s).to_string()).collect();
        protected.push("NobleBaseDefs".to_string());
        Self { closure_id: "compiled-in-noble-base-defs/v1", required_decl_digests: required, allowed_base_decl_digests: allowed, protected_namespace_prefixes: protected }
    }
    #[cfg(test)]
    pub fn compiled_in_minimal() -> Self {
        let allowed = PINNED_OPTB_LEAN435_CORE_PRELUDE_DECLS.iter().map(|&(n, h)| (n.to_string(), decode_hex32_const(h))).collect();
        Self {
            closure_id: "compiled-in-minimal/v2", required_decl_digests: BTreeMap::new(), allowed_base_decl_digests: allowed,
            protected_namespace_prefixes: OPTB_PROTECTED_NOBLE_NAMESPACES.iter().map(|s| (*s).to_string()).collect(),
        }
    }

    /// Compiled-in pinned `X86_64StoreWorldSem` + Lean 4.35 core prelude base closure.
    pub fn compiled_in_store_world() -> Self {
        let required = PINNED_OPTB_STORE_WORLD_REQUIRED_DECLS.iter().map(|&(n, h)| (n.to_string(), decode_hex32_const(h))).collect();
        let allowed = PINNED_OPTB_LEAN435_CORE_PRELUDE_DECLS.iter().chain(PINNED_OPTB_STORE_WORLD_ALLOWED_DECLS.iter())
            .map(|&(n, h)| (n.to_string(), decode_hex32_const(h))).collect();
        Self {
            closure_id: "compiled-in-store-world/v2", required_decl_digests: required, allowed_base_decl_digests: allowed,
            protected_namespace_prefixes: OPTB_PROTECTED_NOBLE_NAMESPACES.iter().map(|s| (*s).to_string()).collect(),
        }
    }

    /// Deterministic BLAKE3 digest of this compiled-in base closure for `VerifiedSpecProfileManifest`.
    pub fn closure_blake3(&self) -> [u8; 32] {
        let Self { closure_id, ref required_decl_digests, ref allowed_base_decl_digests, ref protected_namespace_prefixes } = *self;
        let mut h = blake3::Hasher::new();
        h.update(b"noble-pcc-optb-base-closure/v2\0");
        h.update(closure_id.as_bytes()); h.update(&[0u8]);
        h.update(&(required_decl_digests.len() as u64).to_le_bytes());
        for (k, v) in required_decl_digests { h.update(k.as_bytes()); h.update(&[0u8]); h.update(v); }
        h.update(&(allowed_base_decl_digests.len() as u64).to_le_bytes());
        for (k, v) in allowed_base_decl_digests { h.update(k.as_bytes()); h.update(&[0u8]); h.update(v); }
        h.update(&(protected_namespace_prefixes.len() as u64).to_le_bytes());
        for p in protected_namespace_prefixes { h.update(p.as_bytes()); h.update(&[0u8]); }
        *h.finalize().as_bytes()
    }

    pub fn closure_id(&self) -> &'static str { self.closure_id }
    pub fn required_decl_count(&self) -> usize { self.required_decl_digests.len() }
    pub fn allowed_base_decl_count(&self) -> usize { self.allowed_base_decl_digests.len() }
    pub fn protected_namespace_prefixes(&self) -> &[String] { &self.protected_namespace_prefixes }

    #[cfg(test)]
    pub(super) fn for_test_custom(
        required_decl_digests: BTreeMap<String, [u8; 32]>, allowed_base_decl_digests: BTreeMap<String, [u8; 32]>, protected_namespace_prefixes: Vec<String>,
    ) -> Self {
        Self { closure_id: "test-custom", required_decl_digests, allowed_base_decl_digests, protected_namespace_prefixes }
    }
}

/// Sealed, consumer-verified Option B export DAG backed by a `0o400` [`SealedExportFile`]
/// (zero in-memory `raw_ndjson: Vec<u8>` copy).
///
/// Private fields, private constructor, NO `Deserialize`, NO `Default`.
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

// ============================================================================
// Zero-DOM Strict Streaming JSON Object Parser (RFC 8259 + Duplicate-Key Reject)
// ============================================================================

struct JsonCursor<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line_no: usize,
}

impl<'a> JsonCursor<'a> {
    fn new(src: &'a str, line_no: usize) -> Self { Self { src, bytes: src.as_bytes(), pos: 0, line_no } }
    fn err(&self, msg: &str) -> ReleaseDenial { ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("strict Option B NDJSON error at line {}: {msg}", self.line_no)) }
    fn peek(&self) -> Option<u8> { self.bytes.get(self.pos).copied() }
    fn skip_ws(&mut self) { while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) { self.pos = self.pos.saturating_add(1); } }

    fn expect_byte(&mut self, expected: u8) -> Result<(), ReleaseDenial> {
        if self.peek() == Some(expected) { self.pos = self.pos.saturating_add(1); Ok(()) } else { Err(self.err(&format!("expected `{}`", expected as char))) }
    }

    fn expect_eof(&mut self) -> Result<(), ReleaseDenial> {
        self.skip_ws();
        if self.pos == self.bytes.len() { Ok(()) } else { Err(self.err("trailing garbage after JSON object")) }
    }

    fn parse_hex4(&mut self) -> Result<u16, ReleaseDenial> {
        if self.pos.saturating_add(4) > self.bytes.len() { return Err(self.err("truncated \\uXXXX escape")); }
        let mut val: u16 = 0;
        for &b in &self.bytes[self.pos..self.pos.saturating_add(4)] {
            let d = match b { b'0'..=b'9' => b.saturating_sub(b'0'), b'a'..=b'f' => (b.saturating_sub(b'a')).saturating_add(10), b'A'..=b'F' => (b.saturating_sub(b'A')).saturating_add(10), _ => return Err(self.err("invalid hex in \\uXXXX")) };
            val = (val << 4) | (d as u16);
        }
        self.pos = self.pos.saturating_add(4);
        Ok(val)
    }

    fn parse_string_cow(&mut self) -> Result<Cow<'a, str>, ReleaseDenial> {
        self.skip_ws();
        self.expect_byte(b'"')?;
        let start = self.pos;
        while let Some(&b) = self.bytes.get(self.pos) {
            if b == b'"' { let s = &self.src[start..self.pos]; self.pos = self.pos.saturating_add(1); return Ok(Cow::Borrowed(s)); }
            if b == b'\\' { break; }
            if b < 0x20 { return Err(self.err("unescaped control character in JSON string")); }
            self.pos = self.pos.saturating_add(1);
        }
        let mut out = String::from(&self.src[start..self.pos]);
        while let Some(&b) = self.bytes.get(self.pos) {
            match b {
                b'"' => { self.pos = self.pos.saturating_add(1); return Ok(Cow::Owned(out)); }
                b'\\' => {
                    self.pos = self.pos.saturating_add(1);
                    let esc = self.peek().ok_or_else(|| self.err("truncated escape"))?;
                    self.pos = self.pos.saturating_add(1);
                    match esc {
                        b'"' => out.push('"'), b'\\' => out.push('\\'), b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'), b'f' => out.push('\u{000C}'),
                        b'n' => out.push('\n'), b'r' => out.push('\r'), b't' => out.push('\t'),
                        b'u' => {
                            let code = self.parse_hex4()?;
                            let cp = if (0xD800..=0xDBFF).contains(&code) {
                                if self.bytes.get(self.pos..self.pos.saturating_add(2)) != Some(b"\\u") { return Err(self.err("lone high surrogate")); }
                                self.pos = self.pos.saturating_add(2);
                                let lo = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&lo) { return Err(self.err("invalid low surrogate")); }
                                u32::saturating_add(0x10000, ((code as u32).saturating_sub(0xD800) << 10) | (lo as u32).saturating_sub(0xDC00))
                            } else if (0xDC00..=0xDFFF).contains(&code) {
                                return Err(self.err("lone low surrogate"));
                            } else {
                                code as u32
                            };
                            out.push(char::from_u32(cp).ok_or_else(|| self.err("invalid unicode scalar"))?);
                        }
                        _ => return Err(self.err("invalid JSON string escape")),
                    }
                }
                c if c < 0x20 => return Err(self.err("unescaped control character in JSON string")),
                _ => {
                    let ch = self.src[self.pos..].chars().next().ok_or_else(|| self.err("invalid UTF-8"))?;
                    self.pos = self.pos.saturating_add(ch.len_utf8());
                    out.push(ch);
                }
            }
        }
        Err(self.err("unterminated JSON string"))
    }

    fn parse_u64(&mut self) -> Result<u64, ReleaseDenial> {
        self.skip_ws();
        let start = self.pos;
        match self.peek() {
            Some(b'0') => { self.pos = self.pos.saturating_add(1); if self.peek().is_some_and(|b| b.is_ascii_digit()) { return Err(self.err("leading zero")); } }
            Some(b'1'..=b'9') => { self.pos = self.pos.saturating_add(1); while self.peek().is_some_and(|b| b.is_ascii_digit()) { self.pos = self.pos.saturating_add(1); } }
            Some(_) | None => return Err(self.err("expected unsigned JSON integer")),
        }
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) { return Err(self.err("expected integer, found float/exponent")); }
        self.src[start..self.pos].parse::<u64>().map_err(|_| self.err("u64 overflow"))
    }

    fn parse_bool(&mut self) -> Result<bool, ReleaseDenial> {
        self.skip_ws();
        if self.bytes.get(self.pos..self.pos.saturating_add(4)) == Some(b"true") { self.pos = self.pos.saturating_add(4); Ok(true) }
        else if self.bytes.get(self.pos..self.pos.saturating_add(5)) == Some(b"false") { self.pos = self.pos.saturating_add(5); Ok(false) }
        else { Err(self.err("expected JSON boolean")) }
    }

    fn parse_object<F: FnMut(&mut Self, &str) -> Result<(), ReleaseDenial>>(&mut self, depth: usize, mut on_field: F) -> Result<usize, ReleaseDenial> {
        if depth > MAX_OPTB_JSON_DEPTH { return Err(self.err("JSON nesting depth limit exceeded")); }
        self.skip_ws();
        self.expect_byte(b'{')?;
        self.skip_ws();
        if self.peek() == Some(b'}') { self.pos = self.pos.saturating_add(1); return Ok(0); }
        let mut seen: Vec<Cow<'a, str>> = Vec::with_capacity(6);
        loop {
            let key = self.parse_string_cow()?;
            if seen.iter().any(|k| k.as_ref() == key.as_ref()) { return Err(self.err(&format!("DuplicateKey: duplicate JSON key `{key}`"))); }
            seen.push(key);
            self.skip_ws();
            self.expect_byte(b':')?;
            on_field(self, seen[(seen.len()).saturating_sub(1)].as_ref())?;
            self.skip_ws();
            match self.peek() {
                Some(b',') => { self.pos = self.pos.saturating_add(1); self.skip_ws(); }
                Some(b'}') => { self.pos = self.pos.saturating_add(1); return Ok(seen.len()); }
                Some(_) | None => return Err(self.err("expected `,` or `}` in JSON object")),
            }
        }
    }

    fn parse_array<F: FnMut(&mut Self, usize) -> Result<(), ReleaseDenial>>(&mut self, depth: usize, mut on_elem: F) -> Result<usize, ReleaseDenial> {
        if depth > MAX_OPTB_JSON_DEPTH { return Err(self.err("JSON nesting depth limit exceeded")); }
        self.skip_ws();
        self.expect_byte(b'[')?;
        self.skip_ws();
        if self.peek() == Some(b']') { self.pos = self.pos.saturating_add(1); return Ok(0); }
        let mut idx = 0usize;
        loop {
            on_elem(self, idx)?;
            idx = idx.saturating_add(1);
            self.skip_ws();
            match self.peek() {
                Some(b',') => { self.pos = self.pos.saturating_add(1); self.skip_ws(); }
                Some(b']') => { self.pos = self.pos.saturating_add(1); return Ok(idx); }
                Some(_) | None => return Err(self.err("expected `,` or `]` in JSON array")),
            }
        }
    }

    fn parse_u64_pair(&mut self, depth: usize) -> Result<(u64, u64), ReleaseDenial> {
        let mut pair = [0u64; 2];
        let n = self.parse_array(depth, |c, i| { if i >= 2 { return Err(c.err("expected 2-element integer array")); } pair[i] = c.parse_u64()?; Ok(()) })?;
        if n != 2 { return Err(self.err("expected 2-element integer array")); }
        Ok((pair[0], pair[1]))
    }

    fn parse_u64_vec(&mut self, depth: usize) -> Result<Vec<u64>, ReleaseDenial> {
        let mut out = Vec::new();
        self.parse_array(depth, |c, _| { out.push(c.parse_u64()?); Ok(()) })?;
        Ok(out)
    }

    fn skip_value(&mut self, depth: usize) -> Result<(), ReleaseDenial> {
        if depth > MAX_OPTB_JSON_DEPTH { return Err(self.err("JSON nesting depth limit exceeded")); }
        self.skip_ws();
        match self.peek() {
            Some(b'{') => { self.parse_object(depth.saturating_add(1), |c, _| c.skip_value(depth.saturating_add(1)))?; Ok(()) }
            Some(b'[') => { self.parse_array(depth.saturating_add(1), |c, _| c.skip_value(depth.saturating_add(1)))?; Ok(()) }
            Some(b'"') => { self.parse_string_cow()?; Ok(()) }
            Some(b't' | b'f') => { self.parse_bool()?; Ok(()) }
            Some(b'n') if self.bytes.get(self.pos..self.pos.saturating_add(4)) == Some(b"null") => { self.pos = self.pos.saturating_add(4); Ok(()) }
            Some(b'-' | b'0'..=b'9') => {
                if self.peek() == Some(b'-') { self.pos = self.pos.saturating_add(1); }
                match self.peek() {
                    Some(b'0') => { self.pos = self.pos.saturating_add(1); if self.peek().is_some_and(|b| b.is_ascii_digit()) { return Err(self.err("leading zero")); } }
                    Some(b'1'..=b'9') => { self.pos = self.pos.saturating_add(1); while self.peek().is_some_and(|b| b.is_ascii_digit()) { self.pos = self.pos.saturating_add(1); } }
                    Some(_) | None => return Err(self.err("malformed JSON number")),
                }
                if self.peek() == Some(b'.') {
                    self.pos = self.pos.saturating_add(1);
                    if !self.peek().is_some_and(|b| b.is_ascii_digit()) { return Err(self.err("malformed JSON fraction")); }
                    while self.peek().is_some_and(|b| b.is_ascii_digit()) { self.pos = self.pos.saturating_add(1); }
                }
                if matches!(self.peek(), Some(b'e' | b'E')) {
                    self.pos = self.pos.saturating_add(1);
                    if matches!(self.peek(), Some(b'+' | b'-')) { self.pos = self.pos.saturating_add(1); }
                    if !self.peek().is_some_and(|b| b.is_ascii_digit()) { return Err(self.err("malformed JSON exponent")); }
                    while self.peek().is_some_and(|b| b.is_ascii_digit()) { self.pos = self.pos.saturating_add(1); }
                }
                Ok(())
            }
            Some(_) | None => Err(self.err("unexpected token in JSON value")),
        }
    }
}

const SEG_ANON: u8 = 0;
const SEG_STR: u8 = 1;
const SEG_NUM: u8 = 2;

#[derive(Clone, Copy, Debug)]
struct CompactNameEntry { parent: u32, seg_kind: u8, depth: u16, seg_off: u32, seg_len: u32, num_val: u64 }

fn fnv1a_name_key(parent: u32, seg_kind: u8, bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in parent.to_le_bytes().iter().chain(std::iter::once(&seg_kind)).chain(bytes.iter()) {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

#[derive(Clone)]
struct CompactNameArena {
    entries: Vec<CompactNameEntry>,
    str_slab: Vec<u8>,
    intern_table: Vec<u32>,
    dense_ids: Vec<u32>,
    sparse_ids: BTreeMap<u64, u32>,
}

impl CompactNameArena {
    fn new() -> Self {
        Self {
            entries: vec![CompactNameEntry { parent: 0, seg_kind: SEG_ANON, depth: 0, seg_off: 0, seg_len: 0, num_val: 0 }],
            str_slab: Vec::new(),
            intern_table: vec![u32::MAX; 1024],
            dense_ids: vec![0],
            sparse_ids: BTreeMap::new(),
        }
    }

    fn seg_str(&self, e: CompactNameEntry) -> &str {
        std::str::from_utf8(&self.str_slab[e.seg_off as usize..(e.seg_off as usize).saturating_add(e.seg_len as usize)]).unwrap_or("")
    }

    fn rehash(&mut self) {
        let new_cap = self.intern_table.len().saturating_mul(2);
        let mask = new_cap.saturating_sub(1);
        let mut table = vec![u32::MAX; new_cap];
        for (idx, &e) in self.entries.iter().enumerate().skip(1) {
            let h = if e.seg_kind == SEG_STR {
                fnv1a_name_key(e.parent, SEG_STR, self.seg_str(e).as_bytes())
            } else {
                fnv1a_name_key(e.parent, SEG_NUM, &e.num_val.to_le_bytes())
            };
            let mut slot = (h as usize) & mask;
            while table[slot] != u32::MAX { slot = slot.saturating_add(1) & mask; }
            if let Ok(idx_u32) = u32::try_from(idx) {
                table[slot] = idx_u32;
            }
        }
        self.intern_table = table;
    }

    fn probe(&self, parent: u32, seg_kind: u8, bytes: &[u8], num_val: u64) -> (usize, Option<u32>) {
        let mask = (self.intern_table.len()).saturating_sub(1);
        let mut slot = (fnv1a_name_key(parent, seg_kind, bytes) as usize) & mask;
        loop {
            let cur = self.intern_table[slot];
            if cur == u32::MAX { return (slot, None); }
            let e = self.entries[cur as usize];
            if e.parent == parent && e.seg_kind == seg_kind && ((seg_kind == SEG_STR && self.seg_str(e).as_bytes() == bytes) || (seg_kind == SEG_NUM && e.num_val == num_val)) {
                return (slot, Some(cur));
            }
            slot = slot.saturating_add(1) & mask;
        }
    }

    fn intern(&mut self, parent: u32, seg_kind: u8, seg_bytes: &[u8], num_val: u64) -> Result<u32, ReleaseDenial> {
        let key_bytes = if seg_kind == SEG_STR { seg_bytes } else { &num_val.to_le_bytes() };
        if let (_, Some(id)) = self.probe(parent, seg_kind, key_bytes, num_val) { return Ok(id); }
        if self.entries.len().saturating_mul(2) >= self.intern_table.len() { self.rehash(); }
        let depth = self.entries[parent as usize].depth.checked_add(1)
            .ok_or_else(|| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "Lean name segment depth overflow"))?;
        let (seg_off, seg_len) = if seg_kind == SEG_STR {
            let off = u32::try_from(self.str_slab.len()).map_err(|_| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "name slab overflow"))?;
            let len = u32::try_from(seg_bytes.len()).map_err(|_| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "name segment overflow"))?;
            self.str_slab.extend_from_slice(seg_bytes);
            (off, len)
        } else { (0, 0) };
        let id = u32::try_from(self.entries.len()).map_err(|_| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "name count overflow"))?;
        self.entries.push(CompactNameEntry { parent, seg_kind, depth, seg_off, seg_len, num_val });
        let (slot, _) = self.probe(parent, seg_kind, key_bytes, num_val);
        self.intern_table[slot] = id;
        Ok(id)
    }

    fn get_by_export_id(&self, export_id: u64) -> Option<u32> {
        usize::try_from(export_id).ok().and_then(|i| self.dense_ids.get(i).copied()).or_else(|| self.sparse_ids.get(&export_id).copied())
    }

    fn bind_export_id(&mut self, export_id: u64, canon: u32, line_no: usize) -> Result<(), ReleaseDenial> {
        if self.get_by_export_id(export_id).is_some() {
            return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("duplicate name index `in`: {export_id} at line {line_no}")));
        }
        if export_id == self.dense_ids.len() as u64 && self.sparse_ids.is_empty() { self.dense_ids.push(canon); } else { self.sparse_ids.insert(export_id, canon); }
        Ok(())
    }

    fn lookup_dotted(&self, dotted: &str) -> Option<u32> {
        if dotted.is_empty() { return Some(0); }
        let mut cur = 0u32;
        for seg in dotted.split('.') { cur = self.probe(cur, SEG_STR, seg.as_bytes(), 0).1?; }
        Some(cur)
    }

    fn matches_dotted_str(&self, mut cur: u32, expected: &str) -> bool {
        if expected.is_empty() { return cur == 0; }
        for seg in expected.rsplit('.') {
            if cur == 0 { return false; }
            let e = self.entries[cur as usize];
            if e.seg_kind != SEG_STR || self.seg_str(e) != seg { return false; }
            cur = e.parent;
        }
        cur == 0
    }

    fn in_protected_namespace(&self, canon: u32, prefix: &str) -> bool {
        let trimmed = prefix.trim_end_matches('.');
        if trimmed.is_empty() { return false; }
        let prefix_len = (trimmed.bytes().filter(|&b| b == b'.').count()).saturating_add(1);
        let depth = self.entries[canon as usize].depth as usize;
        if depth < prefix_len { return false; }
        let mut cur = canon;
        for _ in 0..depth.saturating_sub(prefix_len) { cur = self.entries[cur as usize].parent; }
        for seg in trimmed.rsplit('.') {
            let e = self.entries[cur as usize];
            if e.seg_kind != SEG_STR || self.seg_str(e) != seg { return false; }
            cur = e.parent;
        }
        true
    }

    fn collect_chain(&self, mut canon: u32) -> Vec<u32> {
        let mut buf = Vec::with_capacity(self.entries[canon as usize].depth as usize);
        while canon != 0 { buf.push(canon); canon = self.entries[canon as usize].parent; }
        buf.reverse();
        buf
    }

    fn cmp_names(&self, a: u32, b: u32) -> std::cmp::Ordering {
        if a == b { return std::cmp::Ordering::Equal; }
        let (ca, cb) = (self.collect_chain(a), self.collect_chain(b));
        for (&ia, &ib) in ca.iter().zip(cb.iter()) {
            let (ea, eb) = (self.entries[ia as usize], self.entries[ib as usize]);
            let ord = match (ea.seg_kind, eb.seg_kind) {
                (SEG_STR, SEG_STR) => self.seg_str(ea).cmp(self.seg_str(eb)),
                (SEG_NUM, SEG_NUM) => ea.num_val.cmp(&eb.num_val),
                (SEG_STR, SEG_NUM) => std::cmp::Ordering::Less,
                (SEG_NUM, SEG_STR) => std::cmp::Ordering::Greater,
                _ => std::cmp::Ordering::Equal,
            };
            if ord != std::cmp::Ordering::Equal { return ord; }
        }
        ca.len().cmp(&cb.len())
    }

    fn hash_into(&self, canon: u32, hasher: &mut blake3::Hasher) {
        let chain = self.collect_chain(canon);
        hasher.update(&(chain.len() as u64).to_le_bytes());
        for id in chain {
            let e = self.entries[id as usize];
            if e.seg_kind == SEG_STR {
                let s = self.seg_str(e);
                hasher.update(&[1u8]);
                hasher.update(&(s.len() as u64).to_le_bytes());
                hasher.update(s.as_bytes());
            } else {
                hasher.update(&[2u8]);
                hasher.update(&e.num_val.to_le_bytes());
            }
        }
    }

    fn display_lossy(&self, canon: u32) -> String {
        let mut out = String::new();
        for (i, id) in self.collect_chain(canon).into_iter().enumerate() {
            if i > 0 { out.push('.'); }
            let e = self.entries[id as usize];
            if e.seg_kind == SEG_STR { out.push_str(self.seg_str(e)); } else { out.push('#'); out.push_str(&e.num_val.to_string()); }
        }
        out
    }
}

#[derive(Clone, Copy, Debug)]
struct CompactLevel { digest: [u8; 32], nat_val: u32 }

#[derive(Clone)]
struct LevelTable { dense: Vec<CompactLevel>, sparse: BTreeMap<u64, CompactLevel> }

impl LevelTable {
    fn new() -> Self {
        let mut h = blake3::Hasher::new();
        h.update(b"noble-pcc-optb-level/v1\0zero");
        Self { dense: vec![CompactLevel { digest: *h.finalize().as_bytes(), nat_val: 0 }], sparse: BTreeMap::new() }
    }

    fn get(&self, id: u64) -> Option<CompactLevel> {
        usize::try_from(id).ok().and_then(|i| self.dense.get(i).copied()).or_else(|| self.sparse.get(&id).copied())
    }

    fn insert(&mut self, id: u64, lvl: CompactLevel, line_no: usize) -> Result<(), ReleaseDenial> {
        if self.get(id).is_some() {
            return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("duplicate universe level index `il`: {id} at line {line_no}")));
        }
        if id == self.dense.len() as u64 && self.sparse.is_empty() { self.dense.push(lvl); } else { self.sparse.insert(id, lvl); }
        Ok(())
    }
}

const EXPR_TAG_BVAR: u8 = 1;
const EXPR_TAG_SORT: u8 = 2;
const EXPR_TAG_CONST: u8 = 3;
const EXPR_TAG_APP: u8 = 4;
const EXPR_TAG_LAM: u8 = 5;
const EXPR_TAG_FORALL: u8 = 6;
const EXPR_TAG_LET: u8 = 7;
const EXPR_TAG_PROJ: u8 = 8;
const EXPR_TAG_NAT: u8 = 9;
const EXPR_TAG_STR: u8 = 10;
const EXPR_TAG_MDATA: u8 = 11;
const EXPR_SLAB_REC_BYTES: usize = 64;

#[derive(Clone, Copy, Debug)]
struct CompactExpr { tag: u8, f0: u64, f1: u64, f2: u64 }
#[derive(Clone, Copy, Debug)]
struct ExprRecord { digest: [u8; 32], node: CompactExpr }
#[derive(Clone, Copy)]
struct ExprCacheSlot { id: u64, rec: ExprRecord }

impl ExprCacheSlot {
    const EMPTY: Self = Self { id: u64::MAX, rec: ExprRecord { digest: [0u8; 32], node: CompactExpr { tag: 0, f0: 0, f1: 0, f2: 0 } } };
}

struct ExprSlabBase {
    _dir: EphemeralPrivateDir,
    slab_file: fs::File,
    aux_file: fs::File,
    total_slots: u64,
    aux_len: u64,
    dense_base: Option<u64>,
    dense_count: u64,
    sparse_slots: BTreeMap<u64, u64>,
}

impl ExprSlabBase {
    fn slot_of(&self, id: u64) -> Option<u64> {
        if let Some(base) = self.dense_base {
            if id >= base && id.saturating_sub(base) < self.dense_count { return Some(id.saturating_sub(base)); }
        }
        self.sparse_slots.get(&id).copied()
    }
}

struct ExprSlab {
    base: Option<Arc<ExprSlabBase>>,
    _dir: Option<EphemeralPrivateDir>,
    slab_file: Option<fs::File>,
    aux_file: Option<fs::File>,
    slab_buf: Vec<u8>,
    slab_flushed: u64,
    aux_buf: Vec<u8>,
    aux_flushed: u64,
    dense_base: Option<u64>,
    dense_count: u64,
    sparse_slots: BTreeMap<u64, u64>,
    total_slots: u64,
    cache: std::cell::RefCell<Vec<ExprCacheSlot>>,
}

impl ExprSlab {
    fn open_slab_pair() -> Result<(EphemeralPrivateDir, fs::File, fs::File), ReleaseDenial> {
        let dir = EphemeralPrivateDir::create("expr-slab")?;
        let open_rw = |name: &str| -> Result<fs::File, ReleaseDenial> {
            let p = dir.path().join(name);
            let f = fs::OpenOptions::new().read(true).write(true).create_new(true).open(&p)
                .map_err(|e| setup_err(format!("failed creating expr slab `{name}`: {e}")))?;
            set_mode_optb(&p, 0o600)?;
            Ok(f)
        };
        let (sf, af) = (open_rw("expr.slab")?, open_rw("expr.aux")?);
        Ok((dir, sf, af))
    }

    fn new() -> Result<Self, ReleaseDenial> {
        let (dir, slab_file, aux_file) = Self::open_slab_pair()?;
        Ok(Self {
            base: None, _dir: Some(dir), slab_file: Some(slab_file), aux_file: Some(aux_file),
            slab_buf: Vec::with_capacity(64 * 1024), slab_flushed: 0,
            aux_buf: Vec::with_capacity(64 * 1024), aux_flushed: 0,
            dense_base: None, dense_count: 0, sparse_slots: BTreeMap::new(), total_slots: 0,
            cache: std::cell::RefCell::new(vec![ExprCacheSlot::EMPTY; 1024]),
        })
    }

    fn from_shared_base(base: Arc<ExprSlabBase>) -> Self {
        let total_slots = base.total_slots;
        Self {
            base: Some(base), _dir: None, slab_file: None, aux_file: None,
            slab_buf: Vec::with_capacity(8 * 1024), slab_flushed: 0,
            aux_buf: Vec::with_capacity(4 * 1024), aux_flushed: 0,
            dense_base: None, dense_count: 0, sparse_slots: BTreeMap::new(), total_slots,
            cache: std::cell::RefCell::new(vec![ExprCacheSlot::EMPTY; 4096]),
        }
    }

    fn into_shared_base(mut self) -> Result<Arc<ExprSlabBase>, ReleaseDenial> {
        self.finalize_writes()?;
        let (Some(dir), Some(slab_file), Some(aux_file)) = (self._dir, self.slab_file, self.aux_file) else {
            return Err(setup_err("cannot freeze delta ExprSlab without backing files".to_string()));
        };
        Ok(Arc::new(ExprSlabBase {
            _dir: dir, slab_file, aux_file, total_slots: self.total_slots, aux_len: self.aux_flushed,
            dense_base: self.dense_base, dense_count: self.dense_count, sparse_slots: self.sparse_slots,
        }))
    }

    fn ensure_files(&mut self) -> Result<(), ReleaseDenial> {
        if self.slab_file.is_none() {
            let (dir, sf, af) = Self::open_slab_pair()?;
            self._dir = Some(dir);
            self.slab_file = Some(sf);
            self.aux_file = Some(af);
        }
        Ok(())
    }

    fn base_slots(&self) -> u64 { self.base.as_ref().map_or(0, |b| b.total_slots) }
    fn base_aux_len(&self) -> u64 { self.base.as_ref().map_or(0, |b| b.aux_len) }

    fn flush_slab(&mut self) -> Result<(), ReleaseDenial> {
        if !self.slab_buf.is_empty() {
            self.ensure_files()?;
            if let Some(ref mut f) = self.slab_file {
                f.write_all(&self.slab_buf).map_err(|e| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("expr slab write failed: {e}")))?;
                self.slab_flushed = self.slab_flushed.saturating_add(self.slab_buf.len() as u64);
                self.slab_buf.clear();
            }
        }
        Ok(())
    }

    fn flush_aux(&mut self) -> Result<(), ReleaseDenial> {
        if !self.aux_buf.is_empty() {
            self.ensure_files()?;
            if let Some(ref mut f) = self.aux_file {
                f.write_all(&self.aux_buf).map_err(|e| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("expr aux write failed: {e}")))?;
                self.aux_flushed = self.aux_flushed.saturating_add(self.aux_buf.len() as u64);
                self.aux_buf.clear();
            }
        }
        Ok(())
    }

    fn finalize_writes(&mut self) -> Result<(), ReleaseDenial> {
        if self.base.is_some() { return Ok(()); }
        self.flush_slab()?;
        self.flush_aux()
    }

    fn append_aux(&mut self, bytes: &[u8]) -> Result<(u64, u64), ReleaseDenial> {
        let off = self.base_aux_len().saturating_add(self.aux_flushed).saturating_add(self.aux_buf.len() as u64);
        let len = bytes.len() as u64;
        if self.aux_buf.len().saturating_add(bytes.len()) >= 64 * 1024 {
            self.flush_aux()?;
            if bytes.len() >= 64 * 1024 {
                self.ensure_files()?;
                if let Some(ref mut f) = self.aux_file {
                    f.write_all(bytes).map_err(|e| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("expr aux write failed: {e}")))?;
                    self.aux_flushed = self.aux_flushed.saturating_add(len);
                    return Ok((off, len));
                }
            }
        }
        self.aux_buf.extend_from_slice(bytes);
        Ok((off, len))
    }

    fn slot_of(&self, id: u64) -> Option<u64> {
        if let Some(ref b) = self.base {
            if let Some(s) = b.slot_of(id) { return Some(s); }
        }
        if let Some(base) = self.dense_base {
            if id >= base && id.saturating_sub(base) < self.dense_count {
                return Some(self.base_slots().saturating_add(id.saturating_sub(base)));
            }
        }
        self.sparse_slots.get(&id).copied()
    }

    fn read_disk_record(&self, slot: u64) -> Result<ExprRecord, ReleaseDenial> {
        let mut raw = [0u8; EXPR_SLAB_REC_BYTES];
        let base_slots = self.base_slots();
        if let Some(ref b) = self.base {
            if slot < base_slots {
                let byte_off = slot.saturating_mul(EXPR_SLAB_REC_BYTES as u64);
                #[cfg(unix)]
                b.slab_file.read_exact_at(&mut raw, byte_off).map_err(|e| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("base expr slab read failed: {e}")))?;
                #[cfg(not(unix))]
                { let _ = byte_off; return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "non-unix expr slab read unsupported")); }
                let mut digest = [0u8; 32];
                digest.copy_from_slice(&raw[0..32]);
                let le = |s: &[u8]| u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]);
                return Ok(ExprRecord { digest, node: CompactExpr { tag: raw[32], f0: le(&raw[40..48]), f1: le(&raw[48..56]), f2: le(&raw[56..64]) } });
            }
        }
        let byte_off = slot.saturating_sub(base_slots).saturating_mul(EXPR_SLAB_REC_BYTES as u64);
        if byte_off >= self.slab_flushed {
            let rel = byte_off.saturating_sub(self.slab_flushed) as usize;
            if rel.saturating_add(EXPR_SLAB_REC_BYTES) > self.slab_buf.len() {
                return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "expr slab buffer out of bounds"));
            }
            raw.copy_from_slice(&self.slab_buf[rel..rel.saturating_add(EXPR_SLAB_REC_BYTES)]);
        } else if let Some(ref f) = self.slab_file {
            #[cfg(unix)]
            f.read_exact_at(&mut raw, byte_off).map_err(|e| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("expr slab read failed: {e}")))?;
            #[cfg(not(unix))]
            { let _ = (f, byte_off); return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "non-unix expr slab read unsupported")); }
        } else {
            return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "expr slab file uninitialized"));
        }
        let mut digest = [0u8; 32];
        digest.copy_from_slice(&raw[0..32]);
        let le = |s: &[u8]| u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]);
        Ok(ExprRecord { digest, node: CompactExpr { tag: raw[32], f0: le(&raw[40..48]), f1: le(&raw[48..56]), f2: le(&raw[56..64]) } })
    }

    fn get(&self, id: u64) -> Result<Option<ExprRecord>, ReleaseDenial> {
        if id == u64::MAX { return Ok(None); }
        {
            let cache = self.cache.borrow();
            let e = cache[(id as usize) & (cache.len()).saturating_sub(1)];
            if e.id == id { return Ok(Some(e.rec)); }
        }
        let Some(slot) = self.slot_of(id) else { return Ok(None); };
        let rec = self.read_disk_record(slot)?;
        let mut cache = self.cache.borrow_mut();
        let mask = (cache.len()).saturating_sub(1);
        cache[(id as usize) & mask] = ExprCacheSlot { id, rec };
        Ok(Some(rec))
    }

    fn insert(&mut self, id: u64, rec: ExprRecord, line_no: usize) -> Result<(), ReleaseDenial> {
        if id == u64::MAX || self.slot_of(id).is_some() {
            return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("duplicate or invalid expression index `ie`: {id} at line {line_no}")));
        }
        let slot = self.total_slots;
        if let Some(base) = self.dense_base {
            if self.sparse_slots.is_empty() && id == base.saturating_add(self.dense_count) { self.dense_count = self.dense_count.saturating_add(1); } else { self.sparse_slots.insert(id, slot); }
        } else {
            self.dense_base = Some(id);
            self.dense_count = 1;
        }
        self.total_slots = self.total_slots.saturating_add(1);
        let mut raw = [0u8; EXPR_SLAB_REC_BYTES];
        raw[0..32].copy_from_slice(&rec.digest);
        raw[32] = rec.node.tag;
        raw[40..48].copy_from_slice(&rec.node.f0.to_le_bytes());
        raw[48..56].copy_from_slice(&rec.node.f1.to_le_bytes());
        raw[56..64].copy_from_slice(&rec.node.f2.to_le_bytes());
        self.slab_buf.extend_from_slice(&raw);
        if self.slab_buf.len() >= 64 * 1024 { self.flush_slab()?; }
        let mut cache = self.cache.borrow_mut();
        let delta_slots = self.total_slots.saturating_sub(self.base_slots()) as usize;
        if delta_slots > cache.len() && cache.len() < EXPR_SLAB_CACHE_MAX_SLOTS {
            *cache = vec![ExprCacheSlot::EMPTY; (cache.len()).saturating_mul(2).min(EXPR_SLAB_CACHE_MAX_SLOTS)];
        }
        let mask = (cache.len()).saturating_sub(1);
        cache[(id as usize) & mask] = ExprCacheSlot { id, rec };
        Ok(())
    }

    fn read_aux_string(&self, off: u64, len: u64) -> Result<String, ReleaseDenial> {
        if len > MAX_OPTB_NDJSON_LINE_BYTES as u64 {
            return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "expr aux string exceeds 16 MiB cap"));
        }
        let mut bytes = vec![0u8; len as usize];
        if len > 0 {
            let base_aux = self.base_aux_len();
            if let Some(ref b) = self.base {
                if off < base_aux {
                    #[cfg(unix)]
                    b.aux_file.read_exact_at(&mut bytes, off).map_err(|e| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("base expr aux read failed: {e}")))?;
                    #[cfg(not(unix))]
                    { let _ = off; return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "non-unix expr aux read unsupported")); }
                    return String::from_utf8(bytes).map_err(|_| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "expr aux string is not valid UTF-8"));
                }
            }
            let rel_off = off.saturating_sub(base_aux);
            if rel_off >= self.aux_flushed {
                let idx = rel_off.saturating_sub(self.aux_flushed) as usize;
                if idx.saturating_add(len as usize) > self.aux_buf.len() {
                    return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "expr aux buffer out of bounds"));
                }
                bytes.copy_from_slice(&self.aux_buf[idx..idx.saturating_add(len as usize)]);
            } else if let Some(ref f) = self.aux_file {
                #[cfg(unix)]
                f.read_exact_at(&mut bytes, rel_off).map_err(|e| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("expr aux read failed: {e}")))?;
                #[cfg(not(unix))]
                { let _ = (f, rel_off); return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "non-unix expr aux read unsupported")); }
            } else {
                return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "expr aux file uninitialized"));
            }
        }
        String::from_utf8(bytes).map_err(|_| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "expr aux string is not valid UTF-8"))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DeclKind { Axiom, Thm, Def, Opaque, Quot, Ind, Ctor, Rec }

impl DeclKind {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Axiom => "axiom", Self::Thm => "thm", Self::Def => "def", Self::Opaque => "opaque",
            Self::Quot => "quot", Self::Ind => "ind", Self::Ctor => "ctor", Self::Rec => "rec",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CompactHints { Opaque, Abbrev, Regular(u32) }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CompactQuotKind { Type, Ctor, Lift, Ind }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CompactRecRule { ctor: u32, nfields: u64, rhs: u64 }

#[derive(Clone, Debug, PartialEq, Eq)]
enum CompactDeclDetail {
    Axiom, Thm, Opaque,
    Def { hints: CompactHints },
    Quot { kind: CompactQuotKind },
    Ind { num_params: u64, num_indices: u64, all: Vec<u32>, ctors: Vec<u32>, is_rec: bool, is_reflexive: bool, num_nested: u64 },
    Ctor { induct: u32, cidx: u64, num_params: u64, num_fields: u64 },
    Rec { all: Vec<u32>, num_params: u64, num_indices: u64, num_motives: u64, num_minors: u64, rules: Vec<CompactRecRule>, k: bool },
}

#[derive(Clone, Debug)]
struct CompactDecl { kind: DeclKind, lp_off: u32, lp_len: u16, type_expr: u64, value_expr: Option<u64>, detail: CompactDeclDetail }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DeclValuePolicy { Absent, Required, RequiredSafeDef }

pub(super) struct FrozenBaseExportDag {
    names: CompactNameArena, levels: LevelTable, exprs: Arc<ExprSlabBase>, level_params_pool: Vec<u32>,
    all_decls: BTreeMap<u32, CompactDecl>, top_level_decl_count: usize, inductive_siblings: BTreeMap<u32, Vec<u32>>,
    axioms: BTreeSet<u32>, format_version: Option<String>, pub(super) line_count: usize,
}

pub(super) struct OptionBExportDag {
    names: CompactNameArena, levels: LevelTable, exprs: ExprSlab, level_params_pool: Vec<u32>,
    all_decls: BTreeMap<u32, CompactDecl>, pub(super) top_level_decl_count: usize,
    inductive_siblings: BTreeMap<u32, Vec<u32>>, axioms: BTreeSet<u32>, format_version: Option<String>,
}

struct ParsedDeclFields {
    name_id: Option<u64>, type_expr: Option<u64>, value_expr: Option<u64>, lp_ids: Option<Vec<u64>>,
    hints: Option<CompactHints>, quot_kind: Option<CompactQuotKind>,
    num_params: u64, num_indices: u64, num_fields: u64, num_motives: u64, num_minors: u64, num_nested: u64, cidx: u64,
    induct_id: Option<u64>, all_ids: Option<Vec<u64>>, ctor_ids: Option<Vec<u64>>,
    is_rec: bool, is_reflexive: bool, k: bool, rules_raw: Vec<(u64, u64, u64)>,
}
struct IndMemberMeta { all: Option<Vec<u64>>, ctors: Option<Vec<u64>>, induct: Option<u64> }

fn finish_compact_decl(
    kind: DeclKind, names: &CompactNameArena, pool: &mut Vec<u32>,
    fields: ParsedDeclFields, val_policy: DeclValuePolicy, line_no: usize,
) -> Result<(u32, CompactDecl), ReleaseDenial> {
    let ParsedDeclFields {
        name_id, type_expr, value_expr, lp_ids, hints, quot_kind,
        num_params, num_indices, num_fields, num_motives, num_minors, num_nested,
        cidx, induct_id, all_ids, ctor_ids, is_rec, is_reflexive, k, rules_raw,
    } = fields;
    let inv = |m: String| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", m);
    let kstr = kind.as_str();
    let nid = name_id.ok_or_else(|| inv(format!("{kstr} missing integer name at line {line_no}")))?;
    let ty = type_expr.ok_or_else(|| inv(format!("{kstr} missing integer type at line {line_no}")))?;
    let val = match val_policy {
        DeclValuePolicy::Absent => None,
        DeclValuePolicy::Required | DeclValuePolicy::RequiredSafeDef => {
            Some(value_expr.ok_or_else(|| inv(format!("{kstr} missing integer value at line {line_no}")))?)
        }
    };
    let lps = lp_ids.ok_or_else(|| inv(format!("{kstr} missing levelParams array at line {line_no}")))?;
    let lp_off = u32::try_from(pool.len()).map_err(|_| inv("level_params_pool overflow".to_string()))?;
    let lp_len = u16::try_from(lps.len()).map_err(|_| inv("levelParams length overflow".to_string()))?;
    for lp_id in lps {
        pool.push(names.get_by_export_id(lp_id).ok_or_else(|| inv(format!("{kstr} references unknown levelParam name id {lp_id} at line {line_no}")))?);
    }
    let nm = names.get_by_export_id(nid).ok_or_else(|| inv(format!("{kstr} references unknown name id {nid} at line {line_no}")))?;
    let resolve_ids = |ids: &[u64], label: &str| -> Result<Vec<u32>, ReleaseDenial> {
        ids.iter().map(|&id| names.get_by_export_id(id).ok_or_else(|| inv(format!("{kstr} references unknown {label} name id {id} at line {line_no}")))).collect()
    };
    let detail = match kind {
        DeclKind::Axiom => CompactDeclDetail::Axiom,
        DeclKind::Thm => CompactDeclDetail::Thm,
        DeclKind::Opaque => CompactDeclDetail::Opaque,
        DeclKind::Def => CompactDeclDetail::Def { hints: hints.unwrap_or(CompactHints::Regular(0)) },
        DeclKind::Quot => CompactDeclDetail::Quot { kind: quot_kind.ok_or_else(|| inv(format!("quot declaration at line {line_no} missing `kind`")))? },
        DeclKind::Ind => CompactDeclDetail::Ind {
            num_params, num_indices, all: resolve_ids(&all_ids.unwrap_or_default(), "all")?,
            ctors: resolve_ids(&ctor_ids.unwrap_or_default(), "ctors")?, is_rec, is_reflexive, num_nested,
        },
        DeclKind::Ctor => CompactDeclDetail::Ctor {
            induct: names.get_by_export_id(induct_id.ok_or_else(|| inv(format!("ctor declaration at line {line_no} missing `induct`")))?)
                .ok_or_else(|| inv(format!("ctor declaration references unknown induct name id at line {line_no}")))?,
            cidx, num_params, num_fields,
        },
        DeclKind::Rec => {
            let mut rules = Vec::with_capacity(rules_raw.len());
            for (ctor_id, nfields, rhs) in rules_raw {
                let ctor = names.get_by_export_id(ctor_id).ok_or_else(|| inv(format!("rec rule references unknown ctor name id {ctor_id} at line {line_no}")))?;
                rules.push(CompactRecRule { ctor, nfields, rhs });
            }
            CompactDeclDetail::Rec { all: resolve_ids(&all_ids.unwrap_or_default(), "all")?, num_params, num_indices, num_motives, num_minors, rules, k }
        }
    };
    Ok((nm, CompactDecl { kind, lp_off, lp_len, type_expr: ty, value_expr: val, detail }))
}

fn parse_compact_hints(c: &mut JsonCursor<'_>, depth: usize) -> Result<CompactHints, ReleaseDenial> {
    c.skip_ws();
    match c.peek() {
        Some(b'"') => match c.parse_string_cow()?.as_ref() {
            "abbrev" => Ok(CompactHints::Abbrev),
            "opaque" => Ok(CompactHints::Opaque),
            other => Err(c.err(&format!("unrecognized def hints `{other}`"))),
        },
        Some(b'{') => {
            let mut regular: Option<u32> = None;
            c.parse_object(depth, |hc, key| match key {
                "regular" => { regular = Some(u32::try_from(hc.parse_u64()?).map_err(|_| hc.err("def hints.regular exceeds u32"))?); Ok(()) }
                other => Err(hc.err(&format!("unknown def hints field `{other}`"))),
            })?;
            Ok(CompactHints::Regular(regular.ok_or_else(|| c.err("def hints object missing `regular`"))?))
        }
        _ => Err(c.err("malformed def `hints` field")),
    }
}

fn parse_decl_record_streaming_with_ind(
    cur: &mut JsonCursor<'_>, kind: DeclKind, names: &CompactNameArena, pool: &mut Vec<u32>,
    val_policy: DeclValuePolicy, depth: usize,
) -> Result<(u32, CompactDecl, IndMemberMeta), ReleaseDenial> {
    let line_no = cur.line_no;
    let (mut is_unsafe, mut safety_ok, mut safety_seen) = (false, false, None::<String>);
    let mut fields = ParsedDeclFields {
        name_id: None, type_expr: None, value_expr: None, lp_ids: None, hints: None, quot_kind: None,
        num_params: 0, num_indices: 0, num_fields: 0, num_motives: 0, num_minors: 0, num_nested: 0, cidx: 0,
        induct_id: None, all_ids: None, ctor_ids: None, is_rec: false, is_reflexive: false, k: false, rules_raw: Vec::new(),
    };
    let mut ind = IndMemberMeta { all: None, ctors: None, induct: None };
    cur.parse_object(depth, |c, key| match key {
        "isUnsafe" => { is_unsafe = c.parse_bool()?; Ok(()) }
        "safety" => { let s = c.parse_string_cow()?; safety_ok = s.as_ref() == "safe"; safety_seen = Some(s.into_owned()); Ok(()) }
        "name" => { fields.name_id = Some(c.parse_u64()?); Ok(()) }
        "type" => { fields.type_expr = Some(c.parse_u64()?); Ok(()) }
        "value" => { fields.value_expr = Some(c.parse_u64()?); Ok(()) }
        "levelParams" => { fields.lp_ids = Some(c.parse_u64_vec(depth.saturating_add(1))?); Ok(()) }
        "hints" => { fields.hints = Some(parse_compact_hints(c, depth.saturating_add(1))?); Ok(()) }
        "kind" => {
            fields.quot_kind = Some(match c.parse_string_cow()?.as_ref() {
                "type" => CompactQuotKind::Type, "ctor" => CompactQuotKind::Ctor,
                "lift" => CompactQuotKind::Lift, "ind" => CompactQuotKind::Ind,
                other => return Err(c.err(&format!("unrecognized quot kind `{other}`"))),
            });
            Ok(())
        }
        "numParams" => { fields.num_params = c.parse_u64()?; Ok(()) }
        "numIndices" => { fields.num_indices = c.parse_u64()?; Ok(()) }
        "numFields" => { fields.num_fields = c.parse_u64()?; Ok(()) }
        "numMotives" => { fields.num_motives = c.parse_u64()?; Ok(()) }
        "numMinors" => { fields.num_minors = c.parse_u64()?; Ok(()) }
        "numNested" => { fields.num_nested = c.parse_u64()?; Ok(()) }
        "cidx" => { fields.cidx = c.parse_u64()?; Ok(()) }
        "induct" => { fields.induct_id = Some(c.parse_u64()?); ind.induct = fields.induct_id; Ok(()) }
        "all" => { let ids = c.parse_u64_vec(depth.saturating_add(1))?; ind.all = Some(ids.clone()); fields.all_ids = Some(ids); Ok(()) }
        "ctors" => { let ids = c.parse_u64_vec(depth.saturating_add(1))?; ind.ctors = Some(ids.clone()); fields.ctor_ids = Some(ids); Ok(()) }
        "isRec" => { fields.is_rec = c.parse_bool()?; Ok(()) }
        "isReflexive" => { fields.is_reflexive = c.parse_bool()?; Ok(()) }
        "k" => { fields.k = c.parse_bool()?; Ok(()) }
        "rules" => {
            let mut rules = Vec::new();
            c.parse_array(depth.saturating_add(1), |rc, _| {
                let (mut ctor, mut nfields, mut rhs) = (None, None, None);
                rc.parse_object(depth.saturating_add(2), |fc, fk| match fk {
                    "ctor" => { ctor = Some(fc.parse_u64()?); Ok(()) }
                    "nfields" => { nfields = Some(fc.parse_u64()?); Ok(()) }
                    "rhs" => { rhs = Some(fc.parse_u64()?); Ok(()) }
                    other => Err(fc.err(&format!("unknown rec rule field `{other}`"))),
                })?;
                rules.push((ctor.ok_or_else(|| rc.err("rec rule missing `ctor`"))?, nfields.ok_or_else(|| rc.err("rec rule missing `nfields`"))?, rhs.ok_or_else(|| rc.err("rec rule missing `rhs`"))?));
                Ok(())
            })?;
            fields.rules_raw = rules;
            Ok(())
        }
        other => Err(c.err(&format!("unknown declaration field `{other}`"))),
    })?;
    if is_unsafe { return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("unsafe `{}` declaration forbidden at line {line_no}", kind.as_str()))); }
    if val_policy == DeclValuePolicy::RequiredSafeDef && !safety_ok { return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("def at line {line_no} has forbidden or missing safety `{safety_seen:?}` (required `safe`)"))); }
    finish_compact_decl(kind, names, pool, fields, val_policy, line_no).map(|(nm, decl)| (nm, decl, ind))
}

#[derive(Clone)]
struct ByteEvalEnv { val_id: u64, val_env: Option<std::rc::Rc<ByteEvalEnv>>, parent: Option<std::rc::Rc<ByteEvalEnv>> }
type ByteEvalTerm = (u64, Option<std::rc::Rc<ByteEvalEnv>>);

pub(super) struct DeclDigestCtx {
    pub(super) visiting: BTreeSet<u32>,
    pub(super) decl_memo: BTreeMap<u32, [u8; 32]>,
    pub(super) authorized: BTreeSet<u32>,
}
impl DeclDigestCtx {
    pub(super) fn new() -> Self { Self { visiting: BTreeSet::new(), decl_memo: BTreeMap::new(), authorized: BTreeSet::new() } }
}

impl OptionBExportDag {
    pub(super) fn decl_count(&self) -> usize { self.all_decls.len() }
    pub(super) fn parse_sealed(sealed: &SealedExportFile) -> Result<Self, ReleaseDenial> { Self::parse_reader(sealed.open_verified()?) }

    pub(super) fn parse_sealed_with_lines(sealed: &SealedExportFile) -> Result<(Self, usize), ReleaseDenial> {
        let mut dag = Self {
            names: CompactNameArena::new(), levels: LevelTable::new(), exprs: ExprSlab::new()?,
            level_params_pool: Vec::new(), all_decls: BTreeMap::new(), top_level_decl_count: 0,
            inductive_siblings: BTreeMap::new(), axioms: BTreeSet::new(), format_version: None,
        };
        let (lines, any_non_empty) = dag.parse_ndjson_lines_into(sealed.open_verified()?, 0)?;
        if !any_non_empty { return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "Option B export NDJSON is empty")); }
        dag.exprs.finalize_writes()?;
        Ok((dag, lines))
    }

    pub(super) fn into_frozen_base(self, line_count: usize) -> Result<FrozenBaseExportDag, ReleaseDenial> {
        let Self { names, levels, exprs, level_params_pool, all_decls, top_level_decl_count, inductive_siblings, axioms, format_version } = self;
        Ok(FrozenBaseExportDag {
            names, levels, exprs: exprs.into_shared_base()?, level_params_pool, all_decls,
            top_level_decl_count, inductive_siblings, axioms, format_version, line_count,
        })
    }

    pub(super) fn fork_from_frozen(base: &FrozenBaseExportDag) -> Self {
        Self {
            names: base.names.clone(), levels: base.levels.clone(), exprs: ExprSlab::from_shared_base(Arc::clone(&base.exprs)),
            level_params_pool: base.level_params_pool.clone(), all_decls: base.all_decls.clone(),
            top_level_decl_count: base.top_level_decl_count, inductive_siblings: base.inductive_siblings.clone(),
            axioms: base.axioms.clone(), format_version: base.format_version.clone(),
        }
    }

    pub(super) fn parse_reader<R: std::io::Read>(reader: R) -> Result<Self, ReleaseDenial> {
        let mut dag = Self {
            names: CompactNameArena::new(), levels: LevelTable::new(), exprs: ExprSlab::new()?,
            level_params_pool: Vec::new(), all_decls: BTreeMap::new(), top_level_decl_count: 0,
            inductive_siblings: BTreeMap::new(), axioms: BTreeSet::new(), format_version: None,
        };
        let (_, any_non_empty) = dag.parse_ndjson_lines_into(reader, 0)?;
        if !any_non_empty { return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "Option B export NDJSON is empty")); }
        dag.exprs.finalize_writes()?;
        Ok(dag)
    }

    pub(super) fn parse_ndjson_lines_into<R: std::io::Read>(&mut self, reader: R, start_line_no: usize) -> Result<(usize, bool), ReleaseDenial> {
        let inv = |msg: String| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", msg);
        let Self {
            names, levels, exprs, level_params_pool, all_decls,
            top_level_decl_count, inductive_siblings, axioms, format_version,
        } = self;
        let (mut buf_reader, mut line_buf, mut line_no, mut any_non_empty) =
            (BufReader::with_capacity(64 * 1024, reader), Vec::with_capacity(4096), start_line_no, false);

        loop {
            line_buf.clear();
            let read_n = (&mut buf_reader).take((MAX_OPTB_NDJSON_LINE_BYTES as u64).saturating_add(1))
                .read_until(b'\n', &mut line_buf)
                .map_err(|e| inv(format!("Option B NDJSON read error at line {}: {e}", line_no.saturating_add(1))))?;
            if read_n == 0 { break; }
            line_no = line_no.saturating_add(1);
            if line_buf.len() > MAX_OPTB_NDJSON_LINE_BYTES {
                return Err(inv(format!("Option B NDJSON line {line_no} exceeded strict {MAX_OPTB_NDJSON_LINE_BYTES}-byte limit")));
            }
            let trimmed = std::str::from_utf8(&line_buf)
                .map_err(|_| inv(format!("Option B NDJSON line {line_no} is not valid UTF-8")))?.trim();
            if trimmed.is_empty() { continue; }
            any_non_empty = true;

            let mut cur = JsonCursor::new(trimmed, line_no);
            let (mut has_meta, mut decl_matched) = (false, false);
            let (mut in_id, mut in_name, mut il_id, mut il_val, mut ie_id, mut ie_rec) = (None, None, None, None, None, None);

            let top_keys = cur.parse_object(0, |c, key| match key {
                "meta" => {
                    has_meta = true;
                    let mut ver: Option<String> = None;
                    c.parse_object(1, |mc, mk| if mk == "format" {
                        mc.parse_object(2, |fc, fk| if fk == "version" { ver = Some(fc.parse_string_cow()?.into_owned()); Ok(()) } else { fc.skip_value(3) })?;
                        Ok(())
                    } else { mc.skip_value(2) })?;
                    *format_version = Some(ver.ok_or_else(|| inv(format!("malformed meta record missing meta.format.version at line {line_no}")))?);
                    Ok(())
                }
                "in" => { in_id = Some(c.parse_u64()?); Ok(()) }
                "str" => {
                    let (mut pre_id, mut tail) = (None, None);
                    c.parse_object(1, |sc, sk| match sk {
                        "pre" => { pre_id = Some(sc.parse_u64()?); Ok(()) }
                        "str" => { tail = Some(sc.parse_string_cow()?.into_owned()); Ok(()) }
                        _ => sc.skip_value(2),
                    })?;
                    let pid = pre_id.ok_or_else(|| inv(format!("name str record missing integer `pre` at line {line_no}")))?;
                    let parent = names.get_by_export_id(pid).ok_or_else(|| inv(format!("name str record references unknown prefix id {pid} at line {line_no}")))?;
                    let ts = tail.ok_or_else(|| inv(format!("name str record missing string `str` field at line {line_no}")))?;
                    if !noble_pcc_elf_core::dag_scc_core::is_valid_delta_str_segment(ts.as_bytes()) {
                        return Err(inv(format!("Option B export contains illegal name segment `{ts}` at line {line_no}")));
                    }
                    in_name = Some(names.intern(parent, SEG_STR, ts.as_bytes(), 0)?);
                    Ok(())
                }
                "num" => {
                    let (mut pre_id, mut num_i) = (None, None);
                    c.parse_object(1, |nc, nk| match nk {
                        "pre" => { pre_id = Some(nc.parse_u64()?); Ok(()) }
                        "i" => { num_i = Some(nc.parse_u64()?); Ok(()) }
                        _ => nc.skip_value(2),
                    })?;
                    let pid = pre_id.ok_or_else(|| inv(format!("name num record missing integer `pre` at line {line_no}")))?;
                    let parent = names.get_by_export_id(pid).ok_or_else(|| inv(format!("name num record references unknown prefix id {pid} at line {line_no}")))?;
                    let n = num_i.ok_or_else(|| inv(format!("name num record missing integer `i` field at line {line_no}")))?;
                    in_name = Some(names.intern(parent, SEG_NUM, &[], n)?);
                    Ok(())
                }
                "il" => { il_id = Some(c.parse_u64()?); Ok(()) }
                "succ" => {
                    let a = c.parse_u64()?;
                    let al = levels.get(a).ok_or_else(|| inv(format!("dangling universe level reference id {a} at line {line_no}")))?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-level/v1\0succ:");
                    h.update(&al.digest);
                    il_val = Some(CompactLevel { digest: *h.finalize().as_bytes(), nat_val: if al.nat_val < u32::MAX.saturating_sub(1) { al.nat_val.saturating_add(1) } else { u32::MAX } });
                    Ok(())
                }
                "max" | "imax" => {
                    let (a, b) = c.parse_u64_pair(1)?;
                    let al = levels.get(a).ok_or_else(|| inv(format!("dangling universe level reference id {a} at line {line_no}")))?;
                    let bl = levels.get(b).ok_or_else(|| inv(format!("dangling universe level reference id {b} at line {line_no}")))?;
                    let mut h = blake3::Hasher::new();
                    h.update(if key == "max" { b"noble-pcc-optb-level/v1\0max:" } else { b"noble-pcc-optb-level/v1\0imax:" });
                    h.update(&al.digest);
                    h.update(&bl.digest);
                    il_val = Some(CompactLevel { digest: *h.finalize().as_bytes(), nat_val: u32::MAX });
                    Ok(())
                }
                "param" => {
                    let p = c.parse_u64()?;
                    let nm = names.get_by_export_id(p).ok_or_else(|| inv(format!("universe level param references unknown name id {p} at line {line_no}")))?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-level/v1\0param:");
                    names.hash_into(nm, &mut h);
                    il_val = Some(CompactLevel { digest: *h.finalize().as_bytes(), nat_val: u32::MAX });
                    Ok(())
                }
                "ie" => { ie_id = Some(c.parse_u64()?); Ok(()) }
                "bvar" => {
                    let v = c.parse_u64()?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0bvar:");
                    h.update(&v.to_le_bytes());
                    ie_rec = Some(ExprRecord { digest: *h.finalize().as_bytes(), node: CompactExpr { tag: EXPR_TAG_BVAR, f0: v, f1: 0, f2: 0 } });
                    Ok(())
                }
                "sort" => {
                    let lid = c.parse_u64()?;
                    let lh = levels.get(lid).ok_or_else(|| inv(format!("dangling universe level reference id {lid} at line {line_no}")))?.digest;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0sort:");
                    h.update(&lh);
                    ie_rec = Some(ExprRecord { digest: *h.finalize().as_bytes(), node: CompactExpr { tag: EXPR_TAG_SORT, f0: lid, f1: 0, f2: 0 } });
                    Ok(())
                }
                "const" => {
                    let (mut nopt, mut uopt) = (None, None);
                    c.parse_object(1, |cc, ck| match ck { "name" => { nopt = Some(cc.parse_u64()?); Ok(()) } "us" => { uopt = Some(cc.parse_u64_vec(2)?); Ok(()) } _ => cc.skip_value(2) })?;
                    let (nid, us) = (nopt.ok_or_else(|| inv(format!("malformed `ie.const` at line {line_no}")))?, uopt.ok_or_else(|| inv(format!("malformed `ie.const` at line {line_no}")))?);
                    let nm = names.get_by_export_id(nid).ok_or_else(|| inv(format!("const references unknown name id {nid} at line {line_no}")))?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0const:");
                    names.hash_into(nm, &mut h);
                    h.update(&(us.len() as u64).to_le_bytes());
                    for u in us { h.update(&levels.get(u).ok_or_else(|| inv(format!("dangling universe level reference id {u} at line {line_no}")))?.digest); }
                    ie_rec = Some(ExprRecord { digest: *h.finalize().as_bytes(), node: CompactExpr { tag: EXPR_TAG_CONST, f0: nm as u64, f1: 0, f2: 0 } });
                    Ok(())
                }
                "app" | "lam" | "forallE" => {
                    let (mut a, mut b) = (None, None);
                    let (k0, k1, dom, tag) = match key {
                        "app" => ("fn", "arg", b"noble-pcc-optb-expr/v2\0app:" as &[u8], EXPR_TAG_APP),
                        "lam" => ("type", "body", b"noble-pcc-optb-expr/v2\0lam:" as &[u8], EXPR_TAG_LAM),
                        _ => ("type", "body", b"noble-pcc-optb-expr/v2\0forall:" as &[u8], EXPR_TAG_FORALL),
                    };
                    c.parse_object(1, |xc, xk| if xk == k0 { a = Some(xc.parse_u64()?); Ok(()) } else if xk == k1 { b = Some(xc.parse_u64()?); Ok(()) } else { xc.skip_value(2) })?;
                    let (Some(x), Some(y)) = (a, b) else { return Err(inv(format!("malformed `ie.{key}` at line {line_no}"))); };
                    let xh = exprs.get(x)?.ok_or_else(|| inv(format!("dangling expression reference id {x} at line {line_no}")))?.digest;
                    let yh = exprs.get(y)?.ok_or_else(|| inv(format!("dangling expression reference id {y} at line {line_no}")))?.digest;
                    let mut h = blake3::Hasher::new();
                    h.update(dom);
                    h.update(&xh);
                    h.update(&yh);
                    ie_rec = Some(ExprRecord { digest: *h.finalize().as_bytes(), node: CompactExpr { tag, f0: x, f1: y, f2: 0 } });
                    Ok(())
                }
                "letE" => {
                    let (mut ty, mut val, mut body) = (None, None, None);
                    c.parse_object(1, |lc, lk| match lk { "type" => { ty = Some(lc.parse_u64()?); Ok(()) } "value" => { val = Some(lc.parse_u64()?); Ok(()) } "body" => { body = Some(lc.parse_u64()?); Ok(()) } _ => lc.skip_value(2) })?;
                    let (Some(t), Some(v), Some(b)) = (ty, val, body) else { return Err(inv(format!("malformed `ie.letE` at line {line_no}"))); };
                    let th = exprs.get(t)?.ok_or_else(|| inv(format!("dangling expression reference id {t} at line {line_no}")))?.digest;
                    let vh = exprs.get(v)?.ok_or_else(|| inv(format!("dangling expression reference id {v} at line {line_no}")))?.digest;
                    let bh = exprs.get(b)?.ok_or_else(|| inv(format!("dangling expression reference id {b} at line {line_no}")))?.digest;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0let:");
                    h.update(&th);
                    h.update(&vh);
                    h.update(&bh);
                    ie_rec = Some(ExprRecord { digest: *h.finalize().as_bytes(), node: CompactExpr { tag: EXPR_TAG_LET, f0: t, f1: v, f2: b } });
                    Ok(())
                }
                "proj" => {
                    let (mut tno, mut ixo, mut sio) = (None, None, None);
                    c.parse_object(1, |pc, pk| match pk { "typeName" => { tno = Some(pc.parse_u64()?); Ok(()) } "idx" => { ixo = Some(pc.parse_u64()?); Ok(()) } "struct" => { sio = Some(pc.parse_u64()?); Ok(()) } _ => pc.skip_value(2) })?;
                    let (Some(tn_id), Some(pidx), Some(sid)) = (tno, ixo, sio) else { return Err(inv(format!("malformed `ie.proj` at line {line_no}"))); };
                    let tn = names.get_by_export_id(tn_id).ok_or_else(|| inv(format!("proj references unknown typeName id {tn_id} at line {line_no}")))?;
                    let sh = exprs.get(sid)?.ok_or_else(|| inv(format!("dangling expression reference id {sid} at line {line_no}")))?.digest;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0proj:");
                    names.hash_into(tn, &mut h);
                    h.update(&pidx.to_le_bytes());
                    h.update(&sh);
                    ie_rec = Some(ExprRecord { digest: *h.finalize().as_bytes(), node: CompactExpr { tag: EXPR_TAG_PROJ, f0: tn as u64, f1: pidx, f2: sid } });
                    Ok(())
                }
                "natVal" | "strVal" => {
                    let s = c.parse_string_cow()?;
                    let mut h = blake3::Hasher::new();
                    h.update(if key == "natVal" { b"noble-pcc-optb-expr/v2\0nat:" } else { b"noble-pcc-optb-expr/v2\0str:" });
                    h.update(&(s.len() as u64).to_le_bytes());
                    h.update(s.as_bytes());
                    let (off, len) = exprs.append_aux(s.as_bytes())?;
                    ie_rec = Some(ExprRecord { digest: *h.finalize().as_bytes(), node: CompactExpr { tag: if key == "natVal" { EXPR_TAG_NAT } else { EXPR_TAG_STR }, f0: off, f1: len, f2: 0 } });
                    Ok(())
                }
                "mdata" => {
                    let mut inner = None;
                    c.parse_object(1, |mc, mk| if mk == "expr" { inner = Some(mc.parse_u64()?); Ok(()) } else { mc.skip_value(2) })?;
                    let eid = inner.ok_or_else(|| inv(format!("malformed `ie.mdata` at line {line_no}")))?;
                    let eh = exprs.get(eid)?.ok_or_else(|| inv(format!("dangling expression reference id {eid} at line {line_no}")))?.digest;
                    ie_rec = Some(ExprRecord { digest: eh, node: CompactExpr { tag: EXPR_TAG_MDATA, f0: eid, f1: 0, f2: 0 } });
                    Ok(())
                }
                "inductive" => {
                    use noble_pcc_elf_core::dag_scc_core::{validate_ind_block_membership, IndBlockMemberDesc, IndBlockMemberKind};
                    decl_matched = true;
                    let (mut is_block, mut is_unsafe) = (false, false);
                    let (mut block_types, mut block_members, mut all_pool, mut member_descs) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
                    let (mut parent_ctors, mut pending_ctors) = (BTreeMap::<u32, Vec<u32>>::new(), Vec::<(u32, u32)>::new());
                    let (mut single_name, mut single_ty, mut single_lps) = (None, None, None);
                    c.parse_object(1, |ic, ik| match ik {
                        "types" | "ctors" | "recs" => {
                            is_block = true;
                            let dkind = match ik { "types" => DeclKind::Ind, "ctors" => DeclKind::Ctor, _ => DeclKind::Rec };
                            ic.parse_array(2, |ac, _| {
                                let (nm, decl, meta) = parse_decl_record_streaming_with_ind(ac, dkind, names, level_params_pool, DeclValuePolicy::Absent, 3)?;
                                if all_decls.insert(nm, decl).is_some() { return Err(inv(format!("duplicate declaration `{}` in Option B export NDJSON", names.display_lossy(nm)))); }
                                block_members.push(nm);
                                let res_ids = |ids: Option<Vec<u64>>, f: &str| -> Result<Vec<u32>, ReleaseDenial> {
                                    ids.ok_or_else(|| inv(format!("inductive member `{}` missing `{f}` at line {line_no}", names.display_lossy(nm))))?
                                        .into_iter().map(|id| names.get_by_export_id(id).ok_or_else(|| inv(format!("unknown name id {id} at line {line_no}")))).collect()
                                };
                                match dkind {
                                    DeclKind::Ind => {
                                        block_types.push(nm);
                                        let all_ids = res_ids(meta.all, "all")?;
                                        parent_ctors.insert(nm, res_ids(meta.ctors, "ctors")?);
                                        let all_start = all_pool.len();
                                        all_pool.extend_from_slice(&all_ids);
                                        member_descs.push(IndBlockMemberDesc { kind: IndBlockMemberKind::Ind, name: nm, induct: nm, all_start, all_len: all_ids.len(), listed_in_parent_ctors: false });
                                    }
                                    DeclKind::Ctor => {
                                        let ind_id = meta.induct.and_then(|id| names.get_by_export_id(id)).ok_or_else(|| inv(format!("ctor `{}` missing valid `induct` at line {line_no}", names.display_lossy(nm))))?;
                                        pending_ctors.push((nm, ind_id));
                                    }
                                    _ => {
                                        let all_ids = res_ids(meta.all, "all")?;
                                        let all_start = all_pool.len();
                                        all_pool.extend_from_slice(&all_ids);
                                        member_descs.push(IndBlockMemberDesc { kind: IndBlockMemberKind::Rec, name: nm, induct: 0, all_start, all_len: all_ids.len(), listed_in_parent_ctors: false });
                                    }
                                }
                                Ok(())
                            })?;
                            Ok(())
                        }
                        "isUnsafe" => { is_unsafe = ic.parse_bool()?; Ok(()) }
                        "name" => { single_name = Some(ic.parse_u64()?); Ok(()) }
                        "type" => { single_ty = Some(ic.parse_u64()?); Ok(()) }
                        "levelParams" => { single_lps = Some(ic.parse_u64_vec(2)?); Ok(()) }
                        other => Err(ic.err(&format!("unknown inductive field `{other}`"))),
                    })?;
                    if is_unsafe { return Err(inv(format!("unsafe `ind` declaration forbidden at line {line_no}"))); }
                    if is_block {
                        for (cnm, ind_id) in pending_ctors { member_descs.push(IndBlockMemberDesc { kind: IndBlockMemberKind::Ctor, name: cnm, induct: ind_id, all_start: 0, all_len: 0, listed_in_parent_ctors: parent_ctors.get(&ind_id).is_some_and(|cs| cs.contains(&cnm)) }); }
                        validate_ind_block_membership(&block_types, &member_descs, &all_pool).map_err(|err| inv(format!("inductive block membership check failed ({err:?}) at line {line_no}")))?;
                        *top_level_decl_count = (*top_level_decl_count).saturating_add(1);
                        for ty_name in block_types { inductive_siblings.insert(ty_name, block_members.clone()); }
                    } else {
                        let (nm, decl) = finish_compact_decl(
                            DeclKind::Ind,
                            names,
                            level_params_pool,
                            ParsedDeclFields {
                                name_id: single_name,
                                type_expr: single_ty,
                                value_expr: None,
                                lp_ids: single_lps,
                                hints: None,
                                quot_kind: None,
                                num_params: 0,
                                num_indices: 0,
                                num_fields: 0,
                                num_motives: 0,
                                num_minors: 0,
                                num_nested: 0,
                                cidx: 0,
                                induct_id: None,
                                all_ids: None,
                                ctor_ids: None,
                                is_rec: false,
                                is_reflexive: false,
                                k: false,
                                rules_raw: Vec::new(),
                            },
                            DeclValuePolicy::Absent,
                            line_no,
                        )?;
                        if all_decls.insert(nm, decl).is_some() { return Err(inv(format!("duplicate declaration `{}` in Option B export NDJSON", names.display_lossy(nm)))); }
                        *top_level_decl_count = (*top_level_decl_count).saturating_add(1);
                    }
                    Ok(())
                }
                "axiom" | "thm" | "def" | "opaque" | "quot" | "ctor" | "rec" => {
                    decl_matched = true;
                    let (dkind, val_policy) = match key {
                        "axiom" => (DeclKind::Axiom, DeclValuePolicy::Absent),
                        "thm" => (DeclKind::Thm, DeclValuePolicy::Required),
                        "def" => (DeclKind::Def, DeclValuePolicy::RequiredSafeDef),
                        "opaque" => (DeclKind::Opaque, DeclValuePolicy::Required),
                        "quot" => (DeclKind::Quot, DeclValuePolicy::Absent),
                        "ctor" => (DeclKind::Ctor, DeclValuePolicy::Absent),
                        _ => (DeclKind::Rec, DeclValuePolicy::Absent),
                    };
                    let (nm, decl, _) = parse_decl_record_streaming_with_ind(c, dkind, names, level_params_pool, val_policy, 1)?;
                    if dkind == DeclKind::Axiom { axioms.insert(nm); }
                    if all_decls.insert(nm, decl).is_some() {
                        return Err(inv(format!("duplicate declaration `{}` in Option B export NDJSON", names.display_lossy(nm))));
                    }
                    *top_level_decl_count = (*top_level_decl_count).saturating_add(1);
                    Ok(())
                }
                _ => Err(inv(format!("unrecognized Option B export NDJSON key `{key}` at line {line_no}"))),
            })?;
            cur.expect_eof()?;

            if has_meta {
                if top_keys != 1 { return Err(inv(format!("meta record at line {line_no} has unexpected extra keys"))); }
            } else if let Some(idx) = in_id {
                if top_keys != 2 { return Err(inv(format!("`in` record at line {line_no} must have exactly 2 top-level keys"))); }
                names.bind_export_id(idx, in_name.ok_or_else(|| inv(format!("malformed `in` record at line {line_no}")))?, line_no)?;
            } else if let Some(idx) = il_id {
                if top_keys != 2 { return Err(inv(format!("`il` record at line {line_no} must have exactly 2 top-level keys"))); }
                levels.insert(idx, il_val.ok_or_else(|| inv(format!("malformed `il` universe level record at line {line_no}")))?, line_no)?;
            } else if let Some(idx) = ie_id {
                if top_keys != 2 { return Err(inv(format!("`ie` record at line {line_no} must have exactly 2 top-level keys"))); }
                exprs.insert(idx, ie_rec.ok_or_else(|| inv(format!("unrecognized or malformed `ie` expression record at line {line_no}")))?, line_no)?;
            } else if decl_matched {
                if top_keys != 1 { return Err(inv(format!("declaration record at line {line_no} must have exactly 1 top-level key"))); }
            } else {
                return Err(inv(format!("unrecognized Option B export NDJSON record at line {line_no}")));
            }
        }

        Ok((line_no, any_non_empty))
    }

    fn decl_level_params(&self, decl: &CompactDecl) -> &[u32] {
        &self.level_params_pool[decl.lp_off as usize..(decl.lp_off as usize).saturating_add(decl.lp_len as usize)]
    }
    fn get_def(&self, name: u32) -> Option<&CompactDecl> { self.all_decls.get(&name).filter(|d| d.kind == DeclKind::Def) }
    fn get_thm(&self, name: u32) -> Option<&CompactDecl> { self.all_decls.get(&name).filter(|d| d.kind == DeclKind::Thm) }

    fn name_id_u32(v: u64) -> Result<u32, ReleaseDenial> {
        u32::try_from(v).map_err(|_| {
            ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("expression name id {v} exceeds u32"))
        })
    }

    fn strip_mdata(&self, mut id: u64) -> Result<u64, ReleaseDenial> {
        for _ in 0..64 {
            match self.exprs.get(id)? { Some(rec) if rec.node.tag == EXPR_TAG_MDATA => id = rec.node.f0, Some(_) | None => break }
        }
        Ok(id)
    }

    fn level_matches_nat(&self, id: u64, expected: u64) -> bool {
        self.levels.get(id).is_some_and(|l| l.nat_val != u32::MAX && l.nat_val as u64 == expected)
    }

    fn expr_merkle_digest(&self, root_id: u64) -> Result<[u8; 32], ReleaseDenial> {
        Ok(self.exprs.get(root_id)?.ok_or_else(|| ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("dangling expression reference id {root_id}")))?.digest)
    }

    fn collect_expr_deps(
        &self,
        root_id: u64,
        deps: &mut BTreeSet<u32>,
    ) -> Result<(), ReleaseDenial> {
        let mut stack: Vec<u64> = vec![root_id];
        let mut visited: BTreeSet<u64> = BTreeSet::new();
        while let Some(raw_id) = stack.pop() {
            let id = self.strip_mdata(raw_id)?;
            if !visited.insert(id) {
                continue;
            }
            let node = self.exprs.get(id)?.ok_or_else(|| {
                ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("dangling expression reference id {id}"))
            })?.node;
            match node.tag {
                EXPR_TAG_CONST => { deps.insert(Self::name_id_u32(node.f0)?); }
                EXPR_TAG_APP | EXPR_TAG_LAM | EXPR_TAG_FORALL => {
                    stack.push(node.f0);
                    stack.push(node.f1);
                }
                EXPR_TAG_LET => {
                    stack.push(node.f0);
                    stack.push(node.f1);
                    stack.push(node.f2);
                }
                EXPR_TAG_PROJ => {
                    deps.insert(Self::name_id_u32(node.f0)?);
                    stack.push(node.f2);
                }
                EXPR_TAG_MDATA => stack.push(node.f0),
                _ => {}
            }
        }
        Ok(())
    }

    fn hash_compact_detail_into(
        &self, detail: &CompactDeclDetail, hasher: &mut blake3::Hasher, deps: &mut BTreeSet<u32>,
    ) -> Result<(), ReleaseDenial> {
        let hash_names = |ids: &[u32], h: &mut blake3::Hasher| {
            h.update(&(ids.len() as u64).to_le_bytes());
            for &id in ids { self.names.hash_into(id, h); }
        };
        match detail {
            CompactDeclDetail::Axiom | CompactDeclDetail::Thm | CompactDeclDetail::Opaque => { hasher.update(b"detail:none\0"); }
            CompactDeclDetail::Def { hints } => {
                hasher.update(b"detail:def\0");
                match hints {
                    CompactHints::Opaque => { hasher.update(b"opaque\0"); }
                    CompactHints::Abbrev => { hasher.update(b"abbrev\0"); }
                    CompactHints::Regular(h) => { hasher.update(b"regular\0"); hasher.update(&h.to_le_bytes()); }
                }
            }
            CompactDeclDetail::Quot { kind } => {
                hasher.update(b"detail:quot\0");
                hasher.update(match kind { CompactQuotKind::Type => b"type\0", CompactQuotKind::Ctor => b"ctor\0", CompactQuotKind::Lift => b"lift\0", CompactQuotKind::Ind => b"ind\0" });
            }
            CompactDeclDetail::Ind { num_params, num_indices, all, ctors, is_rec, is_reflexive, num_nested } => {
                hasher.update(b"detail:ind\0");
                hasher.update(&num_params.to_le_bytes()); hasher.update(&num_indices.to_le_bytes());
                hasher.update(&[u8::from(*is_rec), u8::from(*is_reflexive)]); hasher.update(&num_nested.to_le_bytes());
                hash_names(all, hasher); hash_names(ctors, hasher);
            }
            CompactDeclDetail::Ctor { induct, cidx, num_params, num_fields } => {
                hasher.update(b"detail:ctor\0");
                self.names.hash_into(*induct, hasher);
                hasher.update(&cidx.to_le_bytes()); hasher.update(&num_params.to_le_bytes()); hasher.update(&num_fields.to_le_bytes());
            }
            CompactDeclDetail::Rec { all, num_params, num_indices, num_motives, num_minors, rules, k } => {
                hasher.update(b"detail:rec\0");
                hasher.update(&num_params.to_le_bytes()); hasher.update(&num_indices.to_le_bytes());
                hasher.update(&num_motives.to_le_bytes()); hasher.update(&num_minors.to_le_bytes());
                hasher.update(&[u8::from(*k)]); hash_names(all, hasher);
                hasher.update(&(rules.len() as u64).to_le_bytes());
                for rule in rules {
                    self.names.hash_into(rule.ctor, hasher); hasher.update(&rule.nfields.to_le_bytes());
                    hasher.update(&self.expr_merkle_digest(rule.rhs)?); self.collect_expr_deps(rule.rhs, deps)?;
                }
            }
        }
        Ok(())
    }

    fn compute_transitive_decl_digest(
        &self, name: u32, ctx: &mut DeclDigestCtx, decl_depth: usize,
    ) -> Result<([u8; 32], bool), ReleaseDenial> {
        let visit_state = if ctx.visiting.contains(&name) {
            OptBDagVisitState::Visiting
        } else if ctx.decl_memo.contains_key(&name) {
            OptBDagVisitState::Done
        } else {
            OptBDagVisitState::Unvisited
        };
        match check_optb_dag_visit_step(visit_state, decl_depth, MAX_OPTB_EXPR_DEPTH + 1) {
            Err(OptBStmtCoreError::DagDepthExceeded) => {
                return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "declaration dependency depth limit exceeded while hashing base closure"));
            }
            Err(OptBStmtCoreError::DagCycleDetected) => {
                let mut cyc = blake3::Hasher::new();
                cyc.update(b"noble-pcc-optb-cycle/v1\0");
                self.names.hash_into(name, &mut cyc);
                return Ok((*cyc.finalize().as_bytes(), true));
            }
            Ok(OptBDagVisitAction::UseMemoized) => {
                ctx.authorized.insert(name);
                return Ok((ctx.decl_memo[&name], false));
            }
            Ok(OptBDagVisitAction::EnterAndRecurse) => {}
            Err(other) => {
                return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("unexpected DAG visit guard error: {other:?}")));
            }
        }
        let decl = self.all_decls.get(&name).ok_or_else(|| {
            ReleaseDenial::new("E_OPTB_UNPINNED_BASE_DECL", format!("declaration `{}` absent from Option B export DAG", self.names.display_lossy(name)))
        })?;
        ctx.visiting.insert(name);
        ctx.authorized.insert(name);
        let mut hasher = blake3::Hasher::new();
        hasher.update(OPTB_BASE_DECL_DIGEST_DOMAIN.as_bytes()); hasher.update(&[0u8]);
        hasher.update(decl.kind.as_str().as_bytes()); hasher.update(&[0u8]);
        self.names.hash_into(name, &mut hasher);
        let lps = self.decl_level_params(decl);
        hasher.update(&(lps.len() as u64).to_le_bytes());
        for &lp in lps { self.names.hash_into(lp, &mut hasher); }
        let mut deps = BTreeSet::new();
        hasher.update(&self.expr_merkle_digest(decl.type_expr)?);
        self.collect_expr_deps(decl.type_expr, &mut deps)?;
        match decl.value_expr {
            Some(v) => { hasher.update(&[1u8]); hasher.update(&self.expr_merkle_digest(v)?); self.collect_expr_deps(v, &mut deps)?; }
            None => { hasher.update(&[0u8]); }
        }
        self.hash_compact_detail_into(&decl.detail, &mut hasher, &mut deps)?;
        if let Some(siblings) = self.inductive_siblings.get(&name) {
            for &sib in siblings {
                ctx.authorized.insert(sib);
                if sib == name { continue; }
                if let Some(sdecl) = self.all_decls.get(&sib) {
                    hasher.update(b"ind-sib:"); hasher.update(sdecl.kind.as_str().as_bytes()); hasher.update(&[0u8]);
                    self.names.hash_into(sib, &mut hasher);
                    let slps = self.decl_level_params(sdecl);
                    hasher.update(&(slps.len() as u64).to_le_bytes());
                    for &lp in slps { self.names.hash_into(lp, &mut hasher); }
                    hasher.update(&self.expr_merkle_digest(sdecl.type_expr)?);
                    self.collect_expr_deps(sdecl.type_expr, &mut deps)?;
                    self.hash_compact_detail_into(&sdecl.detail, &mut hasher, &mut deps)?;
                }
            }
            for &sib in siblings { deps.remove(&sib); }
        }
        deps.remove(&name);
        let mut ordered_deps: Vec<u32> = deps.into_iter().collect();
        ordered_deps.sort_by(|&a, &b| self.names.cmp_names(a, b));
        let mut hit_cycle = false;
        hasher.update(&(ordered_deps.len() as u64).to_le_bytes());
        for dep in ordered_deps {
            if self.all_decls.contains_key(&dep) {
                let (dep_digest, dep_cyc) = self.compute_transitive_decl_digest(dep, ctx, decl_depth.saturating_add(1))?;
                hit_cycle |= dep_cyc;
                hasher.update(b"dep:"); self.names.hash_into(dep, &mut hasher); hasher.update(&dep_digest);
            } else {
                hasher.update(b"ext:"); self.names.hash_into(dep, &mut hasher);
            }
        }
        ctx.visiting.remove(&name);
        let digest = *hasher.finalize().as_bytes();
        if !hit_cycle { ctx.decl_memo.insert(name, digest); }
        Ok((digest, hit_cycle))
    }

    fn verify_exact_ast(&self, expr_id: u64, expected: &OptionBExprAst, depth: usize) -> Result<(), ReleaseDenial> {
        let mis = |msg: String| ReleaseDenial::new("E_OPTB_PROPOSITION_MISMATCH", msg);
        if depth > MAX_OPTB_EXPR_DEPTH {
            return Err(mis("expression depth limit exceeded during exact AST verification".to_string()));
        }
        let id = self.strip_mdata(expr_id)?;
        let actual = self.exprs.get(id)?.ok_or_else(|| mis(format!("dangling expression id {id} in theorem type")))?.node;
        match (actual.tag, expected) {
            (EXPR_TAG_BVAR, OptionBExprAst::BVar(e)) if actual.f0 == *e => Ok(()),
            (EXPR_TAG_SORT, OptionBExprAst::Sort(exp_lvl)) if self.level_matches_nat(actual.f0, *exp_lvl) => Ok(()),
            (EXPR_TAG_CONST, OptionBExprAst::Const(exp_name)) => {
                let nm = Self::name_id_u32(actual.f0)?;
                if self.names.matches_dotted_str(nm, exp_name) {
                    Ok(())
                } else {
                    Err(mis(format!("constant mismatch: expected `{exp_name}`, found `{}`", self.names.display_lossy(nm))))
                }
            }
            (EXPR_TAG_APP, OptionBExprAst::App(exp_fn, exp_arg)) => {
                self.verify_exact_ast(actual.f0, exp_fn, depth.saturating_add(1))?;
                self.verify_exact_ast(actual.f1, exp_arg, depth.saturating_add(1))
            }
            (EXPR_TAG_LAM, OptionBExprAst::Lam { ty: exp_ty, body: exp_body })
            | (EXPR_TAG_FORALL, OptionBExprAst::ForallE { ty: exp_ty, body: exp_body }) => {
                self.verify_exact_ast(actual.f0, exp_ty, depth.saturating_add(1))?;
                self.verify_exact_ast(actual.f1, exp_body, depth.saturating_add(1))
            }
            (EXPR_TAG_LET, OptionBExprAst::LetE { ty: exp_ty, val: exp_val, body: exp_body }) => {
                self.verify_exact_ast(actual.f0, exp_ty, depth.saturating_add(1))?;
                self.verify_exact_ast(actual.f1, exp_val, depth.saturating_add(1))?;
                self.verify_exact_ast(actual.f2, exp_body, depth.saturating_add(1))
            }
            (EXPR_TAG_PROJ, OptionBExprAst::Proj { type_name: exp_tn, idx: exp_idx, struct_expr: exp_struct }) => {
                let nm = Self::name_id_u32(actual.f0)?;
                if !self.names.matches_dotted_str(nm, exp_tn) || actual.f1 != *exp_idx {
                    return Err(mis(format!("proj mismatch: expected `{exp_tn}.{exp_idx}`, found `{}.{}`", self.names.display_lossy(nm), actual.f1)));
                }
                self.verify_exact_ast(actual.f2, exp_struct, depth.saturating_add(1))
            }
            (EXPR_TAG_NAT, OptionBExprAst::NatVal(e)) => {
                let s = self.exprs.read_aux_string(actual.f0, actual.f1)?;
                if s == *e { Ok(()) } else { Err(mis(format!("nat mismatch: expected `{e}`, found `{s}`"))) }
            }
            (EXPR_TAG_STR, OptionBExprAst::StrVal(e)) => {
                let s = self.exprs.read_aux_string(actual.f0, actual.f1)?;
                if s == *e { Ok(()) } else { Err(mis(format!("str mismatch: expected `{e}`, found `{s}`"))) }
            }
            _ => Err(mis(format!("structural AST mismatch at depth {depth}: actual `{actual:?}` != expected `{expected:?}`"))),
        }
    }

    fn resolve_lexical(
        &self,
        mut id: u64,
        mut env: Option<std::rc::Rc<ByteEvalEnv>>,
    ) -> Result<(u64, Option<std::rc::Rc<ByteEvalEnv>>), ReleaseDenial> {
        for _ in 0..=MAX_OPTB_EXPR_DEPTH {
            id = self.strip_mdata(id)?;
            let Some(rec) = self.exprs.get(id)? else { return Ok((id, env)); };
            match rec.node.tag {
                EXPR_TAG_BVAR => {
                    let idx = rec.node.f0;
                    let mut steps = usize::try_from(idx).map_err(|_| {
                        ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", "BVar index overflow")
                    })?;
                    let mut cur = env.as_ref();
                    while steps > 0 {
                        cur = cur.and_then(|n| n.parent.as_ref());
                        steps = steps.saturating_sub(1);
                    }
                    let node = cur.ok_or_else(|| {
                        ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", format!("unbound BVar({idx}) while decoding byte list"))
                    })?;
                    id = node.val_id;
                    env = node.val_env.clone();
                }
                EXPR_TAG_LET => {
                    let next_env = std::rc::Rc::new(ByteEvalEnv {
                        val_id: rec.node.f1,
                        val_env: env.clone(),
                        parent: env,
                    });
                    id = rec.node.f2;
                    env = Some(next_env);
                }
                _ => return Ok((id, env)),
            }
        }
        Err(ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", "lexical resolution depth exceeded while decoding byte list"))
    }

    fn collect_app_spine(
        &self,
        mut id: u64,
        mut env: Option<std::rc::Rc<ByteEvalEnv>>,
    ) -> Result<(u64, Vec<ByteEvalTerm>), ReleaseDenial> {
        let mut args = Vec::with_capacity(8);
        for _ in 0..=MAX_OPTB_EXPR_DEPTH {
            (id, env) = self.resolve_lexical(id, env)?;
            if let Some(rec) = self.exprs.get(id)? {
                if rec.node.tag == EXPR_TAG_APP {
                    args.push((rec.node.f1, env.clone()));
                    id = rec.node.f0;
                    continue;
                }
            }
            args.reverse();
            return Ok((id, args));
        }
        Err(ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", "App spine depth exceeded while decoding byte list"))
    }

    fn require_authorized_prelude(
        &self,
        nm: u32,
        authorized_base: &BTreeSet<u32>,
        context: &str,
    ) -> Result<(), ReleaseDenial> {
        if authorized_base.contains(&nm) {
            Ok(())
        } else {
            Err(ReleaseDenial::new(
                "E_OPTB_UNPINNED_BASE_DECL",
                format!("unpinned Lean prelude constant `{}` encountered in {context}", self.names.display_lossy(nm)),
            ))
        }
    }

    fn resolve_zero_arg_const(&self, term: &ByteEvalTerm) -> Result<u32, ReleaseDenial> {
        let (head, args) = self.collect_app_spine(term.0, term.1.clone())?;
        if !args.is_empty() {
            return Err(ReleaseDenial::new(
                "E_OPTB_BINDING_MISMATCH",
                format!("expected zero-arg constant while decoding byte list, got {} args", args.len()),
            ));
        }
        match self.exprs.get(head)? {
            Some(rec) if rec.node.tag == EXPR_TAG_CONST => Self::name_id_u32(rec.node.f0),
            Some(_) | None => Err(ReleaseDenial::new(
                "E_OPTB_BINDING_MISMATCH",
                format!("expected constant expression id {head} while decoding byte list"),
            )),
        }
    }

    fn verify_elem_type_term(&self, term: &ByteEvalTerm, chunked: bool, authorized_base: &BTreeSet<u32>) -> Result<(), ReleaseDenial> {
        if !chunked {
            let nm = self.resolve_zero_arg_const(term)?;
            if !self.names.matches_dotted_str(nm, "UInt8") {
                return Err(ReleaseDenial::new(
                    "E_OPTB_BINDING_MISMATCH",
                    format!("expected byte element type `UInt8`, found `{}`", self.names.display_lossy(nm)),
                ));
            }
            return self.require_authorized_prelude(nm, authorized_base, "byte element type");
        }
        self.verify_list_type_term(term, false, authorized_base)
    }

    fn verify_list_type_term(&self, term: &ByteEvalTerm, chunked: bool, authorized_base: &BTreeSet<u32>) -> Result<(), ReleaseDenial> {
        let (head, args) = self.collect_app_spine(term.0, term.1.clone())?;
        let Some(rec) = self.exprs.get(head)?.filter(|r| r.node.tag == EXPR_TAG_CONST) else {
            return Err(ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", format!("expected `List` type application head id {head}")));
        };
        let nm = Self::name_id_u32(rec.node.f0)?;
        if !self.names.matches_dotted_str(nm, "List") || args.len() != 1 {
            return Err(ReleaseDenial::new(
                "E_OPTB_BINDING_MISMATCH",
                format!("expected `List _` type argument, found `{}` (arity {})", self.names.display_lossy(nm), args.len()),
            ));
        }
        self.require_authorized_prelude(nm, authorized_base, "byte list type")?;
        self.verify_elem_type_term(&args[0], chunked, authorized_base)
    }

    fn decode_exact_nat_lit(&self, term: &ByteEvalTerm, authorized_base: &BTreeSet<u32>) -> Result<String, ReleaseDenial> {
        let (nid, _) = self.resolve_lexical(term.0, term.1.clone())?;
        match self.exprs.get(nid)? {
            Some(rec) if rec.node.tag == EXPR_TAG_NAT => self.exprs.read_aux_string(rec.node.f0, rec.node.f1),
            Some(rec) if rec.node.tag == EXPR_TAG_CONST => {
                let nm = Self::name_id_u32(rec.node.f0)?;
                if self.names.matches_dotted_str(nm, "Nat.zero") {
                    self.require_authorized_prelude(nm, authorized_base, "Nat.zero literal")?;
                    Ok("0".to_string())
                } else {
                    Err(ReleaseDenial::new(
                        "E_OPTB_BINDING_MISMATCH",
                        format!("expected Nat literal, found constant `{}`", self.names.display_lossy(nm)),
                    ))
                }
            }
            Some(_) | None => Err(ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", format!("expected Nat literal at expression id {nid}"))),
        }
    }

    fn verify_bitvec_width_8(&self, term: &ByteEvalTerm, authorized_base: &BTreeSet<u32>) -> Result<(), ReleaseDenial> {
        let (head, args) = self.collect_app_spine(term.0, term.1.clone())?;
        if args.is_empty() {
            if let Some(rec) = self.exprs.get(head)?.filter(|r| r.node.tag == EXPR_TAG_NAT) {
                if self.exprs.read_aux_string(rec.node.f0, rec.node.f1)? == "8" {
                    return Ok(());
                }
            }
            return Err(ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", format!("BitVec.ofNat width must be literal 8 (expr id {head})")));
        }
        if args.len() == 3 {
            if let Some(rec) = self.exprs.get(head)?.filter(|r| r.node.tag == EXPR_TAG_CONST) {
                let nm = Self::name_id_u32(rec.node.f0)?;
                if self.names.matches_dotted_str(nm, "OfNat.ofNat") {
                    self.require_authorized_prelude(nm, authorized_base, "BitVec.ofNat width OfNat.ofNat")?;
                    let ty_nm = self.resolve_zero_arg_const(&args[0])?;
                    if !self.names.matches_dotted_str(ty_nm, "Nat") {
                        return Err(ReleaseDenial::new(
                            "E_OPTB_BINDING_MISMATCH",
                            format!("BitVec.ofNat width OfNat target type must be `Nat`, found `{}`", self.names.display_lossy(ty_nm)),
                        ));
                    }
                    self.require_authorized_prelude(ty_nm, authorized_base, "BitVec.ofNat width Nat")?;
                    let lit = self.decode_exact_nat_lit(&args[1], authorized_base)?;
                    let (ih, ia) = self.collect_app_spine(args[2].0, args[2].1.clone())?;
                    let Some(irec) = self.exprs.get(ih)?.filter(|r| r.node.tag == EXPR_TAG_CONST) else {
                        return Err(ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", "BitVec.ofNat width OfNat instance must be `instOfNatNat 8`"));
                    };
                    let inm = Self::name_id_u32(irec.node.f0)?;
                    if !self.names.matches_dotted_str(inm, "instOfNatNat") || ia.len() != 1 {
                        return Err(ReleaseDenial::new(
                            "E_OPTB_BINDING_MISMATCH",
                            format!("BitVec.ofNat width OfNat instance must be `instOfNatNat 8`, found `{}`", self.names.display_lossy(inm)),
                        ));
                    }
                    self.require_authorized_prelude(inm, authorized_base, "BitVec.ofNat width instOfNatNat")?;
                    if lit == "8" && self.decode_exact_nat_lit(&ia[0], authorized_base)? == "8" {
                        return Ok(());
                    }
                }
            }
        }
        Err(ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", "BitVec.ofNat width argument must be exact 8"))
    }

    fn decode_u8_expr(
        &self,
        expr_id: u64,
        init_env: Option<std::rc::Rc<ByteEvalEnv>>,
        authorized_base: &BTreeSet<u32>,
    ) -> Result<u8, ReleaseDenial> {
        let mut cur = (expr_id, init_env);
        for _ in 0..16 {
            cur = self.resolve_lexical(cur.0, cur.1)?;
            if let Some(rec) = self.exprs.get(cur.0)?.filter(|r| r.node.tag == EXPR_TAG_NAT) {
                let s = self.exprs.read_aux_string(rec.node.f0, rec.node.f1)?;
                return s.parse::<u8>().map_err(|_| {
                    ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", format!("byte literal `{s}` out of u8 range"))
                });
            }
            let (head, args) = self.collect_app_spine(cur.0, cur.1)?;
            let Some(rec) = self.exprs.get(head)?.filter(|r| r.node.tag == EXPR_TAG_CONST) else { break; };
            let nm = Self::name_id_u32(rec.node.f0)?;
            if self.names.matches_dotted_str(nm, "OfNat.ofNat") && args.len() == 3 {
                self.require_authorized_prelude(nm, authorized_base, "OfNat.ofNat")?;
                let ty_nm = self.resolve_zero_arg_const(&args[0])?;
                let expected_inst_name = if self.names.matches_dotted_str(ty_nm, "UInt8") {
                    "UInt8.instOfNat"
                } else if self.names.matches_dotted_str(ty_nm, "Nat") {
                    "instOfNatNat"
                } else {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_BINDING_MISMATCH",
                        format!("unsupported OfNat.ofNat target type `{}` in byte literal (expected `UInt8` or `Nat`)", self.names.display_lossy(ty_nm)),
                    ));
                };
                self.require_authorized_prelude(ty_nm, authorized_base, "OfNat target type")?;
                let lit_str = self.decode_exact_nat_lit(&args[1], authorized_base)?;
                let (inst_head, inst_args) = self.collect_app_spine(args[2].0, args[2].1.clone())?;
                let Some(irec) = self.exprs.get(inst_head)?.filter(|r| r.node.tag == EXPR_TAG_CONST) else {
                    return Err(ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", format!("OfNat.ofNat instance must be `{expected_inst_name} {lit_str}`")));
                };
                let inst_nm = Self::name_id_u32(irec.node.f0)?;
                if !self.names.matches_dotted_str(inst_nm, expected_inst_name) || inst_args.len() != 1 {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_BINDING_MISMATCH",
                        format!("forged or non-canonical OfNat instance `{}` (arity {}); expected `{expected_inst_name}` (arity 1)", self.names.display_lossy(inst_nm), inst_args.len()),
                    ));
                }
                self.require_authorized_prelude(inst_nm, authorized_base, "OfNat instance")?;
                let inst_lit = self.decode_exact_nat_lit(&inst_args[0], authorized_base)?;
                if inst_lit != lit_str {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_BINDING_MISMATCH",
                        format!("OfNat instance literal `{inst_lit}` disagrees with OfNat value literal `{lit_str}`"),
                    ));
                }
                cur = args[1].clone();
                continue;
            }
            if (self.names.matches_dotted_str(nm, "UInt8.ofNat") || self.names.matches_dotted_str(nm, "UInt8.mk")) && args.len() == 1 {
                self.require_authorized_prelude(nm, authorized_base, "UInt8 ctor")?;
                cur = args[0].clone();
                continue;
            }
            if self.names.matches_dotted_str(nm, "BitVec.ofNat") && args.len() == 2 {
                self.require_authorized_prelude(nm, authorized_base, "BitVec.ofNat")?;
                self.verify_bitvec_width_8(&args[0], authorized_base)?;
                cur = args[1].clone();
                continue;
            }
            if self.names.matches_dotted_str(nm, "Nat.zero") && args.is_empty() {
                self.require_authorized_prelude(nm, authorized_base, "Nat.zero")?;
                return Ok(0);
            }
            if args.is_empty() {
                if let Some(def) = self.get_def(nm) {
                    if def.lp_len == 0 {
                        if let Some(v) = def.value_expr {
                            cur = (v, None);
                            continue;
                        }
                    }
                }
            }
            break;
        }
        Err(ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", format!("unable to decode UInt8 literal from expression id {expr_id}")))
    }

    fn decode_bytes_expr(
        &self,
        root_id: u64,
        is_chunked_list: bool,
        authorized_base: &BTreeSet<u32>,
    ) -> Result<Vec<u8>, ReleaseDenial> {
        const MAX_DECODE_STEPS: usize = 4_000_000;
        let mut out: Vec<u8> = Vec::new();
        let mut stack: Vec<(u64, Option<std::rc::Rc<ByteEvalEnv>>, bool)> = vec![(root_id, None, is_chunked_list)];
        let mut steps: usize = 0;

        while let Some((raw_id, raw_env, chunked)) = stack.pop() {
            steps = steps.saturating_add(1);
            if steps > MAX_DECODE_STEPS {
                return Err(ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", "step limit exceeded while decoding exported byte list"));
            }
            let (head, args) = self.collect_app_spine(raw_id, raw_env)?;
            let Some(rec) = self.exprs.get(head)?.filter(|r| r.node.tag == EXPR_TAG_CONST) else {
                return Err(ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", format!("unexpected non-const head id {head} while decoding byte list")));
            };
            let nm = Self::name_id_u32(rec.node.f0)?;
            if self.names.matches_dotted_str(nm, "List.nil") && args.len() == 1 {
                self.require_authorized_prelude(nm, authorized_base, "List.nil")?;
                self.verify_elem_type_term(&args[0], chunked, authorized_base)?;
                continue;
            }
            if self.names.matches_dotted_str(nm, "List.cons") && args.len() == 3 {
                self.require_authorized_prelude(nm, authorized_base, "List.cons")?;
                self.verify_elem_type_term(&args[0], chunked, authorized_base)?;
                stack.push((args[2].0, args[2].1.clone(), chunked));
                if chunked {
                    stack.push((args[1].0, args[1].1.clone(), false));
                } else {
                    if out.len() >= MAX_OPTB_DECODED_ARTIFACT_BYTES {
                        return Err(ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", "decoded byte list exceeds 1 MiB limit"));
                    }
                    out.push(self.decode_u8_expr(args[1].0, args[1].1.clone(), authorized_base)?);
                }
                continue;
            }
            if self.names.matches_dotted_str(nm, "List.flatten") && args.len() == 2 && !chunked {
                self.require_authorized_prelude(nm, authorized_base, "List.flatten")?;
                self.verify_elem_type_term(&args[0], false, authorized_base)?;
                stack.push((args[1].0, args[1].1.clone(), true));
                continue;
            }
            if self.names.matches_dotted_str(nm, "List.append") && args.len() == 3 {
                self.require_authorized_prelude(nm, authorized_base, "List.append")?;
                self.verify_elem_type_term(&args[0], chunked, authorized_base)?;
                stack.push((args[2].0, args[2].1.clone(), chunked));
                stack.push((args[1].0, args[1].1.clone(), chunked));
                continue;
            }
            if self.names.matches_dotted_str(nm, "HAppend.hAppend") && args.len() == 6 {
                self.require_authorized_prelude(nm, authorized_base, "HAppend.hAppend")?;
                self.verify_list_type_term(&args[0], chunked, authorized_base)?;
                self.verify_list_type_term(&args[1], chunked, authorized_base)?;
                self.verify_list_type_term(&args[2], chunked, authorized_base)?;
                let (inst_head, inst_args) = self.collect_app_spine(args[3].0, args[3].1.clone())?;
                let Some(irec) = self.exprs.get(inst_head)?.filter(|r| r.node.tag == EXPR_TAG_CONST) else {
                    return Err(ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", "HAppend.hAppend instance must be `instHAppendOfAppend _ (List.instAppend _)`"));
                };
                let inst_nm = Self::name_id_u32(irec.node.f0)?;
                if !self.names.matches_dotted_str(inst_nm, "instHAppendOfAppend") || inst_args.len() != 2 {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_BINDING_MISMATCH",
                        format!("forged or non-canonical HAppend instance `{}` (arity {}); expected `instHAppendOfAppend` (arity 2)", self.names.display_lossy(inst_nm), inst_args.len()),
                    ));
                }
                self.require_authorized_prelude(inst_nm, authorized_base, "HAppend instHAppendOfAppend")?;
                self.verify_list_type_term(&inst_args[0], chunked, authorized_base)?;
                let (la_head, la_args) = self.collect_app_spine(inst_args[1].0, inst_args[1].1.clone())?;
                let Some(lrec) = self.exprs.get(la_head)?.filter(|r| r.node.tag == EXPR_TAG_CONST) else {
                    return Err(ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", "instHAppendOfAppend Append argument must be `List.instAppend _`"));
                };
                let la_nm = Self::name_id_u32(lrec.node.f0)?;
                if !self.names.matches_dotted_str(la_nm, "List.instAppend") || la_args.len() != 1 {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_BINDING_MISMATCH",
                        format!("forged or non-canonical Append instance `{}` (arity {}); expected `List.instAppend` (arity 1)", self.names.display_lossy(la_nm), la_args.len()),
                    ));
                }
                self.require_authorized_prelude(la_nm, authorized_base, "HAppend List.instAppend")?;
                self.verify_elem_type_term(&la_args[0], chunked, authorized_base)?;
                stack.push((args[5].0, args[5].1.clone(), chunked));
                stack.push((args[4].0, args[4].1.clone(), chunked));
                continue;
            }
            if args.is_empty() {
                if let Some(def) = self.get_def(nm) {
                    if def.lp_len == 0 {
                        if let Some(v) = def.value_expr {
                            stack.push((v, None, chunked));
                            continue;
                        }
                    }
                }
            }
            return Err(ReleaseDenial::new(
                "E_OPTB_BINDING_MISMATCH",
                format!("unsupported constructor `{}` (arity {}) while decoding exported byte list", self.names.display_lossy(nm), args.len()),
            ));
        }
        Ok(out)
    }

    fn collect_nonbase_const_refs(
        &self,
        root_expr_id: u64,
        authorized_base: &BTreeSet<u32>,
    ) -> Result<BTreeSet<u32>, ReleaseDenial> {
        let mut deps = BTreeSet::new();
        self.collect_expr_deps(root_expr_id, &mut deps)?;
        let mut nonbase = BTreeSet::new();
        for dep in deps {
            if authorized_base.contains(&dep) {
                continue;
            }
            if !self.all_decls.contains_key(&dep)
                && OPTB_PROTECTED_PRELUDE_NAMESPACES
                    .iter()
                    .any(|p| self.names.in_protected_namespace(dep, p))
            {
                continue;
            }
            nonbase.insert(dep);
        }
        Ok(nonbase)
    }

    fn verify_bound_string_def(&self, def_name: &str, expected_str: &str) -> Result<(), ReleaseDenial> {
        let mis = |m: String| ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", m);
        let key = self.names.lookup_dotted(def_name).ok_or_else(|| mis(format!("export DAG omits required identity binding def `{def_name}`")))?;
        let def = self.get_def(key).ok_or_else(|| mis(format!("export DAG omits required identity binding def `{def_name}`")))?;
        if def.lp_len != 0 { return Err(mis(format!("identity binding def `{def_name}` has non-empty universe levelParams"))); }
        let val_id = def.value_expr.ok_or_else(|| mis(format!("identity binding def `{def_name}` has no value expression")))?;
        match self.exprs.get(self.strip_mdata(val_id)?)? {
            Some(rec) if rec.node.tag == EXPR_TAG_STR => {
                let actual = self.exprs.read_aux_string(rec.node.f0, rec.node.f1)?;
                if actual == expected_str { Ok(()) } else { Err(mis(format!("identity binding def `{def_name}` value `{actual}` disagrees with expected `{expected_str}`"))) }
            }
            other => Err(mis(format!("identity binding def `{def_name}` value `{other:?}` disagrees with expected `{expected_str}`"))),
        }
    }
}

/// Compute the canonical transitive Merkle structural digest of a named declaration in a raw
/// NDJSON export (useful for pinning trusted base closure declarations).
pub fn compute_pinned_base_decl_digest(raw_ndjson: &[u8], decl_name: &str) -> Result<[u8; 32], ReleaseDenial> {
    let dag = OptionBExportDag::parse_reader(std::io::Cursor::new(raw_ndjson))?;
    let key = dag.names.lookup_dotted(decl_name)
        .ok_or_else(|| ReleaseDenial::new("E_OPTB_UNPINNED_BASE_DECL", format!("declaration `{decl_name}` absent from Option B export DAG")))?;
    let mut ctx = DeclDigestCtx::new();
    Ok(dag.compute_transitive_decl_digest(key, &mut ctx, 0)?.0)
}

fn optb_strip_foralls(mut expr: &OptionBExprAst) -> &OptionBExprAst {
    while let OptionBExprAst::ForallE { ty: _, body } = expr { expr = body; }
    expr
}

fn optb_app_spine(mut expr: &OptionBExprAst) -> (&OptionBExprAst, Vec<&OptionBExprAst>) {
    let mut rev_args = Vec::with_capacity(16);
    while let OptionBExprAst::App(f, a) = expr {
        if rev_args.len() >= MAX_OPTB_EXPR_DEPTH { break; }
        rev_args.push(a.as_ref());
        expr = f.as_ref();
    }
    rev_args.reverse();
    (expr, rev_args)
}

fn optb_ast_has_only_base_consts(expr: &OptionBExprAst, dag: &OptionBExportDag, authorized_base: &BTreeSet<u32>) -> bool {
    let is_base_name = |name: &str| -> bool {
        let Some(key) = dag.names.lookup_dotted(name) else { return false; };
        authorized_base.contains(&key)
            || (!dag.all_decls.contains_key(&key) && OPTB_PROTECTED_PRELUDE_NAMESPACES.iter().any(|p| dag.names.in_protected_namespace(key, p)))
    };
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            OptionBExprAst::Const(name) => if !is_base_name(name) { return false; },
            OptionBExprAst::App(f, a) => { stack.push(f); stack.push(a); }
            OptionBExprAst::Lam { ty, body } | OptionBExprAst::ForallE { ty, body } => { stack.push(ty); stack.push(body); }
            OptionBExprAst::LetE { ty, val, body } => { stack.push(ty); stack.push(val); stack.push(body); }
            OptionBExprAst::Proj { type_name, idx: _, struct_expr } => { if !is_base_name(type_name) { return false; } stack.push(struct_expr); }
            OptionBExprAst::BVar(_) | OptionBExprAst::Sort(_) | OptionBExprAst::NatVal(_) | OptionBExprAst::StrVal(_) => {}
        }
    }
    true
}

fn optb_extract_eq_sides(expr: &OptionBExprAst) -> Option<(&OptionBExprAst, &OptionBExprAst)> {
    let (head, args) = optb_app_spine(optb_strip_foralls(expr));
    (matches!(head, OptionBExprAst::Const(n) if n == "Eq") && args.len() == 3).then(|| (args[1], args[2]))
}

fn optb_ast_mentions_any_const(ast: &OptionBExprAst, targets: &[&str]) -> bool {
    let mut stack = vec![ast];
    while let Some(node) = stack.pop() {
        match node {
            OptionBExprAst::Const(n) => { if targets.contains(&n.as_str()) { return true; } }
            OptionBExprAst::App(f, a) => { stack.push(f); stack.push(a); }
            OptionBExprAst::Lam { ty, body } | OptionBExprAst::ForallE { ty, body } => { stack.push(ty); stack.push(body); }
            OptionBExprAst::LetE { ty, val, body } => { stack.push(ty); stack.push(val); stack.push(body); }
            OptionBExprAst::Proj { type_name: _, idx: _, struct_expr } => { stack.push(struct_expr); }
            OptionBExprAst::BVar(_) | OptionBExprAst::Sort(_) | OptionBExprAst::NatVal(_) | OptionBExprAst::StrVal(_) => {}
        }
    }
    false
}

/// Extract non-base constant IDs genuinely value-bound by a verified [`OptionBExpectedDefValue::CompanionTheoremAst`].
fn extract_companion_value_bound_consts(
    ast: &OptionBExprAst,
    expected_prop: &OptionBExprAst,
    dag: &OptionBExportDag,
    authorized_base: &BTreeSet<u32>,
) -> BTreeSet<u32> {
    let mut bound = BTreeSet::new();
    let mut record = |name: &str| {
        if let Some(key) = dag.names.lookup_dotted(name) { if !authorized_base.contains(&key) { bound.insert(key); } }
    };
    if let Some((lhs, rhs)) = optb_extract_eq_sides(ast) {
        if let OptionBExprAst::Const(c) = lhs { if optb_ast_has_only_base_consts(rhs, dag, authorized_base) { record(c); } }
        else if let OptionBExprAst::Const(c) = rhs { if optb_ast_has_only_base_consts(lhs, dag, authorized_base) { record(c); } }
        return bound;
    }
    if optb_ast_mentions_any_const(expected_prop, &["X86_64StoreWorldSem.swInclusiveStepBound", "X86_64CallLinkSem.LinkedCallee"]) {
        return bound;
    }
    let nil_link = OptionBExprAst::App(
        Box::new(OptionBExprAst::Const("List.nil".to_string())),
        Box::new(OptionBExprAst::Const("X86_64CallLinkSem.LinkEntry".to_string())),
    );
    let (head, args) = optb_app_spine(ast);
    if matches!(head, OptionBExprAst::Const(n) if n == "And") && args.len() == 2 {
        if let (Some((el, er)), Some((sl, sr))) = (optb_extract_eq_sides(args[0]), optb_extract_eq_sides(args[1])) {
            let ((elh, ela), (erh, era)) = (optb_app_spine(el), optb_app_spine(er));
            let ((slh, sla), (srh, sra)) = (optb_app_spine(sl), optb_app_spine(sr));
            let is_eval = matches!(elh, OptionBExprAst::Const(n) if n == "X86_64StoreWorldSem.evalStoreWorldProg")
                && matches!(erh, OptionBExprAst::Const(n) if n == "X86_64StoreWorldSem.evalStoreWorldProg")
                && ela.len() == 7 && era.len() == 7 && ela[1] == &nil_link && ela[1..] == era[1..];
            let is_step = matches!(slh, OptionBExprAst::Const(n) if n == "X86_64StoreWorldSem.swStepBound")
                && matches!(srh, OptionBExprAst::Const(n) if n == "X86_64StoreWorldSem.swStepBound")
                && sla.len() == 3 && sra.len() == 3 && sla[1] == &nil_link && sla[1..] == sra[1..];
            if is_eval && is_step {
                if let (OptionBExprAst::Const(c1), OptionBExprAst::Const(c2)) = (ela[0], sla[0]) {
                    if c1 == c2 && era[0] == sra[0] && optb_ast_has_only_base_consts(era[0], dag, authorized_base) { record(c1); }
                }
            }
        }
    }
    bound
}

/// Pre-verified base-closure DAG state cached inside [`super::delta_export::VerifiedBaseExportCheckpoint`].
pub(super) struct PreverifiedBaseAudit {
    pub(super) closure_blake3: [u8; 32],
    pub(super) base_axioms: BTreeSet<u32>,
    pub(super) base_decls: BTreeSet<u32>,
    pub(super) verified_required: BTreeSet<String>,
    pub(super) verified_allowed: BTreeSet<String>,
    pub(super) decl_memo: BTreeMap<u32, [u8; 32]>,
    pub(super) authorized_base: BTreeSet<u32>,
}

fn verify_dag_axioms_pins_and_namespaces(
    dag: &OptionBExportDag,
    pinned_base: &OptionBPinnedBaseClosure,
    preverified: Option<&PreverifiedBaseAudit>,
    require_all_required_present: bool,
) -> Result<(DeclDigestCtx, BTreeSet<String>, BTreeSet<String>), ReleaseDenial> {
    let OptionBPinnedBaseClosure {
        closure_id: _, ref required_decl_digests, ref allowed_base_decl_digests, ref protected_namespace_prefixes,
    } = *pinned_base;
    let unpinned_err = |msg: String| ReleaseDenial::new("E_OPTB_UNPINNED_BASE_DECL", msg);
    let mut ctx = match preverified {
        Some(pv) => DeclDigestCtx { visiting: BTreeSet::new(), decl_memo: pv.decl_memo.clone(), authorized: pv.authorized_base.clone() },
        None => DeclDigestCtx::new(),
    };
    for &ax in &dag.axioms {
        if preverified.is_some_and(|pv| pv.base_axioms.contains(&ax)) { continue; }
        let ax_name = dag.names.display_lossy(ax);
        let expected_opt = required_decl_digests.get(&ax_name).or_else(|| allowed_base_decl_digests.get(&ax_name));
        let actual_digest = if expected_opt.is_some() { dag.compute_transitive_decl_digest(ax, &mut ctx, 0)?.0 } else { [0u8; 32] };
        let expected_digest = expected_opt.copied().unwrap_or([0u8; 32]);
        if let Err(err) = validate_permitted_axiom_and_pin(ax_name.as_bytes(), expected_opt.is_some(), &actual_digest, &expected_digest) {
            return Err(match err {
                OptBStmtCoreError::ForbiddenAxiom => ReleaseDenial::new("E_OPTB_FORBIDDEN_AXIOM", format!("Option B export declares forbidden axiom `{ax_name}`")),
                OptBStmtCoreError::MissingAxiomPin => unpinned_err(format!("Option B export declares permitted axiom `{ax_name}` without a compiled-in Merkle pin")),
                OptBStmtCoreError::PinnedDigestMismatch
                | OptBStmtCoreError::InvalidIdentifier | OptBStmtCoreError::LinkedCompanionForbidden
                | OptBStmtCoreError::LinkedContractMismatch | OptBStmtCoreError::LinkedCalleeSubstitution
                | OptBStmtCoreError::LinkedStackBudgetExceeded | OptBStmtCoreError::RegAllocLinkedQuarantined
                | OptBStmtCoreError::MissingArtifactByteDef | OptBStmtCoreError::MissingRequiredBaseDecl
                | OptBStmtCoreError::UnpinnedProtectedNamespaceDecl | OptBStmtCoreError::DagEdgeSliceMismatch
                | OptBStmtCoreError::DagRankBufTooShort | OptBStmtCoreError::DagNodeOutOfBounds
                | OptBStmtCoreError::DagCycleDetected | OptBStmtCoreError::DagDepthExceeded
                | OptBStmtCoreError::AxiomSliceMismatch | OptBStmtCoreError::ResidualAssumptionsEmpty
                | OptBStmtCoreError::ResidualAssumptionUnknown => unpinned_err(format!("permitted axiom `{ax_name}` Merkle digest `{}` disagrees with compiled-in Lean 4.35 pin `{}`", encode_hex32(&actual_digest), encode_hex32(&expected_digest))),
            });
        }
    }
    let (mut verified_required, mut verified_allowed) = (BTreeSet::new(), BTreeSet::new());
    for (label, required, map) in [("pinned", true, required_decl_digests), ("allowed", false, allowed_base_decl_digests)] {
        for (name, expected_digest) in map {
            if let Some(pv) = preverified {
                if (required && pv.verified_required.contains(name)) || (!required && pv.verified_allowed.contains(name)) { continue; }
            }
            let key_opt = dag.names.lookup_dotted(name).filter(|k| dag.all_decls.contains_key(k));
            let actual_digest = match key_opt {
                Some(key) => dag.compute_transitive_decl_digest(key, &mut ctx, 0)?.0,
                None => [0u8; 32],
            };
            match validate_pinned_base_decl_digest(required && require_all_required_present, key_opt.is_some(), &actual_digest, expected_digest) {
                Ok(true) => { if required { verified_required.insert(name.clone()); } else { verified_allowed.insert(name.clone()); } }
                Ok(false) => {}
                Err(OptBStmtCoreError::MissingRequiredBaseDecl) => return Err(unpinned_err(format!("required pinned base declaration `{name}` missing from export DAG"))),
                Err(OptBStmtCoreError::PinnedDigestMismatch
                    | OptBStmtCoreError::InvalidIdentifier | OptBStmtCoreError::LinkedCompanionForbidden
                    | OptBStmtCoreError::LinkedContractMismatch | OptBStmtCoreError::LinkedCalleeSubstitution
                    | OptBStmtCoreError::LinkedStackBudgetExceeded | OptBStmtCoreError::RegAllocLinkedQuarantined
                    | OptBStmtCoreError::MissingArtifactByteDef | OptBStmtCoreError::ForbiddenAxiom
                    | OptBStmtCoreError::MissingAxiomPin | OptBStmtCoreError::UnpinnedProtectedNamespaceDecl
                    | OptBStmtCoreError::DagEdgeSliceMismatch | OptBStmtCoreError::DagRankBufTooShort
                    | OptBStmtCoreError::DagNodeOutOfBounds | OptBStmtCoreError::DagCycleDetected
                    | OptBStmtCoreError::DagDepthExceeded | OptBStmtCoreError::AxiomSliceMismatch
                    | OptBStmtCoreError::ResidualAssumptionsEmpty | OptBStmtCoreError::ResidualAssumptionUnknown) => return Err(unpinned_err(format!("{label} base declaration `{name}` Merkle digest `{}` disagrees with compiled-in pin `{}`", encode_hex32(&actual_digest), encode_hex32(expected_digest)))),
            }
        }
    }
    for &decl_name in dag.all_decls.keys() {
        if preverified.is_some_and(|pv| pv.base_decls.contains(&decl_name)) { continue; }
        let in_prot = protected_namespace_prefixes.iter().any(|p| dag.names.in_protected_namespace(decl_name, p));
        if validate_protected_namespace_membership(in_prot, ctx.authorized.contains(&decl_name)).is_err() {
            return Err(unpinned_err(format!("unpinned declaration `{}` injected inside protected base namespace", dag.names.display_lossy(decl_name))));
        }
    }
    Ok((ctx, verified_required, verified_allowed))
}

pub(super) fn preverify_base_dag(
    dag: &OptionBExportDag, pinned_base: &OptionBPinnedBaseClosure,
) -> Result<PreverifiedBaseAudit, ReleaseDenial> {
    let (ctx, verified_required, verified_allowed) = verify_dag_axioms_pins_and_namespaces(dag, pinned_base, None, false)?;
    let DeclDigestCtx { visiting: _, decl_memo, authorized: authorized_base } = ctx;
    Ok(PreverifiedBaseAudit {
        closure_blake3: pinned_base.closure_blake3(), base_axioms: dag.axioms.clone(),
        base_decls: dag.all_decls.keys().copied().collect(), verified_required, verified_allowed, decl_memo, authorized_base,
    })
}

/// A label is not evidence of provenance. Only the sealed builder can supply a consumer statement.
pub(super) enum Statement<'a> {
    External(&'a OptionBTargetBinding, &'a OptionBExprAst),
    Consumer(&'a super::option_b_stmt_builder::ConsumerBuiltObligation),
}

pub(super) fn audit_parsed_dag(
    dag: &OptionBExportDag, sealed: &SealedExportFile, statement: Statement<'_>,
    pinned_base: &OptionBPinnedBaseClosure, preverified: Option<&PreverifiedBaseAudit>,
) -> Result<VerifiedOptionBExport, ReleaseDenial> {
    let (binding, expected_prop, authority, verification_depth) = match statement {
        Statement::External(b, p) => (b, p, OptionBStatementAuthority::LegacyCallerSupplied, VerificationDepth::StatementChecked),
        Statement::Consumer(b) => (b.binding(), b.expected_theorem_ast(), b.authority(), b.depth()),
    };
    let OptionBTargetBinding {
        spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3, ref theorem_name, ref expected_defs,
    } = *binding;
    let has_artifact_byte_binding = expected_defs.iter().any(|d| {
        matches!(d.expected, OptionBExpectedDefValue::ByteListMatchingBlake3 { is_chunked_list: _, expected_blake3, expected_len: _ } if expected_blake3 == artifact_blake3)
    });
    if validate_artifact_byte_binding(has_artifact_byte_binding).is_err() {
        return Err(ReleaseDenial::new("E_OPTB_MISSING_ARTIFACT_BYTE_DEF", "OptionBTargetBinding must include at least one ByteListMatchingBlake3 expected_def matching artifact_blake3"));
    }
    let format_version = dag.format_version.clone().ok_or_else(|| {
        ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "Option B export NDJSON missing meta.format.version")
    })?;
    let unpinned_err = |msg: String| ReleaseDenial::new("E_OPTB_UNPINNED_BASE_DECL", msg);
    let (ctx, _, _) = verify_dag_axioms_pins_and_namespaces(dag, pinned_base, preverified, true)?;
    let ordered_axioms: Vec<String> = RELEASE_PERMITTED_AXIOMS.iter()
        .filter(|a| dag.names.lookup_dotted(a).is_some_and(|id| dag.axioms.contains(&id)))
        .map(|a| (*a).to_string()).collect();
    let DeclDigestCtx { visiting: _, decl_memo: _, authorized: authorized_base } = ctx;

    let thm_key = dag.names.lookup_dotted(theorem_name).ok_or_else(|| {
        ReleaseDenial::new("E_OPTB_THEOREM_MISSING", format!("target theorem `{theorem_name}` missing from Option B export DAG"))
    })?;
    let thm = dag.get_thm(thm_key).ok_or_else(|| {
        ReleaseDenial::new("E_OPTB_THEOREM_MISSING", format!("target theorem `{theorem_name}` missing from Option B export DAG"))
    })?;
    if thm.lp_len != 0 {
        return Err(ReleaseDenial::new("E_OPTB_POLYMORPHIC_THEOREM", format!("target theorem `{theorem_name}` has non-empty universe levelParams")));
    }
    if let Err(err) = dag.verify_exact_ast(thm.type_expr, expected_prop, 0) {
        return Err(match authority {
            OptionBStatementAuthority::ConsumerGenerated => {
                ReleaseDenial::new(E_OPTB_TARGET_THEOREM_AST_MISMATCH, err.message)
            }
            OptionBStatementAuthority::LegacyCallerSupplied => err,
        });
    }
    let target_theorem_ast_blake3 = dag.expr_merkle_digest(thm.type_expr)?;

    let check_prelude_deps = |root_expr_id: u64, label: &str| -> Result<(), ReleaseDenial> {
        let mut visited_decls: BTreeSet<u32> = BTreeSet::new();
        let mut expr_queue: Vec<u64> = vec![root_expr_id];
        while let Some(expr_id) = expr_queue.pop() {
            let mut deps = BTreeSet::new();
            dag.collect_expr_deps(expr_id, &mut deps)?;
            for dep in deps {
                if authorized_base.contains(&dep) || !dag.all_decls.contains_key(&dep) {
                    continue;
                }
                if OPTB_PROTECTED_PRELUDE_NAMESPACES.iter().any(|p| dag.names.in_protected_namespace(dep, p)) {
                    return Err(unpinned_err(format!("unpinned Lean prelude declaration `{}` transitively referenced by `{label}`", dag.names.display_lossy(dep))));
                }
                let mut enqueue_decl = |nm: u32| {
                    if visited_decls.insert(nm) {
                        if let Some(d) = dag.all_decls.get(&nm) {
                            expr_queue.push(d.type_expr);
                            if let Some(v) = d.value_expr {
                                expr_queue.push(v);
                            }
                        }
                    }
                };
                enqueue_decl(dep);
                if let Some(siblings) = dag.inductive_siblings.get(&dep) {
                    for &sib in siblings {
                        enqueue_decl(sib);
                    }
                }
            }
        }
        Ok(())
    };
    check_prelude_deps(thm.type_expr, theorem_name)?;

    for (def_name, hash) in [
        (OPTB_BINDING_DEF_SPEC_ID, &spec_id),
        (OPTB_BINDING_DEF_CONTRACT_ID, &contract_id),
        (OPTB_BINDING_DEF_ABI_ID, &abi_id),
        (OPTB_BINDING_DEF_CANDIDATE_SSA, &candidate_ssa_blake3),
        (OPTB_BINDING_DEF_ARTIFACT, &artifact_blake3),
    ] {
        dag.verify_bound_string_def(def_name, &encode_hex32(hash))?;
    }

    let bind_err = |msg: String| ReleaseDenial::new("E_OPTB_BINDING_MISMATCH", msg);
    let mut value_bound_consts: BTreeSet<u32> = BTreeSet::new();
    let cap = expected_defs.len();
    let mut exact_def_val_ids: Vec<(String, u64)> = Vec::with_capacity(cap);
    let mut spec_def_keys: Vec<(String, u32)> = Vec::with_capacity(cap);
    let mut spec_thm_exprs: Vec<(String, u64)> = Vec::with_capacity(cap);

    for OptionBExpectedDef { name, expected } in expected_defs {
        let key_opt = dag.names.lookup_dotted(name);
        match expected {
            OptionBExpectedDefValue::ExactDefValueAst(ast) => {
                let key = key_opt.ok_or_else(|| bind_err(format!("export DAG omits required consumer-bound def `{name}`")))?;
                let def = dag.get_def(key).ok_or_else(|| bind_err(format!("export DAG omits required consumer-bound def `{name}`")))?;
                if def.lp_len != 0 {
                    return Err(bind_err(format!("consumer-bound def `{name}` has non-empty universe levelParams")));
                }
                let val_id = def.value_expr.ok_or_else(|| bind_err(format!("consumer-bound def `{name}` has no value expression")))?;
                dag.verify_exact_ast(val_id, ast, 0).map_err(|err| ReleaseDenial::new(
                    E_OPTB_EXPECTED_DEF_VALUE_MISMATCH, format!("bound def `{name}` value AST mismatch: {}", err.message),
                ))?;
                check_prelude_deps(def.type_expr, name)?;
                check_prelude_deps(val_id, name)?;
                value_bound_consts.insert(key);
                exact_def_val_ids.push((name.clone(), val_id));
            }
            OptionBExpectedDefValue::ByteListMatchingBlake3 { is_chunked_list, expected_blake3, expected_len } => {
                let key = key_opt.ok_or_else(|| bind_err(format!("export DAG omits required artifact byte-list def `{name}`")))?;
                let def = dag.get_def(key).ok_or_else(|| bind_err(format!("export DAG omits required artifact byte-list def `{name}`")))?;
                if def.lp_len != 0 {
                    return Err(bind_err(format!("artifact byte-list def `{name}` has non-empty universe levelParams")));
                }
                let list_u8 = OptionBExprAst::app(OptionBExprAst::Const("List".to_string()), OptionBExprAst::Const("UInt8".to_string()));
                let expected_ty_ast = if *is_chunked_list {
                    OptionBExprAst::app(OptionBExprAst::Const("List".to_string()), list_u8)
                } else {
                    list_u8
                };
                dag.verify_exact_ast(def.type_expr, &expected_ty_ast, 0)?;
                let list_id = dag.names.lookup_dotted("List").ok_or_else(|| unpinned_err("unpinned Lean prelude constant `List`".to_string()))?;
                let u8_id = dag.names.lookup_dotted("UInt8").ok_or_else(|| unpinned_err("unpinned Lean prelude constant `UInt8`".to_string()))?;
                dag.require_authorized_prelude(list_id, &authorized_base, "ByteListMatchingBlake3 type List")?;
                dag.require_authorized_prelude(u8_id, &authorized_base, "ByteListMatchingBlake3 type UInt8")?;
                let val_id = def.value_expr.ok_or_else(|| bind_err(format!("artifact byte-list def `{name}` has no value expression")))?;
                check_prelude_deps(def.type_expr, name)?;
                check_prelude_deps(val_id, name)?;
                let decoded = dag.decode_bytes_expr(val_id, *is_chunked_list, &authorized_base)?;
                let actual_blake3 = *blake3::hash(&decoded).as_bytes();
                if decoded.len() != *expected_len || actual_blake3 != *expected_blake3 {
                    return Err(bind_err(format!(
                        "artifact byte-list def `{name}` decoded {} bytes (blake3 `{}`), expected {} bytes (`{}`)",
                        decoded.len(), encode_hex32(&actual_blake3), expected_len, encode_hex32(expected_blake3)
                    )));
                }
                value_bound_consts.insert(key);
            }
            OptionBExpectedDefValue::CompanionTheoremAst(ast) => {
                let cthm = key_opt.and_then(|k| dag.get_thm(k)).ok_or_else(|| ReleaseDenial::new("E_OPTB_THEOREM_MISSING", format!("export DAG omits required companion theorem `{name}`")))?;
                if cthm.lp_len != 0 { return Err(ReleaseDenial::new("E_OPTB_POLYMORPHIC_THEOREM", format!("companion theorem `{name}` has non-empty universe levelParams"))); }
                dag.verify_exact_ast(cthm.type_expr, ast, 0)?;
                check_prelude_deps(cthm.type_expr, name)?;
                if let Some(k) = key_opt { value_bound_consts.insert(k); }
                exact_def_val_ids.push((name.clone(), cthm.type_expr));
                value_bound_consts.extend(extract_companion_value_bound_consts(ast, expected_prop, dag, &authorized_base));
            }
            OptionBExpectedDefValue::BehavioralSpecAstDigest { expected_ast_blake3 } => {
                let key = key_opt.ok_or_else(|| bind_err(format!("export DAG omits required behavioral spec declaration `{name}`")))?;
                if let Some(def) = dag.get_def(key) {
                    if def.lp_len != 0 { return Err(bind_err(format!("behavioral spec def `{name}` has non-empty universe levelParams"))); }
                    let val_id = def.value_expr.ok_or_else(|| bind_err(format!("behavioral spec def `{name}` has no value expression")))?;
                    if authority == OptionBStatementAuthority::ConsumerGenerated {
                        for id in [def.type_expr, val_id] {
                            if !dag.collect_nonbase_const_refs(id, &authorized_base)?.is_empty() {
                                return Err(bind_err(format!("frozen specification `{name}` must depend only on pinned semantics")));
                            }
                        }
                    }
                    check_prelude_deps(def.type_expr, name)?;
                    check_prelude_deps(val_id, name)?;
                    let actual_b3 = dag.expr_merkle_digest(val_id)?;
                    if actual_b3 != *expected_ast_blake3 {
                        return Err(ReleaseDenial::new(E_OPTB_EXPECTED_DEF_VALUE_MISMATCH, format!("behavioral spec def `{name}` value AST digest `{}` disagrees with expected `{}`", encode_hex32(&actual_b3), encode_hex32(expected_ast_blake3))));
                    }
                    value_bound_consts.insert(key);
                    exact_def_val_ids.push((name.clone(), val_id));
                    exact_def_val_ids.push((format!("{name}:type"), def.type_expr));
                    spec_def_keys.push((name.clone(), key));
                } else if let Some(cthm) = dag.get_thm(key) {
                    if authority == OptionBStatementAuthority::ConsumerGenerated {
                        return Err(bind_err(format!("frozen specification `{name}` must be a definition")));
                    }
                    if cthm.lp_len != 0 { return Err(ReleaseDenial::new("E_OPTB_POLYMORPHIC_THEOREM", format!("behavioral spec theorem `{name}` has non-empty universe levelParams"))); }
                    check_prelude_deps(cthm.type_expr, name)?;
                    let actual_b3 = dag.expr_merkle_digest(cthm.type_expr)?;
                    if actual_b3 != *expected_ast_blake3 {
                        return Err(ReleaseDenial::new(E_OPTB_EXPECTED_DEF_VALUE_MISMATCH, format!("behavioral spec theorem `{name}` type AST digest `{}` disagrees with expected `{}`", encode_hex32(&actual_b3), encode_hex32(expected_ast_blake3))));
                    }
                    spec_thm_exprs.push((name.clone(), cthm.type_expr));
                } else {
                    return Err(bind_err(format!("behavioral spec declaration `{name}` must be a monomorphic def or thm")));
                }
            }
        }
    }

    // Soundness Audit C1 closure: EVERY non-base constant referenced in the target theorem type
    // MUST be explicitly pinned by value in `binding.expected_defs` (zero unbound non-base consts!).
    let target_nonbase_refs = dag.collect_nonbase_const_refs(thm.type_expr, &authorized_base)?;
    for &dep in &target_nonbase_refs {
        if !value_bound_consts.contains(&dep) {
            return Err(ReleaseDenial::new(E_OPTB_UNBOUND_NONBASE_CONST, format!("target theorem `{theorem_name}` references unbound non-base constant `{}` (must be pinned by value in expected_defs)", dag.names.display_lossy(dep))));
        }
    }
    for (def_name, val_id) in &exact_def_val_ids {
        for dep in dag.collect_nonbase_const_refs(*val_id, &authorized_base)? {
            if !value_bound_consts.contains(&dep) {
                return Err(ReleaseDenial::new(E_OPTB_UNBOUND_NONBASE_CONST, format!("consumer-bound def `{def_name}` references unbound non-base constant `{}`", dag.names.display_lossy(dep))));
            }
        }
    }

    // Connectivity is a rejection check, never a reason to promote a proposition.
    for (spec_name, spec_key) in &spec_def_keys {
        if !target_nonbase_refs.contains(spec_key) {
            return Err(ReleaseDenial::new(E_OPTB_SPEC_BINDING_DISCONNECTED, format!("behavioral spec def `{spec_name}` is not referenced by target theorem `{theorem_name}`")));
        }
    }
    for (spec_name, spec_ty_id) in &spec_thm_exprs {
        let spec_refs = dag.collect_nonbase_const_refs(*spec_ty_id, &authorized_base)?;
        for &dep in &spec_refs {
            if !value_bound_consts.contains(&dep) {
                return Err(ReleaseDenial::new(E_OPTB_UNBOUND_NONBASE_CONST, format!("behavioral spec theorem `{spec_name}` references unbound non-base constant `{}`", dag.names.display_lossy(dep))));
            }
        }
        if !spec_refs.iter().any(|dep| target_nonbase_refs.contains(dep)) {
            return Err(ReleaseDenial::new(E_OPTB_SPEC_BINDING_DISCONNECTED, format!("behavioral spec theorem `{spec_name}` does not share any value-bound constant with target theorem `{theorem_name}`")));
        }
    }
    Ok(VerifiedOptionBExport {
        sealed: sealed.clone(), base_closure_blake3: pinned_base.closure_blake3(), target_theorem_ast_blake3,
        dag_decl_count: dag.all_decls.len(), dag_top_level_decl_count: dag.top_level_decl_count, format_version,
        axioms: ordered_axioms, verification_depth, statement_authority: authority,
        binding: OptionBTargetBinding {
            spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3,
            theorem_name: theorem_name.clone(), expected_defs: expected_defs.clone(),
        },
    })
}

/// Streaming bounded-memory (`< 256 MiB`) consumer-owned external verifier over a pre-sealed
/// `0o400` [`SealedExportFile`] (zero duplicate raw-NDJSON memory copies).
pub fn verify_option_b_export_file(
    sealed: &SealedExportFile, binding: &OptionBTargetBinding, expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure,
) -> Result<VerifiedOptionBExport, ReleaseDenial> {
    let dag = OptionBExportDag::parse_sealed(sealed)?;
    audit_parsed_dag(&dag, sealed, Statement::External(binding, expected_prop), pinned_base, None)
}

/// Stream any `Read` source directly into a `0o400` [`SealedExportFile`] (enforcing `max_export_bytes`
/// incrementally with zero full-file RAM buffering) and verify it via [`verify_option_b_export_file`].
pub fn verify_option_b_export_reader<R: std::io::Read>(
    reader: R, max_export_bytes: usize, binding: &OptionBTargetBinding, expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure,
) -> Result<VerifiedOptionBExport, ReleaseDenial> {
    let sealed = SealedExportFile::from_reader(reader, max_export_bytes)?;
    verify_option_b_export_file(&sealed, binding, expected_prop, pinned_base)
}

pub(super) fn verify_statement(
    raw_ndjson: &[u8], statement: Statement<'_>, pinned_base: &OptionBPinnedBaseClosure,
) -> Result<VerifiedOptionBExport, ReleaseDenial> {
    let sealed = SealedExportFile::from_reader(std::io::Cursor::new(raw_ndjson), raw_ndjson.len().max(1))?;
    let dag = OptionBExportDag::parse_sealed(&sealed)?;
    audit_parsed_dag(&dag, &sealed, statement, pinned_base, None)
}

/// Clean, consumer-owned external verifier for Option B raw NDJSON exports.
pub fn verify_option_b_export(
    raw_ndjson: &[u8], binding: &OptionBTargetBinding, expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure,
) -> Result<VerifiedOptionBExport, ReleaseDenial> {
    verify_option_b_export_reader(std::io::Cursor::new(raw_ndjson), raw_ndjson.len().max(1), binding, expected_prop, pinned_base)
}

// ============================================================================
// 3. Triple Independent Kernel Replay Gate (`nanoda_bin` + `con-ron` + `leanchecker-paranoid`)
// ============================================================================

/// Sealed triple-kernel independent replay verdict minted ONLY by
/// `replay_option_b_export_triple_kernel`.
///
/// Emits `trust_model() == RELEASE_TRUST_MODEL` ONLY when ALL THREE independent kernels
/// (`nanoda_bin` strict 8 MiB, `con-ron --verified --jobs=1`, and
/// `leanchecker-paranoid --fresh --from-export --verbose`) pass on the exact immutable NDJSON
/// export bytes with zero `.olean` loading.
///
/// Private fields, private constructor, NO `Deserialize`, NO `Default`.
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
    let expected_sentinel = "Lean default kernel accepts the solution";
    if !stdout.lines().any(|line| line.trim() == expected_sentinel) {
        return Err(format!("missing required stdout sentinel `{expected_sentinel}` (stdout=`{stdout}`)"));
    }
    let combined = format!("{stdout}\n{stderr}").to_ascii_lowercase();
    for forbidden in ["rejects the solution", "(kernel)", "unknown constant", "uncaught exception", "error:"] {
        if combined.contains(forbidden) {
            return Err(format!("unexpected diagnostic `{forbidden}` in leanchecker-paranoid output"));
        }
    }
    Ok(())
}

fn create_replay_scratch(
    parent: &Path,
    label: &str,
) -> Result<(PathBuf, PathBuf, PathBuf), ReleaseDenial> {
    let root = create_private_subdir(parent, label, 0o700)?;
    Ok((
        create_private_subdir(&root, "cwd", 0o700)?,
        create_private_subdir(&root, "home", 0o700)?,
        create_private_subdir(&root, "tmp", 0o700)?,
    ))
}

/// Bounded worker-thread count for `con-ron --verified --jobs=N` (`1..=8`).
///
/// `con-ron` reserves 1 GiB virtual address space per worker stack and merges check results
/// deterministically in record order (identical verdicts across every `N`). Private field,
/// zero `Deserialize`, zero `Default`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConRonJobs(u8);

impl ConRonJobs {
    pub const MIN: u8 = 1;
    pub const MAX: u8 = 8;

    pub fn new(jobs: u8) -> Result<Self, ReleaseDenial> {
        if !(Self::MIN..=Self::MAX).contains(&jobs) {
            return Err(ReleaseDenial::new(
                "E_OPTB_INVALID_POLICY",
                format!("con-ron --jobs must be in {}..={}, got {jobs}", Self::MIN, Self::MAX),
            ));
        }
        Ok(Self(jobs))
    }

    /// Choose a safe bounded worker count (`min(available_parallelism, 8)`), clamped further when
    /// `/proc/self/limits` reports a finite `Max address space` (`RLIMIT_AS`) so `con-ron`'s
    /// 1 GiB per-worker virtual stack reserve never aborts.
    pub fn auto_safe() -> Self {
        let cpus = match thread::available_parallelism().map_or(1, |n| n.get()) {
            0..=1 => 1, 2 => 2, 3 => 3, 4 => 4, 5 => 5, 6 => 6, 7 => 7, _ => Self::MAX,
        };
        let as_cap = rlimit_as_max_con_ron_jobs().unwrap_or(Self::MAX);
        Self(cpus.min(as_cap).clamp(Self::MIN, Self::MAX))
    }

    pub const fn get(self) -> u8 { self.0 }
}

fn rlimit_as_max_con_ron_jobs() -> Option<u8> {
    let text = fs::read_to_string("/proc/self/limits").ok()?;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("Max address space") {
            let soft = rest.split_whitespace().next()?;
            if soft == "unlimited" { return Some(ConRonJobs::MAX); }
            let bytes = soft.parse::<u64>().ok()?;
            let gib = bytes >> 30;
            let max_workers = match gib.saturating_sub(2) {
                0..=1 => 1, 2 => 2, 3 => 3, 4 => 4, 5 => 5, 6 => 6, 7 => 7, _ => ConRonJobs::MAX,
            };
            return Some(max_workers);
        }
    }
    None
}

pub(super) fn replay_sealed_export_triple_kernel_raw(
    sealed: &SealedExportFile,
    label: &str,
    expected_dag_decls: usize,
    expected_top_level_decls: usize,
    toolchain: &PinnedToolchain,
    timeout_ms: u64,
    con_ron_jobs: ConRonJobs,
) -> Result<(usize, usize), ReleaseDenial> {
    let ephemeral = EphemeralPrivateDir::create("replay")?;
    let (nan_cwd, nan_home, nan_tmp) = create_replay_scratch(ephemeral.path(), "nanoda")?;
    let (cr_cwd, cr_home, cr_tmp) = create_replay_scratch(ephemeral.path(), "con_ron")?;
    let (par_cwd, par_home, par_tmp) = create_replay_scratch(ephemeral.path(), "paranoid")?;

    let export_path = sealed.path_verified()?.to_path_buf();
    let cfg_path = ephemeral.path().join("nanoda_8mb.json");
    write_nanoda_8mb_config(&cfg_path, &export_path, "E_OPTB_REPLAY_IO")?;
    let jobs_arg = format!("--jobs={}", con_ron_jobs.get());
    let cr_label = format!("optb con-ron --verified {jobs_arg}");

    let (nan_res, con_ron_res, par_res) = thread::scope(|scope| {
        let nan_handle = scope.spawn(|| -> Result<usize, ReleaseDenial> {
            let _ = sealed.path_verified()?;
            let mut nan_cmd = Command::new(toolchain.nanoda_bin());
            nan_cmd.arg(&cfg_path);
            apply_scrubbed_lean_env_with_paths(&mut nan_cmd, toolchain.lean_bin(), &nan_cwd, &nan_home, &nan_tmp, &[]);
            let nan_out = run_pinned_cmd_bounded(nan_cmd, timeout_ms, "optb nanoda_bin (8 MiB stack)", MAX_RELEASE_DIAG_OUTPUT_BYTES, MAX_RELEASE_DIAG_OUTPUT_BYTES)?;
            if !nan_out.success || nan_out.exit_code != Some(0) {
                return Err(ReleaseDenial::new("E_OPTB_NANODA_FAILED", format!("pinned nanoda_bin (8 MiB stack) rejected Option B export `{label}` (exit {:?}): {}\n{}", nan_out.exit_code, nan_out.stdout, nan_out.stderr)));
            }
            let Some(checked) = parse_nanoda_checked_count(&nan_out.stdout) else {
                return Err(ReleaseDenial::new("E_OPTB_NANODA_FAILED", "pinned nanoda_bin exited 0 without positive `Checked N declarations with no errors` sentinel"));
            };
            if checked != expected_dag_decls {
                return Err(ReleaseDenial::new("E_OPTB_NANODA_FAILED", format!("nanoda_bin checked {checked} declarations, but export DAG contains {expected_dag_decls}")));
            }
            Ok(checked)
        });
        let con_ron_handle = scope.spawn(|| -> Result<usize, ReleaseDenial> {
            let cr_export = sealed.path_verified()?.to_path_buf();
            let mut con_ron_cmd = Command::new(toolchain.con_ron_bin());
            con_ron_cmd.args(["--verified", jobs_arg.as_str()]).arg(&cr_export);
            apply_scrubbed_lean_env_with_paths(&mut con_ron_cmd, toolchain.lean_bin(), &cr_cwd, &cr_home, &cr_tmp, &[]);
            let con_ron_out = run_pinned_cmd_bounded(con_ron_cmd, timeout_ms, &cr_label, MAX_RELEASE_DIAG_OUTPUT_BYTES, MAX_RELEASE_DIAG_OUTPUT_BYTES)?;
            let checked = classify_con_ron_outcome(&con_ron_out, label)?;
            if checked != expected_top_level_decls {
                return Err(ReleaseDenial::new("E_OPTB_CON_RON_FAILED", format!("con-ron checked {checked} top-level declarations, but export DAG contains {expected_top_level_decls}")));
            }
            Ok(checked)
        });
        let par_handle = scope.spawn(|| -> Result<(), ReleaseDenial> {
            let par_export = sealed.path_verified()?.to_path_buf();
            let mut par_cmd = Command::new(toolchain.leanchecker_paranoid_bin());
            par_cmd.args(["--fresh", "--from-export", "--verbose"]).arg(&par_export);
            apply_scrubbed_lean_env_with_paths(&mut par_cmd, toolchain.lean_bin(), &par_cwd, &par_home, &par_tmp, &[]);
            let par_out = run_pinned_cmd_bounded(par_cmd, timeout_ms, "optb leanchecker-paranoid --fresh --from-export", MAX_RELEASE_DIAG_OUTPUT_BYTES, MAX_RELEASE_DIAG_OUTPUT_BYTES)?;
            if !par_out.success || par_out.exit_code != Some(0) {
                return Err(ReleaseDenial::new("E_OPTB_PARANOID_FAILED", format!("pinned leanchecker-paranoid --fresh --from-export rejected Option B export `{label}` (exit {:?}): {}\n{}", par_out.exit_code, par_out.stdout, par_out.stderr)));
            }
            if let Err(reason) = validate_paranoid_from_export_output(&par_out.stdout, &par_out.stderr) {
                return Err(ReleaseDenial::new("E_OPTB_PARANOID_FAILED", format!("pinned leanchecker-paranoid --fresh --from-export sentinel check failed for `{label}`: {reason}")));
            }
            Ok(())
        });
        let nan_joined = nan_handle.join().unwrap_or_else(|_| Err(ReleaseDenial::new("E_OPTB_REPLAY_IO", "nanoda_bin replay thread panicked")));
        let cr_joined = con_ron_handle.join().unwrap_or_else(|_| Err(ReleaseDenial::new("E_OPTB_REPLAY_IO", "con-ron replay thread panicked")));
        let par_joined = par_handle.join().unwrap_or_else(|_| Err(ReleaseDenial::new("E_OPTB_REPLAY_IO", "leanchecker-paranoid replay thread panicked")));
        (nan_joined, cr_joined, par_joined)
    });
    // Strict deterministic error precedence: nanoda_bin -> con-ron -> leanchecker-paranoid, then Verus quorum check.
    let nanoda_declarations_checked = nan_res?;
    let con_ron_declarations_checked = con_ron_res?;
    par_res?;
    noble_pcc_elf_core::tcb_parsers::release_checker_core::validate_triple_kernel_quorum(
        &noble_pcc_elf_core::tcb_parsers::release_checker_core::TripleKernelQuorumInput {
            nanoda_passed: true, nanoda_stack_bytes: RELEASE_NANODA_STACK_BYTES,
            nanoda_decls_checked: nanoda_declarations_checked, expected_dag_decls,
            con_ron_passed: true, con_ron_verified_mode: true,
            con_ron_decls_checked: con_ron_declarations_checked, expected_top_level_decls,
            paranoid_passed: true, paranoid_fresh_sentinel: true,
        },
    ).map_err(|e| ReleaseDenial::new("E_RELEASE_OPTB_REPLAY_INCOMPLETE", format!("triple-kernel quorum denied: {e:?}")))?;
    let _ = sealed.path_verified()?;
    Ok((nanoda_declarations_checked, con_ron_declarations_checked))
}

pub fn replay_option_b_export_triple_kernel_with_jobs(
    verified: &VerifiedOptionBExport, toolchain: &PinnedToolchain, timeout_ms: u64, con_ron_jobs: ConRonJobs,
) -> Result<OptionBReplayVerdict, ReleaseDenial> {
    let (nanoda_declarations_checked, con_ron_declarations_checked) = replay_sealed_export_triple_kernel_raw(
        verified.sealed_export(), verified.binding().theorem_name.as_str(),
        verified.dag_decl_count(), verified.dag_top_level_decl_count(), toolchain, timeout_ms, con_ron_jobs,
    )?;
    Ok(OptionBReplayVerdict {
        export_blake3: verified.export_blake3(), nanoda_declarations_checked,
        nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES, con_ron_declarations_checked,
        leanchecker_paranoid_passed: true, trust_model: RELEASE_TRUST_MODEL,
        axioms: verified.axioms().to_vec(), binding: verified.binding().clone(),
        verification_depth: verified.verification_depth(), statement_authority: verified.statement_authority(),
    })
}

pub fn replay_option_b_export_triple_kernel(
    verified: &VerifiedOptionBExport, toolchain: &PinnedToolchain, timeout_ms: u64,
) -> Result<OptionBReplayVerdict, ReleaseDenial> {
    replay_option_b_export_triple_kernel_with_jobs(verified, toolchain, timeout_ms, ConRonJobs::auto_safe())
}

// ============================================================================
// 4. Content-Addressed Merkle Delta Proof Cache & Pre-Replay Tamper Detection
// ============================================================================

/// Deterministic delta analysis of a candidate Option B export against an [`AdmittedBaseDeclCache`].
///
/// Private fields, private constructor, NO `Deserialize`, NO `Default`.
/// Minted ONLY when every cached declaration name present in the candidate matches its exact
/// transitive Merkle digest (`all_base_digests_matched == true`); any mismatch fails closed with
/// [`E_OPTB_DELTA_BASE_DIGEST_MISMATCH`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaAnalysis {
    total_decls: usize,
    cached_base_decls: usize,
    delta_decls: usize,
    delta_closure_blake3: [u8; 32],
    all_base_digests_matched: bool,
}

impl DeltaAnalysis {
    pub fn total_decls(&self) -> usize { self.total_decls }
    pub fn cached_base_decls(&self) -> usize { self.cached_base_decls }
    pub fn delta_decls(&self) -> usize { self.delta_decls }
    pub fn delta_closure_blake3(&self) -> [u8; 32] { self.delta_closure_blake3 }
    pub fn all_base_digests_matched(&self) -> bool { self.all_base_digests_matched }
}

/// Sealed combined witness of pre-replay Merkle delta analysis AND mandatory full triple-kernel
/// replay (`nanoda_bin` 8 MiB + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`).
///
/// Private fields, private constructor, NO `Deserialize`, NO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaReplaySummary {
    delta: DeltaAnalysis,
    verdict: OptionBReplayVerdict,
}

impl DeltaReplaySummary {
    pub fn delta(&self) -> &DeltaAnalysis { &self.delta }
    pub fn verdict(&self) -> &OptionBReplayVerdict { &self.verdict }
}

/// Sealed, zero-`Deserialize`, in-memory Merkle Base Declaration Cache keyed by
/// `(decl_name, exact_transitive_merkle_digest)`.
///
/// Populated ONLY from a `(&VerifiedOptionBExport, &OptionBReplayVerdict)` pair that has passed
/// full triple-kernel replay. Never bypasses triple-kernel replay for new candidates; accelerates
/// fail-closed pre-replay tamper detection (`E_OPTB_DELTA_BASE_DIGEST_MISMATCH`) and computes
/// deterministic `delta_closure_blake3` identities over non-cached candidate declarations.
///
/// Private fields, private admission path, NO `Deserialize`, NO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedBaseDeclCache {
    entries: BTreeMap<String, [u8; 32]>,
    admitted_export_blake3s: BTreeSet<[u8; 32]>,
}

fn hash_named_digest_map(domain: &str, entries: &BTreeMap<String, [u8; 32]>) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(domain.as_bytes());
    h.update(&[0u8]);
    h.update(&(entries.len() as u64).to_le_bytes());
    for (name, digest) in entries {
        h.update(&(name.len() as u64).to_le_bytes());
        h.update(name.as_bytes());
        h.update(digest);
    }
    *h.finalize().as_bytes()
}

impl Default for AdmittedBaseDeclCache {
    fn default() -> Self { Self::new() }
}

impl AdmittedBaseDeclCache {
    pub fn new() -> Self { Self { entries: BTreeMap::new(), admitted_export_blake3s: BTreeSet::new() } }
    pub fn len(&self) -> usize { self.entries.len() }
    pub fn is_empty(&self) -> bool { self.entries.is_empty() }
    pub fn admitted_replay_count(&self) -> usize { self.admitted_export_blake3s.len() }
    pub fn get_digest(&self, decl_name: &str) -> Option<[u8; 32]> { self.entries.get(decl_name).copied() }
    pub fn cache_merkle_root(&self) -> [u8; 32] { hash_named_digest_map(OPTB_DELTA_CACHE_ROOT_DOMAIN, &self.entries) }

    pub fn from_admitted_replay(
        verified: &VerifiedOptionBExport,
        verdict: &OptionBReplayVerdict,
    ) -> Result<Self, ReleaseDenial> {
        let mut cache = Self::new();
        cache.admit_verified_replay(verified, verdict)?;
        Ok(cache)
    }

    pub fn admit_verified_replay(
        &mut self,
        verified: &VerifiedOptionBExport,
        verdict: &OptionBReplayVerdict,
    ) -> Result<usize, ReleaseDenial> {
        let OptionBReplayVerdict {
            export_blake3, nanoda_declarations_checked, nanoda_stack_size_bytes,
            con_ron_declarations_checked, leanchecker_paranoid_passed, trust_model,
            axioms: _, binding: _, verification_depth: _, statement_authority: _,
        } = *verdict;
        if export_blake3 != verified.export_blake3()
            || trust_model != RELEASE_TRUST_MODEL
            || !leanchecker_paranoid_passed
            || nanoda_stack_size_bytes != RELEASE_NANODA_STACK_BYTES
            || nanoda_declarations_checked != verified.dag_decl_count()
            || con_ron_declarations_checked != verified.dag_top_level_decl_count()
        {
            return Err(ReleaseDenial::new("E_OPTB_DELTA_CACHE_UNVERIFIED", "AdmittedBaseDeclCache admission requires a matching triple-kernel OptionBReplayVerdict"));
        }
        let dag = OptionBExportDag::parse_sealed(verified.sealed_export())?;
        let (mut ctx, mut seen, mut staged) = (DeclDigestCtx::new(), BTreeSet::new(), BTreeMap::new());
        for &name_id in dag.all_decls.keys() {
            let decl_name = dag.names.display_lossy(name_id);
            if !seen.insert(decl_name.clone()) { return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("duplicate declaration name `{decl_name}` in admitted Option B export DAG"))); }
            let (digest, _) = dag.compute_transitive_decl_digest(name_id, &mut ctx, 0)?;
            if let Some(&existing) = self.entries.get(&decl_name) {
                if existing != digest { return Err(ReleaseDenial::new(E_OPTB_DELTA_BASE_DIGEST_MISMATCH, format!("admitted base cache conflict on `{decl_name}`: cached `{}` != new `{}`", encode_hex32(&existing), encode_hex32(&digest)))); }
            } else { staged.insert(decl_name, digest); }
        }
        let new_count = staged.len();
        if self.entries.len().saturating_add(new_count) > MAX_OPTB_DELTA_CACHE_ENTRIES {
            return Err(ReleaseDenial::new("E_OPTB_EXPORT_QUOTA_EXCEEDED", format!("AdmittedBaseDeclCache exceeded hard cap of {MAX_OPTB_DELTA_CACHE_ENTRIES} declarations")));
        }
        self.entries.extend(staged);
        self.admitted_export_blake3s.insert(export_blake3);
        Ok(new_count)
    }

    fn analyze_delta_dag(&self, dag: &OptionBExportDag) -> Result<DeltaAnalysis, ReleaseDenial> {
        let (mut ctx, mut seen, mut cached_base_decls, mut delta_entries) = (DeclDigestCtx::new(), BTreeSet::new(), 0usize, BTreeMap::new());
        for &name_id in dag.all_decls.keys() {
            let decl_name = dag.names.display_lossy(name_id);
            if !seen.insert(decl_name.clone()) { return Err(ReleaseDenial::new("E_OPTB_EXPORT_INVALID", format!("duplicate declaration name `{decl_name}` in candidate Option B export DAG"))); }
            let (digest, _) = dag.compute_transitive_decl_digest(name_id, &mut ctx, 0)?;
            if let Some(&cached_digest) = self.entries.get(&decl_name) {
                if cached_digest != digest { return Err(ReleaseDenial::new(E_OPTB_DELTA_BASE_DIGEST_MISMATCH, format!("candidate declaration `{decl_name}` Merkle digest `{}` disagrees with admitted base cache `{}`", encode_hex32(&digest), encode_hex32(&cached_digest)))); }
                cached_base_decls = cached_base_decls.saturating_add(1);
            } else { delta_entries.insert(decl_name, digest); }
        }
        let delta_decls = delta_entries.len();
        Ok(DeltaAnalysis {
            total_decls: cached_base_decls.saturating_add(delta_decls),
            cached_base_decls,
            delta_decls,
            delta_closure_blake3: hash_named_digest_map(OPTB_DELTA_CLOSURE_DIGEST_DOMAIN, &delta_entries),
            all_base_digests_matched: true,
        })
    }

    pub fn analyze_delta_verified(&self, verified: &VerifiedOptionBExport) -> Result<DeltaAnalysis, ReleaseDenial> {
        self.analyze_delta_sealed(verified.sealed_export())
    }

    pub fn analyze_delta_sealed(&self, sealed: &SealedExportFile) -> Result<DeltaAnalysis, ReleaseDenial> {
        self.analyze_delta_dag(&OptionBExportDag::parse_sealed(sealed)?)
    }

    pub fn analyze_delta_bytes(&self, raw_ndjson: &[u8]) -> Result<DeltaAnalysis, ReleaseDenial> {
        self.analyze_delta_dag(&OptionBExportDag::parse_reader(std::io::Cursor::new(raw_ndjson))?)
    }
}

/// Fail-closed pre-replay Merkle delta analysis followed unconditionally by mandatory full
/// triple-kernel replay (`nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid`).
pub fn replay_option_b_export_triple_kernel_with_delta_cache(
    verified: &VerifiedOptionBExport,
    cache: &AdmittedBaseDeclCache,
    toolchain: &PinnedToolchain,
    timeout_ms: u64,
) -> Result<DeltaReplaySummary, ReleaseDenial> {
    let delta = cache.analyze_delta_verified(verified)?;
    let verdict = replay_option_b_export_triple_kernel(verified, toolchain, timeout_ms)?;
    Ok(DeltaReplaySummary { delta, verdict })
}

// ============================================================================
// Mandatory Pre-Enablement 5-Attack Adversarial Kill Suite + Live Positive Control
// ============================================================================

