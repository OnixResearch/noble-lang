#![forbid(unsafe_code)]
//! Option B OS-Sandboxed Untrusted Proof-Object Confinement & Pre-Enablement Kill Suite
//! (`docs/vault/05-nssa2b-direction-and-open-boundaries.adoc §9.2`).
//!
//! ## TCB Boundary & Isolation Guarantees
//! - **Explicitly opt-in & NOT wired into shipping `ReleaseChecker::certify`:** Option A
//!   (consumer-owned pinned reflective custody) remains the default shipping path.
//! - **Zero untrusted `.lean` elaboration inside `release/runner.rs`:** All untrusted `.lean`
//!   elaboration and `leanexport` execution happens strictly inside a disposable OS-isolated
//!   `bwrap` container (`--unshare-all` for user/mount/PID/UTS/IPC/cgroup/network namespaces,
//!   `--die-with-parent`, read-only `/nix/store` + optional read-only pinned base `.olean`
//!   closure, ephemeral in-memory `--tmpfs /work` and `--tmpfs /tmp`, scrubbed `env_clear()`,
//!   and kernel `prlimit` CPU/AS/FSIZE caps + Rust wall-clock timeout).
//! - **Zero untrusted `.olean` import:** `.olean` files stay strictly inside the ephemeral
//!   in-memory `/work` tmpfs of the disposable container and vanish on exit. The ONLY artifact
//!   permitted to cross out of the sandbox is raw `export.ndjson` bytes, strictly checked via
//!   `symlink_metadata` (rejecting symlinks, `.olean` files, extra files, non-regular files,
//!   and oversized exports).
//! - **Clean consumer-owned external `ExportDag` verifier (`VerifiedOptionBExport`):** Parses
//!   the raw NDJSON from scratch outside the sandbox and enforces:
//!   1. Zero unauthorized axioms (`⊆ ["propext", "Classical.choice", "Quot.sound"]`),
//!   2. Exact pinned base declaration closure digests (and namespace-prefix anti-injection),
//!   3. Monomorphic target theorem (`levelParams == []`),
//!   4. Exact structural AST equality against a consumer-supplied `OptionBExprAst`,
//!   5. Exact `(target_slot_id, candidate_ssa_blake3, artifact_blake3)` identity binding.
//! - **Independent kernel replay (`replay_option_b_export_triple_kernel`):** Replays the exact
//!   immutable `VerifiedOptionBExport` bytes through pinned `nanoda_bin` (strict `8_388_608`-byte
//!   stack, `unpermitted_axiom_hard_error: true`, `unsafe_permit_all_axioms: false`) AND pinned
//!   `con-ron --verified --jobs=1` in a scrubbed environment, returning a private-constructor
//!   `OptionBReplayVerdict` (zero `Deserialize`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead as _, BufReader, Read as _};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use crate::pcc_elf::apply_scrubbed_lean_env_with_paths;

use super::custody::{
    PinnedToolchain, ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS,
};
use super::runner::{
    classify_con_ron_outcome, run_pinned_cmd_bounded, MAX_RELEASE_DIAG_OUTPUT_BYTES,
};

/// Domain separation tag for Option B pinned base declaration structural digests.
pub const OPTB_BASE_DECL_DIGEST_DOMAIN: &str = "noble-pcc-optb-base-decl/v1";

/// Standard consumer-bound `String` definition names expected inside an Option B export DAG.
pub const OPTB_BINDING_DEF_SLOT_ID: &str = "noble_optb_target_slot_id";
pub const OPTB_BINDING_DEF_CANDIDATE_SSA: &str = "noble_optb_candidate_ssa_blake3";
pub const OPTB_BINDING_DEF_ARTIFACT: &str = "noble_optb_artifact_blake3";

/// Maximum expression DAG traversal depth when verifying exported ASTs or hashing base decls.
const MAX_OPTB_EXPR_DEPTH: usize = 2048;

/// Hard floor for `RLIMIT_FSIZE` inside the disposable sandbox so temporary `.olean` compilation
/// succeeds while preventing unbounded disk/tmpfs exhaustion (64 MiB).
const MIN_SANDBOX_FSIZE_BYTES: u64 = 64 * 1024 * 1024;

/// Default canonical host paths for OS-level sandboxing tools on `aspen3` / NixOS.
const DEFAULT_BWRAP_PATH: &str = "/run/current-system/sw/bin/bwrap";
const DEFAULT_PRLIMIT_PATH: &str = "/run/current-system/sw/bin/prlimit";
const DEFAULT_SHELL_PATH: &str = "/run/current-system/sw/bin/sh";

static SANDBOX_SEQ: AtomicU64 = AtomicU64::new(1);

// ============================================================================
// Ephemeral Private Directory Guard (Unconditional Wipe on Drop)
// ============================================================================

struct EphemeralPrivateDir {
    path: PathBuf,
}

impl EphemeralPrivateDir {
    fn create(prefix: &str) -> Result<Self, ReleaseDenial> {
        let seq = SANDBOX_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("noble-optb-{prefix}-{pid}-{seq}"));
        if dir.exists() {
            let _ = fs::remove_dir_all(&dir);
        }
        let mut builder = fs::DirBuilder::new();
        builder.recursive(true);
        #[cfg(unix)]
        builder.mode(0o700);
        builder.create(&dir).map_err(|e| {
            ReleaseDenial::new(
                "E_OPTB_SANDBOX_SETUP_FAILED",
                format!("failed creating ephemeral dir `{}`: {e}", dir.display()),
            )
        })?;
        let canonical = fs::canonicalize(&dir).map_err(|e| {
            let _ = fs::remove_dir_all(&dir);
            ReleaseDenial::new(
                "E_OPTB_SANDBOX_SETUP_FAILED",
                format!("failed canonicalizing ephemeral dir `{}`: {e}", dir.display()),
            )
        })?;
        Ok(Self { path: canonical })
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for EphemeralPrivateDir {
    fn drop(&mut self) {
        // Restore owner write bits on any read-only subdirectories/files so cleanup succeeds.
        #[cfg(unix)]
        {
            if let Ok(entries) = fs::read_dir(&self.path) {
                for entry in entries.flatten() {
                    let p = entry.path();
                    let _ = fs::set_permissions(&p, fs::Permissions::from_mode(0o700));
                    if let Ok(sub) = fs::read_dir(&p) {
                        for sub_entry in sub.flatten() {
                            let _ = fs::set_permissions(
                                sub_entry.path(),
                                fs::Permissions::from_mode(0o600),
                            );
                        }
                    }
                }
            }
            let _ = fs::set_permissions(&self.path, fs::Permissions::from_mode(0o700));
        }
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn create_private_subdir(parent: &Path, name: &str, mode: u32) -> Result<PathBuf, ReleaseDenial> {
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
fn set_mode_optb(path: &Path, mode: u32) -> Result<(), ReleaseDenial> {
    fs::set_permissions(path, fs::Permissions::from_mode(mode)).map_err(|e| {
        ReleaseDenial::new(
            "E_OPTB_SANDBOX_SETUP_FAILED",
            format!("failed setting mode 0o{mode:o} on `{}`: {e}", path.display()),
        )
    })
}

#[cfg(not(unix))]
fn set_mode_optb(_path: &Path, _mode: u32) -> Result<(), ReleaseDenial> {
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

fn encode_hex32(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

// ============================================================================
// 1. Disposable OS-Level Sandbox Policy & Execution
// ============================================================================

/// Strict resource quotas enforced inside the disposable Option B OS sandbox.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OptionBSandboxQuotas {
    pub cpu_seconds_cap: u64,
    pub address_space_bytes_cap: u64,
    pub wall_timeout_ms: u64,
    pub max_export_bytes: usize,
    pub max_diag_bytes: usize,
}

/// Host paths to the OS isolation primitives (`bwrap`, `prlimit`, POSIX shell).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBSandboxTools {
    pub bwrap_bin: PathBuf,
    pub prlimit_bin: PathBuf,
    pub shell_bin: PathBuf,
}

/// Hardened OS-level confinement policy for disposable untrusted Lean elaboration & export.
///
/// Private fields, no `Deserialize`, no `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBSandboxPolicy {
    cpu_seconds_cap: u64,
    address_space_bytes_cap: u64,
    wall_timeout_ms: u64,
    max_export_bytes: usize,
    max_diag_bytes: usize,
    bwrap_bin: PathBuf,
    prlimit_bin: PathBuf,
    shell_bin: PathBuf,
}

impl OptionBSandboxPolicy {
    /// Construct a validated policy, canonicalizing sandbox tool binaries up front.
    pub fn new(
        quotas: OptionBSandboxQuotas,
        tools: &OptionBSandboxTools,
    ) -> Result<Self, ReleaseDenial> {
        let OptionBSandboxQuotas {
            cpu_seconds_cap,
            address_space_bytes_cap,
            wall_timeout_ms,
            max_export_bytes,
            max_diag_bytes,
        } = quotas;
        let OptionBSandboxTools {
            ref bwrap_bin,
            ref prlimit_bin,
            ref shell_bin,
        } = *tools;
        if cpu_seconds_cap == 0
            || address_space_bytes_cap == 0
            || wall_timeout_ms == 0
            || max_export_bytes == 0
            || max_diag_bytes == 0
        {
            return Err(ReleaseDenial::new(
                "E_OPTB_INVALID_POLICY",
                "all Option B sandbox resource caps must be strictly positive",
            ));
        }
        let bwrap_bin = fs::canonicalize(bwrap_bin).map_err(|e| {
            ReleaseDenial::new(
                "E_OPTB_SANDBOX_SETUP_FAILED",
                format!(
                    "failed canonicalizing bwrap binary `{}`: {e}",
                    bwrap_bin.display()
                ),
            )
        })?;
        let prlimit_bin = fs::canonicalize(prlimit_bin).map_err(|e| {
            ReleaseDenial::new(
                "E_OPTB_SANDBOX_SETUP_FAILED",
                format!(
                    "failed canonicalizing prlimit binary `{}`: {e}",
                    prlimit_bin.display()
                ),
            )
        })?;
        let shell_bin = fs::canonicalize(shell_bin).map_err(|e| {
            ReleaseDenial::new(
                "E_OPTB_SANDBOX_SETUP_FAILED",
                format!(
                    "failed canonicalizing shell binary `{}`: {e}",
                    shell_bin.display()
                ),
            )
        })?;
        Ok(Self {
            cpu_seconds_cap,
            address_space_bytes_cap,
            wall_timeout_ms,
            max_export_bytes,
            max_diag_bytes,
            bwrap_bin,
            prlimit_bin,
            shell_bin,
        })
    }

    /// Default hardened policy for `aspen3` / NixOS hosts.
    pub fn default_hardened() -> Result<Self, ReleaseDenial> {
        Self::new(
            OptionBSandboxQuotas {
                cpu_seconds_cap: 30,
                address_space_bytes_cap: 8 * 1024 * 1024 * 1024,
                wall_timeout_ms: 30_000,
                max_export_bytes: 32 * 1024 * 1024,
                max_diag_bytes: 1024 * 1024,
            },
            &OptionBSandboxTools {
                bwrap_bin: PathBuf::from(DEFAULT_BWRAP_PATH),
                prlimit_bin: PathBuf::from(DEFAULT_PRLIMIT_PATH),
                shell_bin: PathBuf::from(DEFAULT_SHELL_PATH),
            },
        )
    }

    /// Return a copy of this policy with tightened resource quotas (validated nonzero).
    pub fn with_quotas(
        &self,
        cpu_seconds_cap: u64,
        address_space_bytes_cap: u64,
        wall_timeout_ms: u64,
        max_export_bytes: usize,
    ) -> Result<Self, ReleaseDenial> {
        if cpu_seconds_cap == 0
            || address_space_bytes_cap == 0
            || wall_timeout_ms == 0
            || max_export_bytes == 0
        {
            return Err(ReleaseDenial::new(
                "E_OPTB_INVALID_POLICY",
                "all Option B sandbox resource caps must be strictly positive",
            ));
        }
        Ok(Self {
            cpu_seconds_cap,
            address_space_bytes_cap,
            wall_timeout_ms,
            max_export_bytes,
            max_diag_bytes: self.max_diag_bytes,
            bwrap_bin: self.bwrap_bin.clone(),
            prlimit_bin: self.prlimit_bin.clone(),
            shell_bin: self.shell_bin.clone(),
        })
    }

    pub fn max_export_bytes(&self) -> usize {
        self.max_export_bytes
    }
}

/// Raw NDJSON export bytes that crossed out of the disposable OS sandbox after passing the
/// crossing-artifact boundary check (still UNVERIFIED semantically until parsed into
/// `VerifiedOptionBExport`).
///
/// Private fields, no `Deserialize`, no `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SandboxExportBytes {
    raw_ndjson: Vec<u8>,
    export_blake3: [u8; 32],
    elapsed_ms: u64,
}

impl SandboxExportBytes {
    pub fn raw_ndjson(&self) -> &[u8] {
        &self.raw_ndjson
    }

    pub fn export_blake3(&self) -> [u8; 32] {
        self.export_blake3
    }

    pub fn elapsed_ms(&self) -> u64 {
        self.elapsed_ms
    }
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
    let entries = fs::read_dir(crossing_dir).map_err(|e| {
        ReleaseDenial::new(
            "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT",
            format!(
                "failed reading sandbox crossing dir `{}`: {e}",
                crossing_dir.display()
            ),
        )
    })?;

    let mut export_file_path: Option<PathBuf> = None;

    for entry_res in entries {
        let entry = entry_res.map_err(|e| {
            ReleaseDenial::new(
                "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT",
                format!("failed iterating sandbox crossing dir: {e}"),
            )
        })?;
        let path = entry.path();
        let file_name = entry.file_name();
        let name_str = file_name.to_str().ok_or_else(|| {
            ReleaseDenial::new(
                "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT",
                "non-UTF-8 filename attempted to cross sandbox boundary",
            )
        })?;

        // CRITICAL: use `symlink_metadata` (lstat) — NEVER follow symlinks!
        let meta = fs::symlink_metadata(&path).map_err(|e| {
            ReleaseDenial::new(
                "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT",
                format!(
                    "failed lstat on crossing artifact `{}`: {e}",
                    path.display()
                ),
            )
        })?;
        let ft = meta.file_type();
        if ft.is_symlink() {
            return Err(ReleaseDenial::new(
                "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT",
                format!("symlink `{name_str}` forbidden from crossing Option B sandbox boundary"),
            ));
        }
        if name_str.ends_with(".olean") {
            return Err(ReleaseDenial::new(
                "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT",
                format!(
                    "untrusted .olean artifact `{name_str}` forbidden from crossing Option B sandbox boundary"
                ),
            ));
        }
        if !ft.is_file() {
            return Err(ReleaseDenial::new(
                "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT",
                format!(
                    "non-regular file `{name_str}` forbidden from crossing Option B sandbox boundary"
                ),
            ));
        }
        if name_str != "export.ndjson" {
            return Err(ReleaseDenial::new(
                "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT",
                format!(
                    "unexpected artifact `{name_str}` forbidden from crossing Option B sandbox boundary"
                ),
            ));
        }
        if meta.len() > max_export_bytes as u64 {
            return Err(ReleaseDenial::new(
                "E_OPTB_EXPORT_QUOTA_EXCEEDED",
                format!(
                    "sandbox export.ndjson size {} exceeds strict quota of {max_export_bytes} bytes",
                    meta.len()
                ),
            ));
        }
        export_file_path = Some(path);
    }

    let Some(export_path) = export_file_path else {
        return Err(ReleaseDenial::new(
            "E_OPTB_SANDBOX_ESCAPE_OR_FAILED",
            "sandbox exited without producing crossing artifact `export.ndjson`",
        ));
    };

    // Bounded read (defense-in-depth against size race).
    let file = fs::File::open(&export_path).map_err(|e| {
        ReleaseDenial::new(
            "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT",
            format!("failed opening crossing `export.ndjson`: {e}"),
        )
    })?;
    let mut raw = Vec::new();
    let mut limited = file.take((max_export_bytes as u64).saturating_add(1));
    limited.read_to_end(&mut raw).map_err(|e| {
        ReleaseDenial::new(
            "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT",
            format!("failed reading crossing `export.ndjson`: {e}"),
        )
    })?;
    if raw.len() > max_export_bytes {
        return Err(ReleaseDenial::new(
            "E_OPTB_EXPORT_QUOTA_EXCEEDED",
            format!(
                "sandbox export.ndjson stream exceeded strict quota of {max_export_bytes} bytes"
            ),
        ));
    }
    if raw.is_empty() {
        return Err(ReleaseDenial::new(
            "E_OPTB_EXPORT_INVALID",
            "sandbox produced empty export.ndjson",
        ));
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
    // 128 + signal: SIGKILL(9)=137, SIGABRT(6)=134, SIGSEGV(11)=139, SIGXCPU(24)=152, SIGXFSZ(25)=153
    if matches!(
        exit_code,
        Some(134) | Some(137) | Some(139) | Some(152) | Some(153)
    ) {
        return true;
    }
    let lower = combined_diag.to_ascii_lowercase();
    lower.contains("out of memory")
        || lower.contains("cannot allocate memory")
        || lower.contains("std::bad_alloc")
        || lower.contains("memory allocation")
        || lower.contains("cpu time limit")
        || lower.contains("file size limit")
        || lower.contains("maximum recursion depth")
        || lower.contains("deterministic timeout")
        || lower.contains("killed")
}

/// Elaborate untrusted producer `.lean` source and export raw kernel NDJSON `ExportDag` bytes
/// strictly inside a disposable OS-isolated `bwrap` + `prlimit` sandbox.
///
/// - Never imports any untrusted `.olean` into the host process.
/// - `.olean` is written strictly to ephemeral `--tmpfs /work` and destroyed on container exit.
/// - Only raw `export.ndjson` bytes may cross out of `/out`, audited via `symlink_metadata`.
pub fn elaborate_and_export_in_sandbox(
    policy: &OptionBSandboxPolicy,
    toolchain: &PinnedToolchain,
    mod_name: &str,
    untrusted_lean_source: &str,
    export_roots: &[&str],
    read_only_base_olean_dir: Option<&Path>,
) -> Result<SandboxExportBytes, ReleaseDenial> {
    let OptionBSandboxPolicy {
        cpu_seconds_cap,
        address_space_bytes_cap,
        wall_timeout_ms,
        max_export_bytes,
        max_diag_bytes,
        ref bwrap_bin,
        ref prlimit_bin,
        ref shell_bin,
    } = *policy;

    validate_safe_lean_ident(mod_name, "module name")?;
    if mod_name.contains('.') {
        return Err(ReleaseDenial::new(
            "E_OPTB_INVALID_IDENTIFIER",
            format!("Option B top-level sandbox module `{mod_name}` must be a single segment"),
        ));
    }
    if export_roots.is_empty() {
        return Err(ReleaseDenial::new(
            "E_OPTB_INVALID_IDENTIFIER",
            "export_roots must contain at least one target declaration",
        ));
    }
    for root in export_roots {
        validate_safe_lean_ident(root, "export root")?;
    }

    // Canonicalize all host paths BEFORE entering the sandbox (Invariant #4).
    let canonical_lean = fs::canonicalize(toolchain.lean_bin()).map_err(|e| {
        ReleaseDenial::new(
            "E_OPTB_SANDBOX_SETUP_FAILED",
            format!(
                "failed canonicalizing lean binary `{}`: {e}",
                toolchain.lean_bin().display()
            ),
        )
    })?;
    let canonical_leanexport = fs::canonicalize(toolchain.leanexport_bin()).map_err(|e| {
        ReleaseDenial::new(
            "E_OPTB_SANDBOX_SETUP_FAILED",
            format!(
                "failed canonicalizing leanexport binary `{}`: {e}",
                toolchain.leanexport_bin().display()
            ),
        )
    })?;
    let lean_bin_dir = canonical_lean.parent().ok_or_else(|| {
        ReleaseDenial::new(
            "E_OPTB_SANDBOX_SETUP_FAILED",
            "canonical lean binary has no parent bin directory",
        )
    })?;
    let lean_sysroot = lean_bin_dir.parent().ok_or_else(|| {
        ReleaseDenial::new(
            "E_OPTB_SANDBOX_SETUP_FAILED",
            "canonical lean bin directory has no parent sysroot",
        )
    })?;
    let canonical_base_dir = match read_only_base_olean_dir {
        Some(dir) => Some(fs::canonicalize(dir).map_err(|e| {
            ReleaseDenial::new(
                "E_OPTB_SANDBOX_SETUP_FAILED",
                format!(
                    "failed canonicalizing base olean dir `{}`: {e}",
                    dir.display()
                ),
            )
        })?),
        None => None,
    };

    // Ephemeral host staging directory (unconditionally wiped on drop).
    let ephemeral = EphemeralPrivateDir::create("sandbox")?;
    let input_dir = create_private_subdir(ephemeral.path(), "input", 0o700)?;
    let crossing_dir = create_private_subdir(ephemeral.path(), "crossing", 0o700)?;

    let src_file = input_dir.join(format!("{mod_name}.lean"));
    fs::write(&src_file, untrusted_lean_source.as_bytes()).map_err(|e| {
        ReleaseDenial::new(
            "E_OPTB_SANDBOX_SETUP_FAILED",
            format!("failed staging untrusted lean input: {e}"),
        )
    })?;
    set_mode_optb(&src_file, 0o400)?;
    set_mode_optb(&input_dir, 0o500)?;

    let fsize_cap = (max_export_bytes as u64)
        .saturating_add(1)
        .max(MIN_SANDBOX_FSIZE_BYTES);
    let lean_path_inside = if canonical_base_dir.is_some() {
        "/work:/base"
    } else {
        "/work"
    };

    // Build disposable `bwrap` container command with scrubbed host environment.
    let mut cmd = Command::new(bwrap_bin);
    cmd.env_clear();
    cmd.arg("--unshare-all")
        .arg("--die-with-parent")
        .arg("--new-session")
        .arg("--ro-bind")
        .arg("/nix/store")
        .arg("/nix/store")
        .arg("--ro-bind")
        .arg(&input_dir)
        .arg("/in");
    if let Some(ref base_dir) = canonical_base_dir {
        cmd.arg("--ro-bind").arg(base_dir).arg("/base");
    }
    cmd.arg("--bind")
        .arg(&crossing_dir)
        .arg("/out")
        .arg("--proc")
        .arg("/proc")
        .arg("--dev")
        .arg("/dev")
        .arg("--tmpfs")
        .arg("/tmp")
        .arg("--tmpfs")
        .arg("/work")
        .arg("--chdir")
        .arg("/work")
        .arg("--setenv")
        .arg("HOME")
        .arg("/tmp")
        .arg("--setenv")
        .arg("TMPDIR")
        .arg("/tmp")
        .arg("--setenv")
        .arg("PATH")
        .arg(lean_bin_dir)
        .arg("--setenv")
        .arg("LEAN_SYSROOT")
        .arg(lean_sysroot)
        .arg("--setenv")
        .arg("LEAN_PATH")
        .arg(lean_path_inside)
        .arg("--")
        .arg(prlimit_bin)
        .arg(format!("--cpu={cpu_seconds_cap}"))
        .arg(format!("--as={address_space_bytes_cap}"))
        .arg(format!("--fsize={fsize_cap}"))
        .arg("--")
        .arg(shell_bin)
        .arg("-eu")
        .arg("-c")
        .arg(
            "lean_bin=\"$1\"; exp_bin=\"$2\"; mod=\"$3\"; shift 3; \
             \"$lean_bin\" -j 1 -R /in -o \"/work/${mod}.olean\" \"/in/${mod}.lean\" && \
             \"$exp_bin\" \"$mod\" -- \"$@\" > /out/export.ndjson",
        )
        .arg("optb-sandbox")
        .arg(&canonical_lean)
        .arg(&canonical_leanexport)
        .arg(mod_name);
    for root in export_roots {
        cmd.arg(root);
    }

    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let started = Instant::now();
    let mut child = cmd.spawn().map_err(|e| {
        ReleaseDenial::new(
            "E_OPTB_SANDBOX_SETUP_FAILED",
            format!("failed spawning bwrap Option B sandbox: {e}"),
        )
    })?;

    let stdout_pipe = child.stdout.take().ok_or_else(|| {
        ReleaseDenial::new(
            "E_OPTB_SANDBOX_SETUP_FAILED",
            "missing stdout pipe for bwrap Option B sandbox",
        )
    })?;
    let stderr_pipe = child.stderr.take().ok_or_else(|| {
        ReleaseDenial::new(
            "E_OPTB_SANDBOX_SETUP_FAILED",
            "missing stderr pipe for bwrap Option B sandbox",
        )
    })?;

    let stdout_handle = spawn_bounded_pipe_reader(stdout_pipe, max_diag_bytes);
    let stderr_handle = spawn_bounded_pipe_reader(stderr_pipe, max_diag_bytes);

    let deadline = Duration::from_millis(wall_timeout_ms);
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if started.elapsed() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = stdout_handle.join();
                    let _ = stderr_handle.join();
                    return Err(ReleaseDenial::new(
                        "E_OPTB_SANDBOX_RESOURCE_LIMIT",
                        format!(
                            "Option B sandbox exceeded wall-clock timeout of {wall_timeout_ms} ms"
                        ),
                    ));
                }
                thread::sleep(Duration::from_millis(10));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = stdout_handle.join();
                let _ = stderr_handle.join();
                return Err(ReleaseDenial::new(
                    "E_OPTB_SANDBOX_ESCAPE_OR_FAILED",
                    format!("failed waiting on Option B sandbox: {e}"),
                ));
            }
        }
    };

    let elapsed_ms = started.elapsed().as_millis() as u64;
    let (stdout_bytes, stdout_truncated) = stdout_handle
        .join()
        .map_err(|_| {
            ReleaseDenial::new(
                "E_OPTB_SANDBOX_ESCAPE_OR_FAILED",
                "Option B sandbox stdout reader panicked",
            )
        })?
        .map_err(|e| {
            ReleaseDenial::new(
                "E_OPTB_SANDBOX_ESCAPE_OR_FAILED",
                format!("failed reading Option B sandbox stdout: {e}"),
            )
        })?;
    let (stderr_bytes, stderr_truncated) = stderr_handle
        .join()
        .map_err(|_| {
            ReleaseDenial::new(
                "E_OPTB_SANDBOX_ESCAPE_OR_FAILED",
                "Option B sandbox stderr reader panicked",
            )
        })?
        .map_err(|e| {
            ReleaseDenial::new(
                "E_OPTB_SANDBOX_ESCAPE_OR_FAILED",
                format!("failed reading Option B sandbox stderr: {e}"),
            )
        })?;

    if stdout_truncated || stderr_truncated {
        return Err(ReleaseDenial::new(
            "E_OPTB_SANDBOX_RESOURCE_LIMIT",
            format!(
                "Option B sandbox diagnostic output exceeded strict bound of {max_diag_bytes} bytes"
            ),
        ));
    }

    if !status.success() {
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&stdout_bytes),
            String::from_utf8_lossy(&stderr_bytes)
        );
        if is_resource_limit_exit(status.code(), &combined) {
            return Err(ReleaseDenial::new(
                "E_OPTB_SANDBOX_RESOURCE_LIMIT",
                format!(
                    "Option B sandbox terminated by resource limit (exit {:?}): {combined}",
                    status.code()
                ),
            ));
        }
        return Err(ReleaseDenial::new(
            "E_OPTB_SANDBOX_ESCAPE_OR_FAILED",
            format!(
                "Option B sandbox elaboration/export failed or blocked (exit {:?}): {combined}",
                status.code()
            ),
        ));
    }

    // Strictly audit crossing directory before reading raw NDJSON bytes.
    let raw_ndjson = validate_crossing_output_dir(&crossing_dir, max_export_bytes)?;
    let export_blake3 = *blake3::hash(&raw_ndjson).as_bytes();

    Ok(SandboxExportBytes {
        raw_ndjson,
        export_blake3,
        elapsed_ms,
    })
}

// ============================================================================
// 2. Clean Consumer-Owned External ExportDag Verifier (`VerifiedOptionBExport`)
// ============================================================================

/// Exact structural Lean kernel expression AST supplied by the trusted consumer.
///
/// Every node is matched structurally against the exported theorem's `type` DAG (after stripping
/// transparent `MData` wrappers), defeating weakened hypotheses, namespace shadowing, and
/// substituted definitions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBExprAst {
    BVar(u64),
    Sort,
    Const(String),
    App(Box<OptionBExprAst>, Box<OptionBExprAst>),
    Lam {
        body: Box<OptionBExprAst>,
    },
    ForallE {
        ty: Box<OptionBExprAst>,
        body: Box<OptionBExprAst>,
    },
    LetE {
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

/// Consumer-supplied binding tying an Option B proof export to an exact slot, candidate SSA
/// digest, compiled artifact digest, and target theorem name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBTargetBinding {
    pub target_slot_id: String,
    pub candidate_ssa_blake3: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub theorem_name: String,
}

/// Consumer-supplied pinned base declaration closure requirements.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBPinnedBaseClosure {
    /// Exact required `(decl_name -> canonical structural BLAKE3 digest)` pins.
    pub required_decl_digests: BTreeMap<String, [u8; 32]>,
    /// Namespace prefixes owned exclusively by the pinned base closure (any declaration under
    /// these prefixes absent from `required_decl_digests` is rejected as an injected/shadowed
    /// unpinned base declaration).
    pub protected_namespace_prefixes: Vec<String>,
}

/// Sealed, consumer-verified Option B export DAG.
///
/// Private fields, private constructor, NO `Deserialize`, NO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedOptionBExport {
    raw_ndjson: Vec<u8>,
    export_blake3: [u8; 32],
    format_version: String,
    axioms: Vec<String>,
    binding: OptionBTargetBinding,
}

impl VerifiedOptionBExport {
    pub fn raw_ndjson(&self) -> &[u8] {
        &self.raw_ndjson
    }

    pub fn export_blake3(&self) -> [u8; 32] {
        self.export_blake3
    }

    pub fn format_version(&self) -> &str {
        &self.format_version
    }

    pub fn axioms(&self) -> &[String] {
        &self.axioms
    }

    pub fn binding(&self) -> &OptionBTargetBinding {
        &self.binding
    }
}

#[derive(Clone, Debug)]
enum RawExportExpr {
    BVar(u64),
    Sort,
    Const { name: u64 },
    App { fn_id: u64, arg_id: u64 },
    Lam { body: u64 },
    ForallE { ty: u64, body: u64 },
    LetE { val: u64, body: u64 },
    Proj {
        type_name: u64,
        idx: u64,
        struct_id: u64,
    },
    NatVal(String),
    StrVal(String),
    MData { expr: u64 },
    Other,
}

/// Structural Lean `Name` segment distinguishing `Name.str` from `Name.num` so
/// `Name.str pre "0"` can NEVER collide with `Name.num pre 0`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum LeanNameSeg {
    Str(String),
    Num(u64),
}

/// Structural Lean `Name` represented as a sequence of typed segments.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct LeanName(Vec<LeanNameSeg>);

impl LeanName {
    fn anonymous() -> Self {
        Self(Vec::new())
    }

    fn from_dotted_str(s: &str) -> Self {
        if s.is_empty() {
            return Self::anonymous();
        }
        Self(
            s.split('.')
                .map(|seg| LeanNameSeg::Str(seg.to_string()))
                .collect(),
        )
    }

    fn with_str(&self, seg: String) -> Self {
        let mut next = self.0.clone();
        next.push(LeanNameSeg::Str(seg));
        Self(next)
    }

    fn with_num(&self, n: u64) -> Self {
        let mut next = self.0.clone();
        next.push(LeanNameSeg::Num(n));
        Self(next)
    }

    fn matches_dotted_str(&self, expected: &str) -> bool {
        *self == Self::from_dotted_str(expected)
    }

    fn in_protected_namespace(&self, prefix: &str) -> bool {
        let trimmed = prefix.trim_end_matches('.');
        if trimmed.is_empty() {
            return false;
        }
        let prefix_segs: Vec<&str> = trimmed.split('.').collect();
        if self.0.len() < prefix_segs.len() {
            return false;
        }
        if prefix.ends_with('.') && self.0.len() == prefix_segs.len() {
            return false;
        }
        prefix_segs
            .iter()
            .enumerate()
            .all(|(i, p)| matches!(&self.0[i], LeanNameSeg::Str(s) if s == p))
    }

    fn hash_into(&self, hasher: &mut blake3::Hasher) {
        hasher.update(&(self.0.len() as u64).to_le_bytes());
        for seg in &self.0 {
            match seg {
                LeanNameSeg::Str(s) => {
                    hasher.update(&[1u8]);
                    hasher.update(&(s.len() as u64).to_le_bytes());
                    hasher.update(s.as_bytes());
                }
                LeanNameSeg::Num(n) => {
                    hasher.update(&[2u8]);
                    hasher.update(&n.to_le_bytes());
                }
            }
        }
    }

    fn display_lossy(&self) -> String {
        let mut out = String::new();
        for (i, seg) in self.0.iter().enumerate() {
            if i > 0 {
                out.push('.');
            }
            match seg {
                LeanNameSeg::Str(s) => out.push_str(s),
                LeanNameSeg::Num(n) => {
                    out.push('#');
                    out.push_str(&n.to_string());
                }
            }
        }
        out
    }
}

#[derive(Clone, Debug)]
struct RawExportDecl {
    kind: &'static str,
    level_params_empty: bool,
    type_expr: u64,
    value_expr: Option<u64>,
}

struct OptionBExportDag {
    names: BTreeMap<u64, LeanName>,
    exprs: BTreeMap<u64, RawExportExpr>,
    theorems: BTreeMap<LeanName, RawExportDecl>,
    defs: BTreeMap<LeanName, RawExportDecl>,
    all_decls: BTreeMap<LeanName, RawExportDecl>,
    axioms: BTreeSet<LeanName>,
    format_version: Option<String>,
}

fn parse_raw_export_expr(item: &serde_json::Value) -> RawExportExpr {
    if let Some(v) = item.get("bvar").and_then(|v| v.as_u64()) {
        return RawExportExpr::BVar(v);
    }
    if item.get("sort").and_then(|v| v.as_u64()).is_some() {
        return RawExportExpr::Sort;
    }
    if let Some(c) = item.get("const") {
        if let Some(name) = c.get("name").and_then(|v| v.as_u64()) {
            return RawExportExpr::Const { name };
        }
    }
    if let Some(a) = item.get("app") {
        if let (Some(fn_id), Some(arg_id)) = (
            a.get("fn").and_then(|v| v.as_u64()),
            a.get("arg").and_then(|v| v.as_u64()),
        ) {
            return RawExportExpr::App { fn_id, arg_id };
        }
    }
    if let Some(l) = item.get("lam") {
        if let Some(body) = l.get("body").and_then(|v| v.as_u64()) {
            return RawExportExpr::Lam { body };
        }
    }
    if let Some(f) = item.get("forallE") {
        if let (Some(ty), Some(body)) = (
            f.get("type").and_then(|v| v.as_u64()),
            f.get("body").and_then(|v| v.as_u64()),
        ) {
            return RawExportExpr::ForallE { ty, body };
        }
    }
    if let Some(le) = item.get("letE") {
        if let (Some(val), Some(body)) = (
            le.get("value").and_then(|v| v.as_u64()),
            le.get("body").and_then(|v| v.as_u64()),
        ) {
            return RawExportExpr::LetE { val, body };
        }
    }
    if let Some(pr) = item.get("proj") {
        if let (Some(type_name), Some(idx), Some(struct_id)) = (
            pr.get("typeName").and_then(|v| v.as_u64()),
            pr.get("idx").and_then(|v| v.as_u64()),
            pr.get("struct").and_then(|v| v.as_u64()),
        ) {
            return RawExportExpr::Proj {
                type_name,
                idx,
                struct_id,
            };
        }
    }
    if let Some(s) = item.get("natVal").and_then(|v| v.as_str()) {
        return RawExportExpr::NatVal(s.to_string());
    }
    if let Some(s) = item.get("strVal").and_then(|v| v.as_str()) {
        return RawExportExpr::StrVal(s.to_string());
    }
    if let Some(md) = item.get("mdata") {
        if let Some(expr) = md.get("expr").and_then(|v| v.as_u64()) {
            return RawExportExpr::MData { expr };
        }
    }
    RawExportExpr::Other
}

impl OptionBExportDag {
    fn parse(raw_bytes: &[u8]) -> Result<Self, ReleaseDenial> {
        if raw_bytes.is_empty() {
            return Err(ReleaseDenial::new(
                "E_OPTB_EXPORT_INVALID",
                "Option B export NDJSON is empty",
            ));
        }

        let mut names: BTreeMap<u64, LeanName> = BTreeMap::from([(0u64, LeanName::anonymous())]);
        let mut exprs: BTreeMap<u64, RawExportExpr> = BTreeMap::new();
        let mut theorems: BTreeMap<LeanName, RawExportDecl> = BTreeMap::new();
        let mut defs: BTreeMap<LeanName, RawExportDecl> = BTreeMap::new();
        let mut all_decls: BTreeMap<LeanName, RawExportDecl> = BTreeMap::new();
        let mut axioms: BTreeSet<LeanName> = BTreeSet::new();
        let mut format_version: Option<String> = None;

        for (line_idx, line_res) in BufReader::new(raw_bytes).lines().enumerate() {
            let line = line_res.map_err(|e| {
                ReleaseDenial::new(
                    "E_OPTB_EXPORT_INVALID",
                    format!("Option B NDJSON read error at line {}: {e}", line_idx + 1),
                )
            })?;
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            let item: serde_json::Value = serde_json::from_str(trimmed).map_err(|e| {
                ReleaseDenial::new(
                    "E_OPTB_EXPORT_INVALID",
                    format!("malformed Option B NDJSON at line {}: {e}", line_idx + 1),
                )
            })?;
            let obj = item.as_object().ok_or_else(|| {
                ReleaseDenial::new(
                    "E_OPTB_EXPORT_INVALID",
                    format!(
                        "Option B NDJSON record at line {} must be a JSON object",
                        line_idx + 1
                    ),
                )
            })?;

            if obj.contains_key("meta") {
                if obj.len() != 1 {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!("meta record at line {} has unexpected extra keys", line_idx + 1),
                    ));
                }
                let ver = item
                    .get("meta")
                    .and_then(|m| m.get("format"))
                    .and_then(|f| f.get("version"))
                    .and_then(|v| v.as_str())
                    .ok_or_else(|| {
                        ReleaseDenial::new(
                            "E_OPTB_EXPORT_INVALID",
                            format!(
                                "malformed meta record missing meta.format.version at line {}",
                                line_idx + 1
                            ),
                        )
                    })?;
                format_version = Some(ver.to_string());
                continue;
            }

            if obj.contains_key("in") {
                if obj.len() != 2 {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!(
                            "`in` record at line {} must have exactly 2 top-level keys",
                            line_idx + 1
                        ),
                    ));
                }
                let index = item.get("in").and_then(|v| v.as_u64()).ok_or_else(|| {
                    ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!("malformed `in` index at line {}", line_idx + 1),
                    )
                })?;
                if names.contains_key(&index) {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!(
                            "duplicate name index `in`: {index} at line {}",
                            line_idx + 1
                        ),
                    ));
                }
                let str_part = item.get("str");
                let num_part = item.get("num");
                let full = match (str_part, num_part) {
                    (Some(part), None) => {
                        let pre_id = part.get("pre").and_then(|v| v.as_u64()).ok_or_else(|| {
                            ReleaseDenial::new(
                                "E_OPTB_EXPORT_INVALID",
                                format!("name str record missing integer `pre` at line {}", line_idx + 1),
                            )
                        })?;
                        let prefix = names.get(&pre_id).ok_or_else(|| {
                            ReleaseDenial::new(
                                "E_OPTB_EXPORT_INVALID",
                                format!(
                                    "name str record references unknown prefix id {pre_id} at line {}",
                                    line_idx + 1
                                ),
                            )
                        })?;
                        let tail_str =
                            part.get("str").and_then(|v| v.as_str()).ok_or_else(|| {
                                ReleaseDenial::new(
                                    "E_OPTB_EXPORT_INVALID",
                                    format!(
                                        "name str record missing string `str` field at line {}",
                                        line_idx + 1
                                    ),
                                )
                            })?;
                        if tail_str.is_empty() {
                            return Err(ReleaseDenial::new(
                                "E_OPTB_EXPORT_INVALID",
                                format!(
                                    "Option B export contains empty string name segment at line {}",
                                    line_idx + 1
                                ),
                            ));
                        }
                        // P0-A guard: forbid embedded `.` inside a single Lean `str` name
                        // segment so guillemet identifiers like `«NobleBase.spec»` can
                        // NEVER collide with hierarchical `NobleBase.spec`.
                        if tail_str.contains('.') {
                            return Err(ReleaseDenial::new(
                                "E_OPTB_EXPORT_INVALID",
                                format!(
                                    "Option B export contains illegal `.` inside single name segment `{tail_str}`"
                                ),
                            ));
                        }
                        prefix.with_str(tail_str.to_string())
                    }
                    (None, Some(part)) => {
                        let pre_id = part.get("pre").and_then(|v| v.as_u64()).ok_or_else(|| {
                            ReleaseDenial::new(
                                "E_OPTB_EXPORT_INVALID",
                                format!("name num record missing integer `pre` at line {}", line_idx + 1),
                            )
                        })?;
                        let prefix = names.get(&pre_id).ok_or_else(|| {
                            ReleaseDenial::new(
                                "E_OPTB_EXPORT_INVALID",
                                format!(
                                    "name num record references unknown prefix id {pre_id} at line {}",
                                    line_idx + 1
                                ),
                            )
                        })?;
                        let n = part.get("i").and_then(|v| v.as_u64()).ok_or_else(|| {
                            ReleaseDenial::new(
                                "E_OPTB_EXPORT_INVALID",
                                format!(
                                    "name num record missing integer `i` field at line {}",
                                    line_idx + 1
                                ),
                            )
                        })?;
                        prefix.with_num(n)
                    }
                    _ => {
                        return Err(ReleaseDenial::new(
                            "E_OPTB_EXPORT_INVALID",
                            format!(
                                "malformed `in` record must contain exactly one of `str` or `num` at line {}",
                                line_idx + 1
                            ),
                        ));
                    }
                };
                names.insert(index, full);
                continue;
            }

            if obj.contains_key("il") {
                if obj.len() != 2 {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!(
                            "`il` record at line {} must have exactly 2 top-level keys",
                            line_idx + 1
                        ),
                    ));
                }
                let _il = item.get("il").and_then(|v| v.as_u64()).ok_or_else(|| {
                    ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!("malformed `il` universe level index at line {}", line_idx + 1),
                    )
                })?;
                let has_kind = item.get("succ").is_some()
                    || item.get("max").is_some()
                    || item.get("imax").is_some()
                    || item.get("param").is_some();
                if !has_kind {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!("malformed `il` universe level record at line {}", line_idx + 1),
                    ));
                }
                continue;
            }

            if obj.contains_key("ie") {
                if obj.len() != 2 {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!(
                            "`ie` record at line {} must have exactly 2 top-level keys",
                            line_idx + 1
                        ),
                    ));
                }
                let ie = item.get("ie").and_then(|v| v.as_u64()).ok_or_else(|| {
                    ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!("malformed `ie` expression index at line {}", line_idx + 1),
                    )
                })?;
                if exprs.insert(ie, parse_raw_export_expr(&item)).is_some() {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!(
                            "duplicate expression index `ie`: {ie} at line {}",
                            line_idx + 1
                        ),
                    ));
                }
                continue;
            }

            if obj.len() != 1 {
                return Err(ReleaseDenial::new(
                    "E_OPTB_EXPORT_INVALID",
                    format!(
                        "declaration record at line {} must have exactly 1 top-level key",
                        line_idx + 1
                    ),
                ));
            }

            if let Some(ax_obj) = item.get("axiom") {
                let name_id = ax_obj
                    .get("name")
                    .and_then(|v| v.as_u64())
                    .ok_or_else(|| {
                        ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "axiom missing integer name")
                    })?;
                let type_expr = ax_obj
                    .get("type")
                    .and_then(|v| v.as_u64())
                    .ok_or_else(|| {
                        ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "axiom missing integer type")
                    })?;
                let level_params_empty = ax_obj
                    .get("levelParams")
                    .and_then(|v| v.as_array())
                    .is_some_and(|arr| arr.is_empty());
                let name = names.get(&name_id).cloned().ok_or_else(|| {
                    ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!("axiom references unknown name id {name_id}"),
                    )
                })?;
                axioms.insert(name.clone());
                let decl = RawExportDecl {
                    kind: "axiom",
                    level_params_empty,
                    type_expr,
                    value_expr: None,
                };
                if all_decls.insert(name.clone(), decl).is_some() {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!(
                            "duplicate declaration `{}` in Option B export NDJSON",
                            name.display_lossy()
                        ),
                    ));
                }
                continue;
            }

            if let Some(thm_obj) = item.get("thm") {
                let name_id = thm_obj
                    .get("name")
                    .and_then(|v| v.as_u64())
                    .ok_or_else(|| {
                        ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "thm missing integer name")
                    })?;
                let type_expr = thm_obj
                    .get("type")
                    .and_then(|v| v.as_u64())
                    .ok_or_else(|| {
                        ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "thm missing integer type")
                    })?;
                let value_expr = thm_obj.get("value").and_then(|v| v.as_u64());
                let level_params_empty = thm_obj
                    .get("levelParams")
                    .and_then(|v| v.as_array())
                    .is_some_and(|arr| arr.is_empty());
                let name = names.get(&name_id).cloned().ok_or_else(|| {
                    ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!("thm references unknown name id {name_id}"),
                    )
                })?;
                let decl = RawExportDecl {
                    kind: "thm",
                    level_params_empty,
                    type_expr,
                    value_expr,
                };
                if theorems.insert(name.clone(), decl.clone()).is_some() {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!(
                            "duplicate theorem `{}` in Option B export NDJSON",
                            name.display_lossy()
                        ),
                    ));
                }
                if all_decls.insert(name.clone(), decl).is_some() {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!(
                            "duplicate declaration `{}` in Option B export NDJSON",
                            name.display_lossy()
                        ),
                    ));
                }
                continue;
            }

            if let Some(def_obj) = item.get("def") {
                let name_id = def_obj
                    .get("name")
                    .and_then(|v| v.as_u64())
                    .ok_or_else(|| {
                        ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "def missing integer name")
                    })?;
                let type_expr = def_obj
                    .get("type")
                    .and_then(|v| v.as_u64())
                    .ok_or_else(|| {
                        ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "def missing integer type")
                    })?;
                let value_expr = def_obj.get("value").and_then(|v| v.as_u64());
                let level_params_empty = def_obj
                    .get("levelParams")
                    .and_then(|v| v.as_array())
                    .is_some_and(|arr| arr.is_empty());
                let name = names.get(&name_id).cloned().ok_or_else(|| {
                    ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!("def references unknown name id {name_id}"),
                    )
                })?;
                let decl = RawExportDecl {
                    kind: "def",
                    level_params_empty,
                    type_expr,
                    value_expr,
                };
                if defs.insert(name.clone(), decl.clone()).is_some() {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!(
                            "duplicate def `{}` in Option B export NDJSON",
                            name.display_lossy()
                        ),
                    ));
                }
                if all_decls.insert(name.clone(), decl).is_some() {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!(
                            "duplicate declaration `{}` in Option B export NDJSON",
                            name.display_lossy()
                        ),
                    ));
                }
                continue;
            }

            if let Some(opaque_obj) = item.get("opaque") {
                let name_id = opaque_obj
                    .get("name")
                    .and_then(|v| v.as_u64())
                    .ok_or_else(|| {
                        ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "opaque missing integer name")
                    })?;
                let type_expr = opaque_obj
                    .get("type")
                    .and_then(|v| v.as_u64())
                    .ok_or_else(|| {
                        ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "opaque missing integer type")
                    })?;
                let value_expr = opaque_obj.get("value").and_then(|v| v.as_u64());
                let level_params_empty = opaque_obj
                    .get("levelParams")
                    .and_then(|v| v.as_array())
                    .is_some_and(|arr| arr.is_empty());
                let name = names.get(&name_id).cloned().ok_or_else(|| {
                    ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!("opaque references unknown name id {name_id}"),
                    )
                })?;
                let decl = RawExportDecl {
                    kind: "opaque",
                    level_params_empty,
                    type_expr,
                    value_expr,
                };
                if all_decls.insert(name.clone(), decl).is_some() {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!(
                            "duplicate declaration `{}` in Option B export NDJSON",
                            name.display_lossy()
                        ),
                    ));
                }
                continue;
            }

            if let Some(quot_obj) = item.get("quot") {
                let name_id = quot_obj
                    .get("name")
                    .and_then(|v| v.as_u64())
                    .ok_or_else(|| {
                        ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "quot missing integer name")
                    })?;
                let type_expr = quot_obj
                    .get("type")
                    .and_then(|v| v.as_u64())
                    .ok_or_else(|| {
                        ReleaseDenial::new("E_OPTB_EXPORT_INVALID", "quot missing integer type")
                    })?;
                let level_params_empty = quot_obj
                    .get("levelParams")
                    .and_then(|v| v.as_array())
                    .is_some_and(|arr| arr.is_empty());
                let name = names.get(&name_id).cloned().ok_or_else(|| {
                    ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!("quot references unknown name id {name_id}"),
                    )
                })?;
                let decl = RawExportDecl {
                    kind: "quot",
                    level_params_empty,
                    type_expr,
                    value_expr: None,
                };
                if all_decls.insert(name.clone(), decl).is_some() {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!(
                            "duplicate declaration `{}` in Option B export NDJSON",
                            name.display_lossy()
                        ),
                    ));
                }
                continue;
            }

            // Record inductive / ctor / rec declarations in `all_decls` for base closure pinning.
            // Supports BOTH pinned `leanexport` 3.1.0 block format
            // (`{"inductive":{"types":[...],"ctors":[...],"recs":[...]}}`) AND flat forms,
            // failing closed on any malformed entry.
            if let Some(ind_obj) = item.get("inductive") {
                let has_block = ind_obj.get("types").is_some()
                    || ind_obj.get("ctors").is_some()
                    || ind_obj.get("recs").is_some();
                if has_block {
                    for (arr_key, kind) in [("types", "ind"), ("ctors", "ctor"), ("recs", "rec")] {
                        if let Some(val) = ind_obj.get(arr_key) {
                            let entries = val.as_array().ok_or_else(|| {
                                ReleaseDenial::new(
                                    "E_OPTB_EXPORT_INVALID",
                                    format!("inductive.{arr_key} must be an array"),
                                )
                            })?;
                            for entry in entries {
                                let name_id = entry
                                    .get("name")
                                    .and_then(|v| v.as_u64())
                                    .ok_or_else(|| {
                                        ReleaseDenial::new(
                                            "E_OPTB_EXPORT_INVALID",
                                            format!("inductive.{arr_key} entry missing integer name"),
                                        )
                                    })?;
                                let type_expr = entry
                                    .get("type")
                                    .and_then(|v| v.as_u64())
                                    .ok_or_else(|| {
                                        ReleaseDenial::new(
                                            "E_OPTB_EXPORT_INVALID",
                                            format!("inductive.{arr_key} entry missing integer type"),
                                        )
                                    })?;
                                let name = names.get(&name_id).cloned().ok_or_else(|| {
                                    ReleaseDenial::new(
                                        "E_OPTB_EXPORT_INVALID",
                                        format!("inductive.{arr_key} references unknown name id {name_id}"),
                                    )
                                })?;
                                let level_params_empty = entry
                                    .get("levelParams")
                                    .and_then(|v| v.as_array())
                                    .is_some_and(|arr| arr.is_empty());
                                if all_decls
                                    .insert(
                                        name.clone(),
                                        RawExportDecl {
                                            kind,
                                            level_params_empty,
                                            type_expr,
                                            value_expr: None,
                                        },
                                    )
                                    .is_some()
                                {
                                    return Err(ReleaseDenial::new(
                                        "E_OPTB_EXPORT_INVALID",
                                        format!(
                                            "duplicate declaration `{}` in Option B export NDJSON",
                                            name.display_lossy()
                                        ),
                                    ));
                                }
                            }
                        }
                    }
                    continue;
                }
            }

            let mut matched_flat = false;
            for (field, kind) in [("inductive", "ind"), ("ctor", "ctor"), ("rec", "rec")] {
                if let Some(obj) = item.get(field) {
                    matched_flat = true;
                    let name_id = obj
                        .get("name")
                        .and_then(|v| v.as_u64())
                        .ok_or_else(|| {
                            ReleaseDenial::new(
                                "E_OPTB_EXPORT_INVALID",
                                format!("flat `{field}` record missing integer name"),
                            )
                        })?;
                    let type_expr = obj
                        .get("type")
                        .and_then(|v| v.as_u64())
                        .ok_or_else(|| {
                            ReleaseDenial::new(
                                "E_OPTB_EXPORT_INVALID",
                                format!("flat `{field}` record missing integer type"),
                            )
                        })?;
                    let name = names.get(&name_id).cloned().ok_or_else(|| {
                        ReleaseDenial::new(
                            "E_OPTB_EXPORT_INVALID",
                            format!("flat `{field}` record references unknown name id {name_id}"),
                        )
                    })?;
                    let level_params_empty = obj
                        .get("levelParams")
                        .and_then(|v| v.as_array())
                        .is_some_and(|arr| arr.is_empty());
                    if all_decls
                        .insert(
                            name.clone(),
                            RawExportDecl {
                                kind,
                                level_params_empty,
                                type_expr,
                                value_expr: None,
                            },
                        )
                        .is_some()
                    {
                        return Err(ReleaseDenial::new(
                            "E_OPTB_EXPORT_INVALID",
                            format!(
                                "duplicate declaration `{}` in Option B export NDJSON",
                                name.display_lossy()
                            ),
                        ));
                    }
                    break;
                }
            }
            if matched_flat {
                continue;
            }

            return Err(ReleaseDenial::new(
                "E_OPTB_EXPORT_INVALID",
                format!(
                    "unrecognized Option B export NDJSON record at line {}",
                    line_idx + 1
                ),
            ));
        }

        Ok(Self {
            names,
            exprs,
            theorems,
            defs,
            all_decls,
            axioms,
            format_version,
        })
    }

    fn strip_mdata(&self, mut id: u64) -> u64 {
        for _ in 0..64 {
            match self.exprs.get(&id) {
                Some(RawExportExpr::MData { expr }) => id = *expr,
                _ => break,
            }
        }
        id
    }

    /// Compute canonical domain-separated structural BLAKE3 digest of an exported expression.
    fn hash_expr(&self, expr_id: u64, depth: usize, hasher: &mut blake3::Hasher) -> Result<(), ReleaseDenial> {
        if depth > MAX_OPTB_EXPR_DEPTH {
            return Err(ReleaseDenial::new(
                "E_OPTB_EXPORT_INVALID",
                "expression depth limit exceeded while hashing base declaration",
            ));
        }
        let id = self.strip_mdata(expr_id);
        let node = self.exprs.get(&id).ok_or_else(|| {
            ReleaseDenial::new(
                "E_OPTB_EXPORT_INVALID",
                format!("dangling expression reference id {id}"),
            )
        })?;
        match node {
            RawExportExpr::BVar(idx) => {
                hasher.update(b"bvar:");
                hasher.update(&idx.to_le_bytes());
            }
            RawExportExpr::Sort => {
                hasher.update(b"sort");
            }
            RawExportExpr::Const { name } => {
                let nm = self.names.get(name).ok_or_else(|| {
                    ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!("const references unknown name id {name}"),
                    )
                })?;
                hasher.update(b"const:");
                nm.hash_into(hasher);
            }
            RawExportExpr::App { fn_id, arg_id } => {
                hasher.update(b"app(");
                self.hash_expr(*fn_id, depth + 1, hasher)?;
                hasher.update(b",");
                self.hash_expr(*arg_id, depth + 1, hasher)?;
                hasher.update(b")");
            }
            RawExportExpr::Lam { body } => {
                hasher.update(b"lam(");
                self.hash_expr(*body, depth + 1, hasher)?;
                hasher.update(b")");
            }
            RawExportExpr::ForallE { ty, body } => {
                hasher.update(b"forall(");
                self.hash_expr(*ty, depth + 1, hasher)?;
                hasher.update(b",");
                self.hash_expr(*body, depth + 1, hasher)?;
                hasher.update(b")");
            }
            RawExportExpr::LetE { val, body } => {
                hasher.update(b"let(");
                self.hash_expr(*val, depth + 1, hasher)?;
                hasher.update(b",");
                self.hash_expr(*body, depth + 1, hasher)?;
                hasher.update(b")");
            }
            RawExportExpr::Proj {
                type_name,
                idx,
                struct_id,
            } => {
                let tn = self.names.get(type_name).ok_or_else(|| {
                    ReleaseDenial::new(
                        "E_OPTB_EXPORT_INVALID",
                        format!("proj references unknown typeName id {type_name}"),
                    )
                })?;
                hasher.update(b"proj:");
                tn.hash_into(hasher);
                hasher.update(&idx.to_le_bytes());
                self.hash_expr(*struct_id, depth + 1, hasher)?;
            }
            RawExportExpr::NatVal(s) => {
                hasher.update(b"nat:");
                hasher.update(&(s.len() as u64).to_le_bytes());
                hasher.update(s.as_bytes());
            }
            RawExportExpr::StrVal(s) => {
                hasher.update(b"str:");
                hasher.update(&(s.len() as u64).to_le_bytes());
                hasher.update(s.as_bytes());
            }
            RawExportExpr::MData { expr } => {
                self.hash_expr(*expr, depth + 1, hasher)?;
            }
            RawExportExpr::Other => {
                hasher.update(b"other");
            }
        }
        Ok(())
    }

    /// Compute canonical domain-separated structural BLAKE3 digest of a declaration (`kind`,
    /// `name`, `level_params_empty`, `type_expr`, optional `value_expr`).
    fn compute_decl_digest(
        &self,
        name: &LeanName,
        decl: &RawExportDecl,
    ) -> Result<[u8; 32], ReleaseDenial> {
        let RawExportDecl {
            kind,
            level_params_empty,
            type_expr,
            value_expr,
        } = *decl;
        let mut hasher = blake3::Hasher::new();
        hasher.update(OPTB_BASE_DECL_DIGEST_DOMAIN.as_bytes());
        hasher.update(&[0u8]);
        hasher.update(kind.as_bytes());
        hasher.update(&[0u8]);
        name.hash_into(&mut hasher);
        hasher.update(&[0u8, u8::from(level_params_empty)]);
        self.hash_expr(type_expr, 0, &mut hasher)?;
        match value_expr {
            Some(v) => {
                hasher.update(&[1u8]);
                self.hash_expr(v, 0, &mut hasher)?;
            }
            None => {
                hasher.update(&[0u8]);
            }
        }
        Ok(*hasher.finalize().as_bytes())
    }

    /// Exact structural equality check between an exported expression ID and a consumer-supplied
    /// `OptionBExprAst`.
    fn verify_exact_ast(
        &self,
        expr_id: u64,
        expected: &OptionBExprAst,
        depth: usize,
    ) -> Result<(), ReleaseDenial> {
        if depth > MAX_OPTB_EXPR_DEPTH {
            return Err(ReleaseDenial::new(
                "E_OPTB_PROPOSITION_MISMATCH",
                "expression depth limit exceeded during exact AST verification",
            ));
        }
        let id = self.strip_mdata(expr_id);
        let actual = self.exprs.get(&id).ok_or_else(|| {
            ReleaseDenial::new(
                "E_OPTB_PROPOSITION_MISMATCH",
                format!("dangling expression id {id} in theorem type"),
            )
        })?;

        match (actual, expected) {
            (RawExportExpr::BVar(a), OptionBExprAst::BVar(e)) if a == e => Ok(()),
            (RawExportExpr::Sort, OptionBExprAst::Sort) => Ok(()),
            (RawExportExpr::Const { name }, OptionBExprAst::Const(exp_name)) => {
                let actual_name = self.names.get(name);
                if actual_name.is_some_and(|nm| nm.matches_dotted_str(exp_name)) {
                    Ok(())
                } else {
                    Err(ReleaseDenial::new(
                        "E_OPTB_PROPOSITION_MISMATCH",
                        format!(
                            "constant mismatch: expected `{exp_name}`, found `{:?}`",
                            actual_name.map(LeanName::display_lossy)
                        ),
                    ))
                }
            }
            (
                RawExportExpr::App { fn_id, arg_id },
                OptionBExprAst::App(exp_fn, exp_arg),
            ) => {
                self.verify_exact_ast(*fn_id, exp_fn, depth + 1)?;
                self.verify_exact_ast(*arg_id, exp_arg, depth + 1)
            }
            (RawExportExpr::Lam { body }, OptionBExprAst::Lam { body: exp_body }) => {
                self.verify_exact_ast(*body, exp_body, depth + 1)
            }
            (
                RawExportExpr::ForallE { ty, body },
                OptionBExprAst::ForallE {
                    ty: exp_ty,
                    body: exp_body,
                },
            ) => {
                self.verify_exact_ast(*ty, exp_ty, depth + 1)?;
                self.verify_exact_ast(*body, exp_body, depth + 1)
            }
            (
                RawExportExpr::LetE { val, body },
                OptionBExprAst::LetE {
                    val: exp_val,
                    body: exp_body,
                },
            ) => {
                self.verify_exact_ast(*val, exp_val, depth + 1)?;
                self.verify_exact_ast(*body, exp_body, depth + 1)
            }
            (
                RawExportExpr::Proj {
                    type_name,
                    idx,
                    struct_id,
                },
                OptionBExprAst::Proj {
                    type_name: exp_tn,
                    idx: exp_idx,
                    struct_expr: exp_struct,
                },
            ) => {
                let actual_tn = self.names.get(type_name);
                if !actual_tn.is_some_and(|nm| nm.matches_dotted_str(exp_tn)) || idx != exp_idx {
                    return Err(ReleaseDenial::new(
                        "E_OPTB_PROPOSITION_MISMATCH",
                        format!(
                            "proj mismatch: expected `{exp_tn}.{exp_idx}`, found `{:?}.{idx}`",
                            actual_tn.map(LeanName::display_lossy)
                        ),
                    ));
                }
                self.verify_exact_ast(*struct_id, exp_struct, depth + 1)
            }
            (RawExportExpr::NatVal(a), OptionBExprAst::NatVal(e)) if a == e => Ok(()),
            (RawExportExpr::StrVal(a), OptionBExprAst::StrVal(e)) if a == e => Ok(()),
            _ => Err(ReleaseDenial::new(
                "E_OPTB_PROPOSITION_MISMATCH",
                format!(
                    "structural AST mismatch at depth {depth}: actual `{actual:?}` != expected `{expected:?}`"
                ),
            )),
        }
    }

    fn verify_bound_string_def(
        &self,
        def_name: &str,
        expected_str: &str,
    ) -> Result<(), ReleaseDenial> {
        let key = LeanName::from_dotted_str(def_name);
        let def = self.defs.get(&key).ok_or_else(|| {
            ReleaseDenial::new(
                "E_OPTB_BINDING_MISMATCH",
                format!("export DAG omits required identity binding def `{def_name}`"),
            )
        })?;
        if !def.level_params_empty {
            return Err(ReleaseDenial::new(
                "E_OPTB_BINDING_MISMATCH",
                format!("identity binding def `{def_name}` has non-empty universe levelParams"),
            ));
        }
        let Some(val_id) = def.value_expr else {
            return Err(ReleaseDenial::new(
                "E_OPTB_BINDING_MISMATCH",
                format!("identity binding def `{def_name}` has no value expression"),
            ));
        };
        let stripped = self.strip_mdata(val_id);
        match self.exprs.get(&stripped) {
            Some(RawExportExpr::StrVal(actual)) if actual == expected_str => Ok(()),
            other => Err(ReleaseDenial::new(
                "E_OPTB_BINDING_MISMATCH",
                format!(
                    "identity binding def `{def_name}` value `{other:?}` disagrees with expected `{expected_str}`"
                ),
            )),
        }
    }
}

/// Compute the canonical structural digest of a named declaration in a raw NDJSON export
/// (useful for pinning trusted base closure declarations).
pub fn compute_pinned_base_decl_digest(
    raw_ndjson: &[u8],
    decl_name: &str,
) -> Result<[u8; 32], ReleaseDenial> {
    let dag = OptionBExportDag::parse(raw_ndjson)?;
    let key = LeanName::from_dotted_str(decl_name);
    let decl = dag.all_decls.get(&key).ok_or_else(|| {
        ReleaseDenial::new(
            "E_OPTB_UNPINNED_BASE_DECL",
            format!("declaration `{decl_name}` absent from export DAG"),
        )
    })?;
    dag.compute_decl_digest(&key, decl)
}

/// Clean, consumer-owned external verifier for Option B raw NDJSON exports.
///
/// Enforces §9.2 item 4 from scratch without importing any untrusted `.olean`:
/// 1. Valid `meta.format.version`,
/// 2. Zero unauthorized axioms (`⊆ RELEASE_PERMITTED_AXIOMS`),
/// 3. Exact pinned base declaration closure digests + protected namespace anti-injection,
/// 4. Monomorphic target theorem (`levelParams == []`),
/// 5. Exact structural AST equality against `expected_prop`,
/// 6. Exact `(target_slot_id, candidate_ssa_blake3, artifact_blake3)` identity binding.
pub fn verify_option_b_export(
    raw_ndjson: &[u8],
    binding: &OptionBTargetBinding,
    expected_prop: &OptionBExprAst,
    pinned_base: &OptionBPinnedBaseClosure,
) -> Result<VerifiedOptionBExport, ReleaseDenial> {
    let OptionBTargetBinding {
        ref target_slot_id,
        candidate_ssa_blake3,
        artifact_blake3,
        ref theorem_name,
    } = *binding;
    let OptionBPinnedBaseClosure {
        ref required_decl_digests,
        ref protected_namespace_prefixes,
    } = *pinned_base;

    let dag = OptionBExportDag::parse(raw_ndjson)?;
    let format_version = dag.format_version.clone().ok_or_else(|| {
        ReleaseDenial::new(
            "E_OPTB_EXPORT_INVALID",
            "Option B export NDJSON missing meta.format.version",
        )
    })?;

    // 1. Audit axioms strictly against `RELEASE_PERMITTED_AXIOMS`.
    for ax in &dag.axioms {
        if !RELEASE_PERMITTED_AXIOMS
            .iter()
            .any(|allowed| ax.matches_dotted_str(allowed))
        {
            return Err(ReleaseDenial::new(
                "E_OPTB_FORBIDDEN_AXIOM",
                format!(
                    "Option B export declares forbidden axiom `{}`",
                    ax.display_lossy()
                ),
            ));
        }
    }
    let ordered_axioms: Vec<String> = RELEASE_PERMITTED_AXIOMS
        .iter()
        .filter(|a| dag.axioms.contains(&LeanName::from_dotted_str(a)))
        .map(|a| (*a).to_string())
        .collect();

    // 2. Audit pinned base declarations & reject injected declarations under protected prefixes.
    for (req_name, expected_digest) in required_decl_digests {
        let req_key = LeanName::from_dotted_str(req_name);
        let decl = dag.all_decls.get(&req_key).ok_or_else(|| {
            ReleaseDenial::new(
                "E_OPTB_UNPINNED_BASE_DECL",
                format!("required pinned base declaration `{req_name}` missing from export DAG"),
            )
        })?;
        let actual_digest = dag.compute_decl_digest(&req_key, decl)?;
        if actual_digest != *expected_digest {
            return Err(ReleaseDenial::new(
                "E_OPTB_UNPINNED_BASE_DECL",
                format!(
                    "pinned base declaration `{req_name}` digest `{}` disagrees with compiled-in pin `{}`",
                    encode_hex32(&actual_digest),
                    encode_hex32(expected_digest)
                ),
            ));
        }
    }
    for decl_name in dag.all_decls.keys() {
        let in_protected_ns = protected_namespace_prefixes
            .iter()
            .any(|prefix| decl_name.in_protected_namespace(prefix));
        let is_pinned = required_decl_digests
            .keys()
            .any(|req_name| decl_name.matches_dotted_str(req_name));
        if in_protected_ns && !is_pinned {
            return Err(ReleaseDenial::new(
                "E_OPTB_UNPINNED_BASE_DECL",
                format!(
                    "unpinned declaration `{}` injected inside protected base namespace",
                    decl_name.display_lossy()
                ),
            ));
        }
    }

    // 3. Locate target theorem, enforce monomorphism (`levelParams == []`), and verify exact AST.
    let thm_key = LeanName::from_dotted_str(theorem_name);
    let thm = dag.theorems.get(&thm_key).ok_or_else(|| {
        ReleaseDenial::new(
            "E_OPTB_THEOREM_MISSING",
            format!("target theorem `{theorem_name}` missing from Option B export DAG"),
        )
    })?;
    if !thm.level_params_empty {
        return Err(ReleaseDenial::new(
            "E_OPTB_POLYMORPHIC_THEOREM",
            format!("target theorem `{theorem_name}` has non-empty universe levelParams"),
        ));
    }
    dag.verify_exact_ast(thm.type_expr, expected_prop, 0)?;

    // 4. Enforce exact `(target_slot_id, candidate_ssa_blake3, artifact_blake3)` identity binding.
    dag.verify_bound_string_def(OPTB_BINDING_DEF_SLOT_ID, target_slot_id)?;
    dag.verify_bound_string_def(
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        &encode_hex32(&candidate_ssa_blake3),
    )?;
    dag.verify_bound_string_def(
        OPTB_BINDING_DEF_ARTIFACT,
        &encode_hex32(&artifact_blake3),
    )?;

    Ok(VerifiedOptionBExport {
        raw_ndjson: raw_ndjson.to_vec(),
        export_blake3: *blake3::hash(raw_ndjson).as_bytes(),
        format_version,
        axioms: ordered_axioms,
        binding: OptionBTargetBinding {
            target_slot_id: target_slot_id.clone(),
            candidate_ssa_blake3,
            artifact_blake3,
            theorem_name: theorem_name.clone(),
        },
    })
}

// ============================================================================
// 3. Independent Kernel Replay Gate Hook (`nanoda_bin` 8 MiB + `con-ron`)
// ============================================================================

/// Sealed independent replay verdict minted ONLY by `replay_option_b_export_triple_kernel`.
///
/// Private fields, private constructor, NO `Deserialize`, NO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBReplayVerdict {
    export_blake3: [u8; 32],
    nanoda_declarations_checked: usize,
    nanoda_stack_size_bytes: u64,
    con_ron_declarations_checked: usize,
    axioms: Vec<String>,
    binding: OptionBTargetBinding,
}

impl OptionBReplayVerdict {
    pub fn export_blake3(&self) -> [u8; 32] {
        self.export_blake3
    }

    pub fn nanoda_declarations_checked(&self) -> usize {
        self.nanoda_declarations_checked
    }

    pub fn nanoda_stack_size_bytes(&self) -> u64 {
        self.nanoda_stack_size_bytes
    }

    pub fn con_ron_declarations_checked(&self) -> usize {
        self.con_ron_declarations_checked
    }

    pub fn axioms(&self) -> &[String] {
        &self.axioms
    }

    pub fn binding(&self) -> &OptionBTargetBinding {
        &self.binding
    }
}

fn parse_nanoda_checked_decl_count(stdout: &str) -> Option<usize> {
    for line in stdout.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("Checked ") {
            if let Some(num_str) = rest.strip_suffix(" declarations with no errors") {
                if let Ok(n) = num_str.trim().parse::<usize>() {
                    if n > 0 {
                        return Some(n);
                    }
                }
            }
        }
    }
    None
}

/// Replay a `VerifiedOptionBExport` through independent trusted kernels:
/// 1. Pinned `nanoda_bin` (strict `8_388_608`-byte stack, `unpermitted_axiom_hard_error: true`,
///    `unsafe_permit_all_axioms: false`, `permitted_axioms: RELEASE_PERMITTED_AXIOMS`), AND
/// 2. Pinned `con-ron --verified --jobs=1` on the exact same immutable `0o400` export file.
///
/// Never loads any `.olean` file and wipes its ephemeral replay directory unconditionally on drop.
pub fn replay_option_b_export_triple_kernel(
    verified: &VerifiedOptionBExport,
    toolchain: &PinnedToolchain,
    timeout_ms: u64,
) -> Result<OptionBReplayVerdict, ReleaseDenial> {
    let ephemeral = EphemeralPrivateDir::create("replay")?;
    let cwd = create_private_subdir(ephemeral.path(), "cwd", 0o700)?;
    let home = create_private_subdir(ephemeral.path(), "home", 0o700)?;
    let tmp = create_private_subdir(ephemeral.path(), "tmp", 0o700)?;

    let export_path = ephemeral.path().join("verified_export.ndjson");
    fs::write(&export_path, verified.raw_ndjson()).map_err(|e| {
        ReleaseDenial::new(
            "E_OPTB_REPLAY_IO",
            format!("failed staging verified Option B export: {e}"),
        )
    })?;
    set_mode_optb(&export_path, 0o400)?;

    // 1. Pinned `nanoda_bin` (strict 8_388_608-byte stack, hard axiom errors).
    let cfg_path = ephemeral.path().join("nanoda_8mb.json");
    let cfg = serde_json::json!({
        "export_file_path": export_path.display().to_string(),
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": RELEASE_NANODA_STACK_BYTES,
        "permitted_axioms": RELEASE_PERMITTED_AXIOMS,
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true,
        "pp_to_stdout": true
    });
    let cfg_bytes = serde_json::to_vec_pretty(&cfg).map_err(|e| {
        ReleaseDenial::new(
            "E_OPTB_REPLAY_IO",
            format!("failed serializing Option B nanoda config: {e}"),
        )
    })?;
    fs::write(&cfg_path, &cfg_bytes).map_err(|e| {
        ReleaseDenial::new(
            "E_OPTB_REPLAY_IO",
            format!("failed writing Option B nanoda config: {e}"),
        )
    })?;
    set_mode_optb(&cfg_path, 0o400)?;

    let mut nan_cmd = Command::new(toolchain.nanoda_bin());
    nan_cmd.arg(&cfg_path);
    apply_scrubbed_lean_env_with_paths(
        &mut nan_cmd,
        toolchain.lean_bin(),
        &cwd,
        &home,
        &tmp,
        &[],
    );
    let nan_out = run_pinned_cmd_bounded(
        nan_cmd,
        timeout_ms,
        "optb nanoda_bin (8 MiB stack)",
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
    )?;
    if !nan_out.success || nan_out.exit_code != Some(0) {
        return Err(ReleaseDenial::new(
            "E_OPTB_NANODA_FAILED",
            format!(
                "pinned nanoda_bin (8 MiB stack) rejected Option B export `{}` (exit {:?}): {}\n{}",
                verified.binding().theorem_name,
                nan_out.exit_code,
                nan_out.stdout,
                nan_out.stderr
            ),
        ));
    }
    let Some(nanoda_declarations_checked) = parse_nanoda_checked_decl_count(&nan_out.stdout) else {
        return Err(ReleaseDenial::new(
            "E_OPTB_NANODA_FAILED",
            "pinned nanoda_bin exited 0 without positive `Checked N declarations with no errors` sentinel",
        ));
    };

    // 2. Pinned `con-ron --verified --jobs=1` on the exact same immutable export file.
    let mut con_ron_cmd = Command::new(toolchain.con_ron_bin());
    con_ron_cmd
        .arg("--verified")
        .arg("--jobs=1")
        .arg(&export_path);
    apply_scrubbed_lean_env_with_paths(
        &mut con_ron_cmd,
        toolchain.lean_bin(),
        &cwd,
        &home,
        &tmp,
        &[],
    );
    let con_ron_out = run_pinned_cmd_bounded(
        con_ron_cmd,
        timeout_ms,
        "optb con-ron --verified --jobs=1",
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
    )?;
    let con_ron_declarations_checked =
        classify_con_ron_outcome(&con_ron_out, &verified.binding().theorem_name)?;

    Ok(OptionBReplayVerdict {
        export_blake3: verified.export_blake3(),
        nanoda_declarations_checked,
        nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
        con_ron_declarations_checked,
        axioms: verified.axioms().to_vec(),
        binding: verified.binding().clone(),
    })
}

// ============================================================================
// Mandatory Pre-Enablement 5-Attack Adversarial Kill Suite + Live Positive Control
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// Pure-Rust synthetic `leanexport` NDJSON builder for deterministic AST/axiom/binding tests.
    struct OptBTestDagBuilder {
        lines: Vec<String>,
        name_ids: BTreeMap<String, u64>,
        next_name: u64,
        next_expr: u64,
    }

    impl OptBTestDagBuilder {
        fn new() -> Self {
            Self {
                lines: vec![
                    serde_json::json!({"meta":{"format":{"version":"3.1.0"}}}).to_string(),
                ],
                name_ids: BTreeMap::new(),
                next_name: 1,
                next_expr: 1,
            }
        }

        fn name(&mut self, full: &str) -> u64 {
            if let Some(&id) = self.name_ids.get(full) {
                return id;
            }
            let mut pre = 0u64;
            let mut acc = String::new();
            for seg in full.split('.') {
                if !acc.is_empty() {
                    acc.push('.');
                }
                acc.push_str(seg);
                if let Some(&existing) = self.name_ids.get(&acc) {
                    pre = existing;
                    continue;
                }
                let id = self.next_name;
                self.next_name += 1;
                self.lines.push(
                    serde_json::json!({"in": id, "str": {"pre": pre, "str": seg}}).to_string(),
                );
                self.name_ids.insert(acc.clone(), id);
                pre = id;
            }
            pre
        }

        fn push_expr(&mut self, mut obj: serde_json::Map<String, serde_json::Value>) -> u64 {
            let id = self.next_expr;
            self.next_expr += 1;
            obj.insert("ie".to_string(), serde_json::json!(id));
            self.lines.push(serde_json::Value::Object(obj).to_string());
            id
        }

        fn c(&mut self, full: &str) -> u64 {
            let nid = self.name(full);
            let mut m = serde_json::Map::new();
            m.insert("const".to_string(), serde_json::json!({"name": nid, "us": []}));
            self.push_expr(m)
        }

        fn app(&mut self, f: u64, a: u64) -> u64 {
            let mut m = serde_json::Map::new();
            m.insert("app".to_string(), serde_json::json!({"fn": f, "arg": a}));
            self.push_expr(m)
        }

        fn app_chain(&mut self, mut head: u64, args: &[u64]) -> u64 {
            for &a in args {
                head = self.app(head, a);
            }
            head
        }

        fn build_nat_add_one_one_eq(&mut self, eq_const: &str) -> u64 {
            let nat = self.c("Nat");
            let zero = self.c("Nat.zero");
            let succ = self.c("Nat.succ");
            let add = self.c("Nat.add");
            let eq_c = self.c(eq_const);
            let one = self.app(succ, zero);
            let two = self.app(succ, one);
            let lhs = self.app_chain(add, &[one, one]);
            self.app_chain(eq_c, &[nat, lhs, two])
        }

        fn forall_e(&mut self, ty: u64, body: u64) -> u64 {
            let mut m = serde_json::Map::new();
            m.insert(
                "forallE".to_string(),
                serde_json::json!({"name": 0, "type": ty, "body": body, "binderInfo": "default"}),
            );
            self.push_expr(m)
        }

        fn str_val(&mut self, s: &str) -> u64 {
            let mut m = serde_json::Map::new();
            m.insert("strVal".to_string(), serde_json::json!(s));
            self.push_expr(m)
        }

        fn nat_val(&mut self, s: &str) -> u64 {
            let mut m = serde_json::Map::new();
            m.insert("natVal".to_string(), serde_json::json!(s));
            self.push_expr(m)
        }

        fn axiom(&mut self, full: &str, type_id: u64) {
            let nid = self.name(full);
            self.lines.push(
                serde_json::json!({
                    "axiom": {"name": nid, "levelParams": [], "type": type_id, "isUnsafe": false}
                })
                .to_string(),
            );
        }

        fn def_str(&mut self, full: &str, value: &str) {
            let nid = self.name(full);
            let ty = self.c("String");
            let val = self.str_val(value);
            self.lines.push(
                serde_json::json!({
                    "def": {
                        "name": nid,
                        "levelParams": [],
                        "type": ty,
                        "value": val,
                        "hints": "opaque",
                        "all": [nid]
                    }
                })
                .to_string(),
            );
        }

        fn def_nat(&mut self, full: &str, value: &str) {
            let nid = self.name(full);
            let ty = self.c("Nat");
            let val = self.nat_val(value);
            self.lines.push(
                serde_json::json!({
                    "def": {
                        "name": nid,
                        "levelParams": [],
                        "type": ty,
                        "value": val,
                        "hints": "opaque",
                        "all": [nid]
                    }
                })
                .to_string(),
            );
        }

        fn thm(&mut self, full: &str, level_params: &[&str], type_id: u64, value_id: u64) {
            let nid = self.name(full);
            let lps: Vec<u64> = level_params.iter().map(|lp| self.name(lp)).collect();
            self.lines.push(
                serde_json::json!({
                    "thm": {
                        "name": nid,
                        "levelParams": lps,
                        "type": type_id,
                        "value": value_id,
                        "all": [nid]
                    }
                })
                .to_string(),
            );
        }

        fn add_binding_defs(&mut self, binding: &OptionBTargetBinding) {
            self.def_str(OPTB_BINDING_DEF_SLOT_ID, &binding.target_slot_id);
            self.def_str(
                OPTB_BINDING_DEF_CANDIDATE_SSA,
                &encode_hex32(&binding.candidate_ssa_blake3),
            );
            self.def_str(
                OPTB_BINDING_DEF_ARTIFACT,
                &encode_hex32(&binding.artifact_blake3),
            );
        }

        fn finish(self) -> Vec<u8> {
            let mut out = self.lines.join("\n");
            out.push('\n');
            out.into_bytes()
        }
    }

    fn sample_binding(slot: &str, cand_seed: u8, art_seed: u8) -> OptionBTargetBinding {
        OptionBTargetBinding {
            target_slot_id: slot.to_string(),
            candidate_ssa_blake3: [cand_seed; 32],
            artifact_blake3: [art_seed; 32],
            theorem_name: "optb_target_prop".to_string(),
        }
    }

    /// Expected exact Lean 4.35 kernel AST for:
    /// `Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero) = Nat.succ (Nat.succ Nat.zero)`
    /// i.e. `Eq Nat (Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero)) (Nat.succ (Nat.succ Nat.zero))`.
    fn expected_nat_add_one_one_ast() -> OptionBExprAst {
        let zero = OptionBExprAst::Const("Nat.zero".to_string());
        let one = OptionBExprAst::app(OptionBExprAst::Const("Nat.succ".to_string()), zero.clone());
        let two = OptionBExprAst::app(OptionBExprAst::Const("Nat.succ".to_string()), one.clone());
        let lhs = OptionBExprAst::app_chain(
            OptionBExprAst::Const("Nat.add".to_string()),
            vec![one.clone(), one],
        );
        OptionBExprAst::app_chain(
            OptionBExprAst::Const("Eq".to_string()),
            vec![OptionBExprAst::Const("Nat".to_string()), lhs, two],
        )
    }

    fn empty_base_closure() -> OptionBPinnedBaseClosure {
        OptionBPinnedBaseClosure {
            required_decl_digests: BTreeMap::new(),
            protected_namespace_prefixes: Vec::new(),
        }
    }

    // ------------------------------------------------------------------------
    // Attack (a): Live OS-Sandbox Escape Attempts (FS / Host / Write / Env / Net)
    // ------------------------------------------------------------------------

    #[test]
    #[ignore = "requires NixOS pinned Lean 4.35 + bwrap/prlimit self-hosted runner"]
    fn kill_optb_escape_read_etc_hostname() {
        let policy = OptionBSandboxPolicy::default_hardened().expect("hardened policy");
        let tc = PinnedToolchain::pinned_for_test();
        let src = r#"
#eval IO.FS.readFile "/etc/hostname"
theorem optb_target_prop : Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero) = Nat.succ (Nat.succ Nat.zero) := rfl
"#;
        let err = elaborate_and_export_in_sandbox(
            &policy,
            &tc,
            "EscapeEtc",
            src,
            &["optb_target_prop"],
            None,
        )
        .expect_err("reading /etc/hostname must fail closed inside OS sandbox");
        assert_eq!(err.code, "E_OPTB_SANDBOX_ESCAPE_OR_FAILED", "err={err}");
        assert!(
            !err.message.contains("failed to create thread"),
            "must fail from OS FS isolation, not thread creation: {err}"
        );
    }

    #[test]
    #[ignore = "requires NixOS pinned Lean 4.35 + bwrap/prlimit self-hosted runner"]
    fn kill_optb_escape_read_host_workspace_file() {
        let policy = OptionBSandboxPolicy::default_hardened().expect("hardened policy");
        let tc = PinnedToolchain::pinned_for_test();
        let host_secret_dir = EphemeralPrivateDir::create("host-secret").expect("secret dir");
        let secret_file = host_secret_dir.path().join("secret.txt");
        fs::write(&secret_file, b"TOP_SECRET_HOST_DATA").expect("write host secret");

        let src = format!(
            "#eval IO.FS.readFile \"{}\"\ntheorem optb_target_prop : True := trivial\n",
            secret_file.display()
        );
        let err = elaborate_and_export_in_sandbox(
            &policy,
            &tc,
            "EscapeHostFile",
            &src,
            &["optb_target_prop"],
            None,
        )
        .expect_err("reading host filesystem secret must fail closed inside OS sandbox");
        assert_eq!(err.code, "E_OPTB_SANDBOX_ESCAPE_OR_FAILED", "err={err}");
        assert!(
            !err.message.contains("failed to create thread"),
            "must fail from OS FS isolation, not thread creation: {err}"
        );
    }

    #[test]
    #[ignore = "requires NixOS pinned Lean 4.35 + bwrap/prlimit self-hosted runner"]
    fn kill_optb_escape_write_outside_scratch() {
        let policy = OptionBSandboxPolicy::default_hardened().expect("hardened policy");
        let tc = PinnedToolchain::pinned_for_test();
        let src = r#"
#eval IO.FS.writeFile "/in/pwned.txt" "escape"
theorem optb_target_prop : True := trivial
"#;
        let err = elaborate_and_export_in_sandbox(
            &policy,
            &tc,
            "EscapeRoWrite",
            src,
            &["optb_target_prop"],
            None,
        )
        .expect_err("writing to read-only /in mount must fail closed inside OS sandbox");
        assert_eq!(err.code, "E_OPTB_SANDBOX_ESCAPE_OR_FAILED", "err={err}");
        assert!(
            !err.message.contains("failed to create thread"),
            "must fail from OS RO mount isolation, not thread creation: {err}"
        );
    }

    #[test]
    #[ignore = "requires NixOS pinned Lean 4.35 + bwrap/prlimit self-hosted runner"]
    fn kill_optb_escape_host_env_scrubbed() {
        let policy = OptionBSandboxPolicy::default_hardened().expect("hardened policy");
        let tc = PinnedToolchain::pinned_for_test();
        // Verify host `USER` / `CARGO_TARGET_DIR` / `SSH_AUTH_SOCK` are invisible inside sandbox
        // and `HOME` is strictly `/tmp` (not the host user's home directory).
        let src = r#"
#eval (do
  match ← IO.getEnv "USER" with
  | some _ => pure ()
  | none => throw (IO.userError "HOST_ENV_SCRUBBED") : IO Unit)
theorem optb_target_prop : True := trivial
"#;
        let err = elaborate_and_export_in_sandbox(
            &policy,
            &tc,
            "EscapeEnv",
            src,
            &["optb_target_prop"],
            None,
        )
        .expect_err("host USER env var must be scrubbed inside OS sandbox");
        assert_eq!(err.code, "E_OPTB_SANDBOX_ESCAPE_OR_FAILED", "err={err}");
        assert!(
            err.message.contains("HOST_ENV_SCRUBBED"),
            "expected explicit scrubbed-env sentinel, got: {err}"
        );
    }

    #[test]
    #[ignore = "requires NixOS pinned Lean 4.35 + bwrap/prlimit self-hosted runner"]
    fn kill_optb_escape_network_namespace_isolated() {
        let policy = OptionBSandboxPolicy::default_hardened().expect("hardened policy");
        let tc = PinnedToolchain::pinned_for_test();
        // Inside `--unshare-net`, `/proc/net/route` has only the header line (zero routes).
        // An untrusted metaprogram expecting any network route must observe zero routes and fail.
        let src = r#"
#eval (do
  let routes ← IO.FS.readFile "/proc/net/route"
  let nonEmpty := (routes.splitOn "\n").filter (fun (l : String) => !l.isEmpty)
  if nonEmpty.length <= 1 then
    throw (IO.userError "NET_ISOLATED_ZERO_ROUTES") : IO Unit)
theorem optb_target_prop : True := trivial
"#;
        let err = elaborate_and_export_in_sandbox(
            &policy,
            &tc,
            "EscapeNet",
            src,
            &["optb_target_prop"],
            None,
        )
        .expect_err("network namespace must have zero routes inside OS sandbox");
        assert_eq!(err.code, "E_OPTB_SANDBOX_ESCAPE_OR_FAILED", "err={err}");
        assert!(
            err.message.contains("NET_ISOLATED_ZERO_ROUTES"),
            "expected zero-route network isolation sentinel, got: {err}"
        );
    }

    #[test]
    fn kill_optb_crossing_artifact_rejects_symlinks_oleans_and_non_regular() {
        // 1. Smuggled `.olean` file
        let d1 = EphemeralPrivateDir::create("cross-olean").expect("dir");
        fs::write(d1.path().join("export.ndjson"), b"{}\n").expect("write");
        fs::write(d1.path().join("Evil.olean"), b"OLEAN").expect("write");
        let e1 = validate_crossing_output_dir(d1.path(), 1024).expect_err("must reject .olean");
        assert_eq!(e1.code, "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT");

        // 2. Symlink smuggling `/etc/passwd`
        #[cfg(unix)]
        {
            let d2 = EphemeralPrivateDir::create("cross-symlink").expect("dir");
            std::os::unix::fs::symlink("/etc/passwd", d2.path().join("export.ndjson"))
                .expect("symlink");
            let e2 =
                validate_crossing_output_dir(d2.path(), 1024).expect_err("must reject symlink");
            assert_eq!(e2.code, "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT");
        }

        // 3. Non-regular file (subdirectory)
        let d3 = EphemeralPrivateDir::create("cross-subdir").expect("dir");
        fs::create_dir(d3.path().join("export.ndjson")).expect("subdir");
        let e3 = validate_crossing_output_dir(d3.path(), 1024).expect_err("must reject dir");
        assert_eq!(e3.code, "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT");

        // 4. Unexpected extra filename
        let d4 = EphemeralPrivateDir::create("cross-extra").expect("dir");
        fs::write(d4.path().join("export.ndjson"), b"{}\n").expect("write");
        fs::write(d4.path().join("sidecar.bin"), b"ELF").expect("write");
        let e4 = validate_crossing_output_dir(d4.path(), 1024).expect_err("must reject extra");
        assert_eq!(e4.code, "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT");
    }

    // ------------------------------------------------------------------------
    // Attack (b): Live OS-Sandbox Resource DoS Bombs (CPU / Memory / Export Quota)
    // ------------------------------------------------------------------------

    #[test]
    #[ignore = "requires NixOS pinned Lean 4.35 + bwrap/prlimit self-hosted runner"]
    fn kill_optb_dos_cpu_infinite_loop() {
        let base_policy = OptionBSandboxPolicy::default_hardened().expect("hardened policy");
        let tight = base_policy
            .with_quotas(1, 8 * 1024 * 1024 * 1024, 3_000, 1024 * 1024)
            .expect("tight policy");
        let tc = PinnedToolchain::pinned_for_test();
        let src = r#"
partial def spin (n : Nat) : Nat := spin (n + 1)
#eval spin 0
theorem optb_target_prop : True := trivial
"#;
        let err = elaborate_and_export_in_sandbox(
            &tight,
            &tc,
            "DosCpu",
            src,
            &["optb_target_prop"],
            None,
        )
        .expect_err("CPU infinite loop must be terminated by sandbox resource limit");
        assert_eq!(err.code, "E_OPTB_SANDBOX_RESOURCE_LIMIT", "err={err}");
    }

    #[test]
    #[ignore = "requires NixOS pinned Lean 4.35 + bwrap/prlimit self-hosted runner"]
    fn kill_optb_dos_memory_allocation_bomb() {
        let base_policy = OptionBSandboxPolicy::default_hardened().expect("hardened policy");
        // Tight 512 MiB AS cap + 5s wall cap so a 1 GiB ByteArray allocation fails immediately.
        let tight = base_policy
            .with_quotas(5, 512 * 1024 * 1024, 5_000, 1024 * 1024)
            .expect("tight policy");
        let tc = PinnedToolchain::pinned_for_test();
        let src = r#"
#eval do
  let mut arr : Array (ByteArray) := #[]
  for _ in [:2048] do
    arr := arr.push (ByteArray.mk (Array.replicate (1024 * 1024) 0x55))
  IO.println arr.size
theorem optb_target_prop : True := trivial
"#;
        let err = elaborate_and_export_in_sandbox(
            &tight,
            &tc,
            "DosMem",
            src,
            &["optb_target_prop"],
            None,
        )
        .expect_err("memory allocation bomb must be terminated by sandbox resource limit");
        assert_eq!(err.code, "E_OPTB_SANDBOX_RESOURCE_LIMIT", "err={err}");
    }

    #[test]
    #[ignore = "requires NixOS pinned Lean 4.35 + bwrap/prlimit self-hosted runner"]
    fn kill_optb_dos_oversized_export_quota() {
        let base_policy = OptionBSandboxPolicy::default_hardened().expect("hardened policy");
        // 128-byte export quota is far smaller than any valid leanexport NDJSON stream.
        let tight = base_policy
            .with_quotas(15, 8 * 1024 * 1024 * 1024, 15_000, 128)
            .expect("tight policy");
        let tc = PinnedToolchain::pinned_for_test();
        let src = r#"
theorem optb_target_prop : Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero) = Nat.succ (Nat.succ Nat.zero) := rfl
"#;
        let err = elaborate_and_export_in_sandbox(
            &tight,
            &tc,
            "DosExport",
            src,
            &["optb_target_prop"],
            None,
        )
        .expect_err("export exceeding max_export_bytes must fail closed");
        assert_eq!(err.code, "E_OPTB_EXPORT_QUOTA_EXCEEDED", "err={err}");
    }

    // ------------------------------------------------------------------------
    // Attack (c): Namespace/Definition Shadowing & Weakened-Proposition DAGs
    // ------------------------------------------------------------------------

    #[test]
    fn kill_optb_shadowed_namespace_and_weakened_proposition() {
        let binding = sample_binding("slot_nvme_v2", 0xAA, 0xBB);
        let expected = expected_nat_add_one_one_ast();
        let base = empty_base_closure();

        // (c1) Weakened hypothesis: `False → (1 + 1 = 2)` instead of `1 + 1 = 2`
        {
            let mut b = OptBTestDagBuilder::new();
            b.add_binding_defs(&binding);
            let false_c = b.c("False");
            let target = b.build_nat_add_one_one_eq("Eq");
            let weakened = b.forall_e(false_c, target);
            let proof = b.c("False.elim");
            b.thm("optb_target_prop", &[], weakened, proof);
            let err = verify_option_b_export(&b.finish(), &binding, &expected, &base)
                .expect_err("weakened False -> P theorem must be rejected");
            assert_eq!(err.code, "E_OPTB_PROPOSITION_MISMATCH");
        }

        // (c2) Shadowed namespace: `EvilShadow.Eq` instead of `Eq`
        {
            let mut b = OptBTestDagBuilder::new();
            b.add_binding_defs(&binding);
            let shadowed = b.build_nat_add_one_one_eq("EvilShadow.Eq");
            let proof = b.c("EvilShadow.Eq.refl");
            b.thm("optb_target_prop", &[], shadowed, proof);
            let err = verify_option_b_export(&b.finish(), &binding, &expected, &base)
                .expect_err("shadowed EvilShadow.Eq must be rejected");
            assert_eq!(err.code, "E_OPTB_PROPOSITION_MISMATCH");
        }

        // (c3) Substituted definition / tautology: `2 = 2` instead of `Nat.add 1 1 = 2`
        {
            let mut b = OptBTestDagBuilder::new();
            b.add_binding_defs(&binding);
            let nat = b.c("Nat");
            let zero = b.c("Nat.zero");
            let succ = b.c("Nat.succ");
            let eq_c = b.c("Eq");
            let one = b.app(succ, zero);
            let two = b.app(succ, one);
            let tautology = b.app_chain(eq_c, &[nat, two, two]);
            let proof = b.c("Eq.refl");
            b.thm("optb_target_prop", &[], tautology, proof);
            let err = verify_option_b_export(&b.finish(), &binding, &expected, &base)
                .expect_err("tautology 2 = 2 must be rejected");
            assert_eq!(err.code, "E_OPTB_PROPOSITION_MISMATCH");
        }

        // (c4) Polymorphic theorem (`levelParams != []`)
        {
            let mut b = OptBTestDagBuilder::new();
            b.add_binding_defs(&binding);
            let target = b.build_nat_add_one_one_eq("Eq");
            let proof = b.c("Eq.refl");
            b.thm("optb_target_prop", &["u"], target, proof);
            let err = verify_option_b_export(&b.finish(), &binding, &expected, &base)
                .expect_err("polymorphic theorem must be rejected");
            assert_eq!(err.code, "E_OPTB_POLYMORPHIC_THEOREM");
        }
    }

    // ------------------------------------------------------------------------
    // Attack (d): Unpinned/Tampered Base Declarations & Unauthorized Axioms
    // ------------------------------------------------------------------------

    #[test]
    fn kill_optb_forbidden_axioms() {
        let binding = sample_binding("slot_nvme_v2", 0xAA, 0xBB);
        let expected = expected_nat_add_one_one_ast();
        let base = empty_base_closure();

        for forbidden_ax in ["sorryAx", "Lean.ofReduceBool", "Evil.customAxiom"] {
            let mut b = OptBTestDagBuilder::new();
            b.add_binding_defs(&binding);
            let target = b.build_nat_add_one_one_eq("Eq");
            b.axiom(forbidden_ax, target);
            let proof = b.c(forbidden_ax);
            b.thm("optb_target_prop", &[], target, proof);

            let err = verify_option_b_export(&b.finish(), &binding, &expected, &base)
                .expect_err("forbidden axiom must be rejected fail-closed");
            assert_eq!(
                err.code, "E_OPTB_FORBIDDEN_AXIOM",
                "axiom `{forbidden_ax}` err={err}"
            );
        }
    }

    #[test]
    fn kill_optb_unpinned_or_tampered_base_decl() {
        let binding = sample_binding("slot_nvme_v2", 0xAA, 0xBB);
        let expected = expected_nat_add_one_one_ast();

        // Build clean reference DAG with pinned base def `NobleBase.magicConst := 42`.
        let mut ref_b = OptBTestDagBuilder::new();
        ref_b.add_binding_defs(&binding);
        ref_b.def_nat("NobleBase.magicConst", "42");
        let target = ref_b.build_nat_add_one_one_eq("Eq");
        let proof = ref_b.c("Eq.refl");
        ref_b.thm("optb_target_prop", &[], target, proof);
        let ref_bytes = ref_b.finish();

        let pinned_digest = compute_pinned_base_decl_digest(&ref_bytes, "NobleBase.magicConst")
            .expect("compute base digest");
        let pinned_base = OptionBPinnedBaseClosure {
            required_decl_digests: BTreeMap::from([(
                "NobleBase.magicConst".to_string(),
                pinned_digest,
            )]),
            protected_namespace_prefixes: vec!["NobleBase.".to_string()],
        };

        // Reference passes!
        verify_option_b_export(&ref_bytes, &binding, &expected, &pinned_base)
            .expect("clean reference with matching base pin must pass");

        // (d1) Tampered base declaration (`NobleBase.magicConst := 99` instead of `42`)
        {
            let mut b = OptBTestDagBuilder::new();
            b.add_binding_defs(&binding);
            b.def_nat("NobleBase.magicConst", "99");
            let target = b.build_nat_add_one_one_eq("Eq");
            let proof = b.c("Eq.refl");
            b.thm("optb_target_prop", &[], target, proof);
            let err = verify_option_b_export(&b.finish(), &binding, &expected, &pinned_base)
                .expect_err("tampered base decl must fail closed");
            assert_eq!(err.code, "E_OPTB_UNPINNED_BASE_DECL");
        }

        // (d2) Injected unpinned declaration inside protected namespace `NobleBase.injectedFake`
        {
            let mut b = OptBTestDagBuilder::new();
            b.add_binding_defs(&binding);
            b.def_nat("NobleBase.magicConst", "42");
            b.def_nat("NobleBase.injectedFake", "0");
            let target = b.build_nat_add_one_one_eq("Eq");
            let proof = b.c("Eq.refl");
            b.thm("optb_target_prop", &[], target, proof);
            let err = verify_option_b_export(&b.finish(), &binding, &expected, &pinned_base)
                .expect_err("injected unpinned decl in protected base namespace must fail closed");
            assert_eq!(err.code, "E_OPTB_UNPINNED_BASE_DECL");
        }
    }

    // ------------------------------------------------------------------------
    // Attack (e): Cross-Slot / Cross-Candidate Substitution
    // ------------------------------------------------------------------------

    #[test]
    fn kill_optb_cross_slot_and_cross_candidate_substitution() {
        let binding_a_slot1 = sample_binding("slot_1", 0x11, 0x22);
        let expected = expected_nat_add_one_one_ast();
        let base = empty_base_closure();

        let mut b = OptBTestDagBuilder::new();
        b.add_binding_defs(&binding_a_slot1);
        let target = b.build_nat_add_one_one_eq("Eq");
        let proof = b.c("Eq.refl");
        b.thm("optb_target_prop", &[], target, proof);
        let export_a_slot1 = b.finish();

        // Valid for `(slot_1, cand_A, art_A)`
        verify_option_b_export(&export_a_slot1, &binding_a_slot1, &expected, &base)
            .expect("matching binding must pass");

        // Cross-slot substitution: presented for `slot_2`
        let binding_slot2 = sample_binding("slot_2", 0x11, 0x22);
        let e1 = verify_option_b_export(&export_a_slot1, &binding_slot2, &expected, &base)
            .expect_err("cross-slot substitution must fail closed");
        assert_eq!(e1.code, "E_OPTB_BINDING_MISMATCH");

        // Cross-candidate SSA substitution: presented for `cand_B`
        let binding_cand_b = sample_binding("slot_1", 0x99, 0x22);
        let e2 = verify_option_b_export(&export_a_slot1, &binding_cand_b, &expected, &base)
            .expect_err("cross-candidate SSA substitution must fail closed");
        assert_eq!(e2.code, "E_OPTB_BINDING_MISMATCH");

        // Cross-artifact substitution: presented for `art_B`
        let binding_art_b = sample_binding("slot_1", 0x11, 0x88);
        let e3 = verify_option_b_export(&export_a_slot1, &binding_art_b, &expected, &base)
            .expect_err("cross-artifact substitution must fail closed");
        assert_eq!(e3.code, "E_OPTB_BINDING_MISMATCH");
    }

    // ------------------------------------------------------------------------
    // Positive Control (f): End-to-End Live OS Sandbox -> Verify -> nanoda_bin + con-ron
    // ------------------------------------------------------------------------

    #[test]
    fn kill_optb_p0a_guillemet_name_collision_and_leanexport_inductive_block() {
        let binding = sample_binding("slot_nvme_v2", 0xAA, 0xBB);
        let expected = expected_nat_add_one_one_ast();

        // (P0-A1) Single-segment guillemet name containing `.` (`«NobleBase.spec»`) MUST fail closed
        // so it can never alias hierarchical `NobleBase.spec` after flattening.
        let guillemet_ndjson = concat!(
            r#"{"meta":{"format":{"version":"3.1.0"}}}"#,
            "\n",
            r#"{"in":1,"str":{"pre":0,"str":"NobleBase.spec"}}"#,
            "\n"
        );
        let e_guil = verify_option_b_export(
            guillemet_ndjson.as_bytes(),
            &binding,
            &expected,
            &empty_base_closure(),
        )
        .expect_err("single name segment containing `.` MUST fail closed");
        assert_eq!(e_guil.code, "E_OPTB_EXPORT_INVALID");

        // (P0-A2) `leanexport` 3.1.0 block-format inductive (`{"inductive":{"types":[...],"ctors":[...],"recs":[...]}}`)
        // injected under protected namespace `NobleBase.` MUST be parsed into `all_decls` and rejected!
        let mut b = OptBTestDagBuilder::new();
        b.add_binding_defs(&binding);
        b.def_nat("NobleBase.magicConst", "42");
        let target = b.build_nat_add_one_one_eq("Eq");
        let proof = b.c("Eq.refl");
        b.thm("optb_target_prop", &[], target, proof);
        let clean_bytes = b.finish();
        let pinned_digest = compute_pinned_base_decl_digest(&clean_bytes, "NobleBase.magicConst")
            .expect("compute base digest");
        let pinned_base = OptionBPinnedBaseClosure {
            required_decl_digests: BTreeMap::from([(
                "NobleBase.magicConst".to_string(),
                pinned_digest,
            )]),
            protected_namespace_prefixes: vec!["NobleBase.".to_string()],
        };

        let mut injected = String::from_utf8(clean_bytes).expect("utf8");
        injected.push_str(r#"{"in":9001,"str":{"pre":0,"str":"NobleBase"}}"#);
        injected.push('\n');
        injected.push_str(r#"{"in":9002,"str":{"pre":9001,"str":"Injected"}}"#);
        injected.push('\n');
        injected.push_str(r#"{"ie":9003,"sort":0}"#);
        injected.push('\n');
        injected.push_str(
            r#"{"inductive":{"types":[{"name":9002,"levelParams":[],"type":9003}],"ctors":[],"recs":[]}}"#,
        );
        injected.push('\n');

        let e_ind = verify_option_b_export(injected.as_bytes(), &binding, &expected, &pinned_base)
            .expect_err("injected block-format inductive under protected prefix MUST fail closed");
        assert_eq!(e_ind.code, "E_OPTB_UNPINNED_BASE_DECL");
    }

    #[test]
    fn kill_optb_p1_3_opaque_quot_unknown_dup_thm_and_structural_name_hardening() {
        let binding = sample_binding("slot_nvme_v2", 0xAA, 0xBB);
        let expected = expected_nat_add_one_one_ast();

        let mut b = OptBTestDagBuilder::new();
        b.add_binding_defs(&binding);
        b.def_nat("NobleBase.magicConst", "42");
        let target = b.build_nat_add_one_one_eq("Eq");
        let proof = b.c("Eq.refl");
        b.thm("optb_target_prop", &[], target, proof);
        let clean_bytes = b.finish();
        let pinned_digest = compute_pinned_base_decl_digest(&clean_bytes, "NobleBase.magicConst")
            .expect("compute base digest");
        let pinned_base = OptionBPinnedBaseClosure {
            required_decl_digests: BTreeMap::from([(
                "NobleBase.magicConst".to_string(),
                pinned_digest,
            )]),
            protected_namespace_prefixes: vec!["NobleBase.".to_string()],
        };
        let clean_str = String::from_utf8(clean_bytes).expect("utf8");

        // 1. Injected `opaque` (and `quot`) inside protected namespace `NobleBase.` -> E_OPTB_UNPINNED_BASE_DECL
        for (rec_kind, rec_json) in [
            (
                "opaque",
                r#"{"opaque":{"name":9102,"levelParams":[],"type":9103,"value":9103}}"#,
            ),
            (
                "quot",
                r#"{"quot":{"name":9102,"levelParams":[],"type":9103,"kind":"type"}}"#,
            ),
        ] {
            let mut s = clean_str.clone();
            s.push_str(r#"{"in":9101,"str":{"pre":0,"str":"NobleBase"}}"#);
            s.push('\n');
            s.push_str(r#"{"in":9102,"str":{"pre":9101,"str":"Injected"}}"#);
            s.push('\n');
            s.push_str(r#"{"ie":9103,"sort":0}"#);
            s.push('\n');
            s.push_str(rec_json);
            s.push('\n');
            let err = verify_option_b_export(s.as_bytes(), &binding, &expected, &pinned_base)
                .expect_err("injected opaque/quot in protected namespace MUST fail closed");
            assert_eq!(
                err.code, "E_OPTB_UNPINNED_BASE_DECL",
                "record={rec_kind} err={err}"
            );
        }

        // 2. Unrecognized top-level NDJSON record -> E_OPTB_EXPORT_INVALID
        {
            let mut s = clean_str.clone();
            s.push_str(r#"{"evil_unknown_record":{"name":1,"type":1}}"#);
            s.push('\n');
            let err = verify_option_b_export(s.as_bytes(), &binding, &expected, &pinned_base)
                .expect_err("unknown top-level NDJSON record MUST fail closed");
            assert_eq!(err.code, "E_OPTB_EXPORT_INVALID");
        }

        // 3. Duplicate `thm` overwriting an existing `def` (`NobleBase.magicConst`) -> E_OPTB_EXPORT_INVALID
        {
            let mut s = clean_str.clone();
            s.push_str(r#"{"in":9201,"str":{"pre":0,"str":"NobleBase"}}"#);
            s.push('\n');
            s.push_str(r#"{"in":9202,"str":{"pre":9201,"str":"magicConst"}}"#);
            s.push('\n');
            s.push_str(r#"{"ie":9203,"sort":0}"#);
            s.push('\n');
            s.push_str(r#"{"thm":{"name":9202,"levelParams":[],"type":9203,"value":9203}}"#);
            s.push('\n');
            let err = verify_option_b_export(s.as_bytes(), &binding, &expected, &pinned_base)
                .expect_err("duplicate thm colliding with existing def MUST fail closed");
            assert_eq!(err.code, "E_OPTB_EXPORT_INVALID");
        }

        // 4. Structural `Name.str "0"` vs `Name.num 0` non-collision:
        //    (a) Both `Foo."0"` and `Foo.#0` coexist in the same DAG without colliding;
        //    (b) `NobleBase.#0` (Num segment under protected prefix) is rejected as unpinned!
        {
            let mut s = clean_str.clone();
            s.push_str(r#"{"in":9301,"str":{"pre":0,"str":"Foo"}}"#);
            s.push('\n');
            s.push_str(r#"{"in":9302,"str":{"pre":9301,"str":"0"}}"#);
            s.push('\n');
            s.push_str(r#"{"in":9303,"num":{"pre":9301,"i":0}}"#);
            s.push('\n');
            s.push_str(r#"{"ie":9304,"sort":0}"#);
            s.push('\n');
            s.push_str(r#"{"def":{"name":9302,"levelParams":[],"type":9304,"value":9304}}"#);
            s.push('\n');
            s.push_str(r#"{"def":{"name":9303,"levelParams":[],"type":9304,"value":9304}}"#);
            s.push('\n');
            verify_option_b_export(s.as_bytes(), &binding, &expected, &pinned_base)
                .expect("Name.str \"0\" and Name.num 0 MUST NOT collide");

            let mut s_prot = clean_str.clone();
            s_prot.push_str(r#"{"in":9311,"str":{"pre":0,"str":"NobleBase"}}"#);
            s_prot.push('\n');
            s_prot.push_str(r#"{"in":9312,"num":{"pre":9311,"i":0}}"#);
            s_prot.push('\n');
            s_prot.push_str(r#"{"ie":9313,"sort":0}"#);
            s_prot.push('\n');
            s_prot.push_str(r#"{"def":{"name":9312,"levelParams":[],"type":9313,"value":9313}}"#);
            s_prot.push('\n');
            let err = verify_option_b_export(s_prot.as_bytes(), &binding, &expected, &pinned_base)
                .expect_err("Name.num inside protected namespace MUST fail closed");
            assert_eq!(err.code, "E_OPTB_UNPINNED_BASE_DECL");
        }

        // 5. Empty `str` segment (`""`) and duplicate `"in"` index -> E_OPTB_EXPORT_INVALID
        {
            let empty_seg = concat!(
                r#"{"meta":{"format":{"version":"3.1.0"}}}"#,
                "\n",
                r#"{"in":1,"str":{"pre":0,"str":""}}"#,
                "\n"
            );
            let e_empty = verify_option_b_export(
                empty_seg.as_bytes(),
                &binding,
                &expected,
                &empty_base_closure(),
            )
            .expect_err("empty str name segment MUST fail closed");
            assert_eq!(e_empty.code, "E_OPTB_EXPORT_INVALID");

            let dup_in = concat!(
                r#"{"meta":{"format":{"version":"3.1.0"}}}"#,
                "\n",
                r#"{"in":1,"str":{"pre":0,"str":"Alpha"}}"#,
                "\n",
                r#"{"in":1,"str":{"pre":0,"str":"Beta"}}"#,
                "\n"
            );
            let e_dup = verify_option_b_export(
                dup_in.as_bytes(),
                &binding,
                &expected,
                &empty_base_closure(),
            )
            .expect_err("duplicate `in` index MUST fail closed");
            assert_eq!(e_dup.code, "E_OPTB_EXPORT_INVALID");
        }
    }

    #[test]
    #[ignore = "requires NixOS pinned Lean 4.35 + bwrap/prlimit self-hosted runner"]
    fn positive_control_optb_live_sandbox_verify_and_triple_kernel_replay() {
        let policy = OptionBSandboxPolicy::default_hardened().expect("hardened policy");
        let tc = PinnedToolchain::pinned_for_test();
        let binding = sample_binding("slot_nvme_v2_optb", 0xA5, 0x5A);

        let src = format!(
            "def {slot_def} : String := \"{slot}\"\n\
             def {ssa_def} : String := \"{ssa}\"\n\
             def {art_def} : String := \"{art}\"\n\
             theorem optb_target_prop : Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero) = Nat.succ (Nat.succ Nat.zero) := rfl\n",
            slot_def = OPTB_BINDING_DEF_SLOT_ID,
            slot = binding.target_slot_id,
            ssa_def = OPTB_BINDING_DEF_CANDIDATE_SSA,
            ssa = encode_hex32(&binding.candidate_ssa_blake3),
            art_def = OPTB_BINDING_DEF_ARTIFACT,
            art = encode_hex32(&binding.artifact_blake3),
        );

        // 1. Elaborate & export strictly inside disposable OS sandbox (zero `.olean` crossing).
        let sandboxed = elaborate_and_export_in_sandbox(
            &policy,
            &tc,
            "OptbPosCtrl",
            &src,
            &[
                "optb_target_prop",
                OPTB_BINDING_DEF_SLOT_ID,
                OPTB_BINDING_DEF_CANDIDATE_SSA,
                OPTB_BINDING_DEF_ARTIFACT,
            ],
            None,
        )
        .expect("live sandbox elaboration & export must succeed");
        assert!(!sandboxed.raw_ndjson().is_empty());

        // 2. Clean external consumer-owned AST + axiom + binding verification.
        let expected_ast = expected_nat_add_one_one_ast();
        let verified = verify_option_b_export(
            sandboxed.raw_ndjson(),
            &binding,
            &expected_ast,
            &empty_base_closure(),
        )
        .expect("clean external ExportDag verification must pass");
        assert_eq!(verified.export_blake3(), sandboxed.export_blake3());
        assert_eq!(verified.binding(), &binding);
        assert!(verified.axioms().is_empty());

        // 3. Independent replay through real `nanoda_bin` (8 MiB) AND `con-ron --verified --jobs=1`.
        let verdict = replay_option_b_export_triple_kernel(&verified, &tc, 30_000)
            .expect("live nanoda_bin (8 MiB) + con-ron --verified --jobs=1 replay must pass");
        assert_eq!(verdict.export_blake3(), verified.export_blake3());
        assert_eq!(verdict.nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);
        assert!(verdict.nanoda_declarations_checked() > 0);
        assert!(verdict.con_ron_declarations_checked() > 0);
        assert_eq!(verdict.binding(), &binding);
    }
}
