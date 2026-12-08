#![forbid(unsafe_code)]
//! Option B OS-Sandboxed Untrusted Proof-Object Confinement & Pre-Enablement Kill Suite
//! (`docs/vault/05-nssa2b-direction-and-open-boundaries.adoc §9.2`).
//!
//! ## TCB Boundary & Isolation Guarantees
//! - **Explicitly opt-in & NOT wired into shipping `ReleaseChecker::certify`:** Option A
//!   (consumer-owned pinned reflective custody) remains the default shipping path.
//! - **Zero untrusted `.lean` elaboration inside `release/runner.rs`:** All untrusted `.lean`
//!   elaboration and `leanexport` execution happens strictly inside a disposable OS-isolated
//!   `bwrap` container (`--unshare-all`, `--unshare-user`, `--disable-userns`,
//!   `--assert-userns-disabled`, `--cap-drop ALL`, `--die-with-parent`, `--new-session`,
//!   kernel cBPF `--seccomp 0` syscall filter, read-only `/nix/store` + optional read-only pinned
//!   base `.olean` closure, ZERO host writable bind mounts, explicit size-capped ephemeral
//!   `--size ... --tmpfs /work`, `--size ... --tmpfs /out`, `--size ... --tmpfs /tmp`, scrubbed
//!   `env_clear()`, kernel `prlimit` CPU/AS/FSIZE/NPROC caps, and Rust wall-clock timeout).
//! - **Zero untrusted `.olean` import:** `.olean` files stay strictly inside the ephemeral
//!   in-memory `/work` tmpfs of the disposable container and vanish on exit. The ONLY artifact
//!   permitted to cross out of the sandbox is raw `export.ndjson` bytes, bounded on `/out` tmpfs
//!   AND bounded on the host pipe read (with `validate_crossing_output_dir` enforcing
//!   `symlink_metadata` auditing for any crossing directory).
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
    RELEASE_TRUST_MODEL,
};
use super::runner::{
    classify_con_ron_outcome, run_pinned_cmd_bounded, MAX_RELEASE_DIAG_OUTPUT_BYTES,
};

/// Domain separation tag for Option B pinned base declaration structural digests.
pub const OPTB_BASE_DECL_DIGEST_DOMAIN: &str = "noble-pcc-optb-base-decl/v1";

/// Standard consumer-bound 4-layer hash-addressed `String` definition names expected inside
/// an Option B export DAG (zero filename/symbol coupling).
pub const OPTB_BINDING_DEF_SPEC_ID: &str = "noble_optb_spec_id";
pub const OPTB_BINDING_DEF_CONTRACT_ID: &str = "noble_optb_contract_id";
pub const OPTB_BINDING_DEF_ABI_ID: &str = "noble_optb_abi_id";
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
const DEFAULT_CAT_PATH: &str = "/run/current-system/sw/bin/cat";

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

/// Canonicalize a tool path while preserving the final tool symlink name when it points to a
/// multicall binary (e.g. NixOS `/run/current-system/sw/bin/cat -> /nix/store/.../bin/cat -> coreutils`).
fn canonicalize_preserving_multicall_name(path: &Path) -> Result<PathBuf, ReleaseDenial> {
    let mut cur = path.to_path_buf();
    for _ in 0..16 {
        let meta = fs::symlink_metadata(&cur).map_err(|e| {
            ReleaseDenial::new(
                "E_OPTB_SANDBOX_SETUP_FAILED",
                format!("failed lstat on sandbox tool `{}`: {e}", cur.display()),
            )
        })?;
        if !meta.file_type().is_symlink() {
            return fs::canonicalize(&cur).map_err(|e| {
                ReleaseDenial::new(
                    "E_OPTB_SANDBOX_SETUP_FAILED",
                    format!("failed canonicalizing sandbox tool `{}`: {e}", cur.display()),
                )
            });
        }
        let target = fs::read_link(&cur).map_err(|e| {
            ReleaseDenial::new(
                "E_OPTB_SANDBOX_SETUP_FAILED",
                format!("failed readlink on sandbox tool `{}`: {e}", cur.display()),
            )
        })?;
        let next = if target.is_absolute() {
            target
        } else {
            cur.parent().unwrap_or_else(|| Path::new("/")).join(target)
        };
        let next_is_multicall = next
            .file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n == "coreutils" || n == "busybox");
        if next_is_multicall {
            let parent = cur.parent().ok_or_else(|| {
                ReleaseDenial::new(
                    "E_OPTB_SANDBOX_SETUP_FAILED",
                    format!("sandbox tool `{}` has no parent directory", cur.display()),
                )
            })?;
            let fname = cur.file_name().ok_or_else(|| {
                ReleaseDenial::new(
                    "E_OPTB_SANDBOX_SETUP_FAILED",
                    format!("sandbox tool `{}` has no file name", cur.display()),
                )
            })?;
            let canon_parent = fs::canonicalize(parent).map_err(|e| {
                ReleaseDenial::new(
                    "E_OPTB_SANDBOX_SETUP_FAILED",
                    format!(
                        "failed canonicalizing sandbox tool parent `{}`: {e}",
                        parent.display()
                    ),
                )
            })?;
            return Ok(canon_parent.join(fname));
        }
        cur = next;
    }
    fs::canonicalize(&cur).map_err(|e| {
        ReleaseDenial::new(
            "E_OPTB_SANDBOX_SETUP_FAILED",
            format!("failed canonicalizing sandbox tool `{}`: {e}", cur.display()),
        )
    })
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
            nproc_cap,
            work_tmpfs_bytes_cap,
            out_tmpfs_bytes_cap,
            wall_timeout_ms,
            max_export_bytes,
            max_diag_bytes,
        } = quotas;
        let OptionBSandboxTools {
            ref bwrap_bin,
            ref prlimit_bin,
            ref shell_bin,
            ref cat_bin,
        } = *tools;
        if cpu_seconds_cap == 0
            || address_space_bytes_cap == 0
            || nproc_cap == 0
            || work_tmpfs_bytes_cap == 0
            || out_tmpfs_bytes_cap == 0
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
        let cat_bin = canonicalize_preserving_multicall_name(cat_bin)?;
        Ok(Self {
            cpu_seconds_cap,
            address_space_bytes_cap,
            nproc_cap,
            work_tmpfs_bytes_cap,
            out_tmpfs_bytes_cap,
            wall_timeout_ms,
            max_export_bytes,
            max_diag_bytes,
            bwrap_bin,
            prlimit_bin,
            shell_bin,
            cat_bin,
        })
    }

    /// Default hardened policy for `aspen3` / NixOS hosts.
    pub fn default_hardened() -> Result<Self, ReleaseDenial> {
        Self::new(
            OptionBSandboxQuotas {
                cpu_seconds_cap: 60,
                address_space_bytes_cap: 8 * 1024 * 1024 * 1024,
                nproc_cap: 64,
                work_tmpfs_bytes_cap: 256 * 1024 * 1024,
                out_tmpfs_bytes_cap: 192 * 1024 * 1024,
                wall_timeout_ms: 60_000,
                max_export_bytes: 128 * 1024 * 1024,
                max_diag_bytes: 1024 * 1024,
            },
            &OptionBSandboxTools {
                bwrap_bin: PathBuf::from(DEFAULT_BWRAP_PATH),
                prlimit_bin: PathBuf::from(DEFAULT_PRLIMIT_PATH),
                shell_bin: PathBuf::from(DEFAULT_SHELL_PATH),
                cat_bin: PathBuf::from(DEFAULT_CAT_PATH),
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
            nproc_cap: self.nproc_cap,
            work_tmpfs_bytes_cap: self.work_tmpfs_bytes_cap,
            out_tmpfs_bytes_cap: self.out_tmpfs_bytes_cap,
            wall_timeout_ms,
            max_export_bytes,
            max_diag_bytes: self.max_diag_bytes,
            bwrap_bin: self.bwrap_bin.clone(),
            prlimit_bin: self.prlimit_bin.clone(),
            shell_bin: self.shell_bin.clone(),
            cat_bin: self.cat_bin.clone(),
        })
    }

    /// Return a copy of this policy with customized `RLIMIT_NPROC`, `/work` tmpfs, and `/out`
    /// tmpfs size caps (validated strictly positive).
    pub fn with_hardened_limits(
        &self,
        nproc_cap: u64,
        work_tmpfs_bytes_cap: u64,
        out_tmpfs_bytes_cap: u64,
    ) -> Result<Self, ReleaseDenial> {
        if nproc_cap == 0 || work_tmpfs_bytes_cap == 0 || out_tmpfs_bytes_cap == 0 {
            return Err(ReleaseDenial::new(
                "E_OPTB_INVALID_POLICY",
                "Option B nproc and tmpfs size caps must be strictly positive",
            ));
        }
        Ok(Self {
            cpu_seconds_cap: self.cpu_seconds_cap,
            address_space_bytes_cap: self.address_space_bytes_cap,
            nproc_cap,
            work_tmpfs_bytes_cap,
            out_tmpfs_bytes_cap,
            wall_timeout_ms: self.wall_timeout_ms,
            max_export_bytes: self.max_export_bytes,
            max_diag_bytes: self.max_diag_bytes,
            bwrap_bin: self.bwrap_bin.clone(),
            prlimit_bin: self.prlimit_bin.clone(),
            shell_bin: self.shell_bin.clone(),
            cat_bin: self.cat_bin.clone(),
        })
    }

    pub fn max_export_bytes(&self) -> usize {
        self.max_export_bytes
    }

    pub fn nproc_cap(&self) -> u64 {
        self.nproc_cap
    }

    pub fn work_tmpfs_bytes_cap(&self) -> u64 {
        self.work_tmpfs_bytes_cap
    }

    pub fn out_tmpfs_bytes_cap(&self) -> u64 {
        self.out_tmpfs_bytes_cap
    }
}

/// Build a pure-Rust Linux x86_64 cBPF seccomp-bpf program (`struct sock_filter` array)
/// enforcing:
/// 1. Strict `AUDIT_ARCH_X86_64` architecture match (kills i386/compat ABI bypass attempts),
/// 2. Zero x32 ABI syscalls (`nr >= 0x40000000` -> `SECCOMP_RET_KILL_PROCESS`),
/// 3. Explicit `EPERM` denial on container-escape, kernel-attack-surface, and network syscalls
///    (`ptrace`, `mount`/`umount2`/`pivot_root`/`chroot`/`move_mount`/`open_tree`/`fsopen`/etc.,
///    `unshare`/`setns`, `bpf`, `io_uring_*`, `userfaultfd`, `perf_event_open`, `kexec_*`,
///    `*_module`, `process_vm_*`, `keyctl`/`*_key`, `socket`/`connect`/`bind`/`listen`/etc.).
///
/// Passed to `bwrap --seccomp 0` via `Stdio::from(file)` with ZERO `unsafe` code.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn build_x86_64_seccomp_bpf() -> Vec<u8> {
    const BPF_LD_W_ABS: u16 = 0x20;
    const BPF_JMP_JEQ_K: u16 = 0x15;
    const BPF_JMP_JGE_K: u16 = 0x35;
    const BPF_RET_K: u16 = 0x06;

    const AUDIT_ARCH_X86_64: u32 = 0xc000_003e;
    const X32_SYSCALL_BIT: u32 = 0x4000_0000;
    const SECCOMP_RET_KILL_PROCESS: u32 = 0x8000_0000;
    const SECCOMP_RET_ERRNO_EPERM: u32 = 0x0005_0001;
    const SECCOMP_RET_ALLOW: u32 = 0x7fff_0000;

    // x86_64 Linux syscall numbers forbidden inside the disposable Option B sandbox.
    const BLOCKED_SYSCALLS: &[u32] = &[
        41,  // socket
        42,  // connect
        43,  // accept
        44,  // sendto
        45,  // recvfrom
        46,  // sendmsg
        47,  // recvmsg
        49,  // bind
        50,  // listen
        53,  // socketpair
        101, // ptrace
        135, // personality
        155, // pivot_root
        159, // adjtimex
        161, // chroot
        163, // acct
        164, // settimeofday
        165, // mount
        166, // umount2
        167, // swapon
        168, // swapoff
        169, // reboot
        175, // init_module
        176, // delete_module
        212, // lookup_dcookie
        227, // clock_settime
        246, // kexec_load
        248, // add_key
        249, // request_key
        250, // keyctl
        272, // unshare
        288, // accept4
        298, // perf_event_open
        303, // name_to_handle_at
        304, // open_by_handle_at
        308, // setns
        310, // process_vm_readv
        311, // process_vm_writev
        313, // finit_module
        320, // kexec_file_load
        321, // bpf
        323, // userfaultfd
        425, // io_uring_setup
        426, // io_uring_enter
        427, // io_uring_register
        428, // open_tree
        429, // move_mount
        430, // fsopen
        431, // fsconfig
        432, // fsmount
        433, // fspick
        442, // mount_setattr
    ];

    const _: () = assert!(BLOCKED_SYSCALLS.len() <= 250);

    let mut out = Vec::with_capacity((8 + BLOCKED_SYSCALLS.len()) * 8);
    let mut emit = |code: u16, jt: u8, jf: u8, k: u32| {
        out.extend_from_slice(&code.to_le_bytes());
        out.push(jt);
        out.push(jf);
        out.extend_from_slice(&k.to_le_bytes());
    };

    // [0] Load seccomp_data.arch (offset 4)
    emit(BPF_LD_W_ABS, 0, 0, 4);
    // [1] If arch == AUDIT_ARCH_X86_64 skip kill instruction
    emit(BPF_JMP_JEQ_K, 1, 0, AUDIT_ARCH_X86_64);
    // [2] Kill non-x86_64 compat ABI syscalls
    emit(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS);
    // [3] Load seccomp_data.nr (offset 0)
    emit(BPF_LD_W_ABS, 0, 0, 0);
    // [4] Reject x32 ABI syscalls (nr >= 0x40000000)
    emit(BPF_JMP_JGE_K, 0, 1, X32_SYSCALL_BIT);
    // [5] Kill x32 ABI syscalls
    emit(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS);

    // [6 .. 6+N) Check each blocked syscall; on match jump to [6+N+1] (EPERM).
    let n = BLOCKED_SYSCALLS.len();
    for (idx, &nr) in BLOCKED_SYSCALLS.iter().enumerate() {
        let jt = (n - idx) as u8;
        emit(BPF_JMP_JEQ_K, jt, 0, nr);
    }
    // [6+N] Default allow
    emit(BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW);
    // [6+N+1] Deny blocked syscall with EPERM
    emit(BPF_RET_K, 0, 0, SECCOMP_RET_ERRNO_EPERM);

    out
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
        || lower.contains("no space left on device")
        || lower.contains("resource temporarily unavailable")
        || lower.contains("cannot fork")
        || lower.contains("pthread_create")
        || lower.contains("failed to create thread")
        || lower.contains("killed")
}

/// Elaborate untrusted producer `.lean` source and export raw kernel NDJSON `ExportDag` bytes
/// strictly inside a disposable OS-isolated `bwrap` + `prlimit` + cBPF seccomp sandbox.
///
/// - Never imports any untrusted `.olean` into the host process.
/// - ZERO host writable bind mounts exist inside the container.
/// - `.olean` is written strictly to bounded ephemeral `--size ... --tmpfs /work` and destroyed
///   on container exit.
/// - Raw `export.ndjson` is written strictly to bounded ephemeral `--size ... --tmpfs /out`
///   after verifying untrusted Lean left `/out` completely empty, then streamed over the bounded
///   stdout pipe (capped at `max_export_bytes`), while all untrusted Lean diagnostics are isolated
///   to stderr (capped at `max_diag_bytes`).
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
    let tmp_tmpfs_bytes_cap = work_tmpfs_bytes_cap.clamp(1024 * 1024, 64 * 1024 * 1024);
    let lean_path_inside = if canonical_base_dir.is_some() {
        "/work:/base"
    } else {
        "/work"
    };

    // Stage cBPF seccomp filter file on Linux x86_64 and pass it to `bwrap --seccomp 0` via
    // `Stdio::from(file)` (ZERO `unsafe` code).
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    let seccomp_stdin = {
        let bpf_path = ephemeral.path().join("seccomp.bpf");
        let bpf_bytes = build_x86_64_seccomp_bpf();
        fs::write(&bpf_path, &bpf_bytes).map_err(|e| {
            ReleaseDenial::new(
                "E_OPTB_SANDBOX_SETUP_FAILED",
                format!("failed writing Option B seccomp BPF filter: {e}"),
            )
        })?;
        set_mode_optb(&bpf_path, 0o400)?;
        let bpf_file = fs::File::open(&bpf_path).map_err(|e| {
            ReleaseDenial::new(
                "E_OPTB_SANDBOX_SETUP_FAILED",
                format!("failed opening Option B seccomp BPF filter: {e}"),
            )
        })?;
        Stdio::from(bpf_file)
    };
    #[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
    let seccomp_stdin = Stdio::null();

    // Build disposable `bwrap` container command with scrubbed host environment,
    // ZERO host writable bind mounts, explicit tmpfs size caps, unshare+disable-userns+cap-drop,
    // cBPF seccomp filter, and `prlimit` CPU/AS/FSIZE/NPROC caps.
    let mut cmd = Command::new(bwrap_bin);
    cmd.env_clear();
    cmd.arg("--unshare-all")
        .arg("--unshare-user")
        .arg("--disable-userns")
        .arg("--assert-userns-disabled")
        .arg("--cap-drop")
        .arg("ALL")
        .arg("--die-with-parent")
        .arg("--new-session");
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        cmd.arg("--seccomp").arg("0");
    }
    cmd.arg("--ro-bind")
        .arg("/nix/store")
        .arg("/nix/store")
        .arg("--ro-bind")
        .arg(&input_dir)
        .arg("/in");
    if let Some(ref base_dir) = canonical_base_dir {
        cmd.arg("--ro-bind").arg(base_dir).arg("/base");
    }
    cmd.arg("--proc")
        .arg("/proc")
        .arg("--dev")
        .arg("/dev")
        .arg("--size")
        .arg(tmp_tmpfs_bytes_cap.to_string())
        .arg("--tmpfs")
        .arg("/tmp")
        .arg("--size")
        .arg(work_tmpfs_bytes_cap.to_string())
        .arg("--tmpfs")
        .arg("/work")
        .arg("--size")
        .arg(out_tmpfs_bytes_cap.to_string())
        .arg("--tmpfs")
        .arg("/out")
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
        .arg(format!("--nproc={nproc_cap}"))
        .arg("--")
        .arg(shell_bin)
        .arg("-eu")
        .arg("-c")
        .arg(
            "exec </dev/null; \
             lean_bin=\"$1\"; exp_bin=\"$2\"; cat_bin=\"$3\"; mod=\"$4\"; shift 4; \
             \"$lean_bin\" -j 1 -R /in -o \"/work/${mod}.olean\" \"/in/${mod}.lean\" 1>&2; \
             for f in /out/* /out/.[!.]* /out/..?*; do \
               if [ -e \"$f\" ] || [ -L \"$f\" ]; then \
                 echo \"OPTB_FORBIDDEN_CROSSING_ARTIFACT:$f\" >&2; \
                 exit 42; \
               fi; \
             done; \
             \"$exp_bin\" \"$mod\" -- \"$@\" > /out/export.ndjson; \
             if [ -L /out/export.ndjson ] || [ ! -f /out/export.ndjson ]; then \
               echo \"OPTB_FORBIDDEN_CROSSING_ARTIFACT:/out/export.ndjson\" >&2; \
               exit 42; \
             fi; \
             \"$cat_bin\" /out/export.ndjson",
        )
        .arg("optb-sandbox")
        .arg(&canonical_lean)
        .arg(&canonical_leanexport)
        .arg(cat_bin)
        .arg(mod_name);
    for root in export_roots {
        cmd.arg(root);
    }

    cmd.stdin(seccomp_stdin)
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

    // stdout carries ONLY raw `export.ndjson` (strictly capped at `max_export_bytes`);
    // stderr carries ALL untrusted Lean / shell diagnostics (strictly capped at `max_diag_bytes`).
    let stdout_handle = spawn_bounded_pipe_reader(stdout_pipe, max_export_bytes);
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

    if stderr_truncated {
        return Err(ReleaseDenial::new(
            "E_OPTB_SANDBOX_RESOURCE_LIMIT",
            format!(
                "Option B sandbox diagnostic output exceeded strict bound of {max_diag_bytes} bytes"
            ),
        ));
    }

    if stdout_truncated {
        return Err(ReleaseDenial::new(
            "E_OPTB_EXPORT_QUOTA_EXCEEDED",
            format!(
                "sandbox export.ndjson stream exceeded strict quota of {max_export_bytes} bytes"
            ),
        ));
    }

    if !status.success() {
        let diag = String::from_utf8_lossy(&stderr_bytes);
        if status.code() == Some(42) || diag.contains("OPTB_FORBIDDEN_CROSSING_ARTIFACT:") {
            return Err(ReleaseDenial::new(
                "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT",
                format!(
                    "untrusted elaboration attempted to plant forbidden artifact in /out (exit {:?}): {diag}",
                    status.code()
                ),
            ));
        }
        if is_resource_limit_exit(status.code(), &diag) {
            return Err(ReleaseDenial::new(
                "E_OPTB_SANDBOX_RESOURCE_LIMIT",
                format!(
                    "Option B sandbox terminated by resource limit (exit {:?}): {diag}",
                    status.code()
                ),
            ));
        }
        return Err(ReleaseDenial::new(
            "E_OPTB_SANDBOX_ESCAPE_OR_FAILED",
            format!(
                "Option B sandbox elaboration/export failed or blocked (exit {:?}): {diag}",
                status.code()
            ),
        ));
    }

    if stdout_bytes.is_empty() {
        return Err(ReleaseDenial::new(
            "E_OPTB_EXPORT_INVALID",
            "sandbox produced empty export.ndjson",
        ));
    }

    let export_blake3 = *blake3::hash(&stdout_bytes).as_bytes();

    Ok(SandboxExportBytes {
        raw_ndjson: stdout_bytes,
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

/// Consumer-supplied 4-layer hash-addressed binding tying an Option B proof export to an exact
/// `(spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3)` identity tuple and
/// target theorem name (ZERO filename or string-slot coupling).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBTargetBinding {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub candidate_ssa_blake3: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub theorem_name: String,
}

/// Protected Noble semantics namespace prefixes owned exclusively by compiled-in base closures.
const OPTB_PROTECTED_NOBLE_NAMESPACES: &[&str] = &[
    "NobleMemSem.",
    "X86_64MemSem.",
    "X86_64LoopInv.",
    "X86_64Avx2Sem.",
    "X86_64Fnv1aSem.",
    "X86_64MemEqSem.",
    "X86_64CksumSem.",
    "X86_64RespIndexSem.",
    "X86_64CallLinkSem.",
    "X86_64StoreWorldSem.",
    "X86_64RegAllocSem.",
    "X86_64RegAllocLinkedSem.",
    "NobleRfc8439Sem.",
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
        match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            _ => panic!("invalid hex digit in compiled-in Option B pin"),
        }
    };
    let mut i = 0;
    while i < 32 {
        out[i] = (nibble(bytes[2 * i]) << 4) | nibble(bytes[2 * i + 1]);
        i += 1;
    }
    out
}

/// Compiled-in StoreWorld anchor declaration structural digests (`OPTB_BASE_DECL_DIGEST_DOMAIN`).
/// Populated from the pinned Lean 4.35 `X86_64StoreWorldSem` export closure (each inductive root
/// cryptographically commits to all of its constructors and recursors).
const PINNED_OPTB_STORE_WORLD_REQUIRED_DECLS: &[(&str, &str)] = &[
    (
        "X86_64StoreWorldSem.StoreWorldProg",
        "cd69a145a3fd4927d3c8f701d80b0772198af3581c9f948e5269535407082ef1",
    ),
    (
        "X86_64StoreWorldSem.StoreWorldStmt",
        "1aa04386d6e6ad98907cc790b5beaf9a0bfeb73f499d4f4f8278ed7dc1d23fb0",
    ),
    (
        "X86_64StoreWorldSem.StoreWorldEntryPre",
        "68cecb2a496363192f545185a1cd8bc25430365077be8ca8240351345c104c72",
    ),
    (
        "X86_64StoreWorldSem.SWEntryPreSat",
        "4d8351cff674a0eec3e4cb6502e2758a8a6a72185da1324b68399e191f3a23a5",
    ),
    (
        "X86_64StoreWorldSem.evalStoreWorldProg",
        "d2aca8d2dfb8e8279ea6050b47410f1936a443700c5cba638642d547c68b3a72",
    ),
    (
        "X86_64StoreWorldSem.ExecStoreWorldLinked",
        "7d00ee4a089b44342b6c0df9cbd41256e8bc0bde013e1b28abd34ed9db3180fc",
    ),
    (
        "X86_64StoreWorldSem.swStepBound",
        "fc0be4e1f9aff4acaed2347ab338803a4bbe04fe1a9084b8808bb72488cb938f",
    ),
    (
        "X86_64CallLinkSem.CallLinkState",
        "de5c55b36815a4623030c2fcf75edec33b9a34d6059d368e824b1a5cbe6a28b6",
    ),
    (
        "X86_64CallLinkSem.LinkedCallee",
        "e200d4199ce946bf262830c0d11f8e41eea5d01dc3987a102aaa027dc3e0aca4",
    ),
    (
        "X86_64CallLinkSem.initCallLinkState",
        "29964569b6b69045010e12c4c2c71bfa6876240e2cb32fcfc87da1295f9b5fba",
    ),
    (
        "X86_64CallLinkSem.CallerSavedHavoc",
        "52b6b106d06ea7b708f6731279309ce2d08169279e6b7035c36b91928dc57913",
    ),
    (
        "X86_64CallLinkSem.StackMemDisjoint",
        "573256d2968934cecb9da8db6edadbdea5ed0bae411bb9332a58ebb3b6392ad0",
    ),
    (
        "X86_64MemSem.MemAbiInitState",
        "519bb6ba944af8204a5c2be3f636e3de87bd892f471d993955ed1a261f0729eb",
    ),
    (
        "NobleMemSem.memFramePreserved",
        "bc5fce1eee23f357116315ac1e8669c69537f97373cb3c16a2a09c7bdcfa009c",
    ),
    (
        "NobleMemSem.MemRange",
        "6b1935d909ddbfa0cb5bf5cdbe119d852bb7ff39d55f790fd6ea236dae3d59a2",
    ),
    (
        "NobleMemSem.Mem",
        "833f88cb21a605e7152f265bd9094662e1ac848e5df7dfccfd3c23ca02dcd360",
    ),
];

/// Compiled-in StoreWorld allowed transitive base declaration structural digests.
const PINNED_OPTB_STORE_WORLD_ALLOWED_DECLS: &[(&str, &str)] = &[
    (
        "X86_64StoreWorldSem.validateStoreWorldLinked",
        "17e5d7853c11c3938f922632fac6ba1b42ddcb655bca25a6757c6ce9bddcccb4",
    ),
    (
        "X86_64StoreWorldSem.validateStoreWorldLinked_sound",
        "aa0e9b8d2eac7b242869e5c73dd6914e75ee66f101de40b1fcfa9e23b8fefe90",
    ),
    (
        "X86_64StoreWorldSem.checkStoreWorldSafe",
        "406ea973852b304b607c942255ba291d7604e39f5c9e8df386ee1b7a8e1fff08",
    ),
    (
        "X86_64StoreWorldSem.checkStoreWorldSafe_sound",
        "79e2d71989a17e421e93c552550ae6b43251fdee670fd35e5b5abca3f47c513b",
    ),
    (
        "X86_64StoreWorldSem.checkStoreWorldSafeWithCallees",
        "91e18e1ff90e4529a1c4e317a38e4e85512b8a10d760c185781525238f906edf",
    ),
    (
        "X86_64StoreWorldSem.checkStoreWorldSafeWithCallees_sound",
        "1f19e6b6cd75f5adb9d73618b055fa2d7ec0c0b278b56a69fdd02ce8874afc5c",
    ),
    (
        "X86_64StoreWorldSem.swStaticStackBound",
        "31170317eacaaa5acba41ba969c454cc622ea02c1f16475a0a84bf2e2e912f49",
    ),
    (
        "X86_64StoreWorldSem.checkSWEntryPreSat",
        "fc5116007b7eae27b2df43d7dd53fbf1e214bfa7b38f7dffb9eefcafa9fb7b19",
    ),
    (
        "X86_64StoreWorldSem.checkSWEntryPreSat_sound",
        "31e69f4bbab722f51252ac88b775b1f4bd1750fa03d39c5cb86fbab32d4bcf12",
    ),
    (
        "X86_64StoreWorldSem.SWProgSafe",
        "42f9169698e528d486e8ccbc255d372fc2edd05d313d4e48a75003ad5925e55a",
    ),
    (
        "X86_64StoreWorldSem.SWStmtSafe",
        "e3835d7ada016f4472add6b64f4d6d43d8b8b9e3ad885fbd679686bbc49bd0e6",
    ),
    (
        "X86_64StoreWorldSem.SWStmtSafe.eq_11",
        "18a719c57b6d2f872d547dad9e5d6d17ea49a2e636666bbbefea036a25d794df",
    ),
    (
        "X86_64StoreWorldSem.SWStmtSafe.eq_13",
        "8c0447505c45f01b9a794d6a83e51b91abcf374337301aa8da2ae0dcdb2dcd2e",
    ),
    (
        "X86_64StoreWorldSem.evalStoreWorldStmt.eq_11",
        "b063cfc7719d83861779d2b3f1f7c776814aee9bc6b8c8b2f906d82a5808f28a",
    ),
    (
        "X86_64StoreWorldSem.evalStoreWorldStmt.eq_13",
        "0fa1df47f573d3e2c8198b6dbf7578822f64308407d0b049cf8aac76d26df0c4",
    ),
];

impl OptionBPinnedBaseClosure {
    /// Compiled-in minimal closure for pure Lean 4.35 core theorems (zero Noble semantics
    /// imported): protects all Noble/X86_64 semantics namespaces against untrusted spoofing.
    pub fn compiled_in_minimal() -> Self {
        Self {
            closure_id: "compiled-in-minimal/v1",
            required_decl_digests: BTreeMap::new(),
            allowed_base_decl_digests: BTreeMap::new(),
            protected_namespace_prefixes: OPTB_PROTECTED_NOBLE_NAMESPACES
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
        }
    }

    /// Compiled-in pinned `X86_64StoreWorldSem` base closure binding the exact structural BLAKE3
    /// digests of core `StoreWorld` / `CallLink` / `MemSem` semantics declarations and rejecting
    /// any tampered or injected declaration inside protected Noble/X86_64 namespaces.
    pub fn compiled_in_store_world() -> Self {
        let mut required = BTreeMap::new();
        for &(name, hex) in PINNED_OPTB_STORE_WORLD_REQUIRED_DECLS {
            required.insert(name.to_string(), decode_hex32_const(hex));
        }
        let mut allowed = BTreeMap::new();
        for &(name, hex) in PINNED_OPTB_STORE_WORLD_ALLOWED_DECLS {
            allowed.insert(name.to_string(), decode_hex32_const(hex));
        }
        Self {
            closure_id: "compiled-in-store-world/v1",
            required_decl_digests: required,
            allowed_base_decl_digests: allowed,
            protected_namespace_prefixes: OPTB_PROTECTED_NOBLE_NAMESPACES
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
        }
    }

    pub fn closure_id(&self) -> &'static str {
        self.closure_id
    }

    pub fn required_decl_count(&self) -> usize {
        self.required_decl_digests.len()
    }

    pub fn allowed_base_decl_count(&self) -> usize {
        self.allowed_base_decl_digests.len()
    }

    pub fn protected_namespace_prefixes(&self) -> &[String] {
        &self.protected_namespace_prefixes
    }

    #[cfg(test)]
    fn for_test_custom(
        required_decl_digests: BTreeMap<String, [u8; 32]>,
        allowed_base_decl_digests: BTreeMap<String, [u8; 32]>,
        protected_namespace_prefixes: Vec<String>,
    ) -> Self {
        Self {
            closure_id: "test-custom",
            required_decl_digests,
            allowed_base_decl_digests,
            protected_namespace_prefixes,
        }
    }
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
    inductive_siblings: BTreeMap<LeanName, Vec<LeanName>>,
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
        let mut inductive_siblings: BTreeMap<LeanName, Vec<LeanName>> = BTreeMap::new();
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
                    let mut block_types: Vec<LeanName> = Vec::new();
                    let mut block_members: Vec<LeanName> = Vec::new();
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
                                if arr_key == "types" {
                                    block_types.push(name.clone());
                                }
                                block_members.push(name);
                            }
                        }
                    }
                    for ty_name in block_types {
                        inductive_siblings.insert(ty_name, block_members.clone());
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
            inductive_siblings,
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

    /// Compute canonical sharing-invariant Merkle BLAKE3 digest of an exported expression DAG
    /// node in strictly O(V + E) linear time using an explicit heap post-order worklist
    /// (ZERO native recursion — immune to deep-expression stack overflow DoS).
    fn expr_merkle_digest(
        &self,
        root_id: u64,
        expr_memo: &mut BTreeMap<u64, [u8; 32]>,
    ) -> Result<[u8; 32], ReleaseDenial> {
        enum Frame {
            Enter(u64),
            Finish(u64),
        }
        let root = self.strip_mdata(root_id);
        if let Some(&cached) = expr_memo.get(&root) {
            return Ok(cached);
        }
        let mut stack: Vec<Frame> = vec![Frame::Enter(root)];
        let mut expanded: BTreeSet<u64> = BTreeSet::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(raw_id) => {
                    let id = self.strip_mdata(raw_id);
                    if expr_memo.contains_key(&id) || !expanded.insert(id) {
                        continue;
                    }
                    let node = self.exprs.get(&id).ok_or_else(|| {
                        ReleaseDenial::new(
                            "E_OPTB_EXPORT_INVALID",
                            format!("dangling expression reference id {id}"),
                        )
                    })?;
                    stack.push(Frame::Finish(id));
                    match node {
                        RawExportExpr::App { fn_id, arg_id } => {
                            stack.push(Frame::Enter(*arg_id));
                            stack.push(Frame::Enter(*fn_id));
                        }
                        RawExportExpr::Lam { body } => stack.push(Frame::Enter(*body)),
                        RawExportExpr::ForallE { ty, body } => {
                            stack.push(Frame::Enter(*body));
                            stack.push(Frame::Enter(*ty));
                        }
                        RawExportExpr::LetE { val, body } => {
                            stack.push(Frame::Enter(*body));
                            stack.push(Frame::Enter(*val));
                        }
                        RawExportExpr::Proj {
                            type_name: _,
                            idx: _,
                            struct_id,
                        } => stack.push(Frame::Enter(*struct_id)),
                        RawExportExpr::MData { expr } => stack.push(Frame::Enter(*expr)),
                        RawExportExpr::BVar(_)
                        | RawExportExpr::Sort
                        | RawExportExpr::Const { name: _ }
                        | RawExportExpr::NatVal(_)
                        | RawExportExpr::StrVal(_)
                        | RawExportExpr::Other => {}
                    }
                }
                Frame::Finish(id) => {
                    if expr_memo.contains_key(&id) {
                        continue;
                    }
                    let node = self.exprs.get(&id).ok_or_else(|| {
                        ReleaseDenial::new(
                            "E_OPTB_EXPORT_INVALID",
                            format!("dangling expression reference id {id}"),
                        )
                    })?;
                    let lookup = |cid: u64, memo: &BTreeMap<u64, [u8; 32]>| -> Result<[u8; 32], ReleaseDenial> {
                        let sid = self.strip_mdata(cid);
                        memo.get(&sid).copied().ok_or_else(|| {
                            ReleaseDenial::new(
                                "E_OPTB_EXPORT_INVALID",
                                format!("cyclic or missing expression node id {sid}"),
                            )
                        })
                    };
                    let mut hasher = blake3::Hasher::new();
                    hasher.update(b"noble-pcc-optb-expr/v1\0");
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
                            nm.hash_into(&mut hasher);
                        }
                        RawExportExpr::App { fn_id, arg_id } => {
                            let fh = lookup(*fn_id, expr_memo)?;
                            let ah = lookup(*arg_id, expr_memo)?;
                            hasher.update(b"app:");
                            hasher.update(&fh);
                            hasher.update(&ah);
                        }
                        RawExportExpr::Lam { body } => {
                            let bh = lookup(*body, expr_memo)?;
                            hasher.update(b"lam:");
                            hasher.update(&bh);
                        }
                        RawExportExpr::ForallE { ty, body } => {
                            let th = lookup(*ty, expr_memo)?;
                            let bh = lookup(*body, expr_memo)?;
                            hasher.update(b"forall:");
                            hasher.update(&th);
                            hasher.update(&bh);
                        }
                        RawExportExpr::LetE { val, body } => {
                            let vh = lookup(*val, expr_memo)?;
                            let bh = lookup(*body, expr_memo)?;
                            hasher.update(b"let:");
                            hasher.update(&vh);
                            hasher.update(&bh);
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
                            let sh = lookup(*struct_id, expr_memo)?;
                            hasher.update(b"proj:");
                            tn.hash_into(&mut hasher);
                            hasher.update(&idx.to_le_bytes());
                            hasher.update(&sh);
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
                            let eh = lookup(*expr, expr_memo)?;
                            expr_memo.insert(id, eh);
                            continue;
                        }
                        RawExportExpr::Other => {
                            hasher.update(b"other");
                        }
                    }
                    let digest = *hasher.finalize().as_bytes();
                    expr_memo.insert(id, digest);
                }
            }
        }
        expr_memo.get(&root).copied().ok_or_else(|| {
            ReleaseDenial::new(
                "E_OPTB_EXPORT_INVALID",
                format!("failed computing Merkle digest for expression id {root}"),
            )
        })
    }

    /// Iteratively collect every `Const` and `Proj.typeName` referenced anywhere in an expression
    /// DAG rooted at `root_id` (O(V + E), zero native recursion).
    fn collect_expr_deps(
        &self,
        root_id: u64,
        deps: &mut BTreeSet<LeanName>,
    ) -> Result<(), ReleaseDenial> {
        let mut stack: Vec<u64> = vec![root_id];
        let mut visited: BTreeSet<u64> = BTreeSet::new();
        while let Some(raw_id) = stack.pop() {
            let id = self.strip_mdata(raw_id);
            if !visited.insert(id) {
                continue;
            }
            let node = self.exprs.get(&id).ok_or_else(|| {
                ReleaseDenial::new(
                    "E_OPTB_EXPORT_INVALID",
                    format!("dangling expression reference id {id}"),
                )
            })?;
            match node {
                RawExportExpr::Const { name } => {
                    let nm = self.names.get(name).ok_or_else(|| {
                        ReleaseDenial::new(
                            "E_OPTB_EXPORT_INVALID",
                            format!("const references unknown name id {name}"),
                        )
                    })?;
                    deps.insert(nm.clone());
                }
                RawExportExpr::App { fn_id, arg_id } => {
                    stack.push(*fn_id);
                    stack.push(*arg_id);
                }
                RawExportExpr::Lam { body } => stack.push(*body),
                RawExportExpr::ForallE { ty, body } => {
                    stack.push(*ty);
                    stack.push(*body);
                }
                RawExportExpr::LetE { val, body } => {
                    stack.push(*val);
                    stack.push(*body);
                }
                RawExportExpr::Proj {
                    type_name,
                    idx: _,
                    struct_id,
                } => {
                    let tn = self.names.get(type_name).ok_or_else(|| {
                        ReleaseDenial::new(
                            "E_OPTB_EXPORT_INVALID",
                            format!("proj references unknown typeName id {type_name}"),
                        )
                    })?;
                    deps.insert(tn.clone());
                    stack.push(*struct_id);
                }
                RawExportExpr::MData { expr } => stack.push(*expr),
                RawExportExpr::BVar(_)
                | RawExportExpr::Sort
                | RawExportExpr::NatVal(_)
                | RawExportExpr::StrVal(_)
                | RawExportExpr::Other => {}
            }
        }
        Ok(())
    }

    /// Compute canonical content-addressed **transitive Merkle BLAKE3 digest** of a declaration
    /// (`kind`, `name`, `level_params_empty`, `type_expr`, optional `value_expr`, plus the Merkle
    /// digests of every transitively referenced declaration in `all_decls`).
    ///
    /// Records every visited declaration into `authorized` so protected-namespace anti-injection
    /// authorizes strictly the exact Merkle-pinned transitive closure of compiled-in roots.
    fn compute_transitive_decl_digest(
        &self,
        name: &LeanName,
        visiting: &mut BTreeSet<LeanName>,
        decl_memo: &mut BTreeMap<LeanName, [u8; 32]>,
        expr_memo: &mut BTreeMap<u64, [u8; 32]>,
        authorized: &mut BTreeSet<LeanName>,
        decl_depth: usize,
    ) -> Result<([u8; 32], bool), ReleaseDenial> {
        if decl_depth > MAX_OPTB_EXPR_DEPTH {
            return Err(ReleaseDenial::new(
                "E_OPTB_EXPORT_INVALID",
                "declaration dependency depth limit exceeded while hashing base closure",
            ));
        }
        if visiting.contains(name) {
            let mut cyc = blake3::Hasher::new();
            cyc.update(b"noble-pcc-optb-cycle/v1\0");
            name.hash_into(&mut cyc);
            return Ok((*cyc.finalize().as_bytes(), true));
        }
        if let Some(&cached) = decl_memo.get(name) {
            authorized.insert(name.clone());
            return Ok((cached, false));
        }
        let decl = self.all_decls.get(name).ok_or_else(|| {
            ReleaseDenial::new(
                "E_OPTB_UNPINNED_BASE_DECL",
                format!(
                    "declaration `{}` absent from Option B export DAG",
                    name.display_lossy()
                ),
            )
        })?;
        let RawExportDecl {
            kind,
            level_params_empty,
            type_expr,
            value_expr,
        } = *decl;

        visiting.insert(name.clone());
        authorized.insert(name.clone());

        let mut hasher = blake3::Hasher::new();
        hasher.update(OPTB_BASE_DECL_DIGEST_DOMAIN.as_bytes());
        hasher.update(&[0u8]);
        hasher.update(kind.as_bytes());
        hasher.update(&[0u8]);
        name.hash_into(&mut hasher);
        hasher.update(&[0u8, u8::from(level_params_empty)]);

        let mut deps = BTreeSet::new();
        let ty_hash = self.expr_merkle_digest(type_expr, expr_memo)?;
        hasher.update(&ty_hash);
        self.collect_expr_deps(type_expr, &mut deps)?;
        match value_expr {
            Some(v) => {
                hasher.update(&[1u8]);
                let val_hash = self.expr_merkle_digest(v, expr_memo)?;
                hasher.update(&val_hash);
                self.collect_expr_deps(v, &mut deps)?;
            }
            None => {
                hasher.update(&[0u8]);
            }
        }
        if let Some(siblings) = self.inductive_siblings.get(name) {
            let mut block_set: BTreeSet<&LeanName> = BTreeSet::new();
            for sib in siblings {
                block_set.insert(sib);
                authorized.insert(sib.clone());
                if sib == name {
                    continue;
                }
                if let Some(sdecl) = self.all_decls.get(sib) {
                    let RawExportDecl {
                        kind: skind,
                        level_params_empty: s_lp,
                        type_expr: s_ty,
                        value_expr: _,
                    } = *sdecl;
                    hasher.update(b"ind-sib:");
                    hasher.update(skind.as_bytes());
                    hasher.update(&[0u8]);
                    sib.hash_into(&mut hasher);
                    hasher.update(&[0u8, u8::from(s_lp)]);
                    let s_ty_hash = self.expr_merkle_digest(s_ty, expr_memo)?;
                    hasher.update(&s_ty_hash);
                    self.collect_expr_deps(s_ty, &mut deps)?;
                }
            }
            for sib in block_set {
                deps.remove(sib);
            }
        }

        let mut hit_cycle = false;
        hasher.update(&(deps.len() as u64).to_le_bytes());
        for dep in deps {
            if self.all_decls.contains_key(&dep) {
                let (dep_digest, dep_cyc) = self.compute_transitive_decl_digest(
                    &dep,
                    visiting,
                    decl_memo,
                    expr_memo,
                    authorized,
                    decl_depth + 1,
                )?;
                hit_cycle |= dep_cyc;
                hasher.update(b"dep:");
                dep.hash_into(&mut hasher);
                hasher.update(&dep_digest);
            } else {
                hasher.update(b"ext:");
                dep.hash_into(&mut hasher);
            }
        }

        visiting.remove(name);
        let digest = *hasher.finalize().as_bytes();
        if !hit_cycle {
            decl_memo.insert(name.clone(), digest);
        }
        Ok((digest, hit_cycle))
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

/// Compute the canonical transitive Merkle structural digest of a named declaration in a raw
/// NDJSON export (useful for pinning trusted base closure declarations).
pub fn compute_pinned_base_decl_digest(
    raw_ndjson: &[u8],
    decl_name: &str,
) -> Result<[u8; 32], ReleaseDenial> {
    let dag = OptionBExportDag::parse(raw_ndjson)?;
    let key = LeanName::from_dotted_str(decl_name);
    let mut visiting = BTreeSet::new();
    let mut decl_memo = BTreeMap::new();
    let mut expr_memo = BTreeMap::new();
    let mut authorized = BTreeSet::new();
    let (digest, _) = dag.compute_transitive_decl_digest(
        &key,
        &mut visiting,
        &mut decl_memo,
        &mut expr_memo,
        &mut authorized,
        0,
    )?;
    Ok(digest)
}

/// Clean, consumer-owned external verifier for Option B raw NDJSON exports.
///
/// Enforces §9.2 item 4 from scratch without importing any untrusted `.olean`:
/// 1. Valid `meta.format.version`,
/// 2. Zero unauthorized axioms (`⊆ RELEASE_PERMITTED_AXIOMS`),
/// 3. Compiled-in pinned base declaration closure digests + protected namespace anti-injection,
/// 4. Monomorphic target theorem (`levelParams == []`),
/// 5. Exact structural AST equality against `expected_prop`,
/// 6. Exact 4-layer hash-addressed identity binding (`spec_id`, `contract_id`, `abi_id`,
///    `candidate_ssa_blake3`, `artifact_blake3` — zero filename/symbol coupling).
pub fn verify_option_b_export(
    raw_ndjson: &[u8],
    binding: &OptionBTargetBinding,
    expected_prop: &OptionBExprAst,
    pinned_base: &OptionBPinnedBaseClosure,
) -> Result<VerifiedOptionBExport, ReleaseDenial> {
    let OptionBTargetBinding {
        spec_id,
        contract_id,
        abi_id,
        candidate_ssa_blake3,
        artifact_blake3,
        ref theorem_name,
    } = *binding;
    let OptionBPinnedBaseClosure {
        closure_id: _,
        ref required_decl_digests,
        ref allowed_base_decl_digests,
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

    // 2. Audit pinned base declarations via transitive Merkle roots & reject injected/tampered
    //    declarations under protected namespaces.
    let mut visiting: BTreeSet<LeanName> = BTreeSet::new();
    let mut decl_memo: BTreeMap<LeanName, [u8; 32]> = BTreeMap::new();
    let mut expr_memo: BTreeMap<u64, [u8; 32]> = BTreeMap::new();
    let mut authorized_base: BTreeSet<LeanName> = BTreeSet::new();

    for (req_name, expected_digest) in required_decl_digests {
        let req_key = LeanName::from_dotted_str(req_name);
        if !dag.all_decls.contains_key(&req_key) {
            return Err(ReleaseDenial::new(
                "E_OPTB_UNPINNED_BASE_DECL",
                format!("required pinned base declaration `{req_name}` missing from export DAG"),
            ));
        }
        let (actual_digest, _) = dag.compute_transitive_decl_digest(
            &req_key,
            &mut visiting,
            &mut decl_memo,
            &mut expr_memo,
            &mut authorized_base,
            0,
        )?;
        if actual_digest != *expected_digest {
            return Err(ReleaseDenial::new(
                "E_OPTB_UNPINNED_BASE_DECL",
                format!(
                    "pinned base declaration `{req_name}` Merkle digest `{}` disagrees with compiled-in pin `{}`",
                    encode_hex32(&actual_digest),
                    encode_hex32(expected_digest)
                ),
            ));
        }
    }

    for (allow_name, expected_digest) in allowed_base_decl_digests {
        let allow_key = LeanName::from_dotted_str(allow_name);
        if !dag.all_decls.contains_key(&allow_key) {
            continue;
        }
        let (actual_digest, _) = dag.compute_transitive_decl_digest(
            &allow_key,
            &mut visiting,
            &mut decl_memo,
            &mut expr_memo,
            &mut authorized_base,
            0,
        )?;
        if actual_digest != *expected_digest {
            return Err(ReleaseDenial::new(
                "E_OPTB_UNPINNED_BASE_DECL",
                format!(
                    "allowed base declaration `{allow_name}` Merkle digest `{}` disagrees with compiled-in pin `{}`",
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
        if in_protected_ns && !authorized_base.contains(decl_name) {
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

    // 4. Enforce exact 4-layer hash-addressed identity binding (zero filename/symbol coupling).
    dag.verify_bound_string_def(OPTB_BINDING_DEF_SPEC_ID, &encode_hex32(&spec_id))?;
    dag.verify_bound_string_def(OPTB_BINDING_DEF_CONTRACT_ID, &encode_hex32(&contract_id))?;
    dag.verify_bound_string_def(OPTB_BINDING_DEF_ABI_ID, &encode_hex32(&abi_id))?;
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
            spec_id,
            contract_id,
            abi_id,
            candidate_ssa_blake3,
            artifact_blake3,
            theorem_name: theorem_name.clone(),
        },
    })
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

    pub fn leanchecker_paranoid_passed(&self) -> bool {
        self.leanchecker_paranoid_passed
    }

    pub fn trust_model(&self) -> &'static str {
        self.trust_model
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

fn validate_paranoid_from_export_output(stdout: &str, stderr: &str) -> Result<(), String> {
    let expected_sentinel = "Lean default kernel accepts the solution";
    if !stdout.lines().any(|line| line.trim() == expected_sentinel) {
        return Err(format!(
            "missing required stdout sentinel `{expected_sentinel}` (stdout=`{stdout}`)"
        ));
    }
    let combined = format!("{stdout}\n{stderr}").to_ascii_lowercase();
    for forbidden in [
        "rejects the solution",
        "(kernel)",
        "unknown constant",
        "uncaught exception",
        "error:",
    ] {
        if combined.contains(forbidden) {
            return Err(format!(
                "unexpected diagnostic `{forbidden}` in leanchecker-paranoid output"
            ));
        }
    }
    Ok(())
}

/// Replay a `VerifiedOptionBExport` through ALL THREE independent trusted kernels on the exact
/// same immutable `0o400` NDJSON export file (ZERO `.olean` loading):
/// 1. Pinned `nanoda_bin` (strict `8_388_608`-byte stack, `unpermitted_axiom_hard_error: true`,
///    `unsafe_permit_all_axioms: false`, `permitted_axioms: RELEASE_PERMITTED_AXIOMS`),
/// 2. Pinned `con-ron --verified --jobs=1`, AND
/// 3. Pinned `leanchecker-paranoid --fresh --from-export --verbose` with scrubbed env & empty
///    `LEAN_PATH`.
///
/// Emits `RELEASE_TRUST_MODEL` inside `OptionBReplayVerdict` ONLY when all three kernels pass.
/// Wipes its ephemeral replay directory unconditionally on drop.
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

    // 3. Pinned `leanchecker-paranoid --fresh --from-export --verbose` on the exact same
    //    immutable NDJSON export file (EMPTY `LEAN_PATH` — ZERO `.olean` files loaded!).
    let mut par_cmd = Command::new(toolchain.leanchecker_paranoid_bin());
    par_cmd
        .arg("--fresh")
        .arg("--from-export")
        .arg("--verbose")
        .arg(&export_path);
    apply_scrubbed_lean_env_with_paths(
        &mut par_cmd,
        toolchain.lean_bin(),
        &cwd,
        &home,
        &tmp,
        &[],
    );
    let par_out = run_pinned_cmd_bounded(
        par_cmd,
        timeout_ms,
        "optb leanchecker-paranoid --fresh --from-export",
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
    )?;
    if !par_out.success || par_out.exit_code != Some(0) {
        return Err(ReleaseDenial::new(
            "E_OPTB_PARANOID_FAILED",
            format!(
                "pinned leanchecker-paranoid --fresh --from-export rejected Option B export `{}` (exit {:?}): {}\n{}",
                verified.binding().theorem_name,
                par_out.exit_code,
                par_out.stdout,
                par_out.stderr
            ),
        ));
    }
    if let Err(reason) = validate_paranoid_from_export_output(&par_out.stdout, &par_out.stderr) {
        return Err(ReleaseDenial::new(
            "E_OPTB_PARANOID_FAILED",
            format!(
                "pinned leanchecker-paranoid --fresh --from-export sentinel check failed for `{}`: {reason}",
                verified.binding().theorem_name
            ),
        ));
    }

    Ok(OptionBReplayVerdict {
        export_blake3: verified.export_blake3(),
        nanoda_declarations_checked,
        nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
        con_ron_declarations_checked,
        leanchecker_paranoid_passed: true,
        trust_model: RELEASE_TRUST_MODEL,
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
            self.def_str(OPTB_BINDING_DEF_SPEC_ID, &encode_hex32(&binding.spec_id));
            self.def_str(
                OPTB_BINDING_DEF_CONTRACT_ID,
                &encode_hex32(&binding.contract_id),
            );
            self.def_str(OPTB_BINDING_DEF_ABI_ID, &encode_hex32(&binding.abi_id));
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

    fn sample_binding(
        spec_seed: u8,
        contract_seed: u8,
        abi_seed: u8,
        cand_seed: u8,
        art_seed: u8,
    ) -> OptionBTargetBinding {
        OptionBTargetBinding {
            spec_id: [spec_seed; 32],
            contract_id: [contract_seed; 32],
            abi_id: [abi_seed; 32],
            candidate_ssa_blake3: [cand_seed; 32],
            artifact_blake3: [art_seed; 32],
            theorem_name: "optb_target_prop".to_string(),
        }
    }

    fn render_binding_defs_lean(binding: &OptionBTargetBinding) -> String {
        format!(
            "def {spec_def} : String := \"{spec}\"\n\
             def {contract_def} : String := \"{contract}\"\n\
             def {abi_def} : String := \"{abi}\"\n\
             def {ssa_def} : String := \"{ssa}\"\n\
             def {art_def} : String := \"{art}\"\n",
            spec_def = OPTB_BINDING_DEF_SPEC_ID,
            spec = encode_hex32(&binding.spec_id),
            contract_def = OPTB_BINDING_DEF_CONTRACT_ID,
            contract = encode_hex32(&binding.contract_id),
            abi_def = OPTB_BINDING_DEF_ABI_ID,
            abi = encode_hex32(&binding.abi_id),
            ssa_def = OPTB_BINDING_DEF_CANDIDATE_SSA,
            ssa = encode_hex32(&binding.candidate_ssa_blake3),
            art_def = OPTB_BINDING_DEF_ARTIFACT,
            art = encode_hex32(&binding.artifact_blake3),
        )
    }

    fn binding_export_roots(theorem_name: &str) -> Vec<&str> {
        vec![
            theorem_name,
            OPTB_BINDING_DEF_SPEC_ID,
            OPTB_BINDING_DEF_CONTRACT_ID,
            OPTB_BINDING_DEF_ABI_ID,
            OPTB_BINDING_DEF_CANDIDATE_SSA,
            OPTB_BINDING_DEF_ARTIFACT,
        ]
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

    fn minimal_base_closure() -> OptionBPinnedBaseClosure {
        OptionBPinnedBaseClosure::compiled_in_minimal()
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

    #[test]
    #[ignore = "requires NixOS pinned Lean 4.35 + bwrap/prlimit self-hosted runner"]
    fn kill_optb_live_seccomp_no_new_privs_cap_drop_and_out_tamper() {
        let policy = OptionBSandboxPolicy::default_hardened().expect("hardened policy");
        let tc = PinnedToolchain::pinned_for_test();

        // 1. Verify inside the sandbox that Seccomp: 2, NoNewPrivs: 1, CapEff: 0000000000000000.
        let src_status = r#"
#eval (do
  let status ← IO.FS.readFile "/proc/self/status"
  let lines := status.splitOn "\n"
  let hasSeccomp := lines.any (fun l => l.startsWith "Seccomp:" && l.endsWith "2")
  let hasNoNewPrivs := lines.any (fun l => l.startsWith "NoNewPrivs:" && l.endsWith "1")
  let hasZeroCap := lines.any (fun l => l.startsWith "CapEff:" && l.endsWith "0000000000000000")
  if hasSeccomp && hasNoNewPrivs && hasZeroCap then
    throw (IO.userError "HARDENED_SECCOMP_CAPDROP_ACTIVE")
  else
    pure () : IO Unit)
theorem optb_target_prop : True := trivial
"#;
        let err = elaborate_and_export_in_sandbox(
            &policy,
            &tc,
            "SeccompVerify",
            src_status,
            &["optb_target_prop"],
            None,
        )
        .expect_err("seccomp/cap-drop verification sentinel must fire");
        assert_eq!(err.code, "E_OPTB_SANDBOX_ESCAPE_OR_FAILED", "err={err}");
        assert!(
            err.message.contains("HARDENED_SECCOMP_CAPDROP_ACTIVE"),
            "expected active seccomp+NoNewPrivs+CapEff=0 sentinel, got: {err}"
        );

        // 2. Untrusted Lean attempting to plant a smuggled `.olean` into `/out` MUST fail closed
        //    with `E_OPTB_FORBIDDEN_CROSSING_ARTIFACT`.
        let src_plant = r#"
#eval IO.FS.writeFile "/out/Evil.olean" "SMUGGLED"
theorem optb_target_prop : True := trivial
"#;
        let err_plant = elaborate_and_export_in_sandbox(
            &policy,
            &tc,
            "OutTamper",
            src_plant,
            &["optb_target_prop"],
            None,
        )
        .expect_err("planting artifact in /out during elaboration must fail closed");
        assert_eq!(
            err_plant.code, "E_OPTB_FORBIDDEN_CROSSING_ARTIFACT",
            "err={err_plant}"
        );
    }

    #[test]
    #[ignore = "requires NixOS pinned Lean 4.35 + bwrap/prlimit self-hosted runner"]
    fn kill_optb_live_dos_nproc_fork_bomb() {
        let base_policy = OptionBSandboxPolicy::default_hardened().expect("hardened policy");
        let tight = base_policy
            .with_quotas(10, 8 * 1024 * 1024 * 1024, 10_000, 1024 * 1024)
            .expect("quotas")
            .with_hardened_limits(8, 128 * 1024 * 1024, 64 * 1024 * 1024)
            .expect("tight nproc");
        let tc = PinnedToolchain::pinned_for_test();
        let src = r#"
#eval (do
  let mut tasks : Array (Task (Except IO.Error Unit)) := #[]
  for _ in [:128] do
    let t ← IO.asTask (do IO.sleep 5000)
    tasks := tasks.push t
  IO.println tasks.size : IO Unit)
theorem optb_target_prop : True := trivial
"#;
        let err = elaborate_and_export_in_sandbox(
            &tight,
            &tc,
            "DosNproc",
            src,
            &["optb_target_prop"],
            None,
        )
        .expect_err("thread/process bomb under tight RLIMIT_NPROC must fail closed");
        assert_eq!(err.code, "E_OPTB_SANDBOX_RESOURCE_LIMIT", "err={err}");
    }

    #[test]
    #[ignore = "requires NixOS pinned Lean 4.35 + bwrap/prlimit self-hosted runner"]
    fn kill_optb_live_dos_work_and_out_tmpfs_exhaustion() {
        let base_policy = OptionBSandboxPolicy::default_hardened().expect("hardened policy");
        let tc = PinnedToolchain::pinned_for_test();

        // 1. Exhaust bounded `--size 2097152 --tmpfs /work` (2 MiB cap, attempt 8 MiB write).
        let tight_work = base_policy
            .with_hardened_limits(64, 2 * 1024 * 1024, 64 * 1024 * 1024)
            .expect("tight /work tmpfs");
        let src_work = r#"
#eval (do
  let chunk := ByteArray.mk (Array.replicate (1024 * 1024) 0x41)
  let h ← IO.FS.Handle.mk "/work/bomb.bin" .write
  for _ in [:8] do
    h.write chunk
  h.flush : IO Unit)
theorem optb_target_prop : True := trivial
"#;
        let err_work = elaborate_and_export_in_sandbox(
            &tight_work,
            &tc,
            "DosWorkTmpfs",
            src_work,
            &["optb_target_prop"],
            None,
        )
        .expect_err("filling /work tmpfs past cap must fail closed");
        assert_eq!(
            err_work.code, "E_OPTB_SANDBOX_RESOURCE_LIMIT",
            "err={err_work}"
        );

        // 2. Exhaust bounded `--size 4096 --tmpfs /out` (4 KiB cap < NDJSON export size).
        let tight_out = base_policy
            .with_hardened_limits(64, 128 * 1024 * 1024, 4096)
            .expect("tight /out tmpfs");
        let src_out = r#"
theorem optb_target_prop : Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero) = Nat.succ (Nat.succ Nat.zero) := rfl
"#;
        let err_out = elaborate_and_export_in_sandbox(
            &tight_out,
            &tc,
            "DosOutTmpfs",
            src_out,
            &["optb_target_prop"],
            None,
        )
        .expect_err("filling /out tmpfs past cap must fail closed");
        assert_eq!(
            err_out.code, "E_OPTB_SANDBOX_RESOURCE_LIMIT",
            "err={err_out}"
        );
    }

    // ------------------------------------------------------------------------
    // Attack (c): Namespace/Definition Shadowing & Weakened-Proposition DAGs
    // ------------------------------------------------------------------------

    #[test]
    fn kill_optb_shadowed_namespace_and_weakened_proposition() {
        let binding = sample_binding(0x11, 0x22, 0x33, 0xAA, 0xBB);
        let expected = expected_nat_add_one_one_ast();
        let base = minimal_base_closure();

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

    #[test]
    #[ignore = "requires NixOS pinned Lean 4.35 + bwrap/prlimit self-hosted runner"]
    fn kill_optb_live_bwrap_weakened_shadowed_and_polymorphic_proposition() {
        let policy = OptionBSandboxPolicy::default_hardened().expect("hardened policy");
        let tc = PinnedToolchain::pinned_for_test();
        let binding = sample_binding(0x11, 0x22, 0x33, 0xAA, 0xBB);
        let expected = expected_nat_add_one_one_ast();
        let base = minimal_base_closure();
        let bind_defs = render_binding_defs_lean(&binding);
        let roots = binding_export_roots("optb_target_prop");

        // (c1-live) Weakened hypothesis `False -> (1 + 1 = 2)` elaborated live in bwrap+leanexport
        let src_weak = format!(
            "{bind_defs}\ntheorem optb_target_prop : False → Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero) = Nat.succ (Nat.succ Nat.zero) := False.elim\n"
        );
        let exp_weak =
            elaborate_and_export_in_sandbox(&policy, &tc, "LiveWeak", &src_weak, &roots, None)
                .expect("live sandbox export of weakened theorem");
        let err_weak = verify_option_b_export(exp_weak.raw_ndjson(), &binding, &expected, &base)
            .expect_err("live weakened proposition must fail closed");
        assert_eq!(err_weak.code, "E_OPTB_PROPOSITION_MISMATCH", "err={err_weak}");

        // (c2-live) Shadowed `EvilShadow.Eq` elaborated live in bwrap+leanexport
        let src_shadow = format!(
            "{bind_defs}\nnamespace EvilShadow\ninductive Eq {{α : Sort u}} (a : α) : α → Prop | refl : Eq a a\nend EvilShadow\ntheorem optb_target_prop : EvilShadow.Eq (Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero)) (Nat.succ (Nat.succ Nat.zero)) := EvilShadow.Eq.refl\n"
        );
        let exp_shadow =
            elaborate_and_export_in_sandbox(&policy, &tc, "LiveShadow", &src_shadow, &roots, None)
                .expect("live sandbox export of shadowed Eq theorem");
        let err_shadow =
            verify_option_b_export(exp_shadow.raw_ndjson(), &binding, &expected, &base)
                .expect_err("live shadowed Eq proposition must fail closed");
        assert_eq!(
            err_shadow.code, "E_OPTB_PROPOSITION_MISMATCH",
            "err={err_shadow}"
        );

        // (c3-live) Tautology `2 = 2` elaborated live in bwrap+leanexport
        let src_taut = format!(
            "{bind_defs}\ntheorem optb_target_prop : Nat.succ (Nat.succ Nat.zero) = Nat.succ (Nat.succ Nat.zero) := rfl\n"
        );
        let exp_taut =
            elaborate_and_export_in_sandbox(&policy, &tc, "LiveTaut", &src_taut, &roots, None)
                .expect("live sandbox export of tautology theorem");
        let err_taut = verify_option_b_export(exp_taut.raw_ndjson(), &binding, &expected, &base)
            .expect_err("live tautology proposition must fail closed");
        assert_eq!(err_taut.code, "E_OPTB_PROPOSITION_MISMATCH", "err={err_taut}");

        // (c4-live) Universe-polymorphic theorem elaborated live in bwrap+leanexport
        let src_poly = format!(
            "{bind_defs}\ntheorem optb_target_prop.{{u}} : let _ : Sort (u + 1) := Sort u; Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero) = Nat.succ (Nat.succ Nat.zero) := rfl\n"
        );
        let exp_poly =
            elaborate_and_export_in_sandbox(&policy, &tc, "LivePoly", &src_poly, &roots, None)
                .expect("live sandbox export of polymorphic theorem");
        let err_poly = verify_option_b_export(exp_poly.raw_ndjson(), &binding, &expected, &base)
            .expect_err("live polymorphic theorem must fail closed");
        assert_eq!(err_poly.code, "E_OPTB_POLYMORPHIC_THEOREM", "err={err_poly}");
    }

    // ------------------------------------------------------------------------
    // Attack (d): Unpinned/Tampered Base Declarations & Unauthorized Axioms
    // ------------------------------------------------------------------------

    #[test]
    fn kill_optb_forbidden_axioms() {
        let binding = sample_binding(0x11, 0x22, 0x33, 0xAA, 0xBB);
        let expected = expected_nat_add_one_one_ast();
        let base = minimal_base_closure();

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
    #[ignore = "requires NixOS pinned Lean 4.35 + bwrap/prlimit self-hosted runner"]
    fn kill_optb_live_bwrap_forbidden_axiom_and_protected_ns_injection() {
        let policy = OptionBSandboxPolicy::default_hardened().expect("hardened policy");
        let tc = PinnedToolchain::pinned_for_test();
        let binding = sample_binding(0x11, 0x22, 0x33, 0xAA, 0xBB);
        let expected = expected_nat_add_one_one_ast();
        let base = minimal_base_closure();
        let bind_defs = render_binding_defs_lean(&binding);
        let roots = binding_export_roots("optb_target_prop");

        // (d1-live) `sorry` (`sorryAx`) elaborated live in bwrap+leanexport
        let src_sorry = format!(
            "{bind_defs}\ntheorem optb_target_prop : Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero) = Nat.succ (Nat.succ Nat.zero) := sorry\n"
        );
        let exp_sorry =
            elaborate_and_export_in_sandbox(&policy, &tc, "LiveSorry", &src_sorry, &roots, None)
                .expect("live sandbox export of sorry theorem");
        let err_sorry = verify_option_b_export(exp_sorry.raw_ndjson(), &binding, &expected, &base)
            .expect_err("live sorryAx must fail closed");
        assert_eq!(err_sorry.code, "E_OPTB_FORBIDDEN_AXIOM", "err={err_sorry}");

        // (d2-live) Custom user axiom elaborated live in bwrap+leanexport
        let src_ax = format!(
            "{bind_defs}\naxiom evilCustomAx : Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero) = Nat.succ (Nat.succ Nat.zero)\ntheorem optb_target_prop : Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero) = Nat.succ (Nat.succ Nat.zero) := evilCustomAx\n"
        );
        let exp_ax =
            elaborate_and_export_in_sandbox(&policy, &tc, "LiveCustomAx", &src_ax, &roots, None)
                .expect("live sandbox export of custom axiom theorem");
        let err_ax = verify_option_b_export(exp_ax.raw_ndjson(), &binding, &expected, &base)
            .expect_err("live custom axiom must fail closed");
        assert_eq!(err_ax.code, "E_OPTB_FORBIDDEN_AXIOM", "err={err_ax}");

        // (d3-live) `native_decide` (`Lean.ofReduceBool`) elaborated live in bwrap+leanexport
        let src_nd = format!(
            "{bind_defs}\ntheorem optb_target_prop : Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero) = Nat.succ (Nat.succ Nat.zero) := by native_decide\n"
        );
        let exp_nd =
            elaborate_and_export_in_sandbox(&policy, &tc, "LiveNativeDec", &src_nd, &roots, None)
                .expect("live sandbox export of native_decide theorem");
        let err_nd = verify_option_b_export(exp_nd.raw_ndjson(), &binding, &expected, &base)
            .expect_err("live native_decide must fail closed");
        assert_eq!(err_nd.code, "E_OPTB_FORBIDDEN_AXIOM", "err={err_nd}");

        // (d4-live) Injected declaration inside protected Noble semantics namespace
        // `X86_64StoreWorldSem.fakeInjected` elaborated live in bwrap+leanexport
        let src_inj = format!(
            "{bind_defs}\nnamespace X86_64StoreWorldSem\ndef fakeInjected : Nat := 0\nend X86_64StoreWorldSem\ntheorem optb_target_prop : Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero) = Nat.succ (Nat.succ Nat.zero) := by\n  have _ := X86_64StoreWorldSem.fakeInjected\n  rfl\n"
        );
        let mut roots_inj = roots.clone();
        roots_inj.push("X86_64StoreWorldSem.fakeInjected");
        let exp_inj =
            elaborate_and_export_in_sandbox(&policy, &tc, "LiveInjected", &src_inj, &roots_inj, None)
                .expect("live sandbox export of injected protected-ns decl");
        let err_inj = verify_option_b_export(exp_inj.raw_ndjson(), &binding, &expected, &base)
            .expect_err("live injected protected-namespace decl must fail closed");
        assert_eq!(
            err_inj.code, "E_OPTB_UNPINNED_BASE_DECL",
            "err={err_inj}"
        );
    }

    #[test]
    fn kill_optb_unpinned_or_tampered_base_decl() {
        let binding = sample_binding(0x11, 0x22, 0x33, 0xAA, 0xBB);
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
        let pinned_base = OptionBPinnedBaseClosure::for_test_custom(
            BTreeMap::from([("NobleBase.magicConst".to_string(), pinned_digest)]),
            BTreeMap::new(),
            vec!["NobleBase.".to_string()],
        );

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
    // Attack (e): Cross-Layer / Cross-Candidate / Cross-Artifact Substitution
    // ------------------------------------------------------------------------

    #[test]
    fn kill_optb_cross_slot_and_cross_candidate_substitution() {
        let binding_a = sample_binding(0x11, 0x22, 0x33, 0x44, 0x55);
        let expected = expected_nat_add_one_one_ast();
        let base = minimal_base_closure();

        let mut b = OptBTestDagBuilder::new();
        b.add_binding_defs(&binding_a);
        let target = b.build_nat_add_one_one_eq("Eq");
        let proof = b.c("Eq.refl");
        b.thm("optb_target_prop", &[], target, proof);
        let export_a = b.finish();

        // Valid for `(spec_A, contract_A, abi_A, ssa_A, art_A)`
        verify_option_b_export(&export_a, &binding_a, &expected, &base)
            .expect("matching 4-layer hash binding must pass");

        // Cross-layer substitutions on EVERY layer MUST fail closed with `E_OPTB_BINDING_MISMATCH`.
        for (label, mutated) in [
            ("spec_id", sample_binding(0x91, 0x22, 0x33, 0x44, 0x55)),
            ("contract_id", sample_binding(0x11, 0x92, 0x33, 0x44, 0x55)),
            ("abi_id", sample_binding(0x11, 0x22, 0x93, 0x44, 0x55)),
            ("candidate_ssa_blake3", sample_binding(0x11, 0x22, 0x33, 0x94, 0x55)),
            ("artifact_blake3", sample_binding(0x11, 0x22, 0x33, 0x44, 0x95)),
        ] {
            let err = verify_option_b_export(&export_a, &mutated, &expected, &base)
                .expect_err("cross-layer hash substitution must fail closed");
            assert_eq!(err.code, "E_OPTB_BINDING_MISMATCH", "layer={label} err={err}");
        }
    }

    #[test]
    #[ignore = "requires NixOS pinned Lean 4.35 + bwrap/prlimit self-hosted runner"]
    fn kill_optb_live_bwrap_cross_layer_binding_substitution() {
        let policy = OptionBSandboxPolicy::default_hardened().expect("hardened policy");
        let tc = PinnedToolchain::pinned_for_test();
        let binding_a = sample_binding(0x10, 0x20, 0x30, 0x40, 0x50);
        let expected = expected_nat_add_one_one_ast();
        let base = minimal_base_closure();

        let src = format!(
            "{}\ntheorem optb_target_prop : Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero) = Nat.succ (Nat.succ Nat.zero) := rfl\n",
            render_binding_defs_lean(&binding_a)
        );
        let roots = binding_export_roots("optb_target_prop");
        let sandboxed =
            elaborate_and_export_in_sandbox(&policy, &tc, "LiveBindSub", &src, &roots, None)
                .expect("live sandbox export of bound proof");

        // Exact 4-layer hash tuple passes.
        verify_option_b_export(sandboxed.raw_ndjson(), &binding_a, &expected, &base)
            .expect("matching live 4-layer hash binding must pass");

        // Presenting the live export for any mutated hash layer MUST fail closed.
        for (label, mutated) in [
            ("spec_id", sample_binding(0xF0, 0x20, 0x30, 0x40, 0x50)),
            ("contract_id", sample_binding(0x10, 0xF1, 0x30, 0x40, 0x50)),
            ("abi_id", sample_binding(0x10, 0x20, 0xF2, 0x40, 0x50)),
            ("candidate_ssa_blake3", sample_binding(0x10, 0x20, 0x30, 0xF3, 0x50)),
            ("artifact_blake3", sample_binding(0x10, 0x20, 0x30, 0x40, 0xF4)),
        ] {
            let err = verify_option_b_export(sandboxed.raw_ndjson(), &mutated, &expected, &base)
                .expect_err("live cross-layer substitution must fail closed");
            assert_eq!(err.code, "E_OPTB_BINDING_MISMATCH", "layer={label} err={err}");
        }
    }

    // ------------------------------------------------------------------------
    // P0-A & P1-3 Structural Hardening Tests
    // ------------------------------------------------------------------------

    #[test]
    fn kill_optb_p0a_guillemet_name_collision_and_leanexport_inductive_block() {
        let binding = sample_binding(0x11, 0x22, 0x33, 0xAA, 0xBB);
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
            &minimal_base_closure(),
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
        let pinned_base = OptionBPinnedBaseClosure::for_test_custom(
            BTreeMap::from([("NobleBase.magicConst".to_string(), pinned_digest)]),
            BTreeMap::new(),
            vec!["NobleBase.".to_string()],
        );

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
        let binding = sample_binding(0x11, 0x22, 0x33, 0xAA, 0xBB);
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
        let pinned_base = OptionBPinnedBaseClosure::for_test_custom(
            BTreeMap::from([("NobleBase.magicConst".to_string(), pinned_digest)]),
            BTreeMap::new(),
            vec!["NobleBase.".to_string()],
        );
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
                &minimal_base_closure(),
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
                &minimal_base_closure(),
            )
            .expect_err("duplicate `in` index MUST fail closed");
            assert_eq!(e_dup.code, "E_OPTB_EXPORT_INVALID");
        }
    }

    // ------------------------------------------------------------------------
    // Positive Control (f): End-to-End Live OS Sandbox -> Verify -> Triple-Kernel Replay
    // (`nanoda_bin` 8 MiB + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`)
    // ------------------------------------------------------------------------

    #[test]
    #[ignore = "requires NixOS pinned Lean 4.35 + bwrap/prlimit self-hosted runner"]
    fn positive_control_optb_live_sandbox_verify_and_triple_kernel_replay() {
        let policy = OptionBSandboxPolicy::default_hardened().expect("hardened policy");
        let tc = PinnedToolchain::pinned_for_test();
        let binding = sample_binding(0x01, 0x02, 0x03, 0xA5, 0x5A);

        let src = format!(
            "{}\ntheorem optb_target_prop : Nat.add (Nat.succ Nat.zero) (Nat.succ Nat.zero) = Nat.succ (Nat.succ Nat.zero) := rfl\n",
            render_binding_defs_lean(&binding)
        );
        let roots = binding_export_roots("optb_target_prop");

        // 1. Elaborate & export strictly inside disposable OS sandbox (zero `.olean` crossing).
        let sandboxed =
            elaborate_and_export_in_sandbox(&policy, &tc, "OptbPosCtrl", &src, &roots, None)
                .expect("live sandbox elaboration & export must succeed");
        assert!(!sandboxed.raw_ndjson().is_empty());

        // 2. Clean external consumer-owned AST + axiom + compiled-in base closure + 4-layer hash verification.
        let expected_ast = expected_nat_add_one_one_ast();
        let verified = verify_option_b_export(
            sandboxed.raw_ndjson(),
            &binding,
            &expected_ast,
            &OptionBPinnedBaseClosure::compiled_in_minimal(),
        )
        .expect("clean external ExportDag verification must pass");
        assert_eq!(verified.export_blake3(), sandboxed.export_blake3());
        assert_eq!(verified.binding(), &binding);
        assert!(verified.axioms().is_empty());

        // 3. Independent replay through ALL THREE kernels:
        //    `nanoda_bin` (8 MiB) + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh --from-export`.
        let verdict = replay_option_b_export_triple_kernel(&verified, &tc, 30_000)
            .expect("live triple-kernel replay must pass");
        assert_eq!(verdict.export_blake3(), verified.export_blake3());
        assert_eq!(verdict.nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);
        assert!(verdict.nanoda_declarations_checked() > 0);
        assert!(verdict.con_ron_declarations_checked() > 0);
        assert!(verdict.leanchecker_paranoid_passed());
        assert_eq!(verdict.trust_model(), RELEASE_TRUST_MODEL);
        assert_eq!(verdict.binding(), &binding);
    }

    #[test]
    fn compiled_in_base_closures_are_strictly_populated_and_protected() {
        let minimal = OptionBPinnedBaseClosure::compiled_in_minimal();
        assert_eq!(minimal.closure_id(), "compiled-in-minimal/v1");
        assert_eq!(minimal.required_decl_count(), 0);
        assert_eq!(minimal.allowed_base_decl_count(), 0);
        assert_eq!(
            minimal.protected_namespace_prefixes().len(),
            OPTB_PROTECTED_NOBLE_NAMESPACES.len()
        );
        assert!(minimal
            .protected_namespace_prefixes()
            .iter()
            .any(|p| p == "X86_64StoreWorldSem."));

        let sw = OptionBPinnedBaseClosure::compiled_in_store_world();
        assert_eq!(sw.closure_id(), "compiled-in-store-world/v1");
        assert_eq!(sw.required_decl_count(), 16);
        assert_eq!(sw.allowed_base_decl_count(), 15);
        assert_eq!(
            sw.protected_namespace_prefixes().len(),
            OPTB_PROTECTED_NOBLE_NAMESPACES.len()
        );
        // Every compiled-in Merkle digest must be distinct and non-zero.
        let mut seen = BTreeSet::new();
        for digest in sw
            .required_decl_digests
            .values()
            .chain(sw.allowed_base_decl_digests.values())
        {
            assert_ne!(*digest, [0u8; 32], "zero digest forbidden in compiled-in closure");
            assert!(seen.insert(*digest), "duplicate digest in compiled-in closure");
        }
    }

    /// Exact consumer-owned Lean 4.35 kernel AST for
    /// `NobleRfc8439LoopByteProof.sw_store_world_pcc_sound` (14-conjunct StoreWorld hardware
    /// byte-certification theorem for the 6-loop 4,226 B RFC 8439 ChaCha20 kernel).
    fn expected_chacha20_sw_pcc_sound_ast() -> OptionBExprAst {
        let c = |name: &str| OptionBExprAst::Const(name.to_string());
        let app = OptionBExprAst::app_chain;
        let nat_lit = |n: &str| {
            app(
                c("OfNat.ofNat"),
                vec![
                    c("Nat"),
                    OptionBExprAst::NatVal(n.to_string()),
                    app(c("instOfNatNat"), vec![OptionBExprAst::NatVal(n.to_string())]),
                ],
            )
        };
        let bv64 = || app(c("BitVec"), vec![nat_lit("64")]);
        let eq = |ty: OptionBExprAst, lhs: OptionBExprAst, rhs: OptionBExprAst| {
            app(c("Eq"), vec![ty, lhs, rhs])
        };
        let le_nat = |lhs: OptionBExprAst, rhs: OptionBExprAst| {
            app(c("LE.le"), vec![c("Nat"), c("instLENat"), lhs, rhs])
        };
        let forall_e = |ty: OptionBExprAst, body: OptionBExprAst| OptionBExprAst::ForallE {
            ty: Box::new(ty),
            body: Box::new(body),
        };
        let lam = |body: OptionBExprAst| OptionBExprAst::Lam {
            body: Box::new(body),
        };
        let and_chain = |items: Vec<OptionBExprAst>| -> OptionBExprAst {
            let mut it = items.into_iter().rev();
            let mut acc = it.next().expect("non-empty and_chain");
            for item in it {
                acc = app(c("And"), vec![item, acc]);
            }
            acc
        };
        let init_field = |field: &str, idx: u64| {
            app(
                c(&format!("X86_64MemSem.MemAbiInitState.{field}")),
                vec![OptionBExprAst::BVar(idx)],
            )
        };
        let post_field = |field: &str, idx: u64| {
            app(
                c(&format!("X86_64CallLinkSem.CallLinkState.{field}")),
                vec![OptionBExprAst::BVar(idx)],
            )
        };

        // Innermost 14-conjunct postcondition under binders:
        // bvar(0)=post, bvar(1)=steps, bvar(2)=havoc, bvar(3)=spec,
        // bvar(4)=hpre, bvar(5)=hdisj, bvar(6)=hstack, bvar(7)=halign,
        // bvar(8)=stackMem0, bvar(9)=stackLimit, bvar(10)=writable, bvar(11)=init.
        let exec_conj = app(
            c("X86_64StoreWorldSem.ExecStoreWorldLinked"),
            vec![
                app(
                    c("List.flatten"),
                    vec![
                        c("UInt8"),
                        c("NobleRfc8439LoopByteProof.chacha20BlockChunks"),
                    ],
                ),
                app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkedCallee")]),
                OptionBExprAst::BVar(2),
                OptionBExprAst::BVar(1),
                app(
                    c("X86_64CallLinkSem.initCallLinkState"),
                    vec![
                        OptionBExprAst::BVar(11),
                        OptionBExprAst::BVar(10),
                        OptionBExprAst::BVar(9),
                        OptionBExprAst::BVar(8),
                    ],
                ),
                OptionBExprAst::BVar(0),
            ],
        );
        let steps_conj = le_nat(
            OptionBExprAst::BVar(1),
            app(
                c("X86_64StoreWorldSem.swStepBound"),
                vec![
                    c("NobleRfc8439LoopByteProof.chacha20BlockProg"),
                    app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkEntry")]),
                    OptionBExprAst::BVar(11),
                ],
            ),
        );
        let halted_conj = eq(c("Bool"), post_field("halted", 0), c("Bool.true"));
        let rax_conj = eq(
            bv64(),
            post_field("rax", 0),
            app(
                c("Prod.fst"),
                vec![bv64(), c("NobleMemSem.Mem"), OptionBExprAst::BVar(3)],
            ),
        );
        let mem_conj = forall_e(
            bv64(),
            eq(
                c("UInt8"),
                app(
                    c("X86_64CallLinkSem.CallLinkState.mem"),
                    vec![OptionBExprAst::BVar(1), OptionBExprAst::BVar(0)],
                ),
                app(
                    c("Prod.snd"),
                    vec![
                        bv64(),
                        c("NobleMemSem.Mem"),
                        OptionBExprAst::BVar(4),
                        OptionBExprAst::BVar(0),
                    ],
                ),
            ),
        );
        let frame_conj = app(
            c("NobleMemSem.memFramePreserved"),
            vec![
                init_field("mem0", 11),
                post_field("mem", 0),
                OptionBExprAst::BVar(10),
            ],
        );
        let rsp_plus_8 = app(
            c("HAdd.hAdd"),
            vec![
                bv64(),
                bv64(),
                bv64(),
                app(
                    c("instHAdd"),
                    vec![bv64(), app(c("BitVec.instAdd"), vec![nat_lit("64")])],
                ),
                init_field("rsp0", 11),
                app(c("BitVec.ofNat"), vec![nat_lit("64"), nat_lit("8")]),
            ],
        );

        let body_conj = and_chain(vec![
            exec_conj,
            steps_conj,
            halted_conj,
            rax_conj,
            mem_conj,
            frame_conj,
            eq(bv64(), post_field("rbx", 0), init_field("rbx0", 11)),
            eq(bv64(), post_field("rbp", 0), init_field("rbp0", 11)),
            eq(bv64(), post_field("r12", 0), init_field("r12_0", 11)),
            eq(bv64(), post_field("r13", 0), init_field("r13_0", 11)),
            eq(bv64(), post_field("r14", 0), init_field("r14_0", 11)),
            eq(bv64(), post_field("r15", 0), init_field("r15_0", 11)),
            eq(bv64(), post_field("rsp", 0), rsp_plus_8),
            eq(bv64(), post_field("retPc", 0), init_field("retAddr", 11)),
            le_nat(post_field("maxStackUsed", 0), nat_lit("1032")),
        ]);

        let exists_post = app(
            c("Exists"),
            vec![c("X86_64CallLinkSem.CallLinkState"), lam(body_conj)],
        );
        let exists_steps = app(c("Exists"), vec![c("Nat"), lam(exists_post)]);
        let forall_havoc = forall_e(
            forall_e(c("Nat"), c("X86_64CallLinkSem.CallerSavedHavoc")),
            exists_steps,
        );
        let let_spec = OptionBExprAst::LetE {
            val: Box::new(app(
                c("X86_64StoreWorldSem.evalStoreWorldProg"),
                vec![
                    c("NobleRfc8439LoopByteProof.chacha20BlockProg"),
                    app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkEntry")]),
                    init_field("rdi", 7),
                    init_field("rsi", 7),
                    init_field("rdx", 7),
                    init_field("rcx", 7),
                    init_field("mem0", 7),
                ],
            )),
            body: Box::new(forall_havoc),
        };

        let halign_ty = eq(
            c("Nat"),
            app(
                c("HMod.hMod"),
                vec![
                    c("Nat"),
                    c("Nat"),
                    c("Nat"),
                    app(c("instHMod"), vec![c("Nat"), c("Nat.instMod")]),
                    app(c("BitVec.toNat"), vec![nat_lit("64"), init_field("rsp0", 3)]),
                    nat_lit("16"),
                ],
            ),
            nat_lit("8"),
        );
        let hstack_ty = le_nat(nat_lit("1032"), OptionBExprAst::BVar(2));
        let hdisj_ty = app(
            c("X86_64CallLinkSem.StackMemDisjoint"),
            vec![
                init_field("rsp0", 5),
                OptionBExprAst::BVar(3),
                init_field("readable", 5),
                OptionBExprAst::BVar(4),
            ],
        );
        let hpre_ty = app(
            c("X86_64StoreWorldSem.SWEntryPreSat"),
            vec![
                c("NobleRfc8439LoopByteProof.chacha20BlockEntryPre"),
                OptionBExprAst::BVar(6),
                OptionBExprAst::BVar(5),
            ],
        );

        forall_e(
            c("X86_64MemSem.MemAbiInitState"),
            forall_e(
                app(c("List"), vec![c("NobleMemSem.MemRange")]),
                forall_e(
                    c("Nat"),
                    forall_e(
                        c("NobleMemSem.Mem"),
                        forall_e(
                            halign_ty,
                            forall_e(
                                hstack_ty,
                                forall_e(hdisj_ty, forall_e(hpre_ty, let_spec)),
                            ),
                        ),
                    ),
                ),
            ),
        )
    }

    #[test]
    #[ignore = "requires live Linux bubblewrap + prlimit + seccomp + pinned Lean 4.35 triple-kernel toolchain"]
    fn positive_control_optb_live_chacha20_loop_store_world_triple_kernel() {
        let policy = OptionBSandboxPolicy::default_hardened().expect("default hardened policy");
        let toolchain = PinnedToolchain::pinned_for_test();
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(|p| p.parent())
            .expect("repo root");
        let proof_dir = repo_root.join("verification/gpu-lower/proofs");

        // 1. Compile the pinned base semantics closure into a fresh private staging directory
        //    (zero .olean files written into verification/gpu-lower/proofs/).
        let staged_base =
            EphemeralPrivateDir::create("sw-base").expect("ephemeral dir for StoreWorld base oleans");
        let base_modules = [
            "NobleMemSem",
            "X86_64MemSem",
            "X86_64LoopInv",
            "X86_64Avx2Sem",
            "X86_64Fnv1aSem",
            "X86_64MemEqSem",
            "X86_64CksumSem",
            "X86_64RespIndexSem",
            "X86_64CallLinkSem",
            "X86_64StoreWorldSem",
            "NobleRfc8439Sem",
        ];
        for module in base_modules {
            let src = proof_dir.join(format!("{module}.lean"));
            let out_olean = staged_base.path().join(format!("{module}.olean"));
            let status = Command::new(toolchain.lean_bin())
                .env("LEAN_PATH", staged_base.path())
                .arg("-R")
                .arg(&proof_dir)
                .arg("-o")
                .arg(&out_olean)
                .arg(&src)
                .status()
                .expect("spawn pinned lean for base module");
            assert!(
                status.success(),
                "pinned base module `{module}` failed to compile (exit {:?})",
                status.code()
            );
        }

        // 2. Bind the exact 4-layer hash-addressed identity for kernels/crypto/chacha20_block.nssa.
        let ssa_bytes = fs::read(repo_root.join("kernels/crypto/chacha20_block.nssa"))
            .expect("read chacha20_block.nssa");
        let candidate_ssa_blake3 = *blake3::hash(&ssa_bytes).as_bytes();
        let artifact_blake3 =
            decode_hex32_const("91ec17a82153fcdee53eb2cbce2fca047f5419eed037659ae1530dc71fe51631");
        let spec_id = *blake3::hash(b"noble-spec/v1:rfc8439-chacha20-block").as_bytes();
        let contract_id =
            *blake3::hash(b"noble-contract/v1:rfc8439-chacha20-block:ctx256-io2048").as_bytes();
        let abi_id =
            *blake3::hash(b"noble-abi/v1:x86_64-sysv-store-world:stack1032").as_bytes();
        let binding = OptionBTargetBinding {
            spec_id,
            contract_id,
            abi_id,
            candidate_ssa_blake3,
            artifact_blake3,
            theorem_name: "NobleRfc8439LoopByteProof.sw_store_world_pcc_sound".to_string(),
        };

        // 3. Elaborate & export NobleRfc8439LoopByteProof.lean + 4-layer binding defs LIVE inside
        //    bwrap + prlimit + seccomp (strictly read-only base oleans, zero host writable binds).
        let mut loop_src = fs::read_to_string(proof_dir.join("NobleRfc8439LoopByteProof.lean"))
            .expect("read NobleRfc8439LoopByteProof.lean");
        loop_src.push('\n');
        loop_src.push_str(&render_binding_defs_lean(&binding));

        let roots = binding_export_roots(&binding.theorem_name);
        let exported = elaborate_and_export_in_sandbox(
            &policy,
            &toolchain,
            "NobleRfc8439LoopByteProof",
            &loop_src,
            &roots,
            Some(staged_base.path()),
        )
        .expect("live bwrap+prlimit+seccomp ChaCha20 6-loop StoreWorld export must succeed");

        // 4. Verify ExportDag against compiled-in StoreWorld Merkle pins + exact 14-conjunct AST +
        //    4-layer hash-addressed identity binding.
        let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
        let expected_prop = expected_chacha20_sw_pcc_sound_ast();
        let verified = verify_option_b_export(
            exported.raw_ndjson(),
            &binding,
            &expected_prop,
            &pinned_base,
        )
        .expect("ChaCha20 6-loop StoreWorld export must pass compiled-in StoreWorld Option B gate");

        // 5. Negative control: injecting an unpinned declaration into X86_64StoreWorldSem inside
        //    a live sandbox MUST fail closed with E_OPTB_UNPINNED_BASE_DECL!
        let injected_src = format!(
            "import X86_64StoreWorldSem\n\
             {defs}\n\
             def X86_64StoreWorldSem.evilInjected : Nat := 0\n\
             theorem optb_injected_probe : X86_64StoreWorldSem.evilInjected = 0 := rfl\n",
            defs = render_binding_defs_lean(&binding),
        );
        let injected_roots = binding_export_roots("optb_injected_probe");
        let injected_exported = elaborate_and_export_in_sandbox(
            &policy,
            &toolchain,
            "OptBInjectedSw",
            &injected_src,
            &injected_roots,
            Some(staged_base.path()),
        )
        .expect("injected StoreWorld module elaborates inside sandbox");
        let injected_binding = OptionBTargetBinding {
            spec_id: binding.spec_id,
            contract_id: binding.contract_id,
            abi_id: binding.abi_id,
            candidate_ssa_blake3: binding.candidate_ssa_blake3,
            artifact_blake3: binding.artifact_blake3,
            theorem_name: "optb_injected_probe".to_string(),
        };
        let injected_err = verify_option_b_export(
            injected_exported.raw_ndjson(),
            &injected_binding,
            &expected_nat_add_one_one_ast(),
            &pinned_base,
        )
        .expect_err("injected X86_64StoreWorldSem declaration MUST be rejected");
        assert_eq!(injected_err.code, "E_OPTB_UNPINNED_BASE_DECL");

        // 6. Replay the verified ChaCha20 6-loop StoreWorld ExportDag through ALL THREE
        //    independent kernels (nanoda_bin strict 8 MiB + con-ron --verified --jobs=1 +
        //    leanchecker-paranoid --fresh --from-export --verbose, zero .olean loading).
        let verdict = replay_option_b_export_triple_kernel(&verified, &toolchain, 120_000)
            .expect("ChaCha20 6-loop StoreWorld export must pass ALL THREE independent kernels");
        assert_eq!(verdict.nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);
        assert!(verdict.nanoda_declarations_checked() > 4000);
        assert!(verdict.con_ron_declarations_checked() > 4000);
        assert!(verdict.leanchecker_paranoid_passed());
        assert_eq!(verdict.trust_model(), RELEASE_TRUST_MODEL);
        assert_eq!(verdict.binding(), &binding);
    }
}
