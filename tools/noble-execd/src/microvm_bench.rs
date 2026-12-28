#![forbid(unsafe_code)]
//! Production Pure Noble PVH MicroVM Flagship Benchmark & Isolation Harness (`microvm_bench`).
//!
//! Builds the zero-C11, zero-Clang, zero-`ld.lld` Pure Noble PVH ELF64 image (via the untrusted
//! `noble-lower build-pure-noble-os` CLI), independently audits it BEFORE launch using the
//! Verus-verified `#![no_std]` static PVH ELF64 & 4-level x86-64 page-table auditor
//! (`noble_pcc_core::pvh_pt_audit::audit_static_pvh_boot_image`), and measures live headless
//! Cloud Hypervisor (`cloud-hypervisor`) cold-start boot-to-serial-ready latency across
//! `N >= 10` consecutive ephemeral microVM boots.
//!
//! **Security & Host-Hygiene Invariants:**
//! - Strictly `#![forbid(unsafe_code)]`, ZERO safety-lint `#[allow(...)]`, ZERO `..` wildcards
//!   in digest/receipt/audit code, ZERO hardcoded `/nix/store/` paths.
//! - Private-constructor [`AuditedPureNoblePvhImage`] newtype (ZERO `Deserialize`, ZERO
//!   `Default`): Cloud Hypervisor launch APIs ONLY accept an already-audited image, making
//!   unverified VM launches unrepresentable at compile time.
//! - Ephemeral, headless, serial-only microVMs (`--serial socket=<tmp> --console off --seccomp true`,
//!   ZERO `--net`/TAP/bridge modifications): NEVER disturbs any host VMs or host networking.
//! - Deterministic [`EphemeralChvProcessGuard`] `Drop` guard unconditionally terminates, reaps,
//!   and cleans up temporary socket/image files on every exit path (zero orphan processes).

use std::fmt;
use std::io::{Read, Write};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant, SystemTime};

use noble_pcc_core::elf64_loader::PAGE_SIZE;
use noble_pcc_core::pvh_pt_audit::{
    audit_static_pvh_boot_image, BootError, ExecInterval, R5BootFacts, StaticPvhBootLayout,
    EMPTY_EXEC_INTERVAL, R5_BOOT_ENTRY, R5_PURE_KERNEL_LEN, R5_PURE_KERNEL_VADDR,
};
use serde::{Deserialize, Serialize};

/// Canonical schema version for Pure Noble microVM flagship benchmark receipts.
pub const MICROVM_BENCH_SCHEMA: &str = "noble-microvm-flagship-bench/v1";

/// Domain tag for canonical BLAKE3-256 digests over [`MicroVmFlagshipBenchReceipt`].
pub const MICROVM_BENCH_RECEIPT_DOMAIN: &str = "noble-microvm-flagship-bench-receipt/v1";

/// Expected COM1 serial readiness banner emitted by the Lean-proved Pure Noble OS kernel.
pub const EXPECTED_PURE_NOBLE_OS_BANNER: &str =
    "NOBLE_PURE_OS_READY c_lines=0 clang=0 verified_kernels=8";

/// Exact NOS-3 Pure Noble OS root PML4 virtual/physical address (`PT_LOAD[1]` page 0).
pub const NOS3_PML4_VADDR: u64 = 0x0020_C000;

/// Exact NOS-3 unmapped (`P=0`) hardware stack guard page virtual address.
pub const NOS3_STACK_GUARD_VADDR: u64 = 0x0021_B000;

/// Exact NOS-3 emitted ELF64 file size (`0x1000 + 0xC000 + 0x5000 = 73,728 B`).
pub const NOS3_EXPECTED_ELF_BYTES: usize = 73_728;

/// Exact NOS-3 Lean-proved linked kernel byte length (`41,571 B`, 8 verified kernels).
pub const NOS3_VERIFIED_KERNEL_BYTES: usize = R5_PURE_KERNEL_LEN as usize;

/// Maximum permitted raw PVH hardware-bridge trampoline size (`< 512 B`).
pub const NOS3_MAX_TRAMPOLINE_BYTES: usize = 511;

/// Compiled-in Verus-verified [`StaticPvhBootLayout`] pinning the exact NOS-3 Pure Noble OS
/// memory map:
/// - Entry: `0x0020_0000` (`XEN_ELFNOTE_PHYS32_ENTRY == 0x0020_0000`)
/// - Root PML4: `0x0020_C000`
/// - Unmapped `P=0` hardware stack guard page: `0x0021_B000`
/// - Executable intervals: Page 0 PVH trampoline (`0x0020_0000..0x0020_1000`) +
///   41,571 B Lean-proved Pure Noble OS kernel (`0x0020_1000..0x0020_B263`).
pub const PURE_NOBLE_OS_NOS3_BOOT_LAYOUT: StaticPvhBootLayout = StaticPvhBootLayout {
    entry_vaddr: R5_BOOT_ENTRY,
    pml4_vaddr: NOS3_PML4_VADDR,
    guard_vaddr: NOS3_STACK_GUARD_VADDR,
    active_exec_count: 2,
    exec_intervals: [
        ExecInterval {
            start_vaddr: R5_BOOT_ENTRY,
            end_vaddr: R5_BOOT_ENTRY + PAGE_SIZE,
        },
        ExecInterval {
            start_vaddr: R5_PURE_KERNEL_VADDR,
            end_vaddr: R5_PURE_KERNEL_VADDR + R5_PURE_KERNEL_LEN,
        },
        EMPTY_EXEC_INTERVAL,
        EMPTY_EXEC_INTERVAL,
        EMPTY_EXEC_INTERVAL,
        EMPTY_EXEC_INTERVAL,
        EMPTY_EXEC_INTERVAL,
        EMPTY_EXEC_INTERVAL,
    ],
};

/// Honest residual TCB boundaries disclosed on every microVM benchmark receipt.
pub const RESIDUAL_TCB_BOUNDARIES: [&str; 6] = [
    "host_linux_kernel_and_kvm_virtualization_outside_lean_tcb",
    "cloud_hypervisor_vmm_and_acpi_uart_emulation_outside_lean_tcb",
    "x86_64_cpu_microarchitecture_and_host_hardware_outside_lean_tcb",
    "pvh_boot_trampoline_lt_512b_audited_not_lean_refined",
    "verus_pvh_pt_audit_proves_initial_embedded_page_tables_only",
    "cold_start_timings_reflect_local_kvm_host_not_wcet_guarantee",
];

/// Fail-closed error returned by the Pure Noble microVM benchmark & isolation harness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MicroVmBenchError {
    PvhAuditFailed {
        error: BootError,
    },
    UnexpectedElfSize {
        got: usize,
        expected: usize,
    },
    DigestMismatch {
        claimed: String,
        recomputed: String,
    },
    InvalidBuildConfig {
        detail: String,
    },
    BuilderFailed {
        detail: String,
    },
    CloudHypervisorNotFound,
    IoFailed {
        op: &'static str,
        detail: String,
    },
    BootTimeout {
        boot_index: usize,
        timeout_ms: u64,
        serial_captured: String,
    },
    BannerMismatch {
        boot_index: usize,
        serial_captured: String,
    },
    UncleanVmExit {
        boot_index: usize,
        exit_code: Option<i32>,
    },
}

impl MicroVmBenchError {
    /// Stable machine-readable error code.
    pub const fn code(&self) -> &'static str {
        match self {
            Self::PvhAuditFailed { error: _ } => "E_MICROVM_PVH_AUDIT_FAILED",
            Self::UnexpectedElfSize {
                got: _,
                expected: _,
            } => "E_MICROVM_ELF_SIZE",
            Self::DigestMismatch {
                claimed: _,
                recomputed: _,
            } => "E_MICROVM_DIGEST_MISMATCH",
            Self::InvalidBuildConfig { detail: _ } => "E_MICROVM_INVALID_CONFIG",
            Self::BuilderFailed { detail: _ } => "E_MICROVM_BUILDER_FAILED",
            Self::CloudHypervisorNotFound => "E_MICROVM_CHV_NOT_FOUND",
            Self::IoFailed { op: _, detail: _ } => "E_MICROVM_IO_FAILED",
            Self::BootTimeout {
                boot_index: _,
                timeout_ms: _,
                serial_captured: _,
            } => "E_MICROVM_BOOT_TIMEOUT",
            Self::BannerMismatch {
                boot_index: _,
                serial_captured: _,
            } => "E_MICROVM_BANNER_MISMATCH",
            Self::UncleanVmExit {
                boot_index: _,
                exit_code: _,
            } => "E_MICROVM_UNCLEAN_EXIT",
        }
    }
}

impl fmt::Display for MicroVmBenchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::PvhAuditFailed { error } => {
                write!(f, "{}: Verus PVH ELF/PT audit rejected image: {error:?}", self.code())
            }
            Self::UnexpectedElfSize { got, expected } => {
                write!(f, "{}: ELF size {got} B != expected {expected} B", self.code())
            }
            Self::DigestMismatch {
                claimed,
                recomputed,
            } => write!(
                f,
                "{}: untrusted builder elf_blake3 {claimed} != recomputed {recomputed}",
                self.code()
            ),
            Self::InvalidBuildConfig { detail } => {
                write!(f, "{}: invalid configuration: {detail}", self.code())
            }
            Self::BuilderFailed { detail } => {
                write!(f, "{}: noble-lower build-pure-noble-os failed: {detail}", self.code())
            }
            Self::CloudHypervisorNotFound => write!(
                f,
                "{}: cloud-hypervisor binary not found in NOBLE_CHV_BIN, PATH, or /run/current-system/sw/bin/cloud-hypervisor",
                self.code()
            ),
            Self::IoFailed { op, detail } => write!(f, "{}: I/O error during {op}: {detail}", self.code()),
            Self::BootTimeout {
                boot_index,
                timeout_ms,
                serial_captured,
            } => write!(
                f,
                "{}: boot #{boot_index} timed out after {timeout_ms} ms (serial={serial_captured:?})",
                self.code()
            ),
            Self::BannerMismatch {
                boot_index,
                serial_captured,
            } => write!(
                f,
                "{}: boot #{boot_index} serial output lacked expected banner (got={serial_captured:?})",
                self.code()
            ),
            Self::UncleanVmExit {
                boot_index,
                exit_code,
            } => write!(
                f,
                "{}: boot #{boot_index} exited uncleanly (status={exit_code:?})",
                self.code()
            ),
        }
    }
}

impl std::error::Error for MicroVmBenchError {}

/// Untrusted JSON build receipt emitted by `noble-lower build-pure-noble-os --out <ELF>`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
pub struct UntrustedPureNobleBuildReceipt {
    pub status: String,
    pub built: bool,
    pub c_lines: usize,
    pub clang_invocations: usize,
    pub lld_invocations: usize,
    pub trampoline_bytes: usize,
    pub verified_noble_os_bytes: usize,
    pub verified_kernels_count: usize,
    pub raw_linked_text_blake3: String,
    pub linked_text_blake3: String,
    pub elf_size_bytes: usize,
    pub elf_blake3: String,
}

/// Sealed, private-constructor audited Pure Noble PVH ELF64 image.
///
/// Intentionally has ZERO `Deserialize` and ZERO `Default`: can ONLY be minted after passing
/// Verus-verified `noble_pcc_core::pvh_pt_audit::audit_static_pvh_boot_image` (loader-view
/// headers, zero W+X `PT_LOAD`s, PVH physical non-overlap across ALL `PT_LOAD`s, exact Xen
/// `PHYS32_ENTRY`, and 4-level W^X + unmapped stack guard page-table audit).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuditedPureNoblePvhImage {
    elf_bytes: Vec<u8>,
    elf_blake3: String,
    verified_kernel_bytes_len: usize,
    trampoline_bytes_len: usize,
    c_lines: usize,
    clang_invocations: usize,
    lld_invocations: usize,
    boot_facts: R5BootFacts,
}

impl AuditedPureNoblePvhImage {
    /// Independently audit raw PVH ELF64 bytes with Verus-verified
    /// [`audit_static_pvh_boot_image`] BEFORE allowing any VMM launch.
    pub fn audit_bytes(
        elf_bytes: Vec<u8>,
        trampoline_bytes_len: usize,
        c_lines: usize,
        clang_invocations: usize,
        lld_invocations: usize,
    ) -> Result<Self, MicroVmBenchError> {
        if elf_bytes.len() != NOS3_EXPECTED_ELF_BYTES {
            return Err(MicroVmBenchError::UnexpectedElfSize {
                got: elf_bytes.len(),
                expected: NOS3_EXPECTED_ELF_BYTES,
            });
        }
        if trampoline_bytes_len > NOS3_MAX_TRAMPOLINE_BYTES {
            return Err(MicroVmBenchError::InvalidBuildConfig {
                detail: format!(
                    "trampoline_bytes_len {trampoline_bytes_len} exceeds max {NOS3_MAX_TRAMPOLINE_BYTES}"
                ),
            });
        }
        if c_lines != 0 || clang_invocations != 0 || lld_invocations != 0 {
            return Err(MicroVmBenchError::InvalidBuildConfig {
                detail: format!(
                    "pure Noble PVH image must have c_lines=0, clang=0, lld=0 (got {c_lines}/{clang_invocations}/{lld_invocations})"
                ),
            });
        }

        let boot_facts = audit_static_pvh_boot_image(&elf_bytes, &PURE_NOBLE_OS_NOS3_BOOT_LAYOUT)
            .map_err(|error| MicroVmBenchError::PvhAuditFailed { error })?;
        let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

        Ok(Self {
            elf_bytes,
            elf_blake3,
            verified_kernel_bytes_len: NOS3_VERIFIED_KERNEL_BYTES,
            trampoline_bytes_len,
            c_lines,
            clang_invocations,
            lld_invocations,
            boot_facts,
        })
    }

    pub fn elf_bytes(&self) -> &[u8] {
        &self.elf_bytes
    }

    pub fn elf_blake3(&self) -> &str {
        &self.elf_blake3
    }

    pub const fn verified_kernel_bytes_len(&self) -> usize {
        self.verified_kernel_bytes_len
    }

    pub const fn trampoline_bytes_len(&self) -> usize {
        self.trampoline_bytes_len
    }

    pub const fn c_lines(&self) -> usize {
        self.c_lines
    }

    pub const fn clang_invocations(&self) -> usize {
        self.clang_invocations
    }

    pub const fn lld_invocations(&self) -> usize {
        self.lld_invocations
    }

    pub const fn boot_facts(&self) -> &R5BootFacts {
        &self.boot_facts
    }
}

/// Probe `cloud-hypervisor` without hardcoding any Nix store path:
/// checks `NOBLE_CHV_BIN`, then `PATH`, then `/run/current-system/sw/bin/cloud-hypervisor`.
pub fn probe_cloud_hypervisor() -> Option<PathBuf> {
    if let Ok(raw) = std::env::var("NOBLE_CHV_BIN") {
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            let p = PathBuf::from(trimmed);
            if is_regular_file(&p) {
                return Some(p);
            }
        }
    }
    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let candidate = dir.join("cloud-hypervisor");
            if is_regular_file(&candidate) {
                return Some(candidate);
            }
        }
    }
    let system_sw = PathBuf::from("/run/current-system/sw/bin/cloud-hypervisor");
    if is_regular_file(&system_sw) {
        return Some(system_sw);
    }
    None
}

fn is_regular_file(p: &Path) -> bool {
    std::fs::metadata(p).map(|m| m.is_file()).unwrap_or(false)
}

fn newest_mtime_under(roots: &[PathBuf]) -> Option<SystemTime> {
    let mut best: Option<SystemTime> = None;
    let mut stack: Vec<PathBuf> = roots.to_vec();
    while let Some(path) = stack.pop() {
        let Ok(meta) = std::fs::metadata(&path) else {
            continue;
        };
        if meta.is_file() {
            if let Ok(mtime) = meta.modified() {
                if best.map_or(true, |cur| mtime > cur) {
                    best = Some(mtime);
                }
            }
        } else if meta.is_dir() {
            if let Ok(entries) = std::fs::read_dir(&path) {
                for entry in entries.flatten() {
                    stack.push(entry.path());
                }
            }
        }
    }
    best
}

/// Locate a fresh pre-built `noble-lower` binary (via `NOBLE_LOWER_BIN`, `CARGO_TARGET_DIR`, or
/// `<repo_root>/target/{release,debug}`) if present and not stale relative to `crates/noble-lower`.
pub fn probe_noble_lower_bin(repo_root: &Path) -> Option<PathBuf> {
    if let Ok(raw) = std::env::var("NOBLE_LOWER_BIN") {
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            let p = PathBuf::from(trimmed);
            if is_regular_file(&p) {
                return Some(p);
            }
        }
    }
    let mut candidates: Vec<PathBuf> = Vec::with_capacity(4);
    if let Ok(target_dir) = std::env::var("CARGO_TARGET_DIR") {
        for profile in ["release", "debug"] {
            candidates.push(PathBuf::from(&target_dir).join(profile).join("noble-lower"));
        }
    }
    for profile in ["release", "debug"] {
        candidates.push(repo_root.join("target").join(profile).join("noble-lower"));
    }

    let mut newest: Option<(PathBuf, SystemTime)> = None;
    for candidate in candidates {
        let Ok(meta) = std::fs::metadata(&candidate) else {
            continue;
        };
        if !meta.is_file() {
            continue;
        }
        let Ok(mtime) = meta.modified() else {
            continue;
        };
        if newest.as_ref().map_or(true, |(_, best)| mtime > *best) {
            newest = Some((candidate, mtime));
        }
    }

    let (best_path, best_mtime) = newest?;
    let source_roots = [
        repo_root.join("crates/noble-lower/Cargo.toml"),
        repo_root.join("crates/noble-lower/src"),
        repo_root.join("crates/noble-pcc-core/src/pvh_pt_audit.rs"),
    ];
    if let Some(src_mtime) = newest_mtime_under(&source_roots) {
        if best_mtime < src_mtime {
            return None;
        }
    }
    Some(best_path)
}

/// Build the zero-C11 Pure Noble PVH ELF64 image using `noble-lower build-pure-noble-os`
/// (which invokes `noble_lower::pure_noble_os::build_pure_noble_os_image()` +
/// `audit_pure_noble_os_pvh_elf`), read the image once into memory, verify exact BLAKE3
/// equality, and pass Verus-verified `noble_pcc_core::pvh_pt_audit::audit_static_pvh_boot_image`.
pub fn build_and_audit_pure_noble_os_image(
    repo_root: &Path,
) -> Result<AuditedPureNoblePvhImage, MicroVmBenchError> {
    let tmp_dir = make_ephemeral_run_dir("build")?;
    let out_elf = tmp_dir.join("pure_noble_os.elf");

    let output = if let Some(bin) = probe_noble_lower_bin(repo_root) {
        Command::new(&bin)
            .args(["build-pure-noble-os", "--out"])
            .arg(&out_elf)
            .current_dir(repo_root)
            .output()
            .map_err(|e| MicroVmBenchError::BuilderFailed {
                detail: format!("failed spawning {}: {e}", bin.display()),
            })?
    } else {
        Command::new("cargo")
            .arg("--offline")
            .arg("run")
            .arg("--quiet")
            .arg("--manifest-path")
            .arg(repo_root.join("Cargo.toml"))
            .args([
                "-p",
                "noble-lower",
                "--bin",
                "noble-lower",
                "--",
                "build-pure-noble-os",
                "--out",
            ])
            .arg(&out_elf)
            .current_dir(repo_root)
            .output()
            .map_err(|e| MicroVmBenchError::BuilderFailed {
                detail: format!("failed invoking cargo noble-lower: {e}"),
            })?
    };

    if !output.status.success() {
        let _ = std::fs::remove_dir_all(&tmp_dir);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let stdout = String::from_utf8_lossy(&output.stdout);
        return Err(MicroVmBenchError::BuilderFailed {
            detail: format!(
                "status={:?}, stderr={}, stdout={}",
                output.status.code(),
                stderr.trim(),
                stdout.trim(),
            ),
        });
    }

    let receipt: UntrustedPureNobleBuildReceipt =
        serde_json::from_slice(&output.stdout).map_err(|e| {
            let _ = std::fs::remove_dir_all(&tmp_dir);
            MicroVmBenchError::BuilderFailed {
                detail: format!("invalid build JSON receipt: {e}"),
            }
        })?;

    // Single-read snapshot into memory before cleanup (Invariant #12: zero disk TOCTOU)
    let elf_bytes = std::fs::read(&out_elf).map_err(|e| {
        let _ = std::fs::remove_dir_all(&tmp_dir);
        MicroVmBenchError::IoFailed {
            op: "read_built_elf",
            detail: e.to_string(),
        }
    })?;
    let _ = std::fs::remove_dir_all(&tmp_dir);

    if !receipt.built || receipt.status != "ok" {
        return Err(MicroVmBenchError::BuilderFailed {
            detail: format!("untrusted builder reported status={}", receipt.status),
        });
    }
    if receipt.verified_noble_os_bytes != NOS3_VERIFIED_KERNEL_BYTES {
        return Err(MicroVmBenchError::InvalidBuildConfig {
            detail: format!(
                "verified_noble_os_bytes {} != expected {}",
                receipt.verified_noble_os_bytes, NOS3_VERIFIED_KERNEL_BYTES
            ),
        });
    }

    let recomputed = blake3::hash(&elf_bytes).to_hex().to_string();
    if recomputed != receipt.elf_blake3 {
        return Err(MicroVmBenchError::DigestMismatch {
            claimed: receipt.elf_blake3,
            recomputed,
        });
    }

    AuditedPureNoblePvhImage::audit_bytes(
        elf_bytes,
        receipt.trampoline_bytes,
        receipt.c_lines,
        receipt.clang_invocations,
        receipt.lld_invocations,
    )
}

/// Drop guard owning an ephemeral headless Cloud Hypervisor process and its temporary run
/// directory. Unconditionally kills, reaps, and deletes temp artifacts on drop (zero orphans).
struct EphemeralChvProcessGuard {
    child: Option<Child>,
    run_dir: PathBuf,
}

impl EphemeralChvProcessGuard {
    fn new(child: Child, run_dir: PathBuf) -> Self {
        Self {
            child: Some(child),
            run_dir,
        }
    }

    fn pid(&self) -> Option<u32> {
        self.child.as_ref().map(Child::id)
    }

    fn wait_for_clean_exit(&mut self, timeout: Duration) -> Result<Option<i32>, MicroVmBenchError> {
        let deadline = Instant::now() + timeout;
        loop {
            let Some(child) = self.child.as_mut() else {
                return Ok(Some(0));
            };
            match child.try_wait() {
                Ok(Some(status)) => {
                    let _ = self.child.take();
                    return Ok(status.code());
                }
                Ok(None) => {
                    if Instant::now() >= deadline {
                        let _ = child.kill();
                        let _ = child.wait();
                        let _ = self.child.take();
                        return Ok(None);
                    }
                    std::thread::sleep(Duration::from_millis(2));
                }
                Err(e) => {
                    return Err(MicroVmBenchError::IoFailed {
                        op: "try_wait_chv",
                        detail: e.to_string(),
                    });
                }
            }
        }
    }
}

impl Drop for EphemeralChvProcessGuard {
    fn drop(&mut self) {
        if let Some(mut child) = self.child.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
        let _ = std::fs::remove_dir_all(&self.run_dir);
    }
}

/// Outcome of a single ephemeral headless Cloud Hypervisor microVM boot.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct EphemeralBootSample {
    pub boot_index: usize,
    pub pid: u32,
    pub boot_to_serial_ready_ms: f64,
    pub total_lifecycle_ms: f64,
    pub clean_exit_code: i32,
    pub banner_verified: bool,
}

/// Complete auditable flagship benchmark receipt across `N >= 10` consecutive ephemeral
/// Pure Noble PVH microVM boots on Cloud Hypervisor.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct MicroVmFlagshipBenchReceipt {
    pub schema: String,
    pub vmm_binary_version: String,
    pub git_commit: String,
    pub boot_count: usize,
    pub clean_exits: usize,
    pub min_ms: f64,
    pub p50_ms: f64,
    pub p95_ms: f64,
    pub max_ms: f64,
    pub lifecycle_p50_ms: f64,
    pub lifecycle_max_ms: f64,
    pub elf_bytes_len: usize,
    pub elf_blake3: String,
    pub verified_kernel_bytes_len: usize,
    pub trampoline_bytes_len: usize,
    pub c_lines: usize,
    pub clang_invocations: usize,
    pub lld_invocations: usize,
    pub pvh_audit_pt_loads: u16,
    pub pvh_audit_exec_leaves: u16,
    pub pvh_audit_writable_leaves: u16,
    pub boot_banner: String,
    pub residual_tcb_boundaries: Vec<String>,
    pub samples: Vec<EphemeralBootSample>,
    pub receipt_blake3: String,
}

impl MicroVmFlagshipBenchReceipt {
    /// Recompute canonical domain-separated BLAKE3-256 over EVERY non-hash field
    /// (exhaustive destructuring, ZERO `..` wildcards).
    pub fn compute_canonical_blake3(&self) -> String {
        let Self {
            schema,
            vmm_binary_version,
            git_commit,
            boot_count,
            clean_exits,
            min_ms,
            p50_ms,
            p95_ms,
            max_ms,
            lifecycle_p50_ms,
            lifecycle_max_ms,
            elf_bytes_len,
            elf_blake3,
            verified_kernel_bytes_len,
            trampoline_bytes_len,
            c_lines,
            clang_invocations,
            lld_invocations,
            pvh_audit_pt_loads,
            pvh_audit_exec_leaves,
            pvh_audit_writable_leaves,
            boot_banner,
            residual_tcb_boundaries,
            samples,
            receipt_blake3: _,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(MICROVM_BENCH_RECEIPT_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(schema.as_bytes());
        h.update(&[0u8]);
        h.update(vmm_binary_version.as_bytes());
        h.update(&[0u8]);
        h.update(git_commit.as_bytes());
        h.update(&[0u8]);
        h.update(&(*boot_count as u64).to_le_bytes());
        h.update(&(*clean_exits as u64).to_le_bytes());
        h.update(&min_ms.to_bits().to_le_bytes());
        h.update(&p50_ms.to_bits().to_le_bytes());
        h.update(&p95_ms.to_bits().to_le_bytes());
        h.update(&max_ms.to_bits().to_le_bytes());
        h.update(&lifecycle_p50_ms.to_bits().to_le_bytes());
        h.update(&lifecycle_max_ms.to_bits().to_le_bytes());
        h.update(&(*elf_bytes_len as u64).to_le_bytes());
        h.update(elf_blake3.as_bytes());
        h.update(&[0u8]);
        h.update(&(*verified_kernel_bytes_len as u64).to_le_bytes());
        h.update(&(*trampoline_bytes_len as u64).to_le_bytes());
        h.update(&(*c_lines as u64).to_le_bytes());
        h.update(&(*clang_invocations as u64).to_le_bytes());
        h.update(&(*lld_invocations as u64).to_le_bytes());
        h.update(&pvh_audit_pt_loads.to_le_bytes());
        h.update(&pvh_audit_exec_leaves.to_le_bytes());
        h.update(&pvh_audit_writable_leaves.to_le_bytes());
        h.update(boot_banner.as_bytes());
        h.update(&[0u8]);
        h.update(&(residual_tcb_boundaries.len() as u64).to_le_bytes());
        for boundary in residual_tcb_boundaries {
            h.update(&(boundary.len() as u64).to_le_bytes());
            h.update(boundary.as_bytes());
        }
        h.update(&(samples.len() as u64).to_le_bytes());
        for sample in samples {
            let EphemeralBootSample {
                boot_index,
                pid,
                boot_to_serial_ready_ms,
                total_lifecycle_ms,
                clean_exit_code,
                banner_verified,
            } = sample;
            h.update(&(*boot_index as u64).to_le_bytes());
            h.update(&pid.to_le_bytes());
            h.update(&boot_to_serial_ready_ms.to_bits().to_le_bytes());
            h.update(&total_lifecycle_ms.to_bits().to_le_bytes());
            h.update(&clean_exit_code.to_le_bytes());
            h.update(&[u8::from(*banner_verified)]);
        }
        h.finalize().to_hex().to_string()
    }
}

fn make_ephemeral_run_dir(tag: &str) -> Result<PathBuf, MicroVmBenchError> {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    // Keep path short so Unix domain socket paths stay strictly < 108-byte sun_path limit.
    let dir = std::env::temp_dir().join(format!("nchv-{tag}-{}-{seq}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| MicroVmBenchError::IoFailed {
        op: "create_ephemeral_run_dir",
        detail: e.to_string(),
    })?;
    Ok(dir)
}

fn query_chv_version(chv_bin: &Path) -> Result<String, MicroVmBenchError> {
    let out = Command::new(chv_bin)
        .arg("--version")
        .output()
        .map_err(|e| MicroVmBenchError::IoFailed {
            op: "chv_version",
            detail: e.to_string(),
        })?;
    if !out.status.success() {
        return Err(MicroVmBenchError::IoFailed {
            op: "chv_version",
            detail: format!("non-zero exit: {:?}", out.status.code()),
        });
    }
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

/// Resolve current git commit SHA (`HEAD`) for commit-bound receipts (Invariant #15).
pub fn resolve_git_commit(repo_root: &Path) -> String {
    Command::new("git")
        .args(["rev-parse", "HEAD"])
        .current_dir(repo_root)
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "unknown".to_string())
}

/// Run ONE ephemeral headless, serial-only Cloud Hypervisor microVM boot on an already-audited
/// [`AuditedPureNoblePvhImage`], measuring exact spawn-to-serial-ready latency and verifying
/// clean ACPI S5 poweroff (`exit 0`) on `shutdown\n`.
pub fn run_single_ephemeral_boot(
    chv_bin: &Path,
    audited: &AuditedPureNoblePvhImage,
    boot_index: usize,
    timeout: Duration,
) -> Result<EphemeralBootSample, MicroVmBenchError> {
    let run_dir = make_ephemeral_run_dir("vm")?;
    let elf_path = run_dir.join("kernel.elf");
    let sock_path = run_dir.join("ser.sock");

    std::fs::write(&elf_path, audited.elf_bytes()).map_err(|e| {
        let _ = std::fs::remove_dir_all(&run_dir);
        MicroVmBenchError::IoFailed {
            op: "write_ephemeral_elf",
            detail: e.to_string(),
        }
    })?;

    let serial_arg = format!("socket={}", sock_path.display());

    // Start wall-clock timer immediately prior to spawning Cloud Hypervisor.
    let t0 = Instant::now();
    let child = Command::new(chv_bin)
        .arg("--kernel")
        .arg(&elf_path)
        .args([
            "--cpus",
            "boot=1",
            "--memory",
            "size=128M",
            "--console",
            "off",
            "--seccomp",
            "true",
            "--serial",
        ])
        .arg(&serial_arg)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| {
            let _ = std::fs::remove_dir_all(&run_dir);
            MicroVmBenchError::IoFailed {
                op: "spawn_chv",
                detail: e.to_string(),
            }
        })?;

    let mut guard = EphemeralChvProcessGuard::new(child, run_dir);
    let pid = guard.pid().unwrap_or(0);
    let deadline = t0 + timeout;

    // Connect to the Cloud Hypervisor COM1 Unix socket as soon as it binds.
    let mut stream = loop {
        match UnixStream::connect(&sock_path) {
            Ok(s) => break s,
            Err(_) => {
                if Instant::now() >= deadline {
                    return Err(MicroVmBenchError::BootTimeout {
                        boot_index,
                        timeout_ms: timeout.as_millis() as u64,
                        serial_captured: "<socket never bound>".to_string(),
                    });
                }
                std::thread::sleep(Duration::from_micros(500));
            }
        }
    };
    stream
        .set_read_timeout(Some(Duration::from_millis(200)))
        .map_err(|e| MicroVmBenchError::IoFailed {
            op: "set_read_timeout",
            detail: e.to_string(),
        })?;
    stream
        .set_write_timeout(Some(Duration::from_millis(500)))
        .map_err(|e| MicroVmBenchError::IoFailed {
            op: "set_write_timeout",
            detail: e.to_string(),
        })?;

    // Read COM1 serial output until expected boot readiness banner arrives.
    let mut serial_buf: Vec<u8> = Vec::with_capacity(256);
    let mut chunk = [0u8; 256];
    let boot_to_serial_ready_ms = loop {
        if let Ok(text) = std::str::from_utf8(&serial_buf) {
            if text.contains(EXPECTED_PURE_NOBLE_OS_BANNER) {
                break t0.elapsed().as_secs_f64() * 1_000.0;
            }
        }
        if Instant::now() >= deadline {
            return Err(MicroVmBenchError::BootTimeout {
                boot_index,
                timeout_ms: timeout.as_millis() as u64,
                serial_captured: String::from_utf8_lossy(&serial_buf).into_owned(),
            });
        }
        match stream.read(&mut chunk) {
            Ok(0) => {
                let captured = String::from_utf8_lossy(&serial_buf).into_owned();
                if captured.contains(EXPECTED_PURE_NOBLE_OS_BANNER) {
                    break t0.elapsed().as_secs_f64() * 1_000.0;
                }
                return Err(MicroVmBenchError::BannerMismatch {
                    boot_index,
                    serial_captured: captured,
                });
            }
            Ok(n) => {
                serial_buf.extend_from_slice(&chunk[..n]);
            }
            Err(e)
                if e.kind() == std::io::ErrorKind::WouldBlock
                    || e.kind() == std::io::ErrorKind::TimedOut =>
            {
                continue;
            }
            Err(e) => {
                return Err(MicroVmBenchError::IoFailed {
                    op: "read_serial_socket",
                    detail: e.to_string(),
                });
            }
        }
    };

    // Send `shutdown\n` over COM1 serial to trigger clean ACPI S5 poweroff (`outb 0x3c0, 0x34`).
    stream
        .write_all(b"shutdown\n")
        .map_err(|e| MicroVmBenchError::IoFailed {
            op: "write_shutdown_cmd",
            detail: e.to_string(),
        })?;
    let _ = stream.flush();
    drop(stream);

    // Wait for clean ACPI S5 poweroff (`exit code == 0`).
    let remaining = deadline.saturating_duration_since(Instant::now());
    let exit_code = guard.wait_for_clean_exit(remaining.max(Duration::from_millis(500)))?;
    let total_lifecycle_ms = t0.elapsed().as_secs_f64() * 1_000.0;

    if exit_code != Some(0) {
        return Err(MicroVmBenchError::UncleanVmExit {
            boot_index,
            exit_code,
        });
    }

    Ok(EphemeralBootSample {
        boot_index,
        pid,
        boot_to_serial_ready_ms,
        total_lifecycle_ms,
        clean_exit_code: 0,
        banner_verified: true,
    })
}

/// Nearest-rank percentile (`p` in `0.0..=1.0`) over a non-empty sorted slice.
fn percentile_sorted(sorted: &[f64], p: f64) -> f64 {
    debug_assert!(!sorted.is_empty());
    let idx = ((sorted.len() as f64) * p).ceil().max(1.0) as usize - 1;
    sorted[idx.min(sorted.len() - 1)]
}

/// Run `boot_count` (`>= 10` recommended) consecutive ephemeral headless Cloud Hypervisor
/// cold-start boots on an audited [`AuditedPureNoblePvhImage`] and emit a signed-digest
/// [`MicroVmFlagshipBenchReceipt`].
pub fn run_microvm_flagship_benchmark(
    repo_root: &Path,
    audited: &AuditedPureNoblePvhImage,
    boot_count: usize,
    per_boot_timeout: Duration,
) -> Result<MicroVmFlagshipBenchReceipt, MicroVmBenchError> {
    if boot_count == 0 {
        return Err(MicroVmBenchError::InvalidBuildConfig {
            detail: "boot_count must be >= 1".to_string(),
        });
    }
    let chv_bin = probe_cloud_hypervisor().ok_or(MicroVmBenchError::CloudHypervisorNotFound)?;
    let vmm_binary_version = query_chv_version(&chv_bin)?;
    let git_commit = resolve_git_commit(repo_root);

    let mut samples = Vec::with_capacity(boot_count);
    for idx in 0..boot_count {
        let sample = run_single_ephemeral_boot(&chv_bin, audited, idx, per_boot_timeout)?;
        samples.push(sample);
    }

    let mut ready_ms: Vec<f64> = samples.iter().map(|s| s.boot_to_serial_ready_ms).collect();
    ready_ms.sort_by(|a, b| a.total_cmp(b));
    let mut lifecycle_ms: Vec<f64> = samples.iter().map(|s| s.total_lifecycle_ms).collect();
    lifecycle_ms.sort_by(|a, b| a.total_cmp(b));

    let min_ms = ready_ms[0];
    let p50_ms = percentile_sorted(&ready_ms, 0.50);
    let p95_ms = percentile_sorted(&ready_ms, 0.95);
    let max_ms = ready_ms[ready_ms.len() - 1];
    let lifecycle_p50_ms = percentile_sorted(&lifecycle_ms, 0.50);
    let lifecycle_max_ms = lifecycle_ms[lifecycle_ms.len() - 1];
    let clean_exits = samples.iter().filter(|s| s.clean_exit_code == 0).count();
    let facts = audited.boot_facts();

    let mut receipt = MicroVmFlagshipBenchReceipt {
        schema: MICROVM_BENCH_SCHEMA.to_string(),
        vmm_binary_version,
        git_commit,
        boot_count,
        clean_exits,
        min_ms,
        p50_ms,
        p95_ms,
        max_ms,
        lifecycle_p50_ms,
        lifecycle_max_ms,
        elf_bytes_len: audited.elf_bytes().len(),
        elf_blake3: audited.elf_blake3().to_string(),
        verified_kernel_bytes_len: audited.verified_kernel_bytes_len(),
        trampoline_bytes_len: audited.trampoline_bytes_len(),
        c_lines: audited.c_lines(),
        clang_invocations: audited.clang_invocations(),
        lld_invocations: audited.lld_invocations(),
        pvh_audit_pt_loads: facts.pt_load_count,
        pvh_audit_exec_leaves: facts.exec_leaf_count,
        pvh_audit_writable_leaves: facts.writable_leaf_count,
        boot_banner: EXPECTED_PURE_NOBLE_OS_BANNER.to_string(),
        residual_tcb_boundaries: RESIDUAL_TCB_BOUNDARIES
            .iter()
            .map(|s| (*s).to_string())
            .collect(),
        samples,
        receipt_blake3: String::new(),
    };
    receipt.receipt_blake3 = receipt.compute_canonical_blake3();
    Ok(receipt)
}

/// Verify that NONE of the given ephemeral PIDs still exist in `/proc/<pid>`.
pub fn verify_zero_orphan_pids(pids: &[u32]) -> Result<(), Vec<u32>> {
    let mut alive = Vec::new();
    for &pid in pids {
        if pid == 0 {
            continue;
        }
        let proc_dir = PathBuf::from(format!("/proc/{pid}"));
        if proc_dir.exists() {
            alive.push(pid);
        }
    }
    if alive.is_empty() {
        Ok(())
    } else {
        Err(alive)
    }
}
