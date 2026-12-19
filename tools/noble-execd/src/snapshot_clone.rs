#![forbid(unsafe_code)]
//! Verified Cloud Hypervisor CoW Snapshot & Sub-ms Clone Restore Harness (`snapshot_clone`).
//!
//! Enforces strict end-to-end admission & integrity invariants:
//! - Accepts ONLY a Verus-audited [`AuditedPureNoblePvhImage`] minted via
//!   `crate::microvm_bench` (`noble_pcc_core::pvh_pt_audit::audit_static_pvh_boot_image`),
//!   making snapshotting of unverified VMs unrepresentable at compile time.
//! - Boots ONE ephemeral, headless, serial-only Cloud Hypervisor microVM
//!   (`--api-socket <tmp/api.sock> --serial socket=<tmp/ser.sock> --console off --seccomp true`,
//!   ZERO `--net`/TAP/bridge changes), waits for `NOBLE_PURE_OS_READY`, seeds a deterministic
//!   pre-snapshot KV sentinel (`set snap_id golden_cow_v1`), pauses via `PUT /api/v1/vm.pause`,
//!   snapshots via `PUT /api/v1/vm.snapshot`, and shuts down cleanly via `PUT /api/v1/vmm.shutdown`.
//! - Seals a private-constructor [`VerifiedVmSnapshot`] newtype (ZERO `Deserialize`, ZERO
//!   `Default`, ZERO `Clone`, exhaustive destructuring, ZERO `..` wildcards) binding BLAKE3-256
//!   digests of EVERY snapshot file (`config.json`, `state.json`, `memory-ranges`), `elf_blake3`,
//!   and Verus `R5BootFacts`.
//! - Before EVERY clone launch, [`verify_and_restore_clone`] re-verifies every snapshot file
//!   on disk (rejecting symlinks, missing files, unexpected extra files, or any 1-bit tamper
//!   with `E_SNAPSHOT_TAMPER` BEFORE spawning Cloud Hypervisor).
//! - Launches Cloud Hypervisor with
//!   `--restore source_url=file://<snap_dir>,memory_restore_mode=copyonwrite,resume=true`,
//!   explicitly and honestly recording `MemoryRestoreMode` (falling back to `Copy` ONLY if the
//!   kernel/VMM rejects `copyonwrite` on the backing filesystem), proves live guest execution
//!   (`ps`, `mem`, `get snap_id`, CoW RAM mutation `set snap_id dirty_clone`, `GET /api/v1/vm.info`
//!   `state == "Running"`, and clean ACPI S5 `shutdown` -> exit code `0`), and guarantees
//!   zero orphan PIDs via unconditional `Drop` cleanup guards.

use std::collections::BTreeMap;
use std::fmt;
use std::fs::File;
use std::io::{Read, Write};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use noble_pcc_core::pvh_pt_audit::R5BootFacts;
use serde::{Deserialize, Serialize};

use crate::microvm_bench::{
    probe_cloud_hypervisor, resolve_git_commit, run_single_ephemeral_boot,
    verify_zero_orphan_pids, AuditedPureNoblePvhImage, MicroVmBenchError,
    EXPECTED_PURE_NOBLE_OS_BANNER, RESIDUAL_TCB_BOUNDARIES,
};

/// Canonical schema version for Cloud Hypervisor snapshot/clone benchmark receipts.
pub const SNAPSHOT_CLONE_BENCH_SCHEMA: &str = "noble-microvm-snapshot-clone-bench/v1";

/// Domain tag for canonical BLAKE3-256 digests over [`VerifiedVmSnapshot`] manifests.
pub const SNAPSHOT_MANIFEST_DOMAIN: &str = "noble-verified-vm-snapshot-manifest/v1";

/// Domain tag for canonical BLAKE3-256 digests over [`SnapshotCloneBenchReceipt`].
pub const SNAPSHOT_CLONE_RECEIPT_DOMAIN: &str = "noble-microvm-snapshot-clone-receipt/v1";

/// Expected Pure Noble OS interactive prompt.
pub const PURE_NOBLE_OS_PROMPT: &str = "noble> ";

/// Expected live `ps` response from a freshly booted or restored Pure Noble OS kernel.
pub const EXPECTED_PS_RESPONSE: &str = "PS OK a=1 h=0 m=0 s=1 w=0";

/// Expected live `mem` response from Pure Noble OS.
pub const EXPECTED_MEM_RESPONSE: &str = "MEM: PURE_NOBLE_WX c_lines=0 clang=0 world=16384B";

/// Expected clean ACPI S5 shutdown banner from Pure Noble OS.
pub const EXPECTED_SHUTDOWN_BANNER: &str = "NOBLE_PURE_OS_SHUTDOWN";

/// Pre-snapshot KV sentinel key written into guest RAM prior to `vm.pause`/`vm.snapshot`.
pub const SNAPSHOT_SENTINEL_KEY: &str = "snap_id";

/// Pre-snapshot KV sentinel value proving restored clones inherit snapshot RAM state.
pub const SNAPSHOT_SENTINEL_VALUE: &str = "golden_v1";

/// Clone-local mutation value written into guest RAM inside each clone to verify CoW isolation.
pub const CLONE_MUTATION_VALUE: &str = "dirty_clone";

/// Required snapshot file names emitted by Cloud Hypervisor `vm.snapshot`.
pub const SNAPSHOT_FILE_CONFIG: &str = "config.json";
pub const SNAPSHOT_FILE_STATE: &str = "state.json";
pub const SNAPSHOT_FILE_MEMORY_RANGES: &str = "memory-ranges";

/// Exact required snapshot file set (no missing files, no unexpected extra files).
const REQUIRED_SNAPSHOT_FILES: [&str; 3] = [
    SNAPSHOT_FILE_CONFIG,
    SNAPSHOT_FILE_MEMORY_RANGES,
    SNAPSHOT_FILE_STATE,
];

/// Guest RAM size in MiB used identically for cold-boot and snapshot-clone benchmarks
/// (matches `crate::microvm_bench::run_single_ephemeral_boot` `size=128M` for honest parity).
pub const SNAPSHOT_VM_MEMORY_MIB: u32 = 128;

/// Maximum bounded HTTP response header length from local Cloud Hypervisor API socket.
const MAX_HTTP_HEADER_BYTES: usize = 64 * 1024;

/// Maximum bounded HTTP response body length from local Cloud Hypervisor API socket.
const MAX_HTTP_BODY_BYTES: usize = 4 * 1024 * 1024;

/// Closed enum for Cloud Hypervisor `memory_restore_mode`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum MemoryRestoreMode {
    CopyOnWrite,
    Copy,
}

impl MemoryRestoreMode {
    /// Exact CLI parameter string accepted by Cloud Hypervisor `--restore memory_restore_mode=...`.
    pub const fn as_cli_str(self) -> &'static str {
        match self {
            Self::CopyOnWrite => "copyonwrite",
            Self::Copy => "copy",
        }
    }
}

/// Fail-closed error returned by the Cloud Hypervisor snapshot & CoW-clone restore harness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SnapshotCloneError {
    CloudHypervisorNotFound,
    InvalidConfig {
        detail: String,
    },
    ColdBootFailed {
        detail: String,
    },
    IoFailed {
        op: &'static str,
        detail: String,
    },
    ApiError {
        endpoint: &'static str,
        status_code: u16,
        body: String,
    },
    SnapshotIncomplete {
        detail: String,
    },
    SnapshotTamper {
        file_name: String,
        expected_blake3: String,
        actual_blake3: String,
    },
    RestoreTimeout {
        clone_index: usize,
        timeout_ms: u64,
        detail: String,
    },
    LiveProbeFailed {
        clone_index: usize,
        command: String,
        expected: String,
        captured: String,
    },
    VmInfoStateInvalid {
        clone_index: usize,
        observed_state: String,
    },
    UncleanVmExit {
        clone_index: usize,
        exit_code: Option<i32>,
        stderr: String,
    },
    OrphanPidsDetected {
        pids: Vec<u32>,
    },
}

impl SnapshotCloneError {
    /// Stable machine-readable error code (exhaustive match, ZERO wildcards).
    pub const fn code(&self) -> &'static str {
        match self {
            Self::CloudHypervisorNotFound => "E_SNAPSHOT_CHV_NOT_FOUND",
            Self::InvalidConfig { detail: _ } => "E_SNAPSHOT_INVALID_CONFIG",
            Self::ColdBootFailed { detail: _ } => "E_SNAPSHOT_COLD_BOOT_FAILED",
            Self::IoFailed { op: _, detail: _ } => "E_SNAPSHOT_IO_FAILED",
            Self::ApiError {
                endpoint: _,
                status_code: _,
                body: _,
            } => "E_SNAPSHOT_API_ERROR",
            Self::SnapshotIncomplete { detail: _ } => "E_SNAPSHOT_INCOMPLETE",
            Self::SnapshotTamper {
                file_name: _,
                expected_blake3: _,
                actual_blake3: _,
            } => "E_SNAPSHOT_TAMPER",
            Self::RestoreTimeout {
                clone_index: _,
                timeout_ms: _,
                detail: _,
            } => "E_SNAPSHOT_RESTORE_TIMEOUT",
            Self::LiveProbeFailed {
                clone_index: _,
                command: _,
                expected: _,
                captured: _,
            } => "E_SNAPSHOT_LIVE_PROBE_FAILED",
            Self::VmInfoStateInvalid {
                clone_index: _,
                observed_state: _,
            } => "E_SNAPSHOT_VMINFO_STATE",
            Self::UncleanVmExit {
                clone_index: _,
                exit_code: _,
                stderr: _,
            } => "E_SNAPSHOT_UNCLEAN_EXIT",
            Self::OrphanPidsDetected { pids: _ } => "E_SNAPSHOT_ORPHAN_PIDS",
        }
    }
}

impl fmt::Display for SnapshotCloneError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CloudHypervisorNotFound => write!(
                f,
                "{}: cloud-hypervisor binary not found in NOBLE_CHV_BIN, PATH, or /run/current-system/sw/bin/cloud-hypervisor",
                self.code()
            ),
            Self::InvalidConfig { detail } => {
                write!(f, "{}: invalid configuration: {detail}", self.code())
            }
            Self::ColdBootFailed { detail } => {
                write!(f, "{}: cold boot failed: {detail}", self.code())
            }
            Self::IoFailed { op, detail } => {
                write!(f, "{}: I/O error during {op}: {detail}", self.code())
            }
            Self::ApiError {
                endpoint,
                status_code,
                body,
            } => write!(
                f,
                "{}: Cloud Hypervisor API {endpoint} returned HTTP {status_code}: {body}",
                self.code()
            ),
            Self::SnapshotIncomplete { detail } => {
                write!(f, "{}: incomplete snapshot artifact set: {detail}", self.code())
            }
            Self::SnapshotTamper {
                file_name,
                expected_blake3,
                actual_blake3,
            } => write!(
                f,
                "{}: snapshot file `{file_name}` tampered (expected blake3={expected_blake3}, actual={actual_blake3})",
                self.code()
            ),
            Self::RestoreTimeout {
                clone_index,
                timeout_ms,
                detail,
            } => write!(
                f,
                "{}: restore clone #{clone_index} timed out after {timeout_ms} ms: {detail}",
                self.code()
            ),
            Self::LiveProbeFailed {
                clone_index,
                command,
                expected,
                captured,
            } => write!(
                f,
                "{}: restore clone #{clone_index} live probe `{command}` expected `{expected}`, captured={captured:?}",
                self.code()
            ),
            Self::VmInfoStateInvalid {
                clone_index,
                observed_state,
            } => write!(
                f,
                "{}: restore clone #{clone_index} vm.info state `{observed_state}` != Running",
                self.code()
            ),
            Self::UncleanVmExit {
                clone_index,
                exit_code,
                stderr,
            } => write!(
                f,
                "{}: restore clone #{clone_index} exited uncleanly (status={exit_code:?}, stderr={stderr:?})",
                self.code()
            ),
            Self::OrphanPidsDetected { pids } => {
                write!(f, "{}: orphan cloud-hypervisor PIDs remained alive: {pids:?}", self.code())
            }
        }
    }
}

impl std::error::Error for SnapshotCloneError {}

impl From<MicroVmBenchError> for SnapshotCloneError {
    fn from(err: MicroVmBenchError) -> Self {
        Self::ColdBootFailed {
            detail: err.to_string(),
        }
    }
}

/// Sealed, private-constructor Cloud Hypervisor VM snapshot bound to a Verus-audited
/// [`AuditedPureNoblePvhImage`].
///
/// Intentionally has ZERO `Deserialize`, ZERO `Default`, and ZERO `Clone`:
/// - Can ONLY be minted by [`capture_verified_vm_snapshot`] from an already-audited
///   [`AuditedPureNoblePvhImage`].
/// - Owns its ephemeral root directory and unconditionally removes it on `Drop`.
/// - Pins exact BLAKE3-256 digests for `config.json`, `state.json`, and `memory-ranges`,
///   plus `elf_blake3` and Verus `R5BootFacts`.
#[derive(Debug)]
pub struct VerifiedVmSnapshot {
    run_dir: PathBuf,
    snapshot_dir: PathBuf,
    serial_socket_path: PathBuf,
    elf_bytes_len: usize,
    elf_blake3: String,
    verified_kernel_bytes_len: usize,
    trampoline_bytes_len: usize,
    boot_facts: R5BootFacts,
    config_json_blake3: String,
    config_json_bytes: u64,
    state_json_blake3: String,
    state_json_bytes: u64,
    memory_ranges_blake3: String,
    memory_ranges_bytes: u64,
    capture_elapsed_ms: f64,
    template_pid: u32,
    manifest_blake3: String,
}

impl VerifiedVmSnapshot {
    fn compute_manifest_blake3(
        elf_bytes_len: usize,
        elf_blake3: &str,
        verified_kernel_bytes_len: usize,
        trampoline_bytes_len: usize,
        boot_facts: &R5BootFacts,
        config_json_blake3: &str,
        config_json_bytes: u64,
        state_json_blake3: &str,
        state_json_bytes: u64,
        memory_ranges_blake3: &str,
        memory_ranges_bytes: u64,
    ) -> String {
        let mut h = blake3::Hasher::new();
        h.update(SNAPSHOT_MANIFEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(&(elf_bytes_len as u64).to_le_bytes());
        h.update(elf_blake3.as_bytes());
        h.update(&[0u8]);
        h.update(&(verified_kernel_bytes_len as u64).to_le_bytes());
        h.update(&(trampoline_bytes_len as u64).to_le_bytes());
        h.update(&boot_facts.boot_entry_vaddr.to_le_bytes());
        h.update(&boot_facts.xen_phys32_entry.to_le_bytes());
        h.update(&boot_facts.pml4_vaddr.to_le_bytes());
        h.update(&boot_facts.guard_vaddr.to_le_bytes());
        h.update(&boot_facts.pt_load_count.to_le_bytes());
        h.update(&boot_facts.table_pages_visited.to_le_bytes());
        h.update(&boot_facts.present_2m_leaves.to_le_bytes());
        h.update(&boot_facts.present_4k_leaves.to_le_bytes());
        h.update(&boot_facts.exec_leaf_count.to_le_bytes());
        h.update(&boot_facts.writable_leaf_count.to_le_bytes());
        h.update(&[u8::from(boot_facts.initial_embedded_mappings_only)]);
        h.update(config_json_blake3.as_bytes());
        h.update(&[0u8]);
        h.update(&config_json_bytes.to_le_bytes());
        h.update(state_json_blake3.as_bytes());
        h.update(&[0u8]);
        h.update(&state_json_bytes.to_le_bytes());
        h.update(memory_ranges_blake3.as_bytes());
        h.update(&[0u8]);
        h.update(&memory_ranges_bytes.to_le_bytes());
        h.finalize().to_hex().to_string()
    }

    pub fn snapshot_dir(&self) -> &Path {
        &self.snapshot_dir
    }

    pub fn serial_socket_path(&self) -> &Path {
        &self.serial_socket_path
    }

    pub const fn elf_bytes_len(&self) -> usize {
        self.elf_bytes_len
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

    pub const fn boot_facts(&self) -> &R5BootFacts {
        &self.boot_facts
    }

    pub fn config_json_blake3(&self) -> &str {
        &self.config_json_blake3
    }

    pub const fn config_json_bytes(&self) -> u64 {
        self.config_json_bytes
    }

    pub fn state_json_blake3(&self) -> &str {
        &self.state_json_blake3
    }

    pub const fn state_json_bytes(&self) -> u64 {
        self.state_json_bytes
    }

    pub fn memory_ranges_blake3(&self) -> &str {
        &self.memory_ranges_blake3
    }

    pub const fn memory_ranges_bytes(&self) -> u64 {
        self.memory_ranges_bytes
    }

    pub const fn capture_elapsed_ms(&self) -> f64 {
        self.capture_elapsed_ms
    }

    pub const fn template_pid(&self) -> u32 {
        self.template_pid
    }

    pub fn manifest_blake3(&self) -> &str {
        &self.manifest_blake3
    }

    /// Re-verify every snapshot file on disk against this sealed snapshot's BLAKE3-256
    /// bindings BEFORE any Cloud Hypervisor restore invocation.
    ///
    /// Rejects symlinks, missing files, unexpected extra files, size drift, and any 1-bit
    /// modification in `config.json`, `state.json`, or `memory-ranges` with `E_SNAPSHOT_TAMPER`.
    pub fn verify_on_disk_integrity(&self) -> Result<f64, SnapshotCloneError> {
        let Self {
            run_dir: _,
            snapshot_dir,
            serial_socket_path: _,
            elf_bytes_len,
            elf_blake3,
            verified_kernel_bytes_len,
            trampoline_bytes_len,
            boot_facts,
            config_json_blake3,
            config_json_bytes,
            state_json_blake3,
            state_json_bytes,
            memory_ranges_blake3,
            memory_ranges_bytes,
            capture_elapsed_ms: _,
            template_pid: _,
            manifest_blake3,
        } = self;

        let t0 = Instant::now();
        let recomputed_manifest = Self::compute_manifest_blake3(
            *elf_bytes_len,
            elf_blake3,
            *verified_kernel_bytes_len,
            *trampoline_bytes_len,
            boot_facts,
            config_json_blake3,
            *config_json_bytes,
            state_json_blake3,
            *state_json_bytes,
            memory_ranges_blake3,
            *memory_ranges_bytes,
        );
        if recomputed_manifest != *manifest_blake3 {
            return Err(SnapshotCloneError::SnapshotTamper {
                file_name: "<manifest>".to_string(),
                expected_blake3: manifest_blake3.clone(),
                actual_blake3: recomputed_manifest,
            });
        }

        let observed = hash_snapshot_directory(snapshot_dir).map_err(|err| match err {
            SnapshotCloneError::SnapshotIncomplete { detail } => {
                SnapshotCloneError::SnapshotTamper {
                    file_name: detail,
                    expected_blake3: "<present>".to_string(),
                    actual_blake3: "<missing>".to_string(),
                }
            }
            other => other,
        })?;

        let expected_entries: [(&str, &str, u64); 3] = [
            (SNAPSHOT_FILE_CONFIG, config_json_blake3.as_str(), *config_json_bytes),
            (SNAPSHOT_FILE_STATE, state_json_blake3.as_str(), *state_json_bytes),
            (
                SNAPSHOT_FILE_MEMORY_RANGES,
                memory_ranges_blake3.as_str(),
                *memory_ranges_bytes,
            ),
        ];

        for (file_name, expected_hash, expected_len) in expected_entries {
            let Some((actual_hash, actual_len)) = observed.get(file_name) else {
                return Err(SnapshotCloneError::SnapshotTamper {
                    file_name: file_name.to_string(),
                    expected_blake3: expected_hash.to_string(),
                    actual_blake3: "<missing>".to_string(),
                });
            };
            if actual_hash != expected_hash || *actual_len != expected_len {
                return Err(SnapshotCloneError::SnapshotTamper {
                    file_name: file_name.to_string(),
                    expected_blake3: expected_hash.to_string(),
                    actual_blake3: actual_hash.clone(),
                });
            }
        }

        Ok(t0.elapsed().as_secs_f64() * 1_000.0)
    }
}

impl Drop for VerifiedVmSnapshot {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.run_dir);
    }
}

/// Outcome of a single verified ephemeral Cloud Hypervisor snapshot-restore clone.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct EphemeralRestoreSample {
    pub clone_index: usize,
    pub pid: u32,
    pub requested_mode: MemoryRestoreMode,
    pub actual_mode: MemoryRestoreMode,
    pub digest_verify_ms: f64,
    pub restore_to_live_ms: f64,
    pub total_lifecycle_ms: f64,
    pub clean_exit_code: i32,
    pub ps_probe_verified: bool,
    pub mem_probe_verified: bool,
    pub sentinel_state_verified: bool,
    pub cow_mutation_applied: bool,
    pub vm_info_running_verified: bool,
}

/// Complete auditable Cloud Hypervisor cold-boot vs CoW-clone restore benchmark receipt.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct SnapshotCloneBenchReceipt {
    pub schema: String,
    pub vmm_binary_version: String,
    pub git_commit: String,
    pub requested_memory_restore_mode: MemoryRestoreMode,
    pub actual_memory_restore_mode: MemoryRestoreMode,
    pub cow_fallback_reason: Option<String>,
    pub vm_memory_mib: u32,
    pub cold_boot_count: usize,
    pub restore_count: usize,
    pub cold_min_ms: f64,
    pub cold_p50_ms: f64,
    pub cold_p95_ms: f64,
    pub cold_max_ms: f64,
    pub snapshot_capture_ms: f64,
    pub restore_min_ms: f64,
    pub restore_p50_ms: f64,
    pub restore_p95_ms: f64,
    pub restore_max_ms: f64,
    pub restore_lifecycle_p50_ms: f64,
    pub restore_lifecycle_max_ms: f64,
    pub digest_verify_p50_ms: f64,
    pub speedup_cold_p50_over_restore_p50: f64,
    pub clean_exits: usize,
    pub orphan_pids: usize,
    pub elf_bytes_len: usize,
    pub elf_blake3: String,
    pub verified_kernel_bytes_len: usize,
    pub trampoline_bytes_len: usize,
    pub pvh_audit_pt_loads: u16,
    pub pvh_audit_exec_leaves: u16,
    pub pvh_audit_writable_leaves: u16,
    pub snapshot_config_blake3: String,
    pub snapshot_state_blake3: String,
    pub snapshot_memory_ranges_blake3: String,
    pub snapshot_memory_ranges_bytes: u64,
    pub snapshot_manifest_blake3: String,
    pub cow_isolation_verified: bool,
    pub residual_tcb_boundaries: Vec<String>,
    pub restore_samples: Vec<EphemeralRestoreSample>,
    pub receipt_blake3: String,
}

impl SnapshotCloneBenchReceipt {
    /// Recompute canonical domain-separated BLAKE3-256 over EVERY non-hash field
    /// (exhaustive destructuring, ZERO `..` wildcards).
    pub fn compute_canonical_blake3(&self) -> String {
        let Self {
            schema,
            vmm_binary_version,
            git_commit,
            requested_memory_restore_mode,
            actual_memory_restore_mode,
            cow_fallback_reason,
            vm_memory_mib,
            cold_boot_count,
            restore_count,
            cold_min_ms,
            cold_p50_ms,
            cold_p95_ms,
            cold_max_ms,
            snapshot_capture_ms,
            restore_min_ms,
            restore_p50_ms,
            restore_p95_ms,
            restore_max_ms,
            restore_lifecycle_p50_ms,
            restore_lifecycle_max_ms,
            digest_verify_p50_ms,
            speedup_cold_p50_over_restore_p50,
            clean_exits,
            orphan_pids,
            elf_bytes_len,
            elf_blake3,
            verified_kernel_bytes_len,
            trampoline_bytes_len,
            pvh_audit_pt_loads,
            pvh_audit_exec_leaves,
            pvh_audit_writable_leaves,
            snapshot_config_blake3,
            snapshot_state_blake3,
            snapshot_memory_ranges_blake3,
            snapshot_memory_ranges_bytes,
            snapshot_manifest_blake3,
            cow_isolation_verified,
            residual_tcb_boundaries,
            restore_samples,
            receipt_blake3: _,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(SNAPSHOT_CLONE_RECEIPT_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(schema.as_bytes());
        h.update(&[0u8]);
        h.update(vmm_binary_version.as_bytes());
        h.update(&[0u8]);
        h.update(git_commit.as_bytes());
        h.update(&[0u8]);
        h.update(requested_memory_restore_mode.as_cli_str().as_bytes());
        h.update(&[0u8]);
        h.update(actual_memory_restore_mode.as_cli_str().as_bytes());
        h.update(&[0u8]);
        match cow_fallback_reason {
            Some(reason) => {
                h.update(&[1u8]);
                h.update(&(reason.len() as u64).to_le_bytes());
                h.update(reason.as_bytes());
            }
            None => {
                h.update(&[0u8]);
            }
        }
        h.update(&vm_memory_mib.to_le_bytes());
        h.update(&(*cold_boot_count as u64).to_le_bytes());
        h.update(&(*restore_count as u64).to_le_bytes());
        h.update(&cold_min_ms.to_bits().to_le_bytes());
        h.update(&cold_p50_ms.to_bits().to_le_bytes());
        h.update(&cold_p95_ms.to_bits().to_le_bytes());
        h.update(&cold_max_ms.to_bits().to_le_bytes());
        h.update(&snapshot_capture_ms.to_bits().to_le_bytes());
        h.update(&restore_min_ms.to_bits().to_le_bytes());
        h.update(&restore_p50_ms.to_bits().to_le_bytes());
        h.update(&restore_p95_ms.to_bits().to_le_bytes());
        h.update(&restore_max_ms.to_bits().to_le_bytes());
        h.update(&restore_lifecycle_p50_ms.to_bits().to_le_bytes());
        h.update(&restore_lifecycle_max_ms.to_bits().to_le_bytes());
        h.update(&digest_verify_p50_ms.to_bits().to_le_bytes());
        h.update(&speedup_cold_p50_over_restore_p50.to_bits().to_le_bytes());
        h.update(&(*clean_exits as u64).to_le_bytes());
        h.update(&(*orphan_pids as u64).to_le_bytes());
        h.update(&(*elf_bytes_len as u64).to_le_bytes());
        h.update(elf_blake3.as_bytes());
        h.update(&[0u8]);
        h.update(&(*verified_kernel_bytes_len as u64).to_le_bytes());
        h.update(&(*trampoline_bytes_len as u64).to_le_bytes());
        h.update(&pvh_audit_pt_loads.to_le_bytes());
        h.update(&pvh_audit_exec_leaves.to_le_bytes());
        h.update(&pvh_audit_writable_leaves.to_le_bytes());
        h.update(snapshot_config_blake3.as_bytes());
        h.update(&[0u8]);
        h.update(snapshot_state_blake3.as_bytes());
        h.update(&[0u8]);
        h.update(snapshot_memory_ranges_blake3.as_bytes());
        h.update(&[0u8]);
        h.update(&snapshot_memory_ranges_bytes.to_le_bytes());
        h.update(snapshot_manifest_blake3.as_bytes());
        h.update(&[0u8]);
        h.update(&[u8::from(*cow_isolation_verified)]);
        h.update(&(residual_tcb_boundaries.len() as u64).to_le_bytes());
        for boundary in residual_tcb_boundaries {
            h.update(&(boundary.len() as u64).to_le_bytes());
            h.update(boundary.as_bytes());
        }
        h.update(&(restore_samples.len() as u64).to_le_bytes());
        for sample in restore_samples {
            let EphemeralRestoreSample {
                clone_index,
                pid,
                requested_mode,
                actual_mode,
                digest_verify_ms,
                restore_to_live_ms,
                total_lifecycle_ms,
                clean_exit_code,
                ps_probe_verified,
                mem_probe_verified,
                sentinel_state_verified,
                cow_mutation_applied,
                vm_info_running_verified,
            } = sample;
            h.update(&(*clone_index as u64).to_le_bytes());
            h.update(&pid.to_le_bytes());
            h.update(requested_mode.as_cli_str().as_bytes());
            h.update(&[0u8]);
            h.update(actual_mode.as_cli_str().as_bytes());
            h.update(&[0u8]);
            h.update(&digest_verify_ms.to_bits().to_le_bytes());
            h.update(&restore_to_live_ms.to_bits().to_le_bytes());
            h.update(&total_lifecycle_ms.to_bits().to_le_bytes());
            h.update(&clean_exit_code.to_le_bytes());
            h.update(&[u8::from(*ps_probe_verified)]);
            h.update(&[u8::from(*mem_probe_verified)]);
            h.update(&[u8::from(*sentinel_state_verified)]);
            h.update(&[u8::from(*cow_mutation_applied)]);
            h.update(&[u8::from(*vm_info_running_verified)]);
        }
        h.finalize().to_hex().to_string()
    }
}

/// Drop guard owning an ephemeral Cloud Hypervisor child process and optional ephemeral dir/files.
struct EphemeralChvGuard {
    child: Option<Child>,
    cleanup_dir: Option<PathBuf>,
    cleanup_files: Vec<PathBuf>,
}

impl EphemeralChvGuard {
    fn new(child: Child, cleanup_dir: Option<PathBuf>, cleanup_files: Vec<PathBuf>) -> Self {
        Self {
            child: Some(child),
            cleanup_dir,
            cleanup_files,
        }
    }

    fn try_wait(&mut self) -> Result<Option<Option<i32>>, SnapshotCloneError> {
        let Some(child) = self.child.as_mut() else {
            return Ok(Some(Some(0)));
        };
        match child.try_wait() {
            Ok(Some(status)) => {
                let _ = self.child.take();
                Ok(Some(status.code()))
            }
            Ok(None) => Ok(None),
            Err(e) => Err(SnapshotCloneError::IoFailed {
                op: "try_wait_chv",
                detail: e.to_string(),
            }),
        }
    }

    fn wait_for_exit(&mut self, timeout: Duration) -> Result<Option<i32>, SnapshotCloneError> {
        let deadline = Instant::now() + timeout;
        loop {
            if let Some(code) = self.try_wait()? {
                return Ok(code);
            }
            if Instant::now() >= deadline {
                if let Some(mut child) = self.child.take() {
                    let _ = child.kill();
                    let _ = child.wait();
                }
                return Ok(None);
            }
            std::thread::sleep(Duration::from_millis(2));
        }
    }
}

impl Drop for EphemeralChvGuard {
    fn drop(&mut self) {
        if let Some(mut child) = self.child.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
        for path in &self.cleanup_files {
            let _ = std::fs::remove_file(path);
        }
        if let Some(dir) = &self.cleanup_dir {
            let _ = std::fs::remove_dir_all(dir);
        }
    }
}

/// Untrusted JSON response subset returned by Cloud Hypervisor `GET /api/v1/vm.info`.
#[derive(Debug, Deserialize)]
struct ChvVmInfoResponse {
    state: String,
}

fn make_ephemeral_dir(tag: &str) -> Result<PathBuf, SnapshotCloneError> {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    // Keep path short so Unix domain socket paths stay strictly < 108-byte sun_path limit.
    let dir = std::env::temp_dir().join(format!("nsnap-{tag}-{}-{seq}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| SnapshotCloneError::IoFailed {
        op: "create_ephemeral_dir",
        detail: e.to_string(),
    })?;
    Ok(dir)
}

fn query_chv_version(chv_bin: &Path) -> Result<String, SnapshotCloneError> {
    let out = Command::new(chv_bin)
        .arg("--version")
        .output()
        .map_err(|e| SnapshotCloneError::IoFailed {
            op: "chv_version",
            detail: e.to_string(),
        })?;
    if !out.status.success() {
        return Err(SnapshotCloneError::IoFailed {
            op: "chv_version",
            detail: format!("non-zero exit: {:?}", out.status.code()),
        });
    }
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

fn blake3_file_streaming(path: &Path) -> Result<(String, u64), SnapshotCloneError> {
    let meta = std::fs::symlink_metadata(path).map_err(|e| SnapshotCloneError::IoFailed {
        op: "symlink_metadata_snapshot_file",
        detail: format!("{}: {e}", path.display()),
    })?;
    if !meta.file_type().is_file() {
        return Err(SnapshotCloneError::SnapshotTamper {
            file_name: path
                .file_name()
                .map(|s| s.to_string_lossy().into_owned())
                .unwrap_or_else(|| path.display().to_string()),
            expected_blake3: "<regular_file>".to_string(),
            actual_blake3: "<non_regular_or_symlink>".to_string(),
        });
    }
    let mut file = File::open(path).map_err(|e| SnapshotCloneError::IoFailed {
        op: "open_snapshot_file",
        detail: format!("{}: {e}", path.display()),
    })?;
    let mut hasher = blake3::Hasher::new();
    let mut buf = [0u8; 64 * 1024];
    let mut total: u64 = 0;
    loop {
        let n = file.read(&mut buf).map_err(|e| SnapshotCloneError::IoFailed {
            op: "read_snapshot_file",
            detail: format!("{}: {e}", path.display()),
        })?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
        total = total.saturating_add(n as u64);
    }
    Ok((hasher.finalize().to_hex().to_string(), total))
}

/// Enumerate and hash EVERY file in `snapshot_dir`, failing closed if any symlink,
/// directory, missing required file, or unexpected extra file is present.
fn hash_snapshot_directory(
    snapshot_dir: &Path,
) -> Result<BTreeMap<String, (String, u64)>, SnapshotCloneError> {
    let read_dir = std::fs::read_dir(snapshot_dir).map_err(|e| SnapshotCloneError::IoFailed {
        op: "read_snapshot_dir",
        detail: format!("{}: {e}", snapshot_dir.display()),
    })?;

    let mut hashes: BTreeMap<String, (String, u64)> = BTreeMap::new();
    for entry_res in read_dir {
        let entry = entry_res.map_err(|e| SnapshotCloneError::IoFailed {
            op: "iter_snapshot_dir",
            detail: e.to_string(),
        })?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if !REQUIRED_SNAPSHOT_FILES.contains(&name.as_str()) {
            return Err(SnapshotCloneError::SnapshotTamper {
                file_name: name,
                expected_blake3: "<absent>".to_string(),
                actual_blake3: "<unexpected_extra_file>".to_string(),
            });
        }
        let path = entry.path();
        let (digest, len) = blake3_file_streaming(&path)?;
        hashes.insert(name, (digest, len));
    }

    for required in REQUIRED_SNAPSHOT_FILES {
        if !hashes.contains_key(required) {
            return Err(SnapshotCloneError::SnapshotIncomplete {
                detail: format!("missing required snapshot file `{required}`"),
            });
        }
    }
    Ok(hashes)
}

fn connect_unix_with_retry(
    sock_path: &Path,
    deadline: Instant,
    op: &'static str,
) -> Result<UnixStream, SnapshotCloneError> {
    loop {
        match UnixStream::connect(sock_path) {
            Ok(stream) => return Ok(stream),
            Err(err) => {
                if Instant::now() >= deadline {
                    return Err(SnapshotCloneError::IoFailed {
                        op,
                        detail: format!(
                            "timed out connecting to {}: {err}",
                            sock_path.display()
                        ),
                    });
                }
                std::thread::sleep(Duration::from_micros(250));
            }
        }
    }
}

/// Minimal, fail-closed HTTP/1.1 client over Cloud Hypervisor's local Unix API socket.
fn chv_api_request(
    api_socket: &Path,
    method: &'static str,
    endpoint: &'static str,
    json_body: Option<&str>,
    deadline: Instant,
) -> Result<(u16, String), SnapshotCloneError> {
    let mut stream = connect_unix_with_retry(api_socket, deadline, "connect_chv_api")?;
    let remaining = deadline
        .saturating_duration_since(Instant::now())
        .max(Duration::from_millis(250));
    stream
        .set_read_timeout(Some(remaining))
        .map_err(|e| SnapshotCloneError::IoFailed {
            op: "api_set_read_timeout",
            detail: e.to_string(),
        })?;
    stream
        .set_write_timeout(Some(remaining))
        .map_err(|e| SnapshotCloneError::IoFailed {
            op: "api_set_write_timeout",
            detail: e.to_string(),
        })?;

    let req = match json_body {
        Some(body) => format!(
            "{method} {endpoint} HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
            body.len()
        ),
        None => format!(
            "{method} {endpoint} HTTP/1.1\r\nHost: localhost\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
        ),
    };
    stream
        .write_all(req.as_bytes())
        .map_err(|e| SnapshotCloneError::IoFailed {
            op: "api_write_request",
            detail: e.to_string(),
        })?;
    let _ = stream.flush();

    let mut raw: Vec<u8> = Vec::with_capacity(512);
    let mut chunk = [0u8; 1024];
    let header_end = loop {
        if let Some(pos) = find_subslice(&raw, b"\r\n\r\n") {
            break pos + 4;
        }
        if raw.len() >= MAX_HTTP_HEADER_BYTES {
            return Err(SnapshotCloneError::IoFailed {
                op: "api_read_headers",
                detail: "HTTP response headers exceeded 64 KiB cap".to_string(),
            });
        }
        let n = stream.read(&mut chunk).map_err(|e| SnapshotCloneError::IoFailed {
            op: "api_read_headers",
            detail: e.to_string(),
        })?;
        if n == 0 {
            return Err(SnapshotCloneError::IoFailed {
                op: "api_read_headers",
                detail: format!(
                    "EOF before HTTP header terminator on {endpoint}: {:?}",
                    String::from_utf8_lossy(&raw)
                ),
            });
        }
        raw.extend_from_slice(&chunk[..n]);
    };

    let header_text = String::from_utf8_lossy(&raw[..header_end]);
    let mut lines = header_text.split("\r\n");
    let status_line = lines.next().unwrap_or("");
    let status_code = parse_http_status_code(status_line).ok_or_else(|| {
        SnapshotCloneError::IoFailed {
            op: "api_parse_status",
            detail: format!("malformed HTTP status line: {status_line:?}"),
        }
    })?;

    let mut content_length: Option<usize> = None;
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                if let Ok(len) = v.trim().parse::<usize>() {
                    content_length = Some(len);
                }
            }
        }
    }

    if status_code == 204 || content_length == Some(0) {
        return Ok((status_code, String::new()));
    }

    let mut body_bytes = raw[header_end..].to_vec();
    match content_length {
        Some(expected_len) => {
            if expected_len > MAX_HTTP_BODY_BYTES {
                return Err(SnapshotCloneError::IoFailed {
                    op: "api_read_body",
                    detail: format!("HTTP Content-Length {expected_len} exceeds 4 MiB cap"),
                });
            }
            while body_bytes.len() < expected_len {
                let n = stream.read(&mut chunk).map_err(|e| SnapshotCloneError::IoFailed {
                    op: "api_read_body",
                    detail: e.to_string(),
                })?;
                if n == 0 {
                    break;
                }
                body_bytes.extend_from_slice(&chunk[..n]);
            }
            body_bytes.truncate(expected_len);
        }
        None => {
            while body_bytes.len() < MAX_HTTP_BODY_BYTES {
                match stream.read(&mut chunk) {
                    Ok(0) => break,
                    Ok(n) => body_bytes.extend_from_slice(&chunk[..n]),
                    Err(e)
                        if e.kind() == std::io::ErrorKind::WouldBlock
                            || e.kind() == std::io::ErrorKind::TimedOut =>
                    {
                        break;
                    }
                    Err(e) => {
                        return Err(SnapshotCloneError::IoFailed {
                            op: "api_read_body_eof",
                            detail: e.to_string(),
                        });
                    }
                }
            }
        }
    }

    Ok((
        status_code,
        String::from_utf8_lossy(&body_bytes).into_owned(),
    ))
}

fn find_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || needle.len() > haystack.len() {
        return None;
    }
    haystack.windows(needle.len()).position(|w| w == needle)
}

fn parse_http_status_code(status_line: &str) -> Option<u16> {
    let mut parts = status_line.split_whitespace();
    let proto = parts.next()?;
    if !proto.starts_with("HTTP/") {
        return None;
    }
    parts.next()?.parse::<u16>().ok()
}

fn read_serial_until(
    stream: &mut UnixStream,
    expected: &str,
    deadline: Instant,
    buf: &mut Vec<u8>,
) -> Result<bool, SnapshotCloneError> {
    let mut chunk = [0u8; 256];
    loop {
        if let Ok(text) = std::str::from_utf8(buf) {
            if text.contains(expected) {
                return Ok(true);
            }
        }
        if Instant::now() >= deadline {
            return Ok(false);
        }
        match stream.read(&mut chunk) {
            Ok(0) => {
                let matched = String::from_utf8_lossy(buf).contains(expected);
                return Ok(matched);
            }
            Ok(n) => {
                buf.extend_from_slice(&chunk[..n]);
            }
            Err(e)
                if e.kind() == std::io::ErrorKind::WouldBlock
                    || e.kind() == std::io::ErrorKind::TimedOut =>
            {
                continue;
            }
            Err(e) => {
                return Err(SnapshotCloneError::IoFailed {
                    op: "read_serial_socket",
                    detail: e.to_string(),
                });
            }
        }
    }
}

fn send_serial_command_and_expect(
    stream: &mut UnixStream,
    command: &str,
    expected: &str,
    deadline: Instant,
    clone_index: usize,
) -> Result<String, SnapshotCloneError> {
    let line = format!("{command}\n");
    stream
        .write_all(line.as_bytes())
        .map_err(|e| SnapshotCloneError::IoFailed {
            op: "write_serial_command",
            detail: format!("command `{command}`: {e}"),
        })?;
    let _ = stream.flush();

    let mut buf = Vec::with_capacity(256);
    let matched = read_serial_until(stream, expected, deadline, &mut buf)?;
    let captured = String::from_utf8_lossy(&buf).into_owned();
    if !matched {
        return Err(SnapshotCloneError::LiveProbeFailed {
            clone_index,
            command: command.to_string(),
            expected: expected.to_string(),
            captured,
        });
    }
    Ok(captured)
}

/// Boot ONE ephemeral headless, serial-only Cloud Hypervisor VM on an already-audited
/// [`AuditedPureNoblePvhImage`], wait for `NOBLE_PURE_OS_READY`, seed the pre-snapshot KV
/// sentinel, drive `PUT /api/v1/vm.pause` and `PUT /api/v1/vm.snapshot`, cleanly shut down
/// the template VM, and mint a BLAKE3-sealed [`VerifiedVmSnapshot`].
pub fn capture_verified_vm_snapshot(
    audited: &AuditedPureNoblePvhImage,
    timeout: Duration,
) -> Result<VerifiedVmSnapshot, SnapshotCloneError> {
    let chv_bin = probe_cloud_hypervisor().ok_or(SnapshotCloneError::CloudHypervisorNotFound)?;
    let run_dir = make_ephemeral_dir("tpl")?;
    let snap_dir = run_dir.join("snap");
    std::fs::create_dir_all(&snap_dir).map_err(|e| {
        let _ = std::fs::remove_dir_all(&run_dir);
        SnapshotCloneError::IoFailed {
            op: "create_snap_dir",
            detail: e.to_string(),
        }
    })?;

    let elf_path = run_dir.join("kernel.elf");
    let ser_sock = run_dir.join("ser.sock");
    let ser_lock = run_dir.join("ser.sock.lock");
    let api_sock = run_dir.join("api.sock");
    let api_lock = run_dir.join("api.sock.lock");

    if let Err(e) = std::fs::write(&elf_path, audited.elf_bytes()) {
        let _ = std::fs::remove_dir_all(&run_dir);
        return Err(SnapshotCloneError::IoFailed {
            op: "write_template_elf",
            detail: e.to_string(),
        });
    }

    let mem_arg = format!("size={}M", SNAPSHOT_VM_MEMORY_MIB);
    let serial_arg = format!("socket={}", ser_sock.display());

    let t_capture = Instant::now();
    let deadline = t_capture + timeout;

    let child = Command::new(&chv_bin)
        .arg("--kernel")
        .arg(&elf_path)
        .args([
            "--cpus",
            "boot=1",
            "--memory",
            &mem_arg,
            "--console",
            "off",
            "--seccomp",
            "true",
            "--api-socket",
        ])
        .arg(&api_sock)
        .arg("--serial")
        .arg(&serial_arg)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| {
            let _ = std::fs::remove_dir_all(&run_dir);
            SnapshotCloneError::IoFailed {
                op: "spawn_template_chv",
                detail: e.to_string(),
            }
        })?;

    let template_pid = child.id();
    // Guard cleans up the template child + API socket on scope exit (keeping `run_dir` only if we succeed).
    let mut guard = EphemeralChvGuard::new(
        child,
        None,
        vec![api_sock.clone(), api_lock.clone(), ser_sock.clone(), ser_lock.clone()],
    );

    let capture_res = (|| -> Result<VerifiedVmSnapshot, SnapshotCloneError> {
        let mut ser_stream = connect_unix_with_retry(&ser_sock, deadline, "connect_template_serial")?;
        ser_stream
            .set_read_timeout(Some(Duration::from_millis(200)))
            .map_err(|e| SnapshotCloneError::IoFailed {
                op: "template_serial_read_timeout",
                detail: e.to_string(),
            })?;
        ser_stream
            .set_write_timeout(Some(Duration::from_millis(500)))
            .map_err(|e| SnapshotCloneError::IoFailed {
                op: "template_serial_write_timeout",
                detail: e.to_string(),
            })?;

        // 1. Wait for verified boot readiness banner + interactive prompt.
        let mut boot_buf = Vec::with_capacity(256);
        let ready_ok = read_serial_until(&mut ser_stream, PURE_NOBLE_OS_PROMPT, deadline, &mut boot_buf)?;
        let boot_text = String::from_utf8_lossy(&boot_buf).into_owned();
        if !ready_ok || !boot_text.contains(EXPECTED_PURE_NOBLE_OS_BANNER) {
            return Err(SnapshotCloneError::LiveProbeFailed {
                clone_index: 0,
                command: "<boot>".to_string(),
                expected: EXPECTED_PURE_NOBLE_OS_BANNER.to_string(),
                captured: boot_text,
            });
        }

        // 2. Seed pre-snapshot KV sentinel into guest RAM before pausing.
        let seed_cmd = format!("set {SNAPSHOT_SENTINEL_KEY} {SNAPSHOT_SENTINEL_VALUE}");
        let _ = send_serial_command_and_expect(&mut ser_stream, &seed_cmd, "KV_OK", deadline, 0)?;
        let mut prompt_buf = Vec::with_capacity(32);
        let _ = read_serial_until(&mut ser_stream, PURE_NOBLE_OS_PROMPT, deadline, &mut prompt_buf)?;
        drop(ser_stream);

        // 3. Drive real Cloud Hypervisor HTTP-over-Unix-socket API: PUT /api/v1/vm.pause
        let (pause_status, pause_body) =
            chv_api_request(&api_sock, "PUT", "/api/v1/vm.pause", None, deadline)?;
        if pause_status != 204 && pause_status != 200 {
            return Err(SnapshotCloneError::ApiError {
                endpoint: "/api/v1/vm.pause",
                status_code: pause_status,
                body: pause_body,
            });
        }

        // 4. Drive real Cloud Hypervisor HTTP-over-Unix-socket API: PUT /api/v1/vm.snapshot
        let snap_req = serde_json::json!({
            "destination_url": format!("file://{}", snap_dir.display()),
        })
        .to_string();
        let (snap_status, snap_body) = chv_api_request(
            &api_sock,
            "PUT",
            "/api/v1/vm.snapshot",
            Some(&snap_req),
            deadline,
        )?;
        if snap_status != 204 && snap_status != 200 {
            return Err(SnapshotCloneError::ApiError {
                endpoint: "/api/v1/vm.snapshot",
                status_code: snap_status,
                body: snap_body,
            });
        }

        // 5. Cleanly shut down the paused template VMM via PUT /api/v1/vmm.shutdown and reap it.
        let _ = chv_api_request(&api_sock, "PUT", "/api/v1/vmm.shutdown", None, deadline);
        let _ = guard.wait_for_exit(Duration::from_secs(2))?;

        let capture_elapsed_ms = t_capture.elapsed().as_secs_f64() * 1_000.0;

        // 6. Hash EVERY file in `snap_dir` and bind with `elf_blake3` + Verus `R5BootFacts`.
        let file_hashes = hash_snapshot_directory(&snap_dir)?;
        let (config_json_blake3, config_json_bytes) = file_hashes
            .get(SNAPSHOT_FILE_CONFIG)
            .cloned()
            .ok_or_else(|| SnapshotCloneError::SnapshotIncomplete {
                detail: "missing config.json".to_string(),
            })?;
        let (state_json_blake3, state_json_bytes) = file_hashes
            .get(SNAPSHOT_FILE_STATE)
            .cloned()
            .ok_or_else(|| SnapshotCloneError::SnapshotIncomplete {
                detail: "missing state.json".to_string(),
            })?;
        let (memory_ranges_blake3, memory_ranges_bytes) = file_hashes
            .get(SNAPSHOT_FILE_MEMORY_RANGES)
            .cloned()
            .ok_or_else(|| SnapshotCloneError::SnapshotIncomplete {
                detail: "missing memory-ranges".to_string(),
            })?;

        let boot_facts = *audited.boot_facts();
        let manifest_blake3 = VerifiedVmSnapshot::compute_manifest_blake3(
            audited.elf_bytes().len(),
            audited.elf_blake3(),
            audited.verified_kernel_bytes_len(),
            audited.trampoline_bytes_len(),
            &boot_facts,
            &config_json_blake3,
            config_json_bytes,
            &state_json_blake3,
            state_json_bytes,
            &memory_ranges_blake3,
            memory_ranges_bytes,
        );

        Ok(VerifiedVmSnapshot {
            run_dir: run_dir.clone(),
            snapshot_dir: snap_dir,
            serial_socket_path: ser_sock,
            elf_bytes_len: audited.elf_bytes().len(),
            elf_blake3: audited.elf_blake3().to_string(),
            verified_kernel_bytes_len: audited.verified_kernel_bytes_len(),
            trampoline_bytes_len: audited.trampoline_bytes_len(),
            boot_facts,
            config_json_blake3,
            config_json_bytes,
            state_json_blake3,
            state_json_bytes,
            memory_ranges_blake3,
            memory_ranges_bytes,
            capture_elapsed_ms,
            template_pid,
            manifest_blake3,
        })
    })();

    // Ensure template process and sockets are cleaned up before returning.
    drop(guard);

    match capture_res {
        Ok(snapshot) => {
            if let Err(alive) = verify_zero_orphan_pids(&[snapshot.template_pid()]) {
                return Err(SnapshotCloneError::OrphanPidsDetected { pids: alive });
            }
            Ok(snapshot)
        }
        Err(err) => {
            let _ = std::fs::remove_dir_all(&run_dir);
            Err(err)
        }
    }
}

/// Inspect Cloud Hypervisor stderr to decide whether `copyonwrite` was explicitly rejected
/// by the backing filesystem or kernel.
fn stderr_indicates_cow_unsupported(stderr: &str) -> bool {
    let lower = stderr.to_ascii_lowercase();
    lower.contains("copyonwrite")
        || lower.contains("copy_on_write")
        || lower.contains("eopnotsupp")
        || lower.contains("operation not supported")
        || lower.contains("memory_restore_mode")
}

/// Attempt ONE restore spawn with a specific `MemoryRestoreMode`, returning either the live
/// sample or an error (including captured CHV stderr when the VMM exits early).
fn restore_clone_with_exact_mode(
    chv_bin: &Path,
    snapshot: &VerifiedVmSnapshot,
    requested_mode: MemoryRestoreMode,
    actual_mode: MemoryRestoreMode,
    digest_verify_ms: f64,
    clone_index: usize,
    timeout: Duration,
) -> Result<EphemeralRestoreSample, (SnapshotCloneError, String)> {
    let api_dir = make_ephemeral_dir("clone").map_err(|e| (e, String::new()))?;
    let api_sock = api_dir.join("api.sock");
    let stderr_path = api_dir.join("chv.err");
    let ser_sock = snapshot.serial_socket_path().to_path_buf();
    let ser_lock = PathBuf::from(format!("{}.lock", ser_sock.display()));

    // Clean any stale serial socket / lock file before launching the restored clone.
    let _ = std::fs::remove_file(&ser_sock);
    let _ = std::fs::remove_file(&ser_lock);

    let stderr_file = File::create(&stderr_path).map_err(|e| {
        let _ = std::fs::remove_dir_all(&api_dir);
        (
            SnapshotCloneError::IoFailed {
                op: "create_clone_stderr_file",
                detail: e.to_string(),
            },
            String::new(),
        )
    })?;

    let restore_arg = format!(
        "source_url=file://{},memory_restore_mode={},resume=true",
        snapshot.snapshot_dir().display(),
        actual_mode.as_cli_str()
    );

    let t0 = Instant::now();
    let child = Command::new(chv_bin)
        .arg("--api-socket")
        .arg(&api_sock)
        .args(["--seccomp", "true", "--restore"])
        .arg(&restore_arg)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::from(stderr_file))
        .spawn()
        .map_err(|e| {
            let _ = std::fs::remove_dir_all(&api_dir);
            (
                SnapshotCloneError::IoFailed {
                    op: "spawn_restore_chv",
                    detail: e.to_string(),
                },
                String::new(),
            )
        })?;

    let pid = child.id();
    let mut guard = EphemeralChvGuard::new(
        child,
        Some(api_dir),
        vec![ser_sock.clone(), ser_lock],
    );
    let deadline = t0 + timeout;

    let read_stderr = |path: &Path| -> String {
        std::fs::read_to_string(path)
            .unwrap_or_default()
            .trim()
            .to_string()
    };

    // Wait for restored VM's serial socket, checking for early VMM exit on each retry.
    let mut ser_stream = loop {
        match UnixStream::connect(&ser_sock) {
            Ok(s) => break s,
            Err(_) => {
                if let Ok(Some(exit_code)) = guard.try_wait() {
                    let stderr = read_stderr(&stderr_path);
                    return Err((
                        SnapshotCloneError::UncleanVmExit {
                            clone_index,
                            exit_code,
                            stderr: stderr.clone(),
                        },
                        stderr,
                    ));
                }
                if Instant::now() >= deadline {
                    let stderr = read_stderr(&stderr_path);
                    return Err((
                        SnapshotCloneError::RestoreTimeout {
                            clone_index,
                            timeout_ms: timeout.as_millis() as u64,
                            detail: format!("serial socket never bound (stderr={stderr:?})"),
                        },
                        stderr,
                    ));
                }
                std::thread::sleep(Duration::from_micros(200));
            }
        }
    };

    if let Err(e) = ser_stream.set_read_timeout(Some(Duration::from_millis(200))) {
        let stderr = read_stderr(&stderr_path);
        return Err((
            SnapshotCloneError::IoFailed {
                op: "clone_serial_read_timeout",
                detail: e.to_string(),
            },
            stderr,
        ));
    }
    if let Err(e) = ser_stream.set_write_timeout(Some(Duration::from_millis(500))) {
        let stderr = read_stderr(&stderr_path);
        return Err((
            SnapshotCloneError::IoFailed {
                op: "clone_serial_write_timeout",
                detail: e.to_string(),
            },
            stderr,
        ));
    }

    // 1. Live serial probe #1 (`ps`) — measures exact spawn-to-live-kernel-response latency!
    if let Err(e) = send_serial_command_and_expect(
        &mut ser_stream,
        "ps",
        EXPECTED_PS_RESPONSE,
        deadline,
        clone_index,
    ) {
        let stderr = read_stderr(&stderr_path);
        return Err((e, stderr));
    }
    let restore_to_live_ms = t0.elapsed().as_secs_f64() * 1_000.0;

    // 2. Verify live Cloud Hypervisor VMM API `GET /api/v1/vm.info` reports state == "Running".
    let (info_status, info_body) =
        chv_api_request(&api_sock, "GET", "/api/v1/vm.info", None, deadline).map_err(|e| {
            let stderr = read_stderr(&stderr_path);
            (e, stderr)
        })?;
    if info_status != 200 {
        let stderr = read_stderr(&stderr_path);
        return Err((
            SnapshotCloneError::ApiError {
                endpoint: "/api/v1/vm.info",
                status_code: info_status,
                body: info_body,
            },
            stderr,
        ));
    }
    let vm_info: ChvVmInfoResponse = serde_json::from_str(&info_body).map_err(|e| {
        let stderr = read_stderr(&stderr_path);
        (
            SnapshotCloneError::IoFailed {
                op: "parse_vm_info_json",
                detail: e.to_string(),
            },
            stderr,
        )
    })?;
    if vm_info.state != "Running" {
        let stderr = read_stderr(&stderr_path);
        return Err((
            SnapshotCloneError::VmInfoStateInvalid {
                clone_index,
                observed_state: vm_info.state,
            },
            stderr,
        ));
    }

    // 3. Live serial probe #2 (`mem`) proving Pure Noble W^X kernel memory state.
    if let Err(e) = send_serial_command_and_expect(
        &mut ser_stream,
        "mem",
        EXPECTED_MEM_RESPONSE,
        deadline,
        clone_index,
    ) {
        let stderr = read_stderr(&stderr_path);
        return Err((e, stderr));
    }

    // 4. Live serial probe #3 (`get snap_id`) proving restored RAM matches golden snapshot
    //    (and was NOT polluted by any prior clone's `set snap_id dirty_clone`).
    let get_cmd = format!("get {SNAPSHOT_SENTINEL_KEY}");
    let expected_get = format!("KV_OK {SNAPSHOT_SENTINEL_VALUE}");
    if let Err(e) = send_serial_command_and_expect(
        &mut ser_stream,
        &get_cmd,
        &expected_get,
        deadline,
        clone_index,
    ) {
        let stderr = read_stderr(&stderr_path);
        return Err((e, stderr));
    }

    // 5. Mutate guest RAM inside this clone (`set snap_id dirty_clone`) so subsequent clones'
    //    pre-launch BLAKE3 check + `get snap_id == KV_OK golden_v1` prove true CoW isolation.
    let dirty_cmd = format!("set {SNAPSHOT_SENTINEL_KEY} {CLONE_MUTATION_VALUE}");
    if let Err(e) =
        send_serial_command_and_expect(&mut ser_stream, &dirty_cmd, "KV_OK", deadline, clone_index)
    {
        let stderr = read_stderr(&stderr_path);
        return Err((e, stderr));
    }

    // 6. Clean ACPI S5 shutdown via serial (`shutdown\n`) and verify exit code 0.
    if let Err(e) = send_serial_command_and_expect(
        &mut ser_stream,
        "shutdown",
        EXPECTED_SHUTDOWN_BANNER,
        deadline,
        clone_index,
    ) {
        let stderr = read_stderr(&stderr_path);
        return Err((e, stderr));
    }
    drop(ser_stream);

    let remaining = deadline
        .saturating_duration_since(Instant::now())
        .max(Duration::from_millis(500));
    let exit_code = guard.wait_for_exit(remaining).map_err(|e| {
        let stderr = read_stderr(&stderr_path);
        (e, stderr)
    })?;
    let total_lifecycle_ms = t0.elapsed().as_secs_f64() * 1_000.0;

    if exit_code != Some(0) {
        let stderr = read_stderr(&stderr_path);
        return Err((
            SnapshotCloneError::UncleanVmExit {
                clone_index,
                exit_code,
                stderr: stderr.clone(),
            },
            stderr,
        ));
    }

    Ok(EphemeralRestoreSample {
        clone_index,
        pid,
        requested_mode,
        actual_mode,
        digest_verify_ms,
        restore_to_live_ms,
        total_lifecycle_ms,
        clean_exit_code: 0,
        ps_probe_verified: true,
        mem_probe_verified: true,
        sentinel_state_verified: true,
        cow_mutation_applied: true,
        vm_info_running_verified: true,
    })
}

/// Verify ALL snapshot BLAKE3 digests on disk BEFORE spawning Cloud Hypervisor, then restore
/// an ephemeral clone using `requested_mode` (`CopyOnWrite` preferred; falls back explicitly
/// and honestly to `Copy` ONLY if the kernel/VMM rejects `copyonwrite` on the backing FS).
pub fn verify_and_restore_clone(
    snapshot: &VerifiedVmSnapshot,
    requested_mode: MemoryRestoreMode,
    clone_index: usize,
    timeout: Duration,
) -> Result<(EphemeralRestoreSample, Option<String>), SnapshotCloneError> {
    // MANDATORY PRE-LAUNCH GATE: verify every snapshot file BLAKE3 before spawning VMM.
    let digest_verify_ms = snapshot.verify_on_disk_integrity()?;

    let chv_bin = probe_cloud_hypervisor().ok_or(SnapshotCloneError::CloudHypervisorNotFound)?;

    match restore_clone_with_exact_mode(
        &chv_bin,
        snapshot,
        requested_mode,
        requested_mode,
        digest_verify_ms,
        clone_index,
        timeout,
    ) {
        Ok(sample) => Ok((sample, None)),
        Err((_err, stderr))
            if requested_mode == MemoryRestoreMode::CopyOnWrite
                && stderr_indicates_cow_unsupported(&stderr) =>
        {
            let fallback_reason = format!("copyonwrite rejected by host/VMM: {stderr}");
            let (sample, _) = restore_clone_with_exact_mode(
                &chv_bin,
                snapshot,
                requested_mode,
                MemoryRestoreMode::Copy,
                digest_verify_ms,
                clone_index,
                timeout,
            )
            .map(|s| (s, ()))
            .map_err(|(e, _)| e)?;
            Ok((sample, Some(fallback_reason)))
        }
        Err((err, _)) => Err(err),
    }
}

/// Nearest-rank percentile (`p` in `0.0..=1.0`) over a non-empty sorted slice.
fn percentile_sorted(sorted: &[f64], p: f64) -> f64 {
    debug_assert!(!sorted.is_empty());
    let idx = ((sorted.len() as f64) * p).ceil().max(1.0) as usize - 1;
    sorted[idx.min(sorted.len() - 1)]
}

/// Run an apples-to-apples cold-boot vs CoW snapshot-clone benchmark on an already-audited
/// [`AuditedPureNoblePvhImage`]:
/// 1. Runs `cold_boot_count` (`>= 1`) consecutive cold boots via `microvm_bench::run_single_ephemeral_boot`.
/// 2. Captures ONE Verus-audited, BLAKE3-sealed [`VerifiedVmSnapshot`].
/// 3. Runs `restore_count` (`>= 10` recommended) consecutive verified CoW-clone restores via
///    [`verify_and_restore_clone`], proving live serial + VMM API execution and CoW isolation.
/// 4. Re-verifies snapshot integrity post-benchmark and asserts ZERO orphan PIDs.
/// 5. Emits a commit-bound, canonical-BLAKE3-sealed [`SnapshotCloneBenchReceipt`].
pub fn run_snapshot_clone_benchmark(
    repo_root: &Path,
    audited: &AuditedPureNoblePvhImage,
    cold_boot_count: usize,
    restore_count: usize,
    requested_mode: MemoryRestoreMode,
    per_vm_timeout: Duration,
) -> Result<(SnapshotCloneBenchReceipt, VerifiedVmSnapshot), SnapshotCloneError> {
    if cold_boot_count == 0 || restore_count == 0 {
        return Err(SnapshotCloneError::InvalidConfig {
            detail: "cold_boot_count and restore_count must both be >= 1".to_string(),
        });
    }

    let chv_bin = probe_cloud_hypervisor().ok_or(SnapshotCloneError::CloudHypervisorNotFound)?;
    let vmm_binary_version = query_chv_version(&chv_bin)?;
    let git_commit = resolve_git_commit(repo_root);

    let mut all_pids: Vec<u32> = Vec::with_capacity(cold_boot_count + restore_count + 1);

    // 1. Cold-boot baseline (identical 128 MiB PVH configuration via microvm_bench).
    let mut cold_ready_ms: Vec<f64> = Vec::with_capacity(cold_boot_count);
    for idx in 0..cold_boot_count {
        let sample = run_single_ephemeral_boot(&chv_bin, audited, idx, per_vm_timeout)?;
        all_pids.push(sample.pid);
        cold_ready_ms.push(sample.boot_to_serial_ready_ms);
    }
    cold_ready_ms.sort_by(|a, b| a.total_cmp(b));

    // 2. Capture sealed snapshot from ONE ephemeral audited Pure Noble PVH VM.
    let snapshot = capture_verified_vm_snapshot(audited, per_vm_timeout)?;
    all_pids.push(snapshot.template_pid());

    // 3. Consecutive verified snapshot-clone restores.
    let mut restore_samples: Vec<EphemeralRestoreSample> = Vec::with_capacity(restore_count);
    let mut cow_fallback_reason: Option<String> = None;
    let mut actual_mode = requested_mode;

    for idx in 0..restore_count {
        let (sample, fallback) =
            verify_and_restore_clone(&snapshot, requested_mode, idx, per_vm_timeout)?;
        all_pids.push(sample.pid);
        actual_mode = sample.actual_mode;
        if cow_fallback_reason.is_none() {
            cow_fallback_reason = fallback;
        }
        restore_samples.push(sample);
    }

    // 4. Final post-benchmark snapshot integrity check proving all clone RAM mutations stayed
    //    isolated in private CoW pages and NEVER mutated `memory-ranges` on disk.
    let _ = snapshot.verify_on_disk_integrity()?;
    let cow_isolation_verified = restore_samples
        .iter()
        .all(|s| s.sentinel_state_verified && s.cow_mutation_applied);

    // 5. Verify ZERO orphan cloud-hypervisor processes remain across cold, template, and clone PIDs.
    if let Err(alive) = verify_zero_orphan_pids(&all_pids) {
        return Err(SnapshotCloneError::OrphanPidsDetected { pids: alive });
    }

    let mut restore_live_ms: Vec<f64> = restore_samples
        .iter()
        .map(|s| s.restore_to_live_ms)
        .collect();
    restore_live_ms.sort_by(|a, b| a.total_cmp(b));

    let mut lifecycle_ms: Vec<f64> = restore_samples
        .iter()
        .map(|s| s.total_lifecycle_ms)
        .collect();
    lifecycle_ms.sort_by(|a, b| a.total_cmp(b));

    let mut verify_ms: Vec<f64> = restore_samples
        .iter()
        .map(|s| s.digest_verify_ms)
        .collect();
    verify_ms.sort_by(|a, b| a.total_cmp(b));

    let cold_min_ms = cold_ready_ms[0];
    let cold_p50_ms = percentile_sorted(&cold_ready_ms, 0.50);
    let cold_p95_ms = percentile_sorted(&cold_ready_ms, 0.95);
    let cold_max_ms = cold_ready_ms[cold_ready_ms.len() - 1];

    let restore_min_ms = restore_live_ms[0];
    let restore_p50_ms = percentile_sorted(&restore_live_ms, 0.50);
    let restore_p95_ms = percentile_sorted(&restore_live_ms, 0.95);
    let restore_max_ms = restore_live_ms[restore_live_ms.len() - 1];

    let restore_lifecycle_p50_ms = percentile_sorted(&lifecycle_ms, 0.50);
    let restore_lifecycle_max_ms = lifecycle_ms[lifecycle_ms.len() - 1];
    let digest_verify_p50_ms = percentile_sorted(&verify_ms, 0.50);
    let speedup_cold_p50_over_restore_p50 = if restore_p50_ms > 0.0 {
        cold_p50_ms / restore_p50_ms
    } else {
        0.0
    };
    let clean_exits = restore_samples
        .iter()
        .filter(|s| s.clean_exit_code == 0)
        .count();

    let facts = snapshot.boot_facts();
    let mut boundaries: Vec<String> = RESIDUAL_TCB_BOUNDARIES
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    boundaries.push("cloud_hypervisor_snapshot_restore_and_host_cow_mmap_outside_lean_tcb".to_string());

    let mut receipt = SnapshotCloneBenchReceipt {
        schema: SNAPSHOT_CLONE_BENCH_SCHEMA.to_string(),
        vmm_binary_version,
        git_commit,
        requested_memory_restore_mode: requested_mode,
        actual_memory_restore_mode: actual_mode,
        cow_fallback_reason,
        vm_memory_mib: SNAPSHOT_VM_MEMORY_MIB,
        cold_boot_count,
        restore_count,
        cold_min_ms,
        cold_p50_ms,
        cold_p95_ms,
        cold_max_ms,
        snapshot_capture_ms: snapshot.capture_elapsed_ms(),
        restore_min_ms,
        restore_p50_ms,
        restore_p95_ms,
        restore_max_ms,
        restore_lifecycle_p50_ms,
        restore_lifecycle_max_ms,
        digest_verify_p50_ms,
        speedup_cold_p50_over_restore_p50,
        clean_exits,
        orphan_pids: 0,
        elf_bytes_len: snapshot.elf_bytes_len(),
        elf_blake3: snapshot.elf_blake3().to_string(),
        verified_kernel_bytes_len: snapshot.verified_kernel_bytes_len(),
        trampoline_bytes_len: snapshot.trampoline_bytes_len(),
        pvh_audit_pt_loads: facts.pt_load_count,
        pvh_audit_exec_leaves: facts.exec_leaf_count,
        pvh_audit_writable_leaves: facts.writable_leaf_count,
        snapshot_config_blake3: snapshot.config_json_blake3().to_string(),
        snapshot_state_blake3: snapshot.state_json_blake3().to_string(),
        snapshot_memory_ranges_blake3: snapshot.memory_ranges_blake3().to_string(),
        snapshot_memory_ranges_bytes: snapshot.memory_ranges_bytes(),
        snapshot_manifest_blake3: snapshot.manifest_blake3().to_string(),
        cow_isolation_verified,
        residual_tcb_boundaries: boundaries,
        restore_samples,
        receipt_blake3: String::new(),
    };
    receipt.receipt_blake3 = receipt.compute_canonical_blake3();
    Ok((receipt, snapshot))
}
