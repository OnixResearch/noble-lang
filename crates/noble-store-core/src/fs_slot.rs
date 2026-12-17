#![forbid(unsafe_code)]
//! Atomic filesystem slot table and bounded watch-sync loop for `noble-store-core`.
//!
//! Zero `iroh`, zero `tokio`, zero network I/O.
//! Only `VerifiedImplSlot` values minted from a Step 3 `AdmissionCapability`-backed
//! `AdmissionReceipt` and passing 3-step selection (Eligibility -> Preference ->
//! Linked Layout Binding) can ever be written to `--out-dir`.

use std::fs::{self, OpenOptions};
use std::io::{Read, Write};
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use serde::{Deserialize, Serialize};

use crate::core::{
    reject_duplicate_json_keys, AbiId, AdmissionVerifierPort, Blake3Hex32, BlobStorePort,
    BundleHash, ContractId, CoreError, DocIndexPort, InMemorySlotTable, InstalledSlotReceipt,
    IsaTarget, LinkedLayoutSpec, SlotSelectionPolicy, SlotTablePort, SpecId, SwapOutcome,
    VerifiedImplSlot, WorldStoreSyncEngine, MAX_ARTIFACT_BYTES,
};

static ATOMIC_WRITE_SEQ: AtomicU64 = AtomicU64::new(1);

const MAX_SLOT_RECEIPT_BYTES: usize = 256 * 1024;
const MAX_SLOT_DIR_ENTRIES: usize = 4096;
const LAYOUT_BINDING_DOMAIN_SEP: &[u8] = b"noble-linked-layout-binding/v1\0";
const SLOT_RECEIPT_DOMAIN_SEP: &[u8] = b"noble-installed-slot-receipt/v2\0";

/// Canonical schema tag for persisted atomic slot commit receipts (`<abi_id>.slot.json`).
pub const SLOT_RECEIPT_SCHEMA_V2: &str = "noble-store-slot-receipt/v2";

/// Monotonic atomic write sequence counter for unique `.tmp.<pid>.<seq>` filenames.
pub fn next_atomic_write_seq() -> u64 {
    ATOMIC_WRITE_SEQ.fetch_add(1, Ordering::Relaxed)
}

/// Extract the numeric PID from an atomic temp filename containing `.tmp.<pid>.`.
pub fn parse_tmp_pid(name: &str) -> Option<u32> {
    let idx = name.find(".tmp.")?;
    let after = name.get(idx.saturating_add(5)..)?;
    let pid_part = after.split('.').next()?;
    pid_part.parse::<u32>().ok()
}

/// Check whether a local OS process `pid` is currently alive (pure `std`, zero `libc`).
pub fn is_pid_alive(pid: u32) -> bool {
    if pid == 0 {
        return false;
    }
    if pid == std::process::id() {
        return true;
    }
    #[cfg(target_os = "linux")]
    {
        Path::new(&format!("/proc/{pid}")).exists()
    }
    #[cfg(not(target_os = "linux"))]
    {
        false
    }
}

// Exact OS/architecture `O_NOFOLLOW` bitmasks matching kernel UAPI headers and `libc`:
// - Linux x86/x86_64/riscv/s390x/loongarch64: 0o400_000 (0x20000)
// - Linux aarch64/arm/powerpc/powerpc64:      0o100_000 (0x8000)
// - macOS/iOS/BSD family:                     0x0100
#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "x86_64",
        target_arch = "x86",
        target_arch = "riscv64",
        target_arch = "riscv32",
        target_arch = "s390x",
        target_arch = "loongarch64",
    )
))]
const O_NOFOLLOW_FLAG: i32 = 0o400_000;

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64",
    )
))]
const O_NOFOLLOW_FLAG: i32 = 0o100_000;

#[cfg(any(
    target_os = "macos",
    target_os = "ios",
    target_os = "freebsd",
    target_os = "dragonfly",
    target_os = "openbsd",
    target_os = "netbsd",
))]
const O_NOFOLLOW_FLAG: i32 = 0x0100;

// Exact OS/architecture `O_NONBLOCK` bitmasks matching kernel UAPI headers (prevents FIFO open hangs):
// - Linux x86/x86_64/aarch64/arm/riscv/powerpc/s390x/loongarch64: 0o4000 (0x800)
// - macOS/iOS/BSD family: 0x0004
#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "x86_64",
        target_arch = "x86",
        target_arch = "riscv64",
        target_arch = "riscv32",
        target_arch = "s390x",
        target_arch = "loongarch64",
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64",
    )
))]
const O_NONBLOCK_FLAG: i32 = 0o4_000;

#[cfg(any(
    target_os = "macos",
    target_os = "ios",
    target_os = "freebsd",
    target_os = "dragonfly",
    target_os = "openbsd",
    target_os = "netbsd",
))]
const O_NONBLOCK_FLAG: i32 = 0x0004;

#[cfg(all(
    unix,
    not(any(
        all(
            target_os = "linux",
            any(
                target_arch = "x86_64",
                target_arch = "x86",
                target_arch = "riscv64",
                target_arch = "riscv32",
                target_arch = "s390x",
                target_arch = "loongarch64",
                target_arch = "aarch64",
                target_arch = "arm",
                target_arch = "powerpc",
                target_arch = "powerpc64",
            )
        ),
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "dragonfly",
        target_os = "openbsd",
        target_os = "netbsd",
    ))
))]
compile_error!(
    "O_NOFOLLOW_FLAG is not defined for this Unix target OS/architecture; \
     refusing to silently compile with an incorrect flag bitmask"
);

/// Return the compile-time-verified `O_NOFOLLOW` bitmask for the active Unix target.
#[cfg(unix)]
pub const fn o_nofollow_flag() -> i32 {
    O_NOFOLLOW_FLAG
}

/// Atomic filesystem-backed `SlotTablePort`.
///
/// Persists content-addressed `<out_dir>/<abi_id>.<artifact_blake3>.artifact.bin`
/// first, then atomically commits `<out_dir>/<abi_id>.slot.json` as the sole
/// atomic commit point via `create_new(true)` + `O_NOFOLLOW` temp files ONLY
/// when `InMemorySlotTable`'s 3-step selection (Eligibility -> Preference -> Binding)
/// admits an initial install or improving hot-swap.
#[derive(Debug, Clone)]
pub struct AtomicFsSlotTable {
    out_dir: PathBuf,
    inner: InMemorySlotTable,
    last_io_error: Option<String>,
}

pub fn reject_parent_dir_components(path: &Path) -> Result<(), CoreError> {
    if path.components().any(|c| matches!(c, Component::ParentDir)) {
        return Err(CoreError::Transport(format!(
            "out_dir `{}` contains forbidden parent traversal `..` component (rejected fail-closed)",
            path.display()
        )));
    }
    Ok(())
}

pub fn resolve_out_dir_path(out_dir: &Path) -> Result<PathBuf, CoreError> {
    reject_parent_dir_components(out_dir)?;
    let mut resolved = if out_dir.is_relative() {
        fs::canonicalize(".").map_err(|e| {
            CoreError::Transport(format!("canonicalize working directory `.`: {e}"))
        })?
    } else {
        PathBuf::new()
    };
    for component in out_dir.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                return Err(CoreError::Transport(format!(
                    "out_dir `{}` contains forbidden parent traversal `..` component (rejected fail-closed)",
                    out_dir.display()
                )));
            }
            other => resolved.push(other),
        }
    }
    Ok(resolved)
}

pub fn reject_symlink_in_path(path: &Path, allow_missing_tail: bool) -> Result<(), CoreError> {
    reject_parent_dir_components(path)?;
    let mut prefix = PathBuf::new();
    for component in path.components() {
        prefix.push(component);
        match fs::symlink_metadata(&prefix) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(CoreError::Transport(format!(
                        "out_dir component `{}` is a symlink (rejected fail-closed)",
                        prefix.display()
                    )));
                }
            }
            Err(e) if allow_missing_tail && e.kind() == std::io::ErrorKind::NotFound => break,
            Err(e) => {
                return Err(CoreError::Transport(format!(
                    "stat out_dir component `{}`: {e}",
                    prefix.display()
                )));
            }
        }
    }
    Ok(())
}

pub fn verify_existing_dir_no_symlinks(dir: &Path) -> Result<(), CoreError> {
    reject_symlink_in_path(dir, false)?;
    let meta = fs::symlink_metadata(dir)
        .map_err(|e| CoreError::Transport(format!("stat out_dir `{}`: {e}", dir.display())))?;
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return Err(CoreError::Transport(format!(
            "out_dir `{}` must be a non-symlink directory",
            dir.display()
        )));
    }
    Ok(())
}

pub fn write_new_nofollow_temp_mode(
    tmp_path: &Path,
    bytes: &[u8],
    mode_override: Option<u32>,
) -> Result<(), String> {
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        opts.custom_flags(O_NOFOLLOW_FLAG);
        if let Some(mode) = mode_override {
            opts.mode(mode);
        }
    }
    #[cfg(not(unix))]
    {
        let _ = mode_override;
    }
    let mut file = opts
        .open(tmp_path)
        .map_err(|e| format!("create temp file `{}`: {e}", tmp_path.display()))?;
    if let Err(e) = file.write_all(bytes).and_then(|()| file.sync_all()) {
        drop(file);
        match fs::remove_file(tmp_path) {
            Ok(()) => {}
            Err(cleanup_err) => {
                return Err(format!(
                    "write temp file `{}`: {e} (cleanup also failed: {cleanup_err})",
                    tmp_path.display()
                ));
            }
        }
        return Err(format!("write temp file `{}`: {e}", tmp_path.display()));
    }
    Ok(())
}

pub fn atomic_write_via_nofollow_temp_mode(
    tmp_path: &Path,
    dest_path: &Path,
    bytes: &[u8],
    mode_override: Option<u32>,
) -> Result<(), String> {
    write_new_nofollow_temp_mode(tmp_path, bytes, mode_override)?;
    if let Err(e) = fs::rename(tmp_path, dest_path) {
        match fs::remove_file(tmp_path) {
            Ok(()) => {}
            Err(cleanup_err) => {
                return Err(format!(
                    "atomic rename `{}` -> `{}`: {e} (cleanup also failed: {cleanup_err})",
                    tmp_path.display(),
                    dest_path.display()
                ));
            }
        }
        return Err(format!(
            "atomic rename `{}` -> `{}`: {e}",
            tmp_path.display(),
            dest_path.display()
        ));
    }
    if let Some(parent_dir) = dest_path.parent().filter(|p| !p.as_os_str().is_empty()) {
        let dir_handle = fs::File::open(parent_dir).map_err(|e| {
            format!(
                "open parent directory `{}` for fsync after rename: {e}",
                parent_dir.display()
            )
        })?;
        dir_handle.sync_all().map_err(|e| {
            format!(
                "fsync parent directory `{}` after atomic rename: {e}",
                parent_dir.display()
            )
        })?;
    }
    Ok(())
}

pub fn atomic_write_via_nofollow_temp(
    tmp_path: &Path,
    dest_path: &Path,
    bytes: &[u8],
) -> Result<(), String> {
    atomic_write_via_nofollow_temp_mode(tmp_path, dest_path, bytes, None)
}

pub enum ReadRegularFileError {
    SymlinkAttack(String),
    Other,
}

enum ValidateSlotError {
    SymlinkAttack(String),
    Torn,
}

#[cfg(target_os = "linux")]
const ELOOP_ERRNO: i32 = 40;

#[cfg(any(
    target_os = "macos",
    target_os = "ios",
    target_os = "freebsd",
    target_os = "dragonfly",
    target_os = "openbsd",
    target_os = "netbsd",
))]
const ELOOP_ERRNO: i32 = 62;

fn is_eloop_error(err: &std::io::Error) -> bool {
    #[cfg(unix)]
    {
        err.raw_os_error() == Some(ELOOP_ERRNO)
    }
    #[cfg(not(unix))]
    {
        let _ = err;
        false
    }
}

pub fn read_regular_file_nofollow(
    path: &Path,
    max_bytes: usize,
) -> Result<Vec<u8>, ReadRegularFileError> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        opts.custom_flags(O_NOFOLLOW_FLAG | O_NONBLOCK_FLAG);
    }
    let file = opts.open(path).map_err(|e| {
        if is_eloop_error(&e) {
            ReadRegularFileError::SymlinkAttack(format!(
                "symlink attack (ELOOP) on open `{}` with O_NOFOLLOW: {e}",
                path.display()
            ))
        } else {
            ReadRegularFileError::Other
        }
    })?;
    let meta = file.metadata().map_err(|_| ReadRegularFileError::Other)?;
    if !meta.is_file() {
        return Err(ReadRegularFileError::Other);
    }
    let mut bytes = Vec::new();
    let limit = (max_bytes as u64).saturating_add(1);
    file.take(limit)
        .read_to_end(&mut bytes)
        .map_err(|_| ReadRegularFileError::Other)?;
    if bytes.len() > max_bytes {
        return Err(ReadRegularFileError::Other);
    }
    Ok(bytes)
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct TransitiveDepDiskWire {
    contract_id: String,
    abi_id: String,
    isa_required: IsaTarget,
    execution_model_blake3: String,
    exec_fn: String,
    peak_stack_bytes: u64,
    contract_compatible: bool,
}

struct ParsedTransitiveDep {
    contract_id: ContractId,
    abi_id: AbiId,
    isa_required: IsaTarget,
    execution_model_blake3: Blake3Hex32,
    exec_fn: String,
    peak_stack_bytes: u64,
    contract_compatible: bool,
}

struct LayoutBindingDigestInput<'a> {
    abi_id: &'a AbiId,
    contract_id: &'a ContractId,
    artifact_blake3: &'a Blake3Hex32,
    artifact_len: u64,
    target_offset: u64,
    capability_blake3: &'a Blake3Hex32,
    entry_precondition: &'a str,
    callee_bytes_blake3: &'a Blake3Hex32,
    exec_fn: &'a str,
    peak_stack_fn: &'a str,
    peak_stack_bytes: u64,
    transitive_deps: &'a [ParsedTransitiveDep],
}

fn recompute_no_frag_layout_binding_blake3(input: &LayoutBindingDigestInput<'_>) -> Blake3Hex32 {
    let LayoutBindingDigestInput {
        abi_id,
        contract_id,
        artifact_blake3,
        artifact_len,
        target_offset,
        capability_blake3,
        entry_precondition,
        callee_bytes_blake3,
        exec_fn,
        peak_stack_fn,
        peak_stack_bytes,
        transitive_deps,
    } = input;
    let mut lh = blake3::Hasher::new();
    lh.update(LAYOUT_BINDING_DOMAIN_SEP);
    lh.update(abi_id.as_digest().as_bytes());
    lh.update(contract_id.as_digest().as_bytes());
    lh.update(artifact_blake3.as_bytes());
    lh.update(&artifact_len.to_le_bytes());
    lh.update(&target_offset.to_le_bytes());
    lh.update(capability_blake3.as_bytes());
    lh.update(&(entry_precondition.len() as u64).to_le_bytes());
    lh.update(entry_precondition.as_bytes());
    lh.update(&target_offset.to_le_bytes());
    lh.update(callee_bytes_blake3.as_bytes());
    lh.update(contract_id.as_digest().as_bytes());
    lh.update(&(exec_fn.len() as u64).to_le_bytes());
    lh.update(exec_fn.as_bytes());
    lh.update(&(peak_stack_fn.len() as u64).to_le_bytes());
    lh.update(peak_stack_fn.as_bytes());
    lh.update(&peak_stack_bytes.to_le_bytes());
    lh.update(&(transitive_deps.len() as u64).to_le_bytes());
    for dep in *transitive_deps {
        let ParsedTransitiveDep {
            contract_id: dep_cid,
            abi_id: dep_abi,
            isa_required: dep_isa,
            execution_model_blake3: dep_model_b3,
            exec_fn: dep_exec,
            peak_stack_bytes: dep_stack,
            contract_compatible: dep_ok,
        } = dep;
        lh.update(dep_cid.as_digest().as_bytes());
        lh.update(dep_abi.as_digest().as_bytes());
        lh.update(dep_isa.as_str().as_bytes());
        lh.update(dep_model_b3.as_bytes());
        lh.update(&(dep_exec.len() as u64).to_le_bytes());
        lh.update(dep_exec.as_bytes());
        lh.update(&dep_stack.to_le_bytes());
        lh.update(&[u8::from(*dep_ok)]);
    }
    lh.update(&[0u8]);
    Blake3Hex32::from_bytes(*lh.finalize().as_bytes())
}

struct SlotReceiptDigestInput<'a> {
    spec_id: &'a SpecId,
    contract_id: &'a ContractId,
    abi_id: &'a AbiId,
    artifact_blake3: &'a Blake3Hex32,
    artifact_len: u64,
    target_offset: u64,
    capability_blake3: &'a Blake3Hex32,
    layout_binding_blake3: &'a Blake3Hex32,
    step_bound_blake3: &'a Blake3Hex32,
    stack_bound_blake3: &'a Blake3Hex32,
}

fn recompute_slot_receipt_blake3(input: &SlotReceiptDigestInput<'_>) -> Blake3Hex32 {
    let SlotReceiptDigestInput {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        artifact_len,
        target_offset,
        capability_blake3,
        layout_binding_blake3,
        step_bound_blake3,
        stack_bound_blake3,
    } = input;
    let mut rh = blake3::Hasher::new();
    rh.update(SLOT_RECEIPT_DOMAIN_SEP);
    rh.update(spec_id.as_digest().as_bytes());
    rh.update(contract_id.as_digest().as_bytes());
    rh.update(abi_id.as_digest().as_bytes());
    rh.update(artifact_blake3.as_bytes());
    rh.update(&artifact_len.to_le_bytes());
    rh.update(&target_offset.to_le_bytes());
    rh.update(capability_blake3.as_bytes());
    rh.update(layout_binding_blake3.as_bytes());
    rh.update(step_bound_blake3.as_bytes());
    rh.update(stack_bound_blake3.as_bytes());
    Blake3Hex32::from_bytes(*rh.finalize().as_bytes())
}

/// Private wire struct for validating committed `<abi_id>.slot.json` files during
/// crash recovery. Discarded immediately; NEVER constructs a `VerifiedImplSlot`.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SlotReceiptDiskWire {
    schema: String,
    status: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    artifact_filename: String,
    bundle_blake3: String,
    isa_required: IsaTarget,
    execution_model: String,
    checker_digest: String,
    capability_blake3: String,
    step_bound: u64,
    step_bound_unit: String,
    step_bound_expr_json: String,
    step_bound_blake3: String,
    stack_bytes: u64,
    stack_bound_blake3: String,
    artifact_len: usize,
    target_offset: u64,
    entry_precondition: String,
    callee_bytes_blake3: String,
    exec_fn: String,
    peak_stack_fn: String,
    transitive_deps: Vec<TransitiveDepDiskWire>,
    layout_has_fragment_binding: bool,
    layout_binding_blake3: String,
    slot_receipt_blake3: String,
    checker_summary: String,
}

/// Integrity-checked metadata summary of a committed on-disk slot found during
/// crash recovery. Intentionally NOT a `VerifiedImplSlot` (never bypasses live
/// cryptographic replay for runtime admission).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommittedSlotRecord {
    pub spec_id: SpecId,
    pub contract_id: ContractId,
    pub abi_id: AbiId,
    pub artifact_blake3: Blake3Hex32,
    pub bundle_blake3: BundleHash,
    pub isa_required: IsaTarget,
    pub execution_model: String,
    pub checker_digest: Blake3Hex32,
    pub capability_blake3: Blake3Hex32,
    pub layout_binding_blake3: Blake3Hex32,
    pub slot_receipt_blake3: Blake3Hex32,
    pub artifact_path: PathBuf,
    pub receipt_path: PathBuf,
    pub step_bound: u64,
    pub stack_bytes: u64,
    pub artifact_len: usize,
    pub target_offset: u64,
}

/// Deterministic report returned by [`AtomicFsSlotTable::recover_slot_dir`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SlotDirRecoveryReport {
    pub orphan_tmps_removed: usize,
    pub valid_committed_slots: Vec<CommittedSlotRecord>,
    pub torn_slot_files: Vec<PathBuf>,
}

impl From<ReadRegularFileError> for ValidateSlotError {
    fn from(err: ReadRegularFileError) -> Self {
        match err {
            ReadRegularFileError::SymlinkAttack(msg) => Self::SymlinkAttack(msg),
            ReadRegularFileError::Other => Self::Torn,
        }
    }
}

fn validate_committed_slot_file(
    out_dir: &Path,
    expected_abi_hex: &str,
    receipt_path: &Path,
) -> Result<CommittedSlotRecord, ValidateSlotError> {
    let raw = read_regular_file_nofollow(receipt_path, MAX_SLOT_RECEIPT_BYTES)?;
    reject_duplicate_json_keys(&raw).map_err(|_| ValidateSlotError::Torn)?;
    let wire: SlotReceiptDiskWire =
        serde_json::from_slice(&raw).map_err(|_| ValidateSlotError::Torn)?;
    let SlotReceiptDiskWire {
        schema,
        status,
        spec_id: wire_spec_hex,
        contract_id: wire_contract_hex,
        abi_id: wire_abi_hex,
        artifact_blake3: wire_art_hex,
        artifact_filename,
        bundle_blake3: wire_bundle_hex,
        isa_required,
        execution_model,
        checker_digest: wire_checker_hex,
        capability_blake3: wire_cap_hex,
        step_bound,
        step_bound_unit,
        step_bound_expr_json,
        step_bound_blake3: wire_step_b3_hex,
        stack_bytes,
        stack_bound_blake3: wire_stack_b3_hex,
        artifact_len,
        target_offset,
        entry_precondition,
        callee_bytes_blake3: wire_callee_bytes_hex,
        exec_fn,
        peak_stack_fn,
        transitive_deps: wire_transitive_deps,
        layout_has_fragment_binding,
        layout_binding_blake3: wire_layout_hex,
        slot_receipt_blake3: wire_rcpt_hex,
        checker_summary,
    } = wire;

    if schema != SLOT_RECEIPT_SCHEMA_V2 {
        return Err(ValidateSlotError::Torn);
    }
    if status != "admitted_live_replayed" {
        return Err(ValidateSlotError::Torn);
    }
    if checker_summary.is_empty()
        || execution_model.is_empty()
        || execution_model == "noble_region_machine"
        || step_bound == u64::MAX
        || stack_bytes == 0
        || stack_bytes == u64::MAX
        || step_bound_unit.is_empty()
        || step_bound_expr_json.is_empty()
        || exec_fn.is_empty()
        || peak_stack_fn.is_empty()
    {
        return Err(ValidateSlotError::Torn);
    }
    if wire_abi_hex != expected_abi_hex {
        return Err(ValidateSlotError::Torn);
    }

    let spec_id = SpecId::parse_hex(&wire_spec_hex).map_err(|_| ValidateSlotError::Torn)?;
    let contract_id =
        ContractId::parse_hex(&wire_contract_hex).map_err(|_| ValidateSlotError::Torn)?;
    let abi_id = AbiId::parse_hex(&wire_abi_hex).map_err(|_| ValidateSlotError::Torn)?;
    let artifact_blake3 =
        Blake3Hex32::parse_hex(&wire_art_hex).map_err(|_| ValidateSlotError::Torn)?;
    let bundle_blake3 =
        BundleHash::parse_hex(&wire_bundle_hex).map_err(|_| ValidateSlotError::Torn)?;
    let checker_digest =
        Blake3Hex32::parse_hex(&wire_checker_hex).map_err(|_| ValidateSlotError::Torn)?;
    let capability_blake3 =
        Blake3Hex32::parse_hex(&wire_cap_hex).map_err(|_| ValidateSlotError::Torn)?;
    let step_bound_blake3 =
        Blake3Hex32::parse_hex(&wire_step_b3_hex).map_err(|_| ValidateSlotError::Torn)?;
    let stack_bound_blake3 =
        Blake3Hex32::parse_hex(&wire_stack_b3_hex).map_err(|_| ValidateSlotError::Torn)?;
    let callee_bytes_blake3 =
        Blake3Hex32::parse_hex(&wire_callee_bytes_hex).map_err(|_| ValidateSlotError::Torn)?;
    let layout_binding_blake3 =
        Blake3Hex32::parse_hex(&wire_layout_hex).map_err(|_| ValidateSlotError::Torn)?;
    let slot_receipt_blake3 =
        Blake3Hex32::parse_hex(&wire_rcpt_hex).map_err(|_| ValidateSlotError::Torn)?;

    let mut parsed_deps = Vec::with_capacity(wire_transitive_deps.len());
    for dep in wire_transitive_deps {
        let TransitiveDepDiskWire {
            contract_id: dep_cid_hex,
            abi_id: dep_abi_hex,
            isa_required: dep_isa,
            execution_model_blake3: dep_model_hex,
            exec_fn: dep_exec,
            peak_stack_bytes: dep_stack,
            contract_compatible: dep_ok,
        } = dep;
        if dep_exec.is_empty() || dep_stack == 0 || dep_stack == u64::MAX {
            return Err(ValidateSlotError::Torn);
        }
        parsed_deps.push(ParsedTransitiveDep {
            contract_id: ContractId::parse_hex(&dep_cid_hex).map_err(|_| ValidateSlotError::Torn)?,
            abi_id: AbiId::parse_hex(&dep_abi_hex).map_err(|_| ValidateSlotError::Torn)?,
            isa_required: dep_isa,
            execution_model_blake3: Blake3Hex32::parse_hex(&dep_model_hex)
                .map_err(|_| ValidateSlotError::Torn)?,
            exec_fn: dep_exec,
            peak_stack_bytes: dep_stack,
            contract_compatible: dep_ok,
        });
    }

    let expected_filename = format!("{}.{}.artifact.bin", abi_id.to_hex(), artifact_blake3.to_hex());
    if artifact_filename != expected_filename {
        return Err(ValidateSlotError::Torn);
    }
    if artifact_len == 0 || artifact_len > MAX_ARTIFACT_BYTES {
        return Err(ValidateSlotError::Torn);
    }

    let artifact_path = out_dir.join(&expected_filename);
    let art_bytes = read_regular_file_nofollow(&artifact_path, MAX_ARTIFACT_BYTES)?;
    if art_bytes.len() != artifact_len {
        return Err(ValidateSlotError::Torn);
    }
    let actual_blake3 = Blake3Hex32::of_bytes(&art_bytes);
    if actual_blake3 != artifact_blake3 {
        return Err(ValidateSlotError::Torn);
    }

    // Recompute layout_binding_blake3 & slot_receipt_blake3 directly from the verified
    // on-disk artifact bytes and slot fields; reject any tampered receipt fail-closed.
    let actual_len_u64 = u64::try_from(art_bytes.len()).map_err(|_| ValidateSlotError::Torn)?;
    let recomputed_no_frag_layout = recompute_no_frag_layout_binding_blake3(
        &LayoutBindingDigestInput {
            abi_id: &abi_id,
            contract_id: &contract_id,
            artifact_blake3: &actual_blake3,
            artifact_len: actual_len_u64,
            target_offset,
            capability_blake3: &capability_blake3,
            entry_precondition: &entry_precondition,
            callee_bytes_blake3: &callee_bytes_blake3,
            exec_fn: &exec_fn,
            peak_stack_fn: &peak_stack_fn,
            peak_stack_bytes: stack_bytes,
            transitive_deps: &parsed_deps,
        },
    );
    if layout_has_fragment_binding {
        if recomputed_no_frag_layout == layout_binding_blake3 {
            return Err(ValidateSlotError::Torn);
        }
    } else if recomputed_no_frag_layout != layout_binding_blake3 {
        return Err(ValidateSlotError::Torn);
    }

    let recomputed_slot_receipt = recompute_slot_receipt_blake3(&SlotReceiptDigestInput {
        spec_id: &spec_id,
        contract_id: &contract_id,
        abi_id: &abi_id,
        artifact_blake3: &actual_blake3,
        artifact_len: actual_len_u64,
        target_offset,
        capability_blake3: &capability_blake3,
        layout_binding_blake3: &layout_binding_blake3,
        step_bound_blake3: &step_bound_blake3,
        stack_bound_blake3: &stack_bound_blake3,
    });
    if recomputed_slot_receipt != slot_receipt_blake3 {
        return Err(ValidateSlotError::Torn);
    }

    Ok(CommittedSlotRecord {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        bundle_blake3,
        isa_required,
        execution_model,
        checker_digest,
        capability_blake3,
        layout_binding_blake3,
        slot_receipt_blake3,
        artifact_path,
        receipt_path: receipt_path.to_path_buf(),
        step_bound,
        stack_bytes,
        artifact_len,
        target_offset,
    })
}

impl AtomicFsSlotTable {
    pub fn new(out_dir: PathBuf) -> Result<Self, CoreError> {
        Self::with_policy(
            out_dir,
            SlotSelectionPolicy::with_stack_limit(1024 * 1024),
            LinkedLayoutSpec::default_for_offline_slot(),
        )
    }

    pub fn with_policy(
        out_dir: PathBuf,
        policy: SlotSelectionPolicy,
        layout: LinkedLayoutSpec,
    ) -> Result<Self, CoreError> {
        let resolved = resolve_out_dir_path(&out_dir)?;
        reject_symlink_in_path(&resolved, true)?;
        fs::create_dir_all(&resolved).map_err(|e| {
            CoreError::Transport(format!("create out_dir `{}`: {e}", resolved.display()))
        })?;
        verify_existing_dir_no_symlinks(&resolved)?;
        Ok(Self {
            out_dir: resolved,
            inner: InMemorySlotTable::with_policy(policy, layout),
            last_io_error: None,
        })
    }

    pub fn policy(&self) -> &SlotSelectionPolicy {
        self.inner.policy()
    }

    pub fn set_policy(&mut self, policy: SlotSelectionPolicy) {
        self.inner.set_policy(policy);
    }

    pub fn set_layout(&mut self, layout: LinkedLayoutSpec) {
        self.inner.set_layout(layout);
    }

    /// Sweep orphan `.tmp.*` staging artifacts left by interrupted writes and
    /// cryptographically verify every committed `<abi_id>.slot.json` against its
    /// content-addressed `<abi_id>.<artifact_blake3>.artifact.bin` via `O_NOFOLLOW`.
    pub fn recover_slot_dir(&self) -> Result<SlotDirRecoveryReport, CoreError> {
        verify_existing_dir_no_symlinks(&self.out_dir)?;
        let mut entries: Vec<(String, PathBuf)> = Vec::new();
        let read_dir = fs::read_dir(&self.out_dir).map_err(|e| {
            CoreError::Transport(format!("read_dir `{}`: {e}", self.out_dir.display()))
        })?;
        for entry_res in read_dir {
            if entries.len() >= MAX_SLOT_DIR_ENTRIES {
                return Err(CoreError::Transport(format!(
                    "slot dir `{}` exceeds MAX_SLOT_DIR_ENTRIES ({MAX_SLOT_DIR_ENTRIES})",
                    self.out_dir.display()
                )));
            }
            let entry = entry_res.map_err(|e| {
                CoreError::Transport(format!("read_dir entry in `{}`: {e}", self.out_dir.display()))
            })?;
            let name = entry.file_name().to_string_lossy().into_owned();
            entries.push((name, entry.path()));
        }
        entries.sort_by(|a, b| a.0.cmp(&b.0));

        let mut orphan_tmps_removed = 0usize;
        let mut valid_committed_slots = Vec::new();
        let mut torn_slot_files = Vec::new();

        for (name, path) in entries {
            let meta = fs::symlink_metadata(&path).map_err(|e| {
                CoreError::Transport(format!("lstat `{}` during recovery: {e}", path.display()))
            })?;
            if meta.file_type().is_symlink() {
                return Err(CoreError::Transport(format!(
                    "symlink `{}` found in slot directory during recovery (rejected fail-closed)",
                    path.display()
                )));
            }

            if name.starts_with('.') && name.contains(".tmp.") && meta.is_file() {
                if let Some(pid) = parse_tmp_pid(&name) {
                    if is_pid_alive(pid) {
                        continue;
                    }
                }
                fs::remove_file(&path).map_err(|e| {
                    CoreError::Transport(format!(
                        "remove orphan temp file `{}`: {e}",
                        path.display()
                    ))
                })?;
                orphan_tmps_removed = orphan_tmps_removed.saturating_add(1);
                continue;
            }

            if !name.starts_with('.') {
                if let Some(abi_hex) = name.strip_suffix(".slot.json") {
                    match validate_committed_slot_file(&self.out_dir, abi_hex, &path) {
                        Ok(record) => {
                            if valid_committed_slots.len() < MAX_SLOT_DIR_ENTRIES {
                                valid_committed_slots.push(record);
                            }
                        }
                        Err(ValidateSlotError::SymlinkAttack(msg)) => {
                            return Err(CoreError::Transport(msg));
                        }
                        Err(ValidateSlotError::Torn) => {
                            if torn_slot_files.len() < MAX_SLOT_DIR_ENTRIES {
                                torn_slot_files.push(path);
                            }
                        }
                    }
                }
            }
        }

        Ok(SlotDirRecoveryReport {
            orphan_tmps_removed,
            valid_committed_slots,
            torn_slot_files,
        })
    }

    pub fn out_dir(&self) -> &Path {
        &self.out_dir
    }

    pub fn content_addressed_artifact_path(
        &self,
        abi_id: &AbiId,
        artifact_blake3: &Blake3Hex32,
    ) -> PathBuf {
        self.out_dir.join(format!(
            "{}.{}.artifact.bin",
            abi_id.to_hex(),
            artifact_blake3.to_hex()
        ))
    }

    pub fn artifact_path(&self, abi_id: &AbiId) -> PathBuf {
        match self.inner.current_slot(abi_id) {
            Some(slot) => self.content_addressed_artifact_path(abi_id, slot.artifact_blake3()),
            None => self.out_dir.join(format!("{}.artifact.bin", abi_id.to_hex())),
        }
    }

    pub fn receipt_path(&self, abi_id: &AbiId) -> PathBuf {
        self.out_dir.join(format!("{}.slot.json", abi_id.to_hex()))
    }

    pub fn last_io_error(&self) -> Option<&str> {
        self.last_io_error.as_deref()
    }

    fn persist_slot_atomically(
        &self,
        slot: &VerifiedImplSlot,
        installed_receipt: &InstalledSlotReceipt,
    ) -> Result<(), String> {
        let seq = ATOMIC_WRITE_SEQ.fetch_add(1, Ordering::Relaxed);
        let is_active_artifact = self
            .inner
            .current_slot(slot.abi_id())
            .is_some_and(|cur| cur.artifact_blake3() == slot.artifact_blake3());
        persist_verified_slot_to_dir_with_seq(
            &self.out_dir,
            slot,
            installed_receipt,
            is_active_artifact,
            seq,
        )
    }
}

/// Atomically persist `<out_dir>/<abi_id>.<artifact_blake3>.artifact.bin` and commit
/// `<out_dir>/<abi_id>.slot.json` via `create_new(true)` + `O_NOFOLLOW` temp files.
pub(crate) fn persist_verified_slot_to_dir(
    out_dir: &Path,
    slot: &VerifiedImplSlot,
    installed_receipt: &InstalledSlotReceipt,
    is_active_artifact: bool,
) -> Result<(), String> {
    let seq = ATOMIC_WRITE_SEQ.fetch_add(1, Ordering::Relaxed);
    persist_verified_slot_to_dir_with_seq(out_dir, slot, installed_receipt, is_active_artifact, seq)
}

fn persist_verified_slot_to_dir_with_seq(
    out_dir: &Path,
    slot: &VerifiedImplSlot,
    installed_receipt: &InstalledSlotReceipt,
    is_active_artifact: bool,
    seq: u64,
) -> Result<(), String> {
    verify_existing_dir_no_symlinks(out_dir).map_err(|e| e.to_string())?;
    let pid = std::process::id();
    let abi_hex = slot.abi_id().to_hex();
    let art_hex = slot.artifact_blake3().to_hex();
    let artifact_filename = format!("{abi_hex}.{art_hex}.artifact.bin");
    let artifact_dest = out_dir.join(&artifact_filename);

    let artifact_existed_before = match fs::symlink_metadata(&artifact_dest) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "content-addressed artifact destination `{}` is a symlink (rejected fail-closed)",
                    artifact_dest.display()
                ));
            }
            true
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
        Err(e) => {
            return Err(format!(
                "stat artifact destination `{}`: {e}",
                artifact_dest.display()
            ));
        }
    };

    // Step 1: Persist immutable content-addressed artifact first via create_new + O_NOFOLLOW.
    let artifact_tmp = out_dir.join(format!(".{abi_hex}.{art_hex}.artifact.bin.tmp.{pid}.{seq}"));
    atomic_write_via_nofollow_temp(&artifact_tmp, &artifact_dest, slot.artifact_bytes())?;

    // Step 2: Re-verify out_dir and atomically commit `<abi_id>.slot.json` as sole commit point.
    let commit_res = (|| -> Result<(), String> {
        verify_existing_dir_no_symlinks(out_dir).map_err(|e| e.to_string())?;
        let cb = slot.callee_binding();
        let parsed_deps: Vec<ParsedTransitiveDep> = cb
            .transitive_deps()
            .iter()
            .map(|dep| ParsedTransitiveDep {
                contract_id: dep.contract_id.clone(),
                abi_id: dep.abi_id.clone(),
                isa_required: dep.isa_required,
                execution_model_blake3: Blake3Hex32::from_bytes(dep.execution_model.digest_blake3()),
                exec_fn: dep.exec_fn.clone(),
                peak_stack_bytes: dep.peak_stack_bytes,
                contract_compatible: dep.contract_compatible,
            })
            .collect();
        let wire_deps: Vec<TransitiveDepDiskWire> = parsed_deps
            .iter()
            .map(|dep| TransitiveDepDiskWire {
                contract_id: dep.contract_id.to_hex(),
                abi_id: dep.abi_id.to_hex(),
                isa_required: dep.isa_required,
                execution_model_blake3: dep.execution_model_blake3.to_hex(),
                exec_fn: dep.exec_fn.clone(),
                peak_stack_bytes: dep.peak_stack_bytes,
                contract_compatible: dep.contract_compatible,
            })
            .collect();
        let no_frag_layout = recompute_no_frag_layout_binding_blake3(&LayoutBindingDigestInput {
            abi_id: slot.abi_id(),
            contract_id: slot.contract_id(),
            artifact_blake3: slot.artifact_blake3(),
            artifact_len: slot.artifact_bytes().len() as u64,
            target_offset: installed_receipt.target_offset(),
            capability_blake3: installed_receipt.capability_blake3(),
            entry_precondition: cb.entry_precondition(),
            callee_bytes_blake3: cb.callee_bytes_blake3(),
            exec_fn: cb.exec_fn(),
            peak_stack_fn: cb.peak_stack_fn().fn_name(),
            peak_stack_bytes: cb.peak_stack_fn().peak_stack_bytes(),
            transitive_deps: &parsed_deps,
        });
        let layout_has_fragment_binding =
            no_frag_layout != *installed_receipt.layout_binding_blake3();
        let step_bound_blake3 =
            Blake3Hex32::from_bytes(slot.proven_step_bound().digest_blake3()).to_hex();
        let stack_bound_blake3 =
            Blake3Hex32::from_bytes(slot.proven_stack_bound().digest_blake3()).to_hex();
        let receipt_json = serde_json::json!({
            "schema": SLOT_RECEIPT_SCHEMA_V2,
            "status": "admitted_live_replayed",
            "spec_id": slot.spec_id().to_hex(),
            "contract_id": slot.contract_id().to_hex(),
            "abi_id": abi_hex,
            "artifact_blake3": art_hex,
            "artifact_filename": artifact_filename,
            "bundle_blake3": slot.bundle_blake3().to_hex(),
            "isa_required": slot.isa_required(),
            "execution_model": slot.execution_model().label(),
            "checker_digest": slot.checker_digest().to_hex(),
            "capability_blake3": installed_receipt.capability_blake3().to_hex(),
            "step_bound": slot.proven_step_bound_at_min(),
            "step_bound_unit": slot.proven_step_bound().unit().as_str(),
            "step_bound_expr_json": slot.proven_step_bound().expr().to_canonical_json(),
            "step_bound_blake3": step_bound_blake3,
            "stack_bytes": slot.proven_stack_bytes(),
            "stack_bound_blake3": stack_bound_blake3,
            "artifact_len": slot.artifact_bytes().len(),
            "target_offset": installed_receipt.target_offset(),
            "entry_precondition": cb.entry_precondition(),
            "callee_bytes_blake3": cb.callee_bytes_blake3().to_hex(),
            "exec_fn": cb.exec_fn(),
            "peak_stack_fn": cb.peak_stack_fn().fn_name(),
            "transitive_deps": wire_deps,
            "layout_has_fragment_binding": layout_has_fragment_binding,
            "layout_binding_blake3": installed_receipt.layout_binding_blake3().to_hex(),
            "slot_receipt_blake3": installed_receipt.slot_receipt_blake3().to_hex(),
            "checker_summary": slot.checker_summary(),
        });
        let receipt_bytes = serde_json::to_vec_pretty(&receipt_json)
            .map_err(|e| format!("serialize slot receipt: {e}"))?;

        let receipt_dest = out_dir.join(format!("{abi_hex}.slot.json"));
        match fs::symlink_metadata(&receipt_dest) {
            Ok(meta) if meta.file_type().is_symlink() => {
                return Err(format!(
                    "slot receipt destination `{}` is a symlink (rejected fail-closed)",
                    receipt_dest.display()
                ));
            }
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(format!(
                    "stat slot receipt destination `{}`: {e}",
                    receipt_dest.display()
                ));
            }
        }
        let receipt_tmp = out_dir.join(format!(".{abi_hex}.slot.json.tmp.{pid}.{seq}"));
        atomic_write_via_nofollow_temp(&receipt_tmp, &receipt_dest, &receipt_bytes)
    })();

    if let Err(err) = commit_res {
        if !is_active_artifact && !artifact_existed_before {
            if let Err(cleanup_err) = fs::remove_file(&artifact_dest) {
                return Err(format!(
                    "{err} (artifact rollback also failed: {cleanup_err})"
                ));
            }
        }
        return Err(err);
    }

    Ok(())
}

impl SlotTablePort for AtomicFsSlotTable {
    fn current_slot(&self, abi_id: &AbiId) -> Option<VerifiedImplSlot> {
        self.inner.current_slot(abi_id)
    }

    fn current_receipt(&self, abi_id: &AbiId) -> Option<InstalledSlotReceipt> {
        self.inner.current_receipt(abi_id)
    }

    fn install_or_swap(&mut self, slot: VerifiedImplSlot) -> Result<SwapOutcome, CoreError> {
        // Run the EXACT same 3-step selection (Eligibility -> Preference -> Layout Binding)
        // BEFORE touching disk so ineligible or non-improving candidates never rewrite disk state.
        if let Some((_basis, planned_receipt)) = self.inner.plan_install_or_swap(&slot)? {
            if let Err(err) = self.persist_slot_atomically(&slot, &planned_receipt) {
                self.last_io_error = Some(err.clone());
                return Err(CoreError::Transport(err));
            }
        }

        self.inner.install_or_swap(slot)
    }

    fn list_slots(&self) -> Vec<VerifiedImplSlot> {
        self.inner.list_slots()
    }
}

/// Summary of a bounded `watch-sync` execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WatchSyncSummary {
    pub cycles_completed: usize,
    pub total_candidates_seen: usize,
    pub total_installed_or_swapped: usize,
    pub total_retained_current: usize,
    pub total_rejected: usize,
}

/// Run a bounded deterministic watch-sync loop for `max_cycles` passes.
pub fn run_watch_sync_bounded<B, D, V, S>(
    engine: &mut WorldStoreSyncEngine,
    blob_store: &B,
    doc_index: &D,
    verifier: &V,
    slots: &mut S,
    max_cycles: usize,
    interval: Duration,
) -> Result<WatchSyncSummary, CoreError>
where
    B: BlobStorePort,
    D: DocIndexPort,
    V: AdmissionVerifierPort,
    S: SlotTablePort,
{
    let mut summary = WatchSyncSummary {
        cycles_completed: 0,
        total_candidates_seen: 0,
        total_installed_or_swapped: 0,
        total_retained_current: 0,
        total_rejected: 0,
    };

    for cycle in 0..max_cycles {
        let report = engine.sync_once(blob_store, doc_index, verifier, slots)?;
        summary.cycles_completed = summary.cycles_completed.saturating_add(1);
        summary.total_candidates_seen = summary
            .total_candidates_seen
            .saturating_add(report.candidates_seen);
        summary.total_installed_or_swapped = summary
            .total_installed_or_swapped
            .saturating_add(report.installed_or_swapped);
        summary.total_retained_current = summary
            .total_retained_current
            .saturating_add(report.retained_current);
        summary.total_rejected = summary.total_rejected.saturating_add(report.rejected);

        if cycle.saturating_add(1) < max_cycles && !interval.is_zero() {
            std::thread::sleep(interval);
        }
    }

    Ok(summary)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::{
        AdmissionReceipt, CalleeBindingParams, CalleeBindingRecord, CertifiedCheckerMetadata,
        ImplBundle, ImplBundleParams, PeakStackBinding,
    };
    use noble_verify_core::evidence::{
        AdapterSoundnessMeta, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
        EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities, ExecutionModel,
        ProofScope, PropertyStatus, ReleaseProfile, ResearchEvidence, ResourceObserverKind,
        SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef,
    };
    use noble_verify_core::resource_bound::{
        AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceEvidence, ResourceUnit,
    };
    use std::collections::BTreeMap;

    fn mint_test_slot(tag: u8) -> VerifiedImplSlot {
        let spec_id = SpecId::from_digest(Blake3Hex32::from_bytes([tag; 32]));
        let contract_id = ContractId::from_digest(Blake3Hex32::from_bytes([tag.wrapping_add(1); 32]));
        let abi_id = AbiId::from_digest(Blake3Hex32::from_bytes([tag.wrapping_add(2); 32]));
        let artifact_bytes = vec![0x90u8; 32];
        let bundle = ImplBundle::build(ImplBundleParams {
            spec_id,
            contract_id,
            abi_id,
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: 24,
            claimed_stack_bytes: 64,
            artifact_bytes,
            witness_payload: "fs-slot-recovery-test".to_string(),
        })
        .expect("build bundle");
        let checker = *blake3::hash(b"fs-slot-test-checker").as_bytes();
        let policy = ConsumerAdmissionPolicy::strict(checker).expect("policy");
        let dom = InputDomain::new("unit", BTreeMap::new()).expect("dom");
        let step_b = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            dom.clone(),
            BoundExpr::Const(bundle.claimed_step_bound()),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::InclusiveNativeInsnCount,
            "FsSlotTest.step",
        )
        .expect("step");
        let stack_b = ProvenBound::new(
            ResourceUnit::StackBytes,
            dom,
            BoundExpr::Const(bundle.claimed_stack_bytes()),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::StaticPeakStackBytes,
            "FsSlotTest.stack",
        )
        .expect("stack");
        let thm = |n: &str| {
            TheoremRef::new("FsSlotTest", n, *blake3::hash(n.as_bytes()).as_bytes()).expect("thm")
        };
        let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
        let auth = policy
            .mint_verified_authority(*blake3::hash(bundle.artifact_bytes()).as_bytes())
            .expect("auth");
        let ev = ResearchEvidence::new(
            EvidenceIdentities {
                kernel_name: "fs_slot_test".to_string(),
                artifact_blake3: *bundle.artifact_blake3().as_bytes(),
                source_ssa_blake3: *blake3::hash(b"fs_slot_ssa").as_bytes(),
                spec_id: Some(spec_bytes),
                checker_digest: checker,
                statement_authority: auth,
            },
            ExecutionModel::X86_64StoreWorld,
            ProofScope::UnboundedSymbolic,
            AdapterSoundnessMeta {
                stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
                entry_precondition: EntryPreconditionWitness::Inhabited(thm("entry")),
                resource_observer: ResourceObserverKind::ConcreteComputable,
            },
            EstablishedProperties {
                return_value: PropertyStatus::Established(thm("ret")),
                final_memory: CallerVisibleMemoryObligations {
                    output_bytes_match_source: PropertyStatus::Established(thm("out")),
                    preservation_outside_write_footprint: PropertyStatus::Established(thm("pres")),
                    private_frame_extent: PropertyStatus::Established(thm("frame")),
                    stack_safety: PropertyStatus::Established(thm("ss")),
                    return_slot_integrity: PropertyStatus::Established(thm("rs")),
                    region_frame_disjointness: PropertyStatus::Established(thm("rd")),
                    stack_bound: PropertyStatus::Established(stack_b.clone()),
                },
                spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                    spec_id: spec_bytes,
                    behavioral_spec_ref: thm("spec"),
                }),
                termination: PropertyStatus::Established(thm("term")),
                execution_bound: ResourceEvidence::proven(step_b),
                access_safety: PropertyStatus::Established(thm("acc")),
                abi_restoration: PropertyStatus::Established(thm("abi")),
                leakage: None,
            },
        )
        .expect("evidence");
        let cap = policy
            .authorize(&ev, ReleaseProfile::CallableCallee)
            .expect("cap");
        let callee_binding = CalleeBindingRecord::new(CalleeBindingParams {
            entry_precondition: "SWEntryPreSat".to_string(),
            target_offset: 0,
            callee_bytes_blake3: bundle.artifact_blake3().clone(),
            contract_id: bundle.contract_id().clone(),
            exec_fn: "ExecStoreWorldLinked".to_string(),
            peak_stack_fn: PeakStackBinding::new("slot_peak_stack", 64).expect("peak"),
            transitive_deps: Vec::new(),
        })
        .expect("callee_binding");
        let receipt = AdmissionReceipt::from_capability(
            &cap,
            CertifiedCheckerMetadata {
                spec_id: bundle.spec_id().clone(),
                contract_id: bundle.contract_id().clone(),
                abi_id: bundle.abi_id().clone(),
                bundle_blake3: bundle.bundle_blake3().clone(),
                required_isa: bundle.isa_required(),
                proven_stack_bound: stack_b,
                callee_binding,
                checker_summary: "fs-slot-unit-ok".to_string(),
            },
        )
        .expect("receipt");
        VerifiedImplSlot::admit(bundle, receipt, None).expect("admit slot")
    }

    #[test]
    fn recover_slot_dir_rejects_tampered_layout_and_slot_receipt_digests() {
        let dir = std::env::temp_dir().join(format!(
            "noble-fs-slot-tamper-recovery-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        let mut table = AtomicFsSlotTable::new(dir.clone()).expect("create table");
        let slot = mint_test_slot(0x41);
        let abi_id = slot.abi_id().clone();
        let _ = table.install_or_swap(slot).expect("install slot");

        // 1. Untampered committed slot recovers cleanly.
        let ok_rec = table.recover_slot_dir().expect("recover clean");
        assert_eq!(ok_rec.valid_committed_slots.len(), 1);
        assert!(ok_rec.torn_slot_files.is_empty());

        let receipt_path = table.receipt_path(&abi_id);
        let orig_bytes = fs::read(&receipt_path).expect("read original receipt");
        let orig_val: serde_json::Value = serde_json::from_slice(&orig_bytes).expect("parse json");

        // 2. Tamper slot_receipt_blake3 -> MUST be rejected as torn.
        let mut tampered_rcpt = orig_val.clone();
        tampered_rcpt["slot_receipt_blake3"] = serde_json::json!("0".repeat(64));
        fs::write(
            &receipt_path,
            serde_json::to_vec_pretty(&tampered_rcpt).expect("encode"),
        )
        .expect("write tampered slot_receipt_blake3");
        let r_bad_rcpt = table.recover_slot_dir().expect("recover bad rcpt");
        assert!(r_bad_rcpt.valid_committed_slots.is_empty());
        assert_eq!(r_bad_rcpt.torn_slot_files.len(), 1);

        // 3. Tamper layout_binding_blake3 -> MUST be rejected as torn.
        let mut tampered_layout = orig_val.clone();
        tampered_layout["layout_binding_blake3"] = serde_json::json!("f".repeat(64));
        fs::write(
            &receipt_path,
            serde_json::to_vec_pretty(&tampered_layout).expect("encode"),
        )
        .expect("write tampered layout_binding_blake3");
        let r_bad_layout = table.recover_slot_dir().expect("recover bad layout");
        assert!(r_bad_layout.valid_committed_slots.is_empty());
        assert_eq!(r_bad_layout.torn_slot_files.len(), 1);

        // 4. Tamper semantic field (target_offset) without touching digests -> MUST be rejected as torn.
        let mut tampered_off = orig_val.clone();
        tampered_off["target_offset"] = serde_json::json!(4096u64);
        fs::write(
            &receipt_path,
            serde_json::to_vec_pretty(&tampered_off).expect("encode"),
        )
        .expect("write tampered target_offset");
        let r_bad_off = table.recover_slot_dir().expect("recover bad offset");
        assert!(r_bad_off.valid_committed_slots.is_empty());
        assert_eq!(r_bad_off.torn_slot_files.len(), 1);

        // 5. Tamper exec_fn -> layout_binding_blake3 recomputation catches it as torn.
        let mut tampered_fn = orig_val;
        tampered_fn["exec_fn"] = serde_json::json!("evil_entry");
        fs::write(
            &receipt_path,
            serde_json::to_vec_pretty(&tampered_fn).expect("encode"),
        )
        .expect("write tampered exec_fn");
        let r_bad_fn = table.recover_slot_dir().expect("recover bad exec_fn");
        assert!(r_bad_fn.valid_committed_slots.is_empty());
        assert_eq!(r_bad_fn.torn_slot_files.len(), 1);

        let _ = fs::remove_dir_all(&dir);
    }
}
