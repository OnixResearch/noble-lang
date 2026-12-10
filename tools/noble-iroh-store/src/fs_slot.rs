#![forbid(unsafe_code)]
//! Atomic filesystem slot table and bounded watch-sync loop for `noble-iroh-store`.
//!
//! Strictly outside Noble's TCB. Only `VerifiedImplSlot` values minted from a
//! live-replayed `AdmissionReceipt` can ever be written to `--out-dir`.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use crate::core::{
    AbiId, AdmissionVerifierPort, BlobStorePort, CoreError, DocIndexPort, InMemorySlotTable,
    SlotTablePort, SwapOutcome, VerifiedImplSlot, WorldStoreSyncEngine,
};

static ATOMIC_WRITE_SEQ: AtomicU64 = AtomicU64::new(1);

/// Atomic filesystem-backed `SlotTablePort`.
///
/// Writes `<out_dir>/<abi_id>.artifact.bin` and `<out_dir>/<abi_id>.slot.json`
/// via temp-file + atomic `rename` ONLY when `InMemorySlotTable` admits an
/// initial install or a strictly improving hot-swap.
#[derive(Debug, Clone)]
pub struct AtomicFsSlotTable {
    out_dir: PathBuf,
    inner: InMemorySlotTable,
    last_io_error: Option<String>,
}

impl AtomicFsSlotTable {
    pub fn new(out_dir: PathBuf) -> Result<Self, CoreError> {
        fs::create_dir_all(&out_dir)
            .map_err(|e| CoreError::Transport(format!("create out_dir `{}`: {e}", out_dir.display())))?;
        Ok(Self {
            out_dir,
            inner: InMemorySlotTable::new(),
            last_io_error: None,
        })
    }

    pub fn out_dir(&self) -> &Path {
        &self.out_dir
    }

    pub fn artifact_path(&self, abi_id: &AbiId) -> PathBuf {
        self.out_dir.join(format!("{}.artifact.bin", abi_id.to_hex()))
    }

    pub fn receipt_path(&self, abi_id: &AbiId) -> PathBuf {
        self.out_dir.join(format!("{}.slot.json", abi_id.to_hex()))
    }

    pub fn last_io_error(&self) -> Option<&str> {
        self.last_io_error.as_deref()
    }

    fn persist_slot_atomically(&self, slot: &VerifiedImplSlot) -> Result<(), String> {
        let seq = ATOMIC_WRITE_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let abi_hex = slot.abi_id().to_hex();

        let artifact_dest = self.artifact_path(slot.abi_id());
        let artifact_tmp = self
            .out_dir
            .join(format!(".{abi_hex}.artifact.bin.tmp.{pid}.{seq}"));
        fs::write(&artifact_tmp, slot.artifact_bytes())
            .map_err(|e| format!("write temp artifact `{}`: {e}", artifact_tmp.display()))?;
        fs::rename(&artifact_tmp, &artifact_dest)
            .map_err(|e| format!("atomic rename artifact `{}`: {e}", artifact_dest.display()))?;

        let receipt_json = serde_json::json!({
            "schema": "noble-iroh-slot-receipt/v1",
            "status": "admitted_live_replayed",
            "abi_id": abi_hex,
            "artifact_blake3": slot.artifact_blake3().to_hex(),
            "bundle_blake3": slot.bundle_blake3().to_hex(),
            "step_bound": slot.rank().proven_step_bound(),
            "stack_bytes": slot.rank().proven_stack_bytes(),
            "artifact_len": slot.artifact_bytes().len(),
            "checker_summary": slot.checker_summary(),
        });
        let receipt_bytes = serde_json::to_vec_pretty(&receipt_json)
            .map_err(|e| format!("serialize slot receipt: {e}"))?;

        let receipt_dest = self.receipt_path(slot.abi_id());
        let receipt_tmp = self
            .out_dir
            .join(format!(".{abi_hex}.slot.json.tmp.{pid}.{seq}"));
        fs::write(&receipt_tmp, &receipt_bytes)
            .map_err(|e| format!("write temp receipt `{}`: {e}", receipt_tmp.display()))?;
        fs::rename(&receipt_tmp, &receipt_dest)
            .map_err(|e| format!("atomic rename receipt `{}`: {e}", receipt_dest.display()))?;

        Ok(())
    }
}

impl SlotTablePort for AtomicFsSlotTable {
    fn current_slot(&self, abi_id: &AbiId) -> Option<VerifiedImplSlot> {
        self.inner.current_slot(abi_id)
    }

    fn install_or_swap(&mut self, slot: VerifiedImplSlot) -> SwapOutcome {
        let should_persist = match self.inner.current_slot(slot.abi_id()) {
            None => true,
            Some(current) => slot.rank().strictly_better_than(current.rank()),
        };

        if should_persist {
            if let Err(err) = self.persist_slot_atomically(&slot) {
                self.last_io_error = Some(err);
                if let Some(current) = self.inner.current_slot(slot.abi_id()) {
                    return SwapOutcome::RetainedCurrent {
                        abi_id: slot.abi_id().clone(),
                        current_artifact: current.artifact_blake3().clone(),
                        candidate_artifact: slot.artifact_blake3().clone(),
                    };
                }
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
///
/// Between cycles, sleeps `interval` (if `interval > Duration::ZERO` and more
/// cycles remain). Returns aggregate counts across all completed cycles.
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
        summary.cycles_completed += 1;
        summary.total_candidates_seen += report.candidates_seen;
        summary.total_installed_or_swapped += report.installed_or_swapped;
        summary.total_retained_current += report.retained_current;
        summary.total_rejected += report.rejected;

        if cycle + 1 < max_cycles && !interval.is_zero() {
            std::thread::sleep(interval);
        }
    }

    Ok(summary)
}
