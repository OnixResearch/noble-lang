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

fn reject_symlink_in_path(path: &Path) -> Result<(), CoreError> {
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
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => break,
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

impl AtomicFsSlotTable {
    pub fn new(out_dir: PathBuf) -> Result<Self, CoreError> {
        reject_symlink_in_path(&out_dir)?;
        fs::create_dir_all(&out_dir)
            .map_err(|e| CoreError::Transport(format!("create out_dir `{}`: {e}", out_dir.display())))?;
        let meta = fs::symlink_metadata(&out_dir)
            .map_err(|e| CoreError::Transport(format!("stat out_dir `{}`: {e}", out_dir.display())))?;
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(CoreError::Transport(format!(
                "out_dir `{}` must be a non-symlink directory",
                out_dir.display()
            )));
        }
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

    fn install_or_swap(&mut self, slot: VerifiedImplSlot) -> Result<SwapOutcome, CoreError> {
        let should_persist = match self.inner.current_slot(slot.abi_id()) {
            None => true,
            Some(current) => slot.rank().strictly_better_than(current.rank()),
        };

        if should_persist {
            if let Err(err) = self.persist_slot_atomically(&slot) {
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::{
        AdmissionReceipt, AdmissionVerdict, AuthorId, Blake3Hex32, BundleHash, CandidateOutcome,
        ContractId, DocIndexEntry, DocKey, ImplBundle, ImplBundleParams, IsaTarget, SpecId,
        SyncRejectionReason,
    };
    use std::time::{SystemTime, UNIX_EPOCH};

    fn unique_temp_dir(prefix: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock")
            .as_nanos();
        std::env::temp_dir().join(format!(
            "noble-iroh-fs-slot-{prefix}-{}-{nanos}",
            std::process::id()
        ))
    }

    struct SingleBlobStore {
        hash: BundleHash,
        bytes: Vec<u8>,
    }

    impl BlobStorePort for SingleBlobStore {
        fn put_blob(&self, bytes: &[u8]) -> Result<BundleHash, CoreError> {
            Ok(BundleHash::of_bytes(bytes))
        }
        fn get_blob(&self, hash: &BundleHash, _max_bytes: usize) -> Result<Vec<u8>, CoreError> {
            if *hash == self.hash {
                Ok(self.bytes.clone())
            } else {
                Err(CoreError::Transport("not found".to_string()))
            }
        }
    }

    struct SingleDocIndex {
        entry: DocIndexEntry,
    }

    impl DocIndexPort for SingleDocIndex {
        fn publish_entry(&self, _entry: DocIndexEntry) -> Result<(), CoreError> {
            Ok(())
        }
        fn list_impls_for_abi(
            &self,
            _abi_id: &AbiId,
            _limit: usize,
        ) -> Result<Vec<DocIndexEntry>, CoreError> {
            Ok(vec![self.entry.clone()])
        }
    }

    struct AlwaysAcceptVerifier;

    impl AdmissionVerifierPort for AlwaysAcceptVerifier {
        fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
            AdmissionVerdict::Verified(AdmissionReceipt::from_live_verified_verdict(
                bundle.abi_id().clone(),
                bundle.artifact_blake3().clone(),
                bundle.bundle_blake3().clone(),
                bundle.claimed_step_bound(),
                bundle.claimed_stack_bytes(),
                "test-checker".to_string(),
            ))
        }
    }

    #[test]
    fn fs_slot_persistence_failure_leaves_current_slot_none_no_split_brain() {
        let out_dir = unique_temp_dir("persist-fail");
        let mut table = AtomicFsSlotTable::new(out_dir.clone()).expect("create slot table");
        // Remove out_dir so persist_slot_atomically fails on initial install.
        fs::remove_dir_all(&out_dir).expect("remove out_dir");

        let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"fs-slot-spec"));
        let contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"fs-slot-contract"));
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"fs-slot-abi"));
        let bundle = ImplBundle::build(ImplBundleParams {
            spec_id,
            contract_id,
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: 42,
            claimed_stack_bytes: 128,
            artifact_bytes: vec![0x90, 0xc3],
            witness_payload: "test-witness".to_string(),
        })
        .expect("build bundle");
        let wire = bundle.to_wire_bytes().expect("wire bytes");
        let blob_hash = BundleHash::of_bytes(&wire);
        let blobs = SingleBlobStore {
            hash: blob_hash.clone(),
            bytes: wire.clone(),
        };
        let index = SingleDocIndex {
            entry: DocIndexEntry {
                key: DocKey::Impl {
                    abi_id: abi_id.clone(),
                    artifact_blake3: bundle.artifact_blake3().clone(),
                },
                author: AuthorId::parse("peer-test").expect("author"),
                blob_hash,
                claimed_len: wire.len() as u64,
            },
        };
        let mut engine = WorldStoreSyncEngine::new();
        engine.subscribe(abi_id.clone());

        let report = engine
            .sync_once(&blobs, &index, &AlwaysAcceptVerifier, &mut table)
            .expect("sync_once completes with rejection");
        assert_eq!(report.installed_or_swapped, 0);
        assert_eq!(report.rejected, 1);
        assert!(matches!(
            report.outcomes.as_slice(),
            [CandidateOutcome::Rejected {
                reason: SyncRejectionReason::SlotPersistenceFailed(_),
                ..
            }]
        ));
        assert!(
            table.current_slot(&abi_id).is_none(),
            "in-memory slot table must remain empty on disk persistence failure (no split-brain)"
        );
        assert!(table.list_slots().is_empty());
        assert!(table.last_io_error().is_some());
    }

    #[cfg(unix)]
    #[test]
    fn fs_slot_rejects_symlink_out_dir_and_ancestor() {
        use std::os::unix::fs::symlink;

        let base = unique_temp_dir("symlink");
        let real_dir = base.join("real");
        let link_dir = base.join("link");
        fs::create_dir_all(&real_dir).expect("create real dir");
        symlink(&real_dir, &link_dir).expect("create symlink");

        let err_direct = AtomicFsSlotTable::new(link_dir.clone())
            .expect_err("direct symlink out_dir must be rejected");
        assert!(
            err_direct.to_string().contains("symlink"),
            "expected symlink error, got: {err_direct}"
        );

        let err_nested = AtomicFsSlotTable::new(link_dir.join("nested_child"))
            .expect_err("symlink ancestor in out_dir must be rejected");
        assert!(
            err_nested.to_string().contains("symlink"),
            "expected symlink error, got: {err_nested}"
        );

        let _ = fs::remove_dir_all(&base);
    }
}
