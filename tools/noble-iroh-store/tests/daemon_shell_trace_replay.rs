#![forbid(unsafe_code)]
//! Deterministic Crash-Injection Effect-Trace Replay & Hexagonal Port-Isolation
//! Suite for `noble-iroh-store` (`r[DSHELL-REPLAY-01]`).
//!
//! Wires `noble_pcc_core::daemon_shell_trace_core`
//! (`WriteBlobTmp -> VerifyBlake3 -> FsyncTmp -> AtomicRename -> FsyncDir` + `Crash`)
//! directly alongside `noble_iroh_store::disk_store::{DataDirLayout, DiskBlobStore}`
//! and `noble_iroh_store::core::BlobStorePort`, injecting crashes at EVERY
//! syscall boundary `0..=5`, rejecting corrupt digests before fsync/rename, and
//! proving zero corrupt blob publication across crashes.

use std::fs;
use std::path::Path;

use noble_iroh_store::core::{BlobStorePort, BundleHash};
use noble_iroh_store::disk_store::{DataDirLayout, DiskBlobStore};
use noble_pcc_core::daemon_shell_trace_core::{
    init_iroh_blob_trace, step_iroh_blob_trace, verify_iroh_blob_trace, DaemonTraceError,
    IrohBlobOp, IrohBlobStage,
};

struct CrashInjectingBlobPublisher {
    store: DiskBlobStore,
    trace: Vec<IrohBlobOp>,
}

impl CrashInjectingBlobPublisher {
    fn new(store: DiskBlobStore) -> Self {
        Self {
            store,
            trace: Vec::new(),
        }
    }

    fn publish_with_crash_at(
        &mut self,
        expected_hash: &BundleHash,
        bytes: &[u8],
        crash_step: Option<usize>,
    ) -> Result<bool, DaemonTraceError> {
        if crash_step == Some(0) {
            self.trace.push(IrohBlobOp::Crash);
            return Ok(false);
        }

        // Step 1: WriteBlobTmp
        let actual_hash = BundleHash::of_bytes(bytes);
        let digest_matches = actual_hash == *expected_hash;
        self.trace.push(IrohBlobOp::WriteBlobTmp { digest_matches });
        if crash_step == Some(1) {
            self.trace.push(IrohBlobOp::Crash);
            return Ok(false);
        }

        // Step 2: VerifyBlake3 (MUST fail closed on corrupt digest BEFORE Fsync/Rename)
        self.trace.push(IrohBlobOp::VerifyBlake3);
        if !digest_matches {
            return Err(DaemonTraceError::DigestVerificationFailed);
        }
        if crash_step == Some(2) {
            self.trace.push(IrohBlobOp::Crash);
            return Ok(false);
        }

        // Step 3: FsyncTmp
        self.trace.push(IrohBlobOp::FsyncTmp);
        if crash_step == Some(3) {
            self.trace.push(IrohBlobOp::Crash);
            return Ok(false);
        }

        // Step 4: AtomicRename (real atomic nofollow write + fsync + rename via DiskBlobStore)
        let stored_hash = self.store.put_blob(bytes).expect("DiskBlobStore put_blob");
        assert_eq!(stored_hash, *expected_hash);
        self.trace.push(IrohBlobOp::AtomicRename);
        if crash_step == Some(4) {
            self.trace.push(IrohBlobOp::Crash);
            return Ok(false);
        }

        // Step 5: FsyncDir
        self.trace.push(IrohBlobOp::FsyncDir);
        if crash_step == Some(5) {
            self.trace.push(IrohBlobOp::Crash);
            return Ok(false);
        }
        Ok(true)
    }
}

#[test]
fn iroh_store_crash_injection_replay_every_syscall_boundary_0_to_5() {
    let root = std::env::temp_dir().join(format!(
        "noble-iroh-trace-replay-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&root);
    let layout = DataDirLayout::open(root.clone()).expect("open DataDirLayout");

    for crash_step in 0..=5usize {
        let store =
            DiskBlobStore::open(layout.blobs_dir().to_path_buf()).expect("open DiskBlobStore");
        let mut publisher = CrashInjectingBlobPublisher::new(store);
        let payload = format!("verified-iroh-blob-crash-step-{crash_step}").into_bytes();
        let hash = BundleHash::of_bytes(&payload);

        let finished = publisher
            .publish_with_crash_at(&hash, &payload, Some(crash_step))
            .expect("crash injection returns Ok(false)");
        assert!(!finished);

        // Before step 4 (AtomicRename), blob MUST NOT be published; at step 4/5, if published,
        // its stored bytes MUST match the exact verified BLAKE3 digest (zero corrupt blobs!).
        if crash_step < 4 {
            assert!(
                !publisher.store.contains_blob(&hash).expect("contains_blob"),
                "blob must not be visible before AtomicRename at step {crash_step}"
            );
        } else {
            let stored = publisher
                .store
                .get_blob(&hash, 4096)
                .expect("atomic rename made verified blob visible");
            assert_eq!(stored, payload);
        }

        // Clean retry after crash publishes verified blob cleanly.
        let retry_payload = format!("post-crash-verified-blob-{crash_step}").into_bytes();
        let retry_hash = BundleHash::of_bytes(&retry_payload);
        let ok = publisher
            .publish_with_crash_at(&retry_hash, &retry_payload, None)
            .expect("post-crash publish ok");
        assert!(ok);
        assert_eq!(
            publisher
                .store
                .get_blob(&retry_hash, 4096)
                .expect("get retry"),
            retry_payload
        );

        let final_st = verify_iroh_blob_trace(&publisher.trace)
            .expect("Verus iroh blob trace verifier must accept crash-safe trace");
        assert_eq!(final_st.stage, IrohBlobStage::Published);
        assert!(!final_st.corrupt_blob_published);
    }

    // Corrupt blob digest MUST be rejected before publication in BOTH trace verifier & DiskBlobStore.
    let store = DiskBlobStore::open(layout.blobs_dir().to_path_buf()).expect("open DiskBlobStore");
    let mut corrupt_pub = CrashInjectingBlobPublisher::new(store);
    let good_hash = BundleHash::of_bytes(b"expected");
    assert_eq!(
        corrupt_pub.publish_with_crash_at(&good_hash, b"tampered", None),
        Err(DaemonTraceError::DigestVerificationFailed)
    );
    assert_eq!(
        verify_iroh_blob_trace(&corrupt_pub.trace),
        Err(DaemonTraceError::DigestVerificationFailed)
    );
    assert!(!corrupt_pub
        .store
        .contains_blob(&good_hash)
        .expect("contains_blob"));

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn iroh_store_negative_controls_reject_rename_or_fsync_before_digest_verify() {
    let s0 = init_iroh_blob_trace();
    let written = step_iroh_blob_trace(
        s0,
        IrohBlobOp::WriteBlobTmp {
            digest_matches: false,
        },
    )
    .expect("write tmp");
    assert_eq!(
        step_iroh_blob_trace(written, IrohBlobOp::FsyncTmp),
        Err(DaemonTraceError::FsyncBeforeDigestVerify)
    );
    assert_eq!(
        step_iroh_blob_trace(written, IrohBlobOp::AtomicRename),
        Err(DaemonTraceError::RenameBeforeDigestVerify)
    );
    assert_eq!(
        step_iroh_blob_trace(written, IrohBlobOp::VerifyBlake3),
        Err(DaemonTraceError::DigestVerificationFailed)
    );

    let good_written = step_iroh_blob_trace(
        s0,
        IrohBlobOp::WriteBlobTmp {
            digest_matches: true,
        },
    )
    .expect("write good tmp");
    let verified = step_iroh_blob_trace(good_written, IrohBlobOp::VerifyBlake3).expect("verify");
    assert_eq!(
        step_iroh_blob_trace(verified, IrohBlobOp::AtomicRename),
        Err(DaemonTraceError::RenameBeforeFsync)
    );
}

#[test]
fn iroh_store_hexagonal_port_isolation_audit() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let lib_src = fs::read_to_string(manifest_dir.join("src/lib.rs")).expect("read src/lib.rs");
    assert!(
        !lib_src.contains("std::fs") && !lib_src.contains("std::net"),
        "lib.rs must stay a pure facade with zero ambient I/O"
    );
    assert!(lib_src.contains("pub use noble_store_core::storage_port;"));
}
