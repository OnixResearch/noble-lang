#![forbid(unsafe_code)]
//! Deterministic Crash-Injection Effect-Trace Replay & Hexagonal Port-Isolation
//! Suite for `noble-execd` (`r[DSHELL-REPLAY-01]`).
//!
//! Wires `noble_pcc_core::daemon_shell_trace_core` (`WriteTmp -> FsyncTmp -> Rename -> FsyncDir`)
//! directly to a deterministic crash-injecting storage/slot port harness alongside
//! `noble_execd::ports` (`ExecdCore`, `BoundedMemoryCache`, `FixedMonotonicClock`),
//! injecting crashes at EVERY syscall boundary `0..=4` under BOTH `rename_persisted = false`
//! and `rename_persisted = true`, verifying zero partial/corrupt slot exposure and
//! fail-closed rejection of `RenameBeforeFsync`.

use std::fs;
use std::path::Path;

use noble_execd::ports::{
    BoundedMemoryCache, ExecdCachePort, FixedMonotonicClock, MonotonicClockPort, MonotonicNanos,
};
use noble_pcc_core::daemon_shell_trace_core::{
    init_execd_slot_trace, step_execd_slot_trace, verify_execd_slot_trace, DaemonTraceError,
    ExecdSlotOp, ExecdSlotStage,
};
use noble_pcc_core::execd_slot_core::{advance_slot_generation, verify_slot_generation_monotone};

#[derive(Clone, Debug, PartialEq, Eq)]
struct SlotPayload {
    generation: u64,
    digest: [u8; 32],
    complete: bool,
}

/// Deterministic crash-injecting storage port modeling `noble-execd`'s atomic
/// `WriteTmp -> FsyncTmp -> Rename -> FsyncDir` slot commit protocol.
struct CrashInjectingExecdSlotPort {
    durable_slot: SlotPayload,
    tmp_file: Option<SlotPayload>,
    tmp_fsynced: bool,
    renamed_unflushed: Option<SlotPayload>,
    trace: Vec<ExecdSlotOp>,
}

impl CrashInjectingExecdSlotPort {
    fn new(initial_gen: u64) -> Self {
        let digest = *blake3::hash(&initial_gen.to_le_bytes()).as_bytes();
        Self {
            durable_slot: SlotPayload {
                generation: initial_gen,
                digest,
                complete: true,
            },
            tmp_file: None,
            tmp_fsynced: false,
            renamed_unflushed: None,
            trace: Vec::new(),
        }
    }

    fn commit_with_crash_at(
        &mut self,
        target_gen: u64,
        crash_step: Option<usize>,
        rename_persisted: bool,
    ) -> bool {
        verify_slot_generation_monotone(self.durable_slot.generation, target_gen)
            .expect("monotone target generation");
        let expected_digest = *blake3::hash(&target_gen.to_le_bytes()).as_bytes();

        // Step 0: crash before WriteTmp
        if crash_step == Some(0) {
            self.inject_crash(rename_persisted);
            return false;
        }

        // Step 1: WriteTmp (unflushed temp file; never visible to readers)
        self.tmp_file = Some(SlotPayload {
            generation: target_gen,
            digest: expected_digest,
            complete: true,
        });
        self.tmp_fsynced = false;
        self.trace.push(ExecdSlotOp::WriteTmp { target_gen });
        if crash_step == Some(1) {
            self.inject_crash(rename_persisted);
            return false;
        }

        // Step 2: FsyncTmp (temp file bytes are now durable)
        self.tmp_fsynced = true;
        self.trace.push(ExecdSlotOp::FsyncTmp);
        if crash_step == Some(2) {
            self.inject_crash(rename_persisted);
            return false;
        }

        // Step 3: Rename (atomic POSIX rename ONLY after FsyncTmp)
        assert!(self.tmp_fsynced, "Rename must never occur before FsyncTmp");
        let staged = self.tmp_file.take().expect("tmp exists");
        self.renamed_unflushed = Some(staged);
        self.trace.push(ExecdSlotOp::Rename);
        if crash_step == Some(3) {
            self.inject_crash(rename_persisted);
            return false;
        }

        // Step 4: FsyncDir (directory entry now durable)
        let committed = self.renamed_unflushed.take().expect("renamed exists");
        self.durable_slot = committed;
        self.trace.push(ExecdSlotOp::FsyncDir);
        if crash_step == Some(4) {
            self.inject_crash(rename_persisted);
            return false;
        }

        true
    }

    fn inject_crash(&mut self, rename_persisted: bool) {
        self.tmp_file = None;
        self.tmp_fsynced = false;
        if let Some(renamed) = self.renamed_unflushed.take() {
            if rename_persisted {
                self.durable_slot = renamed;
            }
        }
        self.trace.push(ExecdSlotOp::Crash { rename_persisted });
        self.trace.push(ExecdSlotOp::Recover);
    }

    fn assert_slot_integrity(&self, prev_gen: u64, target_gen: u64) {
        assert!(self.durable_slot.complete, "partial slot exposed after crash");
        assert!(
            self.durable_slot.generation == prev_gen || self.durable_slot.generation == target_gen,
            "unexpected slot generation {}",
            self.durable_slot.generation
        );
        let recomputed = *blake3::hash(&self.durable_slot.generation.to_le_bytes()).as_bytes();
        assert_eq!(
            self.durable_slot.digest, recomputed,
            "corrupt slot bytes exposed after crash"
        );
    }
}

#[test]
fn execd_crash_injection_replay_every_syscall_boundary_0_to_4() {
    for rename_persisted in [false, true] {
        for crash_step in 0..=4usize {
            let mut port = CrashInjectingExecdSlotPort::new(1);
            let next_gen = advance_slot_generation(1).expect("advance gen");
            let completed = port.commit_with_crash_at(next_gen, Some(crash_step), rename_persisted);
            assert!(!completed);
            port.assert_slot_integrity(1, next_gen);

            // Clean commit after recovery must succeed cleanly with next monotone generation.
            let post_gen =
                advance_slot_generation(port.durable_slot.generation).expect("advance post gen");
            let ok = port.commit_with_crash_at(post_gen, None, false);
            assert!(ok);
            assert_eq!(port.durable_slot.generation, post_gen);

            // Replay entire recorded syscall trace through Verus-verified `verify_execd_slot_trace`.
            let final_st = verify_execd_slot_trace(1, &port.trace)
                .expect("Verus trace verifier must accept crash-safe execd trace");
            assert_eq!(final_st.committed_generation, post_gen);
            assert_eq!(final_st.stage, ExecdSlotStage::Durable);
            assert!(final_st.committed_slot_valid);
            assert!(!final_st.exposed_corrupt);
            assert!(!final_st.partial_visible);
        }
    }

    // Verify pure `#![no_std]` hexagonal ports (`BoundedMemoryCache`, `FixedMonotonicClock`).
    let cache = BoundedMemoryCache::new(4).expect("bounded cache");
    assert_eq!(cache.capacity(), 4);
    assert!(cache.is_empty());
    let mut clock = FixedMonotonicClock::new(MonotonicNanos::new(100));
    clock.advance_by(50);
    assert_eq!(clock.now_nanos().as_u64(), 150);
}

#[test]
fn execd_negative_controls_reject_rename_before_fsync_and_rollback() {
    let init = init_execd_slot_trace(5);
    assert_eq!(
        step_execd_slot_trace(init, ExecdSlotOp::Rename),
        Err(DaemonTraceError::RenameBeforeFsync)
    );
    let written = step_execd_slot_trace(init, ExecdSlotOp::WriteTmp { target_gen: 6 })
        .expect("write tmp ok");
    assert_eq!(
        step_execd_slot_trace(written, ExecdSlotOp::Rename),
        Err(DaemonTraceError::RenameBeforeFsync)
    );
    assert_eq!(
        step_execd_slot_trace(init, ExecdSlotOp::WriteTmp { target_gen: 5 }),
        Err(DaemonTraceError::GenerationNotMonotone)
    );
}

#[test]
fn execd_hexagonal_port_isolation_audit_zero_ambient_io_in_pure_core() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let forbidden_tokens = [
        "std::fs",
        "std::net",
        "std::os::unix::net",
        "std::process",
        "std::env",
        "SystemTime::now",
    ];
    for rel in ["src/error.rs", "src/ports.rs", "src/rpc/protocol.rs"] {
        let src = fs::read_to_string(manifest_dir.join(rel)).expect("read pure core file");
        for tok in forbidden_tokens {
            assert!(
                !src.contains(tok),
                "ambient I/O token `{tok}` leaked into pure core file `{rel}`"
            );
        }
    }
}
