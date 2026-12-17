#![forbid(unsafe_code)]
//! Deterministic Crash-Injection Effect-Trace Replay & Hexagonal Port-Isolation
//! Suite for `noble-human-signer` (`r[DSHELL-REPLAY-01]`).
//!
//! Wires `noble_pcc_core::daemon_shell_trace_core`
//! (`BurnLeafJournal -> FsyncJournal -> SignLmots -> CommitState -> FsyncStateDir`
//! + `Crash` + `RecoverForwardBurn`) AND `noble_pcc_core::ceremony_journal_core`
//! (`decide_ceremony_forward_burn`) directly alongside `noble_human_signer::ports`
//! (`InMemoryKeyStateStore`, `InMemoryLeafJournal`, `FixedClock`), injecting crashes
//! at EVERY syscall boundary `0..=5` under BOTH `uncommitted_io_persisted = false`
//! and `true`, proving ZERO SP 800-208 OTS leaf reuse and rejecting `SignBeforeFsyncJournal`.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use noble_human_signer::ports::{
    step_chain_digest_core, CeremonyTreeHeight, ClockPort, FixedClock, InMemoryKeyStateStore,
    InMemoryLeafJournal, KeyStateStorePort, LeafJournalPort, PortIssuedLeafRecord,
    PortLeafJournalEntry, PortLeafState,
};
use noble_pcc_core::ceremony_journal_core::{
    decide_ceremony_forward_burn, CeremonyRecoveryDecision, CeremonyRecoveryInput,
};
use noble_pcc_core::daemon_shell_trace_core::{
    init_signer_trace, step_signer_trace, verify_signer_trace, DaemonTraceError, SignerOp,
    SignerStage,
};

const PK_B3: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

struct CrashInjectingSignerHarness {
    store: InMemoryKeyStateStore,
    durable_journal: InMemoryLeafJournal,
    unflushed_journal_entry: Option<PortLeafJournalEntry>,
    clock: FixedClock,
    signed_leaves: Vec<u32>,
    trace: Vec<SignerOp>,
}

impl CrashInjectingSignerHarness {
    fn new() -> Self {
        let clock = FixedClock::new("2026-12-17T00:00:00Z");
        let init_state = PortLeafState::initial(
            PK_B3.to_string(),
            CeremonyTreeHeight::H5,
            clock.now_utc_rfc3339(),
        );
        let store = InMemoryKeyStateStore::initialized(init_state).expect("init store");
        Self {
            store,
            durable_journal: InMemoryLeafJournal::new(),
            unflushed_journal_entry: None,
            clock,
            signed_leaves: Vec::new(),
            trace: Vec::new(),
        }
    }

    fn sign_with_crash_at(
        &mut self,
        target_id: &str,
        crash_step: Option<usize>,
        uncommitted_io_persisted: bool,
    ) -> Option<u32> {
        let state = self.store.load_state().expect("load state");
        let leaf_idx = state.next_leaf_index;
        let new_next = leaf_idx + 1;
        let new_chain = step_chain_digest_core(
            &state.state_chain_blake3,
            leaf_idx,
            target_id,
            "deadbeef",
        );

        // Step 0: crash before journal write
        if crash_step == Some(0) {
            self.inject_crash_and_recover(uncommitted_io_persisted);
            return None;
        }

        // Step 1: BurnLeafJournal (append uncommitted entry)
        let entry = PortLeafJournalEntry {
            schema: noble_human_signer::ceremony::CEREMONY_JOURNAL_SCHEMA.to_string(),
            pubkey_blake3: PK_B3.to_string(),
            reserved_leaf_index: leaf_idx,
            next_leaf_index: new_next,
            target_id: target_id.to_string(),
            target_digest_blake3: "deadbeef".to_string(),
            prev_chain_blake3: state.state_chain_blake3.clone(),
            chain_blake3: new_chain.clone(),
            recorded_at_utc: self.clock.now_utc_rfc3339(),
        };
        self.unflushed_journal_entry = Some(entry);
        self.trace.push(SignerOp::BurnLeafJournal { leaf_idx });
        if crash_step == Some(1) {
            self.inject_crash_and_recover(uncommitted_io_persisted);
            return None;
        }

        // Step 2: FsyncJournal (entry is now durable BEFORE any LM-OTS signature is produced)
        let flushed = self.unflushed_journal_entry.take().expect("unflushed entry");
        self.durable_journal
            .append_entry(flushed)
            .expect("durable journal append");
        self.trace.push(SignerOp::FsyncJournal);
        if crash_step == Some(2) {
            self.inject_crash_and_recover(uncommitted_io_persisted);
            return None;
        }

        // Step 3: SignLmots (emit OTS signature strictly AFTER FsyncJournal)
        self.signed_leaves.push(leaf_idx);
        self.trace.push(SignerOp::SignLmots { leaf_idx });
        if crash_step == Some(3) {
            self.inject_crash_and_recover(uncommitted_io_persisted);
            return Some(leaf_idx);
        }

        // Step 4: CommitState (atomically advance state cursor)
        let mut updated = state;
        updated.issued_leaves.push(PortIssuedLeafRecord {
            leaf_index: leaf_idx,
            target_id: target_id.to_string(),
            target_digest_blake3: "deadbeef".to_string(),
            issued_at_utc: self.clock.now_utc_rfc3339(),
            chain_blake3: new_chain.clone(),
        });
        updated.next_leaf_index = new_next;
        updated.state_chain_blake3 = new_chain;
        self.store.commit_state(updated).expect("commit state");
        self.trace.push(SignerOp::CommitState);
        if crash_step == Some(4) {
            self.inject_crash_and_recover(uncommitted_io_persisted);
            return Some(leaf_idx);
        }

        // Step 5: FsyncStateDir
        self.trace.push(SignerOp::FsyncStateDir);
        if crash_step == Some(5) {
            self.inject_crash_and_recover(uncommitted_io_persisted);
        }
        Some(leaf_idx)
    }

    fn inject_crash_and_recover(&mut self, uncommitted_io_persisted: bool) {
        if let Some(unflushed) = self.unflushed_journal_entry.take() {
            if uncommitted_io_persisted {
                self.durable_journal
                    .append_entry(unflushed)
                    .expect("uncommitted io persisted on disk");
            }
        }
        self.trace.push(SignerOp::Crash {
            uncommitted_io_persisted,
        });

        // Real 1-step forward-burn recovery via Verus `decide_ceremony_forward_burn`!
        let state = self.store.load_state().expect("load state on restart");
        let (journal_next, journal_chain) = self
            .durable_journal
            .verify_and_replay(PK_B3, CeremonyTreeHeight::H5)
            .expect("replay durable journal");
        let tail = self.durable_journal.entries().last();
        let rec_input = CeremonyRecoveryInput {
            state_next_leaf: state.next_leaf_index,
            journal_next_leaf: journal_next,
            max_leaves: CeremonyTreeHeight::H5.max_leaves(),
            has_tail_entry: tail.is_some(),
            tail_reserved_leaf: tail.map_or(0, |t| t.reserved_leaf_index),
            state_chain_matches_journal: state.state_chain_blake3 == journal_chain,
            tail_prev_chain_matches_state: tail
                .is_some_and(|t| t.prev_chain_blake3 == state.state_chain_blake3),
            tail_chain_matches_journal: tail.is_some_and(|t| t.chain_blake3 == journal_chain),
        };
        let decision = decide_ceremony_forward_burn(rec_input)
            .expect("Verus forward-burn recovery must accept crash state");
        match decision {
            CeremonyRecoveryDecision::AlreadyConsistent { next_leaf_index: _ } => {
                self.trace.push(SignerOp::RecoverForwardBurn);
            }
            CeremonyRecoveryDecision::ForwardBurnOneLeaf {
                burned_leaf_index,
                recovered_next_leaf_index,
            } => {
                let mut burned_state = state;
                let tail_entry = tail.expect("tail exists for forward burn");
                burned_state.issued_leaves.push(PortIssuedLeafRecord {
                    leaf_index: burned_leaf_index,
                    target_id: tail_entry.target_id.clone(),
                    target_digest_blake3: tail_entry.target_digest_blake3.clone(),
                    issued_at_utc: tail_entry.recorded_at_utc.clone(),
                    chain_blake3: tail_entry.chain_blake3.clone(),
                });
                burned_state.next_leaf_index = recovered_next_leaf_index;
                burned_state.state_chain_blake3 = tail_entry.chain_blake3.clone();
                self.store
                    .commit_state(burned_state)
                    .expect("commit forward-burned state");
                self.trace.push(SignerOp::RecoverForwardBurn);
            }
        }
    }
}

#[test]
fn signer_crash_injection_replay_zero_ots_leaf_reuse_every_boundary_0_to_5() {
    for uncommitted_io_persisted in [false, true] {
        let mut harness = CrashInjectingSignerHarness::new();
        // Inject a crash at EVERY syscall boundary 0..=5 across consecutive signings!
        for crash_step in 0..=5usize {
            let label = format!("crash-at-{crash_step}-{uncommitted_io_persisted}");
            let _ = harness.sign_with_crash_at(&label, Some(crash_step), uncommitted_io_persisted);
            // Follow every crash+recovery with a clean signature to prove monotonic progression.
            let post_leaf = harness
                .sign_with_crash_at(&format!("post-{label}"), None, false)
                .expect("post-recovery sign succeeds");
            assert!(post_leaf < CeremonyTreeHeight::H5.max_leaves());
        }

        // Strict anti-reuse invariant: EVERY signed leaf index across the entire crash history
        // MUST be strictly unique (zero SP 800-208 OTS leaf reuse!).
        let unique: BTreeSet<u32> = harness.signed_leaves.iter().copied().collect();
        assert_eq!(
            unique.len(),
            harness.signed_leaves.len(),
            "OTS leaf reuse detected in crash trace: {:?}",
            harness.signed_leaves
        );
        for pair in harness.signed_leaves.windows(2) {
            assert!(
                pair[0] < pair[1],
                "signed leaves must be strictly increasing: {:?}",
                harness.signed_leaves
            );
        }

        // Replay entire trace through Verus-verified `verify_signer_trace`.
        let final_st = verify_signer_trace(CeremonyTreeHeight::H5.max_leaves(), &harness.trace)
            .expect("Verus signer trace verifier must accept crash-safe trace");
        assert_eq!(final_st.stage, SignerStage::Idle);
        assert!(!final_st.ots_leaf_reused);
        assert_eq!(final_st.state_cursor, final_st.journal_cursor);
    }
}

#[test]
fn signer_negative_controls_reject_sign_before_fsync_journal_and_leaf_reuse() {
    let s0 = init_signer_trace(32).expect("init signer trace");
    assert_eq!(
        step_signer_trace(s0, SignerOp::SignLmots { leaf_idx: 0 }),
        Err(DaemonTraceError::SignBeforeFsyncJournal)
    );
    let appended =
        step_signer_trace(s0, SignerOp::BurnLeafJournal { leaf_idx: 0 }).expect("append journal");
    assert_eq!(
        step_signer_trace(appended, SignerOp::SignLmots { leaf_idx: 0 }),
        Err(DaemonTraceError::SignBeforeFsyncJournal)
    );
    let fsynced = step_signer_trace(appended, SignerOp::FsyncJournal).expect("fsync journal");
    let signed = step_signer_trace(fsynced, SignerOp::SignLmots { leaf_idx: 0 }).expect("sign 0");
    assert_eq!(
        step_signer_trace(signed, SignerOp::SignLmots { leaf_idx: 0 }),
        Err(DaemonTraceError::OtsLeafReuseViolation)
    );
    let committed = step_signer_trace(signed, SignerOp::CommitState).expect("commit");
    let idle = step_signer_trace(committed, SignerOp::FsyncStateDir).expect("fsync dir");
    assert_eq!(
        step_signer_trace(idle, SignerOp::BurnLeafJournal { leaf_idx: 0 }),
        Err(DaemonTraceError::OtsLeafReuseViolation)
    );
}

#[test]
fn signer_hexagonal_port_isolation_audit_zero_ambient_io_in_pure_core() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let forbidden_tokens = [
        "std::fs",
        "std::net",
        "std::process",
        "std::env",
        "SystemTime::now",
    ];
    let src = fs::read_to_string(manifest_dir.join("src/ports.rs")).expect("read ports.rs");
    for tok in forbidden_tokens {
        assert!(
            !src.contains(tok),
            "ambient I/O token `{tok}` leaked into pure core file `src/ports.rs`"
        );
    }
}
