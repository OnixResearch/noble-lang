#![forbid(unsafe_code)]
//! Deterministic multi-module `.nsto` DAG hot-swap, refinement subtyping, and crash-rollback
//! chaos tests for `tools/noble-execd` (`r[NLINK-HOTSWAP-01]`, `r[NLINK-SUBTYPE-01]`, `r[NLINK-SAFETY-01]`).

use std::collections::BTreeSet;

use noble_execd::error::Failure;
use noble_execd::ports::{FixedMonotonicClock, MonotonicNanos};
use noble_execd::store_linked_port::{
    compute_nsto_artifact_blake3, encode_hex_32, DefaultExecdWxTransitionPort, DepAdmissionPolicy,
    DeterministicArenaRxMapper, ExecdWxTransitionPort, StoreLinkedAdmitRequest,
    StoreLinkedBaseTableEngine, StoreLinkedBaseTablePort, StoreLinkedHotSwapRequest,
    StoreLinkedPortError, StoreLinkedSubtypeHotSwapRequest,
    EXECD_CALLER_ADMITTED_UNDER_TIGHTER_CALLEE,
};
use noble_pcc_core::wx_hotswap_core::{PagePermState, WxPageSlot};
use noble_verify_core::store_linked::{NstoDepRecord, NstoIsa};
use noble_verify_ext::nsto_builder::{build_nsto_bytes, NstoEntrySpec};
use noble_verify_ext::vcgen_refine_pipeline::refinements::{
    canonicalize_refinement_type, CanonicalRefinedType, RefinePrimType, RefinementCalleeContract,
    E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
};

fn id(tag: &str) -> [u8; 32] {
    *blake3::hash(tag.as_bytes()).as_bytes()
}

fn refined_u64(pred: &str) -> CanonicalRefinedType {
    canonicalize_refinement_type(RefinePrimType::U64, pred, Some("self"), &BTreeSet::new())
        .expect("canonicalize refinement")
}

fn build_x86(
    deps: &[([u8; 32], [u8; 32])],
    contract_id: [u8; 32],
    body: Vec<u8>,
    stack_bound_bytes: u32,
    cap_mask: u64,
) -> (Vec<u8>, [u8; 32], String) {
    let dep_recs: Vec<NstoDepRecord> = deps
        .iter()
        .map(|&(dep_artifact_blake3, dep_abi_id)| NstoDepRecord {
            dep_artifact_blake3,
            dep_abi_id,
        })
        .collect();
    let bytes = build_nsto_bytes(
        NstoIsa::X86_64Baseline,
        &dep_recs,
        &[NstoEntrySpec {
            contract_id,
            body,
            stack_bound_bytes,
            cap_mask,
        }],
    )
    .expect("build NSTO");
    let b3 = compute_nsto_artifact_blake3(&bytes);
    let hex = encode_hex_32(&b3);
    (bytes, b3, hex)
}

#[derive(Clone, Copy, Debug)]
enum ExecdChaosMode {
    TamperStagedCode,
    CrashBeforeSeal,
    SkipTlbFlush,
    CrashBeforeCommit,
}

struct ChaosExecdWxPort {
    mode: ExecdChaosMode,
}

impl ExecdWxTransitionPort for ChaosExecdWxPort {
    fn on_stage_copy(
        &mut self,
        _slot: WxPageSlot,
        staged_code: &mut Vec<u8>,
    ) -> Result<(), Failure> {
        if matches!(self.mode, ExecdChaosMode::TamperStagedCode) && !staged_code.is_empty() {
            staged_code[0] ^= 0x01;
        }
        Ok(())
    }

    fn on_before_seal(&mut self, _slot: WxPageSlot) -> Result<(), Failure> {
        if matches!(self.mode, ExecdChaosMode::CrashBeforeSeal) {
            return Err(Failure::new(
                StoreLinkedPortError::WxCrashRollback.code(),
                "injected daemon crash before wx_seal_rx_after_verify",
            ));
        }
        Ok(())
    }

    fn on_flush_tlb(&mut self, sealed: WxPageSlot) -> Result<WxPageSlot, Failure> {
        if matches!(self.mode, ExecdChaosMode::SkipTlbFlush) {
            // Return un-flushed RxClean descriptor (`tlb_flushed == false`) to verify Verus
            // `wx_commit_hotswap` / `wx_can_execute` refuses execution fail-closed!
            return Ok(sealed);
        }
        DefaultExecdWxTransitionPort.on_flush_tlb(sealed)
    }

    fn on_before_commit(
        &mut self,
        _active: WxPageSlot,
        _staged: WxPageSlot,
    ) -> Result<(), Failure> {
        if matches!(self.mode, ExecdChaosMode::CrashBeforeCommit) {
            return Err(Failure::new(
                StoreLinkedPortError::WxCrashRollback.code(),
                "injected daemon crash after TLB flush before atomic commit",
            ));
        }
        Ok(())
    }
}

#[test]
fn execd_diamond_dag_live_wx_hotswap_subtyping_and_atomic_crash_rollback() {
    let mapper = DeterministicArenaRxMapper::new(0x6000_0000, 16 * 1024 * 1024).expect("arena");
    let clock = FixedMonotonicClock::new(MonotonicNanos::new(10_000));
    let mut engine =
        StoreLinkedBaseTableEngine::new(mapper, clock, DepAdmissionPolicy::RequireDepsAdmitted);
    let mut ok_wx = DefaultExecdWxTransitionPort;

    // 4-module diamond DAG: top -> {left, right} -> leaf
    // Leaf starts with C: (u64 where self <= 1024) -> (u64 where self <= 4096)
    let c_old = RefinementCalleeContract {
        param_types: vec![refined_u64("self <= 1024")],
        return_type: refined_u64("self <= 4096"),
        max_stack_bytes: 128,
        max_insn_bound: 100,
    };
    let cid_leaf = c_old.canonical_contract_id().expect("cid_leaf");
    let (leaf_v1, leaf_v1_b3, leaf_v1_hex) =
        build_x86(&[], cid_leaf, vec![0x48, 0x8D, 0x47, 0x03, 0xC3], 128, 0x07);
    let (left_bytes, left_b3, left_hex) = build_x86(
        &[(leaf_v1_b3, id("abi:leaf"))],
        id("cid:left"),
        vec![0x48, 0x8D, 0x47, 0x0A, 0xC3],
        64,
        0x03,
    );
    let (right_bytes, right_b3, right_hex) = build_x86(
        &[(leaf_v1_b3, id("abi:leaf"))],
        id("cid:right"),
        vec![0x48, 0x8D, 0x04, 0x3F, 0xC3],
        64,
        0x03,
    );
    let (top_bytes, top_b3, top_hex) = build_x86(
        &[(left_b3, id("abi:left")), (right_b3, id("abi:right"))],
        id("cid:top"),
        vec![0x48, 0x8D, 0x04, 0x37, 0xC3],
        64,
        0x03,
    );

    // 1. Atomic multi-module DAG admission failure test: if the last module fails TLB flush,
    //    the ENTIRE 4-module DAG rolls back cleanly to 0 slots!
    let err_dag_rollback = engine
        .admit_nsto_dag(
            &[
                StoreLinkedAdmitRequest {
                    expected_artifact_blake3: leaf_v1_hex.clone(),
                    nsto_bytes: leaf_v1.clone(),
                },
                StoreLinkedAdmitRequest {
                    expected_artifact_blake3: left_hex.clone(),
                    nsto_bytes: left_bytes.clone(),
                },
            ],
            &mut ChaosExecdWxPort {
                mode: ExecdChaosMode::SkipTlbFlush,
            },
        )
        .expect_err("un-flushed TLB during DAG admission must roll back atomically");
    assert_eq!(err_dag_rollback.code(), StoreLinkedPortError::WxTlbNotFlushed.code());
    assert_eq!(engine.slot_count(), 0, "failed DAG admission must leave 0 active slots");

    // 2. Admit full 4-module diamond DAG atomically!
    let admitted = engine
        .admit_nsto_dag(
            &[
                StoreLinkedAdmitRequest {
                    expected_artifact_blake3: leaf_v1_hex.clone(),
                    nsto_bytes: leaf_v1,
                },
                StoreLinkedAdmitRequest {
                    expected_artifact_blake3: left_hex,
                    nsto_bytes: left_bytes,
                },
                StoreLinkedAdmitRequest {
                    expected_artifact_blake3: right_hex,
                    nsto_bytes: right_bytes,
                },
                StoreLinkedAdmitRequest {
                    expected_artifact_blake3: top_hex,
                    nsto_bytes: top_bytes,
                },
            ],
            &mut ok_wx,
        )
        .expect("4-module diamond DAG admission must succeed");
    assert_eq!(admitted.len(), 4);
    assert_eq!(engine.slot_count(), 4);
    engine
        .register_slot_refinement_contract(0, c_old)
        .expect("register leaf refinement contract");

    let assert_all_serving =
        |eng: &StoreLinkedBaseTableEngine<DeterministicArenaRxMapper, FixedMonotonicClock>| {
            for slot in 0..4u32 {
                assert!(
                    eng.resolve_trampoline_addr(slot, 0).is_ok(),
                    "slot {slot} must remain executable with zero dropped requests"
                );
                let wx = eng.slot_wx(slot).expect("wx descriptor present");
                assert_eq!(wx.perm(), PagePermState::RxClean);
                assert!(wx.tlb_flushed());
            }
        };
    assert_all_serving(&engine);

    // 3. Live tighter-callee hot-swap (gen 1 -> gen 2) via Verus wx_hotswap_core!
    let (leaf_v2, _leaf_v2_b3, leaf_v2_hex) = build_x86(
        &[],
        cid_leaf,
        vec![0x48, 0x83, 0xC7, 0x03, 0x48, 0x89, 0xF8, 0xC3],
        96,
        0x03,
    );
    let r_g2 = engine
        .hot_swap_artifact_with_wx_port(
            &StoreLinkedHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v1_hex,
                expected_new_artifact_blake3: leaf_v2_hex.clone(),
                new_nsto_bytes: leaf_v2,
            },
            &mut ok_wx,
        )
        .expect("live tighter callee gen 1 -> 2 succeeds");
    assert_eq!(r_g2.new_active_wx().generation(), 2);
    assert_eq!(r_g2.revoked_old_wx().perm(), PagePermState::Revoked);
    assert_eq!(r_g2.early_cutoff(), EXECD_CALLER_ADMITTED_UNDER_TIGHTER_CALLEE);
    assert_eq!(r_g2.preserved_caller_slots(), &[1, 2]);
    assert_eq!(
        engine
            .verify_wx_slot_executable(r_g2.revoked_old_wx())
            .expect_err("revoked old slot must NEVER execute")
            .code(),
        StoreLinkedPortError::WxSlotRevoked.code()
    );
    assert_all_serving(&engine);

    // 4. Live zero-reproof refinement-subtyping upgrade (gen 2 -> gen 3):
    //    C' : (u64 where self <= 4096) -> (u64 where self <= 1024), tighter stack 64 <= 96
    let c_prime = RefinementCalleeContract {
        param_types: vec![refined_u64("self <= 4096")],
        return_type: refined_u64("self <= 1024"),
        max_stack_bytes: 64,
        max_insn_bound: 60,
    };
    let cid_prime = c_prime.canonical_contract_id().expect("cid_prime");
    let (leaf_v3, leaf_v3_b3, leaf_v3_hex) =
        build_x86(&[], cid_prime, vec![0x48, 0x89, 0xF8, 0x90, 0xC3], 64, 0x01);
    let r_g3 = engine
        .hot_swap_artifact_with_refinement_subtyping(
            &StoreLinkedSubtypeHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v2_hex,
                expected_new_artifact_blake3: leaf_v3_hex.clone(),
                new_nsto_bytes: leaf_v3,
                new_callee_contract: c_prime,
            },
            &mut ok_wx,
        )
        .expect("zero-reproof refinement subtyping gen 2 -> 3 succeeds");
    assert_eq!(r_g3.new_active_wx().generation(), 3);
    assert_eq!(r_g3.revoked_old_wx().perm(), PagePermState::Revoked);
    assert!(r_g3.upgrade_cert_blake3().is_some());
    assert_eq!(engine.revoked_wx_slots().len(), 2);
    assert_all_serving(&engine);

    // Snapshot stable gen-3 state before chaos fault injection!
    let stable_table_b3 = engine.table_blake3();
    let stable_wx = engine.slot_wx(0).expect("slot 0 wx");

    // 5. Full chaos & crash-recovery matrix: EVERY injected failure leaves gen-3 untouched!
    let (leaf_v4, _leaf_v4_b3, leaf_v4_hex) =
        build_x86(&[], cid_prime, vec![0x48, 0x89, 0xF8, 0xC3], 64, 0x01);

    // 5a. Un-flushed TLB -> E_EXECD_WX_TLB_NOT_FLUSHED
    let err_tlb = engine
        .hot_swap_artifact_with_wx_port(
            &StoreLinkedHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_hex.clone(),
                expected_new_artifact_blake3: leaf_v4_hex.clone(),
                new_nsto_bytes: leaf_v4.clone(),
            },
            &mut ChaosExecdWxPort {
                mode: ExecdChaosMode::SkipTlbFlush,
            },
        )
        .expect_err("un-flushed TLB MUST fail closed");
    assert_eq!(err_tlb.code(), StoreLinkedPortError::WxTlbNotFlushed.code());
    assert_eq!(engine.table_blake3(), stable_table_b3);
    assert_eq!(engine.slot_wx(0), Some(stable_wx));
    assert_all_serving(&engine);

    // 5b. 1-bit tamper in staged buffer -> E_EXECD_WX_BYTES_HASH_MISMATCH
    let err_tamper = engine
        .hot_swap_artifact_with_wx_port(
            &StoreLinkedHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_hex.clone(),
                expected_new_artifact_blake3: leaf_v4_hex.clone(),
                new_nsto_bytes: leaf_v4.clone(),
            },
            &mut ChaosExecdWxPort {
                mode: ExecdChaosMode::TamperStagedCode,
            },
        )
        .expect_err("staged tamper MUST fail closed");
    assert_eq!(err_tamper.code(), StoreLinkedPortError::WxBytesHashMismatch.code());
    assert_eq!(engine.table_blake3(), stable_table_b3);

    // 5c. Crash before seal & crash before commit -> E_EXECD_WX_CRASH_ROLLBACK
    for mode in [ExecdChaosMode::CrashBeforeSeal, ExecdChaosMode::CrashBeforeCommit] {
        let err_crash = engine
            .hot_swap_artifact_with_wx_port(
                &StoreLinkedHotSwapRequest {
                    dep_slot_index: 0,
                    expected_old_artifact_blake3: leaf_v3_hex.clone(),
                    expected_new_artifact_blake3: leaf_v4_hex.clone(),
                    new_nsto_bytes: leaf_v4.clone(),
                },
                &mut ChaosExecdWxPort { mode },
            )
            .expect_err("injected crash MUST roll back atomically");
        assert_eq!(err_crash.code(), StoreLinkedPortError::WxCrashRollback.code());
        assert_eq!(engine.table_blake3(), stable_table_b3);
        assert_eq!(engine.slot_wx(0), Some(stable_wx));
        assert_all_serving(&engine);
    }

    // 5d. Weakened output refinement C'' (`self <= 8192`) -> E_NSTO_SUBTYPE_VARIANCE_VIOLATION
    let c_weak = RefinementCalleeContract {
        param_types: vec![refined_u64("self <= 4096")],
        return_type: refined_u64("self <= 8192"),
        max_stack_bytes: 64,
        max_insn_bound: 50,
    };
    let cid_weak = c_weak.canonical_contract_id().expect("cid_weak");
    let (leaf_weak, _, leaf_weak_hex) = build_x86(&[], cid_weak, vec![0xC3], 64, 0x01);
    let err_var = engine
        .hot_swap_artifact_with_refinement_subtyping(
            &StoreLinkedSubtypeHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_hex.clone(),
                expected_new_artifact_blake3: leaf_weak_hex,
                new_nsto_bytes: leaf_weak,
                new_callee_contract: c_weak,
            },
            &mut ok_wx,
        )
        .expect_err("weakened output C'' MUST fail closed");
    assert_eq!(err_var.code(), E_NSTO_SUBTYPE_VARIANCE_VIOLATION);
    assert_eq!(engine.table_blake3(), stable_table_b3);

    // 5e. Cycle-introducing hot-swap (`leaf'` -> `top`) -> E_NSTO_DEP_GRAPH_CYCLE
    let (leaf_cycle, _, leaf_cycle_hex) =
        build_x86(&[(top_b3, id("abi:top"))], cid_prime, vec![0x90, 0xC3], 64, 0x01);
    let err_cycle = engine
        .hot_swap_artifact_with_wx_port(
            &StoreLinkedHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_hex.clone(),
                expected_new_artifact_blake3: leaf_cycle_hex,
                new_nsto_bytes: leaf_cycle,
            },
            &mut ok_wx,
        )
        .expect_err("cycle hot-swap MUST fail closed");
    assert_eq!(err_cycle.code(), StoreLinkedPortError::DepGraphCycle.code());
    assert_eq!(engine.table_blake3(), stable_table_b3);

    // 5f. Self-eviction hot-swap (`leaf'` -> evicted `leaf_v3`) -> E_NSTO_DEP_NOT_ADMITTED
    let (leaf_evict, _, leaf_evict_hex) =
        build_x86(&[(leaf_v3_b3, id("abi:leaf"))], cid_prime, vec![0x90, 0x90, 0xC3], 64, 0x01);
    let err_evict = engine
        .hot_swap_artifact_with_wx_port(
            &StoreLinkedHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_hex.clone(),
                expected_new_artifact_blake3: leaf_evict_hex,
                new_nsto_bytes: leaf_evict,
            },
            &mut ok_wx,
        )
        .expect_err("self-eviction hot-swap MUST fail closed");
    assert_eq!(err_evict.code(), StoreLinkedPortError::DepNotAdmitted.code());
    assert_eq!(engine.table_blake3(), stable_table_b3);

    // 5g. Chained regular hot-swap after subtype hot-swap (gen 3 -> gen 4) proves monotonic gen!
    let r_g4 = engine
        .hot_swap_artifact_with_wx_port(
            &StoreLinkedHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_hex,
                expected_new_artifact_blake3: leaf_v4_hex,
                new_nsto_bytes: leaf_v4,
            },
            &mut ok_wx,
        )
        .expect("chained gen 3 -> gen 4 hot-swap must succeed");
    assert_eq!(r_g4.new_active_wx().generation(), 4);
    assert_eq!(r_g4.response().generation, 4);
    assert_eq!(engine.revoked_wx_slots().len(), 3);
    assert_all_serving(&engine);
}
