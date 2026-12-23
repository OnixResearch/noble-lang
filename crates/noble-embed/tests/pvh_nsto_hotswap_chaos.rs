#![forbid(unsafe_code)]
//! Deterministic PVH bare-metal multi-module `.nsto` hot-swap & crash-rollback chaos tests
//! (`r[NLINK-HOTSWAP-01]`, `r[NLINK-SUBTYPE-01]`, `r[NLINK-SAFETY-01]`).

use std::collections::BTreeSet;

use noble_embed::pvh_nsto_hotswap::{
    BareMetalNstoDagDispatcher, DefaultPvhWxTransitionPort, PvhNstoHotSwapRequest,
    PvhNstoHotswapError, PvhNstoHotswapErrorKind, PvhNstoInstallRequest,
    PvhNstoSubtypeHotSwapRequest, PvhWxTransitionPort, PVH_CALLER_ADMITTED_UNDER_TIGHTER_CALLEE,
};
use noble_pcc_elf_core::wx_hotswap_core::{PagePermState, WxHotswapError, WxPageSlot};
use noble_verify_core::store_linked::{
    compute_nsto_artifact_blake3, NstoDepRecord, NstoErrorKind, NstoIsa,
};
use noble_verify_ext::nsto_builder::{build_nsto_bytes, NstoEntrySpec};
use noble_verify_ext::vcgen_refine_pipeline::refinements::{
    canonicalize_refinement_type, RefinePrimType, RefinementCalleeContract,
    E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
};

fn id(tag: &str) -> [u8; 32] {
    *blake3::hash(tag.as_bytes()).as_bytes()
}

fn refined_u64(pred: &str) -> noble_verify_ext::vcgen_refine_pipeline::refinements::CanonicalRefinedType {
    canonicalize_refinement_type(RefinePrimType::U64, pred, Some("self"), &BTreeSet::new())
        .expect("canonicalize refinement")
}

fn make_nsto(
    deps: &[([u8; 32], [u8; 32])],
    contract_id: [u8; 32],
    body: Vec<u8>,
    stack_bound_bytes: u32,
    cap_mask: u64,
) -> (Vec<u8>, [u8; 32]) {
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
    let hash = compute_nsto_artifact_blake3(&bytes);
    (bytes, hash)
}

/// Fault-injecting PVH transition port for deterministic chaos & crash-recovery testing.
#[derive(Clone, Copy, Debug)]
enum ChaosFaultMode {
    TamperStagedByte,
    CrashBeforeSeal,
    SkipTlbFlush,
    CrashBeforeCommit,
}

struct ChaosPvhPort {
    mode: ChaosFaultMode,
}

impl PvhWxTransitionPort for ChaosPvhPort {
    fn on_stage_copy(
        &mut self,
        _slot: WxPageSlot,
        staged_code: &mut Vec<u8>,
    ) -> Result<(), PvhNstoHotswapError> {
        if matches!(self.mode, ChaosFaultMode::TamperStagedByte) && !staged_code.is_empty() {
            staged_code[0] ^= 0x01;
        }
        Ok(())
    }

    fn on_before_seal(&mut self, _slot: WxPageSlot) -> Result<(), PvhNstoHotswapError> {
        if matches!(self.mode, ChaosFaultMode::CrashBeforeSeal) {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::TransitionFaultInjected,
                "injected power-loss crash before wx_seal_rx_after_verify",
            ));
        }
        Ok(())
    }

    fn on_flush_tlb(&mut self, sealed: WxPageSlot) -> Result<WxPageSlot, PvhNstoHotswapError> {
        if matches!(self.mode, ChaosFaultMode::SkipTlbFlush) {
            // Deliberately return the un-flushed RxClean descriptor (`tlb_flushed == false`)
            // so Verus `wx_commit_hotswap` MUST reject it with `WxHotswapError::TlbNotFlushed`!
            return Ok(sealed);
        }
        DefaultPvhWxTransitionPort.on_flush_tlb(sealed)
    }

    fn on_before_commit(
        &mut self,
        _active: WxPageSlot,
        _staged: WxPageSlot,
    ) -> Result<(), PvhNstoHotswapError> {
        if matches!(self.mode, ChaosFaultMode::CrashBeforeCommit) {
            return Err(PvhNstoHotswapError::new(
                PvhNstoHotswapErrorKind::TransitionFaultInjected,
                "injected power-loss crash after TLB flush before atomic commit",
            ));
        }
        Ok(())
    }
}

#[test]
fn pvh_diamond_live_hotswap_zero_downtime_subtyping_and_full_chaos_rollback_matrix() {
    let mut disp = BareMetalNstoDagDispatcher::new();
    let mut ok_port = DefaultPvhWxTransitionPort;

    // Install 4-module diamond DAG bottom-up: leaf (slot 0), left (slot 1), right (slot 2), top (slot 3).
    // Leaf starts with refinement contract C: (u64 where self <= 1024) -> (u64 where self <= 4096).
    let leaf_spec = id("pvh:spec:leaf");
    let leaf_contract_v1 = RefinementCalleeContract {
        param_types: vec![refined_u64("self <= 1024")],
        return_type: refined_u64("self <= 4096"),
        max_stack_bytes: 128,
        max_insn_bound: 100,
    };
    let leaf_cid_v1 = leaf_contract_v1.canonical_contract_id().expect("leaf cid v1");
    let (leaf_v1, leaf_v1_b3) = make_nsto(&[], leaf_cid_v1, vec![0x48, 0x8D, 0x47, 0x03, 0xC3], 128, 0x07);
    let r_leaf = disp
        .install_module(
            &PvhNstoInstallRequest {
                module_name: "leaf",
                spec_id: leaf_spec,
                expected_artifact_blake3: leaf_v1_b3,
                base_vaddr: 0x1000_0000,
                local_insn_bound: 100,
                nsto_bytes: &leaf_v1,
                callee_contract: Some(leaf_contract_v1.clone()),
            },
            &mut ok_port,
        )
        .expect("install leaf");
    assert_eq!(r_leaf.dep_slot_index(), 0);
    assert_eq!(r_leaf.wx_slot().perm(), PagePermState::RxClean);
    assert!(r_leaf.wx_slot().tlb_flushed());

    let (left_bytes, left_b3) = make_nsto(
        &[(leaf_v1_b3, id("abi:leaf"))],
        id("pvh:cid:left"),
        vec![0x48, 0x8D, 0x47, 0x0A, 0xC3],
        64,
        0x03,
    );
    let r_left = disp
        .install_module(
            &PvhNstoInstallRequest {
                module_name: "left",
                spec_id: id("pvh:spec:left"),
                expected_artifact_blake3: left_b3,
                base_vaddr: 0x1001_0000,
                local_insn_bound: 40,
                nsto_bytes: &left_bytes,
                callee_contract: None,
            },
            &mut ok_port,
        )
        .expect("install left");
    assert_eq!(r_left.dep_slot_index(), 1);

    let (right_bytes, right_b3) = make_nsto(
        &[(leaf_v1_b3, id("abi:leaf"))],
        id("pvh:cid:right"),
        vec![0x48, 0x8D, 0x04, 0x3F, 0xC3],
        64,
        0x03,
    );
    let r_right = disp
        .install_module(
            &PvhNstoInstallRequest {
                module_name: "right",
                spec_id: id("pvh:spec:right"),
                expected_artifact_blake3: right_b3,
                base_vaddr: 0x1002_0000,
                local_insn_bound: 40,
                nsto_bytes: &right_bytes,
                callee_contract: None,
            },
            &mut ok_port,
        )
        .expect("install right");
    assert_eq!(r_right.dep_slot_index(), 2);

    let (top_bytes, top_b3) = make_nsto(
        &[(left_b3, id("abi:left")), (right_b3, id("abi:right"))],
        id("pvh:cid:top"),
        vec![0x48, 0x8D, 0x04, 0x37, 0xC3],
        64,
        0x03,
    );
    let r_top = disp
        .install_module(
            &PvhNstoInstallRequest {
                module_name: "top",
                spec_id: id("pvh:spec:top"),
                expected_artifact_blake3: top_b3,
                base_vaddr: 0x1003_0000,
                local_insn_bound: 30,
                nsto_bytes: &top_bytes,
                callee_contract: None,
            },
            &mut ok_port,
        )
        .expect("install top");
    assert_eq!(r_top.dep_slot_index(), 3);

    // Continuous traffic check helper: every active slot must dispatch cleanly with zero errors.
    let assert_all_slots_serving = |d: &BareMetalNstoDagDispatcher| {
        for slot in 0..4 {
            assert!(
                d.dispatch_resolve_trampoline(slot, 0).is_ok(),
                "slot {slot} must continuously serve traffic with zero downtime"
            );
        }
    };
    assert_all_slots_serving(&disp);

    // 1. Live tighter-callee hot-swap (gen 1 -> gen 2): same contract_id, tighter stack (96 <= 128),
    //    tighter insn (80 <= 100), attenuated caps (0x03 <= 0x07).
    let (leaf_v2, leaf_v2_b3) =
        make_nsto(&[], leaf_cid_v1, vec![0x48, 0x83, 0xC7, 0x03, 0x48, 0x89, 0xF8, 0xC3], 96, 0x03);
    let swap_g2 = disp
        .hot_swap_tighter_callee(
            &PvhNstoHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v1_b3,
                expected_new_artifact_blake3: leaf_v2_b3,
                spec_id: leaf_spec,
                new_base_vaddr: 0x1004_0000,
                new_local_insn_bound: 80,
                new_nsto_bytes: &leaf_v2,
                new_callee_contract: None,
            },
            &mut ok_port,
        )
        .expect("live tighter callee gen 1 -> gen 2 must succeed");
    assert_eq!(swap_g2.new_active().generation(), 2);
    assert_eq!(swap_g2.new_active().base_vaddr(), 0x1004_0000);
    assert_eq!(swap_g2.revoked_old().perm(), PagePermState::Revoked);
    assert_eq!(swap_g2.early_cutoff(), PVH_CALLER_ADMITTED_UNDER_TIGHTER_CALLEE);
    assert_eq!(swap_g2.preserved_caller_slots(), &[1, 2]);
    assert_eq!(
        disp.verify_slot_executable(swap_g2.revoked_old())
            .expect_err("revoked old slot must NEVER execute")
            .kind,
        PvhNstoHotswapErrorKind::WxCore(WxHotswapError::SlotRevoked)
    );
    assert_all_slots_serving(&disp);

    // 2. Live zero-reproof refinement-subtyping hot-swap (gen 2 -> gen 3):
    //    C' : (u64 where self <= 4096) -> (u64 where self <= 1024), stack 64 <= 96, insn 60 <= 80.
    let leaf_contract_v3 = RefinementCalleeContract {
        param_types: vec![refined_u64("self <= 4096")],
        return_type: refined_u64("self <= 1024"),
        max_stack_bytes: 64,
        max_insn_bound: 60,
    };
    let leaf_cid_v3 = leaf_contract_v3.canonical_contract_id().expect("leaf cid v3");
    let (leaf_v3, leaf_v3_b3) =
        make_nsto(&[], leaf_cid_v3, vec![0x48, 0x89, 0xF8, 0x90, 0xC3], 64, 0x01);
    let swap_g3 = disp
        .hot_swap_with_refinement_subtyping(
            &PvhNstoSubtypeHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v2_b3,
                expected_new_artifact_blake3: leaf_v3_b3,
                spec_id: leaf_spec,
                new_base_vaddr: 0x1005_0000,
                new_local_insn_bound: 60,
                new_nsto_bytes: &leaf_v3,
                new_callee_contract: leaf_contract_v3.clone(),
            },
            &mut ok_port,
        )
        .expect("refinement subtyping gen 2 -> gen 3 must succeed zero-reproof");
    assert_eq!(swap_g3.new_active().generation(), 3);
    assert!(swap_g3.upgrade_cert_blake3().is_some());
    assert_eq!(disp.revoked_slots().len(), 2);
    assert_all_slots_serving(&disp);

    // Snapshot stable gen-3 state before running the full adversarial & crash chaos matrix!
    let stable_table_b3 = disp.table_blake3();
    let stable_wx = disp.slot_wx(0).expect("slot 0 wx");

    // 3. Chaos matrix: EVERY injected failure MUST roll back atomically leaving gen-3 active!
    let (leaf_v4_good, leaf_v4_good_b3) =
        make_nsto(&[], leaf_cid_v3, vec![0x48, 0x89, 0xF8, 0xC3], 64, 0x01);

    // 3a. Un-flushed TLB -> WxHotswapError::TlbNotFlushed
    let err_tlb = disp
        .hot_swap_tighter_callee(
            &PvhNstoHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_b3,
                expected_new_artifact_blake3: leaf_v4_good_b3,
                spec_id: leaf_spec,
                new_base_vaddr: 0x1006_0000,
                new_local_insn_bound: 50,
                new_nsto_bytes: &leaf_v4_good,
                new_callee_contract: None,
            },
            &mut ChaosPvhPort {
                mode: ChaosFaultMode::SkipTlbFlush,
            },
        )
        .expect_err("un-flushed TLB MUST fail closed");
    assert_eq!(err_tlb.kind, PvhNstoHotswapErrorKind::WxCore(WxHotswapError::TlbNotFlushed));
    assert_eq!(disp.table_blake3(), stable_table_b3);
    assert_eq!(disp.slot_wx(0), Some(stable_wx));
    assert_all_slots_serving(&disp);

    // 3b. Staged 1-bit tamper -> WxHotswapError::BytesHashMismatch
    let err_tamper = disp
        .hot_swap_tighter_callee(
            &PvhNstoHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_b3,
                expected_new_artifact_blake3: leaf_v4_good_b3,
                spec_id: leaf_spec,
                new_base_vaddr: 0x1006_0000,
                new_local_insn_bound: 50,
                new_nsto_bytes: &leaf_v4_good,
                new_callee_contract: None,
            },
            &mut ChaosPvhPort {
                mode: ChaosFaultMode::TamperStagedByte,
            },
        )
        .expect_err("staged tamper MUST fail closed");
    assert_eq!(
        err_tamper.kind,
        PvhNstoHotswapErrorKind::WxCore(WxHotswapError::BytesHashMismatch)
    );
    assert_eq!(disp.table_blake3(), stable_table_b3);

    // 3c. Power-loss crash before seal & crash before commit -> atomic rollback!
    for mode in [ChaosFaultMode::CrashBeforeSeal, ChaosFaultMode::CrashBeforeCommit] {
        let err_crash = disp
            .hot_swap_tighter_callee(
                &PvhNstoHotSwapRequest {
                    dep_slot_index: 0,
                    expected_old_artifact_blake3: leaf_v3_b3,
                    expected_new_artifact_blake3: leaf_v4_good_b3,
                    spec_id: leaf_spec,
                    new_base_vaddr: 0x1006_0000,
                    new_local_insn_bound: 50,
                    new_nsto_bytes: &leaf_v4_good,
                    new_callee_contract: None,
                },
                &mut ChaosPvhPort { mode },
            )
            .expect_err("injected crash MUST roll back atomically");
        assert_eq!(err_crash.kind, PvhNstoHotswapErrorKind::TransitionFaultInjected);
        assert_eq!(disp.table_blake3(), stable_table_b3);
        assert_eq!(disp.slot_wx(0), Some(stable_wx));
        assert_all_slots_serving(&disp);
    }

    // 3d. Reusing a revoked guard-page range (`0x1000_0000` from gen 1) -> RevokedRangeReuse!
    let err_reuse = disp
        .hot_swap_tighter_callee(
            &PvhNstoHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_b3,
                expected_new_artifact_blake3: leaf_v4_good_b3,
                spec_id: leaf_spec,
                new_base_vaddr: 0x1000_0000,
                new_local_insn_bound: 50,
                new_nsto_bytes: &leaf_v4_good,
                new_callee_contract: None,
            },
            &mut ok_port,
        )
        .expect_err("reusing revoked guard page MUST fail closed");
    assert_eq!(err_reuse.kind, PvhNstoHotswapErrorKind::RevokedRangeReuse);
    assert_eq!(disp.table_blake3(), stable_table_b3);

    // 3e. Self-eviction (`leaf'` depends on evicted `leaf_v3`) -> HotswapDepEvicted!
    let (leaf_self_evict, leaf_self_evict_b3) = make_nsto(
        &[(leaf_v3_b3, id("abi:leaf"))],
        leaf_cid_v3,
        vec![0x90, 0xC3],
        64,
        0x01,
    );
    let err_evict = disp
        .hot_swap_tighter_callee(
            &PvhNstoHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_b3,
                expected_new_artifact_blake3: leaf_self_evict_b3,
                spec_id: leaf_spec,
                new_base_vaddr: 0x1006_0000,
                new_local_insn_bound: 50,
                new_nsto_bytes: &leaf_self_evict,
                new_callee_contract: None,
            },
            &mut ok_port,
        )
        .expect_err("self-evicting hot-swap MUST fail closed");
    assert_eq!(err_evict.kind, PvhNstoHotswapErrorKind::HotswapDepEvicted);
    assert_eq!(disp.table_blake3(), stable_table_b3);

    // 3f. Cycle injection (`leaf'` depends on `top`) -> CycleDetected!
    let (leaf_cycle, leaf_cycle_b3) =
        make_nsto(&[(top_b3, id("abi:top"))], leaf_cid_v3, vec![0x90, 0x90, 0xC3], 64, 0x01);
    let err_cycle = disp
        .hot_swap_tighter_callee(
            &PvhNstoHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_b3,
                expected_new_artifact_blake3: leaf_cycle_b3,
                spec_id: leaf_spec,
                new_base_vaddr: 0x1006_0000,
                new_local_insn_bound: 50,
                new_nsto_bytes: &leaf_cycle,
                new_callee_contract: None,
            },
            &mut ok_port,
        )
        .expect_err("cycle-introducing hot-swap MUST fail closed");
    assert_eq!(err_cycle.kind, PvhNstoHotswapErrorKind::CycleDetected);
    assert_eq!(disp.table_blake3(), stable_table_b3);

    // 3g. Loosened stack bound (128 > 64) -> HotswapStackWidened!
    let (leaf_wide_stack, leaf_wide_stack_b3) =
        make_nsto(&[], leaf_cid_v3, vec![0x90, 0xC3], 128, 0x01);
    let err_stack = disp
        .hot_swap_tighter_callee(
            &PvhNstoHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_b3,
                expected_new_artifact_blake3: leaf_wide_stack_b3,
                spec_id: leaf_spec,
                new_base_vaddr: 0x1006_0000,
                new_local_insn_bound: 50,
                new_nsto_bytes: &leaf_wide_stack,
                new_callee_contract: None,
            },
            &mut ok_port,
        )
        .expect_err("loosened stack MUST fail closed");
    assert_eq!(
        err_stack.kind,
        PvhNstoHotswapErrorKind::NstoCore(NstoErrorKind::HotswapStackWidened)
    );
    assert_eq!(disp.table_blake3(), stable_table_b3);

    // 3h. Weakened output refinement C'' (`self <= 8192`) -> E_NSTO_SUBTYPE_VARIANCE_VIOLATION!
    let weak_contract = RefinementCalleeContract {
        param_types: vec![refined_u64("self <= 4096")],
        return_type: refined_u64("self <= 8192"),
        max_stack_bytes: 64,
        max_insn_bound: 50,
    };
    let weak_cid = weak_contract.canonical_contract_id().expect("weak cid");
    let (leaf_weak, leaf_weak_b3) = make_nsto(&[], weak_cid, vec![0xC3], 64, 0x01);
    let err_var = disp
        .hot_swap_with_refinement_subtyping(
            &PvhNstoSubtypeHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_b3,
                expected_new_artifact_blake3: leaf_weak_b3,
                spec_id: leaf_spec,
                new_base_vaddr: 0x1006_0000,
                new_local_insn_bound: 50,
                new_nsto_bytes: &leaf_weak,
                new_callee_contract: weak_contract,
            },
            &mut ok_port,
        )
        .expect_err("weakened output refinement MUST fail closed");
    assert_eq!(err_var.code, E_NSTO_SUBTYPE_VARIANCE_VIOLATION);
    assert_eq!(disp.table_blake3(), stable_table_b3);
    assert_eq!(disp.slot_generation(0), Some(3));
    assert_all_slots_serving(&disp);
}
