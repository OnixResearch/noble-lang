#![forbid(unsafe_code)]
//! Deterministic PVH bare-metal multi-module Store-Native `.npkg` v3 CAS DAG hot-swap &
//! crash-rollback chaos tests (`r[NLINK-HOTSWAP-01]`, `r[NLINK-SUBTYPE-01]`, `r[NLINK-SAFETY-01]`).
//!
//! Uses REAL Lean 4.35 `CodeBindFixture` `.npkg` v3 proof replay (`verify_npkg_v3_embed_admitted`
//! -> `NpkgV3Admitted` -> `StoreCasNode::from_npkg_v3_admitted`) and REAL witnessed RX sealing
//! (`seal_admitted_npkg_v3_rx` -> `IcacheFlushWitness` -> `wx_mark_tlb_flushed_with_witness`).

use std::collections::BTreeSet;

use noble_code_bind_fixture::{CodeBindFixture, X86_ROOT};
use noble_embed::npkg_v3::{seal_admitted_npkg_v3_rx, verify_npkg_v3_embed_admitted};
use noble_embed::pvh_nsto_hotswap::{
    BareMetalNstoDagDispatcher, DefaultPvhWxTransitionPort, PvhNstoHotSwapRequest,
    PvhNstoHotswapError, PvhNstoHotswapErrorKind, PvhNstoInstallRequest,
    PvhNstoSubtypeHotSwapRequest, PvhWxTransitionPort, PVH_CALLER_ADMITTED_UNDER_TIGHTER_CALLEE,
};
use noble_pcc_elf_core::wx_hotswap_core::{PagePermState, WxHotswapError, WxPageSlot};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth, SealPermit,
};
use noble_verify_core::ports::{IcacheFlushWitness, SealedExecRegion, SimulatedWxMemoryPort};
use noble_verify_core::store_linked::{
    StoreCasNode, StoreDagErrorKind, StoreDepRecord, E_SECONDARY_CONTAINER_FORBIDDEN,
};
use noble_verify_ext::vcgen_refine_pipeline::refinements::{
    canonicalize_refinement_type, RefinePrimType, RefinementCalleeContract,
    E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};

fn id(tag: &str) -> [u8; 32] {
    *blake3::hash(tag.as_bytes()).as_bytes()
}

fn refined_u64(
    pred: &str,
) -> noble_verify_ext::vcgen_refine_pipeline::refinements::CanonicalRefinedType {
    canonicalize_refinement_type(RefinePrimType::U64, pred, Some("self"), &BTreeSet::new())
        .expect("canonicalize refinement")
}

struct AdmittedCasBundle {
    node: StoreCasNode,
    exec_bytes: Vec<u8>,
    seal_permit: SealPermit,
    sealed: SealedExecRegion,
    npkg_bytes: Vec<u8>,
}

fn make_admitted_cas_node(
    sim_port: &mut SimulatedWxMemoryPort,
    variant_idx: usize,
    sym_name: &str,
    deps: &[([u8; 32], [u8; 32])],
    contract_id: [u8; 32],
    stack_bound_bytes: u32,
    cap_mask: u64,
) -> AdmittedCasBundle {
    let fx = CodeBindFixture::get();
    let proof = &fx.proofs[variant_idx % fx.proofs.len()];
    let code = proof.x86_code.clone();
    let dep_recs: Vec<StoreDepRecord> = deps
        .iter()
        .map(|&(dep_artifact_blake3, dep_abi_id)| StoreDepRecord {
            dep_artifact_blake3,
            dep_abi_id,
        })
        .collect();
    let spec_id = id(&format!("pvh:cas:spec:{sym_name}:{variant_idx}"));
    let abi_id = id(&format!("pvh:cas:abi:{sym_name}:{variant_idx}"));
    let syms = [NpkgV3BuildSymbol {
        name: sym_name,
        exec_offset: 0,
        size_bytes: u32::try_from(code.len()).expect("code fits u32"),
        stack_bound_bytes,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id,
        target_root: X86_ROOT,
        nld1_bytes: &proof.nld1,
    }];
    let meta = format!("{{\"sym\":\"{sym_name}\",\"variant\":{variant_idx},\"deps\":{}}}", dep_recs.len());
    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: meta.as_bytes(),
        exec_text_bytes: &code,
        payload_bytes: &code,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build real .npkg v3");

    let sv = verify_npkg_v3_structural_bytes(&npkg_bytes).expect("structural v3");
    let exec_b3 = *sv.exec_text_blake3();
    let art_b3 = *sv.artifact_blake3();
    let (stmts, bindings) = fx.x86_policy_maps(&[(
        NpkgCoreIsaProfile::X86_64Baseline.as_str(),
        sym_name,
    )]);
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &bindings,
        limits: fx.limits,
    };
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(spec_id),
        expected_exec_text_blake3: Some(exec_b3),
        expected_artifact_blake3: Some(art_b3),
    };
    let (_binding, admitted) =
        verify_npkg_v3_embed_admitted(&npkg_bytes, &auth, &policy).expect("admit real .npkg v3");
    let seal_permit = admitted.mint_seal_permit().expect("mint SealPermit");
    let sealed = seal_admitted_npkg_v3_rx(sim_port, &admitted).expect("seal admitted .npkg v3");
    let node = StoreCasNode::from_npkg_v3_admitted(&admitted, dep_recs, &[cap_mask])
        .expect("mint proof-admitted StoreCasNode");
    assert!(node.is_proof_admitted());
    AdmittedCasBundle {
        node,
        exec_bytes: code,
        seal_permit,
        sealed,
        npkg_bytes,
    }
}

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

    fn on_flush_tlb(
        &mut self,
        sealed: WxPageSlot,
        flush_witness: &IcacheFlushWitness,
        expected_code_blake3: &[u8; 32],
    ) -> Result<WxPageSlot, PvhNstoHotswapError> {
        if matches!(self.mode, ChaosFaultMode::SkipTlbFlush) {
            return Ok(sealed);
        }
        DefaultPvhWxTransitionPort.on_flush_tlb(sealed, flush_witness, expected_code_blake3)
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
    let mut sim_port = SimulatedWxMemoryPort::new(64 * 1024 * 1024);

    // 0. Negative security controls: retired `.nsto` magic & unadmitted StoreCasNode MUST fail closed!
    let mut fake_nsto = b"NSTO\x01\x00\x00\x00".to_vec();
    fake_nsto.resize(64, 0u8);
    let err_nsto = StoreCasNode::from_npkg_v3_structural_unadmitted(&fake_nsto, Vec::new(), &[])
        .expect_err("retired .nsto magic MUST fail closed");
    assert_eq!(err_nsto.kind, StoreDagErrorKind::SecondaryContainerForbidden);
    assert_eq!(err_nsto.code, E_SECONDARY_CONTAINER_FORBIDDEN);

    // Install 4-module diamond DAG bottom-up: leaf (slot 0), left (slot 1), right (slot 2), top (slot 3).
    let leaf_spec = id("pvh:spec:leaf");
    let leaf_contract_v1 = RefinementCalleeContract {
        param_types: vec![refined_u64("self <= 1024")],
        return_type: refined_u64("self <= 4096"),
        max_stack_bytes: 128,
        max_insn_bound: 100,
    };
    let leaf_cid_v1 = leaf_contract_v1.canonical_contract_id().expect("leaf cid v1");
    let leaf_v1 = make_admitted_cas_node(&mut sim_port, 0, "leaf_v1", &[], leaf_cid_v1, 128, 0x07);
    let leaf_v1_b3 = leaf_v1.node.artifact_blake3();

    // Verify unadmitted structural StoreCasNode CANNOT be installed/sealed RX!
    let unadmitted_node = StoreCasNode::from_npkg_v3_structural_unadmitted(
        &leaf_v1.npkg_bytes,
        Vec::new(),
        &[0x07],
    )
    .expect("structural unadmitted node");
    assert!(!unadmitted_node.is_proof_admitted());
    let err_unadm = disp
        .install_module(
            &PvhNstoInstallRequest {
                module_name: "unadmitted_leaf",
                spec_id: leaf_spec,
                expected_artifact_blake3: unadmitted_node.artifact_blake3(),
                base_vaddr: 0x1000_0000,
                local_insn_bound: 100,
                cas_node: &unadmitted_node,
                exec_bytes: &leaf_v1.exec_bytes,
                seal_permit: &leaf_v1.seal_permit,
                flush_witness: leaf_v1.sealed.icache_flush_witness(),
                callee_contract: None,
            },
            &mut ok_port,
        )
        .expect_err("unadmitted StoreCasNode MUST be refused before W^X RX seal");
    assert_eq!(
        err_unadm.kind,
        PvhNstoHotswapErrorKind::StoreCore(StoreDagErrorKind::UnadmittedNodeForbidden)
    );

    let r_leaf = disp
        .install_module(
            &PvhNstoInstallRequest {
                module_name: "leaf",
                spec_id: leaf_spec,
                expected_artifact_blake3: leaf_v1_b3,
                base_vaddr: 0x1000_0000,
                local_insn_bound: 100,
                cas_node: &leaf_v1.node,
                exec_bytes: &leaf_v1.exec_bytes,
                seal_permit: &leaf_v1.seal_permit,
                flush_witness: leaf_v1.sealed.icache_flush_witness(),
                callee_contract: Some(leaf_contract_v1.clone()),
            },
            &mut ok_port,
        )
        .expect("install leaf");
    assert_eq!(r_leaf.dep_slot_index(), 0);
    assert_eq!(r_leaf.wx_slot().perm(), PagePermState::RxClean);
    assert!(r_leaf.wx_slot().tlb_flushed());

    let left = make_admitted_cas_node(
        &mut sim_port,
        1,
        "left",
        &[(leaf_v1_b3, id("abi:leaf"))],
        id("pvh:cid:left"),
        64,
        0x03,
    );
    let left_b3 = left.node.artifact_blake3();
    let r_left = disp
        .install_module(
            &PvhNstoInstallRequest {
                module_name: "left",
                spec_id: id("pvh:spec:left"),
                expected_artifact_blake3: left_b3,
                base_vaddr: 0x1001_0000,
                local_insn_bound: 40,
                cas_node: &left.node,
                exec_bytes: &left.exec_bytes,
                seal_permit: &left.seal_permit,
                flush_witness: left.sealed.icache_flush_witness(),
                callee_contract: None,
            },
            &mut ok_port,
        )
        .expect("install left");
    assert_eq!(r_left.dep_slot_index(), 1);

    let right = make_admitted_cas_node(
        &mut sim_port,
        2,
        "right",
        &[(leaf_v1_b3, id("abi:leaf"))],
        id("pvh:cid:right"),
        64,
        0x03,
    );
    let right_b3 = right.node.artifact_blake3();
    let r_right = disp
        .install_module(
            &PvhNstoInstallRequest {
                module_name: "right",
                spec_id: id("pvh:spec:right"),
                expected_artifact_blake3: right_b3,
                base_vaddr: 0x1002_0000,
                local_insn_bound: 40,
                cas_node: &right.node,
                exec_bytes: &right.exec_bytes,
                seal_permit: &right.seal_permit,
                flush_witness: right.sealed.icache_flush_witness(),
                callee_contract: None,
            },
            &mut ok_port,
        )
        .expect("install right");
    assert_eq!(r_right.dep_slot_index(), 2);

    let top = make_admitted_cas_node(
        &mut sim_port,
        3,
        "top",
        &[(left_b3, id("abi:left")), (right_b3, id("abi:right"))],
        id("pvh:cid:top"),
        64,
        0x03,
    );
    let top_b3 = top.node.artifact_blake3();
    let r_top = disp
        .install_module(
            &PvhNstoInstallRequest {
                module_name: "top",
                spec_id: id("pvh:spec:top"),
                expected_artifact_blake3: top_b3,
                base_vaddr: 0x1003_0000,
                local_insn_bound: 30,
                cas_node: &top.node,
                exec_bytes: &top.exec_bytes,
                seal_permit: &top.seal_permit,
                flush_witness: top.sealed.icache_flush_witness(),
                callee_contract: None,
            },
            &mut ok_port,
        )
        .expect("install top");
    assert_eq!(r_top.dep_slot_index(), 3);

    let assert_all_slots_serving = |d: &BareMetalNstoDagDispatcher| {
        for slot in 0..4 {
            assert!(
                d.dispatch_resolve_trampoline(slot, 0).is_ok(),
                "slot {slot} must continuously serve traffic with zero downtime"
            );
        }
    };
    assert_all_slots_serving(&disp);

    // 1. Live tighter-callee hot-swap (gen 1 -> gen 2).
    let leaf_v2 = make_admitted_cas_node(&mut sim_port, 4, "leaf_v2", &[], leaf_cid_v1, 96, 0x03);
    let leaf_v2_b3 = leaf_v2.node.artifact_blake3();
    let swap_g2 = disp
        .hot_swap_tighter_callee(
            &PvhNstoHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v1_b3,
                expected_new_artifact_blake3: leaf_v2_b3,
                spec_id: leaf_spec,
                new_base_vaddr: 0x1004_0000,
                new_local_insn_bound: 80,
                new_cas_node: &leaf_v2.node,
                new_exec_bytes: &leaf_v2.exec_bytes,
                seal_permit: &leaf_v2.seal_permit,
                flush_witness: leaf_v2.sealed.icache_flush_witness(),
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

    // 2. Live zero-reproof refinement-subtyping hot-swap (gen 2 -> gen 3).
    let leaf_contract_v3 = RefinementCalleeContract {
        param_types: vec![refined_u64("self <= 4096")],
        return_type: refined_u64("self <= 1024"),
        max_stack_bytes: 64,
        max_insn_bound: 60,
    };
    let leaf_cid_v3 = leaf_contract_v3.canonical_contract_id().expect("leaf cid v3");
    let leaf_v3 = make_admitted_cas_node(&mut sim_port, 5, "leaf_v3", &[], leaf_cid_v3, 64, 0x01);
    let leaf_v3_b3 = leaf_v3.node.artifact_blake3();
    let swap_g3 = disp
        .hot_swap_with_refinement_subtyping(
            &PvhNstoSubtypeHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v2_b3,
                expected_new_artifact_blake3: leaf_v3_b3,
                spec_id: leaf_spec,
                new_base_vaddr: 0x1005_0000,
                new_local_insn_bound: 60,
                new_cas_node: &leaf_v3.node,
                new_exec_bytes: &leaf_v3.exec_bytes,
                seal_permit: &leaf_v3.seal_permit,
                flush_witness: leaf_v3.sealed.icache_flush_witness(),
                new_callee_contract: leaf_contract_v3.clone(),
            },
            &mut ok_port,
        )
        .expect("refinement subtyping gen 2 -> gen 3 must succeed zero-reproof");
    assert_eq!(swap_g3.new_active().generation(), 3);
    assert!(swap_g3.upgrade_cert_blake3().is_some());
    assert_eq!(disp.revoked_slots().len(), 2);
    assert_all_slots_serving(&disp);

    let stable_table_b3 = disp.table_blake3();
    let stable_wx = disp.slot_wx(0).expect("slot 0 wx");

    // 3. Chaos matrix: EVERY injected failure MUST roll back atomically leaving gen-3 active!
    let leaf_v4_good =
        make_admitted_cas_node(&mut sim_port, 6, "leaf_v4_good", &[], leaf_cid_v3, 64, 0x01);
    let leaf_v4_good_b3 = leaf_v4_good.node.artifact_blake3();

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
                new_cas_node: &leaf_v4_good.node,
                new_exec_bytes: &leaf_v4_good.exec_bytes,
                seal_permit: &leaf_v4_good.seal_permit,
                flush_witness: leaf_v4_good.sealed.icache_flush_witness(),
                new_callee_contract: None,
            },
            &mut ChaosPvhPort {
                mode: ChaosFaultMode::SkipTlbFlush,
            },
        )
        .expect_err("un-flushed TLB MUST fail closed");
    assert_eq!(
        err_tlb.kind,
        PvhNstoHotswapErrorKind::WxCore(WxHotswapError::TlbNotFlushed)
    );
    assert_eq!(disp.table_blake3(), stable_table_b3);
    assert_eq!(disp.slot_wx(0), Some(stable_wx));
    assert_all_slots_serving(&disp);

    // 3a-bis. Mismatched IcacheFlushWitness (from another bundle) MUST fail closed!
    let err_bad_witness = disp
        .hot_swap_tighter_callee(
            &PvhNstoHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_b3,
                expected_new_artifact_blake3: leaf_v4_good_b3,
                spec_id: leaf_spec,
                new_base_vaddr: 0x1006_0000,
                new_local_insn_bound: 50,
                new_cas_node: &leaf_v4_good.node,
                new_exec_bytes: &leaf_v4_good.exec_bytes,
                seal_permit: &leaf_v4_good.seal_permit,
                flush_witness: leaf_v3.sealed.icache_flush_witness(),
                new_callee_contract: None,
            },
            &mut ok_port,
        )
        .expect_err("mismatched IcacheFlushWitness MUST fail closed");
    assert_eq!(
        err_bad_witness.kind,
        PvhNstoHotswapErrorKind::WxCore(WxHotswapError::BytesHashMismatch)
    );
    assert_eq!(disp.table_blake3(), stable_table_b3);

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
                new_cas_node: &leaf_v4_good.node,
                new_exec_bytes: &leaf_v4_good.exec_bytes,
                seal_permit: &leaf_v4_good.seal_permit,
                flush_witness: leaf_v4_good.sealed.icache_flush_witness(),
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
                    new_cas_node: &leaf_v4_good.node,
                    new_exec_bytes: &leaf_v4_good.exec_bytes,
                    seal_permit: &leaf_v4_good.seal_permit,
                    flush_witness: leaf_v4_good.sealed.icache_flush_witness(),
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
                new_cas_node: &leaf_v4_good.node,
                new_exec_bytes: &leaf_v4_good.exec_bytes,
                seal_permit: &leaf_v4_good.seal_permit,
                flush_witness: leaf_v4_good.sealed.icache_flush_witness(),
                new_callee_contract: None,
            },
            &mut ok_port,
        )
        .expect_err("reusing revoked guard page MUST fail closed");
    assert_eq!(err_reuse.kind, PvhNstoHotswapErrorKind::RevokedRangeReuse);
    assert_eq!(disp.table_blake3(), stable_table_b3);

    // 3e. Self-eviction (`leaf'` depends on evicted `leaf_v3`) -> HotswapDepEvicted!
    let leaf_self_evict = make_admitted_cas_node(
        &mut sim_port,
        7,
        "leaf_self_evict",
        &[(leaf_v3_b3, id("abi:leaf"))],
        leaf_cid_v3,
        64,
        0x01,
    );
    let err_evict = disp
        .hot_swap_tighter_callee(
            &PvhNstoHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_b3,
                expected_new_artifact_blake3: leaf_self_evict.node.artifact_blake3(),
                spec_id: leaf_spec,
                new_base_vaddr: 0x1006_0000,
                new_local_insn_bound: 50,
                new_cas_node: &leaf_self_evict.node,
                new_exec_bytes: &leaf_self_evict.exec_bytes,
                seal_permit: &leaf_self_evict.seal_permit,
                flush_witness: leaf_self_evict.sealed.icache_flush_witness(),
                new_callee_contract: None,
            },
            &mut ok_port,
        )
        .expect_err("self-evicting hot-swap MUST fail closed");
    assert_eq!(err_evict.kind, PvhNstoHotswapErrorKind::HotswapDepEvicted);
    assert_eq!(disp.table_blake3(), stable_table_b3);

    // 3f. Cycle injection (`leaf'` depends on `top`) -> CycleDetected!
    let leaf_cycle = make_admitted_cas_node(
        &mut sim_port,
        8,
        "leaf_cycle",
        &[(top_b3, id("abi:top"))],
        leaf_cid_v3,
        64,
        0x01,
    );
    let err_cycle = disp
        .hot_swap_tighter_callee(
            &PvhNstoHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_b3,
                expected_new_artifact_blake3: leaf_cycle.node.artifact_blake3(),
                spec_id: leaf_spec,
                new_base_vaddr: 0x1006_0000,
                new_local_insn_bound: 50,
                new_cas_node: &leaf_cycle.node,
                new_exec_bytes: &leaf_cycle.exec_bytes,
                seal_permit: &leaf_cycle.seal_permit,
                flush_witness: leaf_cycle.sealed.icache_flush_witness(),
                new_callee_contract: None,
            },
            &mut ok_port,
        )
        .expect_err("cycle-introducing hot-swap MUST fail closed");
    assert_eq!(err_cycle.kind, PvhNstoHotswapErrorKind::CycleDetected);
    assert_eq!(disp.table_blake3(), stable_table_b3);

    // 3g. Loosened stack bound (128 > 64) -> HotswapStackWidened!
    let leaf_wide_stack =
        make_admitted_cas_node(&mut sim_port, 9, "leaf_wide", &[], leaf_cid_v3, 128, 0x01);
    let err_stack = disp
        .hot_swap_tighter_callee(
            &PvhNstoHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_b3,
                expected_new_artifact_blake3: leaf_wide_stack.node.artifact_blake3(),
                spec_id: leaf_spec,
                new_base_vaddr: 0x1006_0000,
                new_local_insn_bound: 50,
                new_cas_node: &leaf_wide_stack.node,
                new_exec_bytes: &leaf_wide_stack.exec_bytes,
                seal_permit: &leaf_wide_stack.seal_permit,
                flush_witness: leaf_wide_stack.sealed.icache_flush_witness(),
                new_callee_contract: None,
            },
            &mut ok_port,
        )
        .expect_err("loosened stack MUST fail closed");
    assert_eq!(
        err_stack.kind,
        PvhNstoHotswapErrorKind::StoreCore(StoreDagErrorKind::HotswapStackWidened)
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
    let leaf_weak =
        make_admitted_cas_node(&mut sim_port, 10, "leaf_weak", &[], weak_cid, 64, 0x01);
    let err_var = disp
        .hot_swap_with_refinement_subtyping(
            &PvhNstoSubtypeHotSwapRequest {
                dep_slot_index: 0,
                expected_old_artifact_blake3: leaf_v3_b3,
                expected_new_artifact_blake3: leaf_weak.node.artifact_blake3(),
                spec_id: leaf_spec,
                new_base_vaddr: 0x1006_0000,
                new_local_insn_bound: 50,
                new_cas_node: &leaf_weak.node,
                new_exec_bytes: &leaf_weak.exec_bytes,
                seal_permit: &leaf_weak.seal_permit,
                flush_witness: leaf_weak.sealed.icache_flush_witness(),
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
