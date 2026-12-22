//! Filesystem & atomic disk slot I/O integration tests for `noble-store-core`.
//! Pure digest, generation, and blob-integrity invariants are Verus-proved in
//! `crates/noble-verified-cores/src/store_core.rs`.

mod fs_slot_io_tests {
    use std::fs;
    use noble_store_core::core::*;
    use noble_store_core::fs_slot::*;
        use noble_store_core::core::{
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

mod local_disk_io_tests {
    use std::collections::BTreeMap;
    use std::fs;
    use std::path::PathBuf;
    use noble_store_core::core::*;
    use noble_store_core::fs_slot::*;
    use noble_store_core::local_disk::*;
    use noble_store_core::storage_port::*;
        use std::sync::atomic::{AtomicU64, Ordering};

    use noble_verify_core::evidence::{
        AdapterSoundnessMeta, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
        EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities, ExecutionModel,
        LeakagePolicyEvidence, LeakagePolicyKind, ProofScope, PropertyStatus, ReleaseProfile,
        ResearchEvidence, ResourceObserverKind, SpecAgreementEvidence, StackInitialStateAssumption,
        TheoremRef,
    };
    use noble_verify_core::resource_bound::{
        AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceEvidence, ResourceUnit,
    };

    use noble_store_core::core::{
        AdmissionReceipt, CalleeBindingParams, CalleeBindingRecord, CertifiedCheckerMetadata,
        ContractEntryParams, ImplBundleParams, IsaTarget, PeakStackBinding, SelectionBasis,
        SlotSelectionPolicy, SwapOutcome,
    };
    use noble_store_core::storage_port::ZeroTrustSlotController;

    static DISK_PORT_TEST_SEQ: AtomicU64 = AtomicU64::new(1);

    fn temp_store_dir(label: &str) -> PathBuf {
        let seq = DISK_PORT_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-store-port-disk-{label}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    fn mint_disk_receipt(
        bundle: &ImplBundle,
        steps: u64,
        stack_bytes: u64,
    ) -> AdmissionReceipt {
        let checker = *blake3::hash(b"disk-slot-port-checker/v1").as_bytes();
        let policy = ConsumerAdmissionPolicy::strict(checker).expect("strict policy");
        let const_dom = InputDomain::new("const", BTreeMap::new()).expect("domain");
        let step_bound = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            const_dom.clone(),
            BoundExpr::Const(steps),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::InclusiveNativeInsnCount,
            "DiskPort.step",
        )
        .expect("step bound");
        let stack_bound = ProvenBound::new(
            ResourceUnit::StackBytes,
            const_dom,
            BoundExpr::Const(stack_bytes),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::StaticPeakStackBytes,
            "DiskPort.stack",
        )
        .expect("stack bound");
        let thm = |n: &str| {
            TheoremRef::new("DiskPort", n, *blake3::hash(n.as_bytes()).as_bytes()).expect("thm")
        };
        let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
        let art_bytes = *bundle.artifact_blake3().as_bytes();
        let stmt = *blake3::hash(&[spec_bytes.as_slice(), art_bytes.as_slice()].concat()).as_bytes();
        let auth = policy.mint_verified_authority(stmt).expect("authority");
        let ev = ResearchEvidence::new(
            EvidenceIdentities {
                kernel_name: "disk_port_kernel".to_string(),
                artifact_blake3: art_bytes,
                source_ssa_blake3: *blake3::hash(b"disk_port_ssa").as_bytes(),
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
                    preservation_outside_write_footprint: PropertyStatus::Established(thm("frame")),
                    private_frame_extent: PropertyStatus::Established(thm("priv")),
                    stack_safety: PropertyStatus::Established(thm("stack")),
                    return_slot_integrity: PropertyStatus::Established(thm("retslot")),
                    region_frame_disjointness: PropertyStatus::Established(thm("disj")),
                    stack_bound: PropertyStatus::Established(stack_bound.clone()),
                },
                spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                    spec_id: spec_bytes,
                    behavioral_spec_ref: thm("spec"),
                }),
                termination: PropertyStatus::Established(thm("term")),
                execution_bound: ResourceEvidence::proven(step_bound),
                access_safety: PropertyStatus::Established(thm("access")),
                abi_restoration: PropertyStatus::Established(thm("abi")),
                leakage: Some(LeakagePolicyEvidence {
                    policy: LeakagePolicyKind::ConstantTimeFullMicroarchFence,
                    theorem_ref: thm("ct"),
                }),
            },
        )
        .expect("evidence");
        let cap = policy
            .authorize(&ev, ReleaseProfile::SecretHandlingExecution)
            .expect("authorize");
        let callee_binding = CalleeBindingRecord::new(CalleeBindingParams {
            entry_precondition: "SWEntryPreSat diskPort".to_string(),
            target_offset: 0,
            callee_bytes_blake3: bundle.artifact_blake3().clone(),
            contract_id: bundle.contract_id().clone(),
            exec_fn: "ExecStoreWorldLinked".to_string(),
            peak_stack_fn: PeakStackBinding::new("peakStackSWLinkedCalleeInclusiveFn", stack_bytes)
                .expect("peak stack"),
            transitive_deps: Vec::new(),
        })
        .expect("callee binding");
        AdmissionReceipt::from_capability(
            &cap,
            CertifiedCheckerMetadata {
                spec_id: bundle.spec_id().clone(),
                contract_id: bundle.contract_id().clone(),
                abi_id: bundle.abi_id().clone(),
                bundle_blake3: bundle.bundle_blake3().clone(),
                required_isa: bundle.isa_required(),
                proven_stack_bound: stack_bound,
                callee_binding,
                checker_summary: "disk-port-certified".to_string(),
            },
        )
        .expect("receipt")
    }

    #[test]
    fn local_offline_store_implements_slot_storage_port_with_controller() {
        let root = temp_store_dir("controller-e2e");
        let store = LocalOfflineStore::open(root.clone()).expect("open local store");

        let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"disk-port-spec"));
        let contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"disk-port-contract"));
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"disk-port-abi"));
        let contract = ContractEntry::build(ContractEntryParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            sw_import_id: SwImportIdHex::from_digest(Blake3Hex32::of_bytes(b"disk-port-sw")),
            proof_context_id: ProofContextId::from_digest(Blake3Hex32::of_bytes(b"disk-port-ctx")),
            isa_required: IsaTarget::X86_64Baseline,
            max_stack_bytes: 256,
            required_leakage_policy: Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
        })
        .expect("contract");

        let mut policy = SlotSelectionPolicy::with_stack_limit(256);
        policy.required_contract_id = Some(contract_id.clone());
        policy.required_abi_id = Some(abi_id.clone());
        policy.required_leakage_policy = Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence);

        let mut controller = ZeroTrustSlotController::with_default_layout(store, policy);
        controller.freeze_contract(&contract).expect("freeze contract on disk");
        assert_eq!(
            controller.get_contract(&contract_id).expect("read frozen contract"),
            Some(contract)
        );

        // Tampered blob rejected fail-closed before touching disk.
        let blob_bytes = b"verified-disk-blob".to_vec();
        let blob_digest = Blake3Hex32::of_bytes(&blob_bytes);
        let err = controller
            .store_blob_verified(&blob_digest, b"tampered-disk-blob")
            .expect_err("tampered blob must fail closed");
        assert!(matches!(
            err,
            StoreError::BlobDigestMismatch {
                expected: _,
                actual: _,
            }
        ));
        assert_eq!(controller.load_blob(&blob_digest).expect("not stored"), None);

        // Admit impl_v1 (100 steps) then hot-swap to impl_v2 (40 steps).
        let v1_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: 100,
            claimed_stack_bytes: 128,
            artifact_bytes: vec![0x90u8; 20],
            witness_payload: "v1".to_string(),
        })
        .expect("v1 bundle");
        let v1_rcpt = mint_disk_receipt(&v1_bundle, 100, 128);
        let out_v1 = controller
            .admit_verified_bundle(v1_bundle, v1_rcpt, None)
            .expect("install v1");
        assert!(matches!(
            out_v1,
            SwapOutcome::InstalledInitial {
                abi_id: _,
                artifact_blake3: _,
                artifact_len: 20,
                proven_step_bound_at_min: 100,
                proven_stack_bytes: 128,
                installed_receipt: _,
            }
        ));

        let v2_bytes = vec![0xc3u8; 12];
        let v2_bundle = ImplBundle::build(ImplBundleParams {
            spec_id,
            contract_id,
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Avx2,
            claimed_step_bound: 40,
            claimed_stack_bytes: 96,
            artifact_bytes: v2_bytes.clone(),
            witness_payload: "v2".to_string(),
        })
        .expect("v2 bundle");
        let v2_art = v2_bundle.artifact_blake3().clone();
        let v2_rcpt = mint_disk_receipt(&v2_bundle, 40, 96);
        let out_v2 = controller
            .admit_verified_bundle(v2_bundle, v2_rcpt, None)
            .expect("hot-swap v2");
        assert!(matches!(
            out_v2,
            SwapOutcome::HotSwapped {
                abi_id: _,
                previous_artifact: _,
                previous_artifact_len: 20,
                new_artifact: _,
                new_artifact_len: 12,
                basis: SelectionBasis::ProvenStepBoundStrictlyTighter,
                installed_receipt: _,
            }
        ));

        // Verify disk blob & crash-recovery slot integrity via AtomicFsSlotTable!
        assert_eq!(
            controller.load_blob(&v2_art).expect("load v2 blob"),
            Some(v2_bytes)
        );
        let slots_dir = controller.storage().layout().slots_dir().to_path_buf();
        let recovery = AtomicFsSlotTable::new(slots_dir)
            .expect("open slot table")
            .recover_slot_dir()
            .expect("recover slot dir");
        assert_eq!(recovery.torn_slot_files.len(), 0);
        assert_eq!(recovery.valid_committed_slots.len(), 1);
        assert_eq!(recovery.valid_committed_slots[0].abi_id, abi_id);
        assert_eq!(recovery.valid_committed_slots[0].artifact_blake3, v2_art);

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn local_offline_store_commit_slot_atomic_enforces_and_persists_slot_layout() {
        use noble_verify_core::pilot_binding::HintFragment;

        let root = temp_store_dir("slot-layout-enforced");
        let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"disk-layout-spec"));
        let contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"disk-layout-contract"));
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"disk-layout-abi"));

        let valid_bytes = vec![0x90u8; 16];
        let strict_layout = LinkedLayoutSpec {
            image_capacity_bytes: 32,
            required_alignment: 16,
            reserved_peer_intervals: vec![(32, 64)],
            optional_fragments: Some((
                vec![HintFragment {
                    offset: 0,
                    len: valid_bytes.len() as u64,
                    bytes: valid_bytes.clone(),
                    jump_targets: Vec::new(),
                }],
                0,
            )),
        };

        let mut store = LocalOfflineStore::open_with_slot_layout(root.clone(), strict_layout.clone())
            .expect("open local store with strict slot layout");
        assert_eq!(store.slot_layout(), &strict_layout);

        // 1) Oversized slot (> image_capacity_bytes = 32) rejected fail-closed by commit_slot_atomic.
        let oversized_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: 50,
            claimed_stack_bytes: 64,
            artifact_bytes: vec![0x90u8; 40],
            witness_payload: "oversized".to_string(),
        })
        .expect("oversized bundle");
        let oversized_rcpt = mint_disk_receipt(&oversized_bundle, 50, 64);
        let oversized_slot =
            VerifiedImplSlot::admit(oversized_bundle, oversized_rcpt, None).expect("admit oversized");
        let err_cap = store
            .commit_slot_atomic(oversized_slot)
            .expect_err("oversized slot must fail closed against configured slot_layout");
        assert!(matches!(
            err_cap,
            StoreError::Core(CoreError::LayoutValidationFailed {
                code: _,
                message: _,
            })
        ));

        // 2) Same-length slot whose bytes violate optional_fragments is rejected fail-closed.
        let wrong_frag_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: 50,
            claimed_stack_bytes: 64,
            artifact_bytes: vec![0xc3u8; 16],
            witness_payload: "wrong-frag".to_string(),
        })
        .expect("wrong frag bundle");
        let wrong_frag_rcpt = mint_disk_receipt(&wrong_frag_bundle, 50, 64);
        let wrong_frag_slot = VerifiedImplSlot::admit(wrong_frag_bundle, wrong_frag_rcpt, None)
            .expect("admit wrong frag");
        let err_frag = store
            .commit_slot_atomic(wrong_frag_slot)
            .expect_err("fragment-mismatched slot must fail closed against configured slot_layout");
        assert!(matches!(
            err_frag,
            StoreError::Core(CoreError::LayoutValidationFailed {
                code: _,
                message: _,
            })
        ));

        // Verify zero slot files leaked onto disk after rejected commits.
        let empty_recovery = AtomicFsSlotTable::new(store.layout().slots_dir().to_path_buf())
            .expect("open slot table")
            .recover_slot_dir()
            .expect("recover empty slot dir");
        assert_eq!(empty_recovery.valid_committed_slots.len(), 0);
        assert_eq!(empty_recovery.torn_slot_files.len(), 0);

        // 3) Valid slot satisfying strict_layout commits cleanly through ZeroTrustSlotController,
        //    and disk recovery preserves the exact layout_binding_blake3 + slot_receipt_blake3
        //    bound to `strict_layout` (distinct from a permissive `optional_fragments: None` layout).
        let mut policy = SlotSelectionPolicy::with_stack_limit(256);
        policy.required_contract_id = Some(contract_id.clone());
        policy.required_abi_id = Some(abi_id.clone());
        policy.required_leakage_policy = Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence);

        let mut controller = ZeroTrustSlotController::new(store, policy, strict_layout.clone());
        let valid_bundle = ImplBundle::build(ImplBundleParams {
            spec_id,
            contract_id,
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: 40,
            claimed_stack_bytes: 64,
            artifact_bytes: valid_bytes,
            witness_payload: "valid-strict-layout".to_string(),
        })
        .expect("valid bundle");
        let valid_rcpt = mint_disk_receipt(&valid_bundle, 40, 64);
        let reference_slot = VerifiedImplSlot::admit(valid_bundle.clone(), valid_rcpt.clone(), None)
            .expect("reference slot");
        let permissive_receipt = validate_and_bind_linked_layout(
            &reference_slot,
            &LinkedLayoutSpec::default_for_offline_slot(),
        )
        .expect("permissive reference receipt");

        let outcome = controller
            .admit_verified_bundle(valid_bundle, valid_rcpt, None)
            .expect("install valid slot under strict layout");
        assert!(matches!(
            outcome,
            SwapOutcome::InstalledInitial {
                abi_id: _,
                artifact_blake3: _,
                artifact_len: 16,
                proven_step_bound_at_min: 40,
                proven_stack_bytes: 64,
                installed_receipt: _,
            }
        ));
        let controller_receipt = controller
            .current_receipt(&abi_id)
            .expect("controller receipt installed");

        let slots_dir = controller.storage().layout().slots_dir().to_path_buf();
        let recovery = AtomicFsSlotTable::new(slots_dir)
            .expect("open slot table")
            .recover_slot_dir()
            .expect("recover committed slot");
        assert_eq!(recovery.torn_slot_files.len(), 0);
        assert_eq!(recovery.valid_committed_slots.len(), 1);
        let recovered = &recovery.valid_committed_slots[0];
        assert_eq!(
            &recovered.layout_binding_blake3,
            controller_receipt.layout_binding_blake3()
        );
        assert_eq!(
            &recovered.slot_receipt_blake3,
            controller_receipt.slot_receipt_blake3()
        );
        assert_ne!(
            &recovered.layout_binding_blake3,
            permissive_receipt.layout_binding_blake3()
        );
        assert_ne!(
            &recovered.slot_receipt_blake3,
            permissive_receipt.slot_receipt_blake3()
        );

        let _ = fs::remove_dir_all(&root);
    }
}
