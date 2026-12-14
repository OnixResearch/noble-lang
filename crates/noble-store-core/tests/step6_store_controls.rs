#![forbid(unsafe_code)]
//! Step 6 Offline Store Core Controls & Positive Verification Suite (`noble-store-core`).
//!
//! Proves all 8 mandatory negative controls fail closed even when unkeyed bundle hashes
//! are freshly recomputed, plus:
//! - Live `contract/` read/write + text-hash candidate discovery + exact semantic matching
//!   (identical bytes carrying multiple contracts/proof contexts coexist cleanly).
//! - 3-step selection (Eligibility -> `compare_bounds` / explicit zero-proof heuristic ->
//!   Linked Layout Binding + fresh artifact-bound receipt) across both `InMemorySlotTable`
//!   and `AtomicFsSlotTable`.
//! - Offline different-sized hot-swap with `ValidatedImageBinding` fragment checks and
//!   fresh artifact-bound receipt (ZERO network access, ZERO `iroh`/`tokio`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_store_core::core::{
    AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort, AuthorId, Blake3Hex32,
    CalleeBindingParams, CalleeBindingRecord, CertifiedCheckerMetadata, ContractEntry,
    ContractEntryParams, ContractId, CoreError, HeuristicBenchmark, ImplBundle,
    ImplBundleParams, InMemorySlotTable, IsaTarget, LinkedLayoutSpec, PeakStackBinding,
    ProofContextId, SelectionBasis, SemanticMatchQuery, SlotSelectionPolicy, SlotTablePort,
    SpecId, SwImportIdHex, SwapOutcome, SyncRejectionReason, TextHash, TransitiveDepBinding,
    VerifiedImplSlot, WorldStoreSyncEngine, AbiId, E_STORE_EXEC_FN_MISMATCH,
    E_STORE_INCOMPATIBLE_TRANSITIVE_DEP, E_STORE_ISA_UNSUPPORTED, E_STORE_LEAKAGE_POLICY_UNMET,
    E_STORE_STACK_CAPACITY_EXCEEDED, E_STORE_ZERO_PEAK_STACK_FN,
};
use noble_store_core::fs_slot::AtomicFsSlotTable;
use noble_store_core::local_disk::{gc_unreferenced_blobs, LocalOfflineStore};
use noble_verify_core::evidence::{
    AdapterSoundnessMeta, AdmissionCapability, CallableCalleeWitness,
    CallerVisibleMemoryObligations, ConsumerAdmissionPolicy, EntryPreconditionWitness,
    EstablishedProperties, EvidenceIdentities, ExecutionModel, LeakagePolicyEvidence, LeakagePolicyKind,
    ProofScope, PropertyStatus, ReleaseProfile, ResearchEvidence, ResourceObserverKind,
    SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef,
    E_ADMISSION_BOUND_REQUIRED, E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
};
use noble_verify_core::pilot_binding::HintFragment;
use noble_verify_core::resource_bound::{
    AccountingRule, BoundExpr, InputDomain, InputParamRange, ProvenBound, ResourceEvidence,
    ResourceUnit,
};

static TEST_SEQ: AtomicU64 = AtomicU64::new(1);

fn temp_dir(label: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-store-core-step6-{label}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn checker_digest() -> [u8; 32] {
    *blake3::hash(b"noble-step6-pinned-checker-v1").as_bytes()
}

fn strict_policy() -> ConsumerAdmissionPolicy {
    ConsumerAdmissionPolicy::strict(checker_digest()).expect("strict policy")
}

fn thm(name: &str) -> TheoremRef {
    TheoremRef::new(
        "Step6TestProof",
        name,
        *blake3::hash(name.as_bytes()).as_bytes(),
    )
    .expect("valid theorem ref")
}

fn const_domain() -> InputDomain {
    InputDomain::new("unit_const", BTreeMap::new()).expect("const domain")
}

fn linear_n_domain() -> InputDomain {
    let mut params = BTreeMap::new();
    params.insert(
        "n".to_string(),
        InputParamRange {
            min: 0,
            max: Some(1024),
        },
    );
    InputDomain::new("len_u64_le_1024", params).expect("linear domain")
}

fn const_step_bound(steps: u64, model: ExecutionModel) -> ProvenBound {
    ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        const_domain(),
        BoundExpr::Const(steps),
        model,
        AccountingRule::InclusiveNativeInsnCount,
        "Step6TestProof.step_bound_thm",
    )
    .expect("const step bound")
}

fn const_stack_bound(stack_bytes: u64, model: ExecutionModel) -> ProvenBound {
    ProvenBound::new(
        ResourceUnit::StackBytes,
        const_domain(),
        BoundExpr::Const(stack_bytes),
        model,
        AccountingRule::StaticPeakStackBytes,
        "Step6TestProof.stack_bound_thm",
    )
    .expect("const stack bound")
}

fn build_research_evidence(
    policy: &ConsumerAdmissionPolicy,
    spec_id: &SpecId,
    artifact_bytes: &[u8],
    model: ExecutionModel,
    exec_bound: ResourceEvidence,
    stack_bytes: u64,
    leakage: Option<LeakagePolicyKind>,
) -> ResearchEvidence {
    let art_b3 = *blake3::hash(artifact_bytes).as_bytes();
    let stmt_b3 = *blake3::hash(&[spec_id.as_digest().as_bytes().as_slice(), &art_b3].concat()).as_bytes();
    let authority = policy
        .mint_verified_authority(stmt_b3)
        .expect("mint consumer authority");
    let stack_b = const_stack_bound(stack_bytes, model.clone());
    let spec_bytes = *spec_id.as_digest().as_bytes();

    ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: "step6_kernel".to_string(),
            artifact_blake3: art_b3,
            source_ssa_blake3: *blake3::hash(b"step6_kernel_ssa").as_bytes(),
            spec_id: Some(spec_bytes),
            checker_digest: checker_digest(),
            statement_authority: authority,
        },
        model,
        ProofScope::UnboundedSymbolic,
        AdapterSoundnessMeta {
            stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
            entry_precondition: EntryPreconditionWitness::Inhabited(thm("entry_nonvacuous")),
            resource_observer: ResourceObserverKind::ConcreteComputable,
        },
        EstablishedProperties {
            return_value: PropertyStatus::Established(thm("ret_val")),
            final_memory: CallerVisibleMemoryObligations {
                output_bytes_match_source: PropertyStatus::Established(thm("out_bytes")),
                preservation_outside_write_footprint: PropertyStatus::Established(thm("frame_pres")),
                private_frame_extent: PropertyStatus::Established(thm("priv_frame")),
                stack_safety: PropertyStatus::Established(thm("stack_safe")),
                return_slot_integrity: PropertyStatus::Established(thm("ret_slot")),
                region_frame_disjointness: PropertyStatus::Established(thm("reg_disj")),
                stack_bound: PropertyStatus::Established(stack_b),
            },
            spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                spec_id: spec_bytes,
                behavioral_spec_ref: thm("spec_agree"),
            }),
            termination: PropertyStatus::Established(thm("terminates")),
            execution_bound: exec_bound,
            access_safety: PropertyStatus::Established(thm("access_safe")),
            abi_restoration: PropertyStatus::Established(thm("abi_restore")),
            leakage: leakage.map(|kind| LeakagePolicyEvidence {
                policy: kind,
                theorem_ref: thm("ct_leakage"),
            }),
        },
    )
    .expect("construct research evidence")
}

struct MintReceiptSpec<'a> {
    spec_id: SpecId,
    contract_id: ContractId,
    abi_id: AbiId,
    isa_required: IsaTarget,
    step_bound: ProvenBound,
    stack_bytes: u64,
    exec_fn: &'a str,
    transitive_deps: Vec<TransitiveDepBinding>,
    leakage: Option<LeakagePolicyKind>,
}

fn mint_certified_receipt(bundle: &ImplBundle, spec: MintReceiptSpec<'_>) -> AdmissionReceipt {
    let MintReceiptSpec {
        spec_id,
        contract_id,
        abi_id,
        isa_required,
        step_bound,
        stack_bytes,
        exec_fn,
        transitive_deps,
        leakage,
    } = spec;
    let policy = strict_policy();
    let model = step_bound.execution_model().clone();
    let ev = build_research_evidence(
        &policy,
        &spec_id,
        bundle.artifact_bytes(),
        model.clone(),
        ResourceEvidence::proven(step_bound),
        stack_bytes,
        leakage,
    );
    let profile = if leakage.is_some() {
        ReleaseProfile::SecretHandlingExecution
    } else {
        ReleaseProfile::CallableCallee
    };
    let cap: AdmissionCapability = policy.authorize(&ev, profile).expect("authorize capability");
    let callee_binding = CalleeBindingRecord::new(CalleeBindingParams {
        entry_precondition: "SWEntryPreSat probeEntryPre".to_string(),
        target_offset: 0,
        callee_bytes_blake3: bundle.artifact_blake3().clone(),
        contract_id: contract_id.clone(),
        exec_fn: exec_fn.to_string(),
        peak_stack_fn: PeakStackBinding::new("peakStackSWLinkedCalleeInclusiveFn", stack_bytes)
            .expect("valid peak stack"),
        transitive_deps,
    })
    .expect("valid callee binding");
    AdmissionReceipt::from_capability(
        &cap,
        CertifiedCheckerMetadata {
            spec_id,
            contract_id,
            abi_id,
            bundle_blake3: bundle.bundle_blake3().clone(),
            required_isa: isa_required,
            proven_stack_bound: const_stack_bound(stack_bytes, model),
            callee_binding,
            checker_summary: "step6-real-capability-certified".to_string(),
        },
    )
    .expect("mint admission receipt from capability")
}

fn ids() -> (SpecId, ContractId, AbiId) {
    (
        SpecId::from_digest(Blake3Hex32::of_bytes(b"step6-spec")),
        ContractId::from_digest(Blake3Hex32::of_bytes(b"step6-contract")),
        AbiId::from_digest(Blake3Hex32::of_bytes(b"step6-abi")),
    )
}

// ---------------------------------------------------------------------------
// Negative Control 1: Same artifact & proof with smaller claimed stack or step bound
// ---------------------------------------------------------------------------
#[test]
fn neg1_smaller_claimed_stack_or_step_bound_rejected_even_with_recomputed_hashes() {
    let (spec_id, contract_id, abi_id) = ids();
    let bytes = vec![0x48, 0x31, 0xc0, 0xc3]; // xor rax, rax; ret

    // Recompute valid bundle hashes with smaller claimed stack (32 < proven 128).
    let low_stack_bundle = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 50,
        claimed_stack_bytes: 32,
        artifact_bytes: bytes.clone(),
        witness_payload: "{}".to_string(),
    })
    .expect("recomputed bundle hashes valid");
    let receipt_stack = mint_certified_receipt(&low_stack_bundle, MintReceiptSpec {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        step_bound: const_step_bound(50, ExecutionModel::X86_64StoreWorld),
        stack_bytes: 128,
        exec_fn: "ExecStoreWorldLinked",
        transitive_deps: Vec::new(),
        leakage: None,
    });
    let err_stack = VerifiedImplSlot::admit(low_stack_bundle, receipt_stack, None)
        .expect_err("claimed stack < proven stack MUST be rejected");
    assert_eq!(
        err_stack,
        SyncRejectionReason::ClaimBelowProven {
            field: "stack_bytes",
            claimed: 32,
            proven: 128,
        }
    );

    // Recompute valid bundle hashes with smaller claimed step bound (10 < proven 50).
    let low_step_bundle = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 10,
        claimed_stack_bytes: 128,
        artifact_bytes: bytes,
        witness_payload: "{}".to_string(),
    })
    .expect("recomputed bundle hashes valid");
    let receipt_step = mint_certified_receipt(&low_step_bundle, MintReceiptSpec {
        spec_id,
        contract_id,
        abi_id,
        isa_required: IsaTarget::X86_64Baseline,
        step_bound: const_step_bound(50, ExecutionModel::X86_64StoreWorld),
        stack_bytes: 128,
        exec_fn: "ExecStoreWorldLinked",
        transitive_deps: Vec::new(),
        leakage: None,
    });
    let err_step = VerifiedImplSlot::admit(low_step_bundle, receipt_step, None)
        .expect_err("claimed step bound < proven step bound MUST be rejected");
    assert_eq!(
        err_step,
        SyncRejectionReason::ClaimBelowProven {
            field: "step_bound",
            claimed: 10,
            proven: 50,
        }
    );
}

// ---------------------------------------------------------------------------
// Negative Control 2: Same artifact with different ABI or contract
// ---------------------------------------------------------------------------
#[test]
fn neg2_different_abi_or_contract_rejected_even_with_recomputed_hashes() {
    let (spec_id, contract_a, abi_a) = ids();
    let contract_b = ContractId::from_digest(Blake3Hex32::of_bytes(b"step6-contract-B"));
    let abi_b = AbiId::from_digest(Blake3Hex32::of_bytes(b"step6-abi-B"));
    let bytes = vec![0x48, 0x31, 0xc0, 0xc3];

    let bundle_a = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_a.clone(),
        abi_id: abi_a.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 20,
        claimed_stack_bytes: 64,
        artifact_bytes: bytes.clone(),
        witness_payload: "{}".to_string(),
    })
    .expect("bundle A");

    // Recompute valid hashes under contract_b, present receipt certified for contract_a.
    let bundle_wrong_contract = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_b,
        abi_id: abi_a.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 20,
        claimed_stack_bytes: 64,
        artifact_bytes: bytes.clone(),
        witness_payload: "{}".to_string(),
    })
    .expect("bundle wrong contract");
    let receipt_for_a = mint_certified_receipt(&bundle_a, MintReceiptSpec {
        spec_id: spec_id.clone(),
        contract_id: contract_a.clone(),
        abi_id: abi_a.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        step_bound: const_step_bound(20, ExecutionModel::X86_64StoreWorld),
        stack_bytes: 64,
        exec_fn: "ExecStoreWorldLinked",
        transitive_deps: Vec::new(),
        leakage: None,
    });
    let err_contract = VerifiedImplSlot::admit(bundle_wrong_contract, receipt_for_a.clone(), None)
        .expect_err("different contract_id MUST be rejected");
    assert_eq!(
        err_contract,
        SyncRejectionReason::ReceiptBindingMismatch {
            field: "contract_id",
        }
    );

    // Recompute valid hashes under abi_b, present receipt certified for abi_a.
    let bundle_wrong_abi = ImplBundle::build(ImplBundleParams {
        spec_id,
        contract_id: contract_a,
        abi_id: abi_b,
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 20,
        claimed_stack_bytes: 64,
        artifact_bytes: bytes,
        witness_payload: "{}".to_string(),
    })
    .expect("bundle wrong abi");
    let err_abi = VerifiedImplSlot::admit(bundle_wrong_abi, receipt_for_a, None)
        .expect_err("different abi_id MUST be rejected");
    assert_eq!(
        err_abi,
        SyncRejectionReason::ReceiptBindingMismatch { field: "abi_id" }
    );
}

// ---------------------------------------------------------------------------
// Negative Control 3: Valid theorem about the wrong execution function (`exec_fn`)
// ---------------------------------------------------------------------------
#[test]
fn neg3_wrong_exec_fn_rejected_fail_closed() {
    let (spec_id, contract_id, abi_id) = ids();
    let bytes = vec![0x48, 0x31, 0xc0, 0xc3];
    let bundle = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 20,
        claimed_stack_bytes: 64,
        artifact_bytes: bytes,
        witness_payload: "{}".to_string(),
    })
    .expect("bundle");

    let policy = strict_policy();
    let ev = build_research_evidence(
        &policy,
        &spec_id,
        bundle.artifact_bytes(),
        ExecutionModel::X86_64StoreWorld,
        ResourceEvidence::proven(const_step_bound(20, ExecutionModel::X86_64StoreWorld)),
        64,
        None,
    );
    let cap = policy
        .authorize(&ev, ReleaseProfile::CallableCallee)
        .expect("valid cap");

    // Wrong exec_fn (`ExecFakeUnlinked` instead of `ExecStoreWorldLinked`) MUST fail closed!
    let wrong_binding = CalleeBindingRecord::new(CalleeBindingParams {
        entry_precondition: "SWEntryPreSat".to_string(),
        target_offset: 0,
        callee_bytes_blake3: bundle.artifact_blake3().clone(),
        contract_id: contract_id.clone(),
        exec_fn: "ExecFakeUnlinked".to_string(),
        peak_stack_fn: PeakStackBinding::new("peakStackReal", 64).expect("peak stack"),
        transitive_deps: Vec::new(),
    })
    .expect("binding constructed");

    let err = AdmissionReceipt::from_capability(
        &cap,
        CertifiedCheckerMetadata {
            spec_id,
            contract_id,
            abi_id,
            bundle_blake3: bundle.bundle_blake3().clone(),
            required_isa: IsaTarget::X86_64Baseline,
            proven_stack_bound: const_stack_bound(64, ExecutionModel::X86_64StoreWorld),
            callee_binding: wrong_binding,
            checker_summary: "wrong-exec-fn".to_string(),
        },
    )
    .expect_err("wrong exec_fn MUST fail closed");
    assert!(
        matches!(err, CoreError::AdmissionViolation { code, .. } if code == E_STORE_EXEC_FN_MISMATCH),
        "expected E_STORE_EXEC_FN_MISMATCH, got {err}"
    );
}

// ---------------------------------------------------------------------------
// Negative Control 4: Fake peak-stack function returning zero (`peak_stack_fn == 0`)
// ---------------------------------------------------------------------------
#[test]
fn neg4_fake_zero_peak_stack_fn_rejected_fail_closed() {
    let err = PeakStackBinding::new("fun _ => 0", 0)
        .expect_err("zero peak_stack_fn MUST fail closed");
    assert!(
        matches!(err, CoreError::AdmissionViolation { code, .. } if code == E_STORE_ZERO_PEAK_STACK_FN),
        "expected E_STORE_ZERO_PEAK_STACK_FN, got {err}"
    );

    let err_max = PeakStackBinding::new("sentinel_peak", u64::MAX)
        .expect_err("u64::MAX sentinel peak_stack_fn MUST fail closed");
    assert!(
        matches!(err_max, CoreError::AdmissionViolation { code, .. } if code == E_STORE_ZERO_PEAK_STACK_FN),
        "expected E_STORE_ZERO_PEAK_STACK_FN, got {err_max}"
    );
}

// ---------------------------------------------------------------------------
// Negative Control 5: Correct direct callee with incompatible transitive dependency
// ---------------------------------------------------------------------------
#[test]
fn neg5_incompatible_transitive_dependency_rejected_fail_closed() {
    let (spec_id, contract_id, abi_id) = ids();
    let bytes = vec![0x48, 0x31, 0xc0, 0xc3];

    // Case 5a: Transitive dep has incompatible contract -> rejected at CalleeBindingRecord::new!
    let bad_contract_dep = TransitiveDepBinding {
        contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(b"dep-contract")),
        abi_id: AbiId::from_digest(Blake3Hex32::of_bytes(b"dep-abi")),
        isa_required: IsaTarget::X86_64Baseline,
        execution_model: ExecutionModel::X86_64StoreWorld,
        exec_fn: "ExecStoreWorldLinked".to_string(),
        peak_stack_bytes: 32,
        contract_compatible: false,
    };
    let err = CalleeBindingRecord::new(CalleeBindingParams {
        entry_precondition: "SWEntryPreSat".to_string(),
        target_offset: 0,
        callee_bytes_blake3: Blake3Hex32::of_bytes(&bytes),
        contract_id: contract_id.clone(),
        exec_fn: "ExecStoreWorldLinked".to_string(),
        peak_stack_fn: PeakStackBinding::new("peakStackFn", 64).expect("peak"),
        transitive_deps: vec![bad_contract_dep],
    })
    .expect_err("incompatible transitive dep contract MUST fail closed");
    assert!(
        matches!(err, CoreError::AdmissionViolation { code, .. } if code == E_STORE_INCOMPATIBLE_TRANSITIVE_DEP),
        "expected E_STORE_INCOMPATIBLE_TRANSITIVE_DEP, got {err}"
    );

    // Case 5b: Transitive dep requires AVX-512 while caller host policy supports baseline only!
    let avx512_dep = TransitiveDepBinding {
        contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(b"dep-avx512-contract")),
        abi_id: AbiId::from_digest(Blake3Hex32::of_bytes(b"dep-avx512-abi")),
        isa_required: IsaTarget::X86_64Avx512,
        execution_model: ExecutionModel::X86_64StoreWorld,
        exec_fn: "ExecStoreWorldLinked".to_string(),
        peak_stack_bytes: 32,
        contract_compatible: true,
    };
    let bundle = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 40,
        claimed_stack_bytes: 64,
        artifact_bytes: bytes,
        witness_payload: "{}".to_string(),
    })
    .expect("bundle");
    let receipt = mint_certified_receipt(&bundle, MintReceiptSpec {
        spec_id,
        contract_id,
        abi_id,
        isa_required: IsaTarget::X86_64Baseline,
        step_bound: const_step_bound(40, ExecutionModel::X86_64StoreWorld),
        stack_bytes: 64,
        exec_fn: "ExecStoreWorldLinked",
        transitive_deps: vec![avx512_dep],
        leakage: None,
    });
    let slot = VerifiedImplSlot::admit(bundle, receipt, None).expect("direct slot admitted");

    let mut baseline_only_policy = SlotSelectionPolicy::with_stack_limit(256);
    baseline_only_policy.supported_isas = BTreeSet::from([IsaTarget::X86_64Baseline]);
    let mut table =
        InMemorySlotTable::with_policy(baseline_only_policy, LinkedLayoutSpec::default_for_offline_slot());
    let install_err = table
        .install_or_swap(slot)
        .expect_err("baseline host MUST reject direct baseline callee with AVX-512 transitive dep");
    assert!(
        matches!(
            install_err,
            CoreError::EligibilityRejected(ref rej) if rej.code == E_STORE_INCOMPATIBLE_TRANSITIVE_DEP
        ),
        "expected E_STORE_INCOMPATIBLE_TRANSITIVE_DEP, got {install_err}"
    );
}

// ---------------------------------------------------------------------------
// Negative Control 6 (Core): Bound-free valid artifact yields ResearchOnly, refused from slot
// ---------------------------------------------------------------------------
#[test]
fn neg6_core_bound_free_evidence_refused_from_slot_admission() {
    let (spec_id, contract_id, abi_id) = ids();
    let bytes = vec![0x48, 0x31, 0xc0, 0xc3];
    let bundle = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id,
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 10,
        claimed_stack_bytes: 64,
        artifact_bytes: bytes,
        witness_payload: "{}".to_string(),
    })
    .expect("bundle");

    struct BoundFreeVerifier {
        spec_id: SpecId,
    }
    impl AdmissionVerifierPort for BoundFreeVerifier {
        fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
            let policy = strict_policy();
            let ev = build_research_evidence(
                &policy,
                &self.spec_id,
                bundle.artifact_bytes(),
                ExecutionModel::X86_64StoreWorld,
                ResourceEvidence::NotEstablished,
                64,
                None,
            );
            let err = policy
                .authorize(&ev, ReleaseProfile::CallableCallee)
                .expect_err("bound-free evidence MUST fail authorize");
            assert_eq!(err.code, E_ADMISSION_BOUND_REQUIRED);
            AdmissionVerdict::ResearchOnly {
                code: err.code.to_string(),
                reason: err.message,
                evidence: Box::new(ev),
            }
        }
    }

    let mut engine = WorldStoreSyncEngine::new();
    engine.subscribe(abi_id.clone());
    let mut table = InMemorySlotTable::new();
    let err = engine
        .verify_and_admit_bundle(bundle, &BoundFreeVerifier { spec_id }, &mut table)
        .expect_err("ResearchOnly verdict MUST be refused from slot admission");
    assert!(
        matches!(err, SyncRejectionReason::ResearchEvidenceOnly { ref code, .. } if code == E_ADMISSION_BOUND_REQUIRED),
        "expected ResearchEvidenceOnly(E_ADMISSION_BOUND_REQUIRED), got {err:?}"
    );
    assert!(table.current_slot(&abi_id).is_none());
}

// ---------------------------------------------------------------------------
// Negative Control 7: Model-only artifact (`NobleRegionMachine`) rejected
// ---------------------------------------------------------------------------
#[test]
fn neg7_model_only_noble_region_machine_rejected_from_slot_and_callee() {
    let (spec_id, _contract_id, _abi_id) = ids();
    let bytes = vec![0x48, 0x31, 0xc0, 0xc3];
    let policy = strict_policy();
    let ev = build_research_evidence(
        &policy,
        &spec_id,
        &bytes,
        ExecutionModel::NobleRegionMachine,
        ResourceEvidence::proven(const_step_bound(12, ExecutionModel::NobleRegionMachine)),
        64,
        None,
    );
    for profile in [
        ReleaseProfile::CompilationVerified,
        ReleaseProfile::SpecVerified,
        ReleaseProfile::CallableCallee,
        ReleaseProfile::SecretHandlingExecution,
    ] {
        let err = policy
            .authorize(&ev, profile)
            .expect_err("NobleRegionMachine MUST fail authorize on every profile");
        assert_eq!(err.code, E_ADMISSION_MODEL_ONLY_NOT_ADMITTED);
    }
    // Because no AdmissionCapability exists, neither AdmissionReceipt::from_capability nor
    // CallableCalleeWitness::from_capability can even be constructed for a model-only artifact.
    let _type_proof: fn(&AdmissionCapability) -> Result<CallableCalleeWitness, _> =
        CallableCalleeWitness::from_capability;
}

// ---------------------------------------------------------------------------
// Negative Control 8: Lower step bound with unmet stack requirement NEVER beats eligible slot
// ---------------------------------------------------------------------------
#[test]
fn neg8_lower_step_bound_with_unmet_stack_never_preferred_in_memory_or_fs() {
    let (spec_id, contract_id, abi_id) = ids();
    let dir = temp_dir("neg8-stack-cap");

    let eligible_bytes = vec![0x48, 0x31, 0xc0, 0xc3];
    let eligible_bundle = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 100,
        claimed_stack_bytes: 128,
        artifact_bytes: eligible_bytes,
        witness_payload: "{}".to_string(),
    })
    .expect("eligible bundle");
    let eligible_receipt = mint_certified_receipt(&eligible_bundle, MintReceiptSpec {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        step_bound: const_step_bound(100, ExecutionModel::X86_64StoreWorld),
        stack_bytes: 128,
        exec_fn: "ExecStoreWorldLinked",
        transitive_deps: Vec::new(),
        leakage: None,
    });
    let eligible_slot = VerifiedImplSlot::admit(eligible_bundle.clone(), eligible_receipt, None)
        .expect("eligible slot");

    // Faster candidate (step=10 < 100) but stack=512 > caller's max_stack_bytes=256!
    let over_stack_bytes = vec![0x31, 0xc0, 0xc3];
    let over_stack_bundle = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 10,
        claimed_stack_bytes: 512,
        artifact_bytes: over_stack_bytes,
        witness_payload: "{}".to_string(),
    })
    .expect("over-stack bundle");
    let over_stack_receipt = mint_certified_receipt(&over_stack_bundle, MintReceiptSpec {
        spec_id,
        contract_id,
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        step_bound: const_step_bound(10, ExecutionModel::X86_64StoreWorld),
        stack_bytes: 512,
        exec_fn: "ExecStoreWorldLinked",
        transitive_deps: Vec::new(),
        leakage: None,
    });
    let over_stack_slot =
        VerifiedImplSlot::admit(over_stack_bundle, over_stack_receipt, None).expect("admit slot");

    let policy = SlotSelectionPolicy::with_stack_limit(256);

    // Check InMemorySlotTable:
    let mut mem_table =
        InMemorySlotTable::with_policy(policy.clone(), LinkedLayoutSpec::default_for_offline_slot());
    assert!(matches!(
        mem_table.install_or_swap(eligible_slot.clone()).expect("install eligible"),
        SwapOutcome::InstalledInitial { .. }
    ));
    let mem_err = mem_table
        .install_or_swap(over_stack_slot.clone())
        .expect_err("lower step bound with unmet stack MUST fail closed in InMemorySlotTable");
    assert!(
        matches!(
            mem_err,
            CoreError::EligibilityRejected(ref rej) if rej.code == E_STORE_STACK_CAPACITY_EXCEEDED
        ),
        "expected E_STORE_STACK_CAPACITY_EXCEEDED, got {mem_err}"
    );
    assert_eq!(
        mem_table.current_slot(&abi_id).unwrap().artifact_blake3(),
        eligible_bundle.artifact_blake3()
    );

    // Check AtomicFsSlotTable:
    let mut fs_table = AtomicFsSlotTable::with_policy(
        dir.join("slots"),
        policy,
        LinkedLayoutSpec::default_for_offline_slot(),
    )
    .expect("fs table");
    assert!(matches!(
        fs_table.install_or_swap(eligible_slot).expect("install eligible on fs"),
        SwapOutcome::InstalledInitial { .. }
    ));
    let fs_err = fs_table
        .install_or_swap(over_stack_slot)
        .expect_err("lower step bound with unmet stack MUST fail closed in AtomicFsSlotTable");
    assert!(
        matches!(
            fs_err,
            CoreError::EligibilityRejected(ref rej) if rej.code == E_STORE_STACK_CAPACITY_EXCEEDED
        ),
        "expected E_STORE_STACK_CAPACITY_EXCEEDED on fs, got {fs_err}"
    );
    assert_eq!(
        fs_table.current_slot(&abi_id).unwrap().artifact_blake3(),
        eligible_bundle.artifact_blake3()
    );

    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// Live `contract/` entries + Text-Hash Discovery + Exact Semantic Matching
// ---------------------------------------------------------------------------
#[test]
fn live_contract_dir_and_text_hash_discovery_distinguish_multiple_contracts_on_identical_bytes() {
    let dir = temp_dir("contract-discovery");
    let store = LocalOfflineStore::open(dir.clone()).expect("open offline store");
    let author = AuthorId::parse("offline-builder").expect("author");

    let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"shared-spec"));
    let contract_1 = ContractId::from_digest(Blake3Hex32::of_bytes(b"contract-public"));
    let contract_2 = ContractId::from_digest(Blake3Hex32::of_bytes(b"contract-ct-secret"));
    let abi_1 = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-public"));
    let abi_2 = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-ct-secret"));
    let sw_1 = SwImportIdHex::from_digest(Blake3Hex32::of_bytes(b"sw-import-1"));
    let sw_2 = SwImportIdHex::from_digest(Blake3Hex32::of_bytes(b"sw-import-2"));
    let ctx_1 = ProofContextId::from_digest(Blake3Hex32::of_bytes(b"ctx-storeworld"));
    let ctx_2 = ProofContextId::from_digest(Blake3Hex32::of_bytes(b"ctx-storeworld-ct"));

    // 1. Write two live `contract/` entries and verify on-disk persistence & round-trip read!
    let c_entry_1 = ContractEntry::build(ContractEntryParams {
        spec_id: spec_id.clone(),
        contract_id: contract_1.clone(),
        abi_id: abi_1.clone(),
        sw_import_id: sw_1.clone(),
        proof_context_id: ctx_1.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        max_stack_bytes: 128,
        required_leakage_policy: None,
    })
    .expect("contract entry 1");
    let c_entry_2 = ContractEntry::build(ContractEntryParams {
        spec_id: spec_id.clone(),
        contract_id: contract_2.clone(),
        abi_id: abi_2.clone(),
        sw_import_id: sw_2.clone(),
        proof_context_id: ctx_2.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        max_stack_bytes: 128,
        required_leakage_policy: Some(LeakagePolicyKind::ConstantTimeControlAndAddress),
    })
    .expect("contract entry 2");

    store.write_contract(author.clone(), &c_entry_1).expect("write contract 1");
    store.write_contract(author.clone(), &c_entry_2).expect("write contract 2");

    assert_eq!(
        store.read_contract(&spec_id, &contract_1).expect("read c1"),
        Some(c_entry_1.clone())
    );
    assert_eq!(
        store.read_contract(&spec_id, &contract_2).expect("read c2"),
        Some(c_entry_2.clone())
    );
    assert_eq!(store.list_contracts().expect("list contracts").len(), 2);

    // 2. Store IDENTICAL executable bytes under TWO different contracts/proof contexts!
    let identical_bytes = vec![0x48, 0x89, 0xf8, 0xc3]; // mov rax, rdi; ret
    let shared_text_hash = TextHash::of_bytes(&identical_bytes);
    let b1 = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_1.clone(),
        abi_id: abi_1.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 12,
        claimed_stack_bytes: 64,
        artifact_bytes: identical_bytes.clone(),
        witness_payload: "{\"ctx\":1}".to_string(),
    })
    .expect("b1");
    let b2 = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_2.clone(),
        abi_id: abi_2.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 12,
        claimed_stack_bytes: 64,
        artifact_bytes: identical_bytes,
        witness_payload: "{\"ctx\":2}".to_string(),
    })
    .expect("b2");

    store
        .write_impl_candidate(author.clone(), &b1, sw_1.clone(), ctx_1.clone())
        .expect("write candidate 1");
    store
        .write_impl_candidate(author, &b2, sw_2.clone(), ctx_2.clone())
        .expect("write candidate 2");

    // Text-hash lookup is strictly CANDIDATE DISCOVERY -> returns BOTH entries!
    let discovered = store
        .discover_candidates_by_text_hash(&shared_text_hash)
        .expect("discover by text hash");
    assert_eq!(discovered.len(), 2, "identical bytes under 2 contracts must coexist");

    // Exact semantic matching picks ONLY the matching contract/proof context!
    let (c1_ref, resolved_b1) = store
        .resolve_semantic_candidate(
            &shared_text_hash,
            &SemanticMatchQuery {
                sw_import_id: sw_1.clone(),
                contract_id: contract_1.clone(),
                abi_id: abi_1.clone(),
                proof_context_id: ctx_1,
            },
        )
        .expect("resolve 1")
        .expect("must find candidate 1");
    assert_eq!(c1_ref.contract_id, contract_1);
    assert_eq!(resolved_b1.witness_payload(), "{\"ctx\":1}");

    let (c2_ref, resolved_b2) = store
        .resolve_semantic_candidate(
            &shared_text_hash,
            &SemanticMatchQuery {
                sw_import_id: sw_2,
                contract_id: contract_2.clone(),
                abi_id: abi_2.clone(),
                proof_context_id: ctx_2.clone(),
            },
        )
        .expect("resolve 2")
        .expect("must find candidate 2");
    assert_eq!(c2_ref.contract_id, contract_2);
    assert_eq!(resolved_b2.witness_payload(), "{\"ctx\":2}");

    // Cross-query (sw_1 with contract_2) MUST return None!
    let cross = store
        .resolve_semantic_candidate(
            &shared_text_hash,
            &SemanticMatchQuery {
                sw_import_id: sw_1,
                contract_id: contract_2,
                abi_id: abi_2,
                proof_context_id: ctx_2,
            },
        )
        .expect("cross query");
    assert!(cross.is_none(), "mismatched semantic query MUST NOT cross-match");

    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// 3-Step Selection: Symbolic compare_bounds, Crossing + Explicit Heuristic, Leakage & ISA
// ---------------------------------------------------------------------------
#[test]
fn three_step_selection_compare_bounds_crossing_heuristic_and_policy_gates() {
    let (spec_id, contract_id, abi_id) = ids();
    let domain = linear_n_domain();

    let mut pt0 = BTreeMap::new();
    pt0.insert("n".to_string(), 0);
    let mut pt100 = BTreeMap::new();
    pt100.insert("n".to_string(), 100);

    // Bound A: 4*n + 16; Bound B (strictly tighter): 2*n + 8; Bound C (crossing): 10*n + 2 vs 2*n + 100.
    let bound_slow = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        domain.clone(),
        BoundExpr::Linear {
            coeff: 4,
            var: "n".to_string(),
            offset: 16,
        },
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::InclusiveNativeInsnCount,
        "Step6.slow",
    )
    .expect("slow bound");
    let bound_fast = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        domain.clone(),
        BoundExpr::Linear {
            coeff: 2,
            var: "n".to_string(),
            offset: 8,
        },
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::InclusiveNativeInsnCount,
        "Step6.fast",
    )
    .expect("fast bound");
    let bound_crossing = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        domain.clone(),
        BoundExpr::Linear {
            coeff: 1,
            var: "n".to_string(),
            offset: 64,
        },
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::InclusiveNativeInsnCount,
        "Step6.crossing",
    )
    .expect("crossing bound");

    let b_slow = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 16,
        claimed_stack_bytes: 64,
        artifact_bytes: vec![0x90, 0x48, 0x31, 0xc0, 0xc3],
        witness_payload: "slow".to_string(),
    })
    .expect("b_slow");
    let b_fast = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 8,
        claimed_stack_bytes: 64,
        artifact_bytes: vec![0x48, 0x31, 0xc0, 0xc3],
        witness_payload: "fast".to_string(),
    })
    .expect("b_fast");
    let b_cross = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 64,
        claimed_stack_bytes: 64,
        artifact_bytes: vec![0x31, 0xc0, 0xc3],
        witness_payload: "cross".to_string(),
    })
    .expect("b_cross");

    let slot_slow = VerifiedImplSlot::admit(
        b_slow.clone(),
        mint_certified_receipt(&b_slow, MintReceiptSpec {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        step_bound: bound_slow,
        stack_bytes: 64,
        exec_fn: "ExecStoreWorldLinked",
        transitive_deps: Vec::new(),
        leakage: Some(LeakagePolicyKind::ConstantTimeControlAndAddress),
    }),
        Some(HeuristicBenchmark::new("zen5-bench-slow", 900).unwrap()),
    )
    .unwrap();
    let slot_fast = VerifiedImplSlot::admit(
        b_fast.clone(),
        mint_certified_receipt(&b_fast, MintReceiptSpec {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        step_bound: bound_fast,
        stack_bytes: 64,
        exec_fn: "ExecStoreWorldLinked",
        transitive_deps: Vec::new(),
        leakage: Some(LeakagePolicyKind::ConstantTimeControlAndAddress),
    }),
        Some(HeuristicBenchmark::new("zen5-bench-fast", 400).unwrap()),
    )
    .unwrap();
    let slot_cross = VerifiedImplSlot::admit(
        b_cross.clone(),
        mint_certified_receipt(&b_cross, MintReceiptSpec {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        step_bound: bound_crossing,
        stack_bytes: 64,
        exec_fn: "ExecStoreWorldLinked",
        transitive_deps: Vec::new(),
        leakage: Some(LeakagePolicyKind::ConstantTimeControlAndAddress),
    }),
        Some(HeuristicBenchmark::new("zen5-bench-cross", 150).unwrap()),
    )
    .unwrap();

    let mut policy = SlotSelectionPolicy::with_stack_limit(256);
    policy.required_domain = Some(domain);
    policy.comparison_points = vec![pt0, pt100];
    policy.required_leakage_policy = Some(LeakagePolicyKind::ConstantTimeControlAndAddress);
    policy.allow_heuristic_tiebreak = false;

    let mut table =
        InMemorySlotTable::with_policy(policy.clone(), LinkedLayoutSpec::default_for_offline_slot());

    // Install slow -> hot-swap to strictly tighter fast via compare_bounds!
    assert!(matches!(
        table.install_or_swap(slot_slow).unwrap(),
        SwapOutcome::InstalledInitial { .. }
    ));
    let swap = table.install_or_swap(slot_fast).unwrap();
    assert!(matches!(
        swap,
        SwapOutcome::HotSwapped {
            basis: SelectionBasis::ProvenStepBoundStrictlyTighter,
            ..
        }
    ));

    // Crossing bound with allow_heuristic_tiebreak=false -> MUST retain current!
    let retained = table.install_or_swap(slot_cross.clone()).unwrap();
    assert!(matches!(retained, SwapOutcome::RetainedCurrent { .. }));

    // Enable explicit heuristic tie-break -> swaps with explicitly labelled grants_zero_proof=true!
    policy.allow_heuristic_tiebreak = true;
    table.set_policy(policy);
    let heur_swap = table.install_or_swap(slot_cross).unwrap();
    assert!(matches!(
        heur_swap,
        SwapOutcome::HotSwapped {
            basis: SelectionBasis::HeuristicTieBreak {
                grants_zero_proof: true,
                ..
            },
            ..
        }
    ));

    // Leakage policy unmet -> REJECTED!
    let b_no_ct = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 1,
        claimed_stack_bytes: 64,
        artifact_bytes: vec![0xc3],
        witness_payload: "no-ct".to_string(),
    })
    .unwrap();
    let slot_no_ct = VerifiedImplSlot::admit(
        b_no_ct.clone(),
        mint_certified_receipt(&b_no_ct, MintReceiptSpec {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        step_bound: ProvenBound::new(
                ResourceUnit::InclusiveNativeInstructions,
                linear_n_domain(),
                BoundExpr::Const(1),
                ExecutionModel::X86_64StoreWorld,
                AccountingRule::InclusiveNativeInsnCount,
                "Step6.no_ct",
            )
            .unwrap(),
        stack_bytes: 64,
        exec_fn: "ExecStoreWorldLinked",
        transitive_deps: Vec::new(),
        leakage: None,
    }),
        None,
    )
    .unwrap();
    let leak_err = table.install_or_swap(slot_no_ct).expect_err("unmet leakage policy must fail");
    assert!(matches!(
        leak_err,
        CoreError::EligibilityRejected(ref r) if r.code == E_STORE_LEAKAGE_POLICY_UNMET
    ));

    // Unsupported ISA -> REJECTED!
    let b_avx512 = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Avx512,
        claimed_step_bound: 1,
        claimed_stack_bytes: 64,
        artifact_bytes: vec![0xc3],
        witness_payload: "avx512".to_string(),
    })
    .unwrap();
    let slot_avx512 = VerifiedImplSlot::admit(
        b_avx512.clone(),
        mint_certified_receipt(&b_avx512, MintReceiptSpec {
        spec_id,
        contract_id,
        abi_id,
        isa_required: IsaTarget::X86_64Avx512,
        step_bound: ProvenBound::new(
                ResourceUnit::InclusiveNativeInstructions,
                linear_n_domain(),
                BoundExpr::Const(1),
                ExecutionModel::X86_64StoreWorld,
                AccountingRule::InclusiveNativeInsnCount,
                "Step6.avx512",
            )
            .unwrap(),
        stack_bytes: 64,
        exec_fn: "ExecStoreWorldLinked",
        transitive_deps: Vec::new(),
        leakage: Some(LeakagePolicyKind::ConstantTimeControlAndAddress),
    }),
        None,
    )
    .unwrap();
    let mut no_avx512_policy = table.policy().clone();
    no_avx512_policy.supported_isas = BTreeSet::from([IsaTarget::X86_64Baseline]);
    table.set_policy(no_avx512_policy);
    let isa_err = table.install_or_swap(slot_avx512).expect_err("unsupported ISA must fail");
    assert!(matches!(
        isa_err,
        CoreError::EligibilityRejected(ref r) if r.code == E_STORE_ISA_UNSUPPORTED
    ));
}

// ---------------------------------------------------------------------------
// Offline Different-Sized Swap Test (Replaces retired `refinement_store.rs`!)
// ---------------------------------------------------------------------------
#[test]
fn offline_different_sized_swap_validates_linked_layout_and_issues_fresh_artifact_bound_receipt() {
    let dir = temp_dir("diff-size-swap");
    let store = LocalOfflineStore::open(dir.clone()).expect("open offline store");
    let (spec_id, contract_id, abi_id) = ids();

    // v1: 11 bytes of valid x86-64 instructions (`mov rax, rdi; add rax, rsi; mov rcx, rax; ret`).
    let v1_bytes = vec![
        0x48, 0x89, 0xf8, // mov rax, rdi (3 B)
        0x48, 0x01, 0xf0, // add rax, rsi (3 B)
        0x48, 0x89, 0xc1, // mov rcx, rax (3 B)
        0x90, // nop (1 B)
        0xc3, // ret (1 B)
    ];
    assert_eq!(v1_bytes.len(), 11);

    // v2: DIFFERENT byte size (4 bytes: `xor rax, rax; ret`) with strictly tighter step bound!
    let v2_bytes = vec![
        0x48, 0x31, 0xc0, // xor rax, rax (3 B)
        0xc3, // ret (1 B)
    ];
    assert_eq!(v2_bytes.len(), 4);
    assert_ne!(v1_bytes.len(), v2_bytes.len());

    let b1 = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 40,
        claimed_stack_bytes: 64,
        artifact_bytes: v1_bytes.clone(),
        witness_payload: "{\"v\":1}".to_string(),
    })
    .expect("b1");
    let b2 = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 12,
        claimed_stack_bytes: 64,
        artifact_bytes: v2_bytes.clone(),
        witness_payload: "{\"v\":2}".to_string(),
    })
    .expect("b2");

    let author = AuthorId::parse("offline-swap-test").unwrap();
    store
        .write_impl_candidate(
            author.clone(),
            &b1,
            SwImportIdHex::from_digest(Blake3Hex32::of_bytes(b"sw-swap")),
            ProofContextId::from_digest(Blake3Hex32::of_bytes(b"ctx-swap")),
        )
        .unwrap();
    store
        .write_impl_candidate(
            author,
            &b2,
            SwImportIdHex::from_digest(Blake3Hex32::of_bytes(b"sw-swap")),
            ProofContextId::from_digest(Blake3Hex32::of_bytes(b"ctx-swap")),
        )
        .unwrap();

    let v1_layout = LinkedLayoutSpec {
        image_capacity_bytes: 4096,
        required_alignment: 1,
        reserved_peer_intervals: vec![(1024, 2048)],
        optional_fragments: Some((
            vec![HintFragment {
                offset: 0,
                len: v1_bytes.len() as u64,
                bytes: v1_bytes.clone(),
                jump_targets: Vec::new(),
            }],
            0,
        )),
    };
    let mut slots = AtomicFsSlotTable::with_policy(
        store.layout().slots_dir().to_path_buf(),
        SlotSelectionPolicy::with_stack_limit(256),
        v1_layout,
    )
    .expect("open fs slots");

    let r1 = mint_certified_receipt(&b1, MintReceiptSpec {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        step_bound: const_step_bound(40, ExecutionModel::X86_64StoreWorld),
        stack_bytes: 64,
        exec_fn: "ExecStoreWorldLinked",
        transitive_deps: Vec::new(),
        leakage: None,
    });
    let slot1 = VerifiedImplSlot::admit(b1.clone(), r1, None).unwrap();
    let out1 = slots.install_or_swap(slot1).expect("install v1 (11 B)");
    let rcpt1 = match out1 {
        SwapOutcome::InstalledInitial {
            artifact_len,
            installed_receipt,
            ..
        } => {
            assert_eq!(artifact_len, 11);
            installed_receipt
        }
        other => panic!("expected InstalledInitial, got {other:?}"),
    };

    // Update layout validator for the new 4-byte image (different size!).
    slots.set_layout(LinkedLayoutSpec {
        image_capacity_bytes: 4096,
        required_alignment: 1,
        reserved_peer_intervals: vec![(1024, 2048)],
        optional_fragments: Some((
            vec![HintFragment {
                offset: 0,
                len: v2_bytes.len() as u64,
                bytes: v2_bytes.clone(),
                jump_targets: Vec::new(),
            }],
            0,
        )),
    });

    let r2 = mint_certified_receipt(&b2, MintReceiptSpec {
        spec_id,
        contract_id,
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        step_bound: const_step_bound(12, ExecutionModel::X86_64StoreWorld),
        stack_bytes: 64,
        exec_fn: "ExecStoreWorldLinked",
        transitive_deps: Vec::new(),
        leakage: None,
    });
    let slot2 = VerifiedImplSlot::admit(b2.clone(), r2, None).unwrap();
    let out2 = slots.install_or_swap(slot2).expect("hot-swap v1 (11 B) -> v2 (4 B)");
    let rcpt2 = match out2 {
        SwapOutcome::HotSwapped {
            previous_artifact_len,
            new_artifact_len,
            basis: SelectionBasis::ProvenStepBoundStrictlyTighter,
            installed_receipt,
            ..
        } => {
            assert_eq!(previous_artifact_len, 11);
            assert_eq!(new_artifact_len, 4);
            installed_receipt
        }
        other => panic!("expected HotSwapped, got {other:?}"),
    };

    // Fresh artifact-bound receipt MUST differ from v1's receipt and bind exact 4 B image!
    assert_ne!(rcpt1.artifact_blake3(), rcpt2.artifact_blake3());
    assert_ne!(rcpt1.layout_binding_blake3(), rcpt2.layout_binding_blake3());
    assert_ne!(rcpt1.slot_receipt_blake3(), rcpt2.slot_receipt_blake3());
    assert_eq!(rcpt2.artifact_len(), 4);
    assert_eq!(
        fs::read(slots.artifact_path(&abi_id)).expect("read v2 bytes from disk"),
        v2_bytes
    );

    // Crash-recovery validation confirms committed v2 slot on disk + GC retains pinned blobs.
    let recovery = slots.recover_slot_dir().expect("recover slot dir");
    assert_eq!(recovery.torn_slot_files.len(), 0);
    assert_eq!(recovery.valid_committed_slots.len(), 1);
    assert_eq!(recovery.valid_committed_slots[0].artifact_len, 4);
    assert_eq!(
        recovery.valid_committed_slots[0].slot_receipt_blake3,
        *rcpt2.slot_receipt_blake3()
    );

    let gc = gc_unreferenced_blobs(
        store.layout(),
        store.blobs(),
        store.docs(),
        &slots,
        &slots.list_slots(),
    )
    .expect("offline gc");
    assert_eq!(gc.deleted_blobs, 0);
    assert_eq!(gc.retained_blobs, 2);

    let _ = fs::remove_dir_all(&dir);
}
