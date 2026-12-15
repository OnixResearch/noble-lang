#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_store_core::core::{
    AbiId, AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort, Blake3Hex32,
    CalleeBindingParams, CalleeBindingRecord, CertifiedCheckerMetadata, ContractEntry,
    ContractEntryParams, ContractId, ImplBundle, ImplBundleParams, IsaTarget, PeakStackBinding,
    PreferenceDecision, ProofContextId, SelectionBasis, SlotSelectionPolicy, SpecId, SwImportIdHex,
    TextHash, TransitiveDepBinding, VerifiedImplSlot, E_STORE_CONTRACT_OR_ABI_MISMATCH,
};
use noble_store_core::mantle_adapter::{MantleFsStore, MantleStoreConfig};
use noble_store_core::mantle_compat::{
    chunk_option_b_export, compare_candidate_against_persisted_incumbent, mantle_output_root_name,
    parse_mantle_castore_root_name, parse_mantle_output_root_name, parse_mantle_trust_policy_bytes,
    plan_casita_publication_batches, reassemble_option_b_export, validate_mantle_store_identity,
    validate_single_atomic_batch, CasitaBatchPlanner, MantleCastoreNode, MantleCrunchBridgeExport,
    MantleCustodyAttestation, MantleOutputPathInfo, MantlePayloadKind, MantleRootChange,
    MantleStoreBackend, MantleStoreIdentityRecord, MANTLE_ACTIVE_SLOT_META_SCHEMA,
    MANTLE_CASITA_MAX_ROOT_CHANGES, MANTLE_CRUNCH_BRIDGE_EXPORT_SCHEMA,
    MANTLE_MAX_TRUST_FILE_BYTES, MANTLE_STORE_IDENTITY_FILE_NAME, MANTLE_STORE_STATE_SCHEMA_V1,
    MANTLE_TRUST_FILE_NAME,
};
use noble_store_core::storage_port::{SlotStoragePort, ZeroTrustSlotController};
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

static MANTLE_TEST_SEQ: AtomicU64 = AtomicU64::new(1);

const TRUSTED_ED25519_KEY_B64: &str = "ERERERERERERERERERERERERERERERERERERERERERE=";
const TRUSTED_ED25519_KEY2_B64: &str = "IiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiI=";

fn fresh_temp_dir(label: &str) -> PathBuf {
    let seq = MANTLE_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-mantle-compat-{label}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

fn provision_casita_trust_file(state_dir: &PathBuf) {
    fs::create_dir_all(state_dir).expect("create state dir");
    let content = format!(
        "# Trusted Mantle Casita transport/custody keys\n\
         noble-cache-1:{TRUSTED_ED25519_KEY_B64}\n\
         noble-cache-2:{TRUSTED_ED25519_KEY2_B64}\n"
    );
    fs::write(state_dir.join(MANTLE_TRUST_FILE_NAME), content).expect("write trust policy");
}

fn default_config(state_dir: PathBuf, backend: MantleStoreBackend) -> MantleStoreConfig {
    MantleStoreConfig {
        state_dir,
        backend,
        logical_prefix: "/nix/store".to_string(),
        trust_policy_id: "mantle-noble-trust-v1".to_string(),
        owner_scope: "noble-runtime-slot-controller".to_string(),
    }
}

fn mint_verified_receipt(
    bundle: &ImplBundle,
    steps: u64,
    stack_bytes: u64,
    transitive_deps: Vec<TransitiveDepBinding>,
) -> AdmissionReceipt {
    let checker = *blake3::hash(b"mantle-compat-checker/v1").as_bytes();
    let policy = ConsumerAdmissionPolicy::strict(checker).expect("strict policy");
    let const_dom = InputDomain::new("const", BTreeMap::new()).expect("domain");
    let step_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        const_dom.clone(),
        BoundExpr::Const(steps),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::InclusiveNativeInsnCount,
        "MantleCompat.step",
    )
    .expect("step bound");
    let stack_bound = ProvenBound::new(
        ResourceUnit::StackBytes,
        const_dom,
        BoundExpr::Const(stack_bytes),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::StaticPeakStackBytes,
        "MantleCompat.stack",
    )
    .expect("stack bound");
    let thm = |n: &str| {
        TheoremRef::new("MantleCompat", n, *blake3::hash(n.as_bytes()).as_bytes()).expect("thm")
    };
    let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
    let art_bytes = *bundle.artifact_blake3().as_bytes();
    let stmt = *blake3::hash(&[spec_bytes.as_slice(), art_bytes.as_slice()].concat()).as_bytes();
    let auth = policy.mint_verified_authority(stmt).expect("authority");
    let ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: "mantle_compat_kernel".to_string(),
            artifact_blake3: art_bytes,
            source_ssa_blake3: *blake3::hash(b"mantle_compat_ssa").as_bytes(),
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
        entry_precondition: "SWEntryPreSat mantleCompat".to_string(),
        target_offset: 0,
        callee_bytes_blake3: bundle.artifact_blake3().clone(),
        contract_id: bundle.contract_id().clone(),
        exec_fn: "ExecStoreWorldLinked".to_string(),
        peak_stack_fn: PeakStackBinding::new("peakStackSWLinkedCalleeInclusiveFn", stack_bytes)
            .expect("peak stack"),
        transitive_deps,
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
            checker_summary: "mantle-compat-certified".to_string(),
        },
    )
    .expect("receipt")
}

fn run_full_controller_lifecycle(backend: MantleStoreBackend) {
    let dir = fresh_temp_dir(backend.as_str());
    if backend == MantleStoreBackend::Casita {
        provision_casita_trust_file(&dir);
    }

    let mut store = MantleFsStore::open(default_config(dir.clone(), backend)).expect("open store");
    assert_eq!(store.backend(), backend);

    // Prepare transitive callee contract + committed active slot so retention-interest pinning covers the full closure.
    let dep_spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"dep-spec"));
    let dep_contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"dep-contract"));
    let dep_abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"dep-abi"));
    let dep_bytes = vec![0x90u8, 0xc3u8, 0x90u8, 0xc3u8];
    let dep_contract = ContractEntry::build(ContractEntryParams {
        spec_id: dep_spec_id.clone(),
        contract_id: dep_contract_id.clone(),
        abi_id: dep_abi_id.clone(),
        sw_import_id: SwImportIdHex::from_digest(Blake3Hex32::of_bytes(b"dep-sw")),
        proof_context_id: ProofContextId::from_digest(Blake3Hex32::of_bytes(b"dep-ctx")),
        isa_required: IsaTarget::X86_64Baseline,
        max_stack_bytes: 128,
        required_leakage_policy: Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
    })
    .expect("dep contract");
    let dep_bundle = ImplBundle::build(ImplBundleParams {
        spec_id: dep_spec_id,
        contract_id: dep_contract_id.clone(),
        abi_id: dep_abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 30,
        claimed_stack_bytes: 64,
        artifact_bytes: dep_bytes,
        witness_payload: "dep-witness".to_string(),
    })
    .expect("dep bundle");
    let dep_receipt = mint_verified_receipt(&dep_bundle, 30, 64, Vec::new());
    let dep_slot = VerifiedImplSlot::admit(dep_bundle, dep_receipt, None).expect("admit dep slot");
    {
        let mut reg = store.root_registry();
        reg.freeze_contract(&dep_contract)
            .expect("freeze dep contract via root_registry");
        reg.commit_verified_slot(dep_slot)
            .expect("commit dep slot via root_registry");
    }

    let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"mantle-e2e-spec"));
    let contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"mantle-e2e-contract"));
    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"mantle-e2e-abi"));
    let contract = ContractEntry::build(ContractEntryParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        sw_import_id: SwImportIdHex::from_digest(Blake3Hex32::of_bytes(b"mantle-e2e-sw")),
        proof_context_id: ProofContextId::from_digest(Blake3Hex32::of_bytes(b"mantle-e2e-ctx")),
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
    controller
        .freeze_contract(&contract)
        .expect("freeze contract");
    assert_eq!(
        controller
            .storage()
            .output_lookup()
            .get_contract(&contract_id)
            .expect("lookup contract via output_lookup"),
        Some(contract)
    );

    let dep = TransitiveDepBinding {
        contract_id: dep_contract_id.clone(),
        abi_id: dep_abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        execution_model: ExecutionModel::X86_64StoreWorld,
        exec_fn: "ExecStoreWorldLinked".to_string(),
        peak_stack_bytes: 64,
        contract_compatible: true,
    };

    // Admit v1 (120 steps), then hot-swap to v2 (48 steps).
    let v1_bytes = vec![0x90u8; 24];
    let v1_bundle = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 120,
        claimed_stack_bytes: 128,
        artifact_bytes: v1_bytes,
        witness_payload: "v1-witness".to_string(),
    })
    .expect("v1 bundle");
    let v1_receipt = mint_verified_receipt(&v1_bundle, 120, 128, vec![dep.clone()]);
    let outcome_v1 = controller
        .admit_verified_bundle(v1_bundle, v1_receipt, None)
        .expect("install v1");
    assert!(matches!(
        outcome_v1,
        noble_store_core::core::SwapOutcome::InstalledInitial {
            abi_id: _,
            artifact_blake3: _,
            artifact_len: 24,
            proven_step_bound_at_min: 120,
            proven_stack_bytes: 128,
            installed_receipt: _,
        }
    ));

    let v2_bytes = vec![0xc3u8; 16];
    let v2_bundle = ImplBundle::build(ImplBundleParams {
        spec_id,
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Avx2,
        claimed_step_bound: 48,
        claimed_stack_bytes: 96,
        artifact_bytes: v2_bytes.clone(),
        witness_payload: "v2-witness".to_string(),
    })
    .expect("v2 bundle");
    let v2_art = v2_bundle.artifact_blake3().clone();
    let v2_bundle_digest = v2_bundle.bundle_blake3().as_digest().clone();

    // Store a chunked Option B proof keyed by bundle digest so retention pinning covers proof chunks too!
    let proof_payload = b"{\"decl\":\"Std.Base\"}\n{\"decl\":\"KernelV2.theorem\"}\n";
    let proof_digest = Blake3Hex32::of_bytes(proof_payload);
    let _proof_report = controller
        .storage_mut()
        .put_chunked_blob_verified(&proof_digest, proof_payload, MantlePayloadKind::ProofBaseChunk)
        .expect("store chunked proof");
    // Also persist the bundle bytes under bundle_blake3 so retention pins it directly.
    let v2_wire = v2_bundle.to_wire_bytes().expect("wire bytes");
    let bundle_chunk_report = controller
        .storage_mut()
        .put_chunked_bundle_payload(
            v2_bundle.bundle_blake3(),
            &v2_wire,
            MantlePayloadKind::ProofBaseChunk,
        )
        .expect("store chunked bundle/witness payload");
    let _ = v2_bundle_digest;

    let v2_receipt = mint_verified_receipt(&v2_bundle, 48, 96, vec![dep]);
    let outcome_v2 = controller
        .admit_verified_bundle(v2_bundle, v2_receipt, None)
        .expect("hot-swap v2");
    assert!(matches!(
        outcome_v2,
        noble_store_core::core::SwapOutcome::HotSwapped {
            abi_id: _,
            previous_artifact: _,
            previous_artifact_len: 24,
            new_artifact: _,
            new_artifact_len: 16,
            basis: SelectionBasis::ProvenStepBoundStrictlyTighter,
            installed_receipt: _,
        }
    ));

    // Verify O(1) lookup via MantleDiscoveryView.
    let text_hash = TextHash::of_bytes(&v2_bytes);
    let discovered = controller
        .storage()
        .discovery_view()
        .discover_candidates(&contract_id, &abi_id, &text_hash)
        .expect("O(1) discovery lookup");
    assert_eq!(discovered.len(), 1);
    assert_eq!(discovered[0].payload_blake3, v2_art.to_hex());

    // Verify active slot lookup via MantleOutputLookup (zero-trust disk re-verify).
    let active = controller
        .storage()
        .output_lookup()
        .read_active_slot(&abi_id)
        .expect("read active slot")
        .expect("active slot present");
    assert_eq!(active.artifact_blake3(), &v2_art);
    assert_eq!(
        controller
            .storage()
            .output_lookup()
            .get_blob(&v2_art)
            .expect("read blob"),
        Some(v2_bytes)
    );

    // Verify retention-interest pinning in `retention-interests/<abi_id>.json`.
    let interest = controller
        .storage()
        .read_retention_interest(&abi_id)
        .expect("read retention interest")
        .expect("retention interest persisted");
    assert_eq!(interest.abi_id, abi_id.to_hex());
    // Pins artifact (exec) + artifact (blob) + contract + bundle manifest & chunks + dep roots!
    assert!(
        interest
            .pinned_roots
            .contains(&bundle_chunk_report.manifest_root),
        "retention interest must pin bundle/witness manifest root {}",
        bundle_chunk_report.manifest_root
    );
    assert!(
        interest.pinned_roots.len() >= 6,
        "expected >= 6 pinned closure roots, got {:?}",
        interest.pinned_roots
    );
    assert_eq!(
        controller
            .storage()
            .get_chunked_blob(&Blake3Hex32::of_bytes(&v2_wire))
            .expect("reassemble chunked bundle payload"),
        Some(v2_wire.clone())
    );
    for root in &interest.pinned_roots {
        let (_, _) = controller
            .storage()
            .read_castore_envelope_by_name(root)
            .expect("every pinned root must exist and verify cleanly on disk");
    }

    // Reopening the same directory with the same backend & identity succeeds cleanly.
    let reopened = MantleFsStore::open(default_config(dir.clone(), backend)).expect("reopen");
    assert_eq!(
        reopened
            .output_lookup()
            .get_blob(&v2_art)
            .expect("read blob after reopen")
            .as_deref(),
        Some(vec![0xc3u8; 16].as_slice())
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn zero_trust_controller_lifecycle_on_both_snix_and_casita() {
    run_full_controller_lifecycle(MantleStoreBackend::Snix);
    run_full_controller_lifecycle(MantleStoreBackend::Casita);
}

#[test]
fn chunked_option_b_leanexport_base_delta_deduplication_and_tamper_detection() {
    let dir = fresh_temp_dir("chunked-dedup");
    provision_casita_trust_file(&dir);
    let mut store =
        MantleFsStore::open(default_config(dir.clone(), MantleStoreBackend::Casita))
            .expect("open casita");

    // Simulate a large shared Lean 4.35 stdlib/semantics base (~240 KiB) + 2 distinct kernels (~12 KiB each).
    let mut base_closure = Vec::new();
    for idx in 0..3_000u32 {
        base_closure.extend_from_slice(
            format!(
                "{{\"kind\":\"decl\",\"name\":\"Noble.Std.X86_64StoreWorld.lemma_{idx:05}\",\"body\":\"constant_shared_semantics_term\"}}\n"
            )
            .as_bytes(),
        );
    }
    let mut kernel_a = base_closure.clone();
    let mut kernel_b = base_closure.clone();
    for idx in 0..150u32 {
        kernel_a.extend_from_slice(
            format!("{{\"kind\":\"decl\",\"name\":\"KernelA.step_{idx:04}\",\"body\":\"chacha20_delta\"}}\n")
                .as_bytes(),
        );
        kernel_b.extend_from_slice(
            format!("{{\"kind\":\"decl\",\"name\":\"KernelB.step_{idx:04}\",\"body\":\"poly1305_delta\"}}\n")
                .as_bytes(),
        );
    }

    let digest_a = Blake3Hex32::of_bytes(&kernel_a);
    let digest_b = Blake3Hex32::of_bytes(&kernel_b);

    let report_a = store
        .put_chunked_blob_verified(&digest_a, &kernel_a, MantlePayloadKind::ProofBaseChunk)
        .expect("publish kernel A proof");
    assert_eq!(report_a.chunks_reused, 0);
    assert!(report_a.chunks_total >= 4);
    assert_eq!(report_a.logical_bytes, kernel_a.len() as u64);

    let report_b = store
        .put_chunked_blob_verified(&digest_b, &kernel_b, MantlePayloadKind::ProofBaseChunk)
        .expect("publish kernel B proof");
    assert!(
        report_b.chunks_reused >= 3,
        "expected >= 3 shared base chunks reused, got {report_b:?}"
    );
    assert!(
        report_b.physical_bytes_written * 3 < report_b.logical_bytes,
        "expected >66% physical dedup on second kernel (wrote {} of {} bytes)",
        report_b.physical_bytes_written,
        report_b.logical_bytes
    );

    // Bit-exact verified reassembly for both kernels.
    assert_eq!(
        store.get_chunked_blob(&digest_a).expect("get A"),
        Some(kernel_a.clone())
    );
    assert_eq!(
        store.get_chunked_blob(&digest_b).expect("get B"),
        Some(kernel_b.clone())
    );

    // Pure #![no_std] reassembly roundtrip + 1-bit tamper rejection.
    let (manifest_a, mut chunks_a) = chunk_option_b_export(&kernel_a, 65_536).expect("chunk A");
    let raw_chunks: Vec<Vec<u8>> = chunks_a.iter().map(|(_, b)| b.clone()).collect();
    assert_eq!(
        reassemble_option_b_export(&manifest_a, &raw_chunks).expect("reassemble A"),
        kernel_a
    );
    chunks_a[0].1[0] ^= 0x01;
    let tampered_chunks: Vec<Vec<u8>> = chunks_a.into_iter().map(|(_, b)| b).collect();
    let err = reassemble_option_b_export(&manifest_a, &tampered_chunks).unwrap_err();
    assert!(err.to_string().contains("BLAKE3 mismatch"), "{err}");

    // 1-bit tamper on a persisted chunk envelope on disk fails closed with `casita-envelope-invalid`.
    let first_chunk_digest =
        parse_mantle_castore_root_name(&manifest_a.chunks[0].castore_root).expect("parse root");
    let chunk_content_path = store
        .castore_dir()
        .join(first_chunk_digest.to_hex())
        .join("content");
    let mut disk_bytes = fs::read(&chunk_content_path).expect("read chunk content");
    disk_bytes[0] ^= 0x80;
    fs::write(&chunk_content_path, disk_bytes).expect("tamper chunk on disk");
    let tamper_err = store
        .get_chunked_blob(&digest_a)
        .expect_err("tampered chunk on disk must fail closed");
    assert!(
        tamper_err.to_string().contains("casita-envelope-invalid: "),
        "{tamper_err}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn state_identity_negative_controls_leave_disk_untouched() {
    // 1. store-backend-unknown
    let err_unknown = MantleStoreBackend::parse_str("rocksdb").unwrap_err();
    assert!(
        err_unknown
            .to_string()
            .starts_with("store-backend-unknown: rocksdb"),
        "{err_unknown}"
    );

    // 2. Legacy v1 record unambiguously selects Snix and rejects Casita.
    let v1_dir = fresh_temp_dir("v1-identity");
    let v1_record = MantleStoreIdentityRecord {
        schema: MANTLE_STORE_STATE_SCHEMA_V1.to_string(),
        logical_prefix: "/nix/store".to_string(),
        trust_policy_id: "mantle-noble-trust-v1".to_string(),
        backend: None,
    };
    fs::write(
        v1_dir.join(MANTLE_STORE_IDENTITY_FILE_NAME),
        serde_json::to_vec(&v1_record).expect("serialize v1"),
    )
    .expect("write v1 identity");

    let mismatch_err = MantleFsStore::open(default_config(
        v1_dir.clone(),
        MantleStoreBackend::Casita,
    ))
    .expect_err("v1 snix dir must reject casita");
    assert!(
        mismatch_err
            .to_string()
            .contains("store-backend-mismatch: requested casita, state declares snix"),
        "{mismatch_err}"
    );
    // Preflight failed BEFORE creating any subdirectories!
    assert!(!v1_dir.join("mantle").exists());
    assert!(!v1_dir.join("noble-index").exists());

    // 3. store-identity-mismatch (prefix or trust_policy_id) leaves disk untouched.
    let mut wrong_prefix_cfg = default_config(v1_dir.clone(), MantleStoreBackend::Snix);
    wrong_prefix_cfg.logical_prefix = "/alt/store".to_string();
    let id_err =
        MantleFsStore::open(wrong_prefix_cfg).expect_err("prefix mismatch must fail closed");
    assert!(
        id_err.to_string().contains("store-identity-mismatch: "),
        "{id_err}"
    );
    assert!(!v1_dir.join("mantle").exists());

    // 4. Opening v1 dir as matching Snix succeeds cleanly.
    let _snix = MantleFsStore::open(default_config(v1_dir.clone(), MantleStoreBackend::Snix))
        .expect("v1 snix open succeeds");

    // 5. Unknown backend in v2 record fails with `store-backend-unknown`.
    let bad_v2 = MantleStoreIdentityRecord {
        schema: "mantle-store-state-v2".to_string(),
        logical_prefix: "/nix/store".to_string(),
        trust_policy_id: "mantle-noble-trust-v1".to_string(),
        backend: Some("mystery-backend".to_string()),
    };
    let bad_v2_err = validate_mantle_store_identity(
        Some(&bad_v2),
        MantleStoreBackend::Casita,
        "/nix/store",
        "mantle-noble-trust-v1",
    )
    .unwrap_err();
    assert!(
        bad_v2_err
            .to_string()
            .starts_with("store-backend-unknown: mystery-backend"),
        "{bad_v2_err}"
    );

    let _ = fs::remove_dir_all(&v1_dir);
}

#[test]
fn casita_trust_policy_negative_controls_and_runtime_revalidation() {
    // 1. Missing casita-trusted-public-keys fails closed on open WITHOUT creating dirs.
    let missing_dir = fresh_temp_dir("trust-missing");
    let err_missing = MantleFsStore::open(default_config(
        missing_dir.clone(),
        MantleStoreBackend::Casita,
    ))
    .expect_err("missing trust file must fail closed");
    assert!(
        err_missing
            .to_string()
            .contains("casita-trust-policy-missing: "),
        "{err_missing}"
    );
    assert!(!missing_dir.join("mantle").exists());
    assert!(!missing_dir.join(MANTLE_STORE_IDENTITY_FILE_NAME).exists());

    // 2. Symlink casita-trusted-public-keys fails closed with casita-trust-policy-invalid.
    #[cfg(unix)]
    {
        let sym_dir = fresh_temp_dir("trust-symlink");
        let outside_dir = fresh_temp_dir("trust-symlink-target");
        let target = outside_dir.join("real-keys");
        fs::write(&target, format!("k1:{TRUSTED_ED25519_KEY_B64}\n")).expect("write target");
        symlink(&target, sym_dir.join(MANTLE_TRUST_FILE_NAME)).expect("create symlink");
        let err_sym = MantleFsStore::open(default_config(
            sym_dir.clone(),
            MantleStoreBackend::Casita,
        ))
        .expect_err("symlink trust file must fail closed");
        assert!(
            err_sym.to_string().contains("casita-trust-policy-invalid: "),
            "{err_sym}"
        );
        let _ = fs::remove_dir_all(&sym_dir);
        let _ = fs::remove_dir_all(&outside_dir);
    }

    // 3. Empty, oversized (>65536), bad base64, non-32B key, duplicate key, >64 keys.
    for (label, bytes) in [
        ("empty", b"   \n# comment only\n".to_vec()),
        (
            "oversized",
            vec![b'a'; MANTLE_MAX_TRUST_FILE_BYTES.saturating_add(1)],
        ),
        ("malformed-no-colon", b"missingcolon\n".to_vec()),
        ("bad-base64", b"k1:not!valid!base64!\n".to_vec()),
        ("non-32b-key", b"k1:AAAA\n".to_vec()),
        (
            "duplicate-key",
            format!("dup:{TRUSTED_ED25519_KEY_B64}\ndup:{TRUSTED_ED25519_KEY2_B64}\n").into_bytes(),
        ),
    ] {
        let err = parse_mantle_trust_policy_bytes(&bytes).unwrap_err();
        assert!(
            err.to_string().starts_with("casita-trust-policy-invalid: "),
            "case {label}: {err}"
        );
    }

    let mut too_many = String::new();
    for i in 0..65usize {
        too_many.push_str(&format!("key-{i}:{TRUSTED_ED25519_KEY_B64}\n"));
    }
    let err_65 = parse_mantle_trust_policy_bytes(too_many.as_bytes()).unwrap_err();
    assert!(
        err_65
            .to_string()
            .starts_with("casita-trust-policy-invalid: "),
        "{err_65}"
    );

    // 4. Runtime revalidation: deleting or corrupting trust file AFTER open fails every read/publish!
    let live_dir = fresh_temp_dir("trust-live-reval");
    provision_casita_trust_file(&live_dir);
    let mut store = MantleFsStore::open(default_config(
        live_dir.clone(),
        MantleStoreBackend::Casita,
    ))
    .expect("open casita");
    let data = b"verified-payload";
    let digest = Blake3Hex32::of_bytes(data);
    store
        .put_blob_verified(&digest, data)
        .expect("initial publish");

    // Remove trust file mid-session -> read fails with casita-trust-policy-missing.
    fs::remove_file(live_dir.join(MANTLE_TRUST_FILE_NAME)).expect("remove trust file");
    let read_err = store
        .get_blob(&digest)
        .expect_err("read after trust policy deletion must fail closed");
    assert!(
        read_err
            .to_string()
            .contains("casita-trust-policy-missing: "),
        "{read_err}"
    );

    // Restore invalid empty trust file -> publish fails with casita-trust-policy-invalid.
    fs::write(live_dir.join(MANTLE_TRUST_FILE_NAME), b"# revoked\n").expect("write empty");
    let pub_err = store
        .put_blob_verified(&digest, data)
        .expect_err("publish with empty trust file must fail closed");
    assert!(
        pub_err
            .to_string()
            .contains("casita-trust-policy-invalid: "),
        "{pub_err}"
    );

    let _ = fs::remove_dir_all(&missing_dir);
    let _ = fs::remove_dir_all(&live_dir);
}

#[test]
fn output_and_castore_envelope_negative_controls_and_batch_limits() {
    let dir = fresh_temp_dir("envelope-controls");
    provision_casita_trust_file(&dir);
    let store = MantleFsStore::open(default_config(dir.clone(), MantleStoreBackend::Casita))
        .expect("open casita");

    // 1. Unsigned output publish under Casita -> casita-trust-unsigned-unsupported.
    let digest20 = [0xab_u8; 20];
    let pathinfo_signed = MantleOutputPathInfo::for_content(&digest20, b"hello", Some("noble-cache-1"))
        .expect("build pathinfo")
        .to_json_bytes()
        .expect("serialize pathinfo");
    let pathinfo_unsigned = MantleOutputPathInfo::for_content(&digest20, b"hello", None)
        .expect("build unsigned pathinfo")
        .to_json_bytes()
        .expect("serialize unsigned pathinfo");
    let err_unsigned = store
        .publish_output_envelope(&digest20, b"hello", &pathinfo_unsigned, None)
        .expect_err("unsigned output must fail under Casita");
    assert!(
        err_unsigned
            .to_string()
            .contains("casita-trust-unsigned-unsupported: "),
        "{err_unsigned}"
    );

    // 2. Untrusted signer -> casita-signer-untrusted; empty `{}` pathinfo -> casita-envelope-invalid.
    let pathinfo_rogue = MantleOutputPathInfo::for_content(&digest20, b"hello", Some("rogue-signer"))
        .expect("build rogue pathinfo")
        .to_json_bytes()
        .expect("serialize rogue pathinfo");
    let err_signer = store
        .publish_output_envelope(&digest20, b"hello", &pathinfo_rogue, Some("rogue-signer"))
        .expect_err("untrusted signer must fail");
    assert!(
        err_signer.to_string().contains("casita-signer-untrusted: "),
        "{err_signer}"
    );
    let err_empty_pi = store
        .publish_output_envelope(&digest20, b"hello", b"{}", Some("noble-cache-1"))
        .expect_err("empty {} pathinfo.json must fail closed");
    assert!(
        err_empty_pi.to_string().contains("casita-envelope-invalid: "),
        "{err_empty_pi}"
    );

    // 3. Trusted signer succeeds, read verifies BLAKE3+digest20+signer, idempotent repeat succeeds,
    //    differing content -> casita-root-conflict, and 1-bit on-disk content tamper -> casita-envelope-invalid.
    let out_root = store
        .publish_output_envelope(&digest20, b"hello", &pathinfo_signed, Some("noble-cache-1"))
        .expect("signed output publish");
    assert_eq!(out_root, mantle_output_root_name(&digest20));
    assert_eq!(parse_mantle_output_root_name(&out_root), Ok(digest20));
    let (read_content, read_pi) = store
        .read_output_envelope(&digest20)
        .expect("read verified output envelope");
    assert_eq!(read_content, b"hello");
    assert_eq!(read_pi, pathinfo_signed);

    let _ = store
        .publish_output_envelope(&digest20, b"hello", &pathinfo_signed, Some("noble-cache-1"))
        .expect("idempotent repeat succeeds");
    let pathinfo_diff =
        MantleOutputPathInfo::for_content(&digest20, b"DIFFERENT", Some("noble-cache-1"))
            .expect("build diff pathinfo")
            .to_json_bytes()
            .expect("serialize diff pathinfo");
    let err_conflict = store
        .publish_output_envelope(&digest20, b"DIFFERENT", &pathinfo_diff, Some("noble-cache-1"))
        .expect_err("conflicting output root must fail closed");
    assert!(
        err_conflict.to_string().contains("casita-root-conflict: "),
        "{err_conflict}"
    );

    // 3b. 1-bit tamper on `mantle/outputs/<40-hex>/content` fails closed with `casita-envelope-invalid`.
    let out_hex40 = "ab".repeat(20);
    let out_content_path = store.outputs_dir().join(&out_hex40).join("content");
    fs::write(&out_content_path, b"hellp").expect("tamper output content");
    let err_out_tamper = store
        .read_output_envelope(&digest20)
        .expect_err("1-bit output content tamper must fail closed");
    assert!(
        err_out_tamper
            .to_string()
            .contains("casita-envelope-invalid: "),
        "{err_out_tamper}"
    );
    // Restore valid content and verify revoking signer from trust policy fails read_output_envelope.
    fs::write(&out_content_path, b"hello").expect("restore output content");
    fs::write(
        dir.join(MANTLE_TRUST_FILE_NAME),
        format!("noble-cache-2:{TRUSTED_ED25519_KEY2_B64}\n"),
    )
    .expect("rotate trust policy removing noble-cache-1");
    let err_revoked = store
        .read_output_envelope(&digest20)
        .expect_err("revoked signer must fail closed on read_output_envelope");
    assert!(
        err_revoked.to_string().contains("casita-signer-untrusted: "),
        "{err_revoked}"
    );
    provision_casita_trust_file(&dir);

    // 4. Absent output root and absent castore root -> casita-root-missing.
    let err_missing_out = store
        .read_output_envelope(&[0xcd_u8; 20])
        .expect_err("absent output root");
    assert!(
        err_missing_out
            .to_string()
            .contains("casita-root-missing: "),
        "{err_missing_out}"
    );
    let err_missing_ca = store
        .read_castore_envelope(&Blake3Hex32::of_bytes(b"nonexistent-root"))
        .expect_err("absent castore root");
    assert!(
        err_missing_ca.to_string().contains("casita-root-missing: "),
        "{err_missing_ca}"
    );

    // 5. Castore envelope: extra file, 1-bit tamper, symlink inside envelope -> casita-envelope-invalid.
    let payload = b"castore-envelope-bytes";
    let node = MantleCastoreNode {
        payload_blake3: Blake3Hex32::of_bytes(payload),
        size: payload.len() as u64,
        executable: false,
        kind: MantlePayloadKind::ArtifactBytes,
    };
    let (_, root_digest, reused) = store
        .publish_castore_envelope(&node, payload)
        .expect("publish castore envelope");
    assert!(!reused);
    let root_dir = store.castore_dir().join(root_digest.to_hex());

    // Extra file rejected
    let extra_file = root_dir.join("rogue.txt");
    fs::write(&extra_file, b"extra").expect("write extra");
    let err_extra = store
        .read_castore_envelope(&root_digest)
        .expect_err("extra file in envelope must fail");
    assert!(
        err_extra.to_string().contains("casita-envelope-invalid: "),
        "{err_extra}"
    );
    fs::remove_file(&extra_file).expect("remove extra");

    // 1-bit tamper in content rejected
    let content_path = root_dir.join("content");
    let mut tampered = payload.to_vec();
    tampered[0] ^= 0x01;
    fs::write(&content_path, &tampered).expect("tamper content");
    let err_tamper = store
        .read_castore_envelope(&root_digest)
        .expect_err("1-bit content tamper must fail");
    assert!(
        err_tamper.to_string().contains("casita-envelope-invalid: "),
        "{err_tamper}"
    );
    // Republishing to tampered existing root fails with casita-root-conflict
    let err_repub_conflict = store
        .publish_castore_envelope(&node, payload)
        .expect_err("existing tampered root must reject with conflict");
    assert!(
        err_repub_conflict
            .to_string()
            .contains("casita-root-conflict: "),
        "{err_repub_conflict}"
    );

    // Symlink replacing content rejected
    #[cfg(unix)]
    {
        fs::remove_file(&content_path).expect("rm content");
        let outside = dir.join("outside.bin");
        fs::write(&outside, payload).expect("write outside");
        symlink(&outside, &content_path).expect("symlink content");
        let err_sym = store
            .read_castore_envelope(&root_digest)
            .expect_err("symlink in envelope must fail");
        assert!(
            err_sym.to_string().contains("casita-envelope-invalid: "),
            "{err_sym}"
        );
    }

    // 6. Casita 1,024-root atomic batch limit & multi-batch planner + conflict check.
    let mut changes_1025 = Vec::with_capacity(MANTLE_CASITA_MAX_ROOT_CHANGES + 1);
    for i in 0..=MANTLE_CASITA_MAX_ROOT_CHANGES {
        let d = Blake3Hex32::of_bytes(&i.to_le_bytes());
        changes_1025.push(MantleRootChange {
            root_name: format!("mantle/castore/{}", d.to_hex()),
            target_digest: d,
        });
    }
    let err_limit = validate_single_atomic_batch(MantleStoreBackend::Casita, &changes_1025)
        .expect_err("1025 roots must exceed Casita single atomic batch limit");
    assert!(
        err_limit.to_string().starts_with("casita-batch-limit: "),
        "{err_limit}"
    );

    let casita_batches = plan_casita_publication_batches(MantleStoreBackend::Casita, &changes_1025)
        .expect("casita multi-batch plan");
    assert_eq!(casita_batches.len(), 2);
    assert_eq!(casita_batches[0].changes.len(), 1024);
    assert_eq!(casita_batches[1].changes.len(), 1);

    let snix_batches = CasitaBatchPlanner::new(MantleStoreBackend::Snix)
        .plan_batches(&changes_1025)
        .expect("snix single batch");
    assert_eq!(snix_batches.len(), 1);
    assert_eq!(snix_batches[0].changes.len(), 1025);

    // Conflicting digest for same root -> casita-root-conflict.
    let conflict_root = changes_1025[0].root_name.clone();
    let conflict_changes = vec![
        MantleRootChange {
            root_name: conflict_root.clone(),
            target_digest: Blake3Hex32::of_bytes(b"digest-a"),
        },
        MantleRootChange {
            root_name: conflict_root,
            target_digest: Blake3Hex32::of_bytes(b"digest-b"),
        },
    ];
    let err_plan_conflict =
        plan_casita_publication_batches(MantleStoreBackend::Casita, &conflict_changes)
            .expect_err("conflicting target digests must fail closed");
    assert!(
        err_plan_conflict
            .to_string()
            .starts_with("casita-root-conflict: "),
        "{err_plan_conflict}"
    );

    let _ = fs::remove_dir_all(&dir);
}

struct RejectUnprovedVerifier;

impl AdmissionVerifierPort for RejectUnprovedVerifier {
    fn verify_bundle(&self, _bundle: &ImplBundle) -> AdmissionVerdict {
        AdmissionVerdict::Rejected {
            code: "E_PCC_NO_LEAN_PROOF".to_string(),
            reason: "mantle Ed25519 custody signature does not prove Lean/PCC soundness"
                .to_string(),
        }
    }
}

#[test]
fn mantle_signed_but_unproved_artifact_is_refused_for_execution_admission() {
    let dir = fresh_temp_dir("signed-unproved-refused");
    provision_casita_trust_file(&dir);
    let store = MantleFsStore::open(default_config(dir.clone(), MantleStoreBackend::Casita))
        .expect("open casita");

    // 1. Artifact has a valid Mantle Casita Ed25519 trust-policy custody attestation AND
    //    is even stored as a signed Mantle output envelope!
    let trust_policy = store
        .revalidate_casita_trust_policy()
        .expect("trust policy valid")
        .expect("casita trust policy present");
    let unproved_code = vec![0x90u8; 32];
    let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"unproved-spec"));
    let contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"unproved-contract"));
    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"unproved-abi"));
    let bundle = ImplBundle::build(ImplBundleParams {
        spec_id,
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 10,
        claimed_stack_bytes: 32,
        artifact_bytes: unproved_code.clone(),
        witness_payload: "forged-mantle-only-signature-no-lean-proof".to_string(),
    })
    .expect("build unverified bundle");

    let custody = MantleCustodyAttestation::attest_custody_only(
        &trust_policy,
        "noble-cache-1",
        bundle.artifact_blake3().clone(),
    )
    .expect("Mantle Ed25519 custody check passes");
    assert_eq!(custody.signer_name(), "noble-cache-1");

    let out_pi = MantleOutputPathInfo::for_content(
        &[0x42u8; 20],
        &unproved_code,
        Some(custody.signer_name()),
    )
    .expect("build output pathinfo")
    .to_json_bytes()
    .expect("serialize output pathinfo");
    let _signed_output = store
        .publish_output_envelope(
            &[0x42u8; 20],
            &unproved_code,
            &out_pi,
            Some(custody.signer_name()),
        )
        .expect("Mantle storage custody publish succeeds");

    // 2. Execution admission through Noble's ZeroTrustSlotController MUST still refuse it
    //    because Mantle custody NEVER manufactures an AdmissionReceipt / VerifiedImplSlot!
    let mut policy = SlotSelectionPolicy::with_stack_limit(256);
    policy.required_contract_id = Some(contract_id);
    policy.required_abi_id = Some(abi_id.clone());
    let mut controller = ZeroTrustSlotController::with_default_layout(store, policy);
    let verifier = RejectUnprovedVerifier;

    let err = controller
        .verify_and_admit_bundle(bundle, &verifier)
        .expect_err("Mantle-signed-but-unproved artifact MUST be refused for execution admission");
    assert!(
        err.to_string().contains("VerifierRejected"),
        "expected VerifierRejected, got: {err}"
    );
    assert_eq!(
        controller
            .storage()
            .output_lookup()
            .read_active_slot(&abi_id)
            .expect("read slot"),
        None
    );
    assert_eq!(
        controller
            .storage()
            .read_retention_interest(&abi_id)
            .expect("read retention interest"),
        None
    );

    // Type-level check: VerifiedImplSlot::admit only accepts AdmissionReceipt (cannot accept MantleCustodyAttestation).
    let _: fn(ImplBundle, AdmissionReceipt, Option<_>) -> Result<VerifiedImplSlot, _> =
        VerifiedImplSlot::admit;

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cross_restart_active_slot_reload_incumbent_preference_and_tamper_controls() {
    for backend in [MantleStoreBackend::Snix, MantleStoreBackend::Casita] {
        let dir = fresh_temp_dir(&format!("reopen-incumbent-{}", backend.as_str()));
        if backend == MantleStoreBackend::Casita {
            provision_casita_trust_file(&dir);
        }

        let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"reopen-spec"));
        let contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"reopen-contract"));
        let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"reopen-abi"));

        let v1_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: 48,
            claimed_stack_bytes: 96,
            artifact_bytes: vec![0x90u8, 0x90, 0xc3, 0x90],
            witness_payload: "reopen-v1".to_string(),
        })
        .expect("v1 bundle");
        let v1_art = v1_bundle.artifact_blake3().clone();
        let v1_receipt = mint_verified_receipt(&v1_bundle, 48, 96, Vec::new());
        let v1_slot = VerifiedImplSlot::admit(v1_bundle, v1_receipt, None).expect("admit v1");

        {
            let mut store =
                MantleFsStore::open(default_config(dir.clone(), backend)).expect("open store");
            store.commit_slot_atomic(v1_slot).expect("commit v1");
        }

        // Reopen fresh store instance across simulated process restart!
        let reopened =
            MantleFsStore::open(default_config(dir.clone(), backend)).expect("reopen store");
        let incumbent = reopened
            .read_persisted_active_slot_meta(&abi_id)
            .expect("read persisted active slot meta")
            .expect("persisted active slot meta present");
        assert_eq!(incumbent.schema, MANTLE_ACTIVE_SLOT_META_SCHEMA);
        assert_eq!(incumbent.abi_id, abi_id.to_hex());
        assert_eq!(incumbent.contract_id, contract_id.to_hex());
        assert_eq!(incumbent.spec_id, spec_id.to_hex());
        assert_eq!(incumbent.artifact_blake3, v1_art.to_hex());
        assert_eq!(incumbent.proven_step_bound_at_min, 48);
        assert_eq!(incumbent.proven_stack_bytes, 96);
        assert_eq!(incumbent.execution_model, "x86_64_store_world");

        // 1. Looser candidate (steps=120) must NEVER clobber tighter incumbent (steps=48).
        let looser_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: 120,
            claimed_stack_bytes: 64,
            artifact_bytes: vec![0x31u8, 0xc0, 0xc3],
            witness_payload: "reopen-looser".to_string(),
        })
        .expect("looser bundle");
        let looser_receipt = mint_verified_receipt(&looser_bundle, 120, 64, Vec::new());
        let looser_slot =
            VerifiedImplSlot::admit(looser_bundle, looser_receipt, None).expect("admit looser");
        assert_eq!(
            compare_candidate_against_persisted_incumbent(&incumbent, &looser_slot)
                .expect("compare looser"),
            PreferenceDecision::RetainCurrent
        );

        // 2. Equal steps (48) with strictly tighter stack (64 < 96) is preferred.
        let tighter_stack_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: 48,
            claimed_stack_bytes: 64,
            artifact_bytes: vec![0xb8u8, 0x01, 0x00, 0x00, 0x00, 0xc3],
            witness_payload: "reopen-tighter-stack".to_string(),
        })
        .expect("tighter stack bundle");
        let tighter_stack_receipt =
            mint_verified_receipt(&tighter_stack_bundle, 48, 64, Vec::new());
        let tighter_stack_slot =
            VerifiedImplSlot::admit(tighter_stack_bundle, tighter_stack_receipt, None)
                .expect("admit tighter stack");
        assert_eq!(
            compare_candidate_against_persisted_incumbent(&incumbent, &tighter_stack_slot)
                .expect("compare tighter stack"),
            PreferenceDecision::PreferCandidate(SelectionBasis::ProvenStackBoundStrictlyTighter)
        );

        // 3. Strictly tighter step bound (32 < 48) is preferred.
        let tighter_step_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Avx2,
            claimed_step_bound: 32,
            claimed_stack_bytes: 128,
            artifact_bytes: vec![0xc3u8; 8],
            witness_payload: "reopen-tighter-step".to_string(),
        })
        .expect("tighter step bundle");
        let tighter_step_receipt =
            mint_verified_receipt(&tighter_step_bundle, 32, 128, Vec::new());
        let tighter_step_slot =
            VerifiedImplSlot::admit(tighter_step_bundle, tighter_step_receipt, None)
                .expect("admit tighter step");
        assert_eq!(
            compare_candidate_against_persisted_incumbent(&incumbent, &tighter_step_slot)
                .expect("compare tighter step"),
            PreferenceDecision::PreferCandidate(SelectionBasis::ProvenStepBoundStrictlyTighter)
        );

        // 4. Mismatched contract_id fails closed with E_STORE_CONTRACT_OR_ABI_MISMATCH.
        let other_contract = ContractId::from_digest(Blake3Hex32::of_bytes(b"other-contract"));
        let wrong_contract_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: other_contract,
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: 16,
            claimed_stack_bytes: 32,
            artifact_bytes: vec![0xc3u8; 4],
            witness_payload: "reopen-wrong-contract".to_string(),
        })
        .expect("wrong contract bundle");
        let wrong_contract_receipt =
            mint_verified_receipt(&wrong_contract_bundle, 16, 32, Vec::new());
        let wrong_contract_slot =
            VerifiedImplSlot::admit(wrong_contract_bundle, wrong_contract_receipt, None)
                .expect("admit wrong contract");
        let contract_err =
            compare_candidate_against_persisted_incumbent(&incumbent, &wrong_contract_slot)
                .expect_err("contract mismatch must fail closed");
        assert!(
            contract_err
                .to_string()
                .contains(E_STORE_CONTRACT_OR_ABI_MISMATCH),
            "{contract_err}"
        );

        // 5. Negative control: 1-bit tamper in retention-interests/<abi_id>.json fails with casita-envelope-invalid!
        let interest_path = reopened
            .retention_dir()
            .join(format!("{}.json", abi_id.to_hex()));
        let orig_interest = fs::read(&interest_path).expect("read retention interest");
        let mut tampered_interest: serde_json::Value =
            serde_json::from_slice(&orig_interest).expect("parse retention interest");
        tampered_interest["slot_receipt_blake3"] = serde_json::Value::String("00".repeat(32));
        fs::write(
            &interest_path,
            serde_json::to_vec(&tampered_interest).expect("serialize tampered interest"),
        )
        .expect("write tampered interest");
        let err_interest = reopened
            .read_persisted_active_slot_meta(&abi_id)
            .expect_err("tampered retention-interests must fail closed");
        assert!(
            err_interest.to_string().contains("casita-envelope-invalid"),
            "expected casita-envelope-invalid, got: {err_interest}"
        );
        fs::write(&interest_path, &orig_interest).expect("restore retention interest");

        // 6. Negative control: 1-bit tamper on artifact castore envelope content fails with casita-envelope-invalid!
        let art_root_digest =
            parse_mantle_castore_root_name(&incumbent.artifact_castore_root).expect("parse root");
        let content_path = reopened
            .castore_dir()
            .join(art_root_digest.to_hex())
            .join("content");
        let orig_content = fs::read(&content_path).expect("read artifact content");
        let mut bad_content = orig_content.clone();
        bad_content[0] ^= 0x01;
        fs::write(&content_path, &bad_content).expect("tamper artifact content");
        let err_art = reopened
            .read_persisted_active_slot_meta(&abi_id)
            .expect_err("1-bit artifact tamper must fail closed");
        assert!(
            err_art.to_string().contains("casita-envelope-invalid"),
            "expected casita-envelope-invalid, got: {err_art}"
        );
        fs::write(&content_path, &orig_content).expect("restore artifact content");

        // 7. Negative control: duplicate JSON key in active-meta/<abi_id>.json fails closed!
        let meta_path = reopened
            .active_meta_dir()
            .join(format!("{}.json", abi_id.to_hex()));
        let orig_meta = fs::read(&meta_path).expect("read active meta");
        fs::write(&meta_path, b"{\"schema\":\"a\",\"schema\":\"b\"}").expect("write dup key meta");
        let err_dup = reopened
            .read_persisted_active_slot_meta(&abi_id)
            .expect_err("duplicate JSON keys must fail closed");
        assert!(
            err_dup.to_string().contains("casita-envelope-invalid"),
            "{err_dup}"
        );
        fs::write(&meta_path, &orig_meta).expect("restore active meta");

        let _ = fs::remove_dir_all(&dir);
    }
}

#[test]
fn crunch_bridge_export_verify_roundtrip_and_negative_controls() {
    let dir = fresh_temp_dir("crunch-bridge");
    provision_casita_trust_file(&dir);
    let mut store =
        MantleFsStore::open(default_config(dir.clone(), MantleStoreBackend::Casita))
            .expect("open casita");

    let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"bridge-spec"));
    let contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"bridge-contract"));
    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"bridge-abi"));
    let contract = ContractEntry::build(ContractEntryParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        sw_import_id: SwImportIdHex::from_digest(Blake3Hex32::of_bytes(b"bridge-sw")),
        proof_context_id: ProofContextId::from_digest(Blake3Hex32::of_bytes(b"bridge-ctx")),
        isa_required: IsaTarget::X86_64Baseline,
        max_stack_bytes: 256,
        required_leakage_policy: None,
    })
    .expect("contract");
    store.put_contract(&contract).expect("put contract");

    let bundle = ImplBundle::build(ImplBundleParams {
        spec_id,
        contract_id,
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 64,
        claimed_stack_bytes: 128,
        artifact_bytes: vec![0x90u8, 0x90, 0x90, 0xc3],
        witness_payload: "bridge-witness".to_string(),
    })
    .expect("bundle");
    let wire = bundle.to_wire_bytes().expect("wire");
    let _ = store
        .put_chunked_bundle_payload(
            bundle.bundle_blake3(),
            &wire,
            MantlePayloadKind::ProofBaseChunk,
        )
        .expect("chunked bundle");
    let receipt = mint_verified_receipt(&bundle, 64, 128, Vec::new());
    let slot = VerifiedImplSlot::admit(bundle, receipt, None).expect("admit");
    store.commit_slot_atomic(slot).expect("commit");

    let digest20 = [0x33u8; 20];
    let pathinfo = MantleOutputPathInfo::for_content(&digest20, b"bridge-out", Some("noble-cache-1"))
        .expect("pathinfo")
        .to_json_bytes()
        .expect("pathinfo json");
    let _ = store
        .publish_output_envelope(&digest20, b"bridge-out", &pathinfo, Some("noble-cache-1"))
        .expect("publish output");

    // Export, serialize, parse back, and verify on a reopened store.
    let export = store.export_crunch_bridge().expect("export crunch bridge");
    assert_eq!(export.schema, MANTLE_CRUNCH_BRIDGE_EXPORT_SCHEMA);
    assert_eq!(export.backend, MantleStoreBackend::Casita);
    assert_eq!(export.exported_slots.len(), 1);
    assert_eq!(export.retention_interests.len(), 1);
    assert_eq!(export.output_roots.len(), 1);
    assert!(export.castore_roots.len() >= 3);

    let json_bytes = export
        .to_canonical_json_bytes()
        .expect("serialize bridge export");
    let parsed =
        MantleCrunchBridgeExport::from_json_bytes(&json_bytes).expect("parse bridge export");
    assert_eq!(parsed, export);

    let reopened =
        MantleFsStore::open(default_config(dir.clone(), MantleStoreBackend::Casita))
            .expect("reopen casita");
    reopened
        .verify_crunch_bridge_export(&parsed)
        .expect("verify crunch bridge export");

    // Negative control 1: tampered export_blake3 fails closed.
    let mut bad_export = parsed.clone();
    bad_export.export_blake3 = "ff".repeat(32);
    let bad_digest_err = bad_export
        .validate()
        .expect_err("tampered export_blake3 must fail closed");
    assert!(
        bad_digest_err
            .to_string()
            .contains("casita-envelope-invalid"),
        "{bad_digest_err}"
    );

    // Negative control 2: wrong backend store refuses export with store-backend-mismatch.
    let snix_dir = fresh_temp_dir("crunch-bridge-snix");
    let snix_store =
        MantleFsStore::open(default_config(snix_dir.clone(), MantleStoreBackend::Snix))
            .expect("open snix");
    let backend_err = snix_store
        .verify_crunch_bridge_export(&parsed)
        .expect_err("snix store must reject casita bridge export");
    assert!(
        backend_err.to_string().contains("store-backend-mismatch"),
        "{backend_err}"
    );

    // Negative control 3: 1-bit tamper on a persisted castore envelope fails BOTH export and verify!
    let first_root = parse_mantle_castore_root_name(&parsed.castore_roots[0]).expect("parse root");
    let content_path = reopened
        .castore_dir()
        .join(first_root.to_hex())
        .join("content");
    let orig_bytes = fs::read(&content_path).expect("read content");
    let mut flipped = orig_bytes.clone();
    flipped[0] ^= 0x01;
    fs::write(&content_path, &flipped).expect("flip 1 bit");

    let export_err = reopened
        .export_crunch_bridge()
        .expect_err("export must fail closed on tampered castore envelope");
    assert!(
        export_err.to_string().contains("casita-envelope-invalid"),
        "{export_err}"
    );
    let verify_err = reopened
        .verify_crunch_bridge_export(&parsed)
        .expect_err("verify must fail closed on tampered castore envelope");
    assert!(
        verify_err.to_string().contains("casita-envelope-invalid"),
        "{verify_err}"
    );

    fs::write(&content_path, &orig_bytes).expect("restore content");
    reopened
        .verify_crunch_bridge_export(&parsed)
        .expect("verify succeeds after restoring content");

    let _ = fs::remove_dir_all(&dir);
    let _ = fs::remove_dir_all(&snix_dir);
}
