#![forbid(unsafe_code)]
//! Live Multi-Peer Iroh QUIC E2E Test:
//! Foundry Tournament -> Pinned `(spec_id, contract_id, abi_id)` Gossip Admission ->
//! `/store/index.json` (`noble-content-store/v1`) Static-Mirror Bridge Export ->
//! Adversarial Spec/Contract Spoofing & Corrupt-Blob Fail-Closed Rejection.
//!
//! Always uses fresh tempdirs; NEVER touches any running service state directory.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use noble_iroh_store::core::{
    AbiId, AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort, AuthorId, Blake3Hex32,
    BlobStorePort, BundleHash, CalleeBindingParams, CalleeBindingRecord, CertifiedCheckerMetadata,
    ContractId, ImplBundle, ImplBundleParams, IsaTarget, PeakStackBinding, SpecId,
};
use noble_code_bind_fixture::{CodeBindFixture, X86_ROOT};
use noble_iroh_store::foundry_daemon::{
    run_live_autonomous_foundry_cycle, FoundryCandidateProof, FoundryProofKit,
};
use noble_iroh_store::gossip_mesh::{
    send_gossip_message, GossipMeshConfig, GossipMeshNode, GossipWireMessage, PeerExchangePolicy,
    SubscribedSpecBinding, E_GOSSIP_SPEC_BINDING_MISMATCH, MAX_GOSSIP_HOPS,
};
use noble_iroh_store::store_bridge::{
    export_store_bridge, verify_store_bridge_dir, StoreIndexV1, StoreObjectV1, VerificationTier,
    E_STORE_BRIDGE_BLOB_HASH_MISMATCH, E_STORE_BRIDGE_MISSING_BLOB, E_STORE_BRIDGE_TORN_SLOT,
    STORE_INDEX_SCHEMA_V1, STORE_OBJECT_SCHEMA_V1,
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

static E2E_SEQ: AtomicU64 = AtomicU64::new(1);

struct ScopedTempDir(PathBuf);

impl ScopedTempDir {
    fn new(label: &str) -> Self {
        let seq = E2E_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-foundry-bridge-e2e-{label}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create e2e temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScopedTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tools dir")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn mint_e2e_receipt(bundle: &ImplBundle, summary: &str) -> AdmissionReceipt {
    let checker = *blake3::hash(b"foundry-bridge-e2e-checker").as_bytes();
    let policy = ConsumerAdmissionPolicy::strict(checker).expect("strict policy");
    let dom = InputDomain::new("e2e_unit", BTreeMap::new()).expect("domain");
    let step_b = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        dom.clone(),
        BoundExpr::Const(bundle.claimed_step_bound()),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::InclusiveNativeInsnCount,
        "FoundryBridgeE2E.step",
    )
    .expect("step bound");
    let stack_b = ProvenBound::new(
        ResourceUnit::StackBytes,
        dom,
        BoundExpr::Const(bundle.claimed_stack_bytes()),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::StaticPeakStackBytes,
        "FoundryBridgeE2E.stack",
    )
    .expect("stack bound");
    let thm = |name: &str| {
        TheoremRef::new("FoundryBridgeE2E", name, *blake3::hash(name.as_bytes()).as_bytes())
            .expect("theorem ref")
    };
    let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
    let auth = policy
        .mint_verified_authority(*blake3::hash(bundle.artifact_bytes()).as_bytes())
        .expect("verified authority");
    let ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: "foundry_bridge_e2e".to_string(),
            artifact_blake3: *bundle.artifact_blake3().as_bytes(),
            source_ssa_blake3: *blake3::hash(b"foundry_bridge_e2e_ssa").as_bytes(),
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
    .expect("research evidence");
    let cap = policy
        .authorize(&ev, ReleaseProfile::CallableCallee)
        .expect("authorize capability");
    let binding = CalleeBindingRecord::new(CalleeBindingParams {
        entry_precondition: "SWEntryPreSat".to_string(),
        target_offset: 0,
        callee_bytes_blake3: bundle.artifact_blake3().clone(),
        contract_id: bundle.contract_id().clone(),
        exec_fn: "ExecStoreWorldLinked".to_string(),
        peak_stack_fn: PeakStackBinding::new("peakStack", bundle.claimed_stack_bytes())
            .expect("peak stack binding"),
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
            proven_stack_bound: stack_b,
            callee_binding: binding,
            checker_summary: summary.to_string(),
        },
    )
    .expect("admission receipt")
}

struct StrictE2eVerifier;

impl AdmissionVerifierPort for StrictE2eVerifier {
    fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
        if bundle.witness_payload() == "E2E_VERIFIED_WITNESS" {
            AdmissionVerdict::Verified(Box::new(mint_e2e_receipt(bundle, "e2e-verified-ok")))
        } else {
            AdmissionVerdict::Rejected {
                code: "E_E2E_BAD_WITNESS".to_string(),
                reason: "witness rejected".to_string(),
            }
        }
    }
}

fn build_e2e_bundle(
    spec_id: &SpecId,
    contract_id: &ContractId,
    abi_id: &AbiId,
    step_bound: u64,
    stack_bytes: u64,
    artifact_bytes: &[u8],
) -> ImplBundle {
    ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Avx512,
        claimed_step_bound: step_bound,
        claimed_stack_bytes: stack_bytes,
        artifact_bytes: artifact_bytes.to_vec(),
        witness_payload: "E2E_VERIFIED_WITNESS".to_string(),
    })
    .expect("build e2e ImplBundle")
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn live_two_peer_quic_foundry_gossip_to_store_bridge_and_negative_controls() {
    let work = ScopedTempDir::new("quic-foundry-bridge");
    let repo_root = repo_root_dir();

    // 1. Run a live autonomous foundry tournament on the canonical `blake3` standard
    //    to source the real frozen 3-layer caller identity `(spec_id, contract_id, abi_id)`.
    //    Candidates carry real Lean 4.35 code-bound proofs (toy semantics from the fixture).
    let fixture = CodeBindFixture::get();
    let mut proofs: Vec<_> = fixture.proofs.iter().collect();
    proofs.sort_by_key(|p| std::cmp::Reverse(p.x86_code.len()));
    let kit = FoundryProofKit {
        checkpoint: &fixture.checkpoint,
        limits: fixture.limits,
        target_root: X86_ROOT,
        statement: CodeBindFixture::x86_statement(),
        binding: fixture.x86_binding(),
        extra_isa_policies: Vec::new(),
        candidates: proofs
            .into_iter()
            .map(|p| FoundryCandidateProof {
                code: &p.x86_code,
                nld1: &p.nld1,
                isa_profile_override: None,
                target_root_override: None,
            })
            .collect(),
    };
    let foundry_log = run_live_autonomous_foundry_cycle(
        &repo_root,
        "blake3",
        2,
        "foundry-bridge-e2e".to_string(),
        &kit,
    )
    .expect("live autonomous foundry cycle must pass");
    foundry_log
        .verify_hash_chain()
        .expect("foundry audit log hash chain must verify");
    assert_eq!(foundry_log.mutation_kill_rate_bps, 10_000);
    assert_eq!(foundry_log.active_rx_region_count, 1);
    assert!(foundry_log.admitted_count >= 1);
    assert_eq!(foundry_log.rejected_count, 7);

    let spec_id = SpecId::parse_hex(&foundry_log.spec_id_hex).expect("parse foundry spec_id");
    let contract_id =
        ContractId::parse_hex(&foundry_log.contract_id_hex).expect("parse foundry contract_id");
    let abi_id = AbiId::parse_hex(&foundry_log.abi_id_hex).expect("parse foundry abi_id");
    let pinned = SubscribedSpecBinding::new(spec_id.clone(), contract_id.clone(), abi_id.clone());

    let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> = Arc::new(StrictE2eVerifier);

    let peer_a_dir = work.path().join("peer-a");
    let peer_b_dir = work.path().join("peer-b");

    // 2. Spin up Peer B (consumer with mandatory pinned `(spec_id, contract_id, abi_id)` binding)
    //    and Peer A (publisher) over real Iroh QUIC on fresh tempdirs.
    let (peer_b, _) = GossipMeshNode::open_and_bind_with_spec_bindings(
        GossipMeshConfig {
            data_dir: peer_b_dir.clone(),
            subscribed_abis: Vec::new(),
            seed_peers: Vec::new(),
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        vec![pinned.clone()],
        Arc::clone(&verifier),
    )
    .await
    .expect("bind Peer B");
    let peer_b_task = peer_b.spawn_accept_loop();

    let (peer_a, _) = GossipMeshNode::open_and_bind(
        GossipMeshConfig {
            data_dir: peer_a_dir.clone(),
            subscribed_abis: Vec::new(),
            seed_peers: vec![peer_b.endpoint_addr()],
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        Arc::clone(&verifier),
    )
    .await
    .expect("bind Peer A");
    let peer_a_task = peer_a.spawn_accept_loop();

    peer_a
        .connect_and_hello(peer_b.endpoint_addr())
        .await
        .expect("Peer A hello Peer B");

    // 3. Peer A publishes a valid bundle matching the foundry's pinned `(spec_id, contract_id, abi_id)`
    //    -> gossips over live Iroh QUIC to Peer B -> Peer B verifies and commits slot!
    let honest_artifact = b"\x48\x31\xc0\x90\xc3";
    let honest_bundle = build_e2e_bundle(&spec_id, &contract_id, &abi_id, 64, 48, honest_artifact);
    let honest_wire = honest_bundle.to_wire_bytes().expect("wire bytes");
    let expected_wire_blob_hash = BundleHash::of_bytes(&honest_wire);
    let expected_artifact_b3 = Blake3Hex32::of_bytes(honest_artifact);

    let published_hash = peer_a
        .publish_and_gossip(AuthorId::parse("foundry-peer-a").unwrap(), &honest_bundle)
        .await
        .expect("Peer A publish_and_gossip honest bundle");
    assert_eq!(published_hash, expected_wire_blob_hash);

    let admitted_slot = peer_b
        .current_slot(&abi_id)
        .expect("slot lock")
        .expect("Peer B must admit honest foundry bundle");
    assert_eq!(admitted_slot.spec_id(), &spec_id);
    assert_eq!(admitted_slot.contract_id(), &contract_id);
    assert_eq!(admitted_slot.abi_id(), &abi_id);
    assert_eq!(admitted_slot.artifact_blake3(), &expected_artifact_b3);
    assert_eq!(admitted_slot.bundle_blake3(), honest_bundle.bundle_blake3());
    assert_eq!(peer_b.peer_strikes(&peer_a.endpoint_id()).unwrap(), 0);

    // 4. Negative Control (a): Peer A sends matching-abi_id bundle with WRONG spec_id (and tighter bounds).
    //    Peer B MUST reject fail-closed, quarantine `(hash, abi_id)`, strike Peer A, and keep committed slot intact!
    let wrong_spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"spoofed-spec-id-attack"));
    let spoof_spec_bundle = build_e2e_bundle(
        &wrong_spec_id,
        &contract_id,
        &abi_id,
        16,
        16,
        b"\xb8\x01\x00\x00\x00\xc3",
    );
    let spoof_spec_wire = spoof_spec_bundle.to_wire_bytes().unwrap();
    let spoof_spec_hash = peer_a.blobs().put_blob(&spoof_spec_wire).unwrap();
    let spoof_spec_msg = GossipWireMessage::GossipAnnounce {
        origin_peer_id: peer_a.endpoint_id().to_string(),
        abi_id: abi_id.to_hex(),
        artifact_blake3: spoof_spec_bundle.artifact_blake3().to_hex(),
        bundle_hash: spoof_spec_hash.to_hex(),
        step_bound: 16,
        stack_bytes: 16,
        hop_ttl: MAX_GOSSIP_HOPS,
    };
    let err_spec = send_gossip_message(peer_a.endpoint(), peer_b.endpoint_addr(), &spoof_spec_msg)
        .await
        .expect_err("wrong spec_id must be rejected fail-closed");
    assert!(
        err_spec.to_string().contains(E_GOSSIP_SPEC_BINDING_MISMATCH),
        "expected {E_GOSSIP_SPEC_BINDING_MISMATCH}, got: {err_spec}"
    );
    assert!(
        peer_b.is_quarantined(&spoof_spec_hash, &abi_id).unwrap(),
        "spoofed spec_id bundle must be quarantined"
    );
    assert_eq!(
        peer_b.peer_strikes(&peer_a.endpoint_id()).unwrap(),
        1,
        "Peer B must strike Peer A for spoofed spec_id"
    );
    assert_eq!(
        peer_b.current_slot(&abi_id).unwrap().unwrap().artifact_blake3(),
        &expected_artifact_b3,
        "committed slot must not be overwritten by spoofed spec_id"
    );

    // 5. Negative Control (b): Peer A sends matching-abi_id + matching-spec_id bundle with WRONG contract_id.
    //    Peer B MUST reject fail-closed, quarantine `(hash, abi_id)`, strike Peer A again, and keep committed slot intact!
    let wrong_contract_id =
        ContractId::from_digest(Blake3Hex32::of_bytes(b"spoofed-contract-id-attack"));
    let spoof_contract_bundle = build_e2e_bundle(
        &spec_id,
        &wrong_contract_id,
        &abi_id,
        8,
        16,
        b"\xb8\x02\x00\x00\x00\xc3",
    );
    let spoof_contract_wire = spoof_contract_bundle.to_wire_bytes().unwrap();
    let spoof_contract_hash = peer_a.blobs().put_blob(&spoof_contract_wire).unwrap();
    let spoof_contract_msg = GossipWireMessage::GossipAnnounce {
        origin_peer_id: peer_a.endpoint_id().to_string(),
        abi_id: abi_id.to_hex(),
        artifact_blake3: spoof_contract_bundle.artifact_blake3().to_hex(),
        bundle_hash: spoof_contract_hash.to_hex(),
        step_bound: 8,
        stack_bytes: 16,
        hop_ttl: MAX_GOSSIP_HOPS,
    };
    let err_contract =
        send_gossip_message(peer_a.endpoint(), peer_b.endpoint_addr(), &spoof_contract_msg)
            .await
            .expect_err("wrong contract_id must be rejected fail-closed");
    assert!(
        err_contract
            .to_string()
            .contains(E_GOSSIP_SPEC_BINDING_MISMATCH),
        "expected {E_GOSSIP_SPEC_BINDING_MISMATCH}, got: {err_contract}"
    );
    assert!(
        peer_b
            .is_quarantined(&spoof_contract_hash, &abi_id)
            .unwrap(),
        "spoofed contract_id bundle must be quarantined"
    );
    assert_eq!(
        peer_b.peer_strikes(&peer_a.endpoint_id()).unwrap(),
        2,
        "Peer B must strike Peer A for spoofed contract_id"
    );
    assert_eq!(
        peer_b.current_slot(&abi_id).unwrap().unwrap().artifact_blake3(),
        &expected_artifact_b3,
        "committed slot must not be overwritten by spoofed contract_id"
    );

    // 6. Export Peer B's verified data_dir via `export_store_bridge` AND via the live CLI binary!
    let bridge_out = work.path().join("static-mirror-lib");
    let report = export_store_bridge(&peer_b_dir, &bridge_out)
        .expect("Peer B export_store_bridge must succeed");
    assert_eq!(report.schema, STORE_INDEX_SCHEMA_V1);
    assert_eq!(report.count, 1);

    let index_path = bridge_out.join("store/index.json");
    let object_path = bridge_out
        .join("store/objects")
        .join(format!("{}.json", expected_artifact_b3.to_hex()));
    assert!(index_path.is_file());
    assert!(object_path.is_file());

    let index_parsed: StoreIndexV1 =
        serde_json::from_slice(&fs::read(&index_path).unwrap()).expect("parse store/index.json");
    assert_eq!(index_parsed.schema, STORE_INDEX_SCHEMA_V1);
    assert_eq!(index_parsed.count, 1);
    assert_eq!(index_parsed.items.len(), 1);
    let item = &index_parsed.items[0];
    assert_eq!(item.spec_id, spec_id.to_hex());
    assert_eq!(item.contract_id, contract_id.to_hex());
    assert_eq!(item.abi_id, abi_id.to_hex());
    assert_eq!(item.artifact_blake3, expected_artifact_b3.to_hex());
    assert_eq!(item.bundle_hash, honest_bundle.bundle_blake3().to_hex());
    assert_eq!(item.verification_tier, VerificationTier::T1NativeBytes);
    assert_eq!(item.step_bound, 64);
    assert_eq!(item.stack_bytes, 48);
    assert!(item.provenance_verified);

    let obj_parsed: StoreObjectV1 =
        serde_json::from_slice(&fs::read(&object_path).unwrap()).expect("parse store object JSON");
    assert_eq!(obj_parsed.schema, STORE_OBJECT_SCHEMA_V1);
    assert_eq!(obj_parsed.spec_id, spec_id.to_hex());
    assert_eq!(obj_parsed.contract_id, contract_id.to_hex());
    assert_eq!(obj_parsed.abi_id, abi_id.to_hex());
    assert_eq!(obj_parsed.artifact_blake3, expected_artifact_b3.to_hex());
    assert_eq!(obj_parsed.bundle_hash, honest_bundle.bundle_blake3().to_hex());
    assert_eq!(obj_parsed.verification_tier, VerificationTier::T1NativeBytes);
    assert_eq!(obj_parsed.step_bound, 64);
    assert_eq!(obj_parsed.stack_bytes, 48);
    assert!(obj_parsed.provenance_verified);

    let verified_tree = verify_store_bridge_dir(&bridge_out).expect("verify bridge dir");
    assert_eq!(verified_tree.manifest_blake3.to_hex(), report.manifest_blake3);

    // 7. Also verify live CLI `noble-iroh-store export-store-bridge --data-dir ... --out-dir ... --json`
    //    produces byte-identical `store/index.json` and identical `manifest_blake3`!
    let bridge_cli_out = work.path().join("static-mirror-cli");
    let bin = env!("CARGO_BIN_EXE_noble-iroh-store");
    let cli_output = Command::new(bin)
        .args([
            "export-store-bridge",
            "--data-dir",
            peer_b_dir.to_str().unwrap(),
            "--out-dir",
            bridge_cli_out.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("invoke noble-iroh-store export-store-bridge");
    assert!(
        cli_output.status.success(),
        "export-store-bridge CLI must succeed; stderr={}",
        String::from_utf8_lossy(&cli_output.stderr)
    );
    let cli_json: serde_json::Value =
        serde_json::from_slice(&cli_output.stdout).expect("parse CLI JSON");
    assert_eq!(cli_json["schema"], STORE_INDEX_SCHEMA_V1);
    assert_eq!(cli_json["count"], 1);
    assert_eq!(cli_json["manifest_blake3"], report.manifest_blake3);
    assert_eq!(
        fs::read(bridge_out.join("store/index.json")).unwrap(),
        fs::read(bridge_cli_out.join("store/index.json")).unwrap(),
        "CLI and library export must produce byte-identical store/index.json"
    );

    // Shut down live QUIC peers before mutating Peer B's disk for tamper negative controls.
    peer_a_task.abort();
    peer_b_task.abort();
    peer_a.close().await;
    peer_b.close().await;

    // 8. Negative Control (c): Corrupt blob on disk in Peer B's `<data_dir>/blobs/` ->
    //    BOTH `export_store_bridge` AND CLI MUST fail closed (`E_STORE_BRIDGE_BLOB_HASH_MISMATCH`)
    //    and write ZERO output files!
    let blob_file = peer_b_dir
        .join("blobs")
        .join(format!("{}.blob", expected_wire_blob_hash.to_hex()));
    let original_blob_bytes = fs::read(&blob_file).expect("read original blob");
    let mut tampered_blob = original_blob_bytes.clone();
    tampered_blob[0] ^= 0x80;
    fs::write(&blob_file, &tampered_blob).expect("corrupt blob on disk");

    let corrupt_out = work.path().join("out-after-corrupt-blob");
    let err_corrupt = export_store_bridge(&peer_b_dir, &corrupt_out)
        .expect_err("corrupt blob on disk must fail closed");
    assert_eq!(err_corrupt.code(), E_STORE_BRIDGE_BLOB_HASH_MISMATCH);
    assert!(!corrupt_out.join("store/index.json").exists());

    let cli_corrupt = Command::new(bin)
        .args([
            "export-store-bridge",
            "--data-dir",
            peer_b_dir.to_str().unwrap(),
            "--out-dir",
            corrupt_out.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("invoke CLI on corrupt blob");
    assert!(
        !cli_corrupt.status.success(),
        "CLI export-store-bridge must exit non-zero on corrupt blob"
    );
    assert!(
        String::from_utf8_lossy(&cli_corrupt.stderr).contains(E_STORE_BRIDGE_BLOB_HASH_MISMATCH),
        "CLI stderr must report {E_STORE_BRIDGE_BLOB_HASH_MISMATCH}"
    );

    // 9. Negative Control (d): Missing blob on disk -> `E_STORE_BRIDGE_MISSING_BLOB`.
    fs::remove_file(&blob_file).expect("remove blob");
    let missing_out = work.path().join("out-after-missing-blob");
    let err_missing = export_store_bridge(&peer_b_dir, &missing_out)
        .expect_err("missing blob on disk must fail closed");
    assert_eq!(err_missing.code(), E_STORE_BRIDGE_MISSING_BLOB);

    // 10. Negative Control (e): Restore blob, corrupt committed `.slot.json` -> `E_STORE_BRIDGE_TORN_SLOT`.
    fs::write(&blob_file, &original_blob_bytes).expect("restore blob");
    let slot_file = peer_b_dir
        .join("slots")
        .join(format!("{}.slot.json", abi_id.to_hex()));
    fs::write(&slot_file, b"{corrupt-slot-json").expect("corrupt slot json");
    let torn_out = work.path().join("out-after-torn-slot");
    let err_torn = export_store_bridge(&peer_b_dir, &torn_out)
        .expect_err("corrupt slot receipt must fail closed");
    assert_eq!(err_torn.code(), E_STORE_BRIDGE_TORN_SLOT);
}

#[test]
fn p1_3_foundry_dossier_loader_rejects_tampered_theorem_hash_and_commented_theorem() {
    use noble_iroh_store::foundry_daemon::{
        FrozenFoundrySpec, FoundryDaemonErrorKind, FOUNDRY_STANDARDS_DIR_REL,
        FOUNDRY_STANDARDS_LIB_REL,
    };
    use noble_store_core::spec_market::{SelectionObjective, TargetIsa};
    use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
    use std::collections::BTreeMap;

    let repo_root = repo_root_dir();
    let fixture = CodeBindFixture::get();
    let mut stmts = BTreeMap::new();
    let mut bindings = BTreeMap::new();
    let key = (
        NpkgCoreIsaProfile::X86_64Avx2.as_str().to_string(),
        "noble_blake3_kernel".to_string(),
    );
    stmts.insert(key.clone(), CodeBindFixture::x86_statement());
    bindings.insert(key, fixture.x86_binding());

    let blake3_dossier = repo_root
        .join(FOUNDRY_STANDARDS_DIR_REL)
        .join("blake3.standard.json");
    let raw = fs::read_to_string(&blake3_dossier).expect("read blake3.standard.json");

    // 1. Tamper `standard_spec_theorem_blake3` by 1 hex char -> must fail closed!
    let mut v_bad_thm: serde_json::Value = serde_json::from_str(&raw).expect("parse dossier");
    v_bad_thm["dossier"]["standard_spec_binding"]["standard_spec_theorem_blake3"] =
        serde_json::Value::String("a".repeat(64));
    let work = ScopedTempDir::new("p1-3-neg");
    let bad_dossier_path = work.path().join("blake3.bad.json");
    fs::write(
        &bad_dossier_path,
        serde_json::to_string_pretty(&v_bad_thm).unwrap(),
    )
    .expect("write tampered dossier");
    let err1 = FrozenFoundrySpec::load_from_standard_dossier_file(
        &bad_dossier_path,
        &repo_root,
        TargetIsa::X86_64,
        SelectionObjective::ParetoDominates,
        stmts.clone(),
        bindings.clone(),
    )
    .expect_err("tampered standard_spec_theorem_blake3 MUST fail closed");
    assert_eq!(err1.kind, FoundryDaemonErrorKind::SpecInvalid);
    assert!(
        err1.message.contains("standard_spec_theorem_blake3"),
        "unexpected error: {err1}"
    );

    // 2. Fake repo root where `NobleStandardsSpecLib.lean` has the theorem only inside a Lean comment!
    let fake_repo = work.path().join("fake-repo");
    let fake_lib = fake_repo.join(FOUNDRY_STANDARDS_LIB_REL);
    fs::create_dir_all(fake_lib.parent().unwrap()).expect("mkdir fake proofs");
    fs::write(
        &fake_lib,
        "-- theorem std_blake3_compress_matches_official_kat : True := trivial\n",
    )
    .expect("write commented-only lean lib");
    let err2 = FrozenFoundrySpec::load_from_standard_dossier_file(
        &blake3_dossier,
        &fake_repo,
        TargetIsa::X86_64,
        SelectionObjective::ParetoDominates,
        stmts,
        bindings,
    )
    .expect_err("commented-out correspondence theorem MUST fail closed");
    assert_eq!(err2.kind, FoundryDaemonErrorKind::SpecInvalid);
}
