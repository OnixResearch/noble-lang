#![forbid(unsafe_code)]
//! Live Integration Tests for Wave 15 Distributed World Store Daemon:
//! 1. Live 3-Node Multi-Hop Iroh QUIC Gossip (`A <-> B <-> C`, A & C never share addresses)
//! 2. Byzantine Gossip Quarantine (tampered/forged-cost floods rejected & never re-gossiped)
//! 3. Daemon Crash/Restart Persistence (deterministic EndpointId, slots, docs, peers) & Pinned-Slot GC
//! 4. Native `verify-npkg --require-replayed` Subprocess Adapter (positive + all fail-closed controls)
//! 5. CLI `daemon` + `gc` subcommand live subprocess smoke test.

use std::fs;
use std::io::{BufRead as _, BufReader};
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use noble_iroh_store::core::{
    AbiId, AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort, AuthorId, Blake3Hex32,
    BlobStorePort, BundleHash, CalleeBindingParams, CalleeBindingRecord, CertifiedCheckerMetadata,
    ContractId, DocIndexPort, ImplBundle, ImplBundleParams, IsaTarget, PeakStackBinding,
    SlotTablePort, SpecId, WorldStoreSyncEngine,
};
use noble_iroh_store::disk_store::{DataDirLayout, DiskBlobStore, DiskDocIndex};
use noble_iroh_store::fs_slot::AtomicFsSlotTable;
use noble_iroh_store::gossip_mesh::{
    send_gossip_message, GossipMeshConfig, GossipMeshNode, GossipWireMessage, PeerExchangePolicy,
    MAX_GOSSIP_HOPS,
};
use noble_iroh_store::witness_adapter::{
    NpkgPubkeySource, NpkgWitnessConfig, SubprocessNpkgVerifier, NPKG_WITNESS_SCHEMA,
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

static TEST_SEQ: AtomicU64 = AtomicU64::new(1);

fn temp_dir(label: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-iroh-daemon-test-{label}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create test temp dir");
    dir
}

struct StrictTagVerifier;

fn make_test_theorem_ref(name: &str) -> TheoremRef {
    TheoremRef::new(
        "DaemonTest",
        name,
        *blake3::hash(name.as_bytes()).as_bytes(),
    )
    .expect("theorem ref")
}

fn make_test_research_evidence(
    bundle: &ImplBundle,
    checker_digest: [u8; 32],
    step_bound: Option<u64>,
    stack_bytes: u64,
) -> (ResearchEvidence, ProvenBound) {
    let policy = ConsumerAdmissionPolicy::strict(checker_digest).expect("policy");
    let dom = InputDomain::new("unit", BTreeMap::new()).expect("domain");
    let stack_b = ProvenBound::new(
        ResourceUnit::StackBytes,
        dom.clone(),
        BoundExpr::Const(stack_bytes),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::StaticPeakStackBytes,
        "DaemonTest.stack",
    )
    .expect("stack bound");
    let exec_ev = match step_bound {
        Some(steps) => ResourceEvidence::proven(
            ProvenBound::new(
                ResourceUnit::InclusiveNativeInstructions,
                dom,
                BoundExpr::Const(steps),
                ExecutionModel::X86_64StoreWorld,
                AccountingRule::InclusiveNativeInsnCount,
                "DaemonTest.steps",
            )
            .expect("step bound"),
        ),
        None => ResourceEvidence::NotEstablished,
    };
    let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
    let auth = policy
        .mint_verified_authority(*blake3::hash(bundle.artifact_bytes()).as_bytes())
        .expect("authority");
    let ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: "daemon_test".to_string(),
            artifact_blake3: *bundle.artifact_blake3().as_bytes(),
            source_ssa_blake3: *blake3::hash(b"daemon_ssa").as_bytes(),
            spec_id: Some(spec_bytes),
            checker_digest,
            statement_authority: auth,
        },
        ExecutionModel::X86_64StoreWorld,
        ProofScope::UnboundedSymbolic,
        AdapterSoundnessMeta {
            stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
            entry_precondition: EntryPreconditionWitness::Inhabited(make_test_theorem_ref("entry")),
            resource_observer: ResourceObserverKind::ConcreteComputable,
        },
        EstablishedProperties {
            return_value: PropertyStatus::Established(make_test_theorem_ref("ret")),
            final_memory: CallerVisibleMemoryObligations {
                output_bytes_match_source: PropertyStatus::Established(make_test_theorem_ref(
                    "out",
                )),
                preservation_outside_write_footprint: PropertyStatus::Established(
                    make_test_theorem_ref("pres"),
                ),
                private_frame_extent: PropertyStatus::Established(make_test_theorem_ref("frame")),
                stack_safety: PropertyStatus::Established(make_test_theorem_ref("ss")),
                return_slot_integrity: PropertyStatus::Established(make_test_theorem_ref("rs")),
                region_frame_disjointness: PropertyStatus::Established(make_test_theorem_ref("rd")),
                stack_bound: PropertyStatus::Established(stack_b.clone()),
            },
            spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                spec_id: spec_bytes,
                behavioral_spec_ref: make_test_theorem_ref("spec"),
            }),
            termination: PropertyStatus::Established(make_test_theorem_ref("term")),
            execution_bound: exec_ev,
            access_safety: PropertyStatus::Established(make_test_theorem_ref("acc")),
            abi_restoration: PropertyStatus::Established(make_test_theorem_ref("abi")),
            leakage: None,
        },
    )
    .expect("research evidence");
    (ev, stack_b)
}

fn mint_test_receipt(
    bundle: &ImplBundle,
    step_bound: u64,
    stack_bytes: u64,
    note: &str,
) -> AdmissionVerdict {
    let checker_digest = *blake3::hash(b"daemon-test-triple-kernel").as_bytes();
    let (evidence, stack_b) =
        make_test_research_evidence(bundle, checker_digest, Some(step_bound), stack_bytes);
    let policy = ConsumerAdmissionPolicy::strict(checker_digest).expect("policy");
    let capability = match policy.authorize(&evidence, ReleaseProfile::CallableCallee) {
        Ok(c) => c,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: "E_TEST_AUTH".to_string(),
                reason: e.to_string(),
            }
        }
    };
    let callee_binding = match CalleeBindingRecord::new(CalleeBindingParams {
        entry_precondition: "SWEntryPreSat".to_string(),
        target_offset: 0,
        callee_bytes_blake3: bundle.artifact_blake3().clone(),
        contract_id: bundle.contract_id().clone(),
        exec_fn: "ExecStoreWorldLinked".to_string(),
        peak_stack_fn: PeakStackBinding::new("peakStack", stack_bytes.max(1)).expect("stack"),
        transitive_deps: Vec::new(),
    }) {
        Ok(cb) => cb,
        Err(e) => {
            return AdmissionVerdict::Rejected {
                code: "E_TEST_BINDING".to_string(),
                reason: e.to_string(),
            }
        }
    };
    match AdmissionReceipt::from_capability(
        &capability,
        CertifiedCheckerMetadata {
            spec_id: bundle.spec_id().clone(),
            contract_id: bundle.contract_id().clone(),
            abi_id: bundle.abi_id().clone(),
            bundle_blake3: bundle.bundle_blake3().clone(),
            required_isa: bundle.isa_required(),
            proven_stack_bound: stack_b,
            callee_binding,
            checker_summary: note.to_string(),
        },
    ) {
        Ok(r) => AdmissionVerdict::Verified(Box::new(r)),
        Err(e) => AdmissionVerdict::Rejected {
            code: "E_TEST_RECEIPT".to_string(),
            reason: e.to_string(),
        },
    }
}

impl AdmissionVerifierPort for StrictTagVerifier {
    fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
        if bundle.witness_payload() == "LIVE_TRIPLE_KERNEL_REPLAY_OK" {
            mint_test_receipt(
                bundle,
                bundle.claimed_step_bound(),
                bundle.claimed_stack_bytes(),
                "triple-kernel-replay-verified",
            )
        } else {
            AdmissionVerdict::Rejected {
                code: "E_WITNESS_UNVERIFIED".to_string(),
                reason: "witness failed independent kernel replay".to_string(),
            }
        }
    }
}

fn make_bundle(
    abi_id: &AbiId,
    step_bound: u64,
    stack_bytes: u64,
    artifact: &[u8],
    witness: &str,
) -> ImplBundle {
    ImplBundle::build(ImplBundleParams {
        spec_id: SpecId::from_digest(Blake3Hex32::of_bytes(b"wave15-spec")),
        contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(b"wave15-contract")),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Avx512,
        claimed_step_bound: step_bound,
        claimed_stack_bytes: stack_bytes,
        artifact_bytes: artifact.to_vec(),
        witness_payload: witness.to_string(),
    })
    .expect("build valid bundle")
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn live_three_node_multihop_iroh_quic_gossip_propagates_and_hotswaps() {
    let work = temp_dir("multihop-3node");
    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-multihop-chacha20"));
    let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> = Arc::new(StrictTagVerifier);

    // Node B (transit relay in the middle): subscribed to abi_id, strict DirectPeersOnly.
    let (node_b, _) = GossipMeshNode::open_and_bind(
        GossipMeshConfig {
            data_dir: work.join("node-b"),
            subscribed_abis: vec![abi_id.clone()],
            seed_peers: Vec::new(),
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        Arc::clone(&verifier),
    )
    .await
    .expect("bind node B");
    let b_handle = node_b.spawn_accept_loop();

    // Node A (publisher): ONLY knows B.
    let (node_a, _) = GossipMeshNode::open_and_bind(
        GossipMeshConfig {
            data_dir: work.join("node-a"),
            subscribed_abis: vec![abi_id.clone()],
            seed_peers: vec![node_b.endpoint_addr()],
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        Arc::clone(&verifier),
    )
    .await
    .expect("bind node A");
    let a_handle = node_a.spawn_accept_loop();

    // Node C (downstream consumer): ONLY knows B (NEVER shares addresses with A!).
    let (node_c, _) = GossipMeshNode::open_and_bind(
        GossipMeshConfig {
            data_dir: work.join("node-c"),
            subscribed_abis: vec![abi_id.clone()],
            seed_peers: vec![node_b.endpoint_addr()],
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        Arc::clone(&verifier),
    )
    .await
    .expect("bind node C");
    let c_handle = node_c.spawn_accept_loop();

    // Establish A <-> B and C <-> B edges only.
    node_a
        .connect_and_hello(node_b.endpoint_addr())
        .await
        .expect("A hello B");
    node_c
        .connect_and_hello(node_b.endpoint_addr())
        .await
        .expect("C hello B");

    // Prove A and C NEVER share addresses!
    assert!(!node_a
        .known_peers()
        .unwrap()
        .iter()
        .any(|p| p.id == node_c.endpoint_id()));
    assert!(!node_c
        .known_peers()
        .unwrap()
        .iter()
        .any(|p| p.id == node_a.endpoint_id()));
    assert_eq!(node_b.known_peers().unwrap().len(), 2);

    // A publishes verified v1 (step_bound=120, stack=64) -> A -> B -> C over real Iroh QUIC!
    let v1 = make_bundle(
        &abi_id,
        120,
        64,
        b"\x55\x48\x89\xe5\x5d\xc3",
        "LIVE_TRIPLE_KERNEL_REPLAY_OK",
    );
    node_a
        .publish_and_gossip(AuthorId::parse("node-a").unwrap(), &v1)
        .await
        .expect("A publish v1");

    // Both B and C must have verified and atomically committed v1!
    let b_slot_v1 = node_b
        .current_slot(&abi_id)
        .unwrap()
        .expect("B admitted v1");
    assert_eq!(b_slot_v1.artifact_blake3(), v1.artifact_blake3());
    assert_eq!(b_slot_v1.proven_step_bound_at_min(), 120);

    let c_slot_v1 = node_c
        .current_slot(&abi_id)
        .unwrap()
        .expect("C admitted v1 via B");
    assert_eq!(c_slot_v1.artifact_blake3(), v1.artifact_blake3());
    assert_eq!(c_slot_v1.proven_step_bound_at_min(), 120);
    assert!(node_b.stats().unwrap().announces_forwarded >= 1);

    // Verify C's on-disk AtomicFsSlotTable receipt & content-addressed artifact!
    let c_rec = node_c.recover_slots().unwrap();
    assert_eq!(c_rec.valid_committed_slots.len(), 1);
    assert_eq!(
        c_rec.valid_committed_slots[0].artifact_blake3,
        *v1.artifact_blake3()
    );

    // A publishes faster verified v2 (step_bound=40, stack=32) -> propagates A -> B -> C and hot-swaps!
    let v2 = make_bundle(
        &abi_id,
        40,
        32,
        b"\x31\xc0\xc3",
        "LIVE_TRIPLE_KERNEL_REPLAY_OK",
    );
    node_a
        .publish_and_gossip(AuthorId::parse("node-a").unwrap(), &v2)
        .await
        .expect("A publish v2");

    let c_slot_v2 = node_c
        .current_slot(&abi_id)
        .unwrap()
        .expect("C hot-swapped v2");
    assert_eq!(c_slot_v2.artifact_blake3(), v2.artifact_blake3());
    assert_eq!(c_slot_v2.proven_step_bound_at_min(), 40);

    a_handle.abort();
    b_handle.abort();
    c_handle.abort();
    node_a.close().await;
    node_b.close().await;
    node_c.close().await;
    let _ = fs::remove_dir_all(&work);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn byzantine_gossip_quarantine_blocks_tampered_and_forged_cost_and_allows_honest_upgrade() {
    let work = temp_dir("byzantine-quarantine");
    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-byzantine-poly1305"));
    let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> = Arc::new(StrictTagVerifier);

    let (node_b, _) = GossipMeshNode::open_and_bind(
        GossipMeshConfig {
            data_dir: work.join("node-b"),
            subscribed_abis: vec![abi_id.clone()],
            seed_peers: Vec::new(),
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        Arc::clone(&verifier),
    )
    .await
    .expect("bind B");
    let b_handle = node_b.spawn_accept_loop();

    let (node_a, _) = GossipMeshNode::open_and_bind(
        GossipMeshConfig {
            data_dir: work.join("node-a"),
            subscribed_abis: vec![abi_id.clone()],
            seed_peers: vec![node_b.endpoint_addr()],
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        Arc::clone(&verifier),
    )
    .await
    .expect("bind A");
    let a_handle = node_a.spawn_accept_loop();

    let (node_c, _) = GossipMeshNode::open_and_bind(
        GossipMeshConfig {
            data_dir: work.join("node-c"),
            subscribed_abis: vec![abi_id.clone()],
            seed_peers: vec![node_b.endpoint_addr()],
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        Arc::clone(&verifier),
    )
    .await
    .expect("bind C");
    let c_handle = node_c.spawn_accept_loop();

    // Malicious Node M connected to B.
    let (node_m, _) = GossipMeshNode::open_and_bind(
        GossipMeshConfig {
            data_dir: work.join("node-m"),
            subscribed_abis: Vec::new(),
            seed_peers: vec![node_b.endpoint_addr()],
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        Arc::clone(&verifier),
    )
    .await
    .expect("bind M");
    let m_handle = node_m.spawn_accept_loop();

    node_a
        .connect_and_hello(node_b.endpoint_addr())
        .await
        .unwrap();
    node_c
        .connect_and_hello(node_b.endpoint_addr())
        .await
        .unwrap();
    node_m
        .connect_and_hello(node_b.endpoint_addr())
        .await
        .unwrap();

    // Step 1: Honest v1 (step_bound=200) propagates A -> B -> C.
    let v1 = make_bundle(
        &abi_id,
        200,
        128,
        b"\x55\x5d\xc3",
        "LIVE_TRIPLE_KERNEL_REPLAY_OK",
    );
    let v1_blob_hash = node_a
        .publish_and_gossip(AuthorId::parse("honest-a").unwrap(), &v1)
        .await
        .expect("A publish v1");
    assert_eq!(
        node_c
            .current_slot(&abi_id)
            .unwrap()
            .unwrap()
            .proven_step_bound_at_min(),
        200
    );
    let c_received_before_attack = node_c.stats().unwrap().announces_received;

    // Step 2: Malicious M floods unverifiable step_bound=1 bundle into B!
    let evil_bundle = make_bundle(&abi_id, 1, 8, b"\xcc\xcc\xc3", "FORGED_UNVERIFIED_WITNESS");
    let evil_wire = evil_bundle.to_wire_bytes().unwrap();
    let evil_hash = node_m.blobs().put_blob(&evil_wire).unwrap();

    let evil_announce = GossipWireMessage::GossipAnnounce {
        origin_peer_id: node_m.endpoint_id().to_string(),
        abi_id: abi_id.to_hex(),
        artifact_blake3: evil_bundle.artifact_blake3().to_hex(),
        bundle_hash: evil_hash.to_hex(),
        step_bound: 1,
        stack_bytes: 8,
        hop_ttl: MAX_GOSSIP_HOPS,
    };
    let attack1_res =
        send_gossip_message(node_m.endpoint(), node_b.endpoint_addr(), &evil_announce).await;
    assert!(
        attack1_res.is_err(),
        "B must reject unverifiable bundle fail-closed"
    );
    assert!(
        node_b.is_quarantined(&evil_hash, &abi_id).unwrap(),
        "B must quarantine evil bundle hash"
    );

    // Step 3: Malicious M sends forged-cost announce (step_bound=1 for real v1 blob whose bound is 200).
    let forged_cost_announce = GossipWireMessage::GossipAnnounce {
        origin_peer_id: node_m.endpoint_id().to_string(),
        abi_id: abi_id.to_hex(),
        artifact_blake3: v1.artifact_blake3().to_hex(),
        bundle_hash: v1_blob_hash.to_hex(),
        step_bound: 1,
        stack_bytes: 128,
        hop_ttl: MAX_GOSSIP_HOPS,
    };
    let attack2_res = send_gossip_message(
        node_m.endpoint(),
        node_b.endpoint_addr(),
        &forged_cost_announce,
    )
    .await;
    assert!(
        attack2_res.is_err(),
        "B must reject forged-cost gossip announce"
    );

    // Verify B quarantined both and NEVER forwarded either to C!
    assert!(node_b.stats().unwrap().announces_quarantined >= 2);
    assert_eq!(
        node_c.stats().unwrap().announces_received,
        c_received_before_attack,
        "B must NEVER re-gossip quarantined or forged-cost announcements to C"
    );
    assert!(!node_c.blobs().contains_blob(&evil_hash).unwrap());
    assert_eq!(
        node_b
            .current_slot(&abi_id)
            .unwrap()
            .unwrap()
            .artifact_blake3(),
        v1.artifact_blake3()
    );
    assert_eq!(
        node_c
            .current_slot(&abi_id)
            .unwrap()
            .unwrap()
            .artifact_blake3(),
        v1.artifact_blake3()
    );

    // Step 4: Honest better bundle v2 (step_bound=50) from A still propagates and upgrades C!
    let v2 = make_bundle(
        &abi_id,
        50,
        32,
        b"\x31\xc0\xc3",
        "LIVE_TRIPLE_KERNEL_REPLAY_OK",
    );
    node_a
        .publish_and_gossip(AuthorId::parse("honest-a").unwrap(), &v2)
        .await
        .expect("A publish v2");
    assert_eq!(
        node_b
            .current_slot(&abi_id)
            .unwrap()
            .unwrap()
            .proven_step_bound_at_min(),
        50
    );
    assert_eq!(
        node_c
            .current_slot(&abi_id)
            .unwrap()
            .unwrap()
            .proven_step_bound_at_min(),
        50
    );

    a_handle.abort();
    b_handle.abort();
    c_handle.abort();
    m_handle.abort();
    node_a.close().await;
    node_b.close().await;
    node_c.close().await;
    node_m.close().await;
    let _ = fs::remove_dir_all(&work);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn daemon_crash_restart_persistence_restores_identity_slots_peers_and_gcs_only_orphans() {
    let work = temp_dir("restart-gc");
    let data_dir = work.join("persistent-node");
    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-persist-sha256"));
    let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> = Arc::new(StrictTagVerifier);

    // Create a second peer just to get a valid EndpointAddr to persist in peers.json.
    let (peer_x, _) = GossipMeshNode::open_and_bind(
        GossipMeshConfig {
            data_dir: work.join("peer-x"),
            subscribed_abis: Vec::new(),
            seed_peers: Vec::new(),
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        Arc::clone(&verifier),
    )
    .await
    .expect("bind peer X");
    let peer_x_handle = peer_x.spawn_accept_loop();
    let peer_x_addr = peer_x.endpoint_addr();

    // First daemon lifetime: publish & verify active bundle, plant orphan blob + stale tmps.
    let (node1, rec1) = GossipMeshNode::open_and_bind(
        GossipMeshConfig {
            data_dir: data_dir.clone(),
            subscribed_abis: vec![abi_id.clone()],
            seed_peers: vec![peer_x_addr.clone()],
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        Arc::clone(&verifier),
    )
    .await
    .expect("open node1");
    assert_eq!(rec1.valid_committed_slots.len(), 0);
    let original_id = node1.endpoint_id();

    let active_bundle = make_bundle(
        &abi_id,
        77,
        48,
        b"\x48\x31\xc0\xc3",
        "LIVE_TRIPLE_KERNEL_REPLAY_OK",
    );
    let active_blob_hash = node1
        .publish_and_gossip(AuthorId::parse("self").unwrap(), &active_bundle)
        .await
        .expect("publish active bundle");
    assert_eq!(
        node1
            .current_slot(&abi_id)
            .unwrap()
            .unwrap()
            .artifact_blake3(),
        active_bundle.artifact_blake3()
    );

    // Plant an unreferenced orphan blob and stale .tmp files (dead PID) before simulated crash/stop.
    let orphan_payload = b"orphan-blob-not-pinned-by-slot-or-doc".to_vec();
    let orphan_hash = node1.blobs().put_blob(&orphan_payload).unwrap();
    let stale_blob_tmp = node1.layout().blobs_dir().join(".stale.blob.tmp.4194305.1");
    let stale_slot_tmp = node1
        .layout()
        .slots_dir()
        .join(".stale.slot.json.tmp.4194305.2");
    fs::write(&stale_blob_tmp, b"partial-blob").unwrap();
    fs::write(&stale_slot_tmp, b"partial-slot").unwrap();

    // Stop/close node1.
    node1.close().await;

    // Restart node2 from the exact same --data-dir!
    let (node2, rec2) = GossipMeshNode::open_and_bind(
        GossipMeshConfig {
            data_dir: data_dir.clone(),
            subscribed_abis: vec![abi_id.clone()],
            seed_peers: Vec::new(),
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        Arc::clone(&verifier),
    )
    .await
    .expect("restart node2");

    // Verify deterministic EndpointId, recovered committed slot, persisted doc & peer book!
    assert_eq!(
        node2.endpoint_id(),
        original_id,
        "EndpointId must survive restart"
    );
    assert_eq!(
        rec2.orphan_tmps_removed, 1,
        "startup recovery must sweep stale slot tmp"
    );
    assert_eq!(rec2.valid_committed_slots.len(), 1);
    assert_eq!(
        rec2.valid_committed_slots[0].artifact_blake3,
        *active_bundle.artifact_blake3()
    );
    assert_eq!(
        rec2.valid_committed_slots[0].bundle_blake3,
        *active_bundle.bundle_blake3()
    );
    assert_eq!(node2.known_peers().unwrap().len(), 1);
    assert_eq!(node2.known_peers().unwrap()[0].id, peer_x_addr.id);
    assert_eq!(
        node2.docs().list_impls_for_abi(&abi_id, 16).unwrap().len(),
        1
    );

    // Run pinned-slot GC: must retain active blob and delete ONLY the orphan blob + stale blob tmp!
    let gc = node2.run_gc().expect("run gc");
    assert_eq!(gc.retained_blobs, 1);
    assert_eq!(gc.deleted_blobs, 1);
    assert_eq!(gc.stale_tmps_deleted, 1);
    assert_eq!(
        gc.reclaimed_bytes,
        (orphan_payload.len() as u64) + (b"partial-blob".len() as u64)
    );
    assert!(node2.blobs().contains_blob(&active_blob_hash).unwrap());
    assert!(!node2.blobs().contains_blob(&orphan_hash).unwrap());
    assert!(!stale_blob_tmp.exists());

    // Active blob is still readable & hash-intact after GC.
    let recovered_wire = node2
        .blobs()
        .get_blob(&active_blob_hash, 4 * 1024 * 1024)
        .unwrap();
    let recovered_bundle = ImplBundle::from_wire_bytes(&recovered_wire).unwrap();
    assert_eq!(
        recovered_bundle.artifact_blake3(),
        active_bundle.artifact_blake3()
    );

    node2.close().await;
    peer_x_handle.abort();
    peer_x.close().await;
    let _ = fs::remove_dir_all(&work);
}

fn make_tagged_npkg_bundle(abi_id: &AbiId, mode: &str) -> ImplBundle {
    make_bundle(
        abi_id,
        60,
        32,
        format!("MODE:{mode}:").as_bytes(),
        "npkg-witness",
    )
}

#[test]
fn npkg_subprocess_verifier_positive_and_fail_closed_negative_controls() {
    let work = temp_dir("npkg-verifier");
    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-npkg"));

    // Write a mock checker that validates exact CLI flags and reads expected identity from --manifest JSON.
    let checker_path = work.join("mock-npkg.sh");
    let hdr_hex = Blake3Hex32::of_bytes(b"npkg-hdr").to_hex();
    let art_hex = Blake3Hex32::of_bytes(b"npkg-art").to_hex();
    let so_hex = Blake3Hex32::of_bytes(b"npkg-so").to_hex();
    let txt_hex = Blake3Hex32::of_bytes(b"npkg-txt").to_hex();
    let script = format!(
        r#"#!/usr/bin/env bash
set -euo pipefail
SUB="$1"; shift
if [ "$SUB" != "verify-npkg" ]; then
  exit 2
fi
NPKG_PATH=""
MANIFEST=""
SYM_RCPTS=""
SYM_DIR=""
PUBKEY_HEX=""
REQ_REPLAYED=0
while [ $# -gt 0 ]; do
  case "$1" in
    --npkg) NPKG_PATH="$2"; shift 2 ;;
    --manifest) MANIFEST="$2"; shift 2 ;;
    --symbol-receipts) SYM_RCPTS="$2"; shift 2 ;;
    --symbol-exports-dir) SYM_DIR="$2"; shift 2 ;;
    --pubkey-hex) PUBKEY_HEX="$2"; shift 2 ;;
    --require-replayed) REQ_REPLAYED=1; shift 1 ;;
    *) shift 1 ;;
  esac
done
if [ "$REQ_REPLAYED" -ne 1 ] || [ -z "$NPKG_PATH" ] || [ -z "$MANIFEST" ] || [ -z "$SYM_RCPTS" ] || [ -z "$SYM_DIR" ] || [ -z "$PUBKEY_HEX" ]; then
  exit 3
fi
extract_field() {{
  sed -n "s/.*\"$1\":\"\([^\"]*\)\".*/\1/p" "$MANIFEST"
}}
NPKG_HEX="$(extract_field npkg_blake3)"
SPEC_HEX="$(extract_field spec_id)"
CONTRACT_HEX="$(extract_field contract_id)"
ABI_HEX="$(extract_field abi_id)"
MODE="$(cat -- "$NPKG_PATH" | cut -d: -f2)"
case "$MODE" in
  OK)
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr_hex}","spec_id":"%s","contract_id":"%s","abi_id":"%s","artifact_blake3":"{art_hex}","so_blake3":"{so_hex}","exec_text_blake3":"{txt_hex}","exec_text_off":4096,"exec_text_len":4096,"static_stack_bound_bytes":32,"proven_execution_bound":{{"unit":"inclusive_native_instructions","expr_json":"{{\\"op\\":\\"const\\",\\"value\\":\\"60\\"}}","execution_model":"x86_64_store_world","accounting_rule":"inclusive_native_insn_count","theorem_ref":"NobleCert.step_bound","theorem_digest":"%s"}},"execution_model":"x86_64_store_world","exec_fn":"ExecStoreWorldLinked","peak_stack_fn":"peakStack","exported_symbol_count":3,"verified_symbol_count":3,"symbol_receipts":{{"exported_symbol_count":3,"verified_symbol_count":3,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$NPKG_HEX" "$SPEC_HEX" "$CONTRACT_HEX" "$ABI_HEX" "$NPKG_HEX"
    exit 0
    ;;
  OFFLINE)
    printf '{{"schema":"{schema}","status":"verified_static_unreplayed","admitted":false,"verified":false,"live_replayed":false,"independent_kernel_verified":false,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr_hex}","spec_id":"%s","contract_id":"%s","abi_id":"%s","artifact_blake3":"{art_hex}","so_blake3":"{so_hex}","exec_text_blake3":"{txt_hex}","exec_text_off":4096,"exec_text_len":4096,"exported_symbol_count":3,"verified_symbol_count":3,"symbol_receipts":{{"exported_symbol_count":3,"verified_symbol_count":3,"all_exported_symbols_bound":true,"live_replayed":false}}}}\n' "$NPKG_HEX" "$SPEC_HEX" "$CONTRACT_HEX" "$ABI_HEX"
    exit 0
    ;;
  NOT_REPLAYED)
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":false,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr_hex}","spec_id":"%s","contract_id":"%s","abi_id":"%s","artifact_blake3":"{art_hex}","so_blake3":"{so_hex}","exec_text_blake3":"{txt_hex}","exec_text_off":4096,"exec_text_len":4096,"exported_symbol_count":3,"verified_symbol_count":3,"symbol_receipts":{{"exported_symbol_count":3,"verified_symbol_count":3,"all_exported_symbols_bound":true,"live_replayed":false}}}}\n' "$NPKG_HEX" "$SPEC_HEX" "$CONTRACT_HEX" "$ABI_HEX"
    exit 0
    ;;
  UNVERIFIED_TEXT)
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":64,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr_hex}","spec_id":"%s","contract_id":"%s","abi_id":"%s","artifact_blake3":"{art_hex}","so_blake3":"{so_hex}","exec_text_blake3":"{txt_hex}","exec_text_off":4096,"exec_text_len":4096,"exported_symbol_count":3,"verified_symbol_count":3,"symbol_receipts":{{"exported_symbol_count":3,"verified_symbol_count":3,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$NPKG_HEX" "$SPEC_HEX" "$CONTRACT_HEX" "$ABI_HEX"
    exit 0
    ;;
  MISMATCH_HASH)
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"0000000000000000000000000000000000000000000000000000000000000000","header_blake3":"{hdr_hex}","spec_id":"%s","contract_id":"%s","abi_id":"%s","artifact_blake3":"{art_hex}","so_blake3":"{so_hex}","exec_text_blake3":"{txt_hex}","exec_text_off":4096,"exec_text_len":4096,"exported_symbol_count":3,"verified_symbol_count":3,"symbol_receipts":{{"exported_symbol_count":3,"verified_symbol_count":3,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$SPEC_HEX" "$CONTRACT_HEX" "$ABI_HEX"
    exit 0
    ;;
  DUP_KEY)
    printf '{{"schema":"{schema}","status":"rejected","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr_hex}","spec_id":"%s","contract_id":"%s","abi_id":"%s","artifact_blake3":"{art_hex}","so_blake3":"{so_hex}","exec_text_blake3":"{txt_hex}","exec_text_off":4096,"exec_text_len":4096,"exported_symbol_count":3,"verified_symbol_count":3,"symbol_receipts":{{"exported_symbol_count":3,"verified_symbol_count":3,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$NPKG_HEX" "$SPEC_HEX" "$CONTRACT_HEX" "$ABI_HEX"
    exit 0
    ;;
  *)
    exit 1
    ;;
esac
"#,
        schema = NPKG_WITNESS_SCHEMA,
    );
    fs::write(&checker_path, script).unwrap();
    let mut perms = fs::metadata(&checker_path).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&checker_path, perms).unwrap();

    let manifest_path = work.join("manifest.json");
    let receipts_path = work.join("symbol-receipts.json");
    let exports_dir = work.join("exports");
    let staging_dir = work.join("staging");
    fs::create_dir_all(&exports_dir).unwrap();
    fs::write(&receipts_path, "{}").unwrap();

    let write_manifest = |b: &ImplBundle, stack_bytes: u64| {
        let json = serde_json::json!({
            "spec_id": b.spec_id().to_hex(),
            "contract_id": b.contract_id().to_hex(),
            "abi_id": b.abi_id().to_hex(),
            "npkg_blake3": b.artifact_blake3().to_hex(),
            "static_stack_bound_bytes": stack_bytes,
        });
        fs::write(&manifest_path, serde_json::to_vec(&json).unwrap()).unwrap();
    };

    let verifier = SubprocessNpkgVerifier::new(NpkgWitnessConfig {
        binary_path: checker_path,
        pubkey: NpkgPubkeySource::PubkeyHex("00".repeat(32)),
        manifest_path: Some(manifest_path.clone()),
        symbol_receipts_path: Some(receipts_path.clone()),
        symbol_exports_dir: Some(exports_dir.clone()),
        lean_bin: None,
        nanoda_bin: None,
        con_ron_bin: None,
        leanchecker_paranoid_bin: None,
        base_ndjson_path: None,
        base_closure_blake3: None,
        admission_policy_path: None,
        require_con_ron: false,
        timeout_ms: 10_000,
        staging_dir: staging_dir.clone(),
    });

    // Positive control: verified_live_replayed + all symbols bound + 0 unverified text -> admitted!
    let ok_bundle = make_tagged_npkg_bundle(&abi_id, "OK");
    write_manifest(&ok_bundle, 32);
    let mut engine = WorldStoreSyncEngine::new();
    engine.subscribe(abi_id.clone());
    let mut slots = AtomicFsSlotTable::new(work.join("slots")).unwrap();
    let ok_swap = engine.verify_and_admit_bundle(ok_bundle.clone(), &verifier, &mut slots);
    assert!(
        ok_swap.is_ok(),
        "live replayed verify-npkg must admit: {ok_swap:?}"
    );
    assert_eq!(
        slots.current_slot(&abi_id).unwrap().artifact_blake3(),
        ok_bundle.artifact_blake3()
    );

    // Negative controls: every single fail-closed rejection class!
    let neg_cases = [
        ("OFFLINE", "E_UNREPLAYED_STATUS"),
        ("NOT_REPLAYED", "E_WITNESS_NOT_ADMITTED"),
        ("UNVERIFIED_TEXT", "E_WITNESS_UNVERIFIED_TEXT_BYTES"),
        ("MISMATCH_HASH", "E_WITNESS_NPKG_HASH_MISMATCH"),
        ("DUP_KEY", "E_WITNESS_JSON_STRUCTURE"),
    ];
    for (mode, expected_code) in neg_cases {
        let bad_bundle = make_tagged_npkg_bundle(&abi_id, mode);
        write_manifest(&bad_bundle, 32);
        let verdict = verifier.verify_bundle(&bad_bundle);
        assert!(
            matches!(verdict, AdmissionVerdict::Rejected { ref code, .. } if code == expected_code),
            "mode {mode} expected `{expected_code}`, got `{verdict:?}`"
        );
    }

    // Real noble-witness-check binary fail-closed negative control if available in Cargo target dir.
    let candidate_bins: Vec<PathBuf> = [
        std::env::var_os("CARGO_TARGET_DIR")
            .map(|d| PathBuf::from(d).join("release/noble-witness-check")),
        Some(
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../target/release/noble-witness-check"),
        ),
    ]
    .into_iter()
    .flatten()
    .collect();
    if let Some(real_witness_bin) = candidate_bins.into_iter().find(|p| p.is_file()) {
        let real_verifier = SubprocessNpkgVerifier::new(NpkgWitnessConfig {
            binary_path: real_witness_bin,
            pubkey: NpkgPubkeySource::PubkeyHex("00".repeat(32)),
            manifest_path: Some(manifest_path.clone()),
            symbol_receipts_path: Some(receipts_path),
            symbol_exports_dir: Some(exports_dir),
            lean_bin: None,
            nanoda_bin: None,
            con_ron_bin: None,
            leanchecker_paranoid_bin: None,
            base_ndjson_path: None,
            base_closure_blake3: None,
            admission_policy_path: None,
            require_con_ron: false,
            timeout_ms: 10_000,
            staging_dir,
        });
        let bogus_npkg_bundle = make_bundle(&abi_id, 10, 16, b"not-a-valid-npkg", "witness");
        let verdict = real_verifier.verify_bundle(&bogus_npkg_bundle);
        assert!(
            matches!(verdict, AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_NONZERO_EXIT"),
            "real noble-witness-check must fail closed on bogus .npkg, got {verdict:?}"
        );
    }

    let _ = fs::remove_dir_all(&work);
}

#[test]
fn cli_daemon_ready_shutdown_and_gc_receipt_smoke() {
    let work = temp_dir("cli-daemon-gc");
    let data_dir = work.join("daemon-data");
    let status_out = work.join("status.json");
    let bundle_path = work.join("v1.bundle.json");
    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-cli-daemon"));

    let v1 = make_bundle(
        &abi_id,
        90,
        64,
        b"\x31\xc0\xc3",
        "LIVE_TRIPLE_KERNEL_REPLAY_OK",
    );
    fs::write(&bundle_path, v1.to_wire_bytes().unwrap()).unwrap();

    let bin = env!("CARGO_BIN_EXE_noble-iroh-store");
    let mut child = Command::new(bin)
        .arg("daemon")
        .arg("--data-dir")
        .arg(&data_dir)
        .arg("--subscribe-abi")
        .arg(abi_id.to_hex())
        .arg("--publish-bundle")
        .arg(&bundle_path)
        .arg("--gossip-interval-ms")
        .arg("200")
        .arg("--status-out")
        .arg(&status_out)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn noble-iroh-store daemon");

    let stdout = child.stdout.take().expect("daemon stdout");
    let mut reader = BufReader::new(stdout);
    let mut ready_line = String::new();
    reader
        .read_line(&mut ready_line)
        .expect("read daemon_ready line");
    let ready_val: serde_json::Value =
        serde_json::from_str(ready_line.trim()).expect("parse daemon_ready JSON");
    assert_eq!(ready_val["status"], "daemon_ready");
    assert_eq!(ready_val["published_bundles"], 1);
    assert!(ready_val["endpoint_addr"].is_object());

    // Gracefully terminate daemon via SIGTERM.
    let pid_str = child.id().to_string();
    let kill_status = Command::new("kill")
        .arg("-TERM")
        .arg(&pid_str)
        .status()
        .expect("send SIGTERM");
    assert!(kill_status.success());

    let exit_status = child.wait().expect("wait for daemon shutdown");
    assert!(exit_status.success(), "daemon must exit 0 on SIGTERM");

    // Verify status file recorded graceful shutdown.
    let status_raw = fs::read_to_string(&status_out).expect("read status_out");
    let status_val: serde_json::Value = serde_json::from_str(&status_raw).expect("parse status");
    assert_eq!(status_val["status"], "daemon_stopped");

    // Plant an orphan blob in data_dir/blobs and run `noble-iroh-store gc --data-dir ...`.
    let layout = DataDirLayout::open(data_dir.clone()).unwrap();
    let blobs = DiskBlobStore::open(layout.blobs_dir().to_path_buf()).unwrap();
    let docs = DiskDocIndex::open(layout.docs_dir().to_path_buf()).unwrap();
    assert_eq!(docs.list_impls_for_abi(&abi_id, 16).unwrap().len(), 1);
    let orphan_hash: BundleHash = blobs.put_blob(b"cli-gc-orphan-blob").unwrap();
    assert!(blobs.contains_blob(&orphan_hash).unwrap());

    let gc_out = Command::new(bin)
        .arg("gc")
        .arg("--data-dir")
        .arg(&data_dir)
        .output()
        .expect("run gc subcommand");
    assert!(gc_out.status.success(), "gc must exit 0");
    let gc_val: serde_json::Value =
        serde_json::from_slice(&gc_out.stdout).expect("parse gc JSON receipt");
    assert_eq!(gc_val["status"], "gc_complete");
    assert_eq!(gc_val["retained_blobs"], 1);
    assert_eq!(gc_val["deleted_blobs"], 1);
    assert_eq!(
        gc_val["reclaimed_bytes"],
        b"cli-gc-orphan-blob".len() as u64
    );
    assert!(!blobs.contains_blob(&orphan_hash).unwrap());

    let _ = fs::remove_dir_all(&work);
}

struct BoundAwareNpkgVerifier;

impl AdmissionVerifierPort for BoundAwareNpkgVerifier {
    fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
        if bundle.witness_payload() == "NPKG_BOUNDLESS" {
            let checker_digest = *blake3::hash(b"npkg-checker").as_bytes();
            let (research, _) = make_test_research_evidence(
                bundle,
                checker_digest,
                None,
                bundle.claimed_stack_bytes(),
            );
            return AdmissionVerdict::ResearchOnly {
                code: "E_ADMISSION_BOUND_REQUIRED".to_string(),
                reason: "npkg lacks certified execution-bound proof".to_string(),
                evidence: Box::new(research),
            };
        }
        mint_test_receipt(
            bundle,
            bundle.claimed_step_bound(),
            bundle.claimed_stack_bytes(),
            "npkg-live-verified",
        )
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn audit_w15_p1_a_and_p2_a_npkg_gossip_admits_bounded_rejects_boundless_and_gc_preserves_live_slot_tmp(
) {
    let dir_a = temp_dir("p1a-node-a");
    let dir_b = temp_dir("p1a-node-b");
    let abi_id = AbiId::parse_hex(&"ab".repeat(32)).unwrap();
    let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> = Arc::new(BoundAwareNpkgVerifier);

    let (node_a, _) = GossipMeshNode::open_and_bind(
        GossipMeshConfig {
            data_dir: dir_a.clone(),
            subscribed_abis: vec![abi_id.clone()],
            seed_peers: vec![],
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        Arc::clone(&verifier),
    )
    .await
    .expect("bind node A");
    let a_handle = node_a.spawn_accept_loop();

    let (node_b, _) = GossipMeshNode::open_and_bind(
        GossipMeshConfig {
            data_dir: dir_b.clone(),
            subscribed_abis: vec![abi_id.clone()],
            seed_peers: vec![node_a.endpoint_addr()],
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        Arc::clone(&verifier),
    )
    .await
    .expect("bind node B");
    let b_handle = node_b.spawn_accept_loop();

    node_b.gossip_round().await.expect("node_b gossip round");
    node_a.gossip_round().await.expect("node_a gossip round");

    // Step 6: A boundless npkg bundle (ResearchOnly) MUST NOT install on peer B!
    let boundless_pkg = make_bundle(&abi_id, 16, 64, b"\x90\x90\xc3", "NPKG_BOUNDLESS");
    let _ = node_a
        .publish_and_gossip(AuthorId::parse("node-a").unwrap(), &boundless_pkg)
        .await;
    assert!(
        node_b.current_slot(&abi_id).unwrap().is_none(),
        "boundless ResearchOnly npkg MUST NOT be admitted to a slot over gossip"
    );

    // Real finite-bound npkg bundle IS admitted cleanly on peer B!
    let pkg = make_bundle(&abi_id, 128, 256, b"\x90\xc3", "NPKG_LIVE");
    node_a
        .publish_and_gossip(AuthorId::parse("node-a").unwrap(), &pkg)
        .await
        .expect("publish_and_gossip npkg bundle");

    let b_slot = node_b
        .current_slot(&abi_id)
        .unwrap()
        .expect("peer B must admit honest bounded npkg bundle over gossip");
    assert_eq!(b_slot.artifact_blake3(), pkg.artifact_blake3());
    assert_eq!(b_slot.proven_step_bound_at_min(), 128);

    // P2-A: GC via recover_slot_dir must preserve `.tmp.<live-pid>.*` in `slots/` while
    // removing dead-PID orphan `.tmp.*` files.
    let live_slot_tmp = node_b.layout().slots_dir().join(format!(
        ".{}.slot.json.tmp.{}.1",
        abi_id.to_hex(),
        std::process::id()
    ));
    let dead_slot_tmp = node_b
        .layout()
        .slots_dir()
        .join(format!(".{}.slot.json.tmp.4194305.2", abi_id.to_hex()));
    fs::write(&live_slot_tmp, b"in-flight-slot").unwrap();
    fs::write(&dead_slot_tmp, b"stale-slot").unwrap();

    let gc_report = node_b.run_gc().expect("run_gc");
    assert!(
        live_slot_tmp.exists(),
        "live-PID tmp file in slots/ must NOT be deleted by concurrent GC"
    );
    assert!(
        !dead_slot_tmp.exists(),
        "dead-PID stale tmp file in slots/ must be deleted by GC"
    );
    assert!(gc_report.stale_tmps_deleted >= 1);

    a_handle.abort();
    b_handle.abort();
    node_b.close().await;
    node_a.close().await;
    let _ = fs::remove_dir_all(&dir_a);
    let _ = fs::remove_dir_all(&dir_b);
}
