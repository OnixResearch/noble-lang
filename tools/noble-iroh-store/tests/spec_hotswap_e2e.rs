#![forbid(unsafe_code)]
//! Live Iroh QUIC E2E: `@spec_id` resolution & zero-rebuild monotonic hot-swap.
//!
//! Strictly outside Noble's TCB. Topology (real loopback `iroh::Endpoint`s):
//! - Node A: foundry producer (`GossipMeshNode`).
//! - Node B: consumer (`GossipMeshNode` + `SpecResolver` over `AtomicFsSlotTable`).
//! - Node C: downstream observer peered ONLY with B (proves what B does / does not re-gossip).
//!
//! Flow:
//! 1. A stores baseline v1 (`step=200, stack=128`) locally only; B resolves the caller
//!    identity `(spec_id, contract_id, abi_id)` by live QUIC pull from A, verifies, installs.
//! 2. A publishes superoptimized v2 (`step=80, stack=64`) under the EXACT SAME identity via
//!    gossip; B's mesh verifies + persists it; B's resolver (local disk only) atomically
//!    hot-swaps v1 -> v2 with an unchanged caller binding digest.
//! 3. Adversarial controls (slot stays on v2 every time):
//!    cross-spec substitution, 1-bit artifact tamper, regressing candidate, forged cost
//!    advertisement, forged (below-proven) cost claim, and unverifiable witness.

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use noble_iroh_store::core::{
    AbiId, AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort, AuthorId, Blake3Hex32,
    BlobStorePort, BundleHash, CalleeBindingParams, CalleeBindingRecord, CertifiedCheckerMetadata,
    ContractId, DocIndexEntry, DocIndexPort, ImplBundle, ImplBundleParams, IsaTarget,
    PeakStackBinding, SlotTablePort, SpecId,
};
use noble_iroh_store::fs_slot::AtomicFsSlotTable;
use noble_iroh_store::gossip_mesh::{
    send_gossip_message, GossipMeshConfig, GossipMeshNode, GossipWireMessage, PeerExchangePolicy,
    MAX_GOSSIP_HOPS,
};
use noble_iroh_store::iroh_transport::IrohRemoteClient;
use noble_iroh_store::spec_resolver::{
    CandidateSource, SpecCandidateDecision, SpecCandidateRejection, SpecCandidateSource,
    SpecIdentity, SpecRank, SpecResolutionOutcome, SpecResolutionRequest, SpecResolver,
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
const PROOF_PREFIX: &str = "NOBLE-TEST-PROOF";

const ART_V1: &[u8] = b"\x48\x31\xc0\x48\xff\xc0\x48\xff\xc8\x90\x90\x90\xc3";
const ART_V2: &[u8] = b"\x31\xc0\xc3";
const ART_V3: &[u8] = b"\x31\xc0\x90\x90\xc3";
const ART_EVIL: &[u8] = b"\x0f\x0b";
const ART_TAMPER: &[u8] = b"\x31\xc9\xc3";
const ART_FORGED: &[u8] = b"\x31\xd2\xc3";
const ART_UNVERIFIED: &[u8] = b"\xcc\xc3";

fn make_work_dir(label: &str) -> PathBuf {
    let seq = E2E_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-spec-hotswap-{label}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create work dir");
    dir
}

fn mint_receipt(bundle: &ImplBundle, step: u64, stack: u64) -> AdmissionReceipt {
    let checker = *blake3::hash(b"spec-hotswap-e2e-checker").as_bytes();
    let policy = ConsumerAdmissionPolicy::strict(checker).expect("policy");
    let dom = InputDomain::new("unit", BTreeMap::new()).expect("domain");
    let step_b = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        dom.clone(),
        BoundExpr::Const(step),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::InclusiveNativeInsnCount,
        "SpecHotswapE2E.step",
    )
    .expect("step bound");
    let stack_b = ProvenBound::new(
        ResourceUnit::StackBytes,
        dom,
        BoundExpr::Const(stack),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::StaticPeakStackBytes,
        "SpecHotswapE2E.stack",
    )
    .expect("stack bound");
    let thm = |n: &str| {
        TheoremRef::new("SpecHotswapE2E", n, *blake3::hash(n.as_bytes()).as_bytes())
            .expect("theorem ref")
    };
    let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
    let auth = policy
        .mint_verified_authority(*blake3::hash(bundle.artifact_bytes()).as_bytes())
        .expect("authority");
    let ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: "spec_hotswap_e2e".to_string(),
            artifact_blake3: *bundle.artifact_blake3().as_bytes(),
            source_ssa_blake3: *blake3::hash(b"spec_hotswap_ssa").as_bytes(),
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
        .expect("capability");
    let binding = CalleeBindingRecord::new(CalleeBindingParams {
        entry_precondition: "SWEntryPreSat".to_string(),
        target_offset: 0,
        callee_bytes_blake3: bundle.artifact_blake3().clone(),
        contract_id: bundle.contract_id().clone(),
        exec_fn: "ExecStoreWorldLinked".to_string(),
        peak_stack_fn: PeakStackBinding::new("peakStack", stack).expect("peak stack"),
        transitive_deps: Vec::new(),
    })
    .expect("binding");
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
            checker_summary: "spec-hotswap-e2e".to_string(),
        },
    )
    .expect("receipt")
}

/// Deterministic in-process admission verifier: accepts ONLY witnesses of the form
/// `NOBLE-TEST-PROOF step=<n> stack=<n>` and mints receipts whose proven bounds come from
/// the witness (never from the bundle's own cost claim).
struct ProofWitnessVerifier;

impl AdmissionVerifierPort for ProofWitnessVerifier {
    fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
        match parse_proof_witness(bundle.witness_payload()) {
            Some((step, stack)) => {
                AdmissionVerdict::Verified(Box::new(mint_receipt(bundle, step, stack)))
            }
            None => AdmissionVerdict::Rejected {
                code: "E_E2E_UNVERIFIABLE_WITNESS".to_string(),
                reason: "witness carries no replayable proof".to_string(),
            },
        }
    }
}

fn parse_proof_witness(witness: &str) -> Option<(u64, u64)> {
    let mut parts = witness.split_whitespace();
    if parts.next()? != PROOF_PREFIX {
        return None;
    }
    let step = parts.next()?.strip_prefix("step=")?.parse().ok()?;
    let stack = parts.next()?.strip_prefix("stack=")?.parse().ok()?;
    if parts.next().is_some() {
        return None;
    }
    Some((step, stack))
}

fn bundle_for(
    id: &SpecIdentity,
    claim: (u64, u64),
    proof: Option<(u64, u64)>,
    artifact: &[u8],
) -> ImplBundle {
    let witness = match proof {
        Some((step, stack)) => format!("{PROOF_PREFIX} step={step} stack={stack}"),
        None => "FORGED-NO-PROOF".to_string(),
    };
    ImplBundle::build(ImplBundleParams {
        spec_id: id.spec_id().clone(),
        contract_id: id.contract_id().clone(),
        abi_id: id.abi_id().clone(),
        isa_required: IsaTarget::X86_64Avx512,
        claimed_step_bound: claim.0,
        claimed_stack_bytes: claim.1,
        artifact_bytes: artifact.to_vec(),
        witness_payload: witness,
    })
    .expect("build bundle")
}

fn honest(id: &SpecIdentity, step: u64, stack: u64, artifact: &[u8]) -> ImplBundle {
    bundle_for(id, (step, stack), Some((step, stack)), artifact)
}

/// Flip exactly one bit of the artifact payload while keeping the claimed hashes.
fn tamper_one_bit(bundle: &ImplBundle) -> Vec<u8> {
    let wire = bundle.to_wire_bytes().expect("wire");
    let mut value: serde_json::Value = serde_json::from_slice(&wire).expect("json");
    let hex_art = value["artifact_bytes_hex"]
        .as_str()
        .expect("artifact hex")
        .to_string();
    let mut art = hex::decode(hex_art).expect("decode artifact");
    art[0] ^= 0x01;
    value["artifact_bytes_hex"] = serde_json::Value::String(hex::encode(&art));
    serde_json::to_vec(&value).expect("serialize tampered")
}

/// Store raw bytes + an index entry on a node WITHOUT announcing them.
fn store_locally(
    node: &GossipMeshNode,
    key_bundle: &ImplBundle,
    raw: &[u8],
    author: &str,
) -> BundleHash {
    let hash = node.blobs().put_blob(raw).expect("put blob");
    node.docs()
        .publish_entry(DocIndexEntry {
            key: key_bundle.doc_key(),
            author: AuthorId::parse(author).expect("author"),
            blob_hash: hash.clone(),
            claimed_len: raw.len() as u64,
        })
        .expect("publish entry");
    hash
}

fn announce_for(
    origin: &GossipMeshNode,
    bundle: &ImplBundle,
    hash: &BundleHash,
    advertised: (u64, u64),
) -> GossipWireMessage {
    GossipWireMessage::GossipAnnounce {
        origin_peer_id: origin.endpoint_id().to_string(),
        abi_id: bundle.abi_id().to_hex(),
        artifact_blake3: bundle.artifact_blake3().to_hex(),
        bundle_hash: hash.to_hex(),
        step_bound: advertised.0,
        stack_bytes: advertised.1,
        hop_ttl: MAX_GOSSIP_HOPS,
    }
}

fn indexed_hashes(node: &GossipMeshNode, abi: &AbiId) -> Vec<BundleHash> {
    node.docs()
        .list_impls_for_abi(abi, 256)
        .expect("list impls")
        .into_iter()
        .map(|e| e.blob_hash)
        .collect()
}

fn decision_for<'a>(
    outcome: &'a SpecResolutionOutcome,
    hash: &BundleHash,
    source: CandidateSource,
) -> &'a SpecCandidateDecision {
    outcome
        .reports
        .iter()
        .find(|r| {
            r.source == source
                && match &r.decision {
                    SpecCandidateDecision::InstalledInitial {
                        bundle_hash,
                        artifact_blake3: _,
                        rank: _,
                    }
                    | SpecCandidateDecision::HotSwapped {
                        bundle_hash,
                        previous_artifact: _,
                        new_artifact: _,
                        previous_rank: _,
                        new_rank: _,
                    }
                    | SpecCandidateDecision::RetainedCurrent {
                        bundle_hash,
                        current_artifact: _,
                        candidate_artifact: _,
                        current_rank: _,
                        candidate_rank: _,
                    } => bundle_hash == hash,
                    SpecCandidateDecision::Rejected {
                        bundle_hash,
                        reason: _,
                        quarantined: _,
                    } => bundle_hash.as_ref() == Some(hash),
                }
        })
        .map(|r| &r.decision)
        .unwrap_or_else(|| panic!("no {source:?} report for {}: {outcome:#?}", hash.to_hex()))
}

fn assert_quarantined_rejection(decision: &SpecCandidateDecision, code: &str) {
    match decision {
        SpecCandidateDecision::Rejected {
            bundle_hash: Some(_),
            reason,
            quarantined,
        } => {
            assert_eq!(reason.code(), code, "unexpected rejection {reason}");
            assert!(
                *quarantined || matches!(reason, SpecCandidateRejection::Quarantined),
                "rejection must quarantine: {reason}"
            );
        }
        other => panic!("expected {code} rejection, got {other:?}"),
    }
}

fn read_slot_artifact(
    resolver: &SpecResolver<ProofWitnessVerifier, AtomicFsSlotTable>,
    abi: &AbiId,
) -> Vec<u8> {
    fs::read(resolver.slots().artifact_path(abi)).expect("read slot artifact")
}

async fn open_node(
    data_dir: PathBuf,
    seeds: Vec<iroh::EndpointAddr>,
    verifier: &Arc<dyn AdmissionVerifierPort + Send + Sync>,
) -> GossipMeshNode {
    let (node, _recovery) = GossipMeshNode::open_and_bind(
        GossipMeshConfig {
            data_dir,
            // Mesh-level abi-only slot admission stays OFF: the spec-pinned resolver is
            // the sole slot authority on the consumer.
            subscribed_abis: Vec::new(),
            seed_peers: seeds,
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        Arc::clone(verifier),
    )
    .await
    .expect("open mesh node");
    node
}

#[test]
fn resolve_spec_cli_fails_closed_on_bad_identity_and_empty_store() {
    let work = make_work_dir("cli");
    let bin = env!("CARGO_BIN_EXE_noble-iroh-store");
    let witness_bin = std::env::current_exe().expect("current exe");
    let hex = |c: char| std::iter::repeat_n(c, 64).collect::<String>();
    let run = |spec: &str| {
        std::process::Command::new(bin)
            .arg("resolve-spec")
            .arg("--data-dir")
            .arg(work.join("store"))
            .args(["--spec-id", spec])
            .args(["--contract-id", &hex('b')])
            .args(["--abi-id", &hex('c')])
            .arg("--witness-bin")
            .arg(&witness_bin)
            .args(["--pubkey-hex", &"aa".repeat(56)])
            .output()
            .expect("run resolve-spec")
    };

    let bad = run("not-a-digest");
    assert!(!bad.status.success());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("invalid digest"));

    let empty = run(&hex('a'));
    assert!(
        !empty.status.success(),
        "unresolved identity must exit non-zero"
    );
    let report: serde_json::Value =
        serde_json::from_slice(&empty.stdout).expect("resolve-spec JSON report");
    assert_eq!(report["status"], "unresolved");
    assert_eq!(report["zero_caller_hash_churn"], false);
    assert_eq!(
        report["caller_binding_digest"],
        SpecIdentity::parse_hex(&hex('a'), &hex('b'), &hex('c'))
            .expect("identity")
            .caller_binding_digest()
            .to_hex()
    );
    let _ = fs::remove_dir_all(&work);
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn spec_id_live_resolution_and_zero_churn_hot_swap_over_iroh_quic() {
    let work = make_work_dir("e2e");
    let id = SpecIdentity::new(
        SpecId::from_digest(Blake3Hex32::of_bytes(b"e2e-spec-mlkem1024-ntt")),
        ContractId::from_digest(Blake3Hex32::of_bytes(b"e2e-contract-mlkem1024-ntt")),
        AbiId::from_digest(Blake3Hex32::of_bytes(b"e2e-abi-mlkem1024-ntt-sysv-avx512")),
    );
    let abi = id.abi_id().clone();
    let req = SpecResolutionRequest::new(id.clone());
    let mesh_verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> =
        Arc::new(ProofWitnessVerifier);

    // ---- Live 3-endpoint Iroh QUIC topology: A -> B -> C ----
    let node_b = open_node(work.join("b"), Vec::new(), &mesh_verifier).await;
    let b_task = node_b.spawn_accept_loop();
    let node_c = open_node(work.join("c"), vec![node_b.endpoint_addr()], &mesh_verifier).await;
    let c_task = node_c.spawn_accept_loop();
    let node_a = open_node(work.join("a"), vec![node_b.endpoint_addr()], &mesh_verifier).await;
    let a_task = node_a.spawn_accept_loop();
    node_a
        .connect_and_hello(node_b.endpoint_addr())
        .await
        .expect("A hello B");
    node_c
        .connect_and_hello(node_b.endpoint_addr())
        .await
        .expect("C hello B");

    let mut resolver = SpecResolver::new(
        ProofWitnessVerifier,
        AtomicFsSlotTable::new(work.join("b-spec-slots")).expect("spec slot table"),
    );
    let live_a = IrohRemoteClient::bind_loopback(vec![node_a.endpoint_addr()])
        .await
        .expect("bind live QUIC client");
    let author = AuthorId::parse("foundry-node-a").expect("author");

    // ---- Phase 1: resolve @spec_id by live QUIC pull (v1 never gossiped) ----
    let v1 = honest(&id, 200, 128, ART_V1);
    let v1_hash = store_locally(
        &node_a,
        &v1,
        &v1.to_wire_bytes().expect("wire"),
        "foundry-node-a",
    );
    assert!(
        indexed_hashes(&node_b, &abi).is_empty(),
        "B must start empty"
    );
    let out1 = {
        let sources = [
            SpecCandidateSource::new(
                CandidateSource::LocalDiskStore,
                node_b.blobs(),
                node_b.docs(),
            ),
            SpecCandidateSource::new(CandidateSource::LiveIrohPeer, &live_a, &live_a),
        ];
        resolver.resolve(&req, &sources).expect("resolve v1")
    };
    match decision_for(&out1, &v1_hash, CandidateSource::LiveIrohPeer) {
        SpecCandidateDecision::InstalledInitial {
            bundle_hash: _,
            artifact_blake3,
            rank,
        } => {
            assert_eq!(artifact_blake3, v1.artifact_blake3());
            assert_eq!(*rank, SpecRank::new(200, 128));
        }
        other => panic!("v1 must install initially, got {other:?}"),
    }
    assert!(out1.zero_caller_hash_churn);
    let slot_v1 = out1.resolved.clone().expect("v1 resolved");
    assert_eq!(slot_v1.identity, id);
    assert_eq!(read_slot_artifact(&resolver, &abi), ART_V1);
    let caller_digest = slot_v1.caller_binding_digest.clone();
    assert_eq!(caller_digest, id.caller_binding_digest());

    // ---- Phase 2: superoptimized v2 under the EXACT SAME identity via live gossip ----
    let v2 = honest(&id, 80, 64, ART_V2);
    let v2_hash = node_a
        .publish_and_gossip(author.clone(), &v2)
        .await
        .expect("A publishes v2");
    assert!(
        indexed_hashes(&node_b, &abi).contains(&v2_hash),
        "B mesh must verify + persist gossiped v2"
    );
    assert!(
        indexed_hashes(&node_c, &abi).contains(&v2_hash),
        "B must re-gossip verified v2 downstream to C"
    );
    let out2 = {
        let sources = [SpecCandidateSource::new(
            CandidateSource::LocalDiskStore,
            node_b.blobs(),
            node_b.docs(),
        )];
        resolver.resolve(&req, &sources).expect("resolve v2")
    };
    match decision_for(&out2, &v2_hash, CandidateSource::LocalDiskStore) {
        SpecCandidateDecision::HotSwapped {
            bundle_hash: _,
            previous_artifact,
            new_artifact,
            previous_rank,
            new_rank,
        } => {
            assert_eq!(previous_artifact, v1.artifact_blake3());
            assert_eq!(new_artifact, v2.artifact_blake3());
            assert_eq!(*previous_rank, SpecRank::new(200, 128));
            assert_eq!(*new_rank, SpecRank::new(80, 64));
        }
        other => panic!("v2 must hot-swap v1, got {other:?}"),
    }
    assert!(out2.zero_caller_hash_churn);
    let slot_v2 = out2.resolved.clone().expect("v2 resolved");
    assert_eq!(
        slot_v2.identity, slot_v1.identity,
        "caller identity unchanged"
    );
    assert_eq!(
        slot_v2.caller_binding_digest, caller_digest,
        "zero caller hash churn"
    );
    assert_ne!(
        slot_v2.artifact_blake3, slot_v1.artifact_blake3,
        "implementation changed"
    );
    assert_ne!(slot_v2.bundle_blake3, slot_v1.bundle_blake3);
    assert_eq!(read_slot_artifact(&resolver, &abi), ART_V2);

    let assert_slot_still_v2 =
        |resolver: &SpecResolver<ProofWitnessVerifier, AtomicFsSlotTable>,
         outcome: &SpecResolutionOutcome| {
            let cur = outcome.resolved.clone().expect("slot present");
            assert_eq!(
                cur.artifact_blake3,
                *v2.artifact_blake3(),
                "slot must stay on v2"
            );
            assert_eq!(cur.rank, SpecRank::new(80, 64));
            assert_eq!(cur.caller_binding_digest, caller_digest);
            assert!(outcome.zero_caller_hash_churn);
            assert_eq!(read_slot_artifact(resolver, &abi), ART_V2);
        };
    let c_received_before_controls = node_c.stats().expect("C stats").announces_received;

    // ---- NC1: cross-spec substitution (wrong spec_id, valid contract_id + abi_id) ----
    let evil_id = SpecIdentity::new(
        SpecId::from_digest(Blake3Hex32::of_bytes(b"e2e-spec-EVIL-substitute")),
        id.contract_id().clone(),
        abi.clone(),
    );
    let evil = honest(&evil_id, 40, 32, ART_EVIL);
    let evil_hash = node_a
        .publish_and_gossip(author.clone(), &evil)
        .await
        .expect("A publishes cross-spec bundle");
    assert!(
        indexed_hashes(&node_b, &abi).contains(&evil_hash),
        "abi-keyed mesh index accepts it; the spec-pinned resolver must not"
    );

    // ---- NC2: 1-bit artifact tamper served by A and announced over QUIC ----
    let tamper_src = honest(&id, 20, 16, ART_TAMPER);
    let tampered = tamper_one_bit(&tamper_src);
    let tampered_hash = store_locally(&node_a, &tamper_src, &tampered, "tamper-node-a");
    let tamper_announce = announce_for(&node_a, &tamper_src, &tampered_hash, (20, 16));
    let tamper_err =
        send_gossip_message(node_a.endpoint(), node_b.endpoint_addr(), &tamper_announce)
            .await
            .expect_err("B mesh must reject tampered bundle");
    assert!(
        tamper_err.to_string().contains("quarantined"),
        "{tamper_err}"
    );
    assert!(node_b
        .is_quarantined(&tampered_hash, &abi)
        .expect("quarantine lookup"));

    // ---- NC3: regressing candidate (step=150 > 80) ----
    let v3 = honest(&id, 150, 64, ART_V3);
    let v3_hash = node_a
        .publish_and_gossip(author.clone(), &v3)
        .await
        .expect("A publishes regressing v3");

    // ---- NC4a: forged cost ADVERTISEMENT (announce claims step=5 for honest v3) ----
    let adv_err = send_gossip_message(
        node_a.endpoint(),
        node_b.endpoint_addr(),
        &announce_for(&node_a, &v3, &v3_hash, (5, 8)),
    )
    .await
    .expect_err("B mesh must reject forged cost advertisement");
    assert!(
        adv_err.to_string().contains("forged cost claim"),
        "{adv_err}"
    );
    assert!(
        !node_b.is_quarantined(&v3_hash, &abi).expect("lookup"),
        "forged advertisement must never poison the honest bundle hash"
    );

    // ---- NC4b: forged cost CLAIM (bundle claims 10/32, proof only establishes 200/128) ----
    let forged = bundle_for(&id, (10, 32), Some((200, 128)), ART_FORGED);
    let forged_hash = store_locally(
        &node_a,
        &forged,
        &forged.to_wire_bytes().expect("wire"),
        "foundry-node-a",
    );
    let forged_err = send_gossip_message(
        node_a.endpoint(),
        node_b.endpoint_addr(),
        &announce_for(&node_a, &forged, &forged_hash, (10, 32)),
    )
    .await
    .expect_err("B mesh must reject below-proven cost claim");
    assert!(
        forged_err.to_string().contains("quarantined"),
        "{forged_err}"
    );

    // ---- NC4c: unverifiable witness with an attractive cost claim ----
    let unverified = bundle_for(&id, (5, 8), None, ART_UNVERIFIED);
    let unverified_hash = store_locally(
        &node_a,
        &unverified,
        &unverified.to_wire_bytes().expect("wire"),
        "foundry-node-a",
    );
    let unv_err = send_gossip_message(
        node_a.endpoint(),
        node_b.endpoint_addr(),
        &announce_for(&node_a, &unverified, &unverified_hash, (5, 8)),
    )
    .await
    .expect_err("B mesh must reject unverifiable bundle");
    assert!(
        unv_err.to_string().contains("verifier rejected"),
        "{unv_err}"
    );

    // Never re-gossiped: B persisted none of the bad bundles and forwarded ONLY the two
    // mesh-valid announcements (cross-spec + regressing) to C.
    let b_index = indexed_hashes(&node_b, &abi);
    let c_index = indexed_hashes(&node_c, &abi);
    for bad in [&tampered_hash, &forged_hash, &unverified_hash] {
        assert!(
            !b_index.contains(bad),
            "B must never persist a rejected bundle"
        );
        assert!(
            !c_index.contains(bad),
            "B must never re-gossip a rejected bundle"
        );
    }
    let c_received_after_controls = node_c.stats().expect("C stats").announces_received;
    assert_eq!(
        c_received_after_controls - c_received_before_controls,
        2,
        "C must only ever hear the 2 mesh-verified announcements"
    );

    // ---- Spec-pinned resolution across local disk + live A: everything fails closed ----
    let out3 = {
        let sources = [
            SpecCandidateSource::new(
                CandidateSource::LocalDiskStore,
                node_b.blobs(),
                node_b.docs(),
            ),
            SpecCandidateSource::new(CandidateSource::LiveIrohPeer, &live_a, &live_a),
        ];
        resolver.resolve(&req, &sources).expect("resolve controls")
    };
    assert_eq!(out3.installed_or_swapped, 0, "{out3:#?}");
    assert_slot_still_v2(&resolver, &out3);

    // NC1: cross-spec substitution rejected (local disk copy delivered by gossip).
    assert_quarantined_rejection(
        decision_for(&out3, &evil_hash, CandidateSource::LocalDiskStore),
        "E_SPEC_MISMATCH",
    );
    assert!(resolver.is_quarantined(&id, &evil_hash));
    // NC2: 1-bit tamper pulled live from A rejected & quarantined.
    assert_quarantined_rejection(
        decision_for(&out3, &tampered_hash, CandidateSource::LiveIrohPeer),
        "E_SPEC_ARTIFACT_TAMPERED",
    );
    assert!(resolver.is_quarantined(&id, &tampered_hash));
    // NC3: regressing candidate retained (monotonicity).
    match decision_for(&out3, &v3_hash, CandidateSource::LocalDiskStore) {
        SpecCandidateDecision::RetainedCurrent {
            bundle_hash: _,
            current_artifact,
            candidate_artifact,
            current_rank,
            candidate_rank,
        } => {
            assert_eq!(current_artifact, v2.artifact_blake3());
            assert_eq!(candidate_artifact, v3.artifact_blake3());
            assert_eq!(*current_rank, SpecRank::new(80, 64));
            assert_eq!(*candidate_rank, SpecRank::new(150, 64));
        }
        other => panic!("v3 must be retained, got {other:?}"),
    }
    assert!(
        !resolver.is_quarantined(&id, &v3_hash),
        "honest regressing bundle is not malicious"
    );
    // NC4: forged cost claim + unverifiable witness rejected & quarantined.
    assert_quarantined_rejection(
        decision_for(&out3, &forged_hash, CandidateSource::LiveIrohPeer),
        "E_SPEC_FORGED_COST_CLAIM",
    );
    assert_quarantined_rejection(
        decision_for(&out3, &unverified_hash, CandidateSource::LiveIrohPeer),
        "E_SPEC_VERIFIER_REJECTED",
    );

    // ---- Idempotent re-resolution: quarantined bundles short-circuit before verification ----
    let out4 = {
        let sources = [
            SpecCandidateSource::new(
                CandidateSource::LocalDiskStore,
                node_b.blobs(),
                node_b.docs(),
            ),
            SpecCandidateSource::new(CandidateSource::LiveIrohPeer, &live_a, &live_a),
        ];
        resolver.resolve(&req, &sources).expect("re-resolve")
    };
    assert_eq!(out4.installed_or_swapped, 0);
    assert_slot_still_v2(&resolver, &out4);
    for bad in [&evil_hash, &tampered_hash, &forged_hash, &unverified_hash] {
        assert_quarantined_rejection(
            decision_for(&out4, bad, CandidateSource::LiveIrohPeer),
            "E_SPEC_QUARANTINED",
        );
    }

    // ---- Crash-consistent on-disk state: exactly one committed slot, bound to v2 ----
    let recovery = resolver
        .slots()
        .recover_slot_dir()
        .expect("recover spec slots");
    assert_eq!(recovery.valid_committed_slots.len(), 1, "{recovery:?}");
    assert!(recovery.torn_slot_files.is_empty());
    assert_eq!(
        resolver
            .slots()
            .current_slot(&abi)
            .expect("live slot")
            .artifact_blake3(),
        v2.artifact_blake3()
    );

    println!(
        "spec_hotswap_e2e: caller_binding={} v1(impl={}, 200/128) -> v2(impl={}, 80/64); \
         zero_caller_hash_churn=true; controls rejected: cross-spec, 1-bit tamper, \
         regression(150/64 retained), forged advert, forged claim, unverified",
        caller_digest.to_hex(),
        v1.artifact_blake3().to_hex(),
        v2.artifact_blake3().to_hex()
    );

    live_a.close().await;
    a_task.abort();
    b_task.abort();
    c_task.abort();
    node_a.close().await;
    node_b.close().await;
    node_c.close().await;
    let _ = fs::remove_dir_all(&work);
}
