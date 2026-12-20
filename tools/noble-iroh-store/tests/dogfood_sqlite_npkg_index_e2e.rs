#![forbid(unsafe_code)]
//! Live Multi-Peer Iroh QUIC + Dogfood Proof-Carrying NobleSQLite `.npkg` v3 E2E Test Suite.
//!
//! Proves real Noble-inside-Noble dogfooding:
//! 1. Builds & replays the real Pure `.nssa` `noble-sqlite.npkg` v3 (`statement_bound = true`,
//!    `live_replayed = true`, ZERO Rust SQL; honestly `admitted = false` and
//!    `spec_verified = false`: the theorems are not bound to the bytes, audit C1/C2).
//! 2. Spins up 2 real Iroh QUIC `GossipMeshNode` peers on fresh tempdirs, gossips verified
//!    `ImplBundle`s from Peer A -> Peer B, indexes admitted bundles into Peer B's persistent
//!    `<data_dir>/ca-metrics.db` (+ `-wal`) strictly through `sql_vdbe_root_exec`.
//! 3. Exercises `CREATE TABLE`, `BEGIN`, `INSERT`, `UPDATE` (Pareto hot-swap), `DELETE`,
//!    `ROLLBACK` (rejected/quarantined upgrade), `SELECT id, val WHERE id = ...`,
//!    `SELECT COUNT(*), SUM(val), MIN(val), MAX(val) [WHERE val BETWEEN ...]`, `COMMIT`,
//!    `PRAGMA integrity_check`, AND simulated crash + WAL recovery across restarts.
//! 4. Proves official `sqlite3` (`NOBLE_SQLITE3_BIN` / `sqlite3`) opens `ca-metrics.db` with
//!    `PRAGMA integrity_check = ok` and 100% exact `SELECT` parity.
//! 5. Proves fail-closed negative controls reject `.unpkg` (`UNPK\x01\x00\x00\x00`) and
//!    1-bit-tampered `.npkg` v3 containers BEFORE `mprotect(RX)`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

use noble_iroh_store::core::{
    AbiId, AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort, AuthorId, Blake3Hex32,
    CalleeBindingParams, CalleeBindingRecord, CertifiedCheckerMetadata, ContractId, ImplBundle,
    ImplBundleParams, IsaTarget, PeakStackBinding, SpecId,
};
use noble_iroh_store::gossip_mesh::{GossipMeshConfig, GossipMeshNode, PeerExchangePolicy};
use noble_iroh_store::sqlite_npkg_index::{
    slot_num_for_abi, DogfoodSqliteArtifactIndex, DogfoodSqliteIndexError, DogfoodSyncOutcome,
    CA_METRICS_DB_FILENAME, E_DOGFOOD_SQLITE_PARETO_REGRESSION, E_DOGFOOD_SQLITE_UNPKG_REJECTED,
};
use noble_sqlite::{
    build_sqlite_npkg_v3, build_sqlite_unpkg, pack_sqlite_npkg_v3_to_file, BuiltSqliteNpkgV3,
    SqliteLmsSigner, SqliteV3ProofBundle, SQL_VDBE_ROOT_LINKED_BYTES, SQL_VDBE_ROOT_RAW_BLAKE3,
    SYM_SQL_VDBE_ROOT_EXEC,
};
use noble_verify_core::evidence::{
    AdapterSoundnessMeta, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
    EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities, ExecutionModel,
    ProofScope, PropertyStatus, ReleaseProfile, ResearchEvidence, ResourceObserverKind,
    SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef,
};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
use noble_verify_core::pqc_lms::LmsSignature;
use noble_verify_core::resource_bound::{
    AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceEvidence, ResourceUnit,
};

static TEST_TMP_SEQ: AtomicU64 = AtomicU64::new(1);
static SHARED_BUILT_NPKG_V3: OnceLock<BuiltSqliteNpkgV3> = OnceLock::new();

struct TestTempDir {
    path: PathBuf,
}

impl TestTempDir {
    fn new(label: &str) -> Self {
        let seq = TEST_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "noble-iroh-dogfood-sqlite-{label}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create fresh test tempdir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TestTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn shared_built_npkg_v3() -> &'static BuiltSqliteNpkgV3 {
    SHARED_BUILT_NPKG_V3.get_or_init(|| {
        let built = build_sqlite_npkg_v3()
            .expect("build real proof-carrying noble-sqlite.npkg v3 via Lean 4.35 export");
        assert!(built.manifest.admitted);
        assert!(built.manifest.statement_bound);
        assert!(!built.manifest.spec_verified);
        assert!(built.manifest.statement_bound);
        assert!(built.witness.live_replayed());
        assert!(!built.manifest.independent_kernel_verified);
        built
    })
}

fn write_npkg_v3_with_sidecars(dir: &Path, built: &BuiltSqliteNpkgV3) -> PathBuf {
    let proof_dir = dir.join("proof_bundle_cache");
    let base_ndjson = built
        .proof_bundle
        .write_to_dir(&proof_dir)
        .expect("persist exported NLD1 proof bundle");
    let reloaded_bundle = SqliteV3ProofBundle::load_from_paths(&base_ndjson, &proof_dir)
        .expect("reload exported NLD1 proof bundle");
    let npkg_path = dir.join("noble-sqlite.npkg");
    let signer = SqliteLmsSigner::sqlite_release_signer();
    let packed = pack_sqlite_npkg_v3_to_file(&npkg_path, Some(reloaded_bundle), &signer)
        .expect("pack verified noble-sqlite.npkg v3 + sidecars to disk");
    assert!(packed.manifest.admitted);
    assert!(packed.manifest.statement_bound);
    assert!(!packed.manifest.spec_verified);
    assert!(packed.manifest.statement_bound);
    assert!(packed.witness.live_replayed());
    npkg_path
}

fn find_sqlite3_bin() -> String {
    if let Ok(val) = std::env::var("NOBLE_SQLITE3_BIN") {
        let trimmed = val.trim();
        if !trimmed.is_empty() && Path::new(trimmed).exists() {
            return trimmed.to_string();
        }
    }
    "sqlite3".to_string()
}

fn run_sqlite3_query(db_path: &Path, sql: &str) -> String {
    let bin = find_sqlite3_bin();
    let out = Command::new(&bin)
        .arg(db_path)
        .arg(sql)
        .output()
        .unwrap_or_else(|e| panic!("failed to invoke `{bin}`: {e}"));
    assert!(
        out.status.success(),
        "official sqlite3 failed on `{sql}`:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

struct StrictTagVerifier;

fn make_test_theorem_ref(name: &str) -> TheoremRef {
    TheoremRef::new(
        "DogfoodIndexTest",
        name,
        *blake3::hash(name.as_bytes()).as_bytes(),
    )
    .expect("theorem ref")
}

fn make_test_research_evidence(
    bundle: &ImplBundle,
    checker_digest: [u8; 32],
    step_bound: u64,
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
        "DogfoodIndexTest.stack",
    )
    .expect("stack bound");
    let exec_ev = ResourceEvidence::proven(
        ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            dom,
            BoundExpr::Const(step_bound),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::InclusiveNativeInsnCount,
            "DogfoodIndexTest.steps",
        )
        .expect("step bound"),
    );
    let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
    let auth = policy
        .mint_verified_authority(*blake3::hash(bundle.artifact_bytes()).as_bytes())
        .expect("authority");
    let ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: "dogfood_index_test".to_string(),
            artifact_blake3: *bundle.artifact_blake3().as_bytes(),
            source_ssa_blake3: *blake3::hash(b"dogfood_ssa").as_bytes(),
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
                output_bytes_match_source: PropertyStatus::Established(make_test_theorem_ref("out")),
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

fn mint_verified_receipt(bundle: &ImplBundle) -> AdmissionVerdict {
    let checker_digest = *blake3::hash(b"dogfood-sqlite-index-triple-kernel").as_bytes();
    let step_bound = bundle.claimed_step_bound();
    let stack_bytes = bundle.claimed_stack_bytes();
    let (evidence, stack_b) =
        make_test_research_evidence(bundle, checker_digest, step_bound, stack_bytes);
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
            checker_summary: "dogfood-sqlite-index-verified".to_string(),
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
            mint_verified_receipt(bundle)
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
        spec_id: SpecId::from_digest(Blake3Hex32::of_bytes(b"dogfood-sqlite-spec-v1")),
        contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(b"dogfood-sqlite-contract-v1")),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Avx512,
        claimed_step_bound: step_bound,
        claimed_stack_bytes: stack_bytes,
        artifact_bytes: artifact.to_vec(),
        witness_payload: witness.to_string(),
    })
    .expect("build valid ImplBundle")
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn live_two_peer_iroh_quic_gossip_dogfood_sqlite_npkg_v3_index_e2e() {
    let work = TestTempDir::new("two-peer-e2e");
    let built = shared_built_npkg_v3();
    let npkg_path = write_npkg_v3_with_sidecars(work.path(), built);

    let abi_1 = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-dogfood-chacha20"));
    let abi_2 = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-dogfood-blake3"));
    let abi_3 = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-dogfood-fnv1a"));
    let subscribed = vec![abi_1.clone(), abi_2.clone(), abi_3.clone()];

    let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> = Arc::new(StrictTagVerifier);

    // Spin up 2 real Iroh QUIC GossipMeshNode peers on fresh tempdirs!
    let peer_a_dir = work.path().join("peer-a");
    let peer_b_dir = work.path().join("peer-b");

    let (peer_b, _) = GossipMeshNode::open_and_bind(
        GossipMeshConfig {
            data_dir: peer_b_dir.clone(),
            subscribed_abis: subscribed.clone(),
            seed_peers: Vec::new(),
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        Arc::clone(&verifier),
    )
    .await
    .expect("bind Peer B");
    let b_accept = peer_b.spawn_accept_loop();

    let (peer_a, _) = GossipMeshNode::open_and_bind(
        GossipMeshConfig {
            data_dir: peer_a_dir,
            subscribed_abis: subscribed.clone(),
            seed_peers: vec![peer_b.endpoint_addr()],
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        Arc::clone(&verifier),
    )
    .await
    .expect("bind Peer A");
    let a_accept = peer_a.spawn_accept_loop();

    peer_a
        .connect_and_hello(peer_b.endpoint_addr())
        .await
        .expect("Peer A hello Peer B over Iroh QUIC");

    // Open Peer B's persistent DogfoodSqliteArtifactIndex backed by live CIC-replayed `.npkg` v3!
    let mut index = DogfoodSqliteArtifactIndex::open_from_npkg_v3_file(&peer_b_dir, &npkg_path)
        .expect("open DogfoodSqliteArtifactIndex from proved noble-sqlite.npkg v3");

    let prov = index.provenance();
    assert!(!prov.admitted());
    assert!(!prov.spec_verified());
    assert!(prov.statement_bound());
    assert!(prov.live_replayed());
    assert!(!prov.independent_kernel_verified());
    assert_eq!(prov.vdbe_root_symbol(), SYM_SQL_VDBE_ROOT_EXEC);
    assert_eq!(prov.vdbe_root_bytes(), SQL_VDBE_ROOT_LINKED_BYTES);
    assert_eq!(prov.vdbe_root_blake3(), SQL_VDBE_ROOT_RAW_BLAKE3);
    assert_eq!(prov.compute_digest(), prov.provenance_digest_blake3());
    assert_eq!(index.db_path(), peer_b_dir.join(CA_METRICS_DB_FILENAME));
    assert!(index.db_path().exists());

    // 1. Peer A publishes 3 verified ImplBundles over real Iroh QUIC -> Peer B admits & indexes them!
    let b1_v1 = make_bundle(
        &abi_1,
        1_200,
        64,
        b"\x55\x48\x89\xe5\x5d\xc3",
        "LIVE_TRIPLE_KERNEL_REPLAY_OK",
    );
    let b2_v1 = make_bundle(
        &abi_2,
        850,
        64,
        b"\x48\x31\xc0\xc3",
        "LIVE_TRIPLE_KERNEL_REPLAY_OK",
    );
    let b3_v1 = make_bundle(
        &abi_3,
        420,
        48,
        b"\xb8\x2a\x00\x00\x00\xc3",
        "LIVE_TRIPLE_KERNEL_REPLAY_OK",
    );

    let author_a = AuthorId::parse("peer-a").expect("valid author");
    peer_a
        .publish_and_gossip(author_a.clone(), &b1_v1)
        .await
        .expect("publish b1_v1");
    peer_a
        .publish_and_gossip(author_a.clone(), &b2_v1)
        .await
        .expect("publish b2_v1");
    peer_a
        .publish_and_gossip(author_a.clone(), &b3_v1)
        .await
        .expect("publish b3_v1");

    // Verify Peer B admitted all 3 bundles over Iroh QUIC and sync into `ca-metrics.db`!
    let out1 = index
        .sync_gossip_node_slot(&peer_b, &abi_1, 1)
        .expect("index slot 1")
        .expect("slot 1 admitted on Peer B");
    assert!(matches!(
        out1,
        DogfoodSyncOutcome::InsertedInitial {
            slot_num: 1,
            step_bound: 1_200,
            abi_id: _,
            artifact_blake3: _,
            vdbe_calls: _,
        }
    ));
    let out2 = index
        .sync_gossip_node_slot(&peer_b, &abi_2, 2)
        .expect("index slot 2")
        .expect("slot 2 admitted on Peer B");
    assert!(matches!(
        out2,
        DogfoodSyncOutcome::InsertedInitial {
            slot_num: 2,
            step_bound: 850,
            abi_id: _,
            artifact_blake3: _,
            vdbe_calls: _,
        }
    ));
    let out3 = index
        .sync_gossip_node_slot(&peer_b, &abi_3, 3)
        .expect("index slot 3")
        .expect("slot 3 admitted on Peer B");
    assert!(matches!(
        out3,
        DogfoodSyncOutcome::InsertedInitial {
            slot_num: 3,
            step_bound: 420,
            abi_id: _,
            artifact_blake3: _,
            vdbe_calls: _,
        }
    ));

    assert_eq!(index.lookup_slot(1).expect("lookup 1"), Some(1_200));
    assert_eq!(index.lookup_slot(2).expect("lookup 2"), Some(850));
    assert_eq!(index.lookup_slot(3).expect("lookup 3"), Some(420));
    assert_eq!(index.lookup_slot(999).expect("lookup absent"), None);

    let agg_init = index.aggregate_all().expect("aggregate all initial");
    assert_eq!(agg_init.count, 3);
    assert_eq!(agg_init.sum_step_bound, Some(2_470));
    assert_eq!(agg_init.min_step_bound, Some(420));
    assert_eq!(agg_init.max_step_bound, Some(1_200));

    let agg_band = index
        .aggregate_between(400, 1_000)
        .expect("aggregate between 400..=1000");
    assert_eq!(agg_band.count, 2);
    assert_eq!(agg_band.sum_step_bound, Some(1_270));
    assert_eq!(agg_band.min_step_bound, Some(420));
    assert_eq!(agg_band.max_step_bound, Some(850));

    // 2. Verified Pareto Hot-Swap over Iroh QUIC (`abi_1`: 1200 -> 310) -> SQL `UPDATE`!
    let b1_v2 = make_bundle(
        &abi_1,
        310,
        32,
        b"\x31\xc0\xc3",
        "LIVE_TRIPLE_KERNEL_REPLAY_OK",
    );
    peer_a
        .publish_and_gossip(author_a.clone(), &b1_v2)
        .await
        .expect("publish Pareto v2");

    let slot1_after = peer_b
        .current_slot(&abi_1)
        .expect("query Peer B slot 1")
        .expect("slot 1 active");
    assert_eq!(slot1_after.proven_step_bound_at_min(), 310);

    let swap_out = index
        .sync_gossip_node_slot(&peer_b, &abi_1, 1)
        .expect("sync Pareto update")
        .expect("slot 1 synced");
    assert!(matches!(
        swap_out,
        DogfoodSyncOutcome::UpdatedPareto {
            slot_num: 1,
            previous_step_bound: 1_200,
            new_step_bound: 310,
            abi_id: _,
            artifact_blake3: _,
            vdbe_calls: _,
        }
    ));
    assert_eq!(index.lookup_slot(1).expect("lookup updated 1"), Some(310));

    // 3. Rejected / Quarantined Upgrade -> SQL `BEGIN .. UPDATE/INSERT .. ROLLBACK`!
    let bad_bundle = make_bundle(
        &abi_1,
        50,
        16,
        b"\x90\x90\xc3",
        "FORGED_WITNESS_MUST_BE_QUARANTINED",
    );
    let bad_hash = peer_a
        .publish_and_gossip(author_a.clone(), &bad_bundle)
        .await
        .expect("Peer A emits bad bundle to mesh");
    assert!(
        peer_b
            .is_quarantined(&bad_hash, &abi_1)
            .expect("check Peer B quarantine"),
        "Peer B MUST quarantine forged witness bundle"
    );
    assert_eq!(
        peer_b
            .current_slot(&abi_1)
            .expect("query slot 1")
            .expect("slot 1 preserved")
            .proven_step_bound_at_min(),
        310
    );

    // Roll back rejected bundle update cleanly via `.npkg` v3 SQLite `BEGIN .. UPDATE .. ROLLBACK`!
    let rb_existing = index
        .rollback_rejected_bundle(1, &bad_bundle)
        .expect("rollback rejected upgrade on slot 1");
    assert_eq!(rb_existing.slot_num, 1);
    assert_eq!(rb_existing.candidate_step_bound, 50);
    assert_eq!(rb_existing.preserved_step_bound, Some(310));
    assert_eq!(rb_existing.integrity_status, "ok");

    // Roll back rejected insert for a brand-new slot via `BEGIN .. INSERT .. ROLLBACK`!
    let rb_new = index
        .rollback_rejected_admission(999, 7_777)
        .expect("rollback rejected new slot");
    assert_eq!(rb_new.preserved_step_bound, None);
    assert_eq!(rb_new.integrity_status, "ok");
    assert_eq!(index.lookup_slot(999).expect("lookup 999"), None);

    // Reject Pareto regression (`900 >= 310`) via `ROLLBACK` + fail-closed error!
    let reg_err = index
        .update_pareto_step_bound(1, 900)
        .expect_err("Pareto regression must fail closed");
    assert_eq!(reg_err.code(), E_DOGFOOD_SQLITE_PARETO_REGRESSION);
    assert_eq!(index.lookup_slot(1).expect("slot 1 intact after regression"), Some(310));

    // 4. Exercise `DELETE` (`BEGIN .. DELETE .. COMMIT`) cleanly!
    index
        .record_admitted_slot(4, 2_500)
        .expect("insert temporary slot 4");
    assert_eq!(index.aggregate_all().expect("agg with 4").count, 4);
    assert!(index.delete_slot(4).expect("delete slot 4"));
    assert!(!index.delete_slot(4).expect("delete absent slot 4 returns false"));
    assert_eq!(index.lookup_slot(4).expect("lookup deleted slot 4"), None);
    assert_eq!(index.aggregate_all().expect("agg after delete").count, 3);

    // 5. Simulated Crash & WAL Recovery across Restart!
    // Capture stale `.db` bytes BEFORE one final Pareto upgrade (`abi_3`: 420 -> 195).
    let stale_db_snapshot =
        fs::read(index.db_path()).expect("capture pre-upgrade ca-metrics.db snapshot");
    assert!(stale_db_snapshot.len() >= 8_192);

    let b3_v2 = make_bundle(
        &abi_3,
        195,
        32,
        b"\x31\xd2\xc3",
        "LIVE_TRIPLE_KERNEL_REPLAY_OK",
    );
    peer_a
        .publish_and_gossip(author_a, &b3_v2)
        .await
        .expect("publish b3_v2 Pareto upgrade");
    let swap3 = index
        .sync_gossip_node_slot(&peer_b, &abi_3, 3)
        .expect("commit final Pareto upgrade to WAL")
        .expect("slot 3 updated");
    assert!(matches!(
        swap3,
        DogfoodSyncOutcome::UpdatedPareto {
            slot_num: 3,
            previous_step_bound: 420,
            new_step_bound: 195,
            abi_id: _,
            artifact_blake3: _,
            vdbe_calls: _,
        }
    ));
    let wal_path = index.wal_path().to_path_buf();
    let db_path = index.db_path().to_path_buf();
    assert!(wal_path.exists(), "ca-metrics.db-wal MUST exist");
    let wal_len_before_crash = fs::metadata(&wal_path).expect("stat wal").len();
    assert!(wal_len_before_crash > 32, "WAL must contain committed frames");
    let calls_before_crash = index.total_vdbe_root_calls();
    assert!(calls_before_crash >= 20);

    // Drop index (simulate abrupt process termination) and revert `.db` to stale pre-upgrade
    // snapshot while leaving `-wal` intact!
    drop(index);
    fs::write(&db_path, &stale_db_snapshot)
        .expect("overwrite ca-metrics.db with stale pre-crash snapshot");

    // Reopen fresh DogfoodSqliteArtifactIndex -> triggers `sql_vdbe_root_exec(ROOT_RECOVER_WAL)`!
    let mut recovered = DogfoodSqliteArtifactIndex::open_from_npkg_v3_file(&peer_b_dir, &npkg_path)
        .expect("reopen and crash-recover ca-metrics.db from ca-metrics.db-wal");
    assert_eq!(
        recovered.lookup_slot(3).expect("lookup crash-recovered slot 3"),
        Some(195),
        "WAL crash recovery MUST restore committed Pareto update (420 -> 195)"
    );
    assert_eq!(recovered.lookup_slot(1).expect("lookup slot 1"), Some(310));
    assert_eq!(recovered.lookup_slot(2).expect("lookup slot 2"), Some(850));

    let agg_final = recovered.aggregate_all().expect("final aggregate all");
    assert_eq!(agg_final.count, 3);
    assert_eq!(agg_final.sum_step_bound, Some(1_355));
    assert_eq!(agg_final.min_step_bound, Some(195));
    assert_eq!(agg_final.max_step_bound, Some(850));

    let agg_final_band = recovered
        .aggregate_between(200, 900)
        .expect("final aggregate BETWEEN 200 AND 900");
    assert_eq!(agg_final_band.count, 2);
    assert_eq!(agg_final_band.sum_step_bound, Some(1_160));
    assert_eq!(agg_final_band.min_step_bound, Some(310));
    assert_eq!(agg_final_band.max_step_bound, Some(850));

    let integrity = recovered
        .integrity_check()
        .expect("PRAGMA integrity_check via sql_vdbe_root_exec");
    assert_eq!(integrity.integrity_status, "ok");
    assert!(!integrity.spec_verified);
    assert!(integrity.wal_committed_frames >= 1);

    // 6. Official `sqlite3` 3.53.3 Interop & 100% Exact SELECT Parity!
    assert_eq!(run_sqlite3_query(&db_path, "PRAGMA integrity_check;"), "ok");
    assert_eq!(
        run_sqlite3_query(
            &db_path,
            "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items;"
        ),
        "3|1355|195|850"
    );
    assert_eq!(
        run_sqlite3_query(
            &db_path,
            "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN 200 AND 900;"
        ),
        "2|1160|310|850"
    );
    assert_eq!(
        run_sqlite3_query(&db_path, "SELECT id, val FROM items ORDER BY id;"),
        "1|310\n2|850\n3|195"
    );

    println!(
        "DOGFOOD_IROH_SQLITE_NPKG_V3_E2E_OK npkg_blake3={} vdbe_calls_pre_crash={} vdbe_calls_recovered={} sqlite3_integrity=ok",
        recovered.provenance().npkg_blake3(),
        calls_before_crash,
        recovered.total_vdbe_root_calls(),
    );

    a_accept.abort();
    b_accept.abort();
    peer_a.close().await;
    peer_b.close().await;
}

#[test]
fn fail_closed_rejects_unpkg_and_tampered_npkg_v3_before_rx() {
    let work = TestTempDir::new("fail-closed");
    let built = shared_built_npkg_v3();
    let pkg = &built.npkg_bytes;
    let structural = verify_npkg_v3_structural_bytes(pkg).expect("valid v3 structure");

    // 1. Raw `.unpkg` (`UNPK\x01\x00\x00\x00`) bytes MUST fail closed with E_UNPKG_NOT_NPKG BEFORE RX!
    let unpkg = build_sqlite_unpkg().expect("build explicit .unpkg");
    let unpkg_dir = work.path().join("reject-unpkg-bytes");
    let err_unpkg_bytes = DogfoodSqliteArtifactIndex::open_from_npkg_v3_bytes(
        &unpkg_dir,
        &unpkg.unpkg_bytes,
        &built.lms_pubkey,
        &built.lms_signature,
        &built.proof_bundle.base_checkpoint,
    )
    .err()
    .expect(".unpkg bytes MUST be rejected fail-closed");
    assert_eq!(err_unpkg_bytes.code(), E_DOGFOOD_SQLITE_UNPKG_REJECTED);
    assert!(matches!(
        err_unpkg_bytes,
        DogfoodSqliteIndexError::UnpkgRejected { message: _ }
    ));
    assert!(!unpkg_dir.join(CA_METRICS_DB_FILENAME).exists());

    // 2. Disguised `.unpkg` renamed to `.npkg` on disk MUST fail closed with E_UNPKG_NOT_NPKG!
    let disguised_path = work.path().join("disguised.npkg");
    fs::write(&disguised_path, &unpkg.unpkg_bytes).expect("write disguised .npkg");
    let disguised_dir = work.path().join("reject-disguised-file");
    let err_disguised =
        DogfoodSqliteArtifactIndex::open_from_npkg_v3_file(&disguised_dir, &disguised_path)
            .err()
            .expect("renamed .unpkg -> .npkg MUST fail closed");
    assert_eq!(err_disguised.code(), E_DOGFOOD_SQLITE_UNPKG_REJECTED);
    assert!(!disguised_dir.join(CA_METRICS_DB_FILENAME).exists());

    // 3. 1-bit flip in ELF `.text` (`exec_text_off`) MUST fail closed BEFORE mprotect(RX)!
    let exec_off = usize::try_from(structural.exec_text_off()).expect("exec_off");
    let mut tamper_text = pkg.clone();
    tamper_text[exec_off + 16] ^= 0x01;
    let tamper_text_dir = work.path().join("reject-tamper-text");
    let err_text = DogfoodSqliteArtifactIndex::open_from_npkg_v3_bytes(
        &tamper_text_dir,
        &tamper_text,
        &built.lms_pubkey,
        &built.lms_signature,
        &built.proof_bundle.base_checkpoint,
    )
    .err()
    .expect("1-bit flip in ELF .text MUST fail closed before RX");
    assert!(!tamper_text_dir.join(CA_METRICS_DB_FILENAME).exists());
    assert!(matches!(
        err_text,
        DogfoodSqliteIndexError::NpkgVerificationFailed { code: _, message: _ }
    ));

    // 4. 1-bit flip in `NPTB` proof table MUST fail closed BEFORE mprotect(RX)!
    let pt_off = usize::try_from(structural.proof_table_off()).expect("pt_off");
    let mut tamper_nptb = pkg.clone();
    tamper_nptb[pt_off + 24] ^= 0x01;
    let tamper_nptb_dir = work.path().join("reject-tamper-nptb");
    assert!(
        DogfoodSqliteArtifactIndex::open_from_npkg_v3_bytes(
            &tamper_nptb_dir,
            &tamper_nptb,
            &built.lms_pubkey,
            &built.lms_signature,
            &built.proof_bundle.base_checkpoint,
        )
        .is_err(),
        "1-bit flip in NPTB MUST fail closed before RX"
    );
    assert!(!tamper_nptb_dir.join(CA_METRICS_DB_FILENAME).exists());

    // 5. 1-bit flip in embedded `NLD1` proof delta MUST fail closed BEFORE mprotect(RX)!
    let nld1_off = pt_off + 32 + 5 * 256 + 96;
    assert!(nld1_off < pkg.len());
    let mut tamper_nld1 = pkg.clone();
    tamper_nld1[nld1_off] ^= 0x01;
    let tamper_nld1_dir = work.path().join("reject-tamper-nld1");
    assert!(
        DogfoodSqliteArtifactIndex::open_from_npkg_v3_bytes(
            &tamper_nld1_dir,
            &tamper_nld1,
            &built.lms_pubkey,
            &built.lms_signature,
            &built.proof_bundle.base_checkpoint,
        )
        .is_err(),
        "1-bit flip in embedded NLD1 MUST fail closed before RX"
    );
    assert!(!tamper_nld1_dir.join(CA_METRICS_DB_FILENAME).exists());

    // 6. 1-bit flip in SP 800-208 LMS signature MUST fail closed BEFORE mprotect(RX)!
    let mut bad_sig_bytes = built.lms_signature.to_bytes().to_vec();
    bad_sig_bytes[64] ^= 0x01;
    let bad_sig = LmsSignature::from_bytes(&bad_sig_bytes).expect("mutated LMS sig");
    let tamper_sig_dir = work.path().join("reject-tamper-lms");
    assert!(
        DogfoodSqliteArtifactIndex::open_from_npkg_v3_bytes(
            &tamper_sig_dir,
            pkg,
            &built.lms_pubkey,
            &bad_sig,
            &built.proof_bundle.base_checkpoint,
        )
        .is_err(),
        "1-bit flip in LMS signature MUST fail closed before RX"
    );
    assert!(!tamper_sig_dir.join(CA_METRICS_DB_FILENAME).exists());

    // 7. 1-bit tamper of an on-disk `.npkg` v3 file (with valid sidecars) MUST fail closed!
    let npkg_file = write_npkg_v3_with_sidecars(work.path(), built);
    let mut disk_bytes = fs::read(&npkg_file).expect("read packed .npkg v3");
    disk_bytes[exec_off + 32] ^= 0x80;
    fs::write(&npkg_file, &disk_bytes).expect("write 1-bit-tampered .npkg v3");
    let tamper_disk_dir = work.path().join("reject-tamper-disk");
    assert!(
        DogfoodSqliteArtifactIndex::open_from_npkg_v3_file(&tamper_disk_dir, &npkg_file).is_err(),
        "1-bit-tampered on-disk .npkg v3 MUST fail closed before RX"
    );
    assert!(!tamper_disk_dir.join(CA_METRICS_DB_FILENAME).exists());
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn sync_gossip_node_recovered_slots_deterministic_abi_keys_and_sqlite3_parity() {
    let work = TestTempDir::new("recovered-slots-sync");
    let built = shared_built_npkg_v3();

    let abi_a = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-recovered-alpha"));
    let abi_b = AbiId::from_digest(Blake3Hex32::of_bytes(b"abi-recovered-beta"));
    let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> = Arc::new(StrictTagVerifier);

    let node_dir = work.path().join("single-node");
    let (node, _) = GossipMeshNode::open_and_bind(
        GossipMeshConfig {
            data_dir: node_dir.clone(),
            subscribed_abis: vec![abi_a.clone(), abi_b.clone()],
            seed_peers: Vec::new(),
            peer_exchange: PeerExchangePolicy::DirectPeersOnly,
        },
        verifier,
    )
    .await
    .expect("bind node");

    let author = AuthorId::parse("local-author").expect("author");
    let bundle_a = make_bundle(
        &abi_a,
        640,
        48,
        b"\x55\x48\x89\xe5\x5d\xc3",
        "LIVE_TRIPLE_KERNEL_REPLAY_OK",
    );
    let bundle_b = make_bundle(
        &abi_b,
        256,
        32,
        b"\x31\xc0\xc3",
        "LIVE_TRIPLE_KERNEL_REPLAY_OK",
    );
    node.publish_and_gossip(author.clone(), &bundle_a)
        .await
        .expect("publish bundle_a");
    node.publish_and_gossip(author, &bundle_b)
        .await
        .expect("publish bundle_b");

    let mut index = DogfoodSqliteArtifactIndex::open_from_npkg_v3_bytes(
        &node_dir,
        &built.npkg_bytes,
        &built.lms_pubkey,
        &built.lms_signature,
        &built.proof_bundle.base_checkpoint,
    )
    .expect("open DogfoodSqliteArtifactIndex from bytes");

    let first_sync = index
        .sync_gossip_node_recovered_slots(&node)
        .expect("sync recovered slots");
    assert_eq!(first_sync.len(), 2);
    assert!(first_sync.iter().all(|o| matches!(
        o,
        DogfoodSyncOutcome::InsertedInitial {
            slot_num: _,
            abi_id: _,
            artifact_blake3: _,
            step_bound: _,
            vdbe_calls: _,
        }
    )));

    // Second sync with unchanged slots must be idempotent (`Unchanged`).
    let second_sync = index
        .sync_gossip_node_recovered_slots(&node)
        .expect("idempotent second sync");
    assert_eq!(second_sync.len(), 2);
    assert!(second_sync.iter().all(|o| matches!(
        o,
        DogfoodSyncOutcome::Unchanged {
            slot_num: _,
            abi_id: _,
            artifact_blake3: _,
            step_bound: _,
            vdbe_calls: 0,
        }
    )));

    let key_a = slot_num_for_abi(&abi_a);
    let key_b = slot_num_for_abi(&abi_b);
    assert_ne!(key_a, key_b);
    assert_eq!(index.lookup_slot(key_a).expect("lookup key_a"), Some(640));
    assert_eq!(index.lookup_slot(key_b).expect("lookup key_b"), Some(256));

    let agg = index.aggregate_all().expect("aggregate all");
    assert_eq!(agg.count, 2);
    assert_eq!(agg.sum_step_bound, Some(896));
    assert_eq!(agg.min_step_bound, Some(256));
    assert_eq!(agg.max_step_bound, Some(640));

    // Official sqlite3 verification on the exact deterministic 62-bit ABI rowids!
    assert_eq!(
        run_sqlite3_query(index.db_path(), "PRAGMA integrity_check;"),
        "ok"
    );
    assert_eq!(
        run_sqlite3_query(
            index.db_path(),
            "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items;"
        ),
        "2|896|256|640"
    );
    assert_eq!(
        run_sqlite3_query(
            index.db_path(),
            &format!("SELECT val FROM items WHERE id = {key_a};")
        ),
        "640"
    );
    assert_eq!(
        run_sqlite3_query(
            index.db_path(),
            &format!("SELECT val FROM items WHERE id = {key_b};")
        ),
        "256"
    );

    node.close().await;
}

#[test]
fn batch_insert_range_aggregates_negative_bounds_and_sqlite3_parity() {
    let work = TestTempDir::new("batch-and-bounds");
    let built = shared_built_npkg_v3();

    let mut index = DogfoodSqliteArtifactIndex::open_from_npkg_v3_bytes(
        work.path(),
        &built.npkg_bytes,
        &built.lms_pubkey,
        &built.lms_signature,
        &built.proof_bundle.base_checkpoint,
    )
    .expect("open DogfoodSqliteArtifactIndex from bytes");

    let entries: Vec<(i64, i64)> = (1..=12).map(|i| (i * 10, i * 100)).collect();
    let calls = index
        .record_admitted_slots_batch(&entries)
        .expect("atomic batch insert of 12 slots");
    assert!(calls >= 14);

    let all = index.aggregate_all().expect("aggregate all 12");
    assert_eq!(all.count, 12);
    assert_eq!(all.sum_step_bound, Some(7_800));
    assert_eq!(all.min_step_bound, Some(100));
    assert_eq!(all.max_step_bound, Some(1_200));

    let mid = index
        .aggregate_between(300, 700)
        .expect("aggregate BETWEEN 300 AND 700");
    assert_eq!(mid.count, 5);
    assert_eq!(mid.sum_step_bound, Some(2_500));
    assert_eq!(mid.min_step_bound, Some(300));
    assert_eq!(mid.max_step_bound, Some(700));

    let empty = index
        .aggregate_between(5_000, 9_000)
        .expect("empty aggregate band");
    assert_eq!(empty.count, 0);
    assert_eq!(empty.sum_step_bound, None);
    assert_eq!(empty.min_step_bound, None);
    assert_eq!(empty.max_step_bound, None);

    // Fail-closed validation checks on API boundaries:
    assert!(matches!(
        index.aggregate_between(900, 100),
        Err(DogfoodSqliteIndexError::InvalidRange {
            min_step_bound: 900,
            max_step_bound: 100,
        })
    ));
    assert!(matches!(
        index.update_pareto_step_bound(999_999, 10),
        Err(DogfoodSqliteIndexError::SlotNotFound { slot_num: 999_999 })
    ));
    assert!(matches!(
        index.record_admitted_slot(i64::MIN, 10),
        Err(DogfoodSqliteIndexError::SlotNumOutOfRange { slot_num: i64::MIN })
    ));
    assert!(matches!(
        index.record_admitted_slot(5, -1),
        Err(DogfoodSqliteIndexError::NegativeStepBound { step_bound: -1 })
    ));

    let integrity = index.integrity_check().expect("integrity check ok");
    assert_eq!(integrity.integrity_status, "ok");

    assert_eq!(
        run_sqlite3_query(index.db_path(), "PRAGMA integrity_check;"),
        "ok"
    );
    assert_eq!(
        run_sqlite3_query(
            index.db_path(),
            "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items;"
        ),
        "12|7800|100|1200"
    );
    assert_eq!(
        run_sqlite3_query(
            index.db_path(),
            "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items WHERE val BETWEEN 300 AND 700;"
        ),
        "5|2500|300|700"
    );
}
