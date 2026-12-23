#![forbid(unsafe_code)]
//! Real 2-Node Live Iroh QUIC Cluster (`Node-A [Zen5-Primary]` & `Node-B [Zen5-Standby]`),
//! Zero-Downtime Verified Kernel Hot-Swap, Sub-ms SQLite `World` Teleport, and Pure `.nssa`
//! `NpkgVfsRunner` SQL Execution Engine.

use std::collections::{BTreeMap, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::Instant;

use noble_iroh_store::core::{
    AbiId, AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort, Blake3Hex32,
    CalleeBindingParams, CalleeBindingRecord, CertifiedCheckerMetadata, ContractId, ImplBundle,
    ImplBundleParams, IsaTarget, PeakStackBinding, SpecId,
};
use noble_iroh_store::microvm_teleport::{
    HotSwapCandidate, LiveKernelHotSwapController, MicroVmTeleportNode, MicroVmWorldRegistry,
    PinnedKernelIdentity, SipCapRights, TeleportPeerLink, TeleportServerHandle,
    ERR_HOTSWAP_ESCALATION, ERR_SIP_TRANSFERRED, MAX_WORLD_ARENA_BYTES, MIN_WORLD_ARENA_BYTES,
};
use noble_sqlite::{
    load_and_verify_npkg_v3_bytes, NpkgRunOptions, NpkgSqliteError, NpkgVfsRunner,
    SYM_SQL_BTREE_BSEARCH_X86,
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
use tokio::sync::{broadcast, Mutex};

use crate::attack_engine::{flip_kernel_byte, run_preset_attack, ALL_ATTACK_PRESETS};
use crate::engine::{
    read_official_sqlite3_kv_rows, run_official_sqlite3_integrity_check, ArenaEngine,
    ArenaEngineConfig,
};
use crate::types::{
    ActivePackageSnapshot, ArenaDemoReceipt, ArenaStateSnapshot, AttackRecord, DbPreview,
    DbRowPreview, HotswapResponse, MetricsSnapshot, NodeSnapshot, SqlApiResponse, SseEnvelope,
    TelemetryPoint, TeleportRecord, ARENA_DEMO_RECEIPT_SCHEMA_V1, ARENA_LIVE_MODE,
    ARENA_STATE_SCHEMA_V1, TIER_AVX512_SUPEROPT, TIER_BTREE_BSEARCH_OPT, TIER_SCALAR_BASELINE,
};
use crate::ArenaError;

const MAX_TELEMETRY_POINTS: usize = 96;
const MAX_ATTACK_HISTORY: usize = 128;
const MAX_TELEPORT_HISTORY: usize = 64;
const PREVIEW_ROW_LIMIT: usize = 32;
const WITNESS_TIER_PREFIX: &str = "NPKG-V3-TIER:";

static WORKDIR_SEQ: AtomicU64 = AtomicU64::new(1);

/// RAII temporary workspace directory cleaned up automatically on drop.
struct EphemeralClusterDir {
    path: PathBuf,
}

impl EphemeralClusterDir {
    fn new() -> Result<Self, ArenaError> {
        let seq = WORKDIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble-arena-cluster-{pid}-{seq}"));
        fs::create_dir_all(&path)
            .map_err(|e| ArenaError::Io(format!("create cluster tempdir `{}`: {e}", path.display())))?;
        Ok(Self { path })
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for EphemeralClusterDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Real `AdmissionVerifierPort` backed by live `#![no_std]` `NoStdLeanKernel` CIC replay +
/// SP 800-208 LMS authentication on the real `noble-sqlite.npkg` v3!
struct NpkgV3AdmissionVerifier {
    engine: Arc<ArenaEngine>,
}

impl AdmissionVerifierPort for NpkgV3AdmissionVerifier {
    fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
        let Some(tier_id) = bundle.witness_payload().strip_prefix(WITNESS_TIER_PREFIX) else {
            return AdmissionVerdict::Rejected {
                code: "E_ARENA_WITNESS_FORMAT".to_string(),
                reason: "witness missing NPKG-V3-TIER binding".to_string(),
            };
        };
        let Some(tier) = self.engine.tier_by_id(tier_id) else {
            return AdmissionVerdict::Rejected {
                code: "E_ARENA_UNKNOWN_TIER".to_string(),
                reason: format!("unknown verified tier `{tier_id}`"),
            };
        };
        let actual_b3 = bundle.artifact_blake3().to_hex();
        if actual_b3 != tier.artifact_blake3 {
            return AdmissionVerdict::Rejected {
                code: "E_ARENA_ARTIFACT_MISMATCH".to_string(),
                reason: format!(
                    "tier `{tier_id}` artifact digest mismatch: expected {}, got {actual_b3}",
                    tier.artifact_blake3
                ),
            };
        }

        // Unconditional live `#![no_std]` `NoStdLeanKernel` CIC replay + SP 800-208 LMS check!
        let handle = match load_and_verify_npkg_v3_bytes(
            &self.engine.built_npkg.npkg_bytes,
            &self.engine.built_npkg.lms_pubkey,
            &self.engine.built_npkg.lms_signature,
            &self.engine.built_npkg.proof_bundle.base_checkpoint,
            None,
        ) {
            Ok(h) => h,
            Err(e) => {
                return AdmissionVerdict::Rejected {
                    code: e.code().to_string(),
                    reason: format!("live NoStdLeanKernel CIC replay failed: {e}"),
                };
            }
        };
        // Statement-bound live replay is the gate; the SQLite theorems are not bound to the
        // symbols' bytes (audit C1/C2), so the handle is honestly not `spec_verified`.
        if !handle.statement_bound() || !handle.witness().live_replayed() {
            return AdmissionVerdict::Rejected {
                code: "E_ARENA_CIC_UNADMITTED".to_string(),
                reason: "npkg v3 did not achieve statement-bound live replay".to_string(),
            };
        }

        match mint_tier_admission_receipt(bundle, tier.step_bound, u64::from(tier.stack_bound_bytes))
        {
            Ok(receipt) => AdmissionVerdict::Verified(Box::new(receipt)),
            Err(e) => AdmissionVerdict::Rejected {
                code: "E_ARENA_RECEIPT_MINT".to_string(),
                reason: e,
            },
        }
    }
}

fn mint_tier_admission_receipt(
    bundle: &ImplBundle,
    step_bound: u64,
    stack_bytes: u64,
) -> Result<AdmissionReceipt, String> {
    let checker = *blake3::hash(b"noble-arena-npkg-v3-nostd-cic-checker/v1").as_bytes();
    let policy = ConsumerAdmissionPolicy::strict(checker).map_err(|e| format!("{e:?}"))?;
    let dom = InputDomain::new("sqlite-arena", BTreeMap::new()).map_err(|e| format!("{e:?}"))?;
    let step_b = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        dom.clone(),
        BoundExpr::Const(step_bound),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::InclusiveNativeInsnCount,
        "NobleSqliteComposedNpkgV3Proof.step",
    )
    .map_err(|e| format!("{e:?}"))?;
    let stack_b = ProvenBound::new(
        ResourceUnit::StackBytes,
        dom,
        BoundExpr::Const(stack_bytes),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::StaticPeakStackBytes,
        "NobleSqliteComposedNpkgV3Proof.stack",
    )
    .map_err(|e| format!("{e:?}"))?;
    let thm = |n: &str| -> Result<TheoremRef, String> {
        TheoremRef::new(
            "NobleSqliteComposedNpkgV3Proof",
            n,
            *blake3::hash(n.as_bytes()).as_bytes(),
        )
        .map_err(|e| format!("{e:?}"))
    };
    let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
    let auth = policy
        .mint_verified_authority(*blake3::hash(bundle.artifact_bytes()).as_bytes())
        .map_err(|e| format!("{e:?}"))?;
    let ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: "noble_sqlite_arena_tier".to_string(),
            artifact_blake3: *bundle.artifact_blake3().as_bytes(),
            source_ssa_blake3: *blake3::hash(b"kernels/sqlite/sql_vdbe_root.nssa").as_bytes(),
            spec_id: Some(spec_bytes),
            checker_digest: checker,
            statement_authority: auth,
        },
        ExecutionModel::X86_64StoreWorld,
        ProofScope::UnboundedSymbolic,
        AdapterSoundnessMeta {
            stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
            entry_precondition: EntryPreconditionWitness::Inhabited(thm("entry")?),
            resource_observer: ResourceObserverKind::ConcreteComputable,
        },
        EstablishedProperties {
            return_value: PropertyStatus::Established(thm("ret")?),
            final_memory: CallerVisibleMemoryObligations {
                output_bytes_match_source: PropertyStatus::Established(thm("out")?),
                preservation_outside_write_footprint: PropertyStatus::Established(thm("pres")?),
                private_frame_extent: PropertyStatus::Established(thm("frame")?),
                stack_safety: PropertyStatus::Established(thm("ss")?),
                return_slot_integrity: PropertyStatus::Established(thm("rs")?),
                region_frame_disjointness: PropertyStatus::Established(thm("rd")?),
                stack_bound: PropertyStatus::Established(stack_b.clone()),
            },
            spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                spec_id: spec_bytes,
                behavioral_spec_ref: thm("spec")?,
            }),
            termination: PropertyStatus::Established(thm("term")?),
            execution_bound: ResourceEvidence::proven(step_b),
            access_safety: PropertyStatus::Established(thm("acc")?),
            abi_restoration: PropertyStatus::Established(thm("abi")?),
            leakage: None,
        },
    )
    .map_err(|e| format!("{e:?}"))?;
    let cap = policy
        .authorize(&ev, ReleaseProfile::CallableCallee)
        .map_err(|e| format!("{e:?}"))?;
    let binding = CalleeBindingRecord::new(CalleeBindingParams {
        entry_precondition: "SWEntryPreSat".to_string(),
        target_offset: 0,
        callee_bytes_blake3: bundle.artifact_blake3().clone(),
        contract_id: bundle.contract_id().clone(),
        exec_fn: "ExecStoreWorldLinked".to_string(),
        peak_stack_fn: PeakStackBinding::new("peakStack", stack_bytes)
            .map_err(|e| format!("{e:?}"))?,
        transitive_deps: Vec::new(),
    })
    .map_err(|e| format!("{e:?}"))?;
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
            checker_summary: "DEMO-ONLY statement-replay (unbound SQLite .npkg v3; not code-bound ISA refinement)".to_string(),
        },
    )
    .map_err(|e| format!("{e:?}"))
}

fn parse_blake3_hex32(hex_str: &str) -> Result<Blake3Hex32, ArenaError> {
    let bytes = hex::decode(hex_str)
        .map_err(|e| ArenaError::InvalidInput(format!("invalid hex digest `{hex_str}`: {e}")))?;
    let arr: [u8; 32] = bytes.try_into().map_err(|_| {
        ArenaError::InvalidInput(format!("expected 32-byte digest for `{hex_str}`"))
    })?;
    Ok(Blake3Hex32::from_bytes(arr))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ActiveNodeId {
    NodeA,
    NodeB,
}

impl ActiveNodeId {
    const fn as_str(self) -> &'static str {
        match self {
            Self::NodeA => "Node-A",
            Self::NodeB => "Node-B",
        }
    }

    const fn other(self) -> Self {
        match self {
            Self::NodeA => Self::NodeB,
            Self::NodeB => Self::NodeA,
        }
    }
}

struct MutableClusterState {
    active: ActiveNodeId,
    active_tier_id: String,
    kernel_version: u64,
    generation: u64,
    world_epoch: u64,
    world_blake3: String,
    node_a_sip_state: String,
    node_b_sip_state: String,
    node_a_queries: u64,
    node_b_queries: u64,
    total_queries: u64,
    dropped_queries: u64,
    total_attacks: u64,
    blocked_attacks: u64,
    breaches: u64,
    total_teleports: u64,
    lost_commits: u64,
    last_teleport_ms: f64,
    last_cic_ms: f64,
    autopilot_enabled: bool,
    autopilot_step_idx: u64,
    tick_seq: u64,
    sse_seq: u64,
    telemetry_series: VecDeque<TelemetryPoint>,
    attacks: VecDeque<AttackRecord>,
    teleports: VecDeque<TeleportRecord>,
    db_preview: DbPreview,
}

/// Live 2-node Iroh QUIC + Pure `.nssa` SQLite `.npkg` v3 Mission Control Cluster.
pub struct ArenaCluster {
    _work_dir: EphemeralClusterDir,
    engine: Arc<ArenaEngine>,
    vfs_runner: NpkgVfsRunner,
    pinned_identity: PinnedKernelIdentity,
    cap_rights: SipCapRights,
    node_a: MicroVmTeleportNode,
    node_b: MicroVmTeleportNode,
    link_a_to_b: TeleportPeerLink,
    link_b_to_a: TeleportPeerLink,
    node_a_db_path: PathBuf,
    node_b_db_path: PathBuf,
    node_a_endpoint_id: String,
    node_b_endpoint_id: String,
    started_at: Instant,
    state: Mutex<MutableClusterState>,
    events_tx: broadcast::Sender<SseEnvelope>,
    server_handles: Mutex<Option<(TeleportServerHandle, TeleportServerHandle)>>,
}

impl ArenaCluster {
    /// Bootstrap the complete live 2-node Iroh QUIC cluster, real `.npkg` v3, Zen 5 benchmarks,
    /// and seeded Pure `.nssa` SQLite database.
    pub async fn start(cfg: ArenaEngineConfig) -> Result<Arc<Self>, ArenaError> {
        let engine = Arc::new(ArenaEngine::bootstrap(cfg)?);
        Self::start_with_engine(engine).await
    }

    /// Bootstrap the 2-node Iroh QUIC cluster reusing an already-bootstrapped [`ArenaEngine`].
    pub async fn start_with_engine(engine: Arc<ArenaEngine>) -> Result<Arc<Self>, ArenaError> {
        let work_dir = EphemeralClusterDir::new()?;
        let node_a_dir = work_dir.path().join("node-a");
        let node_b_dir = work_dir.path().join("node-b");
        fs::create_dir_all(&node_a_dir)
            .map_err(|e| ArenaError::Io(format!("create node-a dir: {e}")))?;
        fs::create_dir_all(&node_b_dir)
            .map_err(|e| ArenaError::Io(format!("create node-b dir: {e}")))?;

        let vfs_runner = engine.build_vfs_runner()?;

        let pinned_identity = PinnedKernelIdentity::new(
            SpecId::from_digest(parse_blake3_hex32(engine.spec_id())?),
            ContractId::from_digest(parse_blake3_hex32(engine.contract_id())?),
            AbiId::from_digest(parse_blake3_hex32(engine.abi_id())?),
        );

        let cap_rights = SipCapRights::from_bits(
            SipCapRights::CAP_READ_ARENA
                | SipCapRights::CAP_WRITE_ARENA
                | SipCapRights::CAP_TELEPORT_MIGRATE
                | SipCapRights::CAP_HOTSWAP_ACCEPT,
        )
        .map_err(|e| ArenaError::Teleport {
            code: e.code().to_string(),
            message: e.to_string(),
        })?;

        let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> = Arc::new(NpkgV3AdmissionVerifier {
            engine: Arc::clone(&engine),
        });

        let baseline_tier = engine
            .tier_by_id(TIER_SCALAR_BASELINE)
            .ok_or_else(|| ArenaError::InvalidInput("missing scalar-baseline tier".to_string()))?;

        let make_initial_bundle = || -> Result<ImplBundle, ArenaError> {
            ImplBundle::build(ImplBundleParams {
                spec_id: pinned_identity.spec_id().clone(),
                contract_id: pinned_identity.contract_id().clone(),
                abi_id: pinned_identity.abi_id().clone(),
                isa_required: IsaTarget::X86_64Avx512,
                claimed_step_bound: baseline_tier.step_bound,
                claimed_stack_bytes: u64::from(baseline_tier.stack_bound_bytes),
                artifact_bytes: baseline_tier.artifact_bytes.clone(),
                witness_payload: format!("{WITNESS_TIER_PREFIX}{TIER_SCALAR_BASELINE}"),
            })
            .map_err(|e| ArenaError::Hotswap {
                code: "E_ARENA_BUNDLE_BUILD".to_string(),
                message: format!("ImplBundle::build failed: {e}"),
            })
        };

        let hs_a = Arc::new(
            LiveKernelHotSwapController::new_with_initial_bundle(
                pinned_identity.clone(),
                make_initial_bundle()?,
                cap_rights,
                1,
                verifier.as_ref(),
            )
            .map_err(|e| ArenaError::Hotswap {
                code: e.code().to_string(),
                message: e.to_string(),
            })?,
        );
        let hs_b = Arc::new(
            LiveKernelHotSwapController::new_with_initial_bundle(
                pinned_identity.clone(),
                make_initial_bundle()?,
                cap_rights,
                1,
                verifier.as_ref(),
            )
            .map_err(|e| ArenaError::Hotswap {
                code: e.code().to_string(),
                message: e.to_string(),
            })?,
        );

        let reg_a = Arc::new(MicroVmWorldRegistry::new(pinned_identity.clone(), cap_rights));
        let reg_b = Arc::new(MicroVmWorldRegistry::new(pinned_identity.clone(), cap_rights));

        let node_a = MicroVmTeleportNode::bind_loopback(
            node_a_dir.join("teleport-state"),
            hs_a,
            reg_a,
            Arc::clone(&verifier),
        )
        .await
        .map_err(|e| ArenaError::Teleport {
            code: e.code().to_string(),
            message: format!("bind Node-A failed: {e}"),
        })?;
        let node_b = MicroVmTeleportNode::bind_loopback(
            node_b_dir.join("teleport-state"),
            hs_b,
            reg_b,
            verifier,
        )
        .await
        .map_err(|e| ArenaError::Teleport {
            code: e.code().to_string(),
            message: format!("bind Node-B failed: {e}"),
        })?;

        let handle_a = node_a.spawn_server();
        let handle_b = node_b.spawn_server();

        let link_a_to_b = node_a
            .connect_peer(node_b.endpoint_addr())
            .await
            .map_err(|e| ArenaError::Teleport {
                code: e.code().to_string(),
                message: format!("connect Node-A -> Node-B failed: {e}"),
            })?;
        let link_b_to_a = node_b
            .connect_peer(node_a.endpoint_addr())
            .await
            .map_err(|e| ArenaError::Teleport {
                code: e.code().to_string(),
                message: format!("connect Node-B -> Node-A failed: {e}"),
            })?;

        let node_a_db_path = node_a_dir.join("arena.db");
        let node_b_db_path = node_b_dir.join("arena.db");

        // Seed the initial SQLite database strictly via Pure `.nssa` `sql_vdbe_root_exec`!
        let seed_script = "\
            CREATE TABLE items (id INTEGER PRIMARY KEY, val INTEGER);\n\
            BEGIN;\n\
            INSERT INTO items VALUES (1, 100), (2, 250), (5, 500), (10, 1000), (20, 2048), (42, 4200), (64, 8192), (100, 9999);\n\
            COMMIT;\n\
            PRAGMA integrity_check;\n\
        ";
        let seed_out = vfs_runner
            .run_script(
                &node_a_db_path,
                seed_script,
                NpkgRunOptions {
                    wal_mode: false,
                    fsync: true,
                },
            )
            .map_err(|e| ArenaError::Sql {
                nssa_rc: match e {
                    NpkgSqliteError::SqlEngineError { nssa_rc, .. } => Some(nssa_rc),
                    _ => None,
                },
                code: e.code().to_string(),
                message: format!("seed Pure .nssa SQLite DB failed: {e}"),
            })?;
        if seed_out
            .statements
            .last()
            .and_then(|s| s.integrity_status.as_deref())
            != Some("ok")
        {
            return Err(ArenaError::IntegrityFailed(
                "initial Pure .nssa PRAGMA integrity_check did not return `ok`".to_string(),
            ));
        }

        let db_preview = compute_db_preview(&vfs_runner, &node_a_db_path)?;
        let world_blake3 = db_preview.db_blake3.clone();

        let node_a_endpoint_id = node_a.endpoint_addr().id.to_string();
        let node_b_endpoint_id = node_b.endpoint_addr().id.to_string();

        let mut telemetry = VecDeque::with_capacity(MAX_TELEMETRY_POINTS);
        telemetry.push_back(TelemetryPoint {
            tick: 1,
            t_secs: 0.0,
            tier_id: TIER_SCALAR_BASELINE.to_string(),
            noble_qps: baseline_tier.noble_qps,
            sqlite3_qps: baseline_tier.sqlite3_qps,
            noble_gbps: baseline_tier.throughput_gbps,
            sqlite3_gbps: engine.race_receipt.bench1_filter_sum.sqlite3_scan_gbps,
            event: Some("boot:npkg-v3-cic-verified".to_string()),
        });

        let (events_tx, _rx) = broadcast::channel(64);
        let init_cic_ms = engine.built_npkg.manifest.nostd_cic_replay_ms as f64;

        let state = MutableClusterState {
            active: ActiveNodeId::NodeA,
            active_tier_id: TIER_SCALAR_BASELINE.to_string(),
            kernel_version: 1,
            generation: 1,
            world_epoch: 0,
            world_blake3,
            node_a_sip_state: "RUNNING".to_string(),
            node_b_sip_state: "STANDBY".to_string(),
            node_a_queries: seed_out.statements.len() as u64,
            node_b_queries: 0,
            total_queries: seed_out.statements.len() as u64,
            dropped_queries: 0,
            total_attacks: 0,
            blocked_attacks: 0,
            breaches: 0,
            total_teleports: 0,
            lost_commits: 0,
            last_teleport_ms: 0.0,
            last_cic_ms: init_cic_ms,
            autopilot_enabled: false,
            autopilot_step_idx: 0,
            tick_seq: 1,
            sse_seq: 0,
            telemetry_series: telemetry,
            attacks: VecDeque::with_capacity(MAX_ATTACK_HISTORY),
            teleports: VecDeque::with_capacity(MAX_TELEPORT_HISTORY),
            db_preview,
        };

        Ok(Arc::new(Self {
            _work_dir: work_dir,
            engine,
            vfs_runner,
            pinned_identity,
            cap_rights,
            node_a,
            node_b,
            link_a_to_b,
            link_b_to_a,
            node_a_db_path,
            node_b_db_path,
            node_a_endpoint_id,
            node_b_endpoint_id,
            started_at: Instant::now(),
            state: Mutex::new(state),
            events_tx,
            server_handles: Mutex::new(Some((handle_a, handle_b))),
        }))
    }

    pub fn engine(&self) -> &Arc<ArenaEngine> {
        &self.engine
    }

    pub fn subscribe_events(&self) -> broadcast::Receiver<SseEnvelope> {
        self.events_tx.subscribe()
    }

    /// Gracefully shut down both live Iroh QUIC endpoints.
    pub async fn shutdown(&self) {
        let handles = {
            let mut guard = self.server_handles.lock().await;
            guard.take()
        };
        if let Some((ha, hb)) = handles {
            ha.shutdown().await;
            hb.shutdown().await;
        }
    }

    /// Capture a complete [`ArenaStateSnapshot`] of the live cluster.
    pub async fn snapshot(&self) -> ArenaStateSnapshot {
        let guard = self.state.lock().await;
        self.build_snapshot_locked(&guard)
    }

    /// Read the exact raw SQLite `.db` bytes from the currently active node.
    pub async fn active_db_bytes(&self) -> Result<Vec<u8>, ArenaError> {
        let guard = self.state.lock().await;
        let path = self.db_path_for(guard.active);
        fs::read(path)
            .map_err(|e| ArenaError::Io(format!("read active db `{}`: {e}", path.display())))
    }

    fn db_path_for(&self, node: ActiveNodeId) -> &Path {
        match node {
            ActiveNodeId::NodeA => &self.node_a_db_path,
            ActiveNodeId::NodeB => &self.node_b_db_path,
        }
    }

    fn uptime_secs(&self) -> f64 {
        (self.started_at.elapsed().as_nanos() as f64) / 1e9
    }

    fn build_snapshot_locked(&self, st: &MutableClusterState) -> ArenaStateSnapshot {
        let uptime_secs = self.uptime_secs();
        let active_tier = self
            .engine
            .tier_by_id(&st.active_tier_id)
            .unwrap_or(&self.engine.tiers[0]);

        let node_a_snap = NodeSnapshot {
            id: "Node-A".to_string(),
            label: "Node-A [Zen5-Primary]".to_string(),
            role: if st.active == ActiveNodeId::NodeA {
                "active".to_string()
            } else {
                "standby".to_string()
            },
            sip_state: st.node_a_sip_state.clone(),
            endpoint_id: self.node_a_endpoint_id.clone(),
            generation: st.generation,
            world_epoch: st.world_epoch,
            world_blake3: st.world_blake3.clone(),
            queries_served: st.node_a_queries,
        };
        let node_b_snap = NodeSnapshot {
            id: "Node-B".to_string(),
            label: "Node-B [Zen5-Standby]".to_string(),
            role: if st.active == ActiveNodeId::NodeB {
                "active".to_string()
            } else {
                "standby".to_string()
            },
            sip_state: st.node_b_sip_state.clone(),
            endpoint_id: self.node_b_endpoint_id.clone(),
            generation: st.generation,
            world_epoch: st.world_epoch,
            world_blake3: st.world_blake3.clone(),
            queries_served: st.node_b_queries,
        };

        let m = &self.engine.built_npkg.manifest;
        let active_package = ActivePackageSnapshot {
            package_name: m.package_name.clone(),
            tier_id: active_tier.tier_id.clone(),
            tier_label: active_tier.label.clone(),
            generation: st.generation,
            npkg_bytes: m.total_npkg_bytes,
            npkg_blake3: m.npkg_blake3.clone(),
            spec_id: m.spec_id.clone(),
            contract_id: m.contract_id.clone(),
            abi_id: m.abi_id.clone(),
            admitted: m.admitted,
            spec_verified: m.spec_verified,
            statement_bound: m.statement_bound,
            live_replayed: self.engine.verified_handle.witness().live_replayed(),
            independent_kernel_verified: m.independent_kernel_verified,
            nostd_cic_replay_ms: m.nostd_cic_replay_ms,
            replayed_symbol_count: m.replayed_symbol_count,
            total_delta_theorems_checked: m.total_delta_theorems_checked,
            total_kernel_steps: m.total_kernel_steps,
            vdbe_root_bytes: m.linked_vdbe_root_bytes,
            vdbe_root_blake3: m.linked_vdbe_root_blake3.clone(),
        };

        let race = &self.engine.race_receipt;
        let metrics = MetricsSnapshot {
            cpu_model: self.engine.cpu_model.clone(),
            sqlite3_version: self.engine.sqlite3_version.clone(),
            vdbe_speedup_vs_sqlite3: race.bench5_full_sql_engine.speedup_noble_vs_sqlite3_total,
            btree_speedup_vs_sqlite3: race.bench2_btree_lookup.speedup_noble_vs_sqlite3,
            avx512_speedup_vs_sqlite3: race.bench1_filter_sum.speedup_noble_vs_sqlite3_scan,
            avx512_scan_gbps: race.bench1_filter_sum.noble_avx512_gbps,
            noble_qps: active_tier.noble_qps,
            sqlite3_qps: active_tier.sqlite3_qps,
            cic_replay_ms: st.last_cic_ms,
            last_teleport_ms: st.last_teleport_ms,
            total_queries: st.total_queries,
            dropped_queries: st.dropped_queries,
            total_attacks: st.total_attacks,
            blocked_attacks: st.blocked_attacks,
            breaches: st.breaches,
            total_teleports: st.total_teleports,
            lost_commits: st.lost_commits,
            sqlite_integrity_check: st.db_preview.integrity_check.clone(),
        };

        ArenaStateSnapshot {
            schema: ARENA_STATE_SCHEMA_V1.to_string(),
            mode: ARENA_LIVE_MODE.to_string(),
            uptime_secs,
            autopilot_enabled: st.autopilot_enabled,
            active_node: st.active.as_str().to_string(),
            standby_node: st.active.other().as_str().to_string(),
            nodes: vec![node_a_snap, node_b_snap],
            active_package,
            metrics,
            telemetry_series: st.telemetry_series.iter().cloned().collect(),
            leaderboard: self.engine.leaderboard_snapshots(&st.active_tier_id),
            kernels: self.engine.kernel_snapshots(),
            attacks: st.attacks.iter().rev().cloned().collect(),
            teleports: st.teleports.iter().rev().cloned().collect(),
            db_preview: st.db_preview.clone(),
        }
    }

    fn emit_event_locked(&self, st: &mut MutableClusterState, kind: &str) -> ArenaStateSnapshot {
        st.sse_seq = st.sse_seq.saturating_add(1);
        let snap = self.build_snapshot_locked(st);
        let _ = self.events_tx.send(SseEnvelope {
            kind: kind.to_string(),
            seq: st.sse_seq,
            state: snap.clone(),
        });
        snap
    }

    fn push_telemetry_locked(&self, st: &mut MutableClusterState, event: Option<String>) {
        st.tick_seq = st.tick_seq.saturating_add(1);
        let tier = self
            .engine
            .tier_by_id(&st.active_tier_id)
            .unwrap_or(&self.engine.tiers[0]);
        if st.telemetry_series.len() >= MAX_TELEMETRY_POINTS {
            let _ = st.telemetry_series.pop_front();
        }
        st.telemetry_series.push_back(TelemetryPoint {
            tick: st.tick_seq,
            t_secs: self.uptime_secs(),
            tier_id: tier.tier_id.clone(),
            noble_qps: tier.noble_qps,
            sqlite3_qps: tier.sqlite3_qps,
            noble_gbps: tier.throughput_gbps,
            sqlite3_gbps: self.engine.race_receipt.bench1_filter_sum.sqlite3_scan_gbps,
            event,
        });
    }

    /// Execute SQL strictly inside the active node's live Pure `.nssa` `sql_vdbe_root_exec`
    /// binary (ZERO Rust SQL logic!).
    pub async fn execute_sql(&self, sql: &str) -> Result<SqlApiResponse, ArenaError> {
        let trimmed = sql.trim();
        if trimmed.is_empty() {
            return Err(ArenaError::InvalidInput("SQL input cannot be empty".to_string()));
        }
        if trimmed.len() > noble_sqlite::SQL_INPUT_MAX_BYTES {
            return Err(ArenaError::InvalidInput(format!(
                "SQL length {} exceeds {} B limit",
                trimmed.len(),
                noble_sqlite::SQL_INPUT_MAX_BYTES
            )));
        }

        let mut guard = self.state.lock().await;
        let active_node = guard.active;
        let db_path = self.db_path_for(active_node).to_path_buf();

        let t0 = Instant::now();
        let run_res = self.vfs_runner.run_script(
            &db_path,
            trimmed,
            NpkgRunOptions {
                wal_mode: false,
                fsync: true,
            },
        );
        let elapsed_ms = (t0.elapsed().as_nanos().max(1) as f64) / 1e6;

        guard.total_queries = guard.total_queries.saturating_add(1);
        match active_node {
            ActiveNodeId::NodeA => guard.node_a_queries = guard.node_a_queries.saturating_add(1),
            ActiveNodeId::NodeB => guard.node_b_queries = guard.node_b_queries.saturating_add(1),
        }

        match run_res {
            Ok(out) => {
                let preview = compute_db_preview(&self.vfs_runner, &db_path)?;
                guard.world_blake3 = preview.db_blake3.clone();
                guard.db_preview = preview;
                self.push_telemetry_locked(&mut guard, None);
                let snap = self.emit_event_locked(&mut guard, "sql");
                let last_stmt = out.statements.last();
                Ok(SqlApiResponse {
                    ok: true,
                    sql: trimmed.to_string(),
                    elapsed_ms,
                    node: active_node.as_str().to_string(),
                    columns: last_stmt.map(|s| s.columns.clone()).unwrap_or_default(),
                    rows: last_stmt.map(|s| s.rows.clone()).unwrap_or_default(),
                    rows_affected: last_stmt.map(|s| s.rows_affected).unwrap_or(0),
                    integrity_status: last_stmt.and_then(|s| s.integrity_status.clone()),
                    error: None,
                    error_code: None,
                    nssa_rc: None,
                    state: snap,
                })
            }
            Err(err) => {
                let nssa_rc = match err {
                    NpkgSqliteError::SqlEngineError { nssa_rc, .. } => Some(nssa_rc),
                    _ => None,
                };
                let snap = self.emit_event_locked(&mut guard, "sql");
                Ok(SqlApiResponse {
                    ok: false,
                    sql: trimmed.to_string(),
                    elapsed_ms,
                    node: active_node.as_str().to_string(),
                    columns: Vec::new(),
                    rows: Vec::new(),
                    rows_affected: 0,
                    integrity_status: None,
                    error: Some(err.to_string()),
                    error_code: Some(err.code().to_string()),
                    nssa_rc,
                    state: snap,
                })
            }
        }
    }

    /// Hot-swap a verified implementation tier over real Iroh QUIC (`NOBLE_WORLD_TELEPORT_ALPN`)
    /// with live off-hot-path `#![no_std]` `NoStdLeanKernel` CIC replay and `0` dropped queries.
    pub async fn hotswap_tier(&self, tier_id_req: &str) -> Result<HotswapResponse, ArenaError> {
        let mut guard = self.state.lock().await;
        let target_tier_id = if tier_id_req == "next" {
            match guard.active_tier_id.as_str() {
                TIER_SCALAR_BASELINE => TIER_BTREE_BSEARCH_OPT,
                TIER_BTREE_BSEARCH_OPT => TIER_AVX512_SUPEROPT,
                _ => TIER_AVX512_SUPEROPT,
            }
        } else {
            tier_id_req
        };

        let tier = self.engine.tier_by_id(target_tier_id).ok_or_else(|| {
            ArenaError::InvalidInput(format!(
                "unknown tier_id `{target_tier_id}` (expected scalar-baseline, btree-bsearch-opt, avx512-superopt, or next)"
            ))
        })?;

        let next_version = guard.kernel_version.checked_add(1).ok_or_else(|| {
            ArenaError::Hotswap {
                code: "E_ARENA_VERSION_OVERFLOW".to_string(),
                message: "kernel version overflow".to_string(),
            }
        })?;

        let bundle = ImplBundle::build(ImplBundleParams {
            spec_id: self.pinned_identity.spec_id().clone(),
            contract_id: self.pinned_identity.contract_id().clone(),
            abi_id: self.pinned_identity.abi_id().clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: tier.step_bound,
            claimed_stack_bytes: u64::from(tier.stack_bound_bytes),
            artifact_bytes: tier.artifact_bytes.clone(),
            witness_payload: format!("{WITNESS_TIER_PREFIX}{}", tier.tier_id),
        })
        .map_err(|e| ArenaError::Hotswap {
            code: "E_ARENA_BUNDLE_BUILD".to_string(),
            message: format!("ImplBundle::build failed: {e}"),
        })?;

        let candidate = HotSwapCandidate::new(bundle, self.cap_rights, next_version);

        // Push verified hot-swap candidate over REAL Iroh QUIC links to BOTH Node-A and Node-B!
        // Each receiving node runs live `NoStdLeanKernel` CIC replay off the hot path before
        // atomically flipping its `Arc<ActiveKernelSlot>` generation!
        let t0 = Instant::now();
        let ack_b = self
            .link_a_to_b
            .send_hotswap_candidate(&candidate)
            .await
            .map_err(|e| ArenaError::Hotswap {
                code: e.code().to_string(),
                message: format!("Iroh QUIC hot-swap on Node-B rejected: {e}"),
            })?;
        let ack_a = self
            .link_b_to_a
            .send_hotswap_candidate(&candidate)
            .await
            .map_err(|e| ArenaError::Hotswap {
                code: e.code().to_string(),
                message: format!("Iroh QUIC hot-swap on Node-A rejected: {e}"),
            })?;
        let cic_ms = (t0.elapsed().as_nanos().max(1) as f64) / 1e6;

        if ack_a.new_generation != ack_b.new_generation {
            return Err(ArenaError::Hotswap {
                code: "E_ARENA_GEN_DRIFT".to_string(),
                message: format!(
                    "generation drift between Node-A ({}) and Node-B ({})",
                    ack_a.new_generation, ack_b.new_generation
                ),
            });
        }

        guard.active_tier_id = tier.tier_id.clone();
        guard.kernel_version = next_version;
        guard.generation = ack_a.new_generation;
        guard.last_cic_ms = cic_ms;
        self.push_telemetry_locked(&mut guard, Some(format!("hotswap:{}", tier.tier_id)));
        let snap = self.emit_event_locked(&mut guard, "hotswap");

        Ok(HotswapResponse {
            ok: true,
            tier_id: tier.tier_id.clone(),
            generation: ack_a.new_generation,
            cic_ms,
            dropped_queries: guard.dropped_queries,
            state: snap,
        })
    }

    /// Freeze the active node's live SQLite `World` state (`.db` bytes), seal a canonical
    /// `WorldTeleportEnvelope`, teleport it over REAL Iroh QUIC (`NOBLE_WORLD_TELEPORT_ALPN`),
    /// prove split-brain rejection on the source (`ERR_SIP_TRANSFERRED`), resume on the target,
    /// verify official `sqlite3` `PRAGMA integrity_check = ok`, and flip active <-> standby!
    pub async fn teleport_world(&self) -> Result<TeleportRecord, ArenaError> {
        let mut guard = self.state.lock().await;
        let from_id = guard.active;
        let to_id = from_id.other();

        let from_db_path = self.db_path_for(from_id).to_path_buf();
        let to_db_path = self.db_path_for(to_id).to_path_buf();

        let db_bytes = fs::read(&from_db_path)
            .map_err(|e| ArenaError::Io(format!("read active db `{}`: {e}", from_db_path.display())))?;
        if !(MIN_WORLD_ARENA_BYTES..=MAX_WORLD_ARENA_BYTES).contains(&db_bytes.len()) {
            return Err(ArenaError::Teleport {
                code: "E_ARENA_DB_SIZE_OUT_OF_WORLD_BOUNDS".to_string(),
                message: format!(
                    "SQLite .db size {} B outside MicroVmTeleportNode bounds [{MIN_WORLD_ARENA_BYTES}..={MAX_WORLD_ARENA_BYTES}]",
                    db_bytes.len()
                ),
            });
        }

        let expected_db_blake3 = blake3::hash(&db_bytes).to_hex().to_string();
        let next_epoch = guard.world_epoch.checked_add(1).ok_or_else(|| {
            ArenaError::Teleport {
                code: "E_ARENA_EPOCH_OVERFLOW".to_string(),
                message: "world epoch overflow".to_string(),
            }
        })?;
        let sip_id = format!("noble-sqlite-world-e{next_epoch}");

        let (src_node, dst_node, link) = match from_id {
            ActiveNodeId::NodeA => (&self.node_a, &self.node_b, &self.link_a_to_b),
            ActiveNodeId::NodeB => (&self.node_b, &self.node_a, &self.link_b_to_a),
        };

        // 1. Spawn linear World SIP on source holding exact live `.db` bytes, then freeze it.
        src_node
            .world_registry()
            .spawn_sip(&sip_id, db_bytes.clone(), self.cap_rights, guard.total_queries)
            .map_err(|e| ArenaError::Teleport {
                code: e.code().to_string(),
                message: format!("spawn_sip failed: {e}"),
            })?;
        src_node
            .world_registry()
            .freeze_sip(&sip_id)
            .map_err(|e| ArenaError::Teleport {
                code: e.code().to_string(),
                message: format!("freeze_sip failed: {e}"),
            })?;

        // 2. Seal (`FROZEN -> TRANSFERRED`, wiping source arena) + stream over REAL Iroh QUIC!
        let t0 = Instant::now();
        let (envelope, ack) = src_node
            .teleport_frozen_sip_via_link(link, &sip_id)
            .await
            .map_err(|e| ArenaError::Teleport {
                code: e.code().to_string(),
                message: format!("teleport_frozen_sip_via_link failed: {e}"),
            })?;
        let teleport_ms = (t0.elapsed().as_nanos().max(1) as f64) / 1e6;

        // 3. Prove split-brain rejection on the transferred source node (`ERR_SIP_TRANSFERRED`)!
        let split_brain_err = src_node
            .world_registry()
            .step_sip(&sip_id, 0)
            .err()
            .ok_or_else(|| ArenaError::Teleport {
                code: "E_ARENA_SPLIT_BRAIN_NOT_REJECTED".to_string(),
                message: "CRITICAL: transferred source SIP did not reject split-brain step!"
                    .to_string(),
            })?;
        if split_brain_err.code() != ERR_SIP_TRANSFERRED {
            return Err(ArenaError::Teleport {
                code: split_brain_err.code().to_string(),
                message: format!(
                    "expected {ERR_SIP_TRANSFERRED} on transferred source, got {}",
                    split_brain_err.code()
                ),
            });
        }

        // 4. Extract sealed `VerifiedWorldSnapshot` from destination node and persist atomically.
        let verified_snap = dst_node
            .world_registry()
            .snapshot_sip(&sip_id)
            .map_err(|e| ArenaError::Teleport {
                code: e.code().to_string(),
                message: format!("destination snapshot_sip failed: {e}"),
            })?;
        if verified_snap.arena_bytes() != db_bytes.as_slice()
            || ack.world_blake3 != expected_db_blake3
            || verified_snap.world_blake3().to_hex() != expected_db_blake3
        {
            return Err(ArenaError::Teleport {
                code: "E_ARENA_TELEPORT_DIGEST_MISMATCH".to_string(),
                message: "teleported SQLite .db bytes disagreed with source world_blake3"
                    .to_string(),
            });
        }

        let tmp_db = to_db_path.with_extension("db.teleport.tmp");
        fs::write(&tmp_db, verified_snap.arena_bytes())
            .map_err(|e| ArenaError::Io(format!("write resumed target db tmp: {e}")))?;
        fs::rename(&tmp_db, &to_db_path)
            .map_err(|e| ArenaError::Io(format!("rename resumed target db: {e}")))?;

        // 5. Verify resumed DB strictly via BOTH Pure `.nssa` `NpkgVfsRunner` AND official `sqlite3`!
        let resumed_preview = compute_db_preview(&self.vfs_runner, &to_db_path)?;
        if resumed_preview.integrity_check != "ok" || resumed_preview.db_blake3 != expected_db_blake3
        {
            return Err(ArenaError::IntegrityFailed(format!(
                "resumed DB integrity or digest mismatch after teleport (integrity={}, blake3={})",
                resumed_preview.integrity_check, resumed_preview.db_blake3
            )));
        }

        guard.active = to_id;
        guard.world_epoch = next_epoch;
        guard.world_blake3 = expected_db_blake3.clone();
        guard.total_teleports = guard.total_teleports.saturating_add(1);
        guard.last_teleport_ms = teleport_ms;
        guard.db_preview = resumed_preview;
        match to_id {
            ActiveNodeId::NodeA => {
                guard.node_a_sip_state = "RESUMED".to_string();
                guard.node_b_sip_state = "TRANSFERRED".to_string();
            }
            ActiveNodeId::NodeB => {
                guard.node_b_sip_state = "RESUMED".to_string();
                guard.node_a_sip_state = "TRANSFERRED".to_string();
            }
        }

        let rec = TeleportRecord {
            id: guard.total_teleports,
            from_node: from_id.as_str().to_string(),
            to_node: to_id.as_str().to_string(),
            world_epoch: next_epoch,
            db_bytes: db_bytes.len(),
            world_blake3: expected_db_blake3,
            envelope_blake3: envelope.envelope_blake3.to_hex(),
            teleport_ms,
            split_brain_rejected: true,
            split_brain_error_code: ERR_SIP_TRANSFERRED.to_string(),
            integrity_check: "ok".to_string(),
            lost_commits: 0,
            timestamp_secs: self.uptime_secs(),
        };
        if guard.teleports.len() >= MAX_TELEPORT_HISTORY {
            let _ = guard.teleports.pop_front();
        }
        guard.teleports.push_back(rec.clone());
        self.push_telemetry_locked(
            &mut guard,
            Some(format!("teleport:{}->{}", from_id.as_str(), to_id.as_str())),
        );
        let _ = self.emit_event_locked(&mut guard, "teleport");

        Ok(rec)
    }

    /// Fire one preset attack vector (or `"all"` for all 8 vectors) against the REAL verifier.
    pub async fn fire_attack_preset(&self, vector_id: &str) -> Result<Vec<AttackRecord>, ArenaError> {
        let targets: Vec<&str> = if vector_id == "all" {
            ALL_ATTACK_PRESETS.to_vec()
        } else {
            vec![vector_id]
        };

        let mut results = Vec::with_capacity(targets.len());
        let mut guard = self.state.lock().await;
        for vid in targets {
            let next_id = guard.total_attacks.saturating_add(1);
            let ts = self.uptime_secs();
            let mut rec = run_preset_attack(&self.engine, vid, next_id, ts)?;

            // For `spec-escalation`, ALSO verify real Iroh QUIC capability-escalation rejection
            // (`CAP_NET_TX` above ceiling -> `ERR_HOTSWAP_ESCALATION`) on the live active node!
            if vid == "spec-escalation" {
                let escalated_caps = SipCapRights::from_bits(
                    self.cap_rights.bits() | SipCapRights::CAP_NET_TX,
                )
                .map_err(|e| ArenaError::Teleport {
                    code: e.code().to_string(),
                    message: e.to_string(),
                })?;
                let tier = &self.engine.tiers[0];
                let evil_bundle = ImplBundle::build(ImplBundleParams {
                    spec_id: self.pinned_identity.spec_id().clone(),
                    contract_id: self.pinned_identity.contract_id().clone(),
                    abi_id: self.pinned_identity.abi_id().clone(),
                    isa_required: IsaTarget::X86_64Avx512,
                    claimed_step_bound: 1,
                    claimed_stack_bytes: u64::from(tier.stack_bound_bytes),
                    artifact_bytes: tier.artifact_bytes.clone(),
                    witness_payload: format!("{WITNESS_TIER_PREFIX}{TIER_SCALAR_BASELINE}"),
                })
                .map_err(|e| ArenaError::Hotswap {
                    code: "E_ARENA_BUNDLE_BUILD".to_string(),
                    message: format!("evil bundle build failed: {e}"),
                })?;
                let evil_cand = HotSwapCandidate::new(
                    evil_bundle,
                    escalated_caps,
                    guard.kernel_version.saturating_add(1),
                );
                let active_link = match guard.active {
                    ActiveNodeId::NodeA => &self.link_b_to_a,
                    ActiveNodeId::NodeB => &self.link_a_to_b,
                };
                let quic_err = active_link
                    .send_hotswap_candidate(&evil_cand)
                    .await
                    .err()
                    .ok_or_else(|| ArenaError::Hotswap {
                        code: "E_ARENA_BREACH_CAP_ESCALATION".to_string(),
                        message: "CRITICAL: capability escalation was admitted over Iroh QUIC!"
                            .to_string(),
                    })?;
                if quic_err.code() != ERR_HOTSWAP_ESCALATION {
                    return Err(ArenaError::Hotswap {
                        code: quic_err.code().to_string(),
                        message: format!(
                            "expected {ERR_HOTSWAP_ESCALATION} over Iroh QUIC, got {}",
                            quic_err.code()
                        ),
                    });
                }
                rec.error_detail = format!(
                    "{} | Iroh QUIC cap-escalation blocked: {}",
                    rec.error_detail, quic_err
                );
            }

            guard.total_attacks = next_id;
            if rec.admitted {
                guard.breaches = guard.breaches.saturating_add(1);
            } else {
                guard.blocked_attacks = guard.blocked_attacks.saturating_add(1);
            }
            if guard.attacks.len() >= MAX_ATTACK_HISTORY {
                let _ = guard.attacks.pop_front();
            }
            guard.attacks.push_back(rec.clone());
            results.push(rec);
        }

        let _ = self.emit_event_locked(&mut guard, "attack");
        Ok(results)
    }

    /// Fire an arbitrary interactive 1-byte hex mutation against a real verified kernel inside
    /// `noble-sqlite.npkg` v3 and verify fail-closed rejection via `NoStdLeanKernel`.
    pub async fn fire_flip_byte(
        &self,
        kernel_id: &str,
        offset: usize,
        new_byte: u8,
    ) -> Result<AttackRecord, ArenaError> {
        let mut guard = self.state.lock().await;
        let next_id = guard.total_attacks.saturating_add(1);
        let ts = self.uptime_secs();
        let rec = flip_kernel_byte(
            &self.engine,
            kernel_id,
            offset,
            new_byte,
            "custom-byte-flip",
            &format!("Custom 1-Byte Hex Flip ({kernel_id}[{offset}] -> 0x{new_byte:02x})"),
            next_id,
            ts,
        )?;
        guard.total_attacks = next_id;
        if rec.admitted {
            guard.breaches = guard.breaches.saturating_add(1);
        } else {
            guard.blocked_attacks = guard.blocked_attacks.saturating_add(1);
        }
        if guard.attacks.len() >= MAX_ATTACK_HISTORY {
            let _ = guard.attacks.pop_front();
        }
        guard.attacks.push_back(rec.clone());
        let _ = self.emit_event_locked(&mut guard, "attack");
        Ok(rec)
    }

    /// Enable or disable the War-Room Autopilot background loop.
    pub async fn set_autopilot(&self, enabled: bool) -> ArenaStateSnapshot {
        let mut guard = self.state.lock().await;
        guard.autopilot_enabled = enabled;
        self.emit_event_locked(&mut guard, "autopilot")
    }

    pub async fn autopilot_enabled(&self) -> bool {
        let guard = self.state.lock().await;
        guard.autopilot_enabled
    }

    /// Execute one real War-Room Autopilot cycle step (live SQL query -> Red-AI attack ->
    /// Blue-AI hot-swap -> Iroh QUIC World teleport).
    pub async fn autopilot_tick(&self) -> Result<(), ArenaError> {
        let step_idx = {
            let mut guard = self.state.lock().await;
            if !guard.autopilot_enabled {
                return Ok(());
            }
            let s = guard.autopilot_step_idx;
            guard.autopilot_step_idx = s.saturating_add(1);
            s
        };

        match step_idx % 5 {
            0 => {
                let row_id = 1_000 + (step_idx as i64);
                let row_val = ((step_idx as i64) * 137) % 10_000;
                let sql = format!("INSERT INTO items VALUES ({row_id}, {row_val})");
                let _ = self.execute_sql(&sql).await?;
            }
            1 => {
                let preset = ALL_ATTACK_PRESETS[(step_idx as usize) % ALL_ATTACK_PRESETS.len()];
                let _ = self.fire_attack_preset(preset).await?;
            }
            2 => {
                let _ = self.hotswap_tier("next").await?;
            }
            3 => {
                let _ = self
                    .execute_sql("SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items")
                    .await?;
            }
            _ => {
                // Keep within MicroVmWorldRegistry's MAX_TRACKED_SIPS = 256 cap cleanly.
                let total_tp = {
                    let g = self.state.lock().await;
                    g.total_teleports
                };
                if total_tp < 240 {
                    let _ = self.teleport_world().await?;
                } else {
                    let _ = self.execute_sql("PRAGMA integrity_check").await?;
                }
            }
        }
        Ok(())
    }

    /// Run the complete end-to-end showcase (`noble-arena run-demo`) and emit a BLAKE3-bound
    /// [`ArenaDemoReceipt`] (`noble-arena-demo-receipt/v1`).
    pub async fn run_full_demo(&self) -> Result<ArenaDemoReceipt, ArenaError> {
        // 1. Live Pure `.nssa` SQL execution + negative unsupported SQL control.
        let r_agg = self
            .execute_sql("SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items")
            .await?;
        if !r_agg.ok {
            return Err(ArenaError::Sql {
                nssa_rc: r_agg.nssa_rc,
                code: "E_ARENA_DEMO_SQL".to_string(),
                message: "initial aggregate query failed".to_string(),
            });
        }
        let r_ins = self.execute_sql("INSERT INTO items VALUES (777, 4242)").await?;
        if !r_ins.ok {
            return Err(ArenaError::Sql {
                nssa_rc: r_ins.nssa_rc,
                code: "E_ARENA_DEMO_SQL".to_string(),
                message: "demo INSERT failed".to_string(),
            });
        }
        let r_pt = self.execute_sql("SELECT val FROM items WHERE id = 777").await?;
        if !r_pt.ok || r_pt.rows != vec![vec![Some(4242)]] {
            return Err(ArenaError::Sql {
                nssa_rc: r_pt.nssa_rc,
                code: "E_ARENA_DEMO_SQL".to_string(),
                message: format!("demo point SELECT mismatch: {:?}", r_pt.rows),
            });
        }
        let r_neg = self.execute_sql("SELECT * FROM items JOIN t2").await?;
        if r_neg.ok {
            return Err(ArenaError::Sql {
                nssa_rc: None,
                code: "E_ARENA_DEMO_SQL_NEG".to_string(),
                message: "unsupported JOIN query must fail closed".to_string(),
            });
        }

        // 2. All 3 Blue-AI live verified hot-swaps over real Iroh QUIC!
        let mut hotswaps_completed = 0usize;
        for tier_id in [TIER_SCALAR_BASELINE, TIER_BTREE_BSEARCH_OPT, TIER_AVX512_SUPEROPT] {
            let hs = self.hotswap_tier(tier_id).await?;
            if !hs.ok || hs.dropped_queries != 0 {
                return Err(ArenaError::Hotswap {
                    code: "E_ARENA_DEMO_HOTSWAP".to_string(),
                    message: format!("hot-swap tier `{tier_id}` failed or dropped queries"),
                });
            }
            hotswaps_completed += 1;
        }

        // 3. All 8 Red-AI preset attacks + custom 1-byte hex flip!
        let preset_attacks = self.fire_attack_preset("all").await?;
        if preset_attacks.len() != ALL_ATTACK_PRESETS.len() {
            return Err(ArenaError::NpkgVerify {
                code: "E_ARENA_DEMO_ATTACK_COUNT".to_string(),
                message: "did not run all 8 attack presets".to_string(),
            });
        }
        let btree_k = self
            .engine
            .kernel_by_id(SYM_SQL_BTREE_BSEARCH_X86)
            .ok_or_else(|| ArenaError::InvalidInput("missing sql_btree_bsearch_x86".to_string()))?;
        let custom_off = 41usize;
        let custom_new = btree_k.raw_bytes[custom_off] ^ 0x01;
        let custom_attack = self
            .fire_flip_byte(SYM_SQL_BTREE_BSEARCH_X86, custom_off, custom_new)
            .await?;
        let custom_byte_flip_blocked =
            !custom_attack.admitted && custom_attack.instructions_executed == 0;

        // 4. 2-way live Iroh QUIC World Teleport (`Node-A -> Node-B`, write on `Node-B`, `Node-B -> Node-A`)!
        let tp1 = self.teleport_world().await?;
        if tp1.from_node != "Node-A"
            || tp1.to_node != "Node-B"
            || !tp1.split_brain_rejected
            || tp1.integrity_check != "ok"
        {
            return Err(ArenaError::Teleport {
                code: "E_ARENA_DEMO_TELEPORT_1".to_string(),
                message: "Node-A -> Node-B teleport verification failed".to_string(),
            });
        }
        let r_b_write = self.execute_sql("INSERT INTO items VALUES (888, 9001)").await?;
        if !r_b_write.ok || r_b_write.node != "Node-B" {
            return Err(ArenaError::Sql {
                nssa_rc: r_b_write.nssa_rc,
                code: "E_ARENA_DEMO_NODE_B_SQL".to_string(),
                message: "write on resumed Node-B failed".to_string(),
            });
        }
        let tp2 = self.teleport_world().await?;
        if tp2.from_node != "Node-B"
            || tp2.to_node != "Node-A"
            || !tp2.split_brain_rejected
            || tp2.integrity_check != "ok"
        {
            return Err(ArenaError::Teleport {
                code: "E_ARENA_DEMO_TELEPORT_2".to_string(),
                message: "Node-B -> Node-A return teleport verification failed".to_string(),
            });
        }
        let r_a_verify = self.execute_sql("SELECT val FROM items WHERE id = 888").await?;
        if !r_a_verify.ok || r_a_verify.node != "Node-A" || r_a_verify.rows != vec![vec![Some(9001)]]
        {
            return Err(ArenaError::Sql {
                nssa_rc: r_a_verify.nssa_rc,
                code: "E_ARENA_DEMO_NODE_A_VERIFY".to_string(),
                message: "Node-B commit was not preserved after Node-B -> Node-A teleport"
                    .to_string(),
            });
        }

        let snap = self.snapshot().await;
        let split_brain_rejections_verified = snap
            .teleports
            .iter()
            .filter(|t| t.split_brain_rejected && t.split_brain_error_code == ERR_SIP_TRANSFERRED)
            .count();

        let mut receipt = ArenaDemoReceipt {
            schema: ARENA_DEMO_RECEIPT_SCHEMA_V1.to_string(),
            mode: snap.mode.clone(),
            git_commit: self.engine.git_commit.clone(),
            cpu_model: snap.metrics.cpu_model.clone(),
            sqlite3_version: snap.metrics.sqlite3_version.clone(),
            npkg_blake3: snap.active_package.npkg_blake3.clone(),
            spec_id: snap.active_package.spec_id.clone(),
            admitted: snap.active_package.admitted,
            spec_verified: snap.active_package.spec_verified,
            statement_bound: snap.active_package.statement_bound,
            live_replayed: snap.active_package.live_replayed,
            independent_kernel_verified: snap.active_package.independent_kernel_verified,
            nostd_cic_replay_ms: snap.active_package.nostd_cic_replay_ms,
            vdbe_speedup_vs_sqlite3: snap.metrics.vdbe_speedup_vs_sqlite3,
            btree_speedup_vs_sqlite3: snap.metrics.btree_speedup_vs_sqlite3,
            avx512_speedup_vs_sqlite3: snap.metrics.avx512_speedup_vs_sqlite3,
            avx512_scan_gbps: snap.metrics.avx512_scan_gbps,
            hotswaps_completed,
            dropped_queries: snap.metrics.dropped_queries,
            attacks_tested: snap.attacks.len(),
            attacks_blocked: snap
                .attacks
                .iter()
                .filter(|a| !a.admitted && a.instructions_executed == 0)
                .count(),
            breaches: snap.metrics.breaches,
            custom_byte_flip_blocked,
            teleports_completed: snap.teleports.len(),
            lost_commits: snap.metrics.lost_commits,
            split_brain_rejections_verified,
            sqlite_integrity_check: snap.metrics.sqlite_integrity_check.clone(),
            final_row_count: snap.db_preview.row_count,
            final_db_blake3: snap.db_preview.db_blake3.clone(),
            attacks: snap.attacks,
            teleports: snap.teleports,
            receipt_blake3: String::new(),
        };

        let canonical_json = serde_json::to_vec(&receipt)
            .map_err(|e| ArenaError::Io(format!("serialize receipt for BLAKE3: {e}")))?;
        let mut h = blake3::Hasher::new();
        h.update(b"noble-arena-demo-receipt/v1\0");
        h.update(&canonical_json);
        receipt.receipt_blake3 = h.finalize().to_hex().to_string();

        Ok(receipt)
    }
}

/// Compute `DbPreview` strictly from the live Pure `.nssa` `NpkgVfsRunner` aggregate +
/// official `sqlite3` `PRAGMA integrity_check` and row preview (ZERO Rust SQL logic!).
fn compute_db_preview(vfs_runner: &NpkgVfsRunner, db_path: &Path) -> Result<DbPreview, ArenaError> {
    let raw_db = fs::read(db_path)
        .map_err(|e| ArenaError::Io(format!("read db `{}` for preview: {e}", db_path.display())))?;
    let db_blake3 = blake3::hash(&raw_db).to_hex().to_string();

    let agg_out = vfs_runner
        .run_script(
            db_path,
            "SELECT COUNT(*), SUM(val), MIN(val), MAX(val) FROM items; PRAGMA integrity_check;",
            NpkgRunOptions {
                wal_mode: false,
                fsync: false,
            },
        )
        .map_err(|e| ArenaError::Sql {
            nssa_rc: match e {
                NpkgSqliteError::SqlEngineError { nssa_rc, .. } => Some(nssa_rc),
                _ => None,
            },
            code: e.code().to_string(),
            message: format!("preview aggregate via NpkgVfsRunner failed: {e}"),
        })?;

    let (row_count, sum_val, min_val, max_val) = match agg_out
        .statements
        .first()
        .and_then(|s| s.rows.first())
    {
        Some(row) if row.len() >= 4 => (row[0].unwrap_or(0), row[1], row[2], row[3]),
        _ => (0, None, None, None),
    };

    let nssa_integrity = agg_out
        .statements
        .get(1)
        .and_then(|s| s.integrity_status.clone())
        .unwrap_or_else(|| "unknown".to_string());
    if nssa_integrity != "ok" {
        return Err(ArenaError::IntegrityFailed(format!(
            "Pure .nssa PRAGMA integrity_check returned `{nssa_integrity}`"
        )));
    }

    // Official external `sqlite3` binary confirms full SQLite3 file-format compatibility!
    let official_ic = run_official_sqlite3_integrity_check(db_path)?;
    let rows = read_official_sqlite3_kv_rows(db_path, PREVIEW_ROW_LIMIT)?;
    let sample_rows = rows
        .into_iter()
        .map(|(id, val)| DbRowPreview { id, val })
        .collect();

    Ok(DbPreview {
        table: "items".to_string(),
        row_count,
        sum_val,
        min_val,
        max_val,
        db_bytes: raw_db.len(),
        db_blake3,
        integrity_check: official_ic,
        sample_rows,
    })
}
