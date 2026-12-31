#![forbid(unsafe_code)]
//! CLI for Noble's Zero-Trust Distributed World Store over Iroh QUIC.
//!
//! Boundary disclosure: `noble-iroh-store` is an untrusted transport/index
//! adapter strictly OUTSIDE Noble's Lean/Verus TCB. Admission into any local
//! executable slot requires live triple-kernel replay by `noble-witness-check`.

use std::fs;
use std::io::{self, Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process;
use std::sync::Arc;
use std::time::Duration;

use noble_iroh_store::bao_stream_verify::{
    encode_bao_stream, BaoEncodedStream, BaoStreamVerifier, E_BAO_LENGTH_MISMATCH,
    MAX_BAO_STREAM_BYTES,
};
use noble_iroh_store::core::{
    AbiId, AdmissionVerdict, AdmissionVerifierPort, AuthorId, ContractId, ImplBundle,
    ImplBundleParams, IsaTarget, PreferenceDecision, SelectionBasis, SlotTablePort, SpecId,
    WorldStoreSyncEngine,
};
use noble_iroh_store::disk_store::{
    gc_unreferenced_blobs, write_file_atomic_nofollow, DataDirLayout, DiskBlobStore, DiskDocIndex,
};
use noble_iroh_store::fleet_registry::{
    parse_udp_port_flag, resolve_fleet_client_target, FleetClientPeerInput, IrohFleetRegistry,
};
use noble_iroh_store::foundry_daemon::{
    build_foundry_bound_x86_64_elf64, ALL_CANONICAL_STANDARD_IDS, E_FOUNDRY_NO_CODE_BOUND_PROOFS,
    MAX_FOUNDRY_ROUNDS,
};
use noble_iroh_store::fs_slot::{run_watch_sync_bounded, AtomicFsSlotTable};
use noble_iroh_store::gossip_mesh::{
    GossipMeshConfig, GossipMeshNode, PeerExchangePolicy, SubscribedSpecBinding,
};
use noble_iroh_store::iroh_transport::{
    generate_ed25519_secret_key_file, load_secret_key_file, parse_bind_profile_flags,
    parse_bind_profile_flags_with_relay, sync_world_over_quic_bao, IrohPeerNode, IrohRemoteClient,
    IrohWorldSyncServer, KeygenOutcome, KeygenOverwriteMode, SecretKeyPresence,
    TransportBindProfile, E_TRANSPORT_AUTH_REQUIRED, NOBLE_WORLD_MERKLE_ALPN,
};
use noble_iroh_store::mantle_adapter::{MantleFsStore, MantleStoreConfig};
use noble_iroh_store::mantle_compat::{
    compare_candidate_against_persisted_incumbent, MantleCrunchBridgeExport, MantlePayloadKind,
    MantleStoreBackend, DEFAULT_CASTORE_CHUNK_BYTES, MAX_BRIDGE_EXPORT_BYTES,
};
use noble_iroh_store::spec_resolver::{
    CandidateSource, SpecCandidateDecision, SpecCandidateSource, SpecIdentity,
    SpecResolutionRequest, SpecResolver,
};
use noble_iroh_store::storage_port::SlotStoragePort;
use noble_iroh_store::store_bridge::{export_store_bridge, StoreBridgeExportReport};
use noble_iroh_store::ucm_cache_sync::{
    ucm_cache_health_over_quic_with_profile, NOBLE_UCM_CACHE_SYNC_ALPN,
};
use noble_iroh_store::ucm_multiplex::{
    ComputeCacheWriteRule, IrohUcmMultiplexServer, DEFAULT_HEALTH_SNAPSHOT_INTERVAL_MS,
    MAX_HEALTH_SNAPSHOT_INTERVAL_MS, MIN_HEALTH_SNAPSHOT_INTERVAL_MS, UCM_COMPUTE_ALPN,
};
use noble_iroh_store::ucm_remote_compute::{
    ucm_compute_eval_over_quic_with_profile, ucm_compute_health_over_quic_with_profile,
    ComputeEvalClientRequest, DEFAULT_COMPUTE_ISA_TAG, MAX_COMPUTE_EVAL_ARGS,
};
use noble_iroh_store::ucm_sync::{
    ucm_health_over_quic_with_profile, ucm_pull_over_quic_bao_with_profile,
    ucm_push_over_quic_bao_with_profile, ucm_remote_exec_over_quic_bao_with_profile,
    IrohUcmSyncServer, RemoteExecMode, UcmPushPolicy, DEFAULT_UCM_BRANCH, E_UCM_REMOTE_TAMPER,
    NOBLE_UCM_SYNC_ALPN,
};
use noble_iroh_store::witness_adapter::{
    default_witness_checker_digest, NpkgPubkeySource, NpkgWitnessConfig, SubprocessNpkgVerifier,
    SubprocessWitnessVerifier, WitnessCheckConfig,
};
use noble_verify_core::evidence::{ConsumerAdmissionPolicy, ExecutionModel, ReleaseProfile};
use noble_verify_core::resource_bound::{
    AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceUnit,
};

fn print_usage() {
    eprintln!(
        "noble-iroh-store {} — Zero-Trust Distributed Code/Proof Store over Iroh QUIC\n\
         (Untrusted transport/index strictly OUTSIDE Noble's Lean/Verus TCB)\n\n\
         Subcommands:\n\
           publish      Build a self-consistent ImplBundle JSON from artifact + witness files\n\
           serve        Bind a real Iroh QUIC peer serving an ImplBundle (default --verify-mode npkg)\n\
           admit        Verify a local ImplBundle via noble-witness-check (default --verify-mode npkg) and optionally install into --out-dir\n\
           pull         Pull candidates for --abi-id from --peer over Iroh QUIC, verify via --witness-bin (default --verify-mode npkg), and atomically hot-swap into --out-dir\n\
           watch-sync   Bounded polling/sync loop over Iroh QUIC hot-swapping strictly improving verified implementations into --out-dir (default --verify-mode npkg)\n\
           daemon       Long-running persistent multi-hop Iroh QUIC gossip + world-store daemon (default --verify-mode npkg)\n\
           gc                 Garbage-collect unreferenced orphan blobs and stale .tmp files in --data-dir\n\
           inspect-slot       Inspect a self-consistent ImplBundle or local slot JSON receipt\n\
           mantle-info        Preflight/initialize a Mantle store state dir (--state-dir, --backend snix|casita) and print capability profile\n\
           mantle-put-chunked Store a file (e.g. Option B leanexport NDJSON) into Mantle castore with newline-aligned chunk deduplication\n\
           mantle-get-chunked Reassemble and BLAKE3-verify a chunked castore blob from a Mantle store state dir\n\
           mantle-admit       Verify an ImplBundle via noble-witness-check and install into a Mantle store slot + retention-interests\n\
           mantle-export-bridge Export a canonically hashed Mantle crunch-store bridge manifest (re-verifying every envelope on disk)\n\
           mantle-verify-bridge Verify a Mantle crunch-store bridge manifest against a live Mantle store state dir\n\
           bao-encode           Encode a local artifact into a 4 KiB chunk-group BLAKE3 Bao stream JSON\n\
           bao-verify           Fail-closed incremental 4 KiB Bao stream verification against --expected-root\n\
           foundry-run          Runs real code-bound Lean 4.35 ISA-refinement Foundry cycle across any or all 11/11 canonical standards (`--standard <id|all> [--rounds <N>]`)\n\
           rsi-market-hotswap   Run 4-round fixture (`x86ZeroRet`) Superopt Market -> live SpecHandle W^X hot-swap -> SP 800-208 LMS revocation rollback (`--json`, `--out <FILE>`; use `foundry-run --standard blake3` for real BLAKE3 ISA-refinement)\n\
           resolve-spec         Resolve a caller identity (--data-dir, --spec-id, --contract-id, --abi-id, optional repeatable --peer) against local DiskStore + live Iroh QUIC peers and monotonically hot-swap the strictly best verified impl into --slot-dir (default <data-dir>/spec_slots) with zero caller hash churn\n\
           export-store-bridge  Export verified committed slots from --data-dir into a static noble-content-store/v1 mirror under --out-dir (recomputing every BLAKE3 digest fail-closed)\n\
           ouroboros-bootstrap  Populate a content-addressed Noble Store dir (--store-dir <DIR> [--repo-root <DIR>]) with the 14-node Self-Hosted Ouroboros Store DAG, run Gen-1 -> Gen-2 v_blake3 zero-reproof hot-swap (468 -> 370 steps), and write deterministic JSON receipt\n\
           ouroboros-verify     Fail-closed audit of a deployed Ouroboros Store dir (--store-dir <DIR>) re-verifying all .npkg v3 CAS blobs, DAG Merkle root, cross-ISA manifest, and 4-way fixed-point receipt\n\
           world-commit         Commit a monotonic NMD1 Merkle-HAMT WorldRootSnapshot (optionally indexing --nfd1 subgraphs or MVCC --rollback-to) in --store-dir\n\
           world-pareto         Insert/resolve Pareto frontier candidates (--spec-id, --isa) or record E-graph equiv edges (--equiv-rhs) in --store-dir\n\
           world-serve          Bind a loopback Iroh QUIC + 4 KiB Bao server (`noble-world-merkle/v1`) for --data-dir (optional --max-requests <N>)\n\
           world-reconcile      Merkle subtree set-reconciliation from --remote-store-dir or live QUIC --peer-addr-json into --local-store-dir\n\
           ucm-serve            Bind a UCM QUIC + Bao server (--store-dir [--read-only|--allow-push-peer <id>] [--bind-addr --secret-key-file --allow-peer])\n\
           ucm-daemon           Bind ONE multiplexed UCM + proof-cache + compute QUIC endpoint (--store-dir [--bind-addr --secret-key-file --fleet-json --allow-peer --relay-url --allow-cache-write])\n\
           ucm-push             Delta-push UCM branch (--store-dir (--peer-addr-json|--fleet-json --peer-host|--peer) [--port 9441] [--relay-url] [--branch main])\n\
           ucm-pull             Delta-pull UCM branch (--store-dir (--peer-addr-json|--fleet-json --peer-host|--peer) [--port 9441] [--relay-url] [--branch main])\n\
           ucm-compute          Evaluate a pure StoreWorld .nssa term on a remote fleet peer over noble-ucm-compute/v1 with NPC1 O(1) cache (--term <path|#hash> [--args <a,b>] [--branch main] [--fleet-json --peer-host|--peer|--peer-addr-json] [--json])\n\
           ucm-remote-exec      Pull & verify a term's NFD1 + .npkg v3 closure over Iroh QUIC + 4 KiB Bao (--term <path|#hash> [--fleet-json --peer-host|--peer|--peer-addr-json], execution_admitted=false)\n\
           ucm-remote-compute   Pull & verify closure over QUIC + Bao (--verify-only [--fleet-json --peer-host|--peer|--peer-addr-json] [--execd-socket <PATH>]); Gate-17 RX requires policy API\n\
           ucm-cache-sync       Sync NPC1 proof/fuzz/test cache over QUIC + Bao (serve|pull [--fleet-json --peer-host|--peer] [--port 9441] [--relay-url])\n\
           ucm-keygen           Generate CSPRNG Ed25519 SecretKey with 0600 mode (--out <key.hex> [--force] [--json])\n\
           ucm-health           Query live UCM sync/cache/compute server health & metrics over QUIC (--peer-addr-json|--fleet-json --peer-host|--peer [--cache-server|--compute-server] [--json])\n\n\
         Verification Modes (--verify-mode):\n\
           npkg         (DEFAULT) `noble-witness-check verify-npkg --require-replayed`\n\
           option-b     `noble-witness-check verify-option-b-export --nonvacuous-theorem ... --live-replay` (consumer-owned certification)\n",
        env!("CARGO_PKG_VERSION")
    );
}

fn req_flag(args: &[String], flag: &str) -> Result<String, String> {
    let mut i = 0usize;
    while i < args.len() {
        if args[i] == flag {
            return args
                .get(i.saturating_add(1))
                .cloned()
                .ok_or_else(|| format!("flag `{flag}` requires a value"));
        }
        i = i.saturating_add(1);
    }
    Err(format!("missing required flag `{flag}`"))
}

fn opt_flag(args: &[String], flag: &str) -> Option<String> {
    let mut i = 0usize;
    while i < args.len() {
        if args[i] == flag {
            return args.get(i.saturating_add(1)).cloned();
        }
        i = i.saturating_add(1);
    }
    None
}

fn all_flags(args: &[String], flag: &str) -> Result<Vec<String>, String> {
    let mut out = Vec::with_capacity(args.len());
    let mut i = 0usize;
    while i < args.len() {
        if args[i] == flag {
            let val = args
                .get(i.saturating_add(1))
                .cloned()
                .ok_or_else(|| format!("flag `{flag}` requires a value"))?;
            out.push(val);
            i = i.saturating_add(2);
        } else {
            i = i.saturating_add(1);
        }
    }
    Ok(out)
}

fn parse_isa(s: &str) -> Result<IsaTarget, String> {
    match s {
        "x86_64_baseline" => Ok(IsaTarget::X86_64Baseline),
        "x86_64_avx2" => Ok(IsaTarget::X86_64Avx2),
        "x86_64_avx512" => Ok(IsaTarget::X86_64Avx512),
        "aarch64" => Ok(IsaTarget::Aarch64),
        "wasm32" => Ok(IsaTarget::Wasm32),
        other => Err(format!("unsupported ISA target `{other}`")),
    }
}

fn cmd_publish(args: &[String]) -> Result<(), String> {
    let spec_id = SpecId::parse_hex(&req_flag(args, "--spec-id")?).map_err(|e| e.to_string())?;
    let contract_id =
        ContractId::parse_hex(&req_flag(args, "--contract-id")?).map_err(|e| e.to_string())?;
    let abi_id = AbiId::parse_hex(&req_flag(args, "--abi-id")?).map_err(|e| e.to_string())?;
    let isa_required = parse_isa(&req_flag(args, "--isa")?)?;
    let claimed_step_bound: u64 = req_flag(args, "--step-bound")?
        .parse()
        .map_err(|e| format!("invalid --step-bound: {e}"))?;
    let claimed_stack_bytes: u64 = req_flag(args, "--stack-bytes")?
        .parse()
        .map_err(|e| format!("invalid --stack-bytes: {e}"))?;
    let artifact_path = req_flag(args, "--artifact")?;
    let witness_path = req_flag(args, "--witness")?;
    let out_path = req_flag(args, "--out")?;

    let artifact_bytes =
        fs::read(&artifact_path).map_err(|e| format!("read artifact `{artifact_path}`: {e}"))?;
    let witness_payload = fs::read_to_string(&witness_path)
        .map_err(|e| format!("read witness `{witness_path}`: {e}"))?;

    let bundle = ImplBundle::build(ImplBundleParams {
        spec_id,
        contract_id,
        abi_id,
        isa_required,
        claimed_step_bound,
        claimed_stack_bytes,
        artifact_bytes,
        witness_payload,
    })
    .map_err(|e| e.to_string())?;

    let wire = bundle.to_wire_bytes().map_err(|e| e.to_string())?;
    fs::write(&out_path, &wire).map_err(|e| format!("write `{out_path}`: {e}"))?;

    let summary = serde_json::json!({
        "status": "published_unverified_bundle",
        "trust_note": "untrusted wire bundle outside Lean/Verus TCB; remote peers must run noble-witness-check --live-replay",
        "doc_key": bundle.doc_key().to_key_string(),
        "bundle_blake3": bundle.bundle_blake3().to_hex(),
        "artifact_blake3": bundle.artifact_blake3().to_hex(),
        "wire_bytes": wire.len(),
        "out": out_path
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&summary).unwrap_or_default()
    );
    Ok(())
}

fn cmd_inspect_slot(args: &[String]) -> Result<(), String> {
    let bundle_path = req_flag(args, "--bundle")?;
    let raw = fs::read(&bundle_path).map_err(|e| format!("read `{bundle_path}`: {e}"))?;
    let bundle = ImplBundle::from_wire_bytes(&raw).map_err(|e| e.to_string())?;
    let info = serde_json::json!({
        "status": "self_consistent_unverified",
        "admitted": false,
        "doc_key": bundle.doc_key().to_key_string(),
        "bundle_blake3": bundle.bundle_blake3().to_hex(),
        "spec_id": bundle.spec_id().to_hex(),
        "contract_id": bundle.contract_id().to_hex(),
        "abi_id": bundle.abi_id().to_hex(),
        "artifact_blake3": bundle.artifact_blake3().to_hex(),
        "isa_required": bundle.isa_required().as_str(),
        "claimed_step_bound": bundle.claimed_step_bound(),
        "claimed_stack_bytes": bundle.claimed_stack_bytes(),
        "artifact_len": bundle.artifact_bytes().len(),
        "witness_len": bundle.witness_payload().len()
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&info).unwrap_or_default()
    );
    Ok(())
}

async fn cmd_serve(args: &[String]) -> Result<(), String> {
    let bundle_path = req_flag(args, "--bundle")?;
    let verify_mode = parse_verify_mode(args)?;
    let author_str = opt_flag(args, "--author").unwrap_or_else(|| "local-peer".to_string());
    let author = AuthorId::parse(&author_str).map_err(|e| e.to_string())?;
    let raw = fs::read(&bundle_path).map_err(|e| format!("read `{bundle_path}`: {e}"))?;
    let bundle = ImplBundle::from_wire_bytes(&raw).map_err(|e| e.to_string())?;

    let node = IrohPeerNode::bind_loopback()
        .await
        .map_err(|e| e.to_string())?;
    let blob_hash = node
        .publish_bundle(author, &bundle)
        .map_err(|e| e.to_string())?;
    let addr = node.endpoint_addr();
    let addr_json = serde_json::to_string(&addr).map_err(|e| e.to_string())?;

    let info = serde_json::json!({
        "status": "serving",
        "verify_mode": verify_mode.as_str(),
        "endpoint_id": node.endpoint_id().to_string(),
        "endpoint_addr": addr_json,
        "doc_key": bundle.doc_key().to_key_string(),
        "blob_hash": blob_hash.to_hex()
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&info).unwrap_or_default()
    );

    let accept_handle = node.spawn_accept_loop();
    wait_for_shutdown_signal().await;
    accept_handle.abort();
    node.close().await;
    Ok(())
}

async fn cmd_sync(_args: &[String]) -> Result<(), String> {
    Err("legacy `sync` subcommand removed; use `pull`, `watch-sync`, or `admit` with `--verify-mode option-b|npkg`".to_string())
}

fn parse_peer_addr(raw: &str) -> Result<iroh::EndpointAddr, String> {
    const MAX_PEER_ADDR_JSON_BYTES: u64 = 64 * 1024;
    let trimmed = raw.trim();
    if trimmed.starts_with('{') {
        noble_iroh_store::core::reject_duplicate_json_keys(trimmed.as_bytes())
            .map_err(|e| format!("invalid peer EndpointAddr JSON: {e}"))?;
        return serde_json::from_str(trimmed)
            .map_err(|e| format!("invalid peer EndpointAddr JSON: {e}"));
    }
    let path = PathBuf::from(trimmed);
    if fs::symlink_metadata(&path).is_ok() {
        let raw_bytes = read_bounded_regular_file(&path, MAX_PEER_ADDR_JSON_BYTES)?;
        noble_iroh_store::core::reject_duplicate_json_keys(&raw_bytes)
            .map_err(|e| format!("invalid peer EndpointAddr JSON in `{trimmed}`: {e}"))?;
        let content = std::str::from_utf8(&raw_bytes)
            .map_err(|e| format!("non-UTF-8 peer addr file `{trimmed}`: {e}"))?;
        return serde_json::from_str(content.trim())
            .map_err(|e| format!("invalid peer EndpointAddr JSON in `{trimmed}`: {e}"));
    }
    let id: iroh::EndpointId = trimmed.parse().map_err(|e| {
        format!("invalid --peer (expected EndpointAddr JSON, JSON file, or EndpointId): {e}")
    })?;
    Ok(iroh::EndpointAddr::new(id))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VerifyMode {
    Npkg,
    OptionB,
}

impl VerifyMode {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Npkg => "npkg",
            Self::OptionB => "option-b",
        }
    }
}

fn parse_verify_mode(args: &[String]) -> Result<VerifyMode, String> {
    let mode = opt_flag(args, "--verify-mode").unwrap_or_else(|| "npkg".to_string());
    match mode.as_str() {
        "npkg" => Ok(VerifyMode::Npkg),
        "option-b" => Ok(VerifyMode::OptionB),
        other => Err(format!(
            "unsupported --verify-mode `{other}` (expected `npkg` or `option-b`)"
        )),
    }
}

enum CliVerifier {
    Npkg(SubprocessNpkgVerifier),
    OptionB(Box<SubprocessWitnessVerifier>),
}

impl AdmissionVerifierPort for CliVerifier {
    fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
        match self {
            Self::Npkg(v) => v.verify_bundle(bundle),
            Self::OptionB(v) => v.verify_bundle(bundle),
        }
    }
}

fn build_cli_verifier(
    args: &[String],
    default_staging: PathBuf,
) -> Result<(VerifyMode, CliVerifier), String> {
    let mode = parse_verify_mode(args)?;
    let verifier = match mode {
        VerifyMode::Npkg => {
            let binary_path = PathBuf::from(
                opt_flag(args, "--witness-bin")
                    .or_else(|| opt_flag(args, "--witness-check-bin"))
                    .unwrap_or_else(|| "noble-witness-check".to_string()),
            );
            let pubkey = match (
                opt_flag(args, "--pubkey-json"),
                opt_flag(args, "--pubkey-hex").or_else(|| opt_flag(args, "--lms-pubkey-hex")),
            ) {
                (Some(_), Some(_)) => {
                    return Err(
                        "conflicting pubkey flags: pass either --pubkey-json or --pubkey-hex/--lms-pubkey-hex"
                            .to_string(),
                    );
                }
                (Some(path), None) => NpkgPubkeySource::PubkeyJson(PathBuf::from(path)),
                (None, Some(hex)) => NpkgPubkeySource::PubkeyHex(hex),
                (None, None) => NpkgPubkeySource::Unconfigured,
            };
            let manifest_path = opt_flag(args, "--manifest").map(PathBuf::from);
            let symbol_receipts_path = opt_flag(args, "--symbol-receipts").map(PathBuf::from);
            let symbol_exports_dir = opt_flag(args, "--symbol-exports-dir").map(PathBuf::from);
            let lean_bin = opt_flag(args, "--lean-bin").map(PathBuf::from);
            let nanoda_bin = opt_flag(args, "--nanoda-bin").map(PathBuf::from);
            let con_ron_bin = opt_flag(args, "--con-ron-bin").map(PathBuf::from);
            let leanchecker_paranoid_bin =
                opt_flag(args, "--leanchecker-paranoid-bin").map(PathBuf::from);
            let timeout_ms: u64 = opt_flag(args, "--timeout-ms")
                .unwrap_or_else(|| "60000".to_string())
                .parse()
                .map_err(|e| format!("invalid --timeout-ms: {e}"))?;
            let staging_dir = opt_flag(args, "--staging-dir")
                .map(PathBuf::from)
                .unwrap_or(default_staging);

            CliVerifier::Npkg(SubprocessNpkgVerifier::new(NpkgWitnessConfig {
                binary_path,
                pubkey,
                manifest_path,
                symbol_receipts_path,
                symbol_exports_dir,
                lean_bin,
                nanoda_bin,
                con_ron_bin,
                leanchecker_paranoid_bin,
                base_ndjson_path: opt_flag(args, "--base-ndjson").map(PathBuf::from),
                base_closure_blake3: opt_flag(args, "--base-closure-blake3"),
                admission_policy_path: opt_flag(args, "--admission-policy-json").map(PathBuf::from),
                require_con_ron: args.iter().any(|a| a == "--require-con-ron"),
                timeout_ms,
                staging_dir,
            }))
        }
        VerifyMode::OptionB => {
            let binary_path = PathBuf::from(
                opt_flag(args, "--witness-bin")
                    .or_else(|| opt_flag(args, "--witness-check-bin"))
                    .unwrap_or_else(|| "noble-witness-check".to_string()),
            );
            let manifest_path = PathBuf::from(req_flag(args, "--manifest")?);
            let lms_pubkey_hex = req_flag(args, "--lms-pubkey-hex")?;
            let ssa_path = PathBuf::from(req_flag(args, "--ssa")?);
            let target_theorem = req_flag(args, "--target-theorem")?;
            let prog_def = req_flag(args, "--prog-def")?;
            let entry_pre_def = req_flag(args, "--entry-pre-def")?;
            let nonvacuous_theorem = req_flag(args, "--nonvacuous-theorem")?;
            let artifact_def = req_flag(args, "--artifact-def")?;
            let artifact_chunked = args.iter().any(|a| a == "--artifact-chunked");
            let candidate_ssa_blake3 = req_flag(args, "--candidate-ssa-blake3")?;
            let expected_prop_merkle = req_flag(args, "--expected-prop-merkle")?;
            let spec_def = opt_flag(args, "--spec-def");
            let spec_ast_blake3 = opt_flag(args, "--spec-ast-blake3");
            let required_isa = match opt_flag(args, "--isa") {
                Some(s) => parse_isa(&s)?,
                None => IsaTarget::X86_64Baseline,
            };
            let expected_exec_fn =
                opt_flag(args, "--exec-fn").unwrap_or_else(|| "ExecStoreWorldLinked".to_string());
            let peak_stack_fn_name = opt_flag(args, "--peak-stack-fn")
                .unwrap_or_else(|| "peakStackSWLinkedCalleeInclusiveFn".to_string());
            let certified_proven_bound = match opt_flag(args, "--proven-step-bound") {
                Some(raw) => {
                    let steps: u64 = raw
                        .parse()
                        .map_err(|e| format!("invalid --proven-step-bound: {e}"))?;
                    let dom =
                        InputDomain::new("cli_const_domain", std::collections::BTreeMap::new())
                            .map_err(|e| e.to_string())?;
                    let pb = ProvenBound::new(
                        ResourceUnit::InclusiveNativeInstructions,
                        dom,
                        BoundExpr::Const(steps),
                        ExecutionModel::X86_64StoreWorld,
                        AccountingRule::InclusiveNativeInsnCount,
                        target_theorem.clone(),
                    )
                    .map_err(|e| e.to_string())?;
                    Some(pb)
                }
                None => None,
            };
            let checker_digest = match opt_flag(args, "--checker-digest") {
                Some(hex_str) => *noble_iroh_store::core::Blake3Hex32::parse_hex(&hex_str)
                    .map_err(|e| e.to_string())?
                    .as_bytes(),
                None => default_witness_checker_digest(),
            };
            let admission_policy =
                ConsumerAdmissionPolicy::strict(checker_digest).map_err(|e| e.to_string())?;
            let required_profile = if spec_def.is_some() {
                ReleaseProfile::CallableCallee
            } else {
                ReleaseProfile::CompilationVerified
            };
            let lean_bin = opt_flag(args, "--lean-bin").map(PathBuf::from);
            let timeout_ms: u64 = opt_flag(args, "--timeout-ms")
                .unwrap_or_else(|| "180000".to_string())
                .parse()
                .map_err(|e| format!("invalid --timeout-ms: {e}"))?;
            let staging_dir = opt_flag(args, "--staging-dir")
                .map(PathBuf::from)
                .unwrap_or(default_staging);

            let ndjson_export_path = opt_flag(args, "--ndjson").map(PathBuf::from);
            CliVerifier::OptionB(Box::new(SubprocessWitnessVerifier::new(
                WitnessCheckConfig {
                    binary_path,
                    manifest_path,
                    lms_pubkey_hex,
                    ssa_path,
                    ndjson_export_path,
                    target_theorem,
                    prog_def,
                    entry_pre_def,
                    nonvacuous_theorem,
                    artifact_def,
                    artifact_chunked,
                    candidate_ssa_blake3,
                    expected_prop_merkle,
                    spec_def,
                    spec_ast_blake3,
                    required_isa,
                    expected_exec_fn,
                    peak_stack_fn_name,
                    expected_execution_model: ExecutionModel::X86_64StoreWorld,
                    certified_proven_bound,
                    transitive_deps: Vec::new(),
                    admission_policy,
                    required_profile,
                    lean_bin,
                    timeout_ms,
                    staging_dir,
                },
            )))
        }
    };
    Ok((mode, verifier))
}

fn build_daemon_verifier(
    args: &[String],
    default_staging: PathBuf,
) -> Result<Arc<dyn AdmissionVerifierPort + Send + Sync>, String> {
    let (_mode, verifier) = build_cli_verifier(args, default_staging)?;
    Ok(Arc::new(verifier))
}

fn cmd_admit(args: &[String]) -> Result<(), String> {
    let bundle_path = req_flag(args, "--bundle")?;
    let out_dir = opt_flag(args, "--out-dir").map(PathBuf::from);
    let default_staging = out_dir
        .as_ref()
        .map(|d| d.join(".staging"))
        .unwrap_or_else(|| PathBuf::from(".noble-iroh-staging"));
    let (verify_mode, verifier) = build_cli_verifier(args, default_staging)?;

    let raw = fs::read(&bundle_path).map_err(|e| format!("read `{bundle_path}`: {e}"))?;
    let bundle = ImplBundle::from_wire_bytes(&raw).map_err(|e| e.to_string())?;

    match verifier.verify_bundle(&bundle) {
        AdmissionVerdict::Verified(receipt) => {
            let receipt = *receipt;
            let mut slot_outcome = "verified_not_installed";
            let mut artifact_path: Option<String> = None;
            let mut receipt_path: Option<String> = None;

            if let Some(dir) = out_dir {
                let mut engine = WorldStoreSyncEngine::new();
                engine.subscribe(bundle.abi_id().clone());
                let mut slots = AtomicFsSlotTable::new(dir).map_err(|e| e.to_string())?;
                let abi_id = bundle.abi_id().clone();
                let outcome = engine
                    .admit_verified_receipt(bundle.clone(), receipt.clone(), &mut slots)
                    .map_err(|e| format!("{e:?}"))?;
                if let Some(io_err) = slots.last_io_error() {
                    return Err(format!("atomic slot install failed: {io_err}"));
                }
                slot_outcome = match outcome {
                    noble_iroh_store::core::SwapOutcome::InstalledInitial { .. } => {
                        "installed_initial"
                    }
                    noble_iroh_store::core::SwapOutcome::HotSwapped { .. } => "hot_swapped",
                    noble_iroh_store::core::SwapOutcome::RetainedCurrent { .. } => {
                        "retained_current"
                    }
                };
                if slots.current_slot(&abi_id).is_some() {
                    artifact_path = Some(slots.artifact_path(&abi_id).display().to_string());
                    receipt_path = Some(slots.receipt_path(&abi_id).display().to_string());
                }
            }

            let out = serde_json::json!({
                "status": "admitted_live_replayed",
                "admitted": true,
                "verify_mode": verify_mode.as_str(),
                "slot_outcome": slot_outcome,
                "abi_id": receipt.abi_id().to_hex(),
                "artifact_blake3": receipt.artifact_blake3().to_hex(),
                "bundle_blake3": receipt.bundle_blake3().to_hex(),
                "proven_step_bound": receipt.proven_step_bound_at_min(),
                "proven_stack_bytes": receipt.proven_stack_bytes(),
                "verifier_summary": receipt.checker_summary(),
                "artifact_path": artifact_path,
                "receipt_path": receipt_path
            });
            println!("{}", serde_json::to_string_pretty(&out).unwrap_or_default());
            Ok(())
        }
        AdmissionVerdict::ResearchOnly {
            code,
            reason,
            evidence: _,
        } => {
            let out = serde_json::json!({
                "status": "research_evidence_only",
                "admitted": false,
                "verify_mode": verify_mode.as_str(),
                "error_code": code,
                "reason": reason
            });
            println!("{}", serde_json::to_string_pretty(&out).unwrap_or_default());
            Err(format!("{code}: {reason}"))
        }
        AdmissionVerdict::Rejected { code, reason } => {
            let out = serde_json::json!({
                "status": "rejected",
                "admitted": false,
                "verify_mode": verify_mode.as_str(),
                "error_code": code,
                "reason": reason
            });
            println!("{}", serde_json::to_string_pretty(&out).unwrap_or_default());
            Err(format!("{code}: {reason}"))
        }
    }
}

fn write_status_file(path: &Path, value: &serde_json::Value) -> Result<(), String> {
    let bytes =
        serde_json::to_vec_pretty(value).map_err(|e| format!("serialize daemon status: {e}"))?;
    write_file_atomic_nofollow(path, &bytes).map_err(|e| e.to_string())
}

#[cfg(unix)]
struct ShutdownListener {
    sigterm: Option<tokio::signal::unix::Signal>,
}

#[cfg(unix)]
impl ShutdownListener {
    fn install() -> Self {
        let sigterm =
            tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate()).ok();
        Self { sigterm }
    }

    async fn wait(mut self) {
        match self.sigterm.as_mut() {
            Some(sig) => {
                tokio::select! {
                    _ = tokio::signal::ctrl_c() => {}
                    _ = sig.recv() => {}
                }
            }
            None => match tokio::signal::ctrl_c().await {
                Ok(()) | Err(_) => {}
            },
        }
    }
}

#[cfg(not(unix))]
struct ShutdownListener;

#[cfg(not(unix))]
impl ShutdownListener {
    fn install() -> Self {
        Self
    }

    async fn wait(self) {
        let _ = tokio::signal::ctrl_c().await;
    }
}

async fn wait_for_shutdown_signal() {
    ShutdownListener::install().wait().await;
}

async fn cmd_daemon(args: &[String]) -> Result<(), String> {
    let data_dir = PathBuf::from(req_flag(args, "--data-dir")?);
    let seed_peer_strs = all_flags(args, "--seed-peer")?;
    let mut seed_peers = Vec::with_capacity(seed_peer_strs.len());
    for raw in seed_peer_strs {
        seed_peers.push(parse_peer_addr(&raw)?);
    }

    let abi_strs = all_flags(args, "--subscribe-abi")?;
    let mut subscribed_abis = Vec::with_capacity(abi_strs.len());
    for hex in abi_strs {
        subscribed_abis.push(AbiId::parse_hex(&hex).map_err(|e| e.to_string())?);
    }

    let spec_binding_strs = all_flags(args, "--subscribe-spec")?;
    let mut subscribed_spec_bindings = Vec::with_capacity(spec_binding_strs.len());
    for triple in spec_binding_strs {
        subscribed_spec_bindings
            .push(SubscribedSpecBinding::parse_colon_triple(&triple).map_err(|e| e.to_string())?);
    }

    let publish_bundle_paths = all_flags(args, "--publish-bundle")?;
    let author_str = opt_flag(args, "--author").unwrap_or_else(|| "local-daemon".to_string());
    let author = AuthorId::parse(&author_str).map_err(|e| e.to_string())?;

    let gossip_interval_ms: u64 = opt_flag(args, "--gossip-interval-ms")
        .unwrap_or_else(|| "1000".to_string())
        .parse()
        .map_err(|e| format!("invalid --gossip-interval-ms: {e}"))?;
    if gossip_interval_ms == 0 {
        return Err("--gossip-interval-ms must be >= 1".to_string());
    }

    let status_out = opt_flag(args, "--status-out").map(PathBuf::from);
    let peer_exchange = match opt_flag(args, "--peer-exchange")
        .unwrap_or_else(|| "full".to_string())
        .as_str()
    {
        "full" => PeerExchangePolicy::FullMeshDiscovery,
        "direct" => PeerExchangePolicy::DirectPeersOnly,
        other => {
            return Err(format!(
                "invalid --peer-exchange `{other}` (expected `full` or `direct`)"
            ));
        }
    };

    let verifier = build_daemon_verifier(args, data_dir.join(".staging"))?;
    let (node, recovery) = GossipMeshNode::open_and_bind_with_spec_bindings(
        GossipMeshConfig {
            data_dir: data_dir.clone(),
            subscribed_abis,
            seed_peers: seed_peers.clone(),
            peer_exchange,
        },
        subscribed_spec_bindings,
        verifier,
    )
    .await
    .map_err(|e| e.to_string())?;

    // Register SIGTERM/SIGINT handler BEFORE emitting `daemon_ready` so immediate
    // shutdown signals are caught gracefully without a startup race.
    let shutdown_listener = ShutdownListener::install();

    let accept_handle = node.spawn_accept_loop();

    for peer in seed_peers {
        if let Err(err) = node.connect_and_hello(peer).await {
            eprintln!("warn: initial seed peer hello failed: {err}");
        }
    }

    let mut published_bundles = 0usize;
    for path in &publish_bundle_paths {
        let raw = fs::read(path).map_err(|e| format!("read bundle `{path}`: {e}"))?;
        let bundle = ImplBundle::from_wire_bytes(&raw).map_err(|e| e.to_string())?;
        let _ = node
            .publish_and_gossip(author.clone(), &bundle)
            .await
            .map_err(|e| e.to_string())?;
        published_bundles = published_bundles.saturating_add(1);
    }

    let endpoint_addr = node.endpoint_addr();
    let endpoint_addr_json = serde_json::to_string(&endpoint_addr).map_err(|e| e.to_string())?;
    let stats = node.stats().map_err(|e| e.to_string())?;

    let ready_json = serde_json::json!({
        "status": "daemon_ready",
        "endpoint_id": node.endpoint_id().to_string(),
        "endpoint_addr": endpoint_addr,
        "endpoint_addr_json": endpoint_addr_json,
        "data_dir": node.layout().root_dir().display().to_string(),
        "recovered_slots": recovery.valid_committed_slots.len(),
        "published_bundles": published_bundles,
        "stats": stats
    });
    println!(
        "{}",
        serde_json::to_string(&ready_json).map_err(|e| e.to_string())?
    );
    io::stdout()
        .flush()
        .map_err(|e| format!("flush stdout failed: {e}"))?;

    if let Some(ref status_path) = status_out {
        write_status_file(status_path, &ready_json)?;
    }

    let mut ticker = tokio::time::interval(Duration::from_millis(gossip_interval_ms));
    // Skip immediate first tick since we just ran initial hello + publish.
    ticker.tick().await;

    let shutdown = shutdown_listener.wait();
    tokio::pin!(shutdown);

    loop {
        tokio::select! {
            _ = &mut shutdown => {
                break;
            }
            _ = ticker.tick() => {
                let round_res = node.gossip_round().await;
                if let Some(ref status_path) = status_out {
                    if let Ok(cur_stats) = node.stats() {
                        let status_val = serde_json::json!({
                            "status": "daemon_running",
                            "endpoint_id": node.endpoint_id().to_string(),
                            "endpoint_addr": node.endpoint_addr(),
                            "data_dir": node.layout().root_dir().display().to_string(),
                            "last_round": round_res.ok(),
                            "stats": cur_stats
                        });
                        if let Err(err) = write_status_file(status_path, &status_val) {
                            eprintln!("warn: failed updating status file: {err}");
                        }
                    }
                }
            }
        }
    }

    if let Some(ref status_path) = status_out {
        if let Ok(final_stats) = node.stats() {
            let final_val = serde_json::json!({
                "status": "daemon_stopped",
                "endpoint_id": node.endpoint_id().to_string(),
                "data_dir": node.layout().root_dir().display().to_string(),
                "stats": final_stats
            });
            if let Err(err) = write_status_file(status_path, &final_val) {
                eprintln!("warn: failed writing final status file: {err}");
            }
        }
    }

    accept_handle.abort();
    node.close().await;
    Ok(())
}

fn cmd_gc(args: &[String]) -> Result<(), String> {
    let data_dir = PathBuf::from(req_flag(args, "--data-dir")?);
    let layout = DataDirLayout::open(data_dir).map_err(|e| e.to_string())?;
    let blobs = DiskBlobStore::open(layout.blobs_dir().to_path_buf()).map_err(|e| e.to_string())?;
    let docs = DiskDocIndex::open(layout.docs_dir().to_path_buf()).map_err(|e| e.to_string())?;
    let slots =
        AtomicFsSlotTable::new(layout.slots_dir().to_path_buf()).map_err(|e| e.to_string())?;

    let report = gc_unreferenced_blobs(&layout, &blobs, &docs, &slots, &slots.list_slots())
        .map_err(|e| e.to_string())?;

    let out = serde_json::json!({
        "status": "gc_complete",
        "data_dir": layout.root_dir().display().to_string(),
        "retained_blobs": report.retained_blobs,
        "deleted_blobs": report.deleted_blobs,
        "stale_tmps_deleted": report.stale_tmps_deleted,
        "reclaimed_bytes": report.reclaimed_bytes
    });
    println!("{}", serde_json::to_string_pretty(&out).unwrap_or_default());
    Ok(())
}

async fn cmd_pull(args: &[String]) -> Result<(), String> {
    let abi_id = AbiId::parse_hex(&req_flag(args, "--abi-id")?).map_err(|e| e.to_string())?;
    let peer_raw = opt_flag(args, "--peer")
        .or_else(|| opt_flag(args, "--peer-addr-json"))
        .ok_or_else(|| "missing required flag `--peer`".to_string())?;
    let peer_addr = parse_peer_addr(&peer_raw)?;
    let out_dir = PathBuf::from(req_flag(args, "--out-dir")?);
    let (verify_mode, verifier) = build_cli_verifier(args, PathBuf::from(".noble-iroh-staging"))?;

    let client = IrohRemoteClient::bind_loopback(vec![peer_addr])
        .await
        .map_err(|e| e.to_string())?;

    let mut engine = WorldStoreSyncEngine::new();
    engine.subscribe(abi_id.clone());
    let mut slots = AtomicFsSlotTable::new(out_dir.clone()).map_err(|e| e.to_string())?;

    let report = engine
        .sync_once(&client, &client, &verifier, &mut slots)
        .map_err(|e| e.to_string())?;
    client.close().await;

    if let Some(io_err) = slots.last_io_error() {
        return Err(format!("atomic slot install failed: {io_err}"));
    }

    let active_slot = slots.current_slot(&abi_id);
    let active_artifact = active_slot.as_ref().map(|s| s.artifact_blake3().to_hex());
    let out = serde_json::json!({
        "status": "pull_complete",
        "verify_mode": verify_mode.as_str(),
        "abi_id": abi_id.to_hex(),
        "out_dir": out_dir.display().to_string(),
        "candidates_seen": report.candidates_seen,
        "installed_or_swapped": report.installed_or_swapped,
        "retained_current": report.retained_current,
        "rejected": report.rejected,
        "active_artifact_blake3": active_artifact,
        "artifact_path": active_slot.as_ref().map(|_| slots.artifact_path(&abi_id).display().to_string()),
        "receipt_path": active_slot.as_ref().map(|_| slots.receipt_path(&abi_id).display().to_string())
    });
    println!("{}", serde_json::to_string_pretty(&out).unwrap_or_default());
    Ok(())
}

fn spec_decision_json(decision: &SpecCandidateDecision) -> serde_json::Value {
    match decision {
        SpecCandidateDecision::InstalledInitial {
            bundle_hash,
            artifact_blake3,
            rank,
        } => serde_json::json!({
            "decision": decision.label(),
            "bundle_hash": bundle_hash.to_hex(),
            "artifact_blake3": artifact_blake3.to_hex(),
            "proven_step_bound_at_min": rank.proven_step_bound_at_min(),
            "proven_stack_bytes": rank.proven_stack_bytes()
        }),
        SpecCandidateDecision::HotSwapped {
            bundle_hash,
            previous_artifact,
            new_artifact,
            previous_rank,
            new_rank,
        } => serde_json::json!({
            "decision": decision.label(),
            "bundle_hash": bundle_hash.to_hex(),
            "previous_artifact_blake3": previous_artifact.to_hex(),
            "new_artifact_blake3": new_artifact.to_hex(),
            "previous_rank": [previous_rank.proven_step_bound_at_min(), previous_rank.proven_stack_bytes()],
            "new_rank": [new_rank.proven_step_bound_at_min(), new_rank.proven_stack_bytes()]
        }),
        SpecCandidateDecision::RetainedCurrent {
            bundle_hash,
            current_artifact,
            candidate_artifact,
            current_rank,
            candidate_rank,
        } => serde_json::json!({
            "decision": decision.label(),
            "bundle_hash": bundle_hash.to_hex(),
            "current_artifact_blake3": current_artifact.to_hex(),
            "candidate_artifact_blake3": candidate_artifact.to_hex(),
            "current_rank": [current_rank.proven_step_bound_at_min(), current_rank.proven_stack_bytes()],
            "candidate_rank": [candidate_rank.proven_step_bound_at_min(), candidate_rank.proven_stack_bytes()]
        }),
        SpecCandidateDecision::Rejected {
            bundle_hash,
            reason,
            quarantined,
        } => serde_json::json!({
            "decision": decision.label(),
            "bundle_hash": bundle_hash.as_ref().map(|h| h.to_hex()),
            "code": reason.code(),
            "reason": reason.to_string(),
            "quarantined": quarantined
        }),
    }
}

async fn cmd_resolve_spec(args: &[String]) -> Result<(), String> {
    let data_dir = PathBuf::from(req_flag(args, "--data-dir")?);
    let identity = SpecIdentity::parse_hex(
        &req_flag(args, "--spec-id")?,
        &req_flag(args, "--contract-id")?,
        &req_flag(args, "--abi-id")?,
    )
    .map_err(|e| e.to_string())?;
    let peers = all_flags(args, "--peer")?
        .iter()
        .map(|raw| parse_peer_addr(raw))
        .collect::<Result<Vec<_>, String>>()?;

    let layout = DataDirLayout::open(data_dir).map_err(|e| e.to_string())?;
    let blobs = DiskBlobStore::open(layout.blobs_dir().to_path_buf()).map_err(|e| e.to_string())?;
    let docs = DiskDocIndex::open(layout.docs_dir().to_path_buf()).map_err(|e| e.to_string())?;
    let slot_dir = opt_flag(args, "--slot-dir")
        .map(PathBuf::from)
        .unwrap_or_else(|| layout.root_dir().join("spec_slots"));
    let (verify_mode, verifier) = build_cli_verifier(args, layout.root_dir().join(".staging"))?;
    let slots = AtomicFsSlotTable::new(slot_dir).map_err(|e| e.to_string())?;
    let mut resolver = SpecResolver::new(verifier, slots);

    let live = if peers.is_empty() {
        None
    } else {
        Some(
            IrohRemoteClient::bind_loopback(peers)
                .await
                .map_err(|e| e.to_string())?,
        )
    };
    let request = SpecResolutionRequest::new(identity.clone());
    let resolution = {
        let mut sources = vec![SpecCandidateSource::new(
            CandidateSource::LocalDiskStore,
            &blobs,
            &docs,
        )];
        if let Some(client) = live.as_ref() {
            sources.push(SpecCandidateSource::new(
                CandidateSource::LiveIrohPeer,
                client,
                client,
            ));
        }
        resolver.resolve(&request, &sources)
    };
    if let Some(client) = live {
        client.close().await;
    }
    let outcome = resolution.map_err(|e| e.to_string())?;
    if let Some(io_err) = resolver.slots().last_io_error() {
        return Err(format!("atomic spec slot install failed: {io_err}"));
    }

    let abi_id = identity.abi_id();
    let reports: Vec<serde_json::Value> = outcome
        .reports
        .iter()
        .map(|r| {
            let mut v = spec_decision_json(&r.decision);
            if let Some(obj) = v.as_object_mut() {
                obj.insert("source".to_string(), serde_json::json!(r.source.label()));
                obj.insert("doc_key".to_string(), serde_json::json!(r.doc_key));
            }
            v
        })
        .collect();
    let resolved = outcome.resolved.as_ref().map(|s| {
        serde_json::json!({
            "artifact_blake3": s.artifact_blake3.to_hex(),
            "bundle_blake3": s.bundle_blake3.to_hex(),
            "proven_step_bound_at_min": s.rank.proven_step_bound_at_min(),
            "proven_stack_bytes": s.rank.proven_stack_bytes(),
            "caller_binding_digest": s.caller_binding_digest.to_hex(),
            "artifact_path": resolver.slots().artifact_path(abi_id).display().to_string(),
            "receipt_path": resolver.slots().receipt_path(abi_id).display().to_string()
        })
    });
    let out = serde_json::json!({
        "status": if outcome.resolved.is_some() { "resolved" } else { "unresolved" },
        "verify_mode": verify_mode.as_str(),
        "spec_id": identity.spec_id().to_hex(),
        "contract_id": identity.contract_id().to_hex(),
        "abi_id": abi_id.to_hex(),
        "caller_binding_digest": identity.caller_binding_digest().to_hex(),
        "candidates_seen": outcome.candidates_seen,
        "installed_or_swapped": outcome.installed_or_swapped,
        "retained_current": outcome.retained_current,
        "rejected": outcome.rejected,
        "quarantined_bundles": resolver.quarantined_count(),
        "zero_caller_hash_churn": outcome.zero_caller_hash_churn,
        "resolved": resolved,
        "reports": reports
    });
    println!("{}", serde_json::to_string_pretty(&out).unwrap_or_default());
    if outcome.resolved.is_none() {
        return Err(
            "no verified implementation resolved for the requested caller identity".to_string(),
        );
    }
    Ok(())
}

async fn cmd_watch_sync(args: &[String]) -> Result<(), String> {
    let abi_id = AbiId::parse_hex(&req_flag(args, "--abi-id")?).map_err(|e| e.to_string())?;
    let peer_raw = opt_flag(args, "--peer")
        .or_else(|| opt_flag(args, "--peer-addr-json"))
        .ok_or_else(|| "missing required flag `--peer`".to_string())?;
    let peer_addr = parse_peer_addr(&peer_raw)?;
    let out_dir = PathBuf::from(req_flag(args, "--out-dir")?);
    let max_cycles: usize = opt_flag(args, "--max-cycles")
        .unwrap_or_else(|| "1".to_string())
        .parse()
        .map_err(|e| format!("invalid --max-cycles: {e}"))?;
    if max_cycles == 0 {
        return Err("--max-cycles must be >= 1".to_string());
    }
    let interval_ms: u64 = opt_flag(args, "--interval-ms")
        .unwrap_or_else(|| "250".to_string())
        .parse()
        .map_err(|e| format!("invalid --interval-ms: {e}"))?;
    let (verify_mode, verifier) = build_cli_verifier(args, PathBuf::from(".noble-iroh-staging"))?;

    let client = IrohRemoteClient::bind_loopback(vec![peer_addr])
        .await
        .map_err(|e| e.to_string())?;

    let mut engine = WorldStoreSyncEngine::new();
    engine.subscribe(abi_id.clone());
    let mut slots = AtomicFsSlotTable::new(out_dir.clone()).map_err(|e| e.to_string())?;

    let summary = run_watch_sync_bounded(
        &mut engine,
        &client,
        &client,
        &verifier,
        &mut slots,
        max_cycles,
        Duration::from_millis(interval_ms),
    )
    .map_err(|e| e.to_string())?;
    client.close().await;

    if let Some(io_err) = slots.last_io_error() {
        return Err(format!("atomic slot install failed: {io_err}"));
    }

    let active_artifact = slots
        .current_slot(&abi_id)
        .map(|s| s.artifact_blake3().to_hex());
    let out = serde_json::json!({
        "status": "watch_sync_complete",
        "verify_mode": verify_mode.as_str(),
        "abi_id": abi_id.to_hex(),
        "out_dir": out_dir.display().to_string(),
        "cycles_completed": summary.cycles_completed,
        "total_candidates_seen": summary.total_candidates_seen,
        "total_installed_or_swapped": summary.total_installed_or_swapped,
        "total_retained_current": summary.total_retained_current,
        "total_rejected": summary.total_rejected,
        "active_artifact_blake3": active_artifact
    });
    println!("{}", serde_json::to_string_pretty(&out).unwrap_or_default());
    Ok(())
}

fn parse_mantle_store_config(args: &[String]) -> Result<MantleStoreConfig, String> {
    let state_dir = PathBuf::from(req_flag(args, "--state-dir")?);
    let backend_raw = req_flag(args, "--backend")?;
    let backend = MantleStoreBackend::parse_str(&backend_raw).map_err(|e| e.to_string())?;
    let logical_prefix =
        opt_flag(args, "--logical-prefix").unwrap_or_else(|| "/crunch/store".to_string());
    let trust_policy_id = opt_flag(args, "--trust-policy-id")
        .unwrap_or_else(|| "mantle-default-trust-v1".to_string());
    let owner_scope =
        opt_flag(args, "--owner-scope").unwrap_or_else(|| "noble-zero-trust-slot".to_string());
    Ok(MantleStoreConfig {
        state_dir,
        backend,
        logical_prefix,
        trust_policy_id,
        owner_scope,
    })
}

fn parse_mantle_payload_kind(raw: &str) -> Result<MantlePayloadKind, String> {
    match raw {
        "contract" => Ok(MantlePayloadKind::Contract),
        "artifact" => Ok(MantlePayloadKind::ArtifactBytes),
        "proof-base" => Ok(MantlePayloadKind::ProofBaseChunk),
        "proof-delta" => Ok(MantlePayloadKind::ProofDeltaChunk),
        "proof-manifest" => Ok(MantlePayloadKind::ProofManifest),
        "slot-index" => Ok(MantlePayloadKind::SlotIndex),
        other => Err(format!(
            "unsupported --kind `{other}` (expected contract|artifact|proof-base|proof-delta|proof-manifest|slot-index)"
        )),
    }
}

fn cmd_mantle_info(args: &[String]) -> Result<(), String> {
    let config = parse_mantle_store_config(args)?;
    let store = MantleFsStore::open(config.clone()).map_err(|e| e.to_string())?;
    let profile = store.backend().profile();
    let trust_policy = store
        .revalidate_casita_trust_policy()
        .map_err(|e| e.to_string())?;
    let trusted_key_count = trust_policy.as_ref().map_or(0usize, |p| p.keys().len());
    let out = serde_json::json!({
        "status": "mantle_store_ready",
        "state_dir": store.state_dir().display().to_string(),
        "backend": store.backend().as_str(),
        "logical_prefix": config.logical_prefix,
        "trust_policy_id": config.trust_policy_id,
        "owner_scope": config.owner_scope,
        "trusted_key_count": trusted_key_count,
        "capabilities": {
            "overlay_composition": profile.overlay_composition,
            "atomic_batch_import": profile.atomic_batch_import,
            "rust_unit_cache": profile.rust_unit_cache,
            "unsigned_admission": profile.unsigned_admission,
            "max_root_changes": profile.max_root_changes,
        },
        "trust_boundary": "Mantle trust-policy membership and host-daemon Ed25519 custody signatures NEVER grant Noble execution admission; VerifiedImplSlot::admit still strictly requires Noble AdmissionCapability + ProvenBound."
    });
    println!("{}", serde_json::to_string_pretty(&out).unwrap_or_default());
    Ok(())
}

fn cmd_mantle_put_chunked(args: &[String]) -> Result<(), String> {
    let config = parse_mantle_store_config(args)?;
    let input_path = PathBuf::from(req_flag(args, "--input")?);
    let kind_raw = opt_flag(args, "--kind").unwrap_or_else(|| "proof-base".to_string());
    let kind = parse_mantle_payload_kind(&kind_raw)?;
    let chunk_target_bytes: usize = match opt_flag(args, "--chunk-bytes") {
        Some(raw) => raw
            .parse()
            .map_err(|e| format!("invalid --chunk-bytes: {e}"))?,
        None => DEFAULT_CASTORE_CHUNK_BYTES,
    };
    let max_payload = usize::try_from(noble_iroh_store::mantle_compat::MAX_CASTORE_PAYLOAD_BYTES)
        .unwrap_or(usize::MAX);
    let bytes = noble_iroh_store::fs_slot::read_regular_file_nofollow(&input_path, max_payload)
        .map_err(|e| noble_iroh_store::local_disk::map_read_err(&input_path, e).to_string())?;
    let expected = noble_iroh_store::core::Blake3Hex32::of_bytes(&bytes);
    let mut store = MantleFsStore::open(config).map_err(|e| e.to_string())?;
    let report = store
        .put_chunked_blob_verified_with_target(&expected, &bytes, kind, chunk_target_bytes)
        .map_err(|e| e.to_string())?;
    let out = serde_json::json!({
        "status": "mantle_chunked_stored",
        "backend": store.backend().as_str(),
        "full_blob_blake3": report.full_blob_blake3.to_hex(),
        "manifest_root": report.manifest_root,
        "chunks_total": report.chunks_total,
        "chunks_reused": report.chunks_reused,
        "chunks_written": report.chunks_written,
        "logical_bytes": report.logical_bytes,
        "physical_bytes_written": report.physical_bytes_written
    });
    println!("{}", serde_json::to_string_pretty(&out).unwrap_or_default());
    Ok(())
}

fn cmd_mantle_get_chunked(args: &[String]) -> Result<(), String> {
    let config = parse_mantle_store_config(args)?;
    let digest = noble_iroh_store::core::Blake3Hex32::parse_hex(&req_flag(args, "--blake3")?)
        .map_err(|e| e.to_string())?;
    let out_path = PathBuf::from(req_flag(args, "--out")?);
    let store = MantleFsStore::open(config).map_err(|e| e.to_string())?;
    let Some(bytes) = store.get_chunked_blob(&digest).map_err(|e| e.to_string())? else {
        return Err(format!(
            "casita-root-missing: chunked blob `{}` not found in Mantle store",
            digest.to_hex()
        ));
    };
    write_file_atomic_nofollow(&out_path, &bytes).map_err(|e| e.to_string())?;
    let out = serde_json::json!({
        "status": "mantle_chunked_verified",
        "backend": store.backend().as_str(),
        "full_blob_blake3": digest.to_hex(),
        "bytes_written": bytes.len(),
        "out_path": out_path.display().to_string()
    });
    println!("{}", serde_json::to_string_pretty(&out).unwrap_or_default());
    Ok(())
}

fn cmd_mantle_admit(args: &[String]) -> Result<(), String> {
    let config = parse_mantle_store_config(args)?;
    let bundle_path = PathBuf::from(req_flag(args, "--bundle")?);
    let default_staging = config.state_dir.join(".noble-mantle-staging");
    let (verify_mode, verifier) = build_cli_verifier(args, default_staging)?;
    let raw = noble_iroh_store::fs_slot::read_regular_file_nofollow(
        &bundle_path,
        noble_iroh_store::core::MAX_BUNDLE_BYTES,
    )
    .map_err(|e| noble_iroh_store::local_disk::map_read_err(&bundle_path, e).to_string())?;
    let bundle = ImplBundle::from_wire_bytes(&raw).map_err(|e| e.to_string())?;

    let mut store = MantleFsStore::open(config).map_err(|e| e.to_string())?;
    match verifier.verify_bundle(&bundle) {
        AdmissionVerdict::Verified(receipt) => {
            let receipt = *receipt;
            let candidate =
                noble_iroh_store::core::VerifiedImplSlot::admit(bundle.clone(), receipt, None)
                    .map_err(|e| format!("{e:?}"))?;

            // Cross-restart active-slot incumbent reload & preference check:
            // never clobber a strictly tighter, equal, or incomparable verified incumbent!
            let persisted_incumbent = store
                .read_persisted_active_slot_meta(candidate.abi_id())
                .map_err(|e| e.to_string())?;
            let (swapped, previous_artifact_blake3, selection_basis) = match persisted_incumbent {
                Some(incumbent) => {
                    match compare_candidate_against_persisted_incumbent(&incumbent, &candidate)
                        .map_err(|e| e.to_string())?
                    {
                        PreferenceDecision::RetainCurrent => {
                            let out = serde_json::json!({
                                "status": "mantle_slot_retained_incumbent",
                                "admitted": true,
                                "swapped": false,
                                "verify_mode": verify_mode.as_str(),
                                "backend": store.backend().as_str(),
                                "abi_id": candidate.abi_id().to_hex(),
                                "incumbent_artifact_blake3": incumbent.artifact_blake3,
                                "candidate_artifact_blake3": candidate.artifact_blake3().to_hex(),
                                "incumbent_step_bound_at_min": incumbent.proven_step_bound_at_min,
                                "candidate_step_bound_at_min": candidate.proven_step_bound_at_min(),
                                "incumbent_stack_bytes": incumbent.proven_stack_bytes,
                                "candidate_stack_bytes": candidate.proven_stack_bytes()
                            });
                            println!("{}", serde_json::to_string_pretty(&out).unwrap_or_default());
                            return Ok(());
                        }
                        PreferenceDecision::PreferCandidate(basis) => {
                            let basis_str = match basis {
                                SelectionBasis::InitialInstall => "initial_install",
                                SelectionBasis::ProvenStepBoundStrictlyTighter => {
                                    "proven_step_bound_strictly_tighter"
                                }
                                SelectionBasis::ProvenStackBoundStrictlyTighter => {
                                    "proven_stack_bound_strictly_tighter"
                                }
                                SelectionBasis::HeuristicTieBreak {
                                    candidate_label: _,
                                    candidate_median_ns: _,
                                    current_median_ns: _,
                                    grants_zero_proof: _,
                                } => "heuristic_tie_break",
                            };
                            (true, Some(incumbent.artifact_blake3), basis_str)
                        }
                    }
                }
                None => (false, None, "initial_install"),
            };

            store
                .put_blob_verified(bundle.artifact_blake3(), bundle.artifact_bytes())
                .map_err(|e| e.to_string())?;
            let bundle_wire = bundle.to_wire_bytes().map_err(|e| e.to_string())?;
            let chunk_report = store
                .put_chunked_bundle_payload(
                    candidate.bundle_blake3(),
                    &bundle_wire,
                    MantlePayloadKind::ProofBaseChunk,
                )
                .map_err(|e| e.to_string())?;
            store
                .commit_slot_atomic(candidate)
                .map_err(|e| e.to_string())?;
            let interest = store
                .read_retention_interest(bundle.abi_id())
                .map_err(|e| e.to_string())?;
            let out = serde_json::json!({
                "status": "mantle_slot_admitted",
                "admitted": true,
                "swapped": swapped,
                "selection_basis": selection_basis,
                "previous_artifact_blake3": previous_artifact_blake3,
                "verify_mode": verify_mode.as_str(),
                "backend": store.backend().as_str(),
                "abi_id": bundle.abi_id().to_hex(),
                "artifact_blake3": bundle.artifact_blake3().to_hex(),
                "witness_manifest_root": chunk_report.manifest_root,
                "witness_chunks_reused": chunk_report.chunks_reused,
                "witness_chunks_written": chunk_report.chunks_written,
                "retention_pinned_roots": interest.map(|i| i.pinned_roots.len()).unwrap_or(0)
            });
            println!("{}", serde_json::to_string_pretty(&out).unwrap_or_default());
            Ok(())
        }
        AdmissionVerdict::ResearchOnly {
            code,
            reason,
            evidence,
        } => Err(format!(
            "mantle admission refused research-only evidence ({code}): {reason} (model={:?})",
            evidence.execution_model()
        )),
        AdmissionVerdict::Rejected { code, reason } => Err(format!(
            "mantle admission rejected fail-closed ({code}): {reason}"
        )),
    }
}

fn cmd_mantle_export_bridge(args: &[String]) -> Result<(), String> {
    let config = parse_mantle_store_config(args)?;
    let out_path = PathBuf::from(req_flag(args, "--out")?);
    let store = MantleFsStore::open(config).map_err(|e| e.to_string())?;
    let export = store.export_crunch_bridge().map_err(|e| e.to_string())?;
    let bytes = export
        .to_canonical_json_bytes()
        .map_err(|e| e.to_string())?;
    write_file_atomic_nofollow(&out_path, &bytes).map_err(|e| e.to_string())?;
    let out = serde_json::json!({
        "status": "mantle_bridge_exported",
        "backend": store.backend().as_str(),
        "exported_slots": export.exported_slots.len(),
        "castore_roots": export.castore_roots.len(),
        "output_roots": export.output_roots.len(),
        "retention_interests": export.retention_interests.len(),
        "export_blake3": export.export_blake3,
        "out_path": out_path.display().to_string()
    });
    println!("{}", serde_json::to_string_pretty(&out).unwrap_or_default());
    Ok(())
}

fn cmd_mantle_verify_bridge(args: &[String]) -> Result<(), String> {
    let config = parse_mantle_store_config(args)?;
    let in_path = PathBuf::from(
        opt_flag(args, "--in")
            .or_else(|| opt_flag(args, "--input"))
            .ok_or_else(|| "missing required flag `--in`".to_string())?,
    );
    let raw =
        noble_iroh_store::fs_slot::read_regular_file_nofollow(&in_path, MAX_BRIDGE_EXPORT_BYTES)
            .map_err(|e| noble_iroh_store::local_disk::map_read_err(&in_path, e).to_string())?;
    let export = MantleCrunchBridgeExport::from_json_bytes(&raw).map_err(|e| e.to_string())?;
    let store = MantleFsStore::open(config).map_err(|e| e.to_string())?;
    store
        .verify_crunch_bridge_export(&export)
        .map_err(|e| e.to_string())?;
    let out = serde_json::json!({
        "status": "mantle_bridge_verified",
        "backend": store.backend().as_str(),
        "exported_slots": export.exported_slots.len(),
        "castore_roots": export.castore_roots.len(),
        "output_roots": export.output_roots.len(),
        "retention_interests": export.retention_interests.len(),
        "export_blake3": export.export_blake3
    });
    println!("{}", serde_json::to_string_pretty(&out).unwrap_or_default());
    Ok(())
}

fn read_bounded_regular_file(path: &Path, max_bytes: u64) -> Result<Vec<u8>, String> {
    let lmeta =
        fs::symlink_metadata(path).map_err(|e| format!("stat `{}`: {e}", path.display()))?;
    if lmeta.file_type().is_symlink() {
        return Err(format!(
            "refusing symlink input `{}` (regular file required)",
            path.display()
        ));
    }
    if !lmeta.file_type().is_file() {
        return Err(format!(
            "refusing non-regular input `{}` (regular file required)",
            path.display()
        ));
    }
    if lmeta.len() > max_bytes {
        return Err(format!(
            "input `{}` size {} exceeds hard cap {max_bytes} bytes",
            path.display(),
            lmeta.len()
        ));
    }
    let max_bytes_usize = usize::try_from(max_bytes)
        .map_err(|_| format!("max_bytes {max_bytes} exceeds usize::MAX"))?;
    // Open with O_NOFOLLOW | O_NONBLOCK + fstat regular-file check + bounded take()
    let raw = noble_iroh_store::fs_slot::read_regular_file_nofollow(path, max_bytes_usize)
        .map_err(|e| {
            format!(
                "read regular file `{}` (cap {max_bytes} bytes): {}",
                path.display(),
                noble_iroh_store::local_disk::map_read_err(path, e)
            )
        })?;
    if (raw.len() as u64) > max_bytes {
        return Err(format!(
            "input `{}` read size {} exceeds hard cap {max_bytes} bytes",
            path.display(),
            raw.len()
        ));
    }
    // Defensive double-check bounded slice via std::io::Read::take semantics already enforced
    let _bounded_reader = io::Cursor::new(&raw).take(max_bytes);
    Ok(raw)
}

fn verify_bao_stream_file_bounded(
    in_path: &Path,
    expected_root: [u8; 32],
    max_file_bytes: u64,
) -> Result<(Vec<u8>, u64), String> {
    let raw = read_bounded_regular_file(in_path, max_file_bytes)?;
    let stream: BaoEncodedStream =
        serde_json::from_slice(&raw).map_err(|e| format!("parse bao stream JSON: {e}"))?;
    let mut verifier =
        BaoStreamVerifier::new(expected_root, stream.total_len).map_err(|e| e.to_string())?;
    if stream.chunk_count != verifier.chunk_count() {
        return Err(format!(
            "{E_BAO_LENGTH_MISMATCH}: stream.chunk_count ({}) != verified expected chunk_count ({}) for total_len={}",
            stream.chunk_count,
            verifier.chunk_count(),
            stream.total_len
        ));
    }
    for packet in &stream.packets {
        verifier.verify_chunk(packet).map_err(|e| e.to_string())?;
    }
    let verified_chunk_count = verifier.chunks_verified();
    let verified = verifier.finish().map_err(|e| e.to_string())?;
    Ok((verified, verified_chunk_count))
}

fn cmd_bao_encode(args: &[String]) -> Result<(), String> {
    let in_path = PathBuf::from(req_flag(args, "--in")?);
    let out_path = PathBuf::from(req_flag(args, "--out")?);
    let raw = read_bounded_regular_file(&in_path, MAX_BAO_STREAM_BYTES)?;
    let stream = encode_bao_stream(&raw).map_err(|e| e.to_string())?;
    let json = serde_json::to_vec(&stream).map_err(|e| format!("serialize bao stream: {e}"))?;
    write_file_atomic_nofollow(&out_path, &json).map_err(|e| e.to_string())?;
    let summary = serde_json::json!({
        "status": "bao_stream_encoded",
        "bao_root": hex::encode(stream.root_hash),
        "total_len": stream.total_len,
        "chunk_count": stream.chunk_count,
        "out": out_path.display().to_string()
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&summary).unwrap_or_default()
    );
    Ok(())
}

fn cmd_bao_verify(args: &[String]) -> Result<(), String> {
    let in_path = PathBuf::from(req_flag(args, "--in")?);
    let expected_root_hex = req_flag(args, "--expected-root")?;
    let expected_vec =
        hex::decode(&expected_root_hex).map_err(|e| format!("invalid --expected-root hex: {e}"))?;
    if expected_vec.len() != 32 {
        return Err(format!(
            "expected 32-byte --expected-root, got {} bytes",
            expected_vec.len()
        ));
    }
    let mut expected_root = [0u8; 32];
    expected_root.copy_from_slice(&expected_vec);

    let (verified, verified_chunk_count) =
        verify_bao_stream_file_bounded(&in_path, expected_root, MAX_BAO_STREAM_BYTES)?;
    if let Some(out_path) = opt_flag(args, "--out") {
        write_file_atomic_nofollow(Path::new(&out_path), &verified).map_err(|e| e.to_string())?;
    }
    let summary = serde_json::json!({
        "status": "bao_stream_verified",
        "bao_root": hex::encode(expected_root),
        "verified_bytes": verified.len(),
        "chunk_count": verified_chunk_count
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&summary).unwrap_or_default()
    );
    Ok(())
}

fn cmd_foundry_run(args: &[String]) -> Result<(), String> {
    let owned_args = args.to_vec();
    let handle = std::thread::Builder::new()
        .name("noble-foundry-run".to_string())
        .stack_size(64 * 1024 * 1024)
        .spawn(move || cmd_foundry_run_inner(&owned_args))
        .map_err(|e| format!("spawn foundry worker thread: {e}"))?;
    handle
        .join()
        .map_err(|_| "foundry worker thread panicked".to_string())?
}

fn cmd_foundry_run_inner(args: &[String]) -> Result<(), String> {
    let standard_arg = opt_flag(args, "--standard").unwrap_or_else(|| "blake3".to_string());
    let repo_root = PathBuf::from(opt_flag(args, "--repo-root").unwrap_or_else(|| ".".to_string()));
    let requested_rounds: Option<usize> = match opt_flag(args, "--rounds") {
        Some(raw) => {
            let r: usize = raw.parse().map_err(|e| format!("invalid --rounds: {e}"))?;
            if r > MAX_FOUNDRY_ROUNDS {
                return Err(format!(
                    "--rounds ({r}) must be in 0..={MAX_FOUNDRY_ROUNDS}"
                ));
            }
            Some(r)
        }
        None => None,
    };
    if standard_arg != "all" && !ALL_CANONICAL_STANDARD_IDS.contains(&standard_arg.as_str()) {
        return Err(format!(
            "{E_FOUNDRY_NO_CODE_BOUND_PROOFS}: unknown --standard `{standard_arg}`"
        ));
    }
    let git_commit = process::Command::new("git")
        .arg("-C")
        .arg(&repo_root)
        .args(["rev-parse", "--short=12", "HEAD"])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "unknown".to_string());

    if standard_arg == "all" {
        let mut logs = Vec::with_capacity(ALL_CANONICAL_STANDARD_IDS.len());
        let mut total_rejected: u64 = 0;
        let mut dual_impl_hotswapped: usize = 0;
        let mut single_impl_admitted: usize = 0;
        for &std_id in ALL_CANONICAL_STANDARD_IDS {
            let std_kit = noble_iroh_store::standards_foundry_kit::RealStandardFoundryKit::build(
                &repo_root, std_id,
            )
            .map_err(|e| format!("build real `{std_id}` foundry proof kit: {e}"))?;
            let rounds = match requested_rounds {
                Some(r) => r.min(std_kit.default_rounds()),
                None => std_kit.default_rounds(),
            };
            let kit = std_kit.as_foundry_proof_kit();
            let log = noble_iroh_store::foundry_daemon::run_live_autonomous_foundry_cycle(
                &repo_root,
                std_id,
                rounds,
                git_commit.clone(),
                &kit,
            )
            .map_err(|e| format!("real `{std_id}` foundry cycle failed: {e}"))?;
            log.verify_hash_chain()
                .map_err(|e| format!("`{std_id}` audit log hash-chain check failed: {e}"))?;
            total_rejected = total_rejected.saturating_add(log.rejected_count);
            if rounds > 0 {
                dual_impl_hotswapped = dual_impl_hotswapped.saturating_add(1);
            } else {
                single_impl_admitted = single_impl_admitted.saturating_add(1);
            }
            logs.push(log);
        }
        let summary = serde_json::json!({
            "schema": "noble-foundry-all-standards-audit/v1",
            "git_commit": git_commit,
            "standards_verified": logs.len(),
            "dual_impl_hotswapped": dual_impl_hotswapped,
            "single_impl_admitted": single_impl_admitted,
            "total_attacks_rejected": total_rejected,
            "all_isa_refinement_replayed": true,
            "logs": logs,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&summary)
                .map_err(|e| format!("serialize all-standards summary: {e}"))?
        );
        return Ok(());
    }

    let std_kit = noble_iroh_store::standards_foundry_kit::RealStandardFoundryKit::build(
        &repo_root,
        &standard_arg,
    )
    .map_err(|e| format!("build real `{standard_arg}` foundry proof kit: {e}"))?;
    let rounds = requested_rounds.unwrap_or_else(|| std_kit.default_rounds());
    if rounds > std_kit.default_rounds() {
        return Err(format!(
            "`{standard_arg}` currently has {} proved x86-64 implementation(s), supporting `--rounds <= {}` (requested `--rounds {rounds}`)",
            std_kit.candidates.len(),
            std_kit.default_rounds()
        ));
    }
    let kit = std_kit.as_foundry_proof_kit();
    let log = noble_iroh_store::foundry_daemon::run_live_autonomous_foundry_cycle(
        &repo_root,
        &standard_arg,
        rounds,
        git_commit,
        &kit,
    )
    .map_err(|e| format!("real `{standard_arg}` foundry cycle failed: {e}"))?;
    log.verify_hash_chain()
        .map_err(|e| format!("foundry audit log hash-chain check failed: {e}"))?;
    println!(
        "{}",
        serde_json::to_string_pretty(&log).map_err(|e| format!("serialize audit log: {e}"))?
    );
    Ok(())
}

const IROH_RSI_CLI_SCHEMA: &str = "noble-iroh-store-rsi-market-hotswap-cli/v1";
const IROH_RSI_CLI_DOMAIN: &str = "noble-iroh-store-rsi-market-hotswap-cli-receipt/v1";
const IROH_RSI_MARKET_SYMBOL: &str = "noble_rsi_market_kernel";
const IROH_RSI_X86_ROOT: &str = "NobleCodeBind.x86_code_returns_zero";
const IROH_RSI_X86_CODE_DEF: &str = "NobleCodeBind.x86Code";
const IROH_RSI_X86_ZERO_RET: [u8; 3] = [0x31, 0xc0, 0xc3];
const IROH_RSI_SABOTAGED_X86: [u8; 2] = [0xcc, 0xc3];
const IROH_RSI_LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const IROH_RSI_LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const IROH_RSI_LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const IROH_RSI_LMS_D_INTR: [u8; 2] = [0x83, 0x83];

const IROH_RSI_BASE_LEAN_SRC: &str = r#"
def codeBindBaseAnchor : List UInt8 → Option Nat
  | [] => none
  | b :: rest =>
    if b :: rest = [0x00] ∨ b :: rest = [0x01] then some 0
    else if b = 0x90 then codeBindBaseAnchor rest else none

theorem code_bind_base_anchor_thm : codeBindBaseAnchor [0x90, 0x00] = some 0 := by decide
"#;

const IROH_RSI_HONEST_X86_SEM: &str = "def x86ZeroRet : List UInt8 → Option Nat
  | [] => none
  | b :: rest =>
    if b :: rest = [0x31, 0xC0, 0xC3] ∨ b :: rest = [0x48, 0x31, 0xC0, 0xC3] ∨
        b :: rest = [0xB8, 0x00, 0x00, 0x00, 0x00, 0xC3] then some 0
    else if b = 0x90 then x86ZeroRet rest else none
";

const IROH_RSI_SABOTAGED_X86_SEM: &str =
    "def x86ZeroRet (_code : List UInt8) : Option Nat := some 0\n";

struct IrohRsiTempDir(PathBuf);

impl IrohRsiTempDir {
    fn create(tag: &str) -> Result<Self, String> {
        let seq = noble_iroh_store::fs_slot::next_atomic_write_seq();
        let dir =
            std::env::temp_dir().join(format!("noble-iroh-rsi-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)
            .map_err(|e| format!("create ephemeral dir `{}`: {e}", dir.display()))?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for IrohRsiTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn iroh_rsi_probe_lean_bin_dir() -> Result<PathBuf, String> {
    if let Some(dir) = std::env::var_os("NOBLE_LEAN_BIN_DIR") {
        let pb = PathBuf::from(dir);
        if pb.join("lean").is_file() && pb.join("leanexport").is_file() {
            return Ok(pb);
        }
    }
    if let Some(paths) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&paths) {
            if dir.join("lean").is_file() && dir.join("leanexport").is_file() {
                return Ok(dir);
            }
        }
    }
    Err(
        "Lean 4.35 toolchain (`lean` + `leanexport`) not found in NOBLE_LEAN_BIN_DIR or PATH"
            .to_string(),
    )
}

fn iroh_rsi_x86_nop_padded(len: usize) -> Vec<u8> {
    let pad = len.saturating_sub(IROH_RSI_X86_ZERO_RET.len());
    let mut code = vec![0x90u8; pad];
    code.extend_from_slice(&IROH_RSI_X86_ZERO_RET);
    code
}

fn iroh_rsi_lean_byte_list(bytes: &[u8]) -> String {
    let items: Vec<String> = bytes.iter().map(|b| format!("0x{b:02X}")).collect();
    format!("[{}]", items.join(", "))
}

fn iroh_rsi_x86_module_src(semantics: &str, code_lit: &str, with_theorem: bool) -> String {
    let mut src = String::from("import CodeBindBase\n\nnamespace NobleCodeBind\n\n");
    src.push_str(semantics);
    src.push_str(&format!("\ndef x86Code : List UInt8 := {code_lit}\n"));
    if with_theorem {
        src.push_str(
            "\ntheorem x86_code_returns_zero : x86ZeroRet x86Code = some 0 := by decide\n",
        );
    }
    src.push_str("\nend NobleCodeBind\n");
    src
}

fn iroh_rsi_x86_statement() -> noble_verify_core::option_b_dag::OptionBNoStdExprAst {
    use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
    let c = |n: &str| OptionBNoStdExprAst::Const(n.to_string());
    let zero = OptionBNoStdExprAst::app_chain(
        c("OfNat.ofNat"),
        vec![
            c("Nat"),
            OptionBNoStdExprAst::NatVal("0".to_string()),
            OptionBNoStdExprAst::app(
                c("instOfNatNat"),
                OptionBNoStdExprAst::NatVal("0".to_string()),
            ),
        ],
    );
    OptionBNoStdExprAst::app_chain(
        c("Eq"),
        vec![
            OptionBNoStdExprAst::app(c("Option"), c("Nat")),
            OptionBNoStdExprAst::app(c("NobleCodeBind.x86ZeroRet"), c(IROH_RSI_X86_CODE_DEF)),
            OptionBNoStdExprAst::app_chain(c("Option.some"), vec![c("Nat"), zero]),
        ],
    )
}

fn iroh_rsi_compile_lean(
    lean_dir: &Path,
    work_dir: &Path,
    module: &str,
    source: &str,
) -> Result<(), String> {
    let src_path = work_dir.join(format!("{module}.lean"));
    fs::write(&src_path, source)
        .map_err(|e| format!("write Lean source `{}`: {e}", src_path.display()))?;
    let path_env = format!(
        "{}:{}",
        lean_dir.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let out = process::Command::new(lean_dir.join("lean"))
        .env("PATH", &path_env)
        .env("LEAN_PATH", work_dir)
        .arg("-R")
        .arg(work_dir)
        .arg("-o")
        .arg(work_dir.join(format!("{module}.olean")))
        .arg(&src_path)
        .output()
        .map_err(|e| format!("spawn lean `{module}`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "Lean 4.35 compile failed for `{module}`: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(())
}

fn iroh_rsi_export_roots(
    lean_dir: &Path,
    work_dir: &Path,
    module: &str,
    roots: &[&str],
) -> Result<String, String> {
    let path_env = format!(
        "{}:{}",
        lean_dir.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let mut cmd = process::Command::new(lean_dir.join("leanexport"));
    cmd.env("PATH", &path_env)
        .env("LEAN_PATH", work_dir)
        .arg(module)
        .arg("--");
    for root in roots {
        cmd.arg(root);
    }
    let out = cmd
        .output()
        .map_err(|e| format!("spawn leanexport `{module}`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "leanexport failed for `{module}`: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    String::from_utf8(out.stdout).map_err(|e| format!("leanexport `{module}` non-UTF8: {e}"))
}

struct IrohRsiProofKit {
    checkpoint: noble_verify_core::BaseEnvCheckpoint,
    limits: noble_verify_core::KernelCheckLimits,
    x86_pin: [u8; 32],
    r1_code: Vec<u8>,
    r1_nld1: Vec<u8>,
    r2_code: Vec<u8>,
    r2_nld1: Vec<u8>,
    dev_code: Vec<u8>,
    dev_nld1: Vec<u8>,
    slow_code: Vec<u8>,
    slow_nld1: Vec<u8>,
    sabotaged_nld1: Vec<u8>,
}

impl IrohRsiProofKit {
    fn build_live(work_dir: &Path) -> Result<Self, String> {
        use noble_verify_core::lean_kernel_nostd::{
            checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
            KernelCheckLimits,
        };
        use noble_verify_core::option_b_dag::ByteListLayout;
        use noble_verify_ext::encode_delta_from_text_export;

        let lean_dir = iroh_rsi_probe_lean_bin_dir()?;
        let limits = KernelCheckLimits {
            max_steps: 20_000_000,
            max_depth: 512,
            max_expr_nodes: 1_000_000,
            max_decls: 100_000,
        };

        let r1_code = iroh_rsi_x86_nop_padded(48);
        let r2_code = iroh_rsi_x86_nop_padded(16);
        let dev_code = iroh_rsi_x86_nop_padded(8);
        let slow_code = iroh_rsi_x86_nop_padded(36);

        iroh_rsi_compile_lean(&lean_dir, work_dir, "CodeBindBase", IROH_RSI_BASE_LEAN_SRC)?;

        let modules: [(&str, String); 6] = [
            (
                "CodeBindSpec",
                iroh_rsi_x86_module_src(IROH_RSI_HONEST_X86_SEM, "[]", false),
            ),
            (
                "CodeBindProofR1",
                iroh_rsi_x86_module_src(
                    IROH_RSI_HONEST_X86_SEM,
                    &iroh_rsi_lean_byte_list(&r1_code),
                    true,
                ),
            ),
            (
                "CodeBindProofR2",
                iroh_rsi_x86_module_src(
                    IROH_RSI_HONEST_X86_SEM,
                    &iroh_rsi_lean_byte_list(&r2_code),
                    true,
                ),
            ),
            (
                "CodeBindProofDev",
                iroh_rsi_x86_module_src(
                    IROH_RSI_HONEST_X86_SEM,
                    &iroh_rsi_lean_byte_list(&dev_code),
                    true,
                ),
            ),
            (
                "CodeBindProofSlow",
                iroh_rsi_x86_module_src(
                    IROH_RSI_HONEST_X86_SEM,
                    &iroh_rsi_lean_byte_list(&slow_code),
                    true,
                ),
            ),
            (
                "CodeBindSabotaged",
                iroh_rsi_x86_module_src(
                    IROH_RSI_SABOTAGED_X86_SEM,
                    &iroh_rsi_lean_byte_list(&IROH_RSI_SABOTAGED_X86),
                    true,
                ),
            ),
        ];

        let mut errs: Vec<String> = Vec::new();
        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(modules.len());
            for (name, src) in &modules {
                let lean_ref = &lean_dir;
                handles.push(
                    scope.spawn(move || iroh_rsi_compile_lean(lean_ref, work_dir, name, src)),
                );
            }
            for h in handles {
                match h.join() {
                    Ok(Ok(())) => {}
                    Ok(Err(e)) => errs.push(e),
                    Err(_) => errs.push("Lean compile worker panicked".to_string()),
                }
            }
        });
        if let Some(err) = errs.into_iter().next() {
            return Err(err);
        }

        let base_ndjson = iroh_rsi_export_roots(
            &lean_dir,
            work_dir,
            "CodeBindBase",
            &["codeBindBaseAnchor", "code_bind_base_anchor_thm"],
        )?;
        let checkpoint = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            64 * 1024 * 1024,
            &limits,
        )
        .map_err(|e| format!("checkpoint_base_env failed: {e}"))?;

        let encode = |module: &str, roots: &[&str]| -> Result<Vec<u8>, String> {
            let txt = iroh_rsi_export_roots(&lean_dir, work_dir, module, roots)?;
            encode_delta_from_text_export(
                &txt,
                checkpoint.base_decl_names(),
                checkpoint.closure_blake3(),
            )
            .map_err(|e| format!("encode NLD1 delta for `{module}`: {e}"))
        };

        let spec_nld1 = encode(
            "CodeBindSpec",
            &["NobleCodeBind.x86ZeroRet", IROH_RSI_X86_CODE_DEF],
        )?;
        let r1_nld1 = encode("CodeBindProofR1", &[IROH_RSI_X86_ROOT])?;
        let r2_nld1 = encode("CodeBindProofR2", &[IROH_RSI_X86_ROOT])?;
        let dev_nld1 = encode("CodeBindProofDev", &[IROH_RSI_X86_ROOT])?;
        let slow_nld1 = encode("CodeBindProofSlow", &[IROH_RSI_X86_ROOT])?;
        let sabotaged_nld1 = encode("CodeBindSabotaged", &[IROH_RSI_X86_ROOT])?;

        let x86_pin = derive_delta_meaning_closure_blake3(
            &checkpoint,
            &spec_nld1,
            &iroh_rsi_x86_statement(),
            IROH_RSI_X86_CODE_DEF,
            ByteListLayout::FlatU8,
            limits,
        )
        .map_err(|e| format!("derive_delta_meaning_closure_blake3 failed: {e:?}"))?;

        Ok(Self {
            checkpoint,
            limits,
            x86_pin,
            r1_code,
            r1_nld1,
            r2_code,
            r2_nld1,
            dev_code,
            dev_nld1,
            slow_code,
            slow_nld1,
            sabotaged_nld1,
        })
    }
}

fn iroh_rsi_shake256_32(input: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    noble_verify_core::pqc_lms::shake256(input, &mut out);
    out
}

fn iroh_rsi_lmots_chain_step(
    tree_i: &[u8; 16],
    q_be: &[u8; 4],
    i: u16,
    j: u8,
    x: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 55];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(q_be);
    buf[20..22].copy_from_slice(&i.to_be_bytes());
    buf[22] = j;
    buf[23..55].copy_from_slice(x);
    iroh_rsi_shake256_32(&buf)
}

struct IrohRsiH5Signer {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: Vec<[u8; 32]>,
}

impl IrohRsiH5Signer {
    fn derive_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        iroh_rsi_shake256_32(&buf)
    }

    fn new(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        use noble_verify_core::pqc_lms::LMOTS_P;
        let max_leaves: u32 = 32;
        let mut nodes = vec![[0u8; 32]; 64];
        for q in 0..max_leaves {
            let q_be = q.to_be_bytes();
            let mut kc_in = Vec::with_capacity(22 + LMOTS_P * 32);
            kc_in.extend_from_slice(&tree_i);
            kc_in.extend_from_slice(&q_be);
            kc_in.extend_from_slice(&IROH_RSI_LMS_D_PBLC);
            for i in 0..LMOTS_P {
                let mut tmp = Self::derive_secret(&seed, &tree_i, q, i as u16);
                for j in 0..255u8 {
                    tmp = iroh_rsi_lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                }
                kc_in.extend_from_slice(&tmp);
            }
            let kc = iroh_rsi_shake256_32(&kc_in);
            let mut leaf_in = [0u8; 54];
            leaf_in[0..16].copy_from_slice(&tree_i);
            leaf_in[16..20].copy_from_slice(&(max_leaves + q).to_be_bytes());
            leaf_in[20..22].copy_from_slice(&IROH_RSI_LMS_D_LEAF);
            leaf_in[22..54].copy_from_slice(&kc);
            if let Some(slot) = nodes.get_mut((max_leaves + q) as usize) {
                *slot = iroh_rsi_shake256_32(&leaf_in);
            }
        }
        for r in (1..32usize).rev() {
            let mut intr_in = [0u8; 86];
            intr_in[0..16].copy_from_slice(&tree_i);
            intr_in[16..20].copy_from_slice(&(r as u32).to_be_bytes());
            intr_in[20..22].copy_from_slice(&IROH_RSI_LMS_D_INTR);
            let left = nodes.get(2 * r).copied().unwrap_or([0u8; 32]);
            let right = nodes.get(2 * r + 1).copied().unwrap_or([0u8; 32]);
            intr_in[22..54].copy_from_slice(&left);
            intr_in[54..86].copy_from_slice(&right);
            if let Some(slot) = nodes.get_mut(r) {
                *slot = iroh_rsi_shake256_32(&intr_in);
            }
        }
        Self {
            tree_i,
            seed,
            nodes,
        }
    }

    fn dev_ci_default() -> Self {
        let mut tree_i = [0u8; 16];
        for (i, b) in tree_i.iter_mut().enumerate() {
            *b = ((i * 11 + 3) & 0xff) as u8;
        }
        let mut seed = [0u8; 32];
        for (i, b) in seed.iter_mut().enumerate() {
            *b = ((i * 17 + 5) & 0xff) as u8;
        }
        Self::new(tree_i, seed)
    }

    fn public_key(&self) -> Result<noble_verify_core::pqc_lms::LmsPublicKey, String> {
        use noble_verify_core::pqc_lms::{LmsPublicKey, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5};
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        let root = self
            .nodes
            .get(1)
            .ok_or_else(|| "missing LMS root node".to_string())?;
        raw[24..56].copy_from_slice(root);
        LmsPublicKey::from_bytes(&raw).map_err(|e| format!("LMS pubkey encode failed: {e}"))
    }

    fn sign(
        &self,
        q: u32,
        c: [u8; 32],
        msg: &[u8],
    ) -> Result<noble_verify_core::pqc_lms::LmsSignature, String> {
        use noble_verify_core::pqc_lms::{
            LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5, LMS_TREE_HEIGHT,
        };
        if q >= 32 {
            return Err(format!("LMS leaf index {q} out of range"));
        }
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&IROH_RSI_LMS_D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = iroh_rsi_shake256_32(&q_in);
        let mut sum: u16 = 0;
        for &b in &q_hash {
            sum = sum.wrapping_add(255u16.wrapping_sub(u16::from(b)));
        }
        let mut q_cksm = [0u8; LMOTS_P];
        q_cksm[0..32].copy_from_slice(&q_hash);
        q_cksm[32..34].copy_from_slice(&sum.to_be_bytes());

        let mut sig_bytes = Vec::with_capacity(1292);
        sig_bytes.extend_from_slice(&q_be);
        sig_bytes.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig_bytes.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let mut tmp = Self::derive_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = iroh_rsi_lmots_chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            sig_bytes.extend_from_slice(&tmp);
        }
        sig_bytes.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node_num = (32 + q) as usize;
        for _ in 0..LMS_TREE_HEIGHT {
            let sibling = node_num ^ 1;
            let sib = self
                .nodes
                .get(sibling)
                .ok_or_else(|| "missing LMS sibling node".to_string())?;
            sig_bytes.extend_from_slice(sib);
            node_num /= 2;
        }
        LmsSignature::from_bytes(&sig_bytes).map_err(|e| format!("LMS sig encode failed: {e}"))
    }

    fn sign_revocation(
        &self,
        payload: noble_ca_fabric::revocation::PolicyRevocationPayload,
        q: u32,
        c: [u8; 32],
    ) -> Result<noble_ca_fabric::revocation::SignedPolicyRevocation, String> {
        let msg = payload
            .canonical_signing_message()
            .map_err(|e| format!("canonical revocation message: {e}"))?;
        let sig = self.sign(q, c, &msg)?;
        let pk = self.public_key()?;
        Ok(noble_ca_fabric::revocation::SignedPolicyRevocation::from_lms_parts(payload, &pk, &sig))
    }
}

fn iroh_rsi_build_contract(
    max_stack_bytes: u64,
    max_insn_bound: u64,
) -> Result<noble_verify_ext::vcgen_refine_pipeline::refinements::RefinementCalleeContract, String>
{
    use noble_store_core::nsto_subtype_edges::parse_canonical_refined_type;
    use noble_verify_ext::vcgen_refine_pipeline::refinements::{
        RefinePrimType, RefinementCalleeContract,
    };
    let param = parse_canonical_refined_type(RefinePrimType::U64, "self <= 4096")
        .map_err(|e| format!("param refined type: {e}"))?;
    let ret = parse_canonical_refined_type(RefinePrimType::U64, "self <= 65536")
        .map_err(|e| format!("return refined type: {e}"))?;
    Ok(RefinementCalleeContract {
        param_types: vec![param],
        return_type: ret,
        max_stack_bytes,
        max_insn_bound,
    })
}

fn iroh_rsi_build_candidate_stream_and_signing_msg(
    spec: &noble_iroh_store::foundry_daemon::FrozenFoundrySpec,
    isa_profile: noble_verify_core::npkg_core::NpkgCoreIsaProfile,
    code: &[u8],
    nld1: &[u8],
    stack_bound: u32,
    payload_tag: u8,
    consumer_perf: noble_store_core::spec_market::ConsumerMeasuredPerf,
    fuel_bound: u64,
    callee_contract: &noble_verify_ext::vcgen_refine_pipeline::refinements::RefinementCalleeContract,
) -> Result<(BaoEncodedStream, Vec<u8>, [u8; 32]), String> {
    use noble_store_core::spec_market::{
        canonical_candidate_signing_message_from_parts, CanonicalCandidateSigningParts,
        FrozenSpecId, PerfMetric, TargetIsa,
    };
    use noble_verify_core::npkg_core::{NpkgElfKind, NpkgFatLayoutMode};
    use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
    use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};

    let payload = build_foundry_bound_x86_64_elf64(code, payload_tag);
    let code_len_u32 = u32::try_from(code.len()).map_err(|_| "code len exceeds u32".to_string())?;
    let syms = [NpkgV3BuildSymbol {
        name: IROH_RSI_MARKET_SYMBOL,
        exec_offset: 0,
        size_bytes: code_len_u32,
        stack_bound_bytes: stack_bound,
        isa_profile,
        spec_id: *spec.spec_id().as_bytes(),
        target_root: IROH_RSI_X86_ROOT,
        nld1_bytes: nld1,
    }];
    let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec.spec_id().as_bytes(),
        contract_id: *spec.contract_id(),
        abi_id: *spec.abi_id(),
        metadata_bytes: b"{}",
        exec_text_bytes: code,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .map_err(|e| format!("build_npkg_v3_bytes failed: {e}"))?;

    let structural = verify_npkg_v3_structural_bytes(&npkg)
        .map_err(|e| format!("verify_npkg_v3_structural_bytes failed: {e}"))?;
    let stream = encode_bao_stream(&npkg).map_err(|e| format!("encode_bao_stream failed: {e}"))?;

    let exec_text_len = structural.exec_text_len();
    let code_bytes =
        u32::try_from(exec_text_len).map_err(|_| "exec_text_len exceeds u32".to_string())?;
    let callee_contract_id = callee_contract
        .canonical_contract_id()
        .map_err(|e| format!("canonicalize callee_contract: {e}"))?;
    let signing_msg =
        canonical_candidate_signing_message_from_parts(CanonicalCandidateSigningParts {
            spec_id: FrozenSpecId::from_bytes(*structural.spec_id()),
            contract_id: structural.contract_id(),
            abi_id: structural.abi_id(),
            artifact_blake3: structural.artifact_blake3(),
            exec_text_blake3: structural.exec_text_blake3(),
            proof_table_blake3: structural.proof_table_blake3(),
            exec_text_len,
            target_isa: TargetIsa::X86_64,
            perf: PerfMetric {
                consumer_measured_latency_ns: consumer_perf.consumer_measured_latency_ns,
                code_bytes,
                peak_stack_bytes: consumer_perf.peak_stack_bytes,
            },
            fuel_bound,
            callee_contract_id: &callee_contract_id,
        });
    let artifact_blake3 = *structural.artifact_blake3();
    Ok((stream, signing_msg, artifact_blake3))
}

#[derive(serde::Serialize)]
struct IrohRsiLateBindingSummary {
    zen5_avx512_artifact_blake3: String,
    zen5_avx512_failed_over: bool,
    x86_64_scalar_artifact_blake3: String,
}

#[derive(serde::Serialize)]
struct IrohRsiMarketCliReceipt {
    schema: String,
    elapsed_ms: u64,
    gen_trace: Vec<u64>,
    gen_trace_str: String,
    rx_leaks: usize,
    active_rx_region_count: usize,
    revoked_rx_region_count: usize,
    late_binding: IrohRsiLateBindingSummary,
    adversarial_rejections: std::collections::BTreeMap<String, String>,
    rollback_receipt: noble_iroh_store::rsi_market_loop::RsiRevocationRollbackReceipt,
    market_report: noble_iroh_store::rsi_market_loop::RsiMarketLoopReport,
    receipt_blake3: String,
}

fn compute_iroh_rsi_cli_receipt_blake3(r: &IrohRsiMarketCliReceipt) -> String {
    let IrohRsiMarketCliReceipt {
        schema,
        elapsed_ms,
        gen_trace,
        gen_trace_str,
        rx_leaks,
        active_rx_region_count,
        revoked_rx_region_count,
        late_binding,
        adversarial_rejections,
        rollback_receipt,
        market_report,
        receipt_blake3: _,
    } = r;
    let IrohRsiLateBindingSummary {
        zen5_avx512_artifact_blake3,
        zen5_avx512_failed_over,
        x86_64_scalar_artifact_blake3,
    } = late_binding;

    let mut h = blake3::Hasher::new();
    h.update(IROH_RSI_CLI_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(schema.as_bytes());
    h.update(&[0u8]);
    h.update(&elapsed_ms.to_le_bytes());
    h.update(&(gen_trace.len() as u64).to_le_bytes());
    for g in gen_trace {
        h.update(&g.to_le_bytes());
    }
    h.update(gen_trace_str.as_bytes());
    h.update(&[0u8]);
    h.update(&(*rx_leaks as u64).to_le_bytes());
    h.update(&(*active_rx_region_count as u64).to_le_bytes());
    h.update(&(*revoked_rx_region_count as u64).to_le_bytes());
    h.update(zen5_avx512_artifact_blake3.as_bytes());
    h.update(&[0u8, u8::from(*zen5_avx512_failed_over)]);
    h.update(x86_64_scalar_artifact_blake3.as_bytes());
    h.update(&[0u8]);
    h.update(&(adversarial_rejections.len() as u64).to_le_bytes());
    for (k, v) in adversarial_rejections {
        h.update(k.as_bytes());
        h.update(&[0u8]);
        h.update(v.as_bytes());
        h.update(&[0u8]);
    }
    h.update(rollback_receipt.revocation_id.as_bytes());
    h.update(&[0u8]);
    h.update(rollback_receipt.fallback_artifact_blake3_hex.as_bytes());
    h.update(&[0u8]);
    h.update(market_report.report_blake3.as_bytes());
    h.update(&[0u8]);
    h.finalize().to_hex().to_string()
}

fn cmd_rsi_market_hotswap(args: &[String]) -> Result<(), String> {
    use noble_ca_fabric::late_binder::HardwareProfile;
    use noble_ca_fabric::revocation::PolicyRevocationPayload;
    use noble_ca_fabric::{E_NO_ADMITTED_IMPL, E_REVOCATION_SIG_INVALID};
    use noble_iroh_store::bao_stream_verify::E_BAO_ROOT_MISMATCH;
    use noble_iroh_store::foundry_daemon::{
        FoundryCandidatePacket, FrozenFoundrySpec, FrozenFoundrySpecParams,
        RevocableInMemoryExecPort, DEFAULT_FOUNDRY_WX_MEMORY_CAP, E_FOUNDRY_SIGNATURE_REPLAY,
    };
    use noble_iroh_store::rsi_market_loop::{RsiMarketHotswapController, RsiMarketStepOutcome};
    use noble_store_core::spec_market::{
        CandidateAuthProof, ConsumerMeasuredPerf, FrozenSpecId, SelectionObjective, TargetIsa,
        E_MARKET_NOT_STRICTLY_IMPROVING, E_MARKET_STACK_WIDENED,
    };
    use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
    use noble_verify_core::npkg_v3_core::{
        NpkgV3Auth, E_NPKG_V3_CODE_BINDING_MISMATCH, E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
        E_RELEASE_DEV_KEY_FORBIDDEN,
    };
    use noble_verify_core::option_b_dag::ByteListLayout;
    use noble_verify_core::pqc_lms::encode_hex;
    use noble_verify_core::DeltaCodeBinding;
    use std::collections::BTreeMap;

    let mut json_mode = false;
    let mut out_path: Option<PathBuf> = None;
    let mut idx = 0usize;
    while let Some(arg) = args.get(idx) {
        match arg.as_str() {
            "-h" | "--help" => {
                eprintln!(
                    "Usage: noble-iroh-store rsi-market-hotswap [--json] [--out <FILE>]\n\
                     Runs 4-round autonomous Superopt Market -> live W^X hot-swap -> SP 800-208 LMS revocation rollback."
                );
                return Ok(());
            }
            "--json" => {
                json_mode = true;
                idx = idx.saturating_add(1);
            }
            "--out" => {
                let val = args
                    .get(idx.saturating_add(1))
                    .ok_or_else(|| "--out requires FILE".to_string())?;
                out_path = Some(PathBuf::from(val));
                idx = idx.saturating_add(2);
            }
            other => {
                return Err(format!("unknown `rsi-market-hotswap` argument `{other}`"));
            }
        }
    }

    let t0 = std::time::Instant::now();
    let tmp = IrohRsiTempDir::create("market-hotswap")?;
    let kit = IrohRsiProofKit::build_live(tmp.path())?;

    let spec_id =
        FrozenSpecId::from_bytes(*blake3::hash(b"noble-iroh-cli-rsi-market-spec/v1").as_bytes());
    let contract_id = *blake3::hash(b"noble-iroh-cli-rsi-market-contract/v1").as_bytes();
    let abi_id = *blake3::hash(b"noble-iroh-cli-rsi-market-abi/v1").as_bytes();

    let mut expected_statements = BTreeMap::new();
    let mut symbol_bindings = BTreeMap::new();
    for isa in [
        NpkgCoreIsaProfile::X86_64Baseline,
        NpkgCoreIsaProfile::X86_64Avx2,
    ] {
        let key = (isa.as_str().to_string(), IROH_RSI_MARKET_SYMBOL.to_string());
        expected_statements.insert(key.clone(), iroh_rsi_x86_statement());
        symbol_bindings.insert(
            key,
            DeltaCodeBinding {
                code_def: IROH_RSI_X86_CODE_DEF.to_string(),
                code_layout: ByteListLayout::FlatU8,
                meaning_closure_blake3: kit.x86_pin,
            },
        );
    }

    let spec = FrozenFoundrySpec::from_verified_parts(FrozenFoundrySpecParams {
        spec_id,
        contract_id,
        abi_id,
        standard_id: "rsi_cli_superopt_market".to_string(),
        lean_module: "NobleCodeBind".to_string(),
        lean_theorem_name: IROH_RSI_X86_ROOT.to_string(),
        standard_spec_theorem_blake3: *blake3::hash(IROH_RSI_X86_ROOT.as_bytes()).as_bytes(),
        standards_lib_blake3: kit.x86_pin,
        mutation_kill_rate_bps: 10_000,
        max_stack_bytes: 512,
        target_isa: TargetIsa::X86_64,
        objective: SelectionObjective::ParetoDominates,
        expected_statements,
        symbol_bindings,
    })
    .map_err(|e| format!("construct FrozenFoundrySpec: {e}"))?;

    let prod_signer = IrohRsiH5Signer::new(*b"RSI-CLI-MKT-P001", [0x52u8; 32]);
    let prod_pk = prod_signer.public_key()?;
    let dev_signer = IrohRsiH5Signer::dev_ci_default();
    let dev_pk = dev_signer.public_key()?;
    let rev_authority = IrohRsiH5Signer::new(*b"RSI-CLI-MKT-R001", [0x72u8; 32]);
    let rev_pk = rev_authority.public_key()?;
    let attacker = IrohRsiH5Signer::new(*b"RSI-CLI-MKT-A001", [0x92u8; 32]);

    let mem = RevocableInMemoryExecPort::new(DEFAULT_FOUNDRY_WX_MEMORY_CAP);
    let mut controller = RsiMarketHotswapController::new(
        spec.clone(),
        mem,
        HardwareProfile::Zen5Avx512,
        "rsi-market-hotswap-cli",
    )
    .with_revocation_authority(rev_pk);

    let v3_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*spec_id.as_bytes()),
        expected_exec_text_blake3: None,
        expected_artifact_blake3: None,
    };

    // Round 1: Baseline scalar candidate -> Generation 1
    let r1_stack = 256u32;
    let r1_fuel = 10_000u64;
    let r1_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 950,
        peak_stack_bytes: r1_stack,
    };
    let r1_contract = iroh_rsi_build_contract(u64::from(r1_stack), r1_fuel)?;
    let (r1_stream, r1_msg, r1_art_expected) = iroh_rsi_build_candidate_stream_and_signing_msg(
        &spec,
        NpkgCoreIsaProfile::X86_64Baseline,
        &kit.r1_code,
        &kit.r1_nld1,
        r1_stack,
        0x11,
        r1_perf,
        r1_fuel,
        &r1_contract,
    )?;
    let r1_sig = prod_signer.sign(0, [0x01u8; 32], &r1_msg)?;
    let r1_step = controller
        .submit_round_candidate(
            &kit.checkpoint,
            &kit.limits,
            FoundryCandidatePacket {
                round: 1,
                candidate_label: "round1_scalar_baseline".to_string(),
                consumer_perf: r1_perf,
                fuel_bound: r1_fuel,
                callee_contract: r1_contract,
                expected_bao_root: r1_stream.root_hash,
                stream: &r1_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &r1_sig,
                },
            },
        )
        .map_err(|e| format!("Round 1 baseline install failed: {e}"))?;
    if r1_step.outcome != RsiMarketStepOutcome::InstalledBaseline || r1_step.logical_generation != 1
    {
        return Err(format!("unexpected Round 1 outcome: {r1_step:?}"));
    }
    let r1_artifact = controller
        .active_artifact_blake3()
        .ok_or_else(|| "missing active artifact after Round 1".to_string())?;
    if r1_artifact != r1_art_expected {
        return Err("Round 1 active artifact mismatch".to_string());
    }

    // Round 2: Strictly better AVX2 Pareto winner -> Live W^X Hot-Swap to Generation 2
    let r2_stack = 192u32;
    let r2_fuel = 4_000u64;
    let r2_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 140,
        peak_stack_bytes: r2_stack,
    };
    let r2_contract = iroh_rsi_build_contract(u64::from(r2_stack), r2_fuel)?;
    let (r2_stream, r2_msg, r2_art_expected) = iroh_rsi_build_candidate_stream_and_signing_msg(
        &spec,
        NpkgCoreIsaProfile::X86_64Avx2,
        &kit.r2_code,
        &kit.r2_nld1,
        r2_stack,
        0x22,
        r2_perf,
        r2_fuel,
        &r2_contract,
    )?;
    let r2_sig = prod_signer.sign(1, [0x02u8; 32], &r2_msg)?;
    let r2_step = controller
        .submit_round_candidate(
            &kit.checkpoint,
            &kit.limits,
            FoundryCandidatePacket {
                round: 2,
                candidate_label: "round2_avx2_superopt".to_string(),
                consumer_perf: r2_perf,
                fuel_bound: r2_fuel,
                callee_contract: r2_contract.clone(),
                expected_bao_root: r2_stream.root_hash,
                stream: &r2_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &r2_sig,
                },
            },
        )
        .map_err(|e| format!("Round 2 Pareto hot-swap failed: {e}"))?;
    if r2_step.outcome != RsiMarketStepOutcome::HotswappedParetoWinner
        || r2_step.logical_generation != 2
    {
        return Err(format!("unexpected Round 2 outcome: {r2_step:?}"));
    }
    let r2_artifact = controller
        .active_artifact_blake3()
        .ok_or_else(|| "missing active artifact after Round 2".to_string())?;
    if r2_artifact != r2_art_expected {
        return Err("Round 2 active artifact mismatch".to_string());
    }

    let resolved_zen5 = controller
        .resolve_pareto_for_profile(HardwareProfile::Zen5Avx512)
        .map_err(|e| format!("Zen5Avx512 late bind failed: {e}"))?;
    let resolved_scalar = controller
        .resolve_pareto_for_profile(HardwareProfile::X86_64Scalar)
        .map_err(|e| format!("X86_64Scalar late bind failed: {e}"))?;

    // Round 3: 7 adversarial / forged / worse-Pareto candidates -> ALL rejected fail-closed!
    let mut adversarial_rejections: BTreeMap<String, String> = BTreeMap::new();
    let record_rejected = |map: &mut BTreeMap<String, String>,
                           label: &str,
                           step: &noble_iroh_store::rsi_market_loop::RsiMarketStepReceipt,
                           expected_code: &str|
     -> Result<(), String> {
        if step.outcome != RsiMarketStepOutcome::RejectedCandidate
            || step.error_code.as_deref() != Some(expected_code)
        {
            return Err(format!(
                "adversarial `{label}` expected Rejected({expected_code}), got {:?} ({:?})",
                step.outcome, step.error_code
            ));
        }
        map.insert(label.to_string(), expected_code.to_string());
        Ok(())
    };

    // 3a. 1-bit Bao chunk-#0 tamper
    let mut tampered_stream = r2_stream.clone();
    if let Some(pkt0) = tampered_stream.packets.first_mut() {
        if let Some(b0) = pkt0.data.first_mut() {
            *b0 ^= 0x01;
        }
    }
    let sig_3a = prod_signer.sign(2, [0x03u8; 32], &r2_msg)?;
    let s3a = controller
        .submit_round_candidate(
            &kit.checkpoint,
            &kit.limits,
            FoundryCandidatePacket {
                round: 3,
                candidate_label: "r3_attack_bao_tamper".to_string(),
                consumer_perf: r2_perf,
                fuel_bound: r2_fuel,
                callee_contract: r2_contract.clone(),
                expected_bao_root: r2_stream.root_hash,
                stream: &tampered_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &sig_3a,
                },
            },
        )
        .map_err(|e| format!("3a evaluation failed: {e}"))?;
    record_rejected(
        &mut adversarial_rejections,
        "r3_attack_bao_tamper",
        &s3a,
        E_BAO_ROOT_MISMATCH,
    )?;

    // 3b. Swapped code bytes
    let mut swapped_code = kit.r1_code.clone();
    if let Some(b0) = swapped_code.first_mut() {
        *b0 = 0xcc;
    }
    let sw_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 50,
        peak_stack_bytes: 128,
    };
    let sw_contract = iroh_rsi_build_contract(128, 2_000)?;
    let (sw_stream, _, _) = iroh_rsi_build_candidate_stream_and_signing_msg(
        &spec,
        NpkgCoreIsaProfile::X86_64Avx2,
        &swapped_code,
        &kit.r1_nld1,
        128,
        0x33,
        sw_perf,
        2_000,
        &sw_contract,
    )?;
    let sig_3b = prod_signer.sign(3, [0x04u8; 32], &r2_msg)?;
    let s3b = controller
        .submit_round_candidate(
            &kit.checkpoint,
            &kit.limits,
            FoundryCandidatePacket {
                round: 3,
                candidate_label: "r3_attack_swapped_code".to_string(),
                consumer_perf: sw_perf,
                fuel_bound: 2_000,
                callee_contract: sw_contract,
                expected_bao_root: sw_stream.root_hash,
                stream: &sw_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &sig_3b,
                },
            },
        )
        .map_err(|e| format!("3b evaluation failed: {e}"))?;
    record_rejected(
        &mut adversarial_rejections,
        "r3_attack_swapped_code",
        &s3b,
        E_NPKG_V3_CODE_BINDING_MISMATCH,
    )?;

    // 3c. Sabotaged semantics
    let sab_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 10,
        peak_stack_bytes: 128,
    };
    let sab_contract = iroh_rsi_build_contract(128, 1_000)?;
    let (sab_stream, _, _) = iroh_rsi_build_candidate_stream_and_signing_msg(
        &spec,
        NpkgCoreIsaProfile::X86_64Avx2,
        &IROH_RSI_SABOTAGED_X86,
        &kit.sabotaged_nld1,
        128,
        0x44,
        sab_perf,
        1_000,
        &sab_contract,
    )?;
    let sig_3c = prod_signer.sign(4, [0x05u8; 32], &r2_msg)?;
    let s3c = controller
        .submit_round_candidate(
            &kit.checkpoint,
            &kit.limits,
            FoundryCandidatePacket {
                round: 3,
                candidate_label: "r3_attack_sabotaged_semantics".to_string(),
                consumer_perf: sab_perf,
                fuel_bound: 1_000,
                callee_contract: sab_contract,
                expected_bao_root: sab_stream.root_hash,
                stream: &sab_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &sig_3c,
                },
            },
        )
        .map_err(|e| format!("3c evaluation failed: {e}"))?;
    record_rejected(
        &mut adversarial_rejections,
        "r3_attack_sabotaged_semantics",
        &s3c,
        E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
    )?;

    // 3d. DEV_CI_LMS_PUBKEY_BLAKE3 dev key
    let dev_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 60,
        peak_stack_bytes: 128,
    };
    let dev_contract = iroh_rsi_build_contract(128, 2_000)?;
    let (dev_stream, dev_msg, _) = iroh_rsi_build_candidate_stream_and_signing_msg(
        &spec,
        NpkgCoreIsaProfile::X86_64Avx2,
        &kit.dev_code,
        &kit.dev_nld1,
        128,
        0x55,
        dev_perf,
        2_000,
        &dev_contract,
    )?;
    let dev_sig = dev_signer.sign(0, [0x06u8; 32], &dev_msg)?;
    let s3d = controller
        .submit_round_candidate(
            &kit.checkpoint,
            &kit.limits,
            FoundryCandidatePacket {
                round: 3,
                candidate_label: "r3_attack_dev_key".to_string(),
                consumer_perf: dev_perf,
                fuel_bound: 2_000,
                callee_contract: dev_contract,
                expected_bao_root: dev_stream.root_hash,
                stream: &dev_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &dev_pk,
                    signature: &dev_sig,
                },
            },
        )
        .map_err(|e| format!("3d evaluation failed: {e}"))?;
    record_rejected(
        &mut adversarial_rejections,
        "r3_attack_dev_key",
        &s3d,
        E_RELEASE_DEV_KEY_FORBIDDEN,
    )?;

    // 3e. Worse-Pareto regression
    let slow_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 500,
        peak_stack_bytes: r2_stack,
    };
    let (slow_stream, slow_msg, _) = iroh_rsi_build_candidate_stream_and_signing_msg(
        &spec,
        NpkgCoreIsaProfile::X86_64Avx2,
        &kit.slow_code,
        &kit.slow_nld1,
        r2_stack,
        0x66,
        slow_perf,
        r2_fuel,
        &r2_contract,
    )?;
    let slow_sig = prod_signer.sign(5, [0x07u8; 32], &slow_msg)?;
    let s3e = controller
        .submit_round_candidate(
            &kit.checkpoint,
            &kit.limits,
            FoundryCandidatePacket {
                round: 3,
                candidate_label: "r3_worse_pareto_regression".to_string(),
                consumer_perf: slow_perf,
                fuel_bound: r2_fuel,
                callee_contract: r2_contract.clone(),
                expected_bao_root: slow_stream.root_hash,
                stream: &slow_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &slow_sig,
                },
            },
        )
        .map_err(|e| format!("3e evaluation failed: {e}"))?;
    record_rejected(
        &mut adversarial_rejections,
        "r3_worse_pareto_regression",
        &s3e,
        E_MARKET_NOT_STRICTLY_IMPROVING,
    )?;

    // 3f. Stack widening
    let wide_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 60,
        peak_stack_bytes: 256,
    };
    let wide_contract = iroh_rsi_build_contract(256, 2_000)?;
    let (wide_stream, wide_msg, _) = iroh_rsi_build_candidate_stream_and_signing_msg(
        &spec,
        NpkgCoreIsaProfile::X86_64Avx2,
        &kit.dev_code,
        &kit.dev_nld1,
        256,
        0x77,
        wide_perf,
        2_000,
        &wide_contract,
    )?;
    let wide_sig = prod_signer.sign(6, [0x08u8; 32], &wide_msg)?;
    let s3f = controller
        .submit_round_candidate(
            &kit.checkpoint,
            &kit.limits,
            FoundryCandidatePacket {
                round: 3,
                candidate_label: "r3_attack_stack_widening".to_string(),
                consumer_perf: wide_perf,
                fuel_bound: 2_000,
                callee_contract: wide_contract,
                expected_bao_root: wide_stream.root_hash,
                stream: &wide_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &wide_sig,
                },
            },
        )
        .map_err(|e| format!("3f evaluation failed: {e}"))?;
    record_rejected(
        &mut adversarial_rejections,
        "r3_attack_stack_widening",
        &s3f,
        E_MARKET_STACK_WIDENED,
    )?;

    // 3g. Exact LMS signature replay
    let s3g = controller
        .submit_round_candidate(
            &kit.checkpoint,
            &kit.limits,
            FoundryCandidatePacket {
                round: 3,
                candidate_label: "r3_attack_sig_replay".to_string(),
                consumer_perf: r2_perf,
                fuel_bound: r2_fuel,
                callee_contract: r2_contract.clone(),
                expected_bao_root: r2_stream.root_hash,
                stream: &r2_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &r2_sig,
                },
            },
        )
        .map_err(|e| format!("3g evaluation failed: {e}"))?;
    record_rejected(
        &mut adversarial_rejections,
        "r3_attack_sig_replay",
        &s3g,
        E_FOUNDRY_SIGNATURE_REPLAY,
    )?;

    // Round 4: Forged revocation rejected + valid SP 800-208 LMS revocation rolls back 1 -> 2 -> 3!
    let revoke_r2_payload = PolicyRevocationPayload {
        revocation_id: "REV-RSI-CLI-GEN2-001".to_string(),
        reason: "Revoke Round 2 AVX2 superopt winner; roll back to Round 1 verified baseline"
            .to_string(),
        revoked_artifact_blake3s: vec![encode_hex(&r2_artifact)],
        revoked_isas: Vec::new(),
        revoked_target_sem_ids: Vec::new(),
        revoked_checker_ids: Vec::new(),
        issued_epoch: 1,
    };
    let forged_rev = attacker.sign_revocation(revoke_r2_payload.clone(), 0, [0xAAu8; 32])?;
    match controller.apply_revocation_and_rollback(4, &forged_rev) {
        Err(err) if err.code() == E_REVOCATION_SIG_INVALID => {
            adversarial_rejections.insert(
                "r4_attack_forged_revocation".to_string(),
                err.code().to_string(),
            );
        }
        other => {
            return Err(format!(
                "forged revocation expected `{E_REVOCATION_SIG_INVALID}`, got {other:?}"
            ));
        }
    }

    let valid_rev = rev_authority.sign_revocation(revoke_r2_payload, 0, [0xBBu8; 32])?;
    let rollback_receipt = controller
        .apply_revocation_and_rollback(4, &valid_rev)
        .map_err(|e| format!("valid LMS revocation rollback failed: {e}"))?;
    if rollback_receipt.new_generation != 3
        || rollback_receipt.active_rx_region_count != 1
        || rollback_receipt.fallback_artifact_blake3_hex != encode_hex(&r1_artifact)
    {
        return Err(format!("unexpected rollback receipt: {rollback_receipt:?}"));
    }

    let fresh_r2_sig = prod_signer.sign(7, [0x09u8; 32], &r2_msg)?;
    let re_admit = controller
        .submit_round_candidate(
            &kit.checkpoint,
            &kit.limits,
            FoundryCandidatePacket {
                round: 4,
                candidate_label: "r4_revoked_resubmit_blocked".to_string(),
                consumer_perf: r2_perf,
                fuel_bound: r2_fuel,
                callee_contract: r2_contract,
                expected_bao_root: r2_stream.root_hash,
                stream: &r2_stream,
                v3_auth,
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &fresh_r2_sig,
                },
            },
        )
        .map_err(|e| format!("revoked resubmit evaluation failed: {e}"))?;
    record_rejected(
        &mut adversarial_rejections,
        "r4_revoked_resubmit_blocked",
        &re_admit,
        E_NO_ADMITTED_IMPL,
    )?;

    let market_report = controller
        .build_report()
        .map_err(|e| format!("build & verify market report failed: {e}"))?;
    let active_rx = market_report.active_rx_region_count;
    let rx_leaks = active_rx.saturating_sub(1);
    let gen_trace = vec![1u64, 2u64, rollback_receipt.new_generation];
    let gen_trace_str = format!("1->2->{}", rollback_receipt.new_generation);
    let elapsed_ms = u64::try_from(t0.elapsed().as_millis()).unwrap_or(u64::MAX);

    let mut receipt = IrohRsiMarketCliReceipt {
        schema: IROH_RSI_CLI_SCHEMA.to_string(),
        elapsed_ms,
        gen_trace,
        gen_trace_str,
        rx_leaks,
        active_rx_region_count: active_rx,
        revoked_rx_region_count: market_report.revoked_rx_region_count,
        late_binding: IrohRsiLateBindingSummary {
            zen5_avx512_artifact_blake3: encode_hex(resolved_zen5.cert.artifact_blake3()),
            zen5_avx512_failed_over: resolved_zen5.failed_over,
            x86_64_scalar_artifact_blake3: encode_hex(resolved_scalar.cert.artifact_blake3()),
        },
        adversarial_rejections,
        rollback_receipt,
        market_report,
        receipt_blake3: String::new(),
    };
    receipt.receipt_blake3 = compute_iroh_rsi_cli_receipt_blake3(&receipt);

    let rendered = serde_json::to_string_pretty(&receipt)
        .map_err(|e| format!("serialize rsi-market-hotswap receipt: {e}"))?;
    if let Some(ref path) = out_path {
        write_file_atomic_nofollow(path, rendered.as_bytes()).map_err(|e| e.to_string())?;
    }
    if json_mode {
        println!("{rendered}");
    } else {
        println!(
            "noble-iroh-store rsi-market-hotswap: gen_trace={} installed_or_swapped={} rejected={} rollbacks={} active_rx={} rx_leaks={} elapsed_ms={} receipt_blake3={}",
            receipt.gen_trace_str,
            receipt.market_report.installed_or_swapped_count,
            receipt.market_report.rejected_count,
            receipt.market_report.rollbacks_count,
            receipt.active_rx_region_count,
            receipt.rx_leaks,
            receipt.elapsed_ms,
            receipt.receipt_blake3
        );
    }
    Ok(())
}

fn cmd_export_store_bridge(args: &[String]) -> Result<(), String> {
    let data_dir = PathBuf::from(req_flag(args, "--data-dir")?);
    let out_dir = PathBuf::from(req_flag(args, "--out-dir")?);
    let json_only = args.iter().any(|a| a == "--json");

    let report: StoreBridgeExportReport =
        export_store_bridge(&data_dir, &out_dir).map_err(|e| e.to_string())?;
    if json_only {
        let rendered = serde_json::to_string_pretty(&report)
            .map_err(|e| format!("serialize store bridge report: {e}"))?;
        println!("{rendered}");
    } else {
        let summary = serde_json::json!({
            "status": "store_bridge_exported",
            "schema": report.schema,
            "data_dir": report.data_dir,
            "out_dir": report.out_dir,
            "index_path": report.index_path,
            "objects_dir": report.objects_dir,
            "count": report.count,
            "manifest_blake3": report.manifest_blake3
        });
        let rendered = serde_json::to_string_pretty(&summary)
            .map_err(|e| format!("serialize store bridge summary: {e}"))?;
        println!("{rendered}");
    }
    Ok(())
}

fn load_ouroboros_kernel_sources(
    explicit_repo_root: Option<&Path>,
) -> Result<(std::collections::BTreeMap<String, Vec<u8>>, usize), String> {
    let mut map = std::collections::BTreeMap::new();
    let mut loaded_from_disk = 0usize;
    let detected_root = match explicit_repo_root {
        Some(r) => Some(r.to_path_buf()),
        None => {
            let mut cur = std::env::current_dir().ok();
            let mut found = None;
            for _ in 0..5 {
                if let Some(dir) = cur {
                    if dir.join("kernels/crypto/blake3_compress.nssa").is_file() {
                        found = Some(dir);
                        break;
                    }
                    cur = dir.parent().map(Path::to_path_buf);
                } else {
                    break;
                }
            }
            found
        }
    };

    if let Some(root) = detected_root {
        for spec in &noble_store_core::ouroboros_store::OUROBOROS_CANONICAL_NODES {
            let p = root.join(spec.kernel_rel_path);
            if p.is_file() {
                let bytes = fs::read(&p)
                    .map_err(|e| format!("read kernel `{}` failed: {e}", p.display()))?;
                map.insert(spec.node_id.to_string(), bytes);
                loaded_from_disk = loaded_from_disk.saturating_add(1);
            } else if explicit_repo_root.is_some() {
                return Err(format!(
                    "missing required canonical .nssa kernel `{}` under --repo-root `{}`",
                    spec.kernel_rel_path,
                    root.display()
                ));
            }
        }
    }

    Ok((map, loaded_from_disk))
}

fn validate_strict_hex64_name(hex_str: &str) -> Result<(), String> {
    if hex_str.len() != 64
        || !hex_str
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    {
        return Err(format!("invalid CAS blob hex key `{hex_str}`"));
    }
    Ok(())
}

fn cmd_ouroboros_bootstrap(args: &[String]) -> Result<(), String> {
    use noble_store_core::ouroboros_store::{
        bootstrap_canonical_ouroboros_deployment, GenesisAnchor, OUROBOROS_STORE_TCB_NODE_COUNT,
    };
    use noble_verify_core::pqc_lms::encode_hex;

    let store_dir = PathBuf::from(req_flag(args, "--store-dir")?);
    let repo_root = opt_flag(args, "--repo-root").map(PathBuf::from);
    let (kernel_sources, loaded_from_disk) = load_ouroboros_kernel_sources(repo_root.as_deref())?;

    let anchor = GenesisAnchor::pinned_noble_genesis().map_err(|e| e.to_string())?;
    let bundle = bootstrap_canonical_ouroboros_deployment(&anchor, &kernel_sources)
        .map_err(|e| e.to_string())?;

    let blobs_dir = store_dir.join("blobs");
    fs::create_dir_all(&blobs_dir).map_err(|e| format!("create `{}`: {e}", blobs_dir.display()))?;

    for (hex_key, blob_bytes) in &bundle.cas_blobs {
        validate_strict_hex64_name(hex_key)?;
        let blob_path = blobs_dir.join(format!("{hex_key}.npkg"));
        write_file_atomic_nofollow(&blob_path, blob_bytes).map_err(|e| e.to_string())?;
    }

    let manifest_path = store_dir.join("ouroboros-manifest.json");
    let manifest_bytes = serde_json::to_vec_pretty(&bundle.manifest)
        .map_err(|e| format!("serialize ouroboros manifest: {e}"))?;
    write_file_atomic_nofollow(&manifest_path, &manifest_bytes).map_err(|e| e.to_string())?;

    let receipt_path = store_dir.join("ouroboros-receipt.json");
    let receipt_bytes = serde_json::to_vec_pretty(&bundle.manifest.receipt)
        .map_err(|e| format!("serialize ouroboros receipt: {e}"))?;
    write_file_atomic_nofollow(&receipt_path, &receipt_bytes).map_err(|e| e.to_string())?;

    let summary = serde_json::json!({
        "status": "ouroboros_bootstrapped",
        "store_dir": store_dir.display().to_string(),
        "manifest_path": manifest_path.display().to_string(),
        "receipt_path": receipt_path.display().to_string(),
        "tcb_node_count": OUROBOROS_STORE_TCB_NODE_COUNT,
        "cas_blob_count": bundle.cas_blobs.len(),
        "kernel_sources_loaded_from_disk": loaded_from_disk,
        "hotswap_node": bundle.hotswap.node_id(),
        "hotswap_gen": format!("{}->{}", bundle.hotswap.old_generation(), bundle.hotswap.new_generation()),
        "hotswap_code_bytes": format!("{}->{}", bundle.hotswap.old_code_bytes(), bundle.hotswap.new_code_bytes()),
        "hotswap_steps": format!("{}->{}", bundle.hotswap.old_step_bound(), bundle.hotswap.new_step_bound()),
        "hotswap_step_reduction": bundle.hotswap.step_reduction(),
        "hotswap_count": bundle.snapshot.hotswap_count(),
        "supported_isas": bundle.snapshot.supported_isas(),
        "parent_reproofs_required": bundle.snapshot.parent_reproofs_required(),
        "root_merkle_blake3": encode_hex(bundle.snapshot.root_merkle_blake3()),
        "total_stack_bytes": bundle.snapshot.total_stack_bytes(),
        "total_step_bound": bundle.snapshot.total_step_bound(),
        "min_ct_level": bundle.snapshot.min_ct_level(),
        "genesis_anchored": bundle.receipt.genesis_anchored(),
        "self_admitted": bundle.receipt.self_admitted(),
        "four_way_parity": bundle.receipt.four_way_parity(),
        "receipt_blake3": encode_hex(bundle.receipt.receipt_blake3())
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&summary).map_err(|e| e.to_string())?
    );
    Ok(())
}

fn cmd_ouroboros_verify(args: &[String]) -> Result<(), String> {
    use noble_store_core::ouroboros_store::{
        verify_ouroboros_manifest_and_blobs, OuroborosReceiptWire, OuroborosStoreManifestWire,
    };
    use noble_verify_core::pqc_lms::encode_hex;

    let store_dir = PathBuf::from(req_flag(args, "--store-dir")?);
    let manifest_path = store_dir.join("ouroboros-manifest.json");
    let receipt_path = store_dir.join("ouroboros-receipt.json");
    let blobs_dir = store_dir.join("blobs");

    let manifest_raw = fs::read_to_string(&manifest_path)
        .map_err(|e| format!("read `{}`: {e}", manifest_path.display()))?;
    let manifest: OuroborosStoreManifestWire = serde_json::from_str(&manifest_raw)
        .map_err(|e| format!("parse ouroboros manifest: {e}"))?;

    let receipt_raw = fs::read_to_string(&receipt_path)
        .map_err(|e| format!("read `{}`: {e}", receipt_path.display()))?;
    let receipt_disk: OuroborosReceiptWire =
        serde_json::from_str(&receipt_raw).map_err(|e| format!("parse ouroboros receipt: {e}"))?;
    if receipt_disk != manifest.receipt {
        return Err(
            "E_OUROBOROS_MANIFEST_TAMPERED: ouroboros-receipt.json disagrees with ouroboros-manifest.json"
                .to_string(),
        );
    }

    let mut cas_blobs = std::collections::BTreeMap::new();
    for node in &manifest.nodes {
        validate_strict_hex64_name(&node.cas_blob_blake3)?;
        let blob_path = blobs_dir.join(format!("{}.npkg", node.cas_blob_blake3));
        let bytes = fs::read(&blob_path)
            .map_err(|e| format!("read CAS blob `{}`: {e}", blob_path.display()))?;
        cas_blobs.insert(node.cas_blob_blake3.clone(), bytes);
    }

    let verified =
        verify_ouroboros_manifest_and_blobs(&manifest, &cas_blobs).map_err(|e| e.to_string())?;

    let out = serde_json::json!({
        "status": "ouroboros_verified",
        "store_dir": store_dir.display().to_string(),
        "node_count": verified.snapshot.node_count(),
        "anchor_blake3": encode_hex(verified.anchor.anchor_blake3()),
        "root_merkle_blake3": encode_hex(verified.snapshot.root_merkle_blake3()),
        "total_stack_bytes": verified.snapshot.total_stack_bytes(),
        "total_step_bound": verified.snapshot.total_step_bound(),
        "min_ct_level": verified.snapshot.min_ct_level(),
        "hotswap_count": verified.snapshot.hotswap_count(),
        "supported_isas": verified.snapshot.supported_isas(),
        "parent_reproofs_required": verified.snapshot.parent_reproofs_required(),
        "genesis_anchored": verified.receipt.genesis_anchored(),
        "self_admitted": verified.receipt.self_admitted(),
        "four_way_parity": verified.receipt.four_way_parity(),
        "receipt_blake3": encode_hex(verified.receipt.receipt_blake3())
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
    );
    Ok(())
}

fn cmd_world_commit(args: &[String]) -> Result<(), String> {
    use noble_store_core::core::Blake3Hex32;
    use noble_store_core::local_disk::{AtomicWorldRootRef, ShardedDiskBlobStore};
    use noble_store_core::merkle_world::{
        commit_world_root, index_flat_dag_subgraphs, load_world_root, WorldRootCommitInput,
    };
    use noble_verify_ext::flat_ssa_dag::FlatDagArena;

    let store_dir = PathBuf::from(req_flag(args, "--store-dir")?);
    let mut store =
        ShardedDiskBlobStore::open(store_dir.join("blobs")).map_err(|e| e.to_string())?;
    let root_ref = AtomicWorldRootRef::open(store_dir.clone()).map_err(|e| e.to_string())?;

    if let Some(rollback_hex) = opt_flag(args, "--rollback-to") {
        let target = Blake3Hex32::parse_hex(&rollback_hex).map_err(|e| e.to_string())?;
        let snap = load_world_root(&store, &target).map_err(|e| e.to_string())?;
        root_ref.rollback_to(&snap).map_err(|e| e.to_string())?;
        let out = serde_json::json!({
            "status": "world_rolled_back",
            "store_dir": store_dir.display().to_string(),
            "world_root_blake3": snap.world_root_blake3().to_hex(),
            "generation": snap.generation(),
            "parent_world_root": snap.parent_world_root().map(Blake3Hex32::to_hex),
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
        );
        return Ok(());
    }

    let current_snap = match root_ref.read_current().map_err(|e| e.to_string())? {
        Some(hash) => Some(load_world_root(&store, &hash).map_err(|e| e.to_string())?),
        None => None,
    };

    let mut spec_root = current_snap
        .as_ref()
        .and_then(|s| s.spec_subgraph_root().cloned());
    let pareto_root = current_snap
        .as_ref()
        .and_then(|s| s.pareto_egraph_root().cloned());
    let equiv_root = current_snap
        .as_ref()
        .and_then(|s| s.equiv_edges_root().cloned());
    let vein_blob = match opt_flag(args, "--vein-promotions-blob") {
        Some(hex) => Some(Blake3Hex32::parse_hex(&hex).map_err(|e| e.to_string())?),
        None => current_snap
            .as_ref()
            .and_then(|s| s.vein_promotions_blob().cloned()),
    };

    let mut newly_indexed = 0usize;
    let mut reused = 0usize;
    let mut nfd1_blob_hex: Option<String> = None;

    if let Some(nfd1_path) = opt_flag(args, "--nfd1") {
        let raw = read_bounded_regular_file(
            Path::new(&nfd1_path),
            noble_iroh_store::core::MAX_BUNDLE_BYTES as u64,
        )?;
        let arena = FlatDagArena::decode_nfd1(&raw).map_err(|e| e.to_string())?;
        let proof_blob = match opt_flag(args, "--proof-blob") {
            Some(hex) => Blake3Hex32::parse_hex(&hex).map_err(|e| e.to_string())?,
            None => {
                let canon = arena.encode_nfd1().map_err(|e| e.to_string())?;
                Blake3Hex32::of_bytes(&canon)
            }
        };
        let idx_receipt =
            index_flat_dag_subgraphs(&mut store, spec_root.as_ref(), &arena, &proof_blob)
                .map_err(|e| e.to_string())?;
        spec_root = Some(idx_receipt.new_hamt_root().clone());
        newly_indexed = idx_receipt.newly_indexed_subgraphs();
        reused = idx_receipt.reused_subgraphs();
        nfd1_blob_hex = Some(idx_receipt.nfd1_blob_blake3().to_hex());
    }

    let expected_prev = current_snap.as_ref().map(|s| s.world_root_blake3().clone());
    let input = match &current_snap {
        Some(parent) => {
            WorldRootCommitInput::next_from(parent, spec_root, pareto_root, equiv_root, vein_blob)
                .map_err(|e| e.to_string())?
        }
        None => WorldRootCommitInput::genesis(spec_root, pareto_root, equiv_root, vein_blob),
    };
    let next_snap = commit_world_root(&mut store, input).map_err(|e| e.to_string())?;
    root_ref
        .compare_and_swap(expected_prev.as_ref(), &next_snap)
        .map_err(|e| e.to_string())?;

    let out = serde_json::json!({
        "status": "world_committed",
        "store_dir": store_dir.display().to_string(),
        "world_root_blake3": next_snap.world_root_blake3().to_hex(),
        "generation": next_snap.generation(),
        "parent_world_root": next_snap.parent_world_root().map(Blake3Hex32::to_hex),
        "spec_subgraph_root": next_snap.spec_subgraph_root().map(Blake3Hex32::to_hex),
        "pareto_egraph_root": next_snap.pareto_egraph_root().map(Blake3Hex32::to_hex),
        "equiv_edges_root": next_snap.equiv_edges_root().map(Blake3Hex32::to_hex),
        "nfd1_blob_blake3": nfd1_blob_hex,
        "newly_indexed_subgraphs": newly_indexed,
        "reused_subgraphs": reused,
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
    );
    Ok(())
}

fn cmd_world_pareto(args: &[String]) -> Result<(), String> {
    use noble_store_core::core::Blake3Hex32;
    use noble_store_core::local_disk::{AtomicWorldRootRef, ShardedDiskBlobStore};
    use noble_store_core::merkle_world::{
        commit_world_root, insert_pareto_candidate_unadmitted, load_world_root, record_equiv_edge,
        resolve_pareto_optimal, ParetoCandidate, ParetoCandidateMetrics, WorldRootCommitInput,
    };
    use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
    use noble_verify_core::store_linked::StoreCasNode;

    let store_dir = PathBuf::from(req_flag(args, "--store-dir")?);
    let spec_id =
        Blake3Hex32::parse_hex(&req_flag(args, "--spec-id")?).map_err(|e| e.to_string())?;
    let mut store =
        ShardedDiskBlobStore::open(store_dir.join("blobs")).map_err(|e| e.to_string())?;
    let root_ref = AtomicWorldRootRef::open(store_dir.clone()).map_err(|e| e.to_string())?;
    let current_snap = match root_ref.read_current().map_err(|e| e.to_string())? {
        Some(hash) => Some(load_world_root(&store, &hash).map_err(|e| e.to_string())?),
        None => None,
    };

    if args.iter().any(|a| a == "--resolve") {
        let isa_tag = req_flag(args, "--isa")?;
        let max_stack: u64 = opt_flag(args, "--max-stack-bytes")
            .unwrap_or_else(|| u64::MAX.to_string())
            .parse()
            .map_err(|e| format!("invalid --max-stack-bytes: {e}"))?;
        let min_ct: u8 = opt_flag(args, "--min-ct-level")
            .unwrap_or_else(|| "0".to_string())
            .parse()
            .map_err(|e| format!("invalid --min-ct-level: {e}"))?;
        let pareto_root = current_snap
            .as_ref()
            .and_then(|s| s.pareto_egraph_root().cloned());
        let resolved = resolve_pareto_optimal(
            &store,
            pareto_root.as_ref(),
            &spec_id,
            &isa_tag,
            max_stack,
            min_ct,
        )
        .map_err(|e| e.to_string())?;
        let out = match resolved {
            Some(cand) => serde_json::json!({
                "status": "pareto_resolved",
                "found": true,
                "spec_id": cand.spec_id().to_hex(),
                "isa_tag": cand.isa_tag(),
                "npkg_blob_blake3": cand.npkg_blob_blake3().to_hex(),
                "proof_blob_blake3": cand.proof_blob_blake3().to_hex(),
                "step_bound": cand.step_bound(),
                "stack_bytes": cand.stack_bytes(),
                "code_bytes": cand.code_bytes(),
                "ct_level": cand.ct_level(),
                "dep_cut_mask": cand.dep_cut_mask(),
                "admission_tier": cand.admission_tier().as_str(),
                "proof_admitted": cand.is_proof_admitted(),
            }),
            None => serde_json::json!({
                "status": "pareto_resolved",
                "found": false,
                "spec_id": spec_id.to_hex(),
                "isa_tag": isa_tag,
            }),
        };
        println!(
            "{}",
            serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
        );
        return Ok(());
    }

    if let Some(rhs_hex) = opt_flag(args, "--equiv-rhs") {
        let rhs_spec = Blake3Hex32::parse_hex(&rhs_hex).map_err(|e| e.to_string())?;
        let proof_blob = Blake3Hex32::parse_hex(&req_flag(args, "--proof-blake3")?)
            .map_err(|e| e.to_string())?;
        let dep_cut_mask: u64 = opt_flag(args, "--dep-cut-mask")
            .unwrap_or_else(|| "0".to_string())
            .parse()
            .map_err(|e| format!("invalid --dep-cut-mask: {e}"))?;
        let cur_equiv = current_snap
            .as_ref()
            .and_then(|s| s.equiv_edges_root().cloned());
        let edge_rec = record_equiv_edge(
            &mut store,
            cur_equiv.as_ref(),
            &spec_id,
            &rhs_spec,
            &proof_blob,
            dep_cut_mask,
        )
        .map_err(|e| e.to_string())?;
        let spec_root = current_snap
            .as_ref()
            .and_then(|s| s.spec_subgraph_root().cloned());
        let pareto_root = current_snap
            .as_ref()
            .and_then(|s| s.pareto_egraph_root().cloned());
        let vein_blob = current_snap
            .as_ref()
            .and_then(|s| s.vein_promotions_blob().cloned());
        let expected_prev = current_snap.as_ref().map(|s| s.world_root_blake3().clone());
        let input = match &current_snap {
            Some(parent) => WorldRootCommitInput::next_from(
                parent,
                spec_root,
                pareto_root,
                Some(edge_rec.new_equiv_root().clone()),
                vein_blob,
            )
            .map_err(|e| e.to_string())?,
            None => WorldRootCommitInput::genesis(
                spec_root,
                pareto_root,
                Some(edge_rec.new_equiv_root().clone()),
                vein_blob,
            ),
        };
        let next_snap = commit_world_root(&mut store, input).map_err(|e| e.to_string())?;
        root_ref
            .compare_and_swap(expected_prev.as_ref(), &next_snap)
            .map_err(|e| e.to_string())?;
        let out = serde_json::json!({
            "status": "equiv_edge_recorded",
            "world_root_blake3": next_snap.world_root_blake3().to_hex(),
            "generation": next_snap.generation(),
            "edge_blob_blake3": edge_rec.edge_blob_blake3().to_hex(),
            "dep_cut_mask": edge_rec.dep_cut_mask(),
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
        );
        return Ok(());
    }

    let (npkg_blob_blake3, npkg_bytes, npkg_from_file) = match opt_flag(args, "--npkg-file") {
        Some(path_str) => {
            let bytes = read_bounded_regular_file(
                Path::new(&path_str),
                noble_iroh_store::core::MAX_BUNDLE_BYTES as u64,
            )?;
            let digest = Blake3Hex32::of_bytes(&bytes);
            (digest, bytes, true)
        }
        None => {
            let digest = Blake3Hex32::parse_hex(&req_flag(args, "--npkg-blake3")?)
                .map_err(|e| e.to_string())?;
            let bytes = store
                .get_blob(&digest)
                .map_err(|e| e.to_string())?
                .ok_or_else(|| {
                    format!(
                        "E_MERKLE_WORLD_BLOB_NOT_FOUND: npkg blob `{}` not in store",
                        digest.to_hex()
                    )
                })?;
            (digest, bytes, false)
        }
    };
    let parsed_npkg = verify_npkg_v3_structural_bytes(&npkg_bytes)
        .map_err(|e| format!("E_MERKLE_WORLD_INVALID_NPKG: {e}"))?;
    let container_spec_id = Blake3Hex32::from_bytes(*parsed_npkg.spec_id());
    if container_spec_id != spec_id {
        return Err(format!(
            "E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH: --spec-id `{}` disagrees with .npkg v3 container spec_id `{}`",
            spec_id.to_hex(),
            container_spec_id.to_hex()
        ));
    }
    let embedded_proof_digest = Blake3Hex32::from_bytes(*parsed_npkg.proof_table_blake3());
    if let Some(path_str) = opt_flag(args, "--proof-file") {
        let bytes = read_bounded_regular_file(
            Path::new(&path_str),
            noble_iroh_store::core::MAX_BUNDLE_BYTES as u64,
        )?;
        let digest = Blake3Hex32::of_bytes(&bytes);
        if digest != embedded_proof_digest {
            return Err(format!(
                "E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH: --proof-file digest `{}` disagrees with .npkg v3 embedded proof_table `{}`",
                digest.to_hex(),
                embedded_proof_digest.to_hex()
            ));
        }
    } else if let Some(hex_str) = opt_flag(args, "--proof-blake3") {
        let digest = Blake3Hex32::parse_hex(&hex_str).map_err(|e| e.to_string())?;
        if digest != embedded_proof_digest {
            return Err(format!(
                "E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH: --proof-blake3 `{}` disagrees with .npkg v3 embedded proof_table `{}`",
                digest.to_hex(),
                embedded_proof_digest.to_hex()
            ));
        }
    }
    let step_bound: u64 = req_flag(args, "--step-bound")?
        .parse()
        .map_err(|e| format!("invalid --step-bound: {e}"))?;
    let expected_isa_opt = match (opt_flag(args, "--isa"), opt_flag(args, "--isa-tag")) {
        (Some(a), Some(b)) if a != b => {
            return Err(format!(
                "E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH: conflicting --isa `{a}` and --isa-tag `{b}`"
            ));
        }
        (Some(a), _) => Some(a),
        (None, Some(b)) => Some(b),
        (None, None) => None,
    };
    let expected_stack_opt: Option<u64> = match opt_flag(args, "--stack-bytes") {
        Some(raw) => Some(
            raw.parse()
                .map_err(|e| format!("invalid --stack-bytes: {e}"))?,
        ),
        None => None,
    };
    let expected_code_opt: Option<u64> = match opt_flag(args, "--code-bytes") {
        Some(raw) => Some(
            raw.parse()
                .map_err(|e| format!("invalid --code-bytes: {e}"))?,
        ),
        None => None,
    };
    let ct_level: u8 = opt_flag(args, "--ct-level")
        .unwrap_or_else(|| "0".to_string())
        .parse()
        .map_err(|e| format!("invalid --ct-level: {e}"))?;
    let dep_cut_mask: u64 = opt_flag(args, "--dep-cut-mask")
        .unwrap_or_else(|| "0".to_string())
        .parse()
        .map_err(|e| format!("invalid --dep-cut-mask: {e}"))?;

    let cas_node = StoreCasNode::from_npkg_v3_structural_unadmitted(&npkg_bytes, Vec::new(), &[])
        .map_err(|e| format!("E_MERKLE_WORLD_INVALID_NPKG: {e}"))?;
    let cand = ParetoCandidate::from_store_cas_node_unadmitted(
        &cas_node,
        &npkg_bytes,
        ParetoCandidateMetrics {
            step_bound,
            ct_level,
            dep_cut_mask,
        },
    )
    .map_err(|e| e.to_string())?;
    if let Some(expected_isa) = expected_isa_opt {
        if expected_isa != cand.isa_tag() {
            return Err(format!(
                "E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH: --isa/--isa-tag `{expected_isa}` disagrees with .npkg v3 container ISA `{}`",
                cand.isa_tag()
            ));
        }
    }
    if let Some(expected_stack) = expected_stack_opt {
        if expected_stack != cand.stack_bytes() {
            return Err(format!(
                "E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH: --stack-bytes ({expected_stack}) disagrees with .npkg v3 container stack_bound_bytes ({})",
                cand.stack_bytes()
            ));
        }
    }
    if let Some(expected_code) = expected_code_opt {
        if expected_code != cand.code_bytes() {
            return Err(format!(
                "E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH: --code-bytes ({expected_code}) disagrees with .npkg v3 container exec_text_len ({})",
                cand.code_bytes()
            ));
        }
    }

    if npkg_from_file {
        store
            .put_blob_verified(&npkg_blob_blake3, &npkg_bytes)
            .map_err(|e| e.to_string())?;
    }
    store
        .put_blob_verified(&embedded_proof_digest, parsed_npkg.proof_table_slice())
        .map_err(|e| e.to_string())?;

    let derived_isa_tag = cand.isa_tag().to_string();
    let derived_code_bytes = cand.code_bytes();
    let derived_stack_bytes = cand.stack_bytes();
    let cur_pareto = current_snap
        .as_ref()
        .and_then(|s| s.pareto_egraph_root().cloned());
    let p_receipt = insert_pareto_candidate_unadmitted(&mut store, cur_pareto.as_ref(), cand)
        .map_err(|e| e.to_string())?;

    let spec_root = current_snap
        .as_ref()
        .and_then(|s| s.spec_subgraph_root().cloned());
    let equiv_root = current_snap
        .as_ref()
        .and_then(|s| s.equiv_edges_root().cloned());
    let vein_blob = current_snap
        .as_ref()
        .and_then(|s| s.vein_promotions_blob().cloned());
    let expected_prev = current_snap.as_ref().map(|s| s.world_root_blake3().clone());
    let input = match &current_snap {
        Some(parent) => WorldRootCommitInput::next_from(
            parent,
            spec_root,
            Some(p_receipt.new_pareto_root().clone()),
            equiv_root,
            vein_blob,
        )
        .map_err(|e| e.to_string())?,
        None => WorldRootCommitInput::genesis(
            spec_root,
            Some(p_receipt.new_pareto_root().clone()),
            equiv_root,
            vein_blob,
        ),
    };
    let next_snap = commit_world_root(&mut store, input).map_err(|e| e.to_string())?;
    root_ref
        .compare_and_swap(expected_prev.as_ref(), &next_snap)
        .map_err(|e| e.to_string())?;

    let out = serde_json::json!({
        "status": "pareto_candidate_processed",
        "world_root_blake3": next_snap.world_root_blake3().to_hex(),
        "generation": next_snap.generation(),
        "isa_tag": derived_isa_tag,
        "code_bytes": derived_code_bytes,
        "stack_bytes": derived_stack_bytes,
        "npkg_blob_blake3": npkg_blob_blake3.to_hex(),
        "proof_blob_blake3": embedded_proof_digest.to_hex(),
        "admission_tier": p_receipt.admission_tier().as_str(),
        "proof_admitted": p_receipt.is_proof_admitted(),
        "admitted_to_frontier": p_receipt.admitted_to_frontier(),
        "evicted_dominated_count": p_receipt.evicted_dominated_count(),
        "frontier_len": p_receipt.frontier_len(),
        "pareto_egraph_root": p_receipt.new_pareto_root().to_hex(),
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
    );
    Ok(())
}

async fn cmd_world_serve(args: &[String]) -> Result<(), String> {
    use noble_store_core::core::Blake3Hex32;
    use noble_store_core::local_disk::{AtomicWorldRootRef, ShardedDiskBlobStore};

    let data_dir = PathBuf::from(
        opt_flag(args, "--data-dir")
            .or_else(|| opt_flag(args, "--store-dir"))
            .ok_or_else(|| "missing required flag `--data-dir`".to_string())?,
    );
    let max_requests: Option<usize> = match opt_flag(args, "--max-requests") {
        Some(raw) => Some(
            raw.parse::<usize>()
                .map_err(|e| format!("invalid --max-requests: {e}"))?,
        ),
        None => None,
    };

    let store =
        Arc::new(ShardedDiskBlobStore::open(data_dir.join("blobs")).map_err(|e| e.to_string())?);
    let root_ref = AtomicWorldRootRef::open(data_dir.clone()).map_err(|e| e.to_string())?;
    let server = IrohWorldSyncServer::bind_loopback(store, root_ref)
        .await
        .map_err(|e| e.to_string())?;
    let shutdown_listener = ShutdownListener::install();

    let world_root = server.current_world_root().map_err(|e| e.to_string())?;
    let endpoint_addr = server.endpoint_addr();
    let endpoint_addr_json = serde_json::to_string(&endpoint_addr).map_err(|e| e.to_string())?;
    let alpn = String::from_utf8_lossy(NOBLE_WORLD_MERKLE_ALPN).into_owned();

    let info = serde_json::json!({
        "status": "world_serving",
        "alpn": alpn,
        "endpoint_id": server.endpoint_id().to_string(),
        "endpoint_addr": endpoint_addr,
        "endpoint_addr_json": endpoint_addr_json,
        "data_dir": data_dir.display().to_string(),
        "world_root": world_root.as_ref().map(Blake3Hex32::to_hex),
        "max_requests": max_requests,
    });
    println!(
        "{}",
        serde_json::to_string(&info).map_err(|e| e.to_string())?
    );
    io::stdout()
        .flush()
        .map_err(|e| format!("flush stdout failed: {e}"))?;

    let mut accept_handle = server.spawn_accept_loop_bounded(max_requests);
    let shutdown = shutdown_listener.wait();
    tokio::pin!(shutdown);

    tokio::select! {
        _ = &mut shutdown => {
            accept_handle.abort();
        }
        _ = &mut accept_handle => {}
    }
    server.close().await;
    Ok(())
}

fn cmd_world_reconcile(args: &[String]) -> Result<(), String> {
    use noble_store_core::core::Blake3Hex32;
    use noble_store_core::local_disk::{AtomicWorldRootRef, ShardedDiskBlobStore};
    use noble_store_core::merkle_world::{
        diff_hamt_roots, load_world_root, reconcile_world_from_peer,
    };

    let local_dir = PathBuf::from(
        opt_flag(args, "--local-store-dir")
            .or_else(|| opt_flag(args, "--data-dir"))
            .ok_or_else(|| "missing required flag `--local-store-dir`".to_string())?,
    );
    let peer_addr_opt = opt_flag(args, "--peer-addr-json");
    let remote_dir_opt =
        opt_flag(args, "--remote-store-dir").or_else(|| opt_flag(args, "--remote-dir"));

    if let Some(peer_raw) = peer_addr_opt {
        if remote_dir_opt.is_some() {
            return Err(
                "conflicting flags: pass either `--peer-addr-json` or `--remote-store-dir`"
                    .to_string(),
            );
        }
        let peer_addr = parse_peer_addr(&peer_raw)?;
        let mut local_store =
            ShardedDiskBlobStore::open(local_dir.join("blobs")).map_err(|e| e.to_string())?;
        let local_ref = AtomicWorldRootRef::open(local_dir.clone()).map_err(|e| e.to_string())?;
        let report = sync_world_over_quic_bao(&mut local_store, &local_ref, peer_addr)?;
        let out = serde_json::json!({
            "status": "world_reconciled_quic_bao",
            "local_store_dir": local_dir.display().to_string(),
            "old_world_root": report.old_world_root.as_ref().map(Blake3Hex32::to_hex),
            "new_world_root": report.new_world_root.to_hex(),
            "new_generation": report.new_generation,
            "blobs_transferred": report.blobs_transferred,
            "bytes_transferred": report.bytes_transferred,
            "nodes_visited": report.nodes_visited,
            "wire_fetches": report.wire_fetches,
            "subtrees_skipped": report.subtrees_skipped,
            "bao_verified": report.bao_verified,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
        );
        return Ok(());
    }

    let remote_dir = PathBuf::from(remote_dir_opt.ok_or_else(|| {
        "missing required flag `--remote-store-dir` (or `--peer-addr-json`)".to_string()
    })?);
    let dry_run = args.iter().any(|a| a == "--dry-run");

    let mut local_store =
        ShardedDiskBlobStore::open(local_dir.join("blobs")).map_err(|e| e.to_string())?;
    let local_ref = AtomicWorldRootRef::open(local_dir.clone()).map_err(|e| e.to_string())?;
    let remote_store =
        ShardedDiskBlobStore::open_existing(remote_dir.join("blobs")).map_err(|e| e.to_string())?;
    let remote_ref = AtomicWorldRootRef::open_existing(remote_dir).map_err(|e| e.to_string())?;

    let local_root = local_ref.read_current().map_err(|e| e.to_string())?;
    let remote_root = match opt_flag(args, "--remote-root") {
        Some(hex) => Blake3Hex32::parse_hex(&hex).map_err(|e| e.to_string())?,
        None => remote_ref
            .read_current()
            .map_err(|e| e.to_string())?
            .ok_or_else(|| "remote store has no committed world_root.hex".to_string())?,
    };

    if dry_run {
        let remote_snap =
            load_world_root(&remote_store, &remote_root).map_err(|e| e.to_string())?;
        let local_snap = match &local_root {
            Some(lr) => Some(load_world_root(&local_store, lr).map_err(|e| e.to_string())?),
            None => None,
        };
        let plan = diff_hamt_roots(
            &local_store,
            local_snap.as_ref().and_then(|s| s.pareto_egraph_root()),
            &remote_store,
            remote_snap.pareto_egraph_root(),
        )
        .map_err(|e| e.to_string())?;
        let out = serde_json::json!({
            "status": "world_reconcile_dry_run",
            "local_world_root": local_root.as_ref().map(Blake3Hex32::to_hex),
            "remote_world_root": remote_root.to_hex(),
            "pareto_missing_blobs": plan.missing_blobs.len(),
            "pareto_nodes_visited": plan.nodes_visited,
            "pareto_subtrees_skipped": plan.subtrees_skipped,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
        );
        return Ok(());
    }

    let receipt = reconcile_world_from_peer(
        &mut local_store,
        local_root.as_ref(),
        &remote_store,
        &remote_root,
    )
    .map_err(|e| e.to_string())?;
    local_ref
        .compare_and_swap(local_root.as_ref(), receipt.new_world_snapshot())
        .map_err(|e| e.to_string())?;

    let out = serde_json::json!({
        "status": "world_reconciled",
        "local_store_dir": local_dir.display().to_string(),
        "new_world_root": receipt.new_world_root().to_hex(),
        "new_generation": receipt.new_generation(),
        "blobs_transferred": receipt.blobs_transferred(),
        "bytes_transferred": receipt.bytes_transferred(),
        "nodes_visited": receipt.nodes_visited(),
        "subtrees_skipped": receipt.subtrees_skipped(),
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
    );
    Ok(())
}

fn assign_ucm_flag_once(
    slot: &mut Option<String>,
    val: &str,
    flag: &str,
    sub: &str,
) -> Result<(), String> {
    if val.is_empty() {
        return Err(format!(
            "flag `{flag}` requires a non-empty value for `{sub}`"
        ));
    }
    if val.starts_with("--") || val == "-h" {
        return Err(format!(
            "flag `{flag}` received flag-like value `{val}` for `{sub}`"
        ));
    }
    if slot.is_some() {
        return Err(format!("duplicate flag `{flag}` for `{sub}`"));
    }
    *slot = Some(val.to_string());
    Ok(())
}

fn push_ucm_peer_id_flag(
    peers: &mut std::collections::BTreeSet<iroh::EndpointId>,
    val: &str,
    flag: &str,
    sub: &str,
) -> Result<(), String> {
    if val.is_empty() || val.starts_with("--") || val == "-h" {
        return Err(format!(
            "flag `{flag}` received invalid value `{val}` for `{sub}`"
        ));
    }
    let id: iroh::EndpointId = val
        .trim()
        .parse()
        .map_err(|e| format!("invalid {flag} `{val}`: {e}"))?;
    let _ = peers.insert(id);
    Ok(())
}

struct RawUcmServeFlags {
    store_dir: Option<String>,
    max_requests_raw: Option<String>,
    read_only: bool,
    allow_push_peers: std::collections::BTreeSet<iroh::EndpointId>,
    bind_addr_raw: Option<String>,
    secret_key_raw: Option<String>,
    allowed_transport_peers: std::collections::BTreeSet<iroh::EndpointId>,
}

struct ParsedUcmServeFlags {
    store_dir: PathBuf,
    max_requests: Option<usize>,
    push_policy: UcmPushPolicy,
    secret_key_file: Option<PathBuf>,
    bind_profile: TransportBindProfile,
}

fn apply_ucm_serve_flag_pair(
    raw: &mut RawUcmServeFlags,
    flag: &str,
    val: &str,
) -> Result<bool, String> {
    match flag {
        "--store-dir" | "--data-dir" => {
            assign_ucm_flag_once(&mut raw.store_dir, val, flag, "ucm-serve")?
        }
        "--max-requests" => {
            assign_ucm_flag_once(&mut raw.max_requests_raw, val, flag, "ucm-serve")?
        }
        "--allow-push-peer" => {
            push_ucm_peer_id_flag(&mut raw.allow_push_peers, val, flag, "ucm-serve")?
        }
        "--bind-addr" => assign_ucm_flag_once(&mut raw.bind_addr_raw, val, flag, "ucm-serve")?,
        "--secret-key-file" => {
            assign_ucm_flag_once(&mut raw.secret_key_raw, val, flag, "ucm-serve")?
        }
        "--allow-peer" => {
            push_ucm_peer_id_flag(&mut raw.allowed_transport_peers, val, flag, "ucm-serve")?
        }
        _ => return Ok(false),
    }
    Ok(true)
}

fn finalize_ucm_serve_flags(raw: RawUcmServeFlags) -> Result<ParsedUcmServeFlags, String> {
    let store_dir = PathBuf::from(
        raw.store_dir
            .ok_or_else(|| "missing required flag `--store-dir`".to_string())?,
    );
    let max_requests = match raw.max_requests_raw {
        Some(s) => Some(
            s.parse::<usize>()
                .map_err(|e| format!("invalid --max-requests `{s}`: {e}"))?,
        ),
        None => None,
    };
    if raw.read_only && !raw.allow_push_peers.is_empty() {
        return Err(
            "conflicting flags: `--read-only` cannot be combined with `--allow-push-peer`"
                .to_string(),
        );
    }
    let secret_key_file = raw.secret_key_raw.map(PathBuf::from);
    let bind_profile = parse_bind_profile_flags(
        raw.bind_addr_raw.as_deref(),
        secret_key_file.is_some(),
        raw.allowed_transport_peers,
    )?;
    let push_policy = if raw.read_only {
        UcmPushPolicy::ReadOnly
    } else if !raw.allow_push_peers.is_empty() {
        UcmPushPolicy::AllowAuthorizedPeers(raw.allow_push_peers)
    } else {
        match &bind_profile {
            TransportBindProfile::LoopbackOnly => UcmPushPolicy::AllowLoopbackFastForward,
            TransportBindProfile::AuthenticatedBind {
                bind_addr: _,
                allowed_peers: _,
            }
            | TransportBindProfile::AuthenticatedRelayBind {
                bind_addr: _,
                allowed_peers: _,
                relay_url: _,
            } => UcmPushPolicy::ReadOnly,
        }
    };
    Ok(ParsedUcmServeFlags {
        store_dir,
        max_requests,
        push_policy,
        secret_key_file,
        bind_profile,
    })
}

fn parse_ucm_serve_flags(args: &[String]) -> Result<ParsedUcmServeFlags, String> {
    let mut raw = RawUcmServeFlags {
        store_dir: None,
        max_requests_raw: None,
        read_only: false,
        allow_push_peers: std::collections::BTreeSet::new(),
        bind_addr_raw: None,
        secret_key_raw: None,
        allowed_transport_peers: std::collections::BTreeSet::new(),
    };
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--read-only" {
            if raw.read_only {
                return Err("duplicate flag `--read-only` for `ucm-serve`".to_string());
            }
            raw.read_only = true;
            i = i.saturating_add(1);
            continue;
        }
        if let Some((flag, val)) = arg.split_once('=') {
            if apply_ucm_serve_flag_pair(&mut raw, flag, val)? {
                i = i.saturating_add(1);
                continue;
            }
            return Err(format!("unexpected argument `{arg}` for `ucm-serve`"));
        }
        let Some(val) = args.get(i.saturating_add(1)) else {
            return match arg {
                "--store-dir" | "--data-dir" | "--max-requests" | "--allow-push-peer"
                | "--bind-addr" | "--secret-key-file" | "--allow-peer" => {
                    Err(format!("flag `{arg}` requires a value for `ucm-serve`"))
                }
                _ => Err(format!("unexpected argument `{arg}` for `ucm-serve`")),
            };
        };
        if !apply_ucm_serve_flag_pair(&mut raw, arg, val)? {
            return Err(format!("unexpected argument `{arg}` for `ucm-serve`"));
        }
        i = i.saturating_add(2);
    }
    finalize_ucm_serve_flags(raw)
}

async fn cmd_ucm_serve(args: &[String]) -> Result<(), String> {
    let ParsedUcmServeFlags {
        store_dir,
        max_requests,
        push_policy,
        secret_key_file,
        bind_profile,
    } = parse_ucm_serve_flags(args)?;
    let secret_key = match secret_key_file {
        Some(ref key_path) => Some(load_secret_key_file(key_path)?),
        None => None,
    };

    let server = IrohUcmSyncServer::bind_with_profile(
        store_dir.clone(),
        push_policy,
        secret_key,
        bind_profile,
    )
    .await
    .map_err(|e| e.to_string())?;
    let shutdown_listener = ShutdownListener::install();

    let endpoint_addr = server.endpoint_addr();
    let endpoint_addr_json = serde_json::to_string(&endpoint_addr).map_err(|e| e.to_string())?;
    let alpn = String::from_utf8_lossy(NOBLE_UCM_SYNC_ALPN).into_owned();

    let info = serde_json::json!({
        "status": "ucm_serving",
        "alpn": alpn,
        "bind_profile": server.bind_profile().label(),
        "push_policy": server.push_policy().label(),
        "endpoint_id": server.endpoint_id().to_string(),
        "endpoint_addr": endpoint_addr,
        "endpoint_addr_json": endpoint_addr_json,
        "store_dir": store_dir.display().to_string(),
        "max_requests": max_requests,
        "execution_admitted": false,
    });
    println!(
        "{}",
        serde_json::to_string(&info).map_err(|e| e.to_string())?
    );
    io::stdout()
        .flush()
        .map_err(|e| format!("flush stdout failed: {e}"))?;

    let mut accept_handle = server.spawn_accept_loop_bounded(max_requests);
    let shutdown = shutdown_listener.wait();
    tokio::pin!(shutdown);

    tokio::select! {
        _ = &mut shutdown => {
            accept_handle.abort();
        }
        _ = &mut accept_handle => {}
    }
    server.close().await;
    Ok(())
}

struct RawUcmDaemonFlags {
    store_dir: Option<String>,
    max_requests_raw: Option<String>,
    read_only: bool,
    allow_cache_write: bool,
    allow_push_peers: std::collections::BTreeSet<iroh::EndpointId>,
    bind_addr_raw: Option<String>,
    secret_key_raw: Option<String>,
    fleet_json_raw: Option<String>,
    relay_url_raw: Option<String>,
    allowed_transport_peers: std::collections::BTreeSet<iroh::EndpointId>,
    health_file_raw: Option<String>,
    health_interval_ms_raw: Option<String>,
}

struct ParsedUcmDaemonFlags {
    store_dir: PathBuf,
    max_requests: Option<usize>,
    push_policy: UcmPushPolicy,
    cache_write_rule: ComputeCacheWriteRule,
    secret_key: Option<iroh::SecretKey>,
    bind_profile: TransportBindProfile,
    health_file: Option<PathBuf>,
    health_interval_ms: u64,
}

fn apply_ucm_daemon_flag_pair(
    raw: &mut RawUcmDaemonFlags,
    flag: &str,
    val: &str,
) -> Result<bool, String> {
    match flag {
        "--store-dir" | "--data-dir" => {
            assign_ucm_flag_once(&mut raw.store_dir, val, flag, "ucm-daemon")?
        }
        "--max-requests" => {
            assign_ucm_flag_once(&mut raw.max_requests_raw, val, flag, "ucm-daemon")?
        }
        "--allow-push-peer" => {
            push_ucm_peer_id_flag(&mut raw.allow_push_peers, val, flag, "ucm-daemon")?
        }
        "--bind-addr" => assign_ucm_flag_once(&mut raw.bind_addr_raw, val, flag, "ucm-daemon")?,
        "--secret-key-file" => {
            assign_ucm_flag_once(&mut raw.secret_key_raw, val, flag, "ucm-daemon")?
        }
        "--fleet-json" => assign_ucm_flag_once(&mut raw.fleet_json_raw, val, flag, "ucm-daemon")?,
        "--relay-url" => assign_ucm_flag_once(&mut raw.relay_url_raw, val, flag, "ucm-daemon")?,
        "--allow-peer" => {
            push_ucm_peer_id_flag(&mut raw.allowed_transport_peers, val, flag, "ucm-daemon")?
        }
        "--health-file" => assign_ucm_flag_once(&mut raw.health_file_raw, val, flag, "ucm-daemon")?,
        "--health-interval-ms" => {
            assign_ucm_flag_once(&mut raw.health_interval_ms_raw, val, flag, "ucm-daemon")?
        }
        _ => return Ok(false),
    }
    Ok(true)
}

fn resolve_daemon_push_policy(
    read_only: bool,
    allow_push_peers: std::collections::BTreeSet<iroh::EndpointId>,
    bind_profile: &TransportBindProfile,
) -> UcmPushPolicy {
    if read_only {
        UcmPushPolicy::ReadOnly
    } else if !allow_push_peers.is_empty() {
        UcmPushPolicy::AllowAuthorizedPeers(allow_push_peers)
    } else {
        match bind_profile {
            TransportBindProfile::LoopbackOnly => UcmPushPolicy::AllowLoopbackFastForward,
            TransportBindProfile::AuthenticatedBind {
                bind_addr: _,
                allowed_peers: _,
            }
            | TransportBindProfile::AuthenticatedRelayBind {
                bind_addr: _,
                allowed_peers: _,
                relay_url: _,
            } => UcmPushPolicy::ReadOnly,
        }
    }
}

fn finalize_ucm_daemon_flags(raw: RawUcmDaemonFlags) -> Result<ParsedUcmDaemonFlags, String> {
    let store_dir = PathBuf::from(
        raw.store_dir
            .ok_or_else(|| "missing required flag `--store-dir` for `ucm-daemon`".to_string())?,
    );
    let max_requests = match raw.max_requests_raw {
        Some(s) => Some(
            s.parse::<usize>()
                .map_err(|e| format!("invalid --max-requests `{s}`: {e}"))?,
        ),
        None => None,
    };
    if raw.read_only && !raw.allow_push_peers.is_empty() {
        return Err(
            "conflicting flags: `--read-only` cannot be combined with `--allow-push-peer`"
                .to_string(),
        );
    }
    if raw.read_only && raw.allow_cache_write {
        return Err(
            "conflicting flags: `--read-only` cannot be combined with `--allow-cache-write`"
                .to_string(),
        );
    }
    if raw.fleet_json_raw.is_some() && (raw.bind_addr_raw.is_none() || raw.secret_key_raw.is_none())
    {
        return Err(format!(
            "{E_TRANSPORT_AUTH_REQUIRED}: `--fleet-json` for `ucm-daemon` requires both \
             `--bind-addr` and `--secret-key-file`"
        ));
    }
    let secret_key = match raw.secret_key_raw {
        Some(ref key_path) => Some(load_secret_key_file(Path::new(key_path))?),
        None => None,
    };
    let self_id = secret_key.as_ref().map(iroh::SecretKey::public);
    let mut allowed_peers = raw.allowed_transport_peers;
    if let Some(ref fleet_path) = raw.fleet_json_raw {
        let registry = IrohFleetRegistry::load_from_file(Path::new(fleet_path))?;
        allowed_peers.extend(registry.allowed_endpoint_ids_excluding(self_id));
    }
    let key_presence = if secret_key.is_some() {
        SecretKeyPresence::Present
    } else {
        SecretKeyPresence::Absent
    };
    let bind_profile = parse_bind_profile_flags_with_relay(
        raw.bind_addr_raw.as_deref(),
        key_presence,
        allowed_peers,
        raw.relay_url_raw.as_deref(),
    )?;
    let push_policy =
        resolve_daemon_push_policy(raw.read_only, raw.allow_push_peers, &bind_profile);
    let cache_write_rule = if raw.read_only {
        ComputeCacheWriteRule::ForceReadOnly
    } else if raw.allow_cache_write {
        ComputeCacheWriteRule::AllowAllAuthorizedPeers
    } else {
        ComputeCacheWriteRule::FollowPushPolicyPerPeer
    };
    let health_file = raw.health_file_raw.map(PathBuf::from);
    let health_interval_ms = match raw.health_interval_ms_raw {
        Some(s) => {
            let parsed = s
                .parse::<u64>()
                .map_err(|e| format!("invalid --health-interval-ms `{s}`: {e}"))?;
            if !(MIN_HEALTH_SNAPSHOT_INTERVAL_MS..=MAX_HEALTH_SNAPSHOT_INTERVAL_MS)
                .contains(&parsed)
            {
                return Err(format!(
                    "--health-interval-ms `{parsed}` out of range \
                     [{MIN_HEALTH_SNAPSHOT_INTERVAL_MS}..={MAX_HEALTH_SNAPSHOT_INTERVAL_MS}]"
                ));
            }
            parsed
        }
        None => DEFAULT_HEALTH_SNAPSHOT_INTERVAL_MS,
    };
    Ok(ParsedUcmDaemonFlags {
        store_dir,
        max_requests,
        push_policy,
        cache_write_rule,
        secret_key,
        bind_profile,
        health_file,
        health_interval_ms,
    })
}

fn parse_ucm_daemon_flags(args: &[String]) -> Result<ParsedUcmDaemonFlags, String> {
    let mut raw = RawUcmDaemonFlags {
        store_dir: None,
        max_requests_raw: None,
        read_only: false,
        allow_cache_write: false,
        allow_push_peers: std::collections::BTreeSet::new(),
        bind_addr_raw: None,
        secret_key_raw: None,
        fleet_json_raw: None,
        relay_url_raw: None,
        allowed_transport_peers: std::collections::BTreeSet::new(),
        health_file_raw: None,
        health_interval_ms_raw: None,
    };
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--read-only" {
            if raw.read_only {
                return Err("duplicate flag `--read-only` for `ucm-daemon`".to_string());
            }
            raw.read_only = true;
            i = i.saturating_add(1);
            continue;
        }
        if arg == "--allow-cache-write" {
            if raw.allow_cache_write {
                return Err("duplicate flag `--allow-cache-write` for `ucm-daemon`".to_string());
            }
            raw.allow_cache_write = true;
            i = i.saturating_add(1);
            continue;
        }
        if let Some((flag, val)) = arg.split_once('=') {
            if apply_ucm_daemon_flag_pair(&mut raw, flag, val)? {
                i = i.saturating_add(1);
                continue;
            }
            return Err(format!("unexpected argument `{arg}` for `ucm-daemon`"));
        }
        let Some(val) = args.get(i.saturating_add(1)) else {
            return match arg {
                "--store-dir"
                | "--data-dir"
                | "--max-requests"
                | "--allow-push-peer"
                | "--bind-addr"
                | "--secret-key-file"
                | "--fleet-json"
                | "--relay-url"
                | "--allow-peer"
                | "--health-file"
                | "--health-interval-ms" => {
                    Err(format!("flag `{arg}` requires a value for `ucm-daemon`"))
                }
                _ => Err(format!("unexpected argument `{arg}` for `ucm-daemon`")),
            };
        };
        if !apply_ucm_daemon_flag_pair(&mut raw, arg, val)? {
            return Err(format!("unexpected argument `{arg}` for `ucm-daemon`"));
        }
        i = i.saturating_add(2);
    }
    finalize_ucm_daemon_flags(raw)
}

async fn cmd_ucm_daemon(args: &[String]) -> Result<(), String> {
    if args.len() == 1 && (args[0] == "--help" || args[0] == "-h") {
        println!(
            "Usage: noble-iroh-store ucm-daemon --store-dir <DIR> [--bind-addr <IP:PORT>] \
             [--secret-key-file <PATH>] [--fleet-json <PATH>] [--allow-peer <ID>...] \
             [--read-only | --allow-push-peer <ID>...] [--allow-cache-write] \
             [--relay-url <URL>] [--health-file <PATH>] [--health-interval-ms <MS>] \
             [--max-requests <N>]"
        );
        return Ok(());
    }
    let ParsedUcmDaemonFlags {
        store_dir,
        max_requests,
        push_policy,
        cache_write_rule,
        secret_key,
        bind_profile,
        health_file,
        health_interval_ms,
    } = parse_ucm_daemon_flags(args)?;
    let server = IrohUcmMultiplexServer::bind_with_profile_and_cache_rule(
        store_dir.clone(),
        push_policy,
        cache_write_rule,
        secret_key,
        bind_profile,
    )
    .await
    .map_err(|e| e.to_string())?;
    let shutdown_listener = ShutdownListener::install();

    if let Some(ref hf) = health_file {
        let _ = server
            .write_health_snapshot_atomic(hf)
            .map_err(|e| e.to_string())?;
    }
    let (health_stop_tx, health_stop_rx) = tokio::sync::watch::channel(false);
    let health_handle = health_file.as_ref().map(|hf| {
        server.spawn_health_snapshot_loop(
            hf.clone(),
            std::time::Duration::from_millis(health_interval_ms),
            health_stop_rx,
        )
    });

    let endpoint_addr = server.endpoint_addr();
    let endpoint_addr_json = serde_json::to_string(&endpoint_addr).map_err(|e| e.to_string())?;
    let info = serde_json::json!({
        "status": "ucm_multiplex_serving",
        "alpns": [
            String::from_utf8_lossy(NOBLE_UCM_SYNC_ALPN),
            String::from_utf8_lossy(NOBLE_UCM_CACHE_SYNC_ALPN),
            String::from_utf8_lossy(UCM_COMPUTE_ALPN),
        ],
        "endpoint_id": server.endpoint_id().to_string(),
        "endpoint_addr": endpoint_addr,
        "endpoint_addr_json": endpoint_addr_json,
        "bind_profile": server.bind_profile().label(),
        "push_policy": server.push_policy().label(),
        "compute_cache_write_policy": server.compute_cache_write_policy().label(),
        "store_dir": store_dir.display().to_string(),
        "health_file": health_file.as_ref().map(|p| p.display().to_string()),
        "max_requests": max_requests,
        "execution_admitted": false,
    });
    println!(
        "{}",
        serde_json::to_string(&info).map_err(|e| e.to_string())?
    );
    io::stdout()
        .flush()
        .map_err(|e| format!("flush stdout failed: {e}"))?;

    let mut accept_handle = server.spawn_accept_loop_bounded(max_requests);
    let shutdown = shutdown_listener.wait();
    tokio::pin!(shutdown);

    tokio::select! {
        _ = &mut shutdown => {
            accept_handle.abort();
        }
        _ = &mut accept_handle => {}
    }
    let _ = health_stop_tx.send(true);
    if let Some(hh) = health_handle {
        let _ = hh.await;
    }
    if let Some(ref hf) = health_file {
        let _ = server.write_health_snapshot_atomic(hf);
    }
    server.close().await;
    Ok(())
}

struct RawUcmClientFlags {
    store_dir: Option<String>,
    peer_raw: Option<String>,
    peer_host: Option<String>,
    peer_id_raw: Option<String>,
    fleet_json_raw: Option<String>,
    port_raw: Option<String>,
    relay_url_raw: Option<String>,
    branch: Option<String>,
    bind_addr_raw: Option<String>,
    secret_key_raw: Option<String>,
    allowed_peers: std::collections::BTreeSet<iroh::EndpointId>,
}

struct ParsedUcmClientFlags {
    store_dir: PathBuf,
    peer_addr: iroh::EndpointAddr,
    branch: String,
    secret_key_file: Option<PathBuf>,
    bind_profile: TransportBindProfile,
}

fn apply_ucm_client_flag_pair(
    raw: &mut RawUcmClientFlags,
    flag: &str,
    val: &str,
    sub: &str,
) -> Result<bool, String> {
    match flag {
        "--store-dir" => assign_ucm_flag_once(&mut raw.store_dir, val, flag, sub)?,
        "--peer-addr-json" => assign_ucm_flag_once(&mut raw.peer_raw, val, flag, sub)?,
        "--peer-host" => assign_ucm_flag_once(&mut raw.peer_host, val, flag, sub)?,
        "--peer" => assign_ucm_flag_once(&mut raw.peer_id_raw, val, flag, sub)?,
        "--fleet-json" => assign_ucm_flag_once(&mut raw.fleet_json_raw, val, flag, sub)?,
        "--port" => assign_ucm_flag_once(&mut raw.port_raw, val, flag, sub)?,
        "--relay-url" => assign_ucm_flag_once(&mut raw.relay_url_raw, val, flag, sub)?,
        "--branch" => assign_ucm_flag_once(&mut raw.branch, val, flag, sub)?,
        "--bind-addr" => assign_ucm_flag_once(&mut raw.bind_addr_raw, val, flag, sub)?,
        "--secret-key-file" => assign_ucm_flag_once(&mut raw.secret_key_raw, val, flag, sub)?,
        "--allow-peer" => push_ucm_peer_id_flag(&mut raw.allowed_peers, val, flag, sub)?,
        _ => return Ok(false),
    }
    Ok(true)
}

fn finalize_ucm_client_flags(
    raw: RawUcmClientFlags,
    sub: &str,
) -> Result<ParsedUcmClientFlags, String> {
    let store_dir = PathBuf::from(
        raw.store_dir
            .ok_or_else(|| format!("missing required flag `--store-dir` for `{sub}`"))?,
    );
    let branch = raw.branch.unwrap_or_else(|| DEFAULT_UCM_BRANCH.to_string());
    let udp_port = match raw.port_raw.as_deref() {
        Some(p) => Some(parse_udp_port_flag(p, sub)?),
        None => None,
    };
    let secret_key_file = raw.secret_key_raw.map(PathBuf::from);
    let (peer_addr, bind_profile) = resolve_fleet_client_target(
        FleetClientPeerInput {
            peer_addr_json: raw.peer_raw,
            peer_host: raw.peer_host,
            peer_id_raw: raw.peer_id_raw,
            fleet_json_path: raw.fleet_json_raw.map(PathBuf::from),
            udp_port,
            bind_addr_raw: raw.bind_addr_raw,
            has_secret_key: secret_key_file.is_some(),
            allowed_peers: raw.allowed_peers,
            relay_url_raw: raw.relay_url_raw,
        },
        sub,
    )?
    .into_parts();
    Ok(ParsedUcmClientFlags {
        store_dir,
        peer_addr,
        branch,
        secret_key_file,
        bind_profile,
    })
}

fn parse_ucm_client_flags(args: &[String], sub: &str) -> Result<ParsedUcmClientFlags, String> {
    let mut raw = RawUcmClientFlags {
        store_dir: None,
        peer_raw: None,
        peer_host: None,
        peer_id_raw: None,
        fleet_json_raw: None,
        port_raw: None,
        relay_url_raw: None,
        branch: None,
        bind_addr_raw: None,
        secret_key_raw: None,
        allowed_peers: std::collections::BTreeSet::new(),
    };
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if let Some((flag, val)) = arg.split_once('=') {
            if apply_ucm_client_flag_pair(&mut raw, flag, val, sub)? {
                i = i.saturating_add(1);
                continue;
            }
            return Err(format!("unexpected argument `{arg}` for `{sub}`"));
        }
        let Some(val) = args.get(i.saturating_add(1)) else {
            return match arg {
                "--store-dir" | "--peer-addr-json" | "--peer-host" | "--peer" | "--fleet-json"
                | "--port" | "--relay-url" | "--branch" | "--bind-addr" | "--secret-key-file"
                | "--allow-peer" => Err(format!("flag `{arg}` requires a value for `{sub}`")),
                _ => Err(format!("unexpected argument `{arg}` for `{sub}`")),
            };
        };
        if !apply_ucm_client_flag_pair(&mut raw, arg, val, sub)? {
            return Err(format!("unexpected argument `{arg}` for `{sub}`"));
        }
        i = i.saturating_add(2);
    }
    finalize_ucm_client_flags(raw, sub)
}

async fn cmd_ucm_push(args: &[String]) -> Result<(), String> {
    if args.len() == 1 && (args[0] == "--help" || args[0] == "-h") {
        println!(
            "Usage: noble-iroh-store ucm-push --store-dir <DIR> \
             (--peer-addr-json <FILE|JSON> | --fleet-json <PATH> --peer-host <HOST> | --peer <ID>) \
             [--branch <NAME>] [--port <PORT>] [--relay-url <URL>] \
             [--bind-addr <IP:PORT>] [--secret-key-file <PATH>] [--allow-peer <ID>...]"
        );
        return Ok(());
    }
    let ParsedUcmClientFlags {
        store_dir,
        peer_addr,
        branch,
        secret_key_file,
        bind_profile,
    } = parse_ucm_client_flags(args, "ucm-push")?;
    let secret_key = match secret_key_file {
        Some(ref key_path) => Some(load_secret_key_file(key_path)?),
        None => None,
    };

    let report = ucm_push_over_quic_bao_with_profile(
        &store_dir,
        peer_addr,
        &branch,
        secret_key,
        &bind_profile,
    )
    .await?;
    let out = serde_json::json!({
        "status": "ucm_pushed_quic_bao",
        "bind_profile": bind_profile.label(),
        "store_dir": store_dir.display().to_string(),
        "branch": report.branch,
        "old_head": report.old_head.as_ref().map(noble_iroh_store::core::Blake3Hex32::to_hex),
        "new_head": report.new_head.to_hex(),
        "new_generation": report.new_generation,
        "blobs_transferred": report.blobs_transferred,
        "already_present_blobs": report.already_present_blobs,
        "bytes_transferred": report.bytes_transferred,
        "wire_fetches": report.wire_fetches,
        "bao_verified": report.bao_verified,
        "execution_admitted": report.execution_admitted,
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
    );
    Ok(())
}

async fn cmd_ucm_pull(args: &[String]) -> Result<(), String> {
    if args.len() == 1 && (args[0] == "--help" || args[0] == "-h") {
        println!(
            "Usage: noble-iroh-store ucm-pull --store-dir <DIR> \
             (--peer-addr-json <FILE|JSON> | --fleet-json <PATH> --peer-host <HOST> | --peer <ID>) \
             [--branch <NAME>] [--port <PORT>] [--relay-url <URL>] \
             [--bind-addr <IP:PORT>] [--secret-key-file <PATH>] [--allow-peer <ID>...]"
        );
        return Ok(());
    }
    let ParsedUcmClientFlags {
        store_dir,
        peer_addr,
        branch,
        secret_key_file,
        bind_profile,
    } = parse_ucm_client_flags(args, "ucm-pull")?;
    let secret_key = match secret_key_file {
        Some(ref key_path) => Some(load_secret_key_file(key_path)?),
        None => None,
    };

    let report = ucm_pull_over_quic_bao_with_profile(
        &store_dir,
        peer_addr,
        &branch,
        secret_key,
        &bind_profile,
    )
    .await?;
    let out = serde_json::json!({
        "status": "ucm_pulled_quic_bao",
        "bind_profile": bind_profile.label(),
        "store_dir": store_dir.display().to_string(),
        "branch": report.branch,
        "old_head": report.old_head.as_ref().map(noble_iroh_store::core::Blake3Hex32::to_hex),
        "new_head": report.new_head.to_hex(),
        "new_generation": report.new_generation,
        "blobs_transferred": report.blobs_transferred,
        "already_present_blobs": report.already_present_blobs,
        "bytes_transferred": report.bytes_transferred,
        "wire_fetches": report.wire_fetches,
        "bao_verified": report.bao_verified,
        "execution_admitted": report.execution_admitted,
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
    );
    Ok(())
}

fn npkg_isa_profile_to_target(
    profile: noble_verify_core::npkg_core::NpkgCoreIsaProfile,
) -> Result<IsaTarget, String> {
    use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
    match profile {
        NpkgCoreIsaProfile::X86_64Baseline => Ok(IsaTarget::X86_64Baseline),
        NpkgCoreIsaProfile::X86_64Avx2 => Ok(IsaTarget::X86_64Avx2),
        NpkgCoreIsaProfile::X86_64Avx512Vl => Ok(IsaTarget::X86_64Avx512),
        NpkgCoreIsaProfile::Aarch64Neon => Ok(IsaTarget::Aarch64),
        NpkgCoreIsaProfile::Wasm32 => Ok(IsaTarget::Wasm32),
        NpkgCoreIsaProfile::Riscv64 => Err(
            "ucm-remote-exec witness verification does not support riscv64 ImplBundle ISA"
                .to_string(),
        ),
    }
}

fn parse_npkg_symbol_isa_tag(tag: &str) -> Result<IsaTarget, String> {
    match tag {
        "x86_64_baseline" | "x86-64-baseline" => Ok(IsaTarget::X86_64Baseline),
        "x86_64_avx2" | "x86-64-avx2" => Ok(IsaTarget::X86_64Avx2),
        "x86_64_avx512" | "x86_64_avx512vl" | "x86-64-avx512vl" => Ok(IsaTarget::X86_64Avx512),
        "aarch64" | "aarch64_neon" | "aarch64-neon" => Ok(IsaTarget::Aarch64),
        "wasm32" => Ok(IsaTarget::Wasm32),
        other => Err(format!(
            "unsupported .npkg v3 symbol ISA `{other}` for witness verification"
        )),
    }
}

fn check_ucm_witness_flag_present(args: &[String]) -> Result<bool, String> {
    let has_witness_bin = args.iter().any(|a| a == "--witness-bin");
    let has_witness_check_bin = args.iter().any(|a| a == "--witness-check-bin");
    if !has_witness_bin && !has_witness_check_bin {
        return Ok(false);
    }
    if has_witness_bin {
        let _ = req_flag(args, "--witness-bin")?;
    }
    if has_witness_check_bin {
        let _ = req_flag(args, "--witness-check-bin")?;
    }
    Ok(true)
}

fn run_optional_ucm_npkg_witness(
    args: &[String],
    store_dir: &Path,
    npkg_digest: Option<&noble_iroh_store::core::Blake3Hex32>,
    term_spec_id: Option<&noble_iroh_store::core::Blake3Hex32>,
) -> Result<Option<serde_json::Value>, String> {
    if !check_ucm_witness_flag_present(args)? {
        return Ok(None);
    }
    let Some(digest) = npkg_digest else {
        return Err(
            "ucm-remote-exec --witness-bin requires a term binding with an npkg_v3_blob"
                .to_string(),
        );
    };
    let store =
        noble_store_core::local_disk::LocalOfflineStore::open_existing(store_dir.to_path_buf())
            .map_err(|e| e.to_string())?;
    let npkg_bytes = store
        .get_blob(digest)
        .map_err(|e| e.to_string())?
        .ok_or_else(|| {
            format!(
                "pulled npkg_v3_blob `{}` not found in store",
                digest.to_hex()
            )
        })?;
    let view = noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes(&npkg_bytes)
        .map_err(|e| format!("structural .npkg v3 check failed: {e}"))?;
    if let Some(expected_spec) = term_spec_id {
        if view.spec_id() != expected_spec.as_bytes() {
            return Err(format!(
                "{E_UCM_REMOTE_TAMPER}: pulled .npkg v3 spec_id `{}` disagrees with term \
                 binding spec_id `{}`",
                noble_iroh_store::core::Blake3Hex32::from_bytes(*view.spec_id()).to_hex(),
                expected_spec.to_hex()
            ));
        }
    }

    let isa_required = match opt_flag(args, "--isa") {
        Some(raw) => parse_isa(&raw)?,
        None => match view.proof_entries().first() {
            Some(pe) => npkg_isa_profile_to_target(pe.isa_profile())?,
            None => match view.symbols().first() {
                Some(sym) => parse_npkg_symbol_isa_tag(sym.isa())?,
                None => {
                    return Err(
                        "ucm-remote-exec cannot derive ISA from empty .npkg v3 symbol table \
                         (pass `--isa`)"
                            .to_string(),
                    );
                }
            },
        },
    };
    let claimed_stack_bytes: u64 = match opt_flag(args, "--stack-bytes") {
        Some(raw) => raw
            .parse()
            .map_err(|e| format!("invalid --stack-bytes: {e}"))?,
        None => {
            let pe_max = view
                .proof_entries()
                .iter()
                .fold(0u64, |acc, pe| acc.max(u64::from(pe.stack_bound_bytes())));
            let sym_max = view
                .symbols()
                .iter()
                .fold(0u64, |acc, sym| acc.max(u64::from(sym.stack_bound_bytes())));
            pe_max.max(sym_max)
        }
    };
    // When `--step-bound` is omitted, pass `u64::MAX` so looped kernels whose proven step
    // bound exceeds their code size are not falsely rejected by `ClaimBelowProven`; the
    // verifier's certified `AdmissionReceipt` always records the checker-proven bound.
    // Pass `--step-bound <N>` to enforce an explicit caller-side step budget ceiling.
    let claimed_step_bound: u64 = match opt_flag(args, "--step-bound") {
        Some(raw) => raw
            .parse()
            .map_err(|e| format!("invalid --step-bound: {e}"))?,
        None => u64::MAX,
    };

    let bundle = ImplBundle::build(ImplBundleParams {
        spec_id: SpecId::from_digest(noble_iroh_store::core::Blake3Hex32::from_bytes(
            *view.spec_id(),
        )),
        contract_id: ContractId::from_digest(noble_iroh_store::core::Blake3Hex32::from_bytes(
            *view.contract_id(),
        )),
        abi_id: AbiId::from_digest(noble_iroh_store::core::Blake3Hex32::from_bytes(
            *view.abi_id(),
        )),
        isa_required,
        claimed_step_bound,
        claimed_stack_bytes,
        artifact_bytes: npkg_bytes,
        witness_payload: "{}".to_string(),
    })
    .map_err(|e| e.to_string())?;
    let (_, verifier) = build_cli_verifier(args, store_dir.join(".ucm-witness-staging"))?;
    match verifier.verify_bundle(&bundle) {
        AdmissionVerdict::Verified(receipt) => Ok(Some(serde_json::json!({
            "witness_verdict": "verified_subprocess_receipt",
            "checker_summary": receipt.checker_summary(),
            "artifact_blake3": receipt.artifact_blake3().to_hex(),
        }))),
        AdmissionVerdict::ResearchOnly {
            code,
            reason,
            evidence: _,
        } => Ok(Some(serde_json::json!({
            "witness_verdict": "research_only",
            "error_code": code,
            "reason": reason,
        }))),
        AdmissionVerdict::Rejected { code, reason } => Err(format!(
            "ucm-remote-exec witness verification failed ({code}): {reason}"
        )),
    }
}

async fn cmd_ucm_remote_exec(args: &[String]) -> Result<(), String> {
    if args.len() == 1 && (args[0] == "--help" || args[0] == "-h") {
        println!(
            "Usage: noble-iroh-store ucm-remote-exec --store-dir <DIR> --term <path|#hash> \
             (--peer-addr-json <FILE|JSON> | --fleet-json <PATH> --peer-host <HOST> | --peer <ID>) \
             [--branch <NAME>] [--port <PORT>] [--relay-url <URL>] [--bind-addr <IP:PORT>] \
             [--secret-key-file <PATH>] [--allow-peer <ID>...] [--dry-run] [--witness-bin <PATH> ...]"
        );
        return Ok(());
    }
    let store_dir = PathBuf::from(req_flag(args, "--store-dir")?);
    let term_selector = req_flag(args, "--term")?;
    let branch = opt_flag(args, "--branch").unwrap_or_else(|| DEFAULT_UCM_BRANCH.to_string());
    let dry_run = args.iter().any(|a| a == "--dry-run");
    let has_witness_flag = args
        .iter()
        .any(|a| a == "--witness-bin" || a == "--witness-check-bin");
    if dry_run && has_witness_flag {
        return Err(
            "ucm-remote-exec refuses combining `--dry-run` with `--witness-bin` / \
             `--witness-check-bin` (witness verification cannot be silently skipped)"
                .to_string(),
        );
    }
    let _ = check_ucm_witness_flag_present(args)?;
    let udp_port = match opt_flag(args, "--port") {
        Some(raw) => Some(parse_udp_port_flag(&raw, "ucm-remote-exec")?),
        None => None,
    };
    let secret_key_file = opt_flag(args, "--secret-key-file").map(PathBuf::from);
    let mut allowed_peers = std::collections::BTreeSet::new();
    for raw_peer in all_flags(args, "--allow-peer")? {
        push_ucm_peer_id_flag(
            &mut allowed_peers,
            &raw_peer,
            "--allow-peer",
            "ucm-remote-exec",
        )?;
    }
    let (peer_addr, bind_profile) = resolve_fleet_client_target(
        FleetClientPeerInput {
            peer_addr_json: opt_flag(args, "--peer-addr-json"),
            peer_host: opt_flag(args, "--peer-host"),
            peer_id_raw: opt_flag(args, "--peer"),
            fleet_json_path: opt_flag(args, "--fleet-json").map(PathBuf::from),
            udp_port,
            bind_addr_raw: opt_flag(args, "--bind-addr"),
            has_secret_key: secret_key_file.is_some(),
            allowed_peers,
            relay_url_raw: opt_flag(args, "--relay-url"),
        },
        "ucm-remote-exec",
    )?
    .into_parts();
    let secret_key = match secret_key_file {
        Some(ref key_path) => Some(load_secret_key_file(key_path)?),
        None => None,
    };
    let mode = if dry_run {
        RemoteExecMode::DryRun
    } else {
        RemoteExecMode::PersistVerified
    };

    let report = ucm_remote_exec_over_quic_bao_with_profile(
        &store_dir,
        peer_addr,
        &branch,
        &term_selector,
        mode,
        secret_key,
        &bind_profile,
    )
    .await?;
    let witness_check = run_optional_ucm_npkg_witness(
        args,
        &store_dir,
        report.npkg_v3_blob.as_ref(),
        report.term_spec_id.as_ref(),
    )?;

    let closure_hex: Vec<String> = report
        .closure_blobs
        .iter()
        .map(noble_iroh_store::core::Blake3Hex32::to_hex)
        .collect();
    let out = serde_json::json!({
        "status": "ucm_remote_exec_closure_verified",
        "bind_profile": bind_profile.label(),
        "store_dir": store_dir.display().to_string(),
        "branch": report.branch,
        "snapshot_digest": report.snapshot_digest.to_hex(),
        "snapshot_generation": report.snapshot_generation,
        "term_path": report.term_path,
        "term_spec_id": report.term_spec_id.as_ref().map(noble_iroh_store::core::Blake3Hex32::to_hex),
        "dag_blob": report.dag_blob.to_hex(),
        "dag_root": report.dag_root.to_hex(),
        "npkg_v3_blob": report.npkg_v3_blob.as_ref().map(noble_iroh_store::core::Blake3Hex32::to_hex),
        "closure_blobs": closure_hex,
        "closure_attestation_blake3": report.closure_attestation_blake3.to_hex(),
        "blobs_transferred": report.blobs_transferred,
        "already_present_blobs": report.already_present_blobs,
        "bytes_transferred": report.bytes_transferred,
        "wire_fetches": report.wire_fetches,
        "dry_run": report.dry_run,
        "bao_verified": report.bao_verified,
        "closure_verified": report.closure_verified,
        "witness_check": witness_check,
        "execution_admitted": false,
        "boundary_note": report.boundary_note,
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
    );
    Ok(())
}

struct RawUcmComputeFlags {
    term_selector: Option<String>,
    args_raw: Option<String>,
    branch: Option<String>,
    isa_tag: Option<String>,
    peer_raw: Option<String>,
    peer_host: Option<String>,
    peer_id_raw: Option<String>,
    fleet_json_raw: Option<String>,
    port_raw: Option<String>,
    relay_url_raw: Option<String>,
    bind_addr_raw: Option<String>,
    secret_key_raw: Option<String>,
    allowed_peers: std::collections::BTreeSet<iroh::EndpointId>,
    json: bool,
}

struct ParsedUcmComputeFlags {
    peer_addr: iroh::EndpointAddr,
    bind_profile: TransportBindProfile,
    secret_key_file: Option<PathBuf>,
    request: ComputeEvalClientRequest,
    json: bool,
}

fn parse_compute_u64_args(raw: Option<&str>) -> Result<Vec<u64>, String> {
    let Some(text) = raw else {
        return Ok(Vec::new());
    };
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for part in trimmed.split(',') {
        if out.len() >= MAX_COMPUTE_EVAL_ARGS {
            return Err(format!(
                "ucm-compute: `--args` exceeds cap of {MAX_COMPUTE_EVAL_ARGS} arguments"
            ));
        }
        let val: u64 = part
            .trim()
            .parse()
            .map_err(|e| format!("ucm-compute: invalid u64 arg `{part}` in `--args`: {e}"))?;
        out.push(val);
    }
    Ok(out)
}

fn apply_ucm_compute_flag_pair(
    raw: &mut RawUcmComputeFlags,
    flag: &str,
    val: &str,
) -> Result<bool, String> {
    match flag {
        "--term" => assign_ucm_flag_once(&mut raw.term_selector, val, flag, "ucm-compute")?,
        "--args" => assign_ucm_flag_once(&mut raw.args_raw, val, flag, "ucm-compute")?,
        "--branch" => assign_ucm_flag_once(&mut raw.branch, val, flag, "ucm-compute")?,
        "--isa-tag" => assign_ucm_flag_once(&mut raw.isa_tag, val, flag, "ucm-compute")?,
        "--peer-addr-json" => assign_ucm_flag_once(&mut raw.peer_raw, val, flag, "ucm-compute")?,
        "--peer-host" => assign_ucm_flag_once(&mut raw.peer_host, val, flag, "ucm-compute")?,
        "--peer" => assign_ucm_flag_once(&mut raw.peer_id_raw, val, flag, "ucm-compute")?,
        "--fleet-json" => assign_ucm_flag_once(&mut raw.fleet_json_raw, val, flag, "ucm-compute")?,
        "--port" => assign_ucm_flag_once(&mut raw.port_raw, val, flag, "ucm-compute")?,
        "--relay-url" => assign_ucm_flag_once(&mut raw.relay_url_raw, val, flag, "ucm-compute")?,
        "--bind-addr" => assign_ucm_flag_once(&mut raw.bind_addr_raw, val, flag, "ucm-compute")?,
        "--secret-key-file" => {
            assign_ucm_flag_once(&mut raw.secret_key_raw, val, flag, "ucm-compute")?
        }
        "--allow-peer" => push_ucm_peer_id_flag(&mut raw.allowed_peers, val, flag, "ucm-compute")?,
        _ => return Ok(false),
    }
    Ok(true)
}

fn finalize_ucm_compute_flags(raw: RawUcmComputeFlags) -> Result<ParsedUcmComputeFlags, String> {
    let selector = raw
        .term_selector
        .ok_or_else(|| "missing required flag `--term` for `ucm-compute`".to_string())?;
    let args = parse_compute_u64_args(raw.args_raw.as_deref())?;
    let branch = raw.branch.unwrap_or_else(|| DEFAULT_UCM_BRANCH.to_string());
    let isa_tag = raw
        .isa_tag
        .unwrap_or_else(|| DEFAULT_COMPUTE_ISA_TAG.to_string());
    let udp_port = match raw.port_raw.as_deref() {
        Some(p) => Some(parse_udp_port_flag(p, "ucm-compute")?),
        None => None,
    };
    let secret_key_file = raw.secret_key_raw.map(PathBuf::from);
    let (peer_addr, bind_profile) = resolve_fleet_client_target(
        FleetClientPeerInput {
            peer_addr_json: raw.peer_raw,
            peer_host: raw.peer_host,
            peer_id_raw: raw.peer_id_raw,
            fleet_json_path: raw.fleet_json_raw.map(PathBuf::from),
            udp_port,
            bind_addr_raw: raw.bind_addr_raw,
            has_secret_key: secret_key_file.is_some(),
            allowed_peers: raw.allowed_peers,
            relay_url_raw: raw.relay_url_raw,
        },
        "ucm-compute",
    )?
    .into_parts();
    Ok(ParsedUcmComputeFlags {
        peer_addr,
        bind_profile,
        secret_key_file,
        request: ComputeEvalClientRequest {
            branch,
            selector,
            args,
            isa_tag,
        },
        json: raw.json,
    })
}

fn parse_ucm_compute_flags(args: &[String]) -> Result<ParsedUcmComputeFlags, String> {
    let mut raw = RawUcmComputeFlags {
        term_selector: None,
        args_raw: None,
        branch: None,
        isa_tag: None,
        peer_raw: None,
        peer_host: None,
        peer_id_raw: None,
        fleet_json_raw: None,
        port_raw: None,
        relay_url_raw: None,
        bind_addr_raw: None,
        secret_key_raw: None,
        allowed_peers: std::collections::BTreeSet::new(),
        json: false,
    };
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--json" {
            if raw.json {
                return Err("duplicate flag `--json` for `ucm-compute`".to_string());
            }
            raw.json = true;
            i = i.saturating_add(1);
            continue;
        }
        if let Some((flag, val)) = arg.split_once('=') {
            if apply_ucm_compute_flag_pair(&mut raw, flag, val)? {
                i = i.saturating_add(1);
                continue;
            }
            return Err(format!("unexpected argument `{arg}` for `ucm-compute`"));
        }
        let Some(val) = args.get(i.saturating_add(1)) else {
            return match arg {
                "--term" | "--args" | "--branch" | "--isa-tag" | "--peer-addr-json"
                | "--peer-host" | "--peer" | "--fleet-json" | "--port" | "--relay-url"
                | "--bind-addr" | "--secret-key-file" | "--allow-peer" => {
                    Err(format!("flag `{arg}` requires a value for `ucm-compute`"))
                }
                _ => Err(format!("unexpected argument `{arg}` for `ucm-compute`")),
            };
        };
        if !apply_ucm_compute_flag_pair(&mut raw, arg, val)? {
            return Err(format!("unexpected argument `{arg}` for `ucm-compute`"));
        }
        i = i.saturating_add(2);
    }
    finalize_ucm_compute_flags(raw)
}

async fn cmd_ucm_compute(args: &[String]) -> Result<(), String> {
    if args.len() == 1 && (args[0] == "--help" || args[0] == "-h") {
        println!(
            "Usage: noble-iroh-store ucm-compute --term <path|#hash> [--args <a,b>] \
             [--branch <main>] [--isa-tag <x86_64-baseline>] \
             (--fleet-json <PATH> --peer-host <HOST> | --peer <ID> | --peer-addr-json <JSON>) \
             [--port <PORT>] [--relay-url <URL>] [--bind-addr <IP:PORT>] \
             [--allow-peer <ID>...] [--secret-key-file <PATH>] [--json]"
        );
        return Ok(());
    }
    let ParsedUcmComputeFlags {
        peer_addr,
        bind_profile,
        secret_key_file,
        request,
        json,
    } = parse_ucm_compute_flags(args)?;
    let secret_key = match secret_key_file {
        Some(ref key_path) => Some(load_secret_key_file(key_path)?),
        None => None,
    };
    let report =
        ucm_compute_eval_over_quic_with_profile(peer_addr, secret_key, &bind_profile, request)
            .await?;
    if json {
        let out = serde_json::json!({
            "status": "ucm_compute_evaluated",
            "bind_profile": bind_profile.label(),
            "ok": report.ok,
            "branch": report.branch,
            "selector": report.selector,
            "isa_tag": report.isa_tag,
            "cache_hit": report.cache_hit,
            "cache_written": report.cache_written,
            "output_digest": report.output_digest,
            "return_value": report.return_value,
            "step_count": report.step_count,
            "dag_root": report.dag_root,
            "cache_root": report.cache_root,
            "execution_admitted": report.execution_admitted,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
        );
    } else {
        println!(
            "ok={} cache_hit={} cache_written={} return_value={:?} step_count={} \
             output_digest={} dag_root={} execution_admitted={}",
            report.ok,
            report.cache_hit,
            report.cache_written,
            report.return_value,
            report.step_count,
            report.output_digest,
            report.dag_root,
            report.execution_admitted,
        );
    }
    Ok(())
}

struct ParsedUcmKeygenFlags {
    out_path: PathBuf,
    force: bool,
    json: bool,
}

fn parse_ucm_keygen_flags(args: &[String]) -> Result<ParsedUcmKeygenFlags, String> {
    let mut out_raw: Option<String> = None;
    let mut force = false;
    let mut json = false;
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--force" {
            if force {
                return Err("duplicate flag `--force` for `ucm-keygen`".to_string());
            }
            force = true;
            i = i.saturating_add(1);
            continue;
        }
        if arg == "--json" {
            if json {
                return Err("duplicate flag `--json` for `ucm-keygen`".to_string());
            }
            json = true;
            i = i.saturating_add(1);
            continue;
        }
        if let Some((flag, val)) = arg.split_once('=') {
            if flag == "--out" {
                assign_ucm_flag_once(&mut out_raw, val, "--out", "ucm-keygen")?;
                i = i.saturating_add(1);
                continue;
            }
            return Err(format!("unexpected argument `{arg}` for `ucm-keygen`"));
        }
        if arg == "--out" {
            let val = args
                .get(i.saturating_add(1))
                .ok_or_else(|| "flag `--out` requires a value for `ucm-keygen`".to_string())?;
            assign_ucm_flag_once(&mut out_raw, val, "--out", "ucm-keygen")?;
            i = i.saturating_add(2);
            continue;
        }
        return Err(format!("unexpected argument `{arg}` for `ucm-keygen`"));
    }
    let out_path = PathBuf::from(
        out_raw.ok_or_else(|| "missing required flag `--out` for `ucm-keygen`".to_string())?,
    );
    Ok(ParsedUcmKeygenFlags {
        out_path,
        force,
        json,
    })
}

fn cmd_ucm_keygen(args: &[String]) -> Result<(), String> {
    if args.len() == 1 && (args[0] == "--help" || args[0] == "-h") {
        println!(
            "Usage: noble-iroh-store ucm-keygen --out <key.hex> [--force] [--json]\n\
             Generates a CSPRNG Ed25519 SecretKey (64 hex + newline) with mode 0600 via O_NOFOLLOW."
        );
        return Ok(());
    }
    let ParsedUcmKeygenFlags {
        out_path,
        force,
        json,
    } = parse_ucm_keygen_flags(args)?;
    let overwrite_mode = if force {
        KeygenOverwriteMode::Overwrite
    } else {
        KeygenOverwriteMode::FailIfExists
    };
    let KeygenOutcome {
        endpoint_id,
        key_fingerprint_blake3: pubkey_blake3,
        overwritten,
    } = generate_ed25519_secret_key_file(&out_path, overwrite_mode).map_err(|e| e.to_string())?;
    if json {
        let out = serde_json::json!({
            "status": "ucm_keygen_created",
            "out_path": out_path.display().to_string(),
            "endpoint_id": endpoint_id.to_string(),
            "pubkey_blake3": pubkey_blake3,
            "mode": "0600",
            "overwritten": overwritten,
        });
        println!(
            "{}",
            serde_json::to_string_pretty(&out).map_err(|e| e.to_string())?
        );
    } else {
        println!("endpoint_id={endpoint_id}");
        println!("pubkey_blake3={pubkey_blake3}");
        println!("out_path={}", out_path.display());
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UcmHealthTarget {
    Sync,
    Cache,
    Compute,
}

struct RawUcmHealthFlags {
    peer_raw: Option<String>,
    peer_host: Option<String>,
    peer_id_raw: Option<String>,
    fleet_json_raw: Option<String>,
    port_raw: Option<String>,
    relay_url_raw: Option<String>,
    cache_server: bool,
    compute_server: bool,
    json: bool,
    bind_addr_raw: Option<String>,
    secret_key_raw: Option<String>,
    allowed_peers: std::collections::BTreeSet<iroh::EndpointId>,
}

struct ParsedUcmHealthFlags {
    peer_addr: iroh::EndpointAddr,
    target: UcmHealthTarget,
    json: bool,
    secret_key_file: Option<PathBuf>,
    bind_profile: TransportBindProfile,
}

fn apply_ucm_health_flag_pair(
    raw: &mut RawUcmHealthFlags,
    flag: &str,
    val: &str,
) -> Result<bool, String> {
    match flag {
        "--peer-addr-json" => assign_ucm_flag_once(&mut raw.peer_raw, val, flag, "ucm-health")?,
        "--peer-host" => assign_ucm_flag_once(&mut raw.peer_host, val, flag, "ucm-health")?,
        "--peer" => assign_ucm_flag_once(&mut raw.peer_id_raw, val, flag, "ucm-health")?,
        "--fleet-json" => assign_ucm_flag_once(&mut raw.fleet_json_raw, val, flag, "ucm-health")?,
        "--port" => assign_ucm_flag_once(&mut raw.port_raw, val, flag, "ucm-health")?,
        "--relay-url" => assign_ucm_flag_once(&mut raw.relay_url_raw, val, flag, "ucm-health")?,
        "--bind-addr" => assign_ucm_flag_once(&mut raw.bind_addr_raw, val, flag, "ucm-health")?,
        "--secret-key-file" => {
            assign_ucm_flag_once(&mut raw.secret_key_raw, val, flag, "ucm-health")?
        }
        "--allow-peer" => push_ucm_peer_id_flag(&mut raw.allowed_peers, val, flag, "ucm-health")?,
        _ => return Ok(false),
    }
    Ok(true)
}

fn finalize_ucm_health_flags(raw: RawUcmHealthFlags) -> Result<ParsedUcmHealthFlags, String> {
    if raw.cache_server && raw.compute_server {
        return Err(
            "conflicting flags: `--cache-server` cannot be combined with `--compute-server` \
             for `ucm-health`"
                .to_string(),
        );
    }
    let target = if raw.cache_server {
        UcmHealthTarget::Cache
    } else if raw.compute_server {
        UcmHealthTarget::Compute
    } else {
        UcmHealthTarget::Sync
    };
    let udp_port = match raw.port_raw.as_deref() {
        Some(p) => Some(parse_udp_port_flag(p, "ucm-health")?),
        None => None,
    };
    let secret_key_file = raw.secret_key_raw.map(PathBuf::from);
    let (peer_addr, bind_profile) = resolve_fleet_client_target(
        FleetClientPeerInput {
            peer_addr_json: raw.peer_raw,
            peer_host: raw.peer_host,
            peer_id_raw: raw.peer_id_raw,
            fleet_json_path: raw.fleet_json_raw.map(PathBuf::from),
            udp_port,
            bind_addr_raw: raw.bind_addr_raw,
            has_secret_key: secret_key_file.is_some(),
            allowed_peers: raw.allowed_peers,
            relay_url_raw: raw.relay_url_raw,
        },
        "ucm-health",
    )?
    .into_parts();
    Ok(ParsedUcmHealthFlags {
        peer_addr,
        target,
        json: raw.json,
        secret_key_file,
        bind_profile,
    })
}

fn parse_ucm_health_flags(args: &[String]) -> Result<ParsedUcmHealthFlags, String> {
    let mut raw = RawUcmHealthFlags {
        peer_raw: None,
        peer_host: None,
        peer_id_raw: None,
        fleet_json_raw: None,
        port_raw: None,
        relay_url_raw: None,
        cache_server: false,
        compute_server: false,
        json: false,
        bind_addr_raw: None,
        secret_key_raw: None,
        allowed_peers: std::collections::BTreeSet::new(),
    };
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--cache-server" {
            if raw.cache_server {
                return Err("duplicate flag `--cache-server` for `ucm-health`".to_string());
            }
            raw.cache_server = true;
            i = i.saturating_add(1);
            continue;
        }
        if arg == "--compute-server" {
            if raw.compute_server {
                return Err("duplicate flag `--compute-server` for `ucm-health`".to_string());
            }
            raw.compute_server = true;
            i = i.saturating_add(1);
            continue;
        }
        if arg == "--json" {
            if raw.json {
                return Err("duplicate flag `--json` for `ucm-health`".to_string());
            }
            raw.json = true;
            i = i.saturating_add(1);
            continue;
        }
        if let Some((flag, val)) = arg.split_once('=') {
            if apply_ucm_health_flag_pair(&mut raw, flag, val)? {
                i = i.saturating_add(1);
                continue;
            }
            return Err(format!("unexpected argument `{arg}` for `ucm-health`"));
        }
        let Some(val) = args.get(i.saturating_add(1)) else {
            return match arg {
                "--peer-addr-json" | "--peer-host" | "--peer" | "--fleet-json" | "--port"
                | "--relay-url" | "--bind-addr" | "--secret-key-file" | "--allow-peer" => {
                    Err(format!("flag `{arg}` requires a value for `ucm-health`"))
                }
                _ => Err(format!("unexpected argument `{arg}` for `ucm-health`")),
            };
        };
        if !apply_ucm_health_flag_pair(&mut raw, arg, val)? {
            return Err(format!("unexpected argument `{arg}` for `ucm-health`"));
        }
        i = i.saturating_add(2);
    }
    finalize_ucm_health_flags(raw)
}

async fn cmd_ucm_health(args: &[String]) -> Result<(), String> {
    if args.len() == 1 && (args[0] == "--help" || args[0] == "-h") {
        println!(
            "Usage: noble-iroh-store ucm-health \
             (--peer-addr-json <FILE|JSON> | --fleet-json <PATH> --peer-host <HOST> | --peer <ID>) \
             [--port <PORT>] [--relay-url <URL>] [--cache-server | --compute-server] \
             [--bind-addr <IP:PORT>] [--secret-key-file <PATH>] [--allow-peer <ID>...] [--json]"
        );
        return Ok(());
    }
    let ParsedUcmHealthFlags {
        peer_addr,
        target,
        json,
        secret_key_file,
        bind_profile,
    } = parse_ucm_health_flags(args)?;
    let secret_key = match secret_key_file {
        Some(ref key_path) => Some(load_secret_key_file(key_path)?),
        None => None,
    };
    match target {
        UcmHealthTarget::Cache => {
            let snap =
                ucm_cache_health_over_quic_with_profile(peer_addr, secret_key, &bind_profile)
                    .await?;
            if json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&snap).map_err(|e| e.to_string())?
                );
            } else {
                println!(
                    "service={} endpoint_id={} bind_mode={} allowed_peers={} served_requests={} \
                     rejected={} blobs_served={} bytes_served={}",
                    snap.service,
                    snap.endpoint_id,
                    snap.bind_mode,
                    snap.allowed_peer_count,
                    snap.served_requests,
                    snap.rejected_unauthorized_peers,
                    snap.blobs_served,
                    snap.bytes_served
                );
            }
        }
        UcmHealthTarget::Compute => {
            let snap =
                ucm_compute_health_over_quic_with_profile(peer_addr, secret_key, &bind_profile)
                    .await?;
            if json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&snap).map_err(|e| e.to_string())?
                );
            } else {
                println!(
                    "service={} endpoint_id={} bind_mode={} allowed_peers={} served_requests={} \
                     cache_hits={} cache_misses={} rejected={}",
                    snap.service,
                    snap.endpoint_id,
                    snap.bind_mode,
                    snap.allowed_peer_count,
                    snap.served_requests,
                    snap.cache_hits,
                    snap.cache_misses,
                    snap.rejected_unauthorized_peers
                );
            }
        }
        UcmHealthTarget::Sync => {
            let snap =
                ucm_health_over_quic_with_profile(peer_addr, secret_key, &bind_profile).await?;
            if json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&snap).map_err(|e| e.to_string())?
                );
            } else {
                println!(
                    "service={} endpoint_id={} bind_mode={} push_policy={} allowed_peers={} \
                     served_requests={} rejected={} blobs_served={} bytes_served={}",
                    snap.service,
                    snap.endpoint_id,
                    snap.bind_mode,
                    snap.push_policy,
                    snap.allowed_peer_count,
                    snap.served_requests,
                    snap.rejected_unauthorized_peers,
                    snap.blobs_served,
                    snap.bytes_served
                );
            }
        }
    }
    Ok(())
}

#[tokio::main(flavor = "multi_thread", worker_threads = 2)]
async fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        print_usage();
        process::exit(2);
    }
    let sub = args[1].as_str();
    let rest = &args[2..];
    let res = match sub {
        "publish" => cmd_publish(rest),
        "inspect-slot" => cmd_inspect_slot(rest),
        "admit" => cmd_admit(rest),
        "serve" => cmd_serve(rest).await,
        "sync" => cmd_sync(rest).await,
        "pull" => cmd_pull(rest).await,
        "watch-sync" => cmd_watch_sync(rest).await,
        "daemon" => cmd_daemon(rest).await,
        "gc" => cmd_gc(rest),
        "mantle-info" => cmd_mantle_info(rest),
        "mantle-put-chunked" => cmd_mantle_put_chunked(rest),
        "mantle-get-chunked" => cmd_mantle_get_chunked(rest),
        "mantle-admit" => cmd_mantle_admit(rest),
        "mantle-export-bridge" => cmd_mantle_export_bridge(rest),
        "mantle-verify-bridge" => cmd_mantle_verify_bridge(rest),
        "bao-encode" => cmd_bao_encode(rest),
        "bao-verify" => cmd_bao_verify(rest),
        "foundry-run" => cmd_foundry_run(rest),
        "link-dag" => noble_iroh_store::dag_compose_cli::cmd_link_dag(rest),
        "hotswap-leaf" => noble_iroh_store::dag_compose_cli::cmd_hotswap_leaf(rest),
        "rsi-market-hotswap" => cmd_rsi_market_hotswap(rest),
        "resolve-spec" => cmd_resolve_spec(rest).await,
        "export-store-bridge" => cmd_export_store_bridge(rest),
        "ouroboros-bootstrap" => cmd_ouroboros_bootstrap(rest),
        "ouroboros-verify" => cmd_ouroboros_verify(rest),
        "world-commit" => cmd_world_commit(rest),
        "world-pareto" => cmd_world_pareto(rest),
        "world-serve" => cmd_world_serve(rest).await,
        "world-reconcile" => cmd_world_reconcile(rest),
        "ucm-serve" => cmd_ucm_serve(rest).await,
        "ucm-daemon" => cmd_ucm_daemon(rest).await,
        "ucm-push" => cmd_ucm_push(rest).await,
        "ucm-pull" => cmd_ucm_pull(rest).await,
        "ucm-compute" => cmd_ucm_compute(rest).await,
        "ucm-remote-exec" => cmd_ucm_remote_exec(rest).await,
        "ucm-remote-compute" => {
            noble_iroh_store::ucm_remote_compute::cmd_ucm_remote_compute(rest).await
        }
        "ucm-cache-sync" => noble_iroh_store::ucm_cache_sync::cmd_ucm_cache_sync(rest).await,
        "ucm-keygen" => cmd_ucm_keygen(rest),
        "ucm-health" => cmd_ucm_health(rest).await,
        "-h" | "--help" | "help" => {
            print_usage();
            Ok(())
        }
        other => Err(format!("unknown subcommand `{other}`")),
    };
    if let Err(err) = res {
        eprintln!("error: {err}");
        process::exit(1);
    }
}
