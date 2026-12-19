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
use noble_iroh_store::foundry_daemon::{
    run_live_autonomous_foundry_cycle, ALL_CANONICAL_STANDARD_IDS, MAX_FOUNDRY_ROUNDS,
};
use noble_iroh_store::fs_slot::{run_watch_sync_bounded, AtomicFsSlotTable};
use noble_iroh_store::gossip_mesh::{
    GossipMeshConfig, GossipMeshNode, PeerExchangePolicy, SubscribedSpecBinding,
};
use noble_iroh_store::iroh_transport::{IrohPeerNode, IrohRemoteClient};
use noble_iroh_store::mantle_adapter::{MantleFsStore, MantleStoreConfig};
use noble_iroh_store::spec_resolver::{
    CandidateSource, SpecCandidateDecision, SpecCandidateSource, SpecIdentity,
    SpecResolutionRequest, SpecResolver,
};
use noble_iroh_store::store_bridge::{export_store_bridge, StoreBridgeExportReport};
use noble_iroh_store::mantle_compat::{
    compare_candidate_against_persisted_incumbent, MantleCrunchBridgeExport, MantlePayloadKind,
    MantleStoreBackend, DEFAULT_CASTORE_CHUNK_BYTES, MAX_BRIDGE_EXPORT_BYTES,
};
use noble_iroh_store::storage_port::SlotStoragePort;
use noble_iroh_store::witness_adapter::{
    default_witness_checker_digest, NpkgPubkeySource, NpkgWitnessConfig, PackageSoWitnessConfig,
    SubprocessNpkgVerifier, SubprocessPackageSoVerifier, SubprocessWitnessVerifier,
    WitnessCheckConfig,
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
           foundry-run          Run live zero-trust autonomous foundry closed loop (--standard <id|all>, --rounds <N>, --repo-root <dir>, --out <json>)\n\
           resolve-spec         Resolve a caller identity (--data-dir, --spec-id, --contract-id, --abi-id, optional repeatable --peer) against local DiskStore + live Iroh QUIC peers and monotonically hot-swap the strictly best verified impl into --slot-dir (default <data-dir>/spec_slots) with zero caller hash churn\n\
           export-store-bridge  Export verified committed slots from --data-dir into a static noble-content-store/v1 mirror under --out-dir (recomputing every BLAKE3 digest fail-closed)\n\n\
         Verification Modes (--verify-mode):\n\
           npkg         (DEFAULT) `noble-witness-check verify-npkg --require-replayed`\n\
           package-so   `noble-witness-check verify-package-so --require-replayed`\n\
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
    println!("{}", serde_json::to_string_pretty(&info).unwrap_or_default());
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
    println!("{}", serde_json::to_string_pretty(&info).unwrap_or_default());

    let accept_handle = node.spawn_accept_loop();
    wait_for_shutdown_signal().await;
    accept_handle.abort();
    node.close().await;
    Ok(())
}

async fn cmd_sync(_args: &[String]) -> Result<(), String> {
    Err("legacy `sync` subcommand removed; use `pull`, `watch-sync`, or `admit` with `--verify-mode option-b|npkg|package-so`".to_string())
}

fn parse_peer_addr(raw: &str) -> Result<iroh::EndpointAddr, String> {
    let trimmed = raw.trim();
    if trimmed.starts_with('{') {
        return serde_json::from_str(trimmed)
            .map_err(|e| format!("invalid peer EndpointAddr JSON: {e}"));
    }
    let path = PathBuf::from(trimmed);
    if path.is_file() {
        let content = fs::read_to_string(&path)
            .map_err(|e| format!("read peer addr file `{trimmed}`: {e}"))?;
        return serde_json::from_str(content.trim())
            .map_err(|e| format!("invalid peer EndpointAddr JSON in `{trimmed}`: {e}"));
    }
    let id: iroh::EndpointId = trimmed
        .parse()
        .map_err(|e| {
            format!("invalid --peer (expected EndpointAddr JSON, JSON file, or EndpointId): {e}")
        })?;
    Ok(iroh::EndpointAddr::new(id))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VerifyMode {
    Npkg,
    PackageSo,
    OptionB,
}

impl VerifyMode {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Npkg => "npkg",
            Self::PackageSo => "package-so",
            Self::OptionB => "option-b",
        }
    }
}

fn parse_verify_mode(args: &[String]) -> Result<VerifyMode, String> {
    let mode = opt_flag(args, "--verify-mode").unwrap_or_else(|| "npkg".to_string());
    match mode.as_str() {
        "npkg" => Ok(VerifyMode::Npkg),
        "package-so" => Ok(VerifyMode::PackageSo),
        "option-b" => Ok(VerifyMode::OptionB),
        other => Err(format!(
            "unsupported --verify-mode `{other}` (expected `npkg`, `package-so`, or `option-b`)"
        )),
    }
}

enum CliVerifier {
    Npkg(SubprocessNpkgVerifier),
    PackageSo(SubprocessPackageSoVerifier),
    OptionB(Box<SubprocessWitnessVerifier>),
}

impl AdmissionVerifierPort for CliVerifier {
    fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
        match self {
            Self::Npkg(v) => v.verify_bundle(bundle),
            Self::PackageSo(v) => v.verify_bundle(bundle),
            Self::OptionB(v) => v.verify_bundle(bundle),
        }
    }
}

fn build_cli_verifier(args: &[String], default_staging: PathBuf) -> Result<(VerifyMode, CliVerifier), String> {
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
                timeout_ms,
                staging_dir,
            }))
        }
        VerifyMode::PackageSo => {
            let binary_path = PathBuf::from(
                opt_flag(args, "--witness-bin")
                    .or_else(|| opt_flag(args, "--witness-check-bin"))
                    .unwrap_or_else(|| "noble-witness-check".to_string()),
            );
            let manifest_path = PathBuf::from(req_flag(args, "--manifest")?);
            let lms_pubkey_hex = req_flag(args, "--lms-pubkey-hex")?;
            let symbol_receipts_path = PathBuf::from(req_flag(args, "--symbol-receipts")?);
            let symbol_exports_dir = PathBuf::from(req_flag(args, "--symbol-exports-dir")?);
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

            CliVerifier::PackageSo(SubprocessPackageSoVerifier::new(
                PackageSoWitnessConfig {
                    binary_path,
                    manifest_path,
                    lms_pubkey_hex,
                    symbol_receipts_path,
                    symbol_exports_dir,
                    lean_bin,
                    nanoda_bin,
                    con_ron_bin,
                    leanchecker_paranoid_bin,
                    timeout_ms,
                    staging_dir,
                },
            ))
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
            let expected_exec_fn = opt_flag(args, "--exec-fn")
                .unwrap_or_else(|| "ExecStoreWorldLinked".to_string());
            let peak_stack_fn_name = opt_flag(args, "--peak-stack-fn")
                .unwrap_or_else(|| "peakStackSWLinkedCalleeInclusiveFn".to_string());
            let certified_proven_bound = match opt_flag(args, "--proven-step-bound") {
                Some(raw) => {
                    let steps: u64 = raw
                        .parse()
                        .map_err(|e| format!("invalid --proven-step-bound: {e}"))?;
                    let dom = InputDomain::new("cli_const_domain", std::collections::BTreeMap::new())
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
            CliVerifier::OptionB(Box::new(SubprocessWitnessVerifier::new(WitnessCheckConfig {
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
            })))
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
    let bytes = serde_json::to_vec_pretty(value)
        .map_err(|e| format!("serialize daemon status: {e}"))?;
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
    let slots = AtomicFsSlotTable::new(layout.slots_dir().to_path_buf()).map_err(|e| e.to_string())?;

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
        return Err("no verified implementation resolved for the requested caller identity".to_string());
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
    let trust_policy_id =
        opt_flag(args, "--trust-policy-id").unwrap_or_else(|| "mantle-default-trust-v1".to_string());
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
    let bytes = noble_iroh_store::fs_slot::read_regular_file_nofollow(
        &input_path,
        max_payload,
    )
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
            store.commit_slot_atomic(candidate).map_err(|e| e.to_string())?;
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
        AdmissionVerdict::Rejected { code, reason } => {
            Err(format!("mantle admission rejected fail-closed ({code}): {reason}"))
        }
    }
}

fn cmd_mantle_export_bridge(args: &[String]) -> Result<(), String> {
    let config = parse_mantle_store_config(args)?;
    let out_path = PathBuf::from(req_flag(args, "--out")?);
    let store = MantleFsStore::open(config).map_err(|e| e.to_string())?;
    let export = store.export_crunch_bridge().map_err(|e| e.to_string())?;
    let bytes = export.to_canonical_json_bytes().map_err(|e| e.to_string())?;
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
    let raw = noble_iroh_store::fs_slot::read_regular_file_nofollow(
        &in_path,
        MAX_BRIDGE_EXPORT_BYTES,
    )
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
    let lmeta = fs::symlink_metadata(path)
        .map_err(|e| format!("stat `{}`: {e}", path.display()))?;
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
    println!("{}", serde_json::to_string_pretty(&summary).unwrap_or_default());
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
    println!("{}", serde_json::to_string_pretty(&summary).unwrap_or_default());
    Ok(())
}

fn cmd_foundry_run(args: &[String]) -> Result<(), String> {
    let standard_arg = opt_flag(args, "--standard").unwrap_or_else(|| "blake3".to_string());
    let repo_root = PathBuf::from(opt_flag(args, "--repo-root").unwrap_or_else(|| ".".to_string()));
    let rounds: usize = opt_flag(args, "--rounds")
        .unwrap_or_else(|| "2".to_string())
        .parse()
        .map_err(|e| format!("invalid --rounds: {e}"))?;
    if rounds == 0 || rounds > MAX_FOUNDRY_ROUNDS {
        return Err(format!("--rounds ({rounds}) must be in 1..={MAX_FOUNDRY_ROUNDS}"));
    }
    let git_commit = opt_flag(args, "--git-commit").unwrap_or_else(|| "unpinned-local".to_string());

    let standards: Vec<&str> = if standard_arg == "all" {
        ALL_CANONICAL_STANDARD_IDS.to_vec()
    } else {
        vec![standard_arg.as_str()]
    };

    let mut logs = Vec::with_capacity(standards.len());
    let mut total_admitted = 0u64;
    let mut total_swapped = 0u64;
    let mut total_rejected = 0u64;
    for std_id in &standards {
        let log = run_live_autonomous_foundry_cycle(&repo_root, std_id, rounds, git_commit.clone())
            .map_err(|e| e.to_string())?;
        log.verify_hash_chain().map_err(|e| e.to_string())?;
        total_admitted = total_admitted.saturating_add(log.admitted_count);
        total_swapped = total_swapped.saturating_add(log.swapped_count);
        total_rejected = total_rejected.saturating_add(log.rejected_count);
        logs.push(log);
    }

    let summary = serde_json::json!({
        "status": "foundry_cycle_verified",
        "standards_run": standards.len(),
        "rounds_per_standard": rounds,
        "total_admitted": total_admitted,
        "total_swapped": total_swapped,
        "total_rejected": total_rejected,
        "all_hash_chains_verified": true,
        "logs": logs,
    });
    let pretty =
        serde_json::to_string_pretty(&summary).map_err(|e| format!("serialize foundry log: {e}"))?;
    if let Some(out_path) = opt_flag(args, "--out") {
        write_file_atomic_nofollow(Path::new(&out_path), pretty.as_bytes())
            .map_err(|e| e.to_string())?;
    }
    println!("{pretty}");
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

#[cfg(test)]
mod bao_cli_tests {
    use super::*;

    struct ScopedTempDir(PathBuf);

    impl ScopedTempDir {
        fn new(label: &str) -> Self {
            let pid = std::process::id();
            let seq = noble_iroh_store::fs_slot::next_atomic_write_seq();
            let dir = std::env::temp_dir().join(format!("noble-bao-cli-test-{label}-{pid}-{seq}"));
            fs::create_dir_all(&dir).expect("create temp dir");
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

    #[test]
    fn p1_bao_cli_rejects_symlinks_non_regular_oversized_and_chunk_count_mismatch() {
        let dir = ScopedTempDir::new("p1");
        let payload = vec![0x42u8; 9000];
        let mut stream = encode_bao_stream(&payload).expect("encode");
        assert_eq!(stream.chunk_count, 3);

        // 1. Valid roundtrip echoes verified chunk_count == 3
        let valid_path = dir.path().join("valid.bao.json");
        fs::write(&valid_path, serde_json::to_vec(&stream).unwrap()).unwrap();
        let (verified, verified_chunks) =
            verify_bao_stream_file_bounded(&valid_path, stream.root_hash, MAX_BAO_STREAM_BYTES)
                .expect("valid bao stream must verify");
        assert_eq!(verified, payload);
        assert_eq!(verified_chunks, 3);

        // 2. Mismatched stream.chunk_count != verifier.chunk_count() MUST fail closed!
        stream.chunk_count = 999;
        let bad_count_path = dir.path().join("bad-count.bao.json");
        fs::write(&bad_count_path, serde_json::to_vec(&stream).unwrap()).unwrap();
        let err_count =
            verify_bao_stream_file_bounded(&bad_count_path, stream.root_hash, MAX_BAO_STREAM_BYTES)
                .expect_err("mismatched chunk_count must fail closed");
        assert!(
            err_count.contains(E_BAO_LENGTH_MISMATCH),
            "unexpected error: {err_count}"
        );

        // 3. Oversized file (> cap) MUST fail closed!
        let err_oversized = verify_bao_stream_file_bounded(&valid_path, stream.root_hash, 64)
            .expect_err("oversized file must fail closed");
        assert!(
            err_oversized.contains("exceeds hard cap"),
            "unexpected error: {err_oversized}"
        );

        // 4. Non-regular file (directory) MUST fail closed!
        let err_dir =
            verify_bao_stream_file_bounded(dir.path(), stream.root_hash, MAX_BAO_STREAM_BYTES)
                .expect_err("directory must fail closed");
        assert!(
            err_dir.contains("non-regular"),
            "unexpected error: {err_dir}"
        );

        // 5. Symlink input MUST fail closed!
        #[cfg(unix)]
        {
            let link_path = dir.path().join("link.bao.json");
            std::os::unix::fs::symlink(&valid_path, &link_path).expect("create symlink");
            let err_link =
                verify_bao_stream_file_bounded(&link_path, stream.root_hash, MAX_BAO_STREAM_BYTES)
                    .expect_err("symlink input must fail closed");
            assert!(
                err_link.contains("symlink"),
                "unexpected error: {err_link}"
            );
        }
    }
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
        "resolve-spec" => cmd_resolve_spec(rest).await,
        "export-store-bridge" => cmd_export_store_bridge(rest),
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
