#![forbid(unsafe_code)]
//! CLI for Noble's Zero-Trust Distributed World Store over Iroh QUIC.
//!
//! Boundary disclosure: `noble-iroh-store` is an untrusted transport/index
//! adapter strictly OUTSIDE Noble's Lean/Verus TCB. Admission into any local
//! executable slot requires live triple-kernel replay by `noble-witness-check`.

use std::fs;
use std::path::PathBuf;
use std::process;
use std::time::Duration;

use noble_iroh_store::core::{
    AbiId, AuthorId, Blake3Hex32, ContractId, ImplBundle, ImplBundleParams, InMemorySlotTable,
    IsaTarget, SlotTablePort, SpecId, WorldStoreSyncEngine,
};
use noble_iroh_store::fs_slot::{run_watch_sync_bounded, AtomicFsSlotTable};
use noble_iroh_store::iroh_transport::{IrohPeerNode, IrohRemoteClient};
use noble_iroh_store::witness_adapter::{SubprocessWitnessVerifier, WitnessCheckConfig};

fn print_usage() {
    eprintln!(
        "noble-iroh-store {} — Zero-Trust Distributed Code/Proof Store over Iroh QUIC\n\
         (Untrusted transport/index strictly OUTSIDE Noble's Lean/Verus TCB)\n\n\
         Subcommands:\n\
           publish      Build a self-consistent ImplBundle JSON from artifact + witness files\n\
           serve        Bind a real Iroh QUIC peer serving one or more ImplBundle files\n\
           sync         Connect to a remote Iroh QUIC peer, verify via noble-witness-check, and report slot admission\n\
           pull         Pull candidates for --abi-id from --peer over Iroh QUIC, verify via --witness-bin, and atomically hot-swap into --out-dir\n\
           watch-sync   Bounded polling/sync loop over Iroh QUIC hot-swapping strictly improving verified implementations into --out-dir\n\
           inspect-slot Inspect a self-consistent ImplBundle or local slot JSON receipt\n",
        env!("CARGO_PKG_VERSION")
    );
}

fn req_flag(args: &[String], flag: &str) -> Result<String, String> {
    let mut i = 0usize;
    while i < args.len() {
        if args[i] == flag {
            return args
                .get(i + 1)
                .cloned()
                .ok_or_else(|| format!("flag `{flag}` requires a value"));
        }
        i += 1;
    }
    Err(format!("missing required flag `{flag}`"))
}

fn opt_flag(args: &[String], flag: &str) -> Option<String> {
    let mut i = 0usize;
    while i < args.len() {
        if args[i] == flag {
            return args.get(i + 1).cloned();
        }
        i += 1;
    }
    None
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
        "endpoint_id": node.endpoint_id().to_string(),
        "endpoint_addr": addr_json,
        "doc_key": bundle.doc_key().to_key_string(),
        "blob_hash": blob_hash.to_hex()
    });
    println!("{}", serde_json::to_string_pretty(&info).unwrap_or_default());

    let accept_handle = node.spawn_accept_loop();
    let _ = tokio::signal::ctrl_c().await;
    accept_handle.abort();
    node.close().await;
    Ok(())
}

async fn cmd_sync(args: &[String]) -> Result<(), String> {
    let peer_addr_json = req_flag(args, "--peer-addr-json")?;
    let peer_addr: iroh::EndpointAddr = serde_json::from_str(&peer_addr_json)
        .map_err(|e| format!("invalid --peer-addr-json: {e}"))?;
    let abi_id = AbiId::parse_hex(&req_flag(args, "--abi-id")?).map_err(|e| e.to_string())?;

    let witness_bin = PathBuf::from(
        opt_flag(args, "--witness-check-bin").unwrap_or_else(|| "noble-witness-check".to_string()),
    );
    let manifest_path = PathBuf::from(req_flag(args, "--manifest")?);
    let lms_pubkey_hex = req_flag(args, "--lms-pubkey-hex")?;
    let target_theorem = req_flag(args, "--target-theorem")?;
    let artifact_def = req_flag(args, "--artifact-def")?;
    let candidate_ssa_blake3 = req_flag(args, "--candidate-ssa-blake3")?;
    let expected_prop_merkle = req_flag(args, "--expected-prop-merkle")?;
    let lean_bin = opt_flag(args, "--lean-bin").map(PathBuf::from);
    let timeout_ms: u64 = opt_flag(args, "--timeout-ms")
        .unwrap_or_else(|| "60000".to_string())
        .parse()
        .map_err(|e| format!("invalid --timeout-ms: {e}"))?;
    let staging_dir = PathBuf::from(
        opt_flag(args, "--staging-dir").unwrap_or_else(|| ".noble-iroh-staging".to_string()),
    );

    let client = IrohRemoteClient::bind_loopback(vec![peer_addr])
        .await
        .map_err(|e| e.to_string())?;
    let verifier = SubprocessWitnessVerifier::new(WitnessCheckConfig {
        binary_path: witness_bin,
        manifest_path,
        lms_pubkey_hex,
        target_theorem,
        artifact_def,
        candidate_ssa_blake3,
        expected_prop_merkle,
        lean_bin,
        timeout_ms,
        staging_dir,
    });

    let mut engine = WorldStoreSyncEngine::new();
    engine.subscribe(abi_id.clone());
    let mut slots = InMemorySlotTable::new();

    let report = engine
        .sync_once(&client, &client, &verifier, &mut slots)
        .map_err(|e| e.to_string())?;
    client.close().await;

    let active_artifact = slots
        .current_slot(&abi_id)
        .map(|s| s.artifact_blake3().to_hex());
    let out = serde_json::json!({
        "status": "sync_complete",
        "subscribed_abis": report.subscribed_abis,
        "candidates_seen": report.candidates_seen,
        "installed_or_swapped": report.installed_or_swapped,
        "retained_current": report.retained_current,
        "rejected": report.rejected,
        "active_artifact_blake3": active_artifact
    });
    println!("{}", serde_json::to_string_pretty(&out).unwrap_or_default());
    Ok(())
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
        .map_err(|e| format!("invalid --peer (expected EndpointAddr JSON, JSON file, or EndpointId): {e}"))?;
    Ok(iroh::EndpointAddr::new(id))
}

fn build_witness_config_from_args(args: &[String], witness_bin_flag: &str) -> Result<WitnessCheckConfig, String> {
    let witness_bin = PathBuf::from(
        opt_flag(args, witness_bin_flag)
            .or_else(|| opt_flag(args, "--witness-check-bin"))
            .unwrap_or_else(|| "noble-witness-check".to_string()),
    );
    let manifest_path = PathBuf::from(
        opt_flag(args, "--manifest").unwrap_or_else(|| "manifest.json".to_string()),
    );
    let zero_hex = Blake3Hex32::of_bytes(b"unspecified").to_hex();
    let lms_pubkey_hex = opt_flag(args, "--lms-pubkey-hex").unwrap_or_else(|| "00".repeat(32));
    let target_theorem = opt_flag(args, "--target-theorem").unwrap_or_else(|| "target".to_string());
    let artifact_def = opt_flag(args, "--artifact-def").unwrap_or_else(|| "artifact".to_string());
    let candidate_ssa_blake3 =
        opt_flag(args, "--candidate-ssa-blake3").unwrap_or_else(|| zero_hex.clone());
    let expected_prop_merkle =
        opt_flag(args, "--expected-prop-merkle").unwrap_or(zero_hex);
    let lean_bin = opt_flag(args, "--lean-bin").map(PathBuf::from);
    let timeout_ms: u64 = opt_flag(args, "--timeout-ms")
        .unwrap_or_else(|| "60000".to_string())
        .parse()
        .map_err(|e| format!("invalid --timeout-ms: {e}"))?;
    let staging_dir = PathBuf::from(
        opt_flag(args, "--staging-dir").unwrap_or_else(|| ".noble-iroh-staging".to_string()),
    );

    Ok(WitnessCheckConfig {
        binary_path: witness_bin,
        manifest_path,
        lms_pubkey_hex,
        target_theorem,
        artifact_def,
        candidate_ssa_blake3,
        expected_prop_merkle,
        lean_bin,
        timeout_ms,
        staging_dir,
    })
}

async fn cmd_pull(args: &[String]) -> Result<(), String> {
    let abi_id = AbiId::parse_hex(&req_flag(args, "--abi-id")?).map_err(|e| e.to_string())?;
    let peer_raw = opt_flag(args, "--peer")
        .or_else(|| opt_flag(args, "--peer-addr-json"))
        .ok_or_else(|| "missing required flag `--peer`".to_string())?;
    let peer_addr = parse_peer_addr(&peer_raw)?;
    let out_dir = PathBuf::from(req_flag(args, "--out-dir")?);
    let witness_cfg = build_witness_config_from_args(args, "--witness-bin")?;

    let client = IrohRemoteClient::bind_loopback(vec![peer_addr])
        .await
        .map_err(|e| e.to_string())?;
    let verifier = SubprocessWitnessVerifier::new(witness_cfg);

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
    let witness_cfg = build_witness_config_from_args(args, "--witness-bin")?;

    let client = IrohRemoteClient::bind_loopback(vec![peer_addr])
        .await
        .map_err(|e| e.to_string())?;
    let verifier = SubprocessWitnessVerifier::new(witness_cfg);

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
        "serve" => cmd_serve(rest).await,
        "sync" => cmd_sync(rest).await,
        "pull" => cmd_pull(rest).await,
        "watch-sync" => cmd_watch_sync(rest).await,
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
