#![forbid(unsafe_code)]
//! CLI entrypoint for `noble-ca-fabric`.
//!
//! Usage:
//! - `noble-ca-fabric run-demo --json` — executes ALL 5 Content-Addressed Store superpowers live
//!   (2-node Iroh QUIC Pareto mesh + NoStdLeanKernel `.npkg` v3 CIC replay, global proof-memoized
//!   early cutoff, `< 4 KB` hardware-adaptive Bao late binding, 1,000-tenant AMD Zen 5 shared
//!   `PROT_NONE`-flanked `RX` dedup, and SP 800-208 LMS revocation failover over Iroh QUIC) and
//!   emits a BLAKE3-sealed `noble-ca-fabric-receipt/v1` JSON receipt on stdout.

use std::env;
use std::process::ExitCode;

use noble_ca_fabric::{
    run_full_ca_fabric_demo, CaFabricBootstrap, CaFabricError, E_CA_FABRIC_INVALID_INPUT,
};

fn parse_args() -> Result<bool, CaFabricError> {
    let args: Vec<String> = env::args().skip(1).collect();
    match args.as_slice() {
        [cmd] if cmd == "run-demo" => Ok(false),
        [cmd, flag] if cmd == "run-demo" && flag == "--json" => Ok(true),
        _ => Err(CaFabricError::new(
            E_CA_FABRIC_INVALID_INPUT,
            "usage: noble-ca-fabric run-demo [--json]",
        )),
    }
}

async fn run_cli() -> Result<(), CaFabricError> {
    let json_mode = parse_args()?;
    let boot = CaFabricBootstrap::bootstrap_default()?;
    let receipt = run_full_ca_fabric_demo(&boot).await?;
    if json_mode {
        let out = serde_json::to_string_pretty(&receipt).map_err(|e| {
            CaFabricError::new(
                E_CA_FABRIC_INVALID_INPUT,
                format!("serialize receipt JSON: {e}"),
            )
        })?;
        println!("{out}");
    } else {
        println!(
            "noble-ca-fabric ({}) receipt_blake3={}",
            receipt.schema, receipt.receipt_blake3
        );
        println!(
            "  [1] Pareto QUIC Mesh: {} ns -> {} ns ({:.2}x), cic_replays={}, dropped_calls={}",
            receipt.superpower1_pareto_mesh.initial_latency_ns,
            receipt.superpower1_pareto_mesh.upgraded_latency_ns,
            receipt.superpower1_pareto_mesh.speedup_factor,
            receipt.superpower1_pareto_mesh.nostd_cic_replays,
            receipt.superpower1_pareto_mesh.dropped_calls
        );
        println!(
            "  [2] Proof Memo Early-Cutoff: hits={}, misses={}, caller_reproofs={}, nld1={} B",
            receipt.superpower2_proof_memo.cache_hits,
            receipt.superpower2_proof_memo.cache_misses,
            receipt
                .superpower2_proof_memo
                .caller_reproofs_on_early_cutoff,
            receipt.superpower2_proof_memo.nld1_proof_delta_bytes
        );
        println!(
            "  [3] Late Binder (<4KB): manifest={} B (embedded=0), profiles={}, bao_tamper={}",
            receipt.superpower3_late_binder.manifest_bytes,
            receipt.superpower3_late_binder.profile_bindings.len(),
            receipt
                .superpower3_late_binder
                .bao_1bit_packet0_rejected_code
        );
        println!(
            "  [4] RX Dedup (Zen 5): tenants={}, unique_rx_mappings={}, ram_reduction={:.1}%, mismatches={}, clobbers={}",
            receipt.superpower4_rx_dedup.tenant_count,
            receipt.superpower4_rx_dedup.unique_rx_mappings,
            receipt.superpower4_rx_dedup.code_ram_reduction_pct,
            receipt.superpower4_rx_dedup.live_zen5_mismatches,
            receipt.superpower4_rx_dedup.live_zen5_callee_saved_clobbers
        );
        println!(
            "  [5] LMS Revocation Failover: {} -> {} in {} us, dropped_calls={}, all_revoked={}",
            receipt.superpower5_revocation.initial_active_isa,
            receipt.superpower5_revocation.failover_active_isa,
            receipt.superpower5_revocation.failover_latency_us,
            receipt.superpower5_revocation.dropped_calls_during_failover,
            receipt.superpower5_revocation.all_revoked_fail_closed_code
        );
    }
    Ok(())
}

fn main() -> ExitCode {
    let rt = match tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .build()
    {
        Ok(rt) => rt,
        Err(e) => {
            eprintln!("E_CA_FABRIC_RUNTIME: failed building tokio runtime: {e}");
            return ExitCode::FAILURE;
        }
    };
    match rt.block_on(run_cli()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
