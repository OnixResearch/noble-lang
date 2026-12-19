#![forbid(unsafe_code)]
//! `noble-arena` CLI — Live Mission Control Server & E2E Showcase Runner.
//!
//! Subcommands:
//! - `noble-arena serve [--bind 127.0.0.1:8787] [--autopilot]`
//! - `noble-arena run-demo [--json] [--out <path>]`

use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use noble_arena::cluster::ArenaCluster;
use noble_arena::engine::ArenaEngineConfig;
use noble_arena::server::spawn_arena_server;

fn print_usage() {
    eprintln!(
        "Usage:\n  noble-arena serve [--bind 127.0.0.1:8787] [--autopilot]\n  noble-arena run-demo [--json] [--out <path>]"
    );
}

#[tokio::main(flavor = "multi_thread", worker_threads = 4)]
async fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() {
        print_usage();
        return ExitCode::from(2);
    }

    match args[0].as_str() {
        "serve" => {
            let mut bind_addr = "127.0.0.1:8787".to_string();
            let mut autopilot = false;
            let mut i = 1usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--bind" => {
                        i += 1;
                        let Some(val) = args.get(i) else {
                            eprintln!("--bind requires an address argument");
                            return ExitCode::from(2);
                        };
                        bind_addr = val.clone();
                    }
                    "--autopilot" => autopilot = true,
                    "--help" | "-h" => {
                        print_usage();
                        return ExitCode::SUCCESS;
                    }
                    other => {
                        eprintln!("unknown serve flag `{other}`");
                        print_usage();
                        return ExitCode::from(2);
                    }
                }
                i += 1;
            }

            let cluster = match ArenaCluster::start(ArenaEngineConfig::live_default()).await {
                Ok(c) => c,
                Err(e) => {
                    eprintln!("noble-arena bootstrap failed: {e}");
                    return ExitCode::from(1);
                }
            };
            if autopilot {
                let _ = cluster.set_autopilot(true).await;
            }
            let server = match spawn_arena_server(&bind_addr, cluster.clone(), None).await {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("noble-arena server bind failed: {e}");
                    cluster.shutdown().await;
                    return ExitCode::from(1);
                }
            };

            let snap = cluster.snapshot().await;
            eprintln!(
                "NOBLE ARENA LIVE on http://{}/ (npkg_v3={} admitted={} spec_verified={} vdbe={:.2}x btree={:.2}x avx512={:.1}x/{:.2}GB/s autopilot={})",
                server.local_addr(),
                &snap.active_package.npkg_blake3[..12],
                snap.active_package.admitted,
                snap.active_package.spec_verified,
                snap.metrics.vdbe_speedup_vs_sqlite3,
                snap.metrics.btree_speedup_vs_sqlite3,
                snap.metrics.avx512_speedup_vs_sqlite3,
                snap.metrics.avx512_scan_gbps,
                autopilot,
            );

            let _ = tokio::signal::ctrl_c().await;
            eprintln!("Shutting down Noble Arena...");
            server.shutdown().await;
            cluster.shutdown().await;
            ExitCode::SUCCESS
        }
        "run-demo" => {
            let mut emit_json = false;
            let mut out_path: Option<PathBuf> = None;
            let mut i = 1usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--json" => emit_json = true,
                    "--out" => {
                        i += 1;
                        let Some(val) = args.get(i) else {
                            eprintln!("--out requires a path argument");
                            return ExitCode::from(2);
                        };
                        out_path = Some(PathBuf::from(val));
                    }
                    "--help" | "-h" => {
                        print_usage();
                        return ExitCode::SUCCESS;
                    }
                    other => {
                        eprintln!("unknown run-demo flag `{other}`");
                        print_usage();
                        return ExitCode::from(2);
                    }
                }
                i += 1;
            }

            let cluster = match ArenaCluster::start(ArenaEngineConfig::live_default()).await {
                Ok(c) => c,
                Err(e) => {
                    eprintln!("noble-arena bootstrap failed: {e}");
                    return ExitCode::from(1);
                }
            };
            let receipt = match cluster.run_full_demo().await {
                Ok(r) => r,
                Err(e) => {
                    eprintln!("noble-arena run-demo failed: {e}");
                    cluster.shutdown().await;
                    return ExitCode::from(1);
                }
            };
            cluster.shutdown().await;

            let json = match serde_json::to_string_pretty(&receipt) {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("serialize receipt failed: {e}");
                    return ExitCode::from(1);
                }
            };

            if let Some(path) = out_path {
                if let Err(e) = fs::write(&path, &json) {
                    eprintln!("write receipt `{}` failed: {e}", path.display());
                    return ExitCode::from(1);
                }
            }

            if emit_json {
                println!("{json}");
            } else {
                println!(
                    "NOBLE_ARENA_DEMO_OK npkg={} admitted={} spec_verified={} vdbe={:.2}x btree={:.2}x avx512={:.1}x/{:.2}GB/s hotswaps={} dropped={} attacks={}/{} breaches={} teleports={} lost_commits={} integrity={} receipt={}",
                    &receipt.npkg_blake3[..12],
                    receipt.admitted,
                    receipt.spec_verified,
                    receipt.vdbe_speedup_vs_sqlite3,
                    receipt.btree_speedup_vs_sqlite3,
                    receipt.avx512_speedup_vs_sqlite3,
                    receipt.avx512_scan_gbps,
                    receipt.hotswaps_completed,
                    receipt.dropped_queries,
                    receipt.attacks_blocked,
                    receipt.attacks_tested,
                    receipt.breaches,
                    receipt.teleports_completed,
                    receipt.lost_commits,
                    receipt.sqlite_integrity_check,
                    &receipt.receipt_blake3[..16],
                );
            }
            ExitCode::SUCCESS
        }
        "--help" | "-h" => {
            print_usage();
            ExitCode::SUCCESS
        }
        other => {
            eprintln!("unknown subcommand `{other}`");
            print_usage();
            ExitCode::from(2)
        }
    }
}
