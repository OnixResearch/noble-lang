#![forbid(unsafe_code)]
//! Unified User-Facing `noble` CLI Binary.
//!
//! Thin top-level entrypoint dispatching to focused submodules under `noble_cli/`:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, exhaustive enum matching,
//!   and ZERO `..` struct wildcards.
//! - Bounded, symlink-rejecting regular-file reads.
//! - Direct `Command::new` arg forwarding (NEVER `sh -c`).

mod noble_cli;

use std::env;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use noble_cli::check::cmd_check;
use noble_cli::common::{
    cmd_spec, cmd_version, map_view_err, map_workflow_err, print_usage, read_regular_file_bounded,
    run_workflow_subcmd, verify_bao_stream_roundtrip, CliError, SiblingBinary,
};
use noble_cli::delta::cmd_delta;
use noble_cli::dispatch::{
    cmd_dispatch, cmd_dispatch_routed, dispatch_or_workflow, should_passthrough_pack_unpkg,
    should_passthrough_verify, should_passthrough_with_help, SiblingRouteMode,
    PASSTHROUGH_BUILD_SUBCMDS, PASSTHROUGH_PACK_SUBCMDS,
};
use noble_cli::gates::{
    cmd_build_verified, cmd_dogfood_gate, cmd_guard_nssa, cmd_spec_breaker_gate,
    cmd_two_level_guard, cmd_valence_export,
};
use noble_cli::init_ffi::{cmd_dropin_pack, cmd_export_ffi, cmd_init, cmd_playground};
use noble_cli::inspect::{cmd_inspect_npkg, cmd_inspect_unpkg, cmd_verify_manifest};
use noble_cli::npkg::cmd_npkg;
use noble_cli::ouroboros::cmd_ouroboros;
use noble_cli::recipe::cmd_recipe;
use noble_cli::schemas::cmd_schemas;
use noble_cli::store_ablate_reflect::{cmd_store_ablate, cmd_store_reflect};
use noble_cli::store_live::cmd_store_exec_live;
use noble_cli::store_promote::{cmd_store_optimize_loop, cmd_store_promote};
use noble_cli::store_world::{cmd_store_index_nfd1, cmd_store_world_status};

/// Store-first publication of a built binary output into `FleetNpkgV3CaStore` (`MantleFsStore`),
/// verified via canonical Bao round-trip and Verus `check_store_first_execution_admitted`.
pub(crate) fn publish_build_artifact_to_fleet_castore(
    store_dir: Option<PathBuf>,
    out_bin: Option<&str>,
) -> Result<Option<String>, CliError> {
    let store_castore_uri: Option<String> = match (store_dir, out_bin) {
        (Some(sdir), Some(bin_path)) => {
            let raw_bin = read_regular_file_bounded(
                Path::new(bin_path),
                64 * 1024 * 1024,
                "lowered binary for MantleFsStore publication",
            )?;
            let mut fleet_store = noble_store_core::fleet_ca_store::FleetNpkgV3CaStore::open(
                noble_store_core::mantle_adapter::MantleStoreConfig {
                    state_dir: sdir,
                    backend: noble_store_core::mantle_compat::MantleStoreBackend::Snix,
                    logical_prefix: "/noble/build-verified/v1".to_string(),
                    trust_policy_id: "noble-store-first-build-v1".to_string(),
                    owner_scope: "noble-build-verified".to_string(),
                },
            )
            .map_err(|e| CliError::fail("E_STORE_OPEN", format!("open MantleFsStore: {e}")))?;
            let bin_digest = noble_store_core::core::Blake3Hex32::of_bytes(&raw_bin);
            let node = noble_store_core::mantle_compat::MantleCastoreNode {
                payload_blake3: bin_digest.clone(),
                size: u64::try_from(raw_bin.len()).unwrap_or(0),
                executable: false,
                kind: noble_store_core::mantle_compat::MantlePayloadKind::ArtifactBytes,
            };
            let (_, root_digest, _) = fleet_store
                .mantle_store_mut()
                .publish_castore_envelope(&node, &raw_bin)
                .map_err(|e| CliError::fail("E_STORE_PUBLISH", format!("publish castore: {e}")))?;
            let (_, fetched) = fleet_store
                .mantle_store_mut()
                .read_castore_envelope(&root_digest)
                .map_err(|e| CliError::fail("E_STORE_FETCH", format!("read castore: {e}")))?;
            let store_present = !fetched.is_empty() && fetched.len() == raw_bin.len();
            let digest_match =
                noble_store_core::core::Blake3Hex32::of_bytes(&fetched) == bin_digest;
            let dag_linked = root_digest
                != noble_store_core::core::Blake3Hex32::from_bytes([0u8; 32])
                && node.payload_blake3 == bin_digest;
            let revoked = node.executable;
            noble_verified_cores::store_core::check_store_first_execution_admitted(
                store_present,
                digest_match,
                dag_linked,
                revoked,
            )
            .map_err(|e| {
                CliError::fail(
                    "E_STORE_FIRST_VERUS",
                    format!("Verus check_store_first_execution_admitted failed: {e:?}"),
                )
            })?;
            let _ = verify_bao_stream_roundtrip(&fetched)?;
            Some(noble_store_core::fleet_ca_store::format_mantle_castore_uri(
                &root_digest,
            ))
        }
        _ => None,
    };
    Ok(store_castore_uri)
}

fn main() -> ExitCode {
    let raw_args: Vec<String> = env::args().skip(1).collect();
    match run_main(&raw_args) {
        Ok(code) => ExitCode::from(code),
        Err(err) => {
            eprintln!("error [{}]: {}", err.code, err.message);
            ExitCode::from(err.exit_code)
        }
    }
}

fn run_main(raw_args: &[String]) -> Result<u8, CliError> {
    let mut explicit_bin_dir: Option<PathBuf> = None;
    let mut idx = 0usize;

    while idx < raw_args.len() {
        let arg = raw_args[idx].as_str();
        if arg == "--bin-dir" {
            let dir = raw_args
                .get(idx + 1)
                .ok_or_else(|| CliError::usage("--bin-dir requires a directory argument"))?;
            explicit_bin_dir = Some(PathBuf::from(dir));
            idx += 2;
        } else if let Some(val) = arg.strip_prefix("--bin-dir=") {
            if val.is_empty() {
                return Err(CliError::usage("--bin-dir= requires a non-empty directory"));
            }
            explicit_bin_dir = Some(PathBuf::from(val));
            idx += 1;
        } else {
            break;
        }
    }

    let Some(sub) = raw_args.get(idx).map(String::as_str) else {
        print_usage();
        return Err(CliError::usage("missing subcommand"));
    };
    let rest = &raw_args[idx + 1..];

    match sub {
        "-h" | "--help" | "help" => {
            print_usage();
            Ok(0)
        }
        "init" => {
            cmd_init(rest)?;
            Ok(0)
        }
        "export-ffi" => {
            cmd_export_ffi(rest)?;
            Ok(0)
        }
        "dropin-pack" => {
            cmd_dropin_pack(rest)?;
            Ok(0)
        }
        "playground" => {
            cmd_playground(rest)?;
            Ok(0)
        }
        "version" => {
            cmd_version(rest)?;
            Ok(0)
        }
        "spec" => {
            cmd_spec(rest)?;
            Ok(0)
        }
        "schemas" => {
            cmd_schemas(rest)?;
            Ok(0)
        }
        "inspect-npkg" => {
            cmd_inspect_npkg(rest)?;
            Ok(0)
        }
        "inspect-unpkg" => {
            cmd_inspect_unpkg(rest)?;
            Ok(0)
        }
        "verify-manifest" => {
            cmd_verify_manifest(rest)?;
            Ok(0)
        }
        "check" => {
            cmd_check(rest)?;
            Ok(0)
        }
        "guard-nssa" => cmd_guard_nssa(rest),
        "build-verified" => cmd_build_verified(rest, explicit_bin_dir.as_deref()),
        "dogfood-gate" => cmd_dogfood_gate(rest),
        "two-level-guard" => cmd_two_level_guard(rest),
        "spec-breaker-gate" => cmd_spec_breaker_gate(rest),
        "valence-export" => {
            cmd_valence_export(rest)?;
            Ok(0)
        }
        "recipe" => {
            cmd_recipe(rest)?;
            Ok(0)
        }
        "npkg" => {
            cmd_npkg(rest)?;
            Ok(0)
        }
        "delta" => {
            cmd_delta(rest)?;
            Ok(0)
        }
        "dag" => {
            noble_tools::dag_cli::run_dag_cli(rest).map_err(map_workflow_err)?;
            Ok(0)
        }
        "ucm" => {
            noble_tools::ucm_cli::run_ucm_cli(rest).map_err(map_workflow_err)?;
            Ok(0)
        }
        "evolve" => {
            noble_tools::evolve_cli::run_evolve_command(rest)
                .map_err(|e| CliError::fail("E_EVOLVE", e))?;
            Ok(0)
        }
        "view" => {
            noble_tools::view::run_view_cli(rest).map_err(map_view_err)?;
            Ok(0)
        }
        "inspect" => run_workflow_subcmd(noble_tools::workflow_cli::cmd_workflow_inspect(rest)),
        "run" => run_workflow_subcmd(noble_tools::workflow_cli::cmd_workflow_run(
            rest,
            explicit_bin_dir.as_deref(),
        )),
        "ouroboros" => {
            cmd_ouroboros(rest)?;
            Ok(0)
        }
        "build" => dispatch_or_workflow(
            should_passthrough_with_help(
                explicit_bin_dir.as_deref(),
                rest,
                PASSTHROUGH_BUILD_SUBCMDS,
            ),
            SiblingBinary::NobleLower,
            explicit_bin_dir.as_deref(),
            rest,
            noble_tools::workflow_cli::cmd_workflow_build,
        ),
        "verify" => {
            if should_passthrough_verify(rest) {
                cmd_dispatch_routed(SiblingRouteMode::Verify, explicit_bin_dir.as_deref(), rest)
            } else {
                run_workflow_subcmd(noble_tools::workflow_cli::cmd_workflow_verify(
                    rest,
                    explicit_bin_dir.as_deref(),
                ))
            }
        }
        "pack" => dispatch_or_workflow(
            should_passthrough_with_help(
                explicit_bin_dir.as_deref(),
                rest,
                PASSTHROUGH_PACK_SUBCMDS,
            ),
            SiblingBinary::NoblePack,
            explicit_bin_dir.as_deref(),
            rest,
            noble_tools::workflow_cli::cmd_workflow_pack,
        ),
        "pack-unpkg" => {
            if should_passthrough_pack_unpkg(rest) {
                let prefix = if rest.iter().any(|a| a == "--config") {
                    &["fat-pack-unpkg"][..]
                } else {
                    &["pack-unpkg"][..]
                };
                cmd_dispatch(
                    SiblingBinary::NoblePack,
                    prefix,
                    explicit_bin_dir.as_deref(),
                    rest,
                )
            } else {
                noble_tools::workflow_cli::cmd_workflow_pack_unpkg(
                    rest,
                    explicit_bin_dir.as_deref(),
                )
                .map_err(map_workflow_err)?;
                Ok(0)
            }
        }
        "prove" => cmd_dispatch_routed(SiblingRouteMode::Prove, explicit_bin_dir.as_deref(), rest),
        "publish" => cmd_dispatch(
            SiblingBinary::NobleIrohStore,
            &[],
            explicit_bin_dir.as_deref(),
            rest,
        ),
        "store" => match rest.first().map(String::as_str) {
            Some("exec-live") => {
                cmd_store_exec_live(&rest[1..])?;
                Ok(0)
            }
            Some("ablate") => {
                cmd_store_ablate(&rest[1..])?;
                Ok(0)
            }
            Some("reflect") => {
                cmd_store_reflect(&rest[1..])?;
                Ok(0)
            }
            Some("promote") => {
                cmd_store_promote(&rest[1..])?;
                Ok(0)
            }
            Some("optimize-loop") => {
                cmd_store_optimize_loop(&rest[1..])?;
                Ok(0)
            }
            Some("index-nfd1") => {
                cmd_store_index_nfd1(&rest[1..])?;
                Ok(0)
            }
            Some("world-status") => {
                cmd_store_world_status(&rest[1..])?;
                Ok(0)
            }
            _ => cmd_dispatch(
                SiblingBinary::NobleIrohStore,
                &[],
                explicit_bin_dir.as_deref(),
                rest,
            ),
        },
        "compose" => cmd_dispatch(
            SiblingBinary::NobleIrohStore,
            &[],
            explicit_bin_dir.as_deref(),
            rest,
        ),
        "tcb-footprint" => cmd_dispatch(
            SiblingBinary::NobleCiGates,
            &["tcb-footprint-report"],
            explicit_bin_dir.as_deref(),
            rest,
        ),
        other => {
            print_usage();
            Err(CliError::usage(format!("unknown subcommand `{other}`")))
        }
    }
}
