use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use noble_verify_core::pqc_lms::encode_hex;
use serde_json::json;

use super::common::*;

fn load_ouroboros_kernels_for_cli(
    explicit_repo_root: Option<&Path>,
) -> Result<(BTreeMap<String, Vec<u8>>, usize), CliError> {
    let mut map = BTreeMap::new();
    let mut loaded = 0usize;
    let detected_root = match explicit_repo_root {
        Some(r) => Some(r.to_path_buf()),
        None => {
            let mut cur = env::current_dir().ok();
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
                let bytes = fs::read(&p).map_err(|e| {
                    CliError::fail(
                        "E_OUROBOROS_KERNEL_IO",
                        format!("failed reading `{}`: {e}", p.display()),
                    )
                })?;
                map.insert(spec.node_id.to_string(), bytes);
                loaded = loaded.saturating_add(1);
            } else {
                ensure_cli_ok(
                    explicit_repo_root.is_none(),
                    "E_OUROBOROS_KERNEL_MISSING",
                    || {
                        format!(
                            "missing canonical .nssa kernel `{}` under --repo-root `{}`",
                            spec.kernel_rel_path,
                            root.display()
                        )
                    },
                )?;
            }
        }
    }
    Ok((map, loaded))
}

pub(crate) fn cmd_ouroboros(args: &[String]) -> Result<(), CliError> {
    use noble_store_core::ouroboros_store::{
        bootstrap_canonical_ouroboros_deployment, verify_ouroboros_manifest_and_blobs,
        GenesisAnchor, OuroborosReceiptWire, OuroborosStoreManifestWire,
        OUROBOROS_STORE_TCB_NODE_COUNT,
    };

    let Some(action) = args.first().map(String::as_str) else {
        return Err(CliError::usage(
            "usage: noble ouroboros <bootstrap|verify|status> [--store-dir <DIR>] [--repo-root <DIR>] [--json]",
        ));
    };
    let rest = &args[1..];

    let mut store_dir: Option<PathBuf> = None;
    let mut repo_root: Option<PathBuf> = None;
    let cmd_label = format!("noble ouroboros {action}");
    let flags = vec![
        (
            "--store-dir",
            CliFlagTarget::path("a directory path", &mut store_dir),
        ),
        (
            "--repo-root",
            CliFlagTarget::path("a directory path", &mut repo_root),
        ),
    ];
    let CliParseOutcome::Parsed(format) =
        parse_cli_flags(rest, &cmd_label, flags, CliPositionalPath::None)?
    else {
        println!(
            "usage: noble ouroboros <bootstrap|verify|status> [--store-dir <DIR>] [--repo-root <DIR>] [--json]"
        );
        return Ok(());
    };

    match action {
        "status" => {
            let (kernel_sources, loaded) = load_ouroboros_kernels_for_cli(repo_root.as_deref())?;
            let anchor = GenesisAnchor::pinned_noble_genesis()
                .map_err(|e| CliError::fail(e.code, e.message))?;
            let bundle = bootstrap_canonical_ouroboros_deployment(&anchor, &kernel_sources)
                .map_err(|e| CliError::fail(e.code, e.message))?;
            let payload = json!({
                "status": "ouroboros_ready",
                "tcb_node_count": OUROBOROS_STORE_TCB_NODE_COUNT,
                "kernel_sources_loaded_from_disk": loaded,
                "container_format": "npkg/v3",
                "anchor_blake3": encode_hex(anchor.anchor_blake3()),
                "root_merkle_blake3": encode_hex(bundle.snapshot.root_merkle_blake3()),
                "total_stack_bytes": bundle.snapshot.total_stack_bytes(),
                "total_step_bound": bundle.snapshot.total_step_bound(),
                "min_ct_level": bundle.snapshot.min_ct_level(),
                "hotswap_count": bundle.snapshot.hotswap_count(),
                "supported_isas": bundle.snapshot.supported_isas(),
                "parent_reproofs_required": bundle.snapshot.parent_reproofs_required(),
                "hotswap": {
                    "node_id": bundle.hotswap.node_id(),
                    "old_generation": bundle.hotswap.old_generation(),
                    "new_generation": bundle.hotswap.new_generation(),
                    "old_code_bytes": bundle.hotswap.old_code_bytes(),
                    "new_code_bytes": bundle.hotswap.new_code_bytes(),
                    "old_step_bound": bundle.hotswap.old_step_bound(),
                    "new_step_bound": bundle.hotswap.new_step_bound(),
                    "step_reduction": bundle.hotswap.step_reduction(),
                    "parent_reproofs_required": bundle.hotswap.parent_reproofs_required(),
                },
                "genesis_anchored": bundle.receipt.genesis_anchored(),
                "self_admitted": bundle.receipt.self_admitted(),
                "four_way_parity": bundle.receipt.four_way_parity(),
                "receipt_blake3": encode_hex(bundle.receipt.receipt_blake3()),
            });
            match format {
                OutputFormat::Json => emit_json_value(&payload)?,
                OutputFormat::Text => {
                    println!(
                        "NOBLE OUROBOROS STORE: nodes={} container=npkg/v3 kernels_from_disk={loaded}",
                        bundle.snapshot.node_count()
                    );
                    println!(
                        "  hotswap          : {} gen {}->{} ({} B -> {} B, {} -> {} steps, -{} steps, parent_reproofs={})",
                        bundle.hotswap.node_id(),
                        bundle.hotswap.old_generation(),
                        bundle.hotswap.new_generation(),
                        bundle.hotswap.old_code_bytes(),
                        bundle.hotswap.new_code_bytes(),
                        bundle.hotswap.old_step_bound(),
                        bundle.hotswap.new_step_bound(),
                        bundle.hotswap.step_reduction(),
                        bundle.hotswap.parent_reproofs_required(),
                    );
                    println!(
                        "  dag_root_blake3  : {}",
                        encode_hex(bundle.snapshot.root_merkle_blake3())
                    );
                    println!(
                        "  fixed_point      : genesis_anchored={} self_admitted={} four_way_parity={} receipt_blake3={}",
                        bundle.receipt.genesis_anchored(),
                        bundle.receipt.self_admitted(),
                        bundle.receipt.four_way_parity(),
                        encode_hex(bundle.receipt.receipt_blake3()),
                    );
                }
            }
            Ok(())
        }
        "bootstrap" => {
            let dir = store_dir.ok_or_else(|| {
                CliError::usage("`noble ouroboros bootstrap` requires `--store-dir <DIR>`")
            })?;
            let (kernel_sources, loaded) = load_ouroboros_kernels_for_cli(repo_root.as_deref())?;
            let anchor = GenesisAnchor::pinned_noble_genesis()
                .map_err(|e| CliError::fail(e.code, e.message))?;
            let bundle = bootstrap_canonical_ouroboros_deployment(&anchor, &kernel_sources)
                .map_err(|e| CliError::fail(e.code, e.message))?;

            let blobs_dir = dir.join("blobs");
            for (hex_key, blob_bytes) in &bundle.cas_blobs {
                validate_ouroboros_hex64(hex_key)?;
                write_regular_file_checked(&blobs_dir.join(format!("{hex_key}.npkg")), blob_bytes)?;
            }
            let manifest_bytes = serde_json::to_vec_pretty(&bundle.manifest)
                .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
            let receipt_bytes = serde_json::to_vec_pretty(&bundle.manifest.receipt)
                .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
            let manifest_path = dir.join("ouroboros-manifest.json");
            let receipt_path = dir.join("ouroboros-receipt.json");
            write_regular_file_checked(&manifest_path, &manifest_bytes)?;
            write_regular_file_checked(&receipt_path, &receipt_bytes)?;

            let payload = json!({
                "status": "ouroboros_bootstrapped",
                "store_dir": dir.display().to_string(),
                "manifest_path": manifest_path.display().to_string(),
                "receipt_path": receipt_path.display().to_string(),
                "tcb_node_count": bundle.snapshot.node_count(),
                "cas_blob_count": bundle.cas_blobs.len(),
                "kernel_sources_loaded_from_disk": loaded,
                "hotswap_step_reduction": bundle.hotswap.step_reduction(),
                "hotswap_count": bundle.snapshot.hotswap_count(),
                "supported_isas": bundle.snapshot.supported_isas(),
                "parent_reproofs_required": bundle.snapshot.parent_reproofs_required(),
                "root_merkle_blake3": encode_hex(bundle.snapshot.root_merkle_blake3()),
                "receipt_blake3": encode_hex(bundle.receipt.receipt_blake3()),
            });
            let summary_line = format!(
                "NOBLE OUROBOROS BOOTSTRAP: dir={} nodes={} blobs={} step_reduction=-{} parent_reproofs={} receipt_blake3={}",
                dir.display(),
                bundle.snapshot.node_count(),
                bundle.cas_blobs.len(),
                bundle.hotswap.step_reduction(),
                bundle.snapshot.parent_reproofs_required(),
                encode_hex(bundle.receipt.receipt_blake3()),
            );
            emit_json_or_text(format, &payload, || summary_line)
        }
        "verify" => {
            let dir = store_dir.ok_or_else(|| {
                CliError::usage("`noble ouroboros verify` requires `--store-dir <DIR>`")
            })?;
            let manifest_path = dir.join("ouroboros-manifest.json");
            let receipt_path = dir.join("ouroboros-receipt.json");
            let blobs_dir = dir.join("blobs");

            let manifest_raw = fs::read_to_string(&manifest_path).map_err(|e| {
                CliError::fail(
                    "E_OUROBOROS_IO",
                    format!("failed reading `{}`: {e}", manifest_path.display()),
                )
            })?;
            let manifest: OuroborosStoreManifestWire =
                serde_json::from_str(&manifest_raw).map_err(|e| {
                    CliError::fail(
                        "E_OUROBOROS_MANIFEST_TAMPERED",
                        format!("invalid ouroboros manifest JSON: {e}"),
                    )
                })?;

            let receipt_raw = fs::read_to_string(&receipt_path).map_err(|e| {
                CliError::fail(
                    "E_OUROBOROS_IO",
                    format!("failed reading `{}`: {e}", receipt_path.display()),
                )
            })?;
            let receipt_disk: OuroborosReceiptWire =
                serde_json::from_str(&receipt_raw).map_err(|e| {
                    CliError::fail(
                        "E_OUROBOROS_MANIFEST_TAMPERED",
                        format!("invalid ouroboros receipt JSON: {e}"),
                    )
                })?;
            if receipt_disk != manifest.receipt {
                return Err(CliError::fail(
                    "E_OUROBOROS_MANIFEST_TAMPERED",
                    "ouroboros-receipt.json disagrees with ouroboros-manifest.json",
                ));
            }

            let mut cas_blobs = BTreeMap::new();
            for node in &manifest.nodes {
                validate_ouroboros_hex64(&node.cas_blob_blake3)?;
                let blob_path = blobs_dir.join(format!("{}.npkg", node.cas_blob_blake3));
                let bytes = fs::read(&blob_path).map_err(|e| {
                    CliError::fail(
                        "E_OUROBOROS_MANIFEST_TAMPERED",
                        format!("missing/unreadable CAS blob `{}`: {e}", blob_path.display()),
                    )
                })?;
                cas_blobs.insert(node.cas_blob_blake3.clone(), bytes);
            }

            let verified = verify_ouroboros_manifest_and_blobs(&manifest, &cas_blobs)
                .map_err(|e| CliError::fail(e.code, e.message))?;

            let payload = json!({
                "status": "ouroboros_verified",
                "store_dir": dir.display().to_string(),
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
                "receipt_blake3": encode_hex(verified.receipt.receipt_blake3()),
            });
            let summary_line = format!(
                "NOBLE OUROBOROS VERIFY: PASS dir={} nodes={} four_way_parity={} receipt_blake3={}",
                dir.display(),
                verified.snapshot.node_count(),
                verified.receipt.four_way_parity(),
                encode_hex(verified.receipt.receipt_blake3()),
            );
            emit_json_or_text(format, &payload, || summary_line)
        }
        other => Err(CliError::usage(format!(
            "unknown `noble ouroboros` subcommand `{other}` (expected `bootstrap`, `verify`, or `status`)"
        ))),
    }
}
