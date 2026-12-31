use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use noble_tools::valence_bridge::MAX_GUARD_NSSA_BYTES;
use serde_json::json;

use super::common::*;
use super::store_ablate_reflect::reject_symlinks_in_ancestors;

const SCHEMA_STORE_INDEX_NFD1_V1: &str = "noble-store-index-nfd1/v1";
const SCHEMA_STORE_WORLD_STATUS_V1: &str = "noble-store-world-status/v1";

pub(crate) fn map_core_blob_err(
    err: noble_store_core::core::CoreError,
    tamper_code: &'static str,
    io_code: &'static str,
    label: &str,
) -> CliError {
    use noble_store_core::core::CoreError;
    match err {
        CoreError::BundleHashMismatch { expected, actual } => CliError::fail(
            tamper_code,
            format!("{label} digest mismatch (expected {expected}, actual {actual})"),
        ),
        other => CliError::fail(io_code, format!("failed reading {label}: {other}")),
    }
}

fn map_world_core_err(err: noble_store_core::core::CoreError) -> CliError {
    map_core_blob_err(
        err,
        "E_STORE_WORLD_BLOB_TAMPERED",
        "E_STORE_WORLD_IO",
        "CAS blob",
    )
}

fn map_world_store_err(err: noble_store_core::storage_port::StoreError) -> CliError {
    use noble_store_core::storage_port::StoreError;
    match err {
        StoreError::BlobDigestMismatch { expected, actual } => CliError::fail(
            "E_STORE_WORLD_BLOB_TAMPERED",
            format!(
                "CAS blob BLAKE3 digest mismatch (expected {}, actual {})",
                expected.to_hex(),
                actual.to_hex()
            ),
        ),
        StoreError::Storage(msg) => CliError::fail("E_STORE_WORLD_STORAGE", msg),
        other => CliError::fail("E_STORE_WORLD", other.to_string()),
    }
}

fn load_optional_world_root_snapshot(
    store: &noble_store_core::local_disk::ShardedDiskBlobStore,
    world_ref: &noble_store_core::local_disk::AtomicWorldRootRef,
) -> Result<Option<noble_store_core::merkle_world::WorldRootSnapshot>, CliError> {
    let Some(root_digest) = world_ref.read_current().map_err(map_world_core_err)? else {
        return Ok(None);
    };
    let snap = noble_store_core::merkle_world::load_world_root(store, &root_digest)
        .map_err(map_world_store_err)?;
    Ok(Some(snap))
}

pub(crate) fn commit_vein_promotions_world_root(
    store_dir: &Path,
    vein_blob_hex: &str,
) -> Result<noble_store_core::merkle_world::WorldRootSnapshot, CliError> {
    use noble_store_core::core::Blake3Hex32;
    use noble_store_core::local_disk::{AtomicWorldRootRef, ShardedDiskBlobStore};
    use noble_store_core::merkle_world::{commit_world_root, WorldRootCommitInput};

    let vein_blob_digest = Blake3Hex32::parse_hex(vein_blob_hex).map_err(map_world_core_err)?;
    reject_symlink_if_exists(store_dir, "store dir")?;
    let world_ref =
        AtomicWorldRootRef::open(store_dir.to_path_buf()).map_err(map_world_core_err)?;
    let mut store =
        ShardedDiskBlobStore::open(store_dir.join("blobs")).map_err(map_world_core_err)?;
    let existing_snap = load_optional_world_root_snapshot(&store, &world_ref)?;
    let parent_root = existing_snap
        .as_ref()
        .map(|s| s.world_root_blake3().clone());

    let commit_input = match existing_snap.as_ref() {
        Some(parent) => WorldRootCommitInput::next_from(
            parent,
            parent.spec_subgraph_root().cloned(),
            parent.pareto_egraph_root().cloned(),
            parent.equiv_edges_root().cloned(),
            Some(vein_blob_digest),
        )
        .map_err(map_world_store_err)?,
        None => WorldRootCommitInput::genesis(None, None, None, Some(vein_blob_digest)),
    };

    let committed = commit_world_root(&mut store, commit_input).map_err(map_world_store_err)?;
    world_ref
        .compare_and_swap(parent_root.as_ref(), &committed)
        .map_err(map_world_core_err)?;
    Ok(committed)
}

pub(crate) fn cmd_store_index_nfd1(args: &[String]) -> Result<(), CliError> {
    use noble_ssa_ast::builtins::BuiltinCalleeResolver;
    use noble_ssa_ast::parser::parse_store_world_ssa_with_resolver;
    use noble_store_core::core::Blake3Hex32;
    use noble_store_core::local_disk::{AtomicWorldRootRef, ShardedDiskBlobStore};
    use noble_store_core::merkle_world::{
        commit_world_root, index_flat_dag_subgraphs, WorldRootCommitInput,
    };
    use noble_store_core::storage_port::SlotStoragePort as _;
    use noble_verify_ext::flat_ssa_dag::FlatDagArena;

    let mut nssa_paths: Vec<PathBuf> = Vec::new();
    let mut store_dir: Option<PathBuf> = None;
    let mut proof_blob_raw: Option<String> = None;
    let mut proof_blake3_raw: Option<String> = None;

    let format = {
        let flags = vec![
            (
                "--nssa",
                CliFlagTarget::custom("a .nssa file path", |val, _| {
                    ensure_cli_usage(!val.is_empty(), || {
                        "`--nssa` requires a non-empty .nssa file path".to_string()
                    })?;
                    nssa_paths.push(PathBuf::from(val));
                    Ok(())
                }),
            ),
            (
                "--store-dir",
                CliFlagTarget::path("a directory path", &mut store_dir),
            ),
            (
                "--proof-blob",
                CliFlagTarget::string("a 64-char hex BLAKE3 digest", &mut proof_blob_raw),
            ),
            (
                "--proof-blake3",
                CliFlagTarget::string("a 64-char hex BLAKE3 digest", &mut proof_blake3_raw),
            ),
        ];
        let CliParseOutcome::Parsed(f) = parse_cli_flags(
            args,
            "noble store index-nfd1",
            flags,
            CliPositionalPath::None,
        )?
        else {
            println!(
                "usage: noble store index-nfd1 --nssa <FILE> [--nssa <FILE>...] \
                 --store-dir <DIR> [--proof-blob <64-HEX>] [--json]"
            );
            return Ok(());
        };
        f
    };

    ensure_cli_usage(!nssa_paths.is_empty(), || {
        "`noble store index-nfd1` requires at least one `--nssa <FILE>`".to_string()
    })?;
    ensure_cli_usage(
        !(proof_blob_raw.is_some() && proof_blake3_raw.is_some()),
        || {
            "pass at most one of `--proof-blob` or `--proof-blake3` for `noble store index-nfd1`"
                .to_string()
        },
    )?;
    let store_dir = store_dir
        .ok_or_else(|| CliError::usage("`noble store index-nfd1` requires `--store-dir <DIR>`"))?;
    let explicit_proof_digest = match proof_blob_raw.or(proof_blake3_raw).as_deref() {
        Some(hex) => Some(
            Blake3Hex32::parse_hex(hex)
                .map_err(|e| CliError::usage(format!("invalid `--proof-blob` hex `{hex}`: {e}")))?,
        ),
        None => None,
    };

    reject_symlinks_in_ancestors(&store_dir, "store dir")?;
    reject_symlink_if_exists(&store_dir, "store dir")?;
    let world_ref = AtomicWorldRootRef::open(store_dir.clone()).map_err(map_world_core_err)?;
    let mut store =
        ShardedDiskBlobStore::open(store_dir.join("blobs")).map_err(map_world_core_err)?;
    let existing_snap = load_optional_world_root_snapshot(&store, &world_ref)?;
    let parent_root = existing_snap
        .as_ref()
        .map(|s| s.world_root_blake3().clone());

    if let Some(ref explicit_digest) = explicit_proof_digest {
        let present = store
            .get_blob(explicit_digest)
            .map_err(map_world_store_err)?
            .is_some();
        ensure_cli_ok(present, "E_STORE_INDEX_NFD1_PROOF_MISSING", || {
            format!(
                "explicit proof blob `{}` does not exist in CAS store `{}`",
                explicit_digest.to_hex(),
                store_dir.display()
            )
        })?;
    }
    let proof_status = if explicit_proof_digest.is_some() {
        "explicit_proof_blob"
    } else {
        "unverified_placeholder"
    };

    let mut spec_subgraph_root = existing_snap
        .as_ref()
        .and_then(|s| s.spec_subgraph_root().cloned());
    let pareto_egraph_root = existing_snap
        .as_ref()
        .and_then(|s| s.pareto_egraph_root().cloned());
    let equiv_edges_root = existing_snap
        .as_ref()
        .and_then(|s| s.equiv_edges_root().cloned());
    let vein_promotions_blob = existing_snap
        .as_ref()
        .and_then(|s| s.vein_promotions_blob().cloned());

    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let mut total_nodes: usize = 0;
    let mut newly_indexed_subgraphs: usize = 0;
    let mut reused_subgraphs: usize = 0;

    for nssa_path in &nssa_paths {
        let raw = read_regular_file_bounded(nssa_path, MAX_GUARD_NSSA_BYTES, ".nssa input")?;
        let source = String::from_utf8(raw).map_err(|e| {
            CliError::fail(
                "E_STORE_INDEX_INVALID_NSSA",
                format!("`{}` is not valid UTF-8: {e}", nssa_path.display()),
            )
        })?;
        let prog = parse_store_world_ssa_with_resolver(&source, &resolver).map_err(|e| {
            CliError::fail(
                "E_STORE_INDEX_INVALID_NSSA",
                format!(
                    "failed to parse `{}` as StoreWorld .nssa: {e}",
                    nssa_path.display()
                ),
            )
        })?;
        let arena = FlatDagArena::from_store_world_prog(&prog)
            .map_err(|e| CliError::fail(e.code, e.message))?;
        let proof_digest = match &explicit_proof_digest {
            Some(d) => d.clone(),
            None => {
                let wire = arena
                    .encode_nfd1()
                    .map_err(|e| CliError::fail(e.code, e.message))?;
                let wire_digest = Blake3Hex32::of_bytes(&wire);
                let mut placeholder = Vec::with_capacity(144);
                placeholder.extend_from_slice(b"NOBLE_NFD1_UNVERIFIED_INDEX_PLACEHOLDER_V1\n");
                placeholder.extend_from_slice(b"execution_admitted=false\n");
                placeholder.extend_from_slice(b"nfd1_wire_blake3=");
                placeholder.extend_from_slice(wire_digest.to_hex().as_bytes());
                placeholder.push(b'\n');
                let placeholder_digest = Blake3Hex32::of_bytes(&placeholder);
                store
                    .put_blob_verified(&placeholder_digest, &placeholder)
                    .map_err(map_world_store_err)?;
                placeholder_digest
            }
        };
        let receipt = index_flat_dag_subgraphs(
            &mut store,
            spec_subgraph_root.as_ref(),
            &arena,
            &proof_digest,
        )
        .map_err(map_world_store_err)?;
        spec_subgraph_root = Some(receipt.new_hamt_root().clone());
        total_nodes = total_nodes.saturating_add(receipt.total_subgraphs());
        newly_indexed_subgraphs =
            newly_indexed_subgraphs.saturating_add(receipt.newly_indexed_subgraphs());
        reused_subgraphs = reused_subgraphs.saturating_add(receipt.reused_subgraphs());
    }

    let commit_input = match existing_snap.as_ref() {
        Some(parent) => WorldRootCommitInput::next_from(
            parent,
            spec_subgraph_root,
            pareto_egraph_root,
            equiv_edges_root,
            vein_promotions_blob,
        )
        .map_err(map_world_store_err)?,
        None => WorldRootCommitInput::genesis(
            spec_subgraph_root,
            pareto_egraph_root,
            equiv_edges_root,
            vein_promotions_blob,
        ),
    };
    let committed = commit_world_root(&mut store, commit_input).map_err(map_world_store_err)?;
    world_ref
        .compare_and_swap(parent_root.as_ref(), &committed)
        .map_err(map_world_core_err)?;

    let world_root_hex = committed.world_root_blake3().to_hex();
    let spec_root_hex = committed.spec_subgraph_root().map(Blake3Hex32::to_hex);
    let payload = json!({
        "schema": SCHEMA_STORE_INDEX_NFD1_V1,
        "world_root": world_root_hex,
        "generation": committed.generation(),
        "files_indexed": nssa_paths.len(),
        "total_nodes": total_nodes,
        "newly_indexed_subgraphs": newly_indexed_subgraphs,
        "reused_subgraphs": reused_subgraphs,
        "spec_subgraph_root": spec_root_hex,
        "proof_status": proof_status,
        "execution_admitted": false,
    });

    match format {
        OutputFormat::Json => emit_json_value(&payload)?,
        OutputFormat::Text => {
            println!(
                "NOBLE STORE INDEX-NFD1: gen={} files={} total_nodes={} new={} reused={}",
                committed.generation(),
                nssa_paths.len(),
                total_nodes,
                newly_indexed_subgraphs,
                reused_subgraphs
            );
            println!(
                "  world_root         : {}",
                committed.world_root_blake3().to_hex()
            );
            if let Some(ref root) = spec_root_hex {
                println!("  spec_subgraph_root : {root}");
            }
        }
    }
    Ok(())
}

pub(crate) fn cmd_store_world_status(args: &[String]) -> Result<(), CliError> {
    use noble_store_core::core::Blake3Hex32;
    use noble_store_core::local_disk::{AtomicWorldRootRef, ShardedDiskBlobStore};
    use noble_store_core::merkle_world::{load_world_root, world_collect_reachable};
    use noble_store_core::storage_port::SlotStoragePort;

    let mut store_dir: Option<PathBuf> = None;

    let format = {
        let flags = vec![(
            "--store-dir",
            CliFlagTarget::path("a directory path", &mut store_dir),
        )];
        let CliParseOutcome::Parsed(f) = parse_cli_flags(
            args,
            "noble store world-status",
            flags,
            CliPositionalPath::None,
        )?
        else {
            println!("usage: noble store world-status --store-dir <DIR> [--json]");
            return Ok(());
        };
        f
    };

    let store_dir = store_dir.ok_or_else(|| {
        CliError::usage("`noble store world-status` requires `--store-dir <DIR>`")
    })?;
    reject_symlink_if_exists(&store_dir, "store dir")?;

    let world_ref =
        AtomicWorldRootRef::open_existing(store_dir.clone()).map_err(map_world_core_err)?;
    let store =
        ShardedDiskBlobStore::open_existing(store_dir.join("blobs")).map_err(map_world_core_err)?;
    let root_digest = world_ref
        .read_current()
        .map_err(map_world_core_err)?
        .ok_or_else(|| {
            CliError::fail(
                "E_STORE_WORLD_ROOT_MISSING",
                format!(
                    "no committed world root pointer found at `{}`",
                    world_ref.path().display()
                ),
            )
        })?;
    let snap = load_world_root(&store, &root_digest).map_err(map_world_store_err)?;

    let mut reachable: BTreeSet<Blake3Hex32> = BTreeSet::new();
    world_collect_reachable(&store, snap.world_root_blake3(), &mut reachable)
        .map_err(map_world_store_err)?;
    if let Some(vein_blob) = snap.vein_promotions_blob() {
        let present = store.get_blob(vein_blob).map_err(map_world_store_err)?;
        ensure_cli_ok(present.is_some(), "E_STORE_WORLD_BLOB_MISSING", || {
            format!(
                "vein_promotions_blob `{}` missing from CAS store",
                vein_blob.to_hex()
            )
        })?;
    }

    let world_root_hex = snap.world_root_blake3().to_hex();
    let parent_hex = snap.parent_world_root().map(Blake3Hex32::to_hex);
    let spec_root_hex = snap.spec_subgraph_root().map(Blake3Hex32::to_hex);
    let pareto_root_hex = snap.pareto_egraph_root().map(Blake3Hex32::to_hex);
    let equiv_root_hex = snap.equiv_edges_root().map(Blake3Hex32::to_hex);
    let vein_blob_hex = snap.vein_promotions_blob().map(Blake3Hex32::to_hex);

    let payload = json!({
        "schema": SCHEMA_STORE_WORLD_STATUS_V1,
        "world_root": world_root_hex,
        "generation": snap.generation(),
        "parent_world_root": parent_hex,
        "spec_subgraph_root": spec_root_hex,
        "pareto_egraph_root": pareto_root_hex,
        "equiv_edges_root": equiv_root_hex,
        "vein_promotions_blob": vein_blob_hex,
        "reachable_blobs": reachable.len(),
        "execution_admitted": false,
    });

    match format {
        OutputFormat::Json => emit_json_value(&payload)?,
        OutputFormat::Text => {
            println!(
                "NOBLE STORE WORLD-STATUS: gen={} reachable_blobs={}",
                snap.generation(),
                reachable.len()
            );
            println!("  world_root           : {world_root_hex}");
            println!(
                "  parent_world_root    : {}",
                parent_hex.as_deref().unwrap_or("<none>")
            );
            println!(
                "  spec_subgraph_root   : {}",
                spec_root_hex.as_deref().unwrap_or("<none>")
            );
            println!(
                "  pareto_egraph_root   : {}",
                pareto_root_hex.as_deref().unwrap_or("<none>")
            );
            println!(
                "  equiv_edges_root     : {}",
                equiv_root_hex.as_deref().unwrap_or("<none>")
            );
            println!(
                "  vein_promotions_blob : {}",
                vein_blob_hex.as_deref().unwrap_or("<none>")
            );
        }
    }
    Ok(())
}
