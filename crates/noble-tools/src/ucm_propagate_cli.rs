#![forbid(unsafe_code)]
//! CLI handlers for `noble ucm propagate`, `noble ucm resolve`, and `noble ucm equiv-register`.
//!
//! Strictly outside Noble's TCB (`#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`,
//! ZERO `#[cfg(test)]`, ZERO `..` struct wildcards).
//!
//! Honest boundary: these commands update content-addressed namespace snapshots, `NFD1`
//! dependency graphs, equivalence-edge advisories, and Pareto candidate selection metadata
//! only, always reporting `"execution_admitted": false`. Executable RX sealing remains
//! strictly gated by typed Gate 17 `.npkg` v3 admission.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use noble_ssa_ast::ast::{
    AstError, Blake3Hex, CalleeLookup, ResolvedBuiltinCallee, ResolvedSwCallee, ResolvedSwImport,
    ResolvedSwTarget,
};
use noble_ssa_ast::builtins::BuiltinCalleeResolver;
use noble_ssa_ast::parser::parse_store_world_ssa_with_resolver;
use noble_store_core::core::{AbiId, Blake3Hex32, ContractId, VerifiedImplSlot};
use noble_store_core::flat_dag_store::{get_flat_dag, put_flat_dag};
use noble_store_core::local_disk::{AtomicWorldRootRef, LocalOfflineStore, ShardedDiskBlobStore};
use noble_store_core::merkle_world::{
    commit_world_root, load_world_root, WorldRootCommitInput, WorldRootSnapshot,
    E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH, E_MERKLE_WORLD_BLOB_NOT_FOUND,
    E_MERKLE_WORLD_CORRUPT_PARETO, E_MERKLE_WORLD_EQUIV_CONFLICT, E_MERKLE_WORLD_INVALID_BITMAP,
    E_MERKLE_WORLD_INVALID_CANDIDATE, E_MERKLE_WORLD_INVALID_GENERATION,
    E_MERKLE_WORLD_INVALID_NPKG, E_MERKLE_WORLD_INVALID_PATH, E_MERKLE_WORLD_KEY_MISMATCH,
    E_MERKLE_WORLD_KIND, E_MERKLE_WORLD_LIMIT_EXCEEDED, E_MERKLE_WORLD_MAGIC,
    E_MERKLE_WORLD_MAX_DEPTH, E_MERKLE_WORLD_MVCC_DIVERGED, E_MERKLE_WORLD_MVCC_DOWNGRADE,
    E_MERKLE_WORLD_TRAILING_BYTES, E_MERKLE_WORLD_TRUNCATED, E_MERKLE_WORLD_UNADMITTED_CANDIDATE,
};
use noble_store_core::storage_port::{ContractStoreEntry, SlotStoragePort, StoreError};
use noble_store_core::ucm_namespace::{get_snapshot, put_snapshot, NamespaceSnapshot, TermBinding};
use noble_store_core::ucm_propagate::{
    propagate_explicit_rewrite_with_hook, propagate_patch_in_snapshot_with_hook,
    register_ucm_equiv_edge, resolve_ucm_term_pareto, CutoffReason, DagRewriteResult,
    ParetoCandidateSummary, ParetoResolveBudget, PropagatedTermRecord, E_UCM_EQUIV_INVALID,
    E_UCM_INVALID_ISA, E_UCM_NO_SPEC_ID, E_UCM_PARETO_NO_CANDIDATE, E_UCM_PARETO_UNADMITTED,
    E_UCM_PROPAGATE_CYCLE, E_UCM_PROPAGATE_DEPTH_EXCEEDED, E_UCM_PROPAGATE_INVALID,
    MAX_PROPAGATE_DEPTH,
};
use noble_verify_ext::flat_ssa_dag::{DagDigest, FlatDagArena, ReconstructedStoreWorldProg};
use serde_json::{json, Value};

use crate::nfd1_view::{render_store_world_prog_view, DagViewStyle};
use crate::ucm_cli::{
    commit_branch_head_cas_inner, derive_view_fn_name, emit_ucm_report, load_branch_snapshot,
    map_store_err, open_existing_store_if_present, resolve_term_selector, ucm_usage_err,
    BranchName, UcmCliError, UcmOutputFormat, DEFAULT_UCM_BRANCH, E_NUCM_BRANCH_NOT_FOUND,
    E_NUCM_IO, E_NUCM_STORE, UCM_CLI_USAGE,
};

/// Frozen JSON schema for `noble ucm propagate`.
pub const UCM_PROPAGATE_SCHEMA_V1: &str = "noble.ucm-propagate.v1";
/// Frozen JSON schema for `noble ucm resolve`.
pub const UCM_RESOLVE_SCHEMA_V1: &str = "noble.ucm-resolve.v1";
/// Frozen JSON schema for `noble ucm equiv-register`.
pub const UCM_EQUIV_REGISTER_SCHEMA_V1: &str = "noble.ucm-equiv-register.v1";
/// Preserved error code for concurrent `world_root.hex` compare-and-swap mismatch.
pub const E_WORLD_ROOT_CAS_MISMATCH: &str = "E_WORLD_ROOT_CAS_MISMATCH";

type RewrittenProgCache = BTreeMap<Blake3Hex32, (Blake3Hex32, ReconstructedStoreWorldProg)>;

fn map_propagate_store_err(err: StoreError) -> UcmCliError {
    if let StoreError::Storage(ref msg) = err {
        let extra_codes = [
            E_UCM_PROPAGATE_CYCLE,
            E_UCM_PROPAGATE_INVALID,
            E_UCM_PROPAGATE_DEPTH_EXCEEDED,
            E_UCM_NO_SPEC_ID,
            E_UCM_INVALID_ISA,
            E_UCM_PARETO_NO_CANDIDATE,
            E_UCM_PARETO_UNADMITTED,
            E_UCM_EQUIV_INVALID,
            E_MERKLE_WORLD_MAGIC,
            E_MERKLE_WORLD_KIND,
            E_MERKLE_WORLD_TRUNCATED,
            E_MERKLE_WORLD_TRAILING_BYTES,
            E_MERKLE_WORLD_BLOB_NOT_FOUND,
            E_MERKLE_WORLD_MAX_DEPTH,
            E_MERKLE_WORLD_INVALID_BITMAP,
            E_MERKLE_WORLD_INVALID_CANDIDATE,
            E_MERKLE_WORLD_INVALID_GENERATION,
            E_MERKLE_WORLD_KEY_MISMATCH,
            E_MERKLE_WORLD_MVCC_DOWNGRADE,
            E_MERKLE_WORLD_MVCC_DIVERGED,
            E_MERKLE_WORLD_LIMIT_EXCEEDED,
            E_MERKLE_WORLD_CORRUPT_PARETO,
            E_MERKLE_WORLD_EQUIV_CONFLICT,
            E_MERKLE_WORLD_INVALID_PATH,
            E_MERKLE_WORLD_INVALID_NPKG,
            E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
            E_MERKLE_WORLD_UNADMITTED_CANDIDATE,
        ];
        for code in extra_codes {
            if msg.starts_with(code) {
                return UcmCliError::fail(code, msg.clone());
            }
        }
    }
    map_store_err(err)
}

fn assign_once_str(
    slot: &mut Option<String>,
    val: &str,
    flag: &str,
    cmd: &str,
) -> Result<(), UcmCliError> {
    if val.is_empty() {
        return Err(ucm_usage_err(format!("{flag} requires a non-empty value for `{cmd}`")));
    }
    if slot.is_some() {
        return Err(ucm_usage_err(format!("duplicate {flag} for `{cmd}`")));
    }
    *slot = Some(val.to_string());
    Ok(())
}

fn assign_once_path(
    slot: &mut Option<PathBuf>,
    val: &str,
    flag: &str,
    cmd: &str,
) -> Result<(), UcmCliError> {
    if val.is_empty() {
        return Err(ucm_usage_err(format!("{flag} requires a non-empty path for `{cmd}`")));
    }
    if slot.is_some() {
        return Err(ucm_usage_err(format!("duplicate {flag} for `{cmd}`")));
    }
    *slot = Some(PathBuf::from(val));
    Ok(())
}

fn parse_branch_opt(raw: Option<&str>) -> Result<BranchName, UcmCliError> {
    let name = match raw {
        Some(b) => b,
        None => DEFAULT_UCM_BRANCH,
    };
    BranchName::parse(name)
}

fn parse_hex32_flag(raw: &str, flag: &str) -> Result<Blake3Hex32, UcmCliError> {
    Blake3Hex32::parse_hex(raw)
        .map_err(|e| ucm_usage_err(format!("invalid {flag} hex digest `{raw}`: {e}")))
}

fn load_optional_world_root_ro(
    store_dir: &Path,
) -> Result<(ShardedDiskBlobStore, Option<WorldRootSnapshot>), UcmCliError> {
    let sharded = ShardedDiskBlobStore::open_existing(store_dir.join("blobs"))
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let world_ref = AtomicWorldRootRef::open_existing(store_dir.to_path_buf())
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, e.to_string()))?;
    let world_snap = match world_ref
        .read_current()
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, e.to_string()))?
    {
        Some(digest) => {
            let loaded = load_world_root(&sharded, &digest).map_err(map_propagate_store_err)?;
            Some(loaded)
        }
        None => None,
    };
    Ok((sharded, world_snap))
}

/// Dual-view storage adapter for `noble ucm propagate`:
/// - Reads blobs via [`ShardedDiskBlobStore`] so BOTH sharded `merkle_world` HAMT nodes AND flat
///   `LocalOfflineStore` UCM snapshots/`NFD1` blobs are transparently visible.
/// - Delegates `get_contract`/`read_active_slot` and all writes to `LocalOfflineStore` when
///   `writer` is `Some`; in `--dry-run` mode (`writer == None`), writes are strictly forbidden.
struct PropagateStorageBridge<'a> {
    reader: &'a ShardedDiskBlobStore,
    writer: Option<&'a mut LocalOfflineStore>,
}

impl SlotStoragePort for PropagateStorageBridge<'_> {
    fn put_contract(&mut self, entry: &ContractStoreEntry) -> Result<(), StoreError> {
        match self.writer.as_mut() {
            Some(w) => w.put_contract(entry),
            None => Err(StoreError::Storage(
                "dry-run propagation storage cannot write contracts".to_string(),
            )),
        }
    }

    fn get_contract(
        &self,
        contract_id: &ContractId,
    ) -> Result<Option<ContractStoreEntry>, StoreError> {
        match self.writer.as_deref() {
            Some(w) => w.get_contract(contract_id),
            None => self.reader.get_contract(contract_id),
        }
    }

    fn put_blob_verified(
        &mut self,
        expected_digest: &Blake3Hex32,
        bytes: &[u8],
    ) -> Result<(), StoreError> {
        match self.writer.as_mut() {
            Some(w) => w.put_blob_verified(expected_digest, bytes),
            None => Err(StoreError::Storage(
                "dry-run propagation storage cannot persist blobs".to_string(),
            )),
        }
    }

    fn get_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError> {
        self.reader.get_blob(digest)
    }

    fn read_active_slot(&self, abi_id: &AbiId) -> Result<Option<VerifiedImplSlot>, StoreError> {
        match self.writer.as_deref() {
            Some(w) => w.read_active_slot(abi_id),
            None => self.reader.read_active_slot(abi_id),
        }
    }

    fn commit_slot_atomic(&mut self, slot: VerifiedImplSlot) -> Result<(), StoreError> {
        match self.writer.as_mut() {
            Some(w) => w.commit_slot_atomic(slot),
            None => Err(StoreError::Storage(
                "dry-run propagation storage cannot commit slots".to_string(),
            )),
        }
    }
}

struct PropagateSwCalleeResolver {
    by_name: BTreeMap<String, ResolvedSwTarget>,
    by_hash: BTreeMap<String, ResolvedSwTarget>,
}

impl CalleeLookup for PropagateSwCalleeResolver {
    fn resolve_builtin(
        &self,
        sel: &str,
        expected_arity: usize,
        callee_idx: usize,
    ) -> Result<ResolvedBuiltinCallee, AstError> {
        BuiltinCalleeResolver::with_builtin_proved_kernels().resolve_builtin(
            sel,
            expected_arity,
            callee_idx,
        )
    }

    fn resolve_sw(
        &self,
        sel: &str,
        expected_arity: usize,
        callee_idx: usize,
    ) -> Result<ResolvedSwTarget, AstError> {
        let found = self.by_name.get(sel).or_else(|| self.by_hash.get(sel));
        let Some(template) = found else {
            return Err(AstError::new(
                "E_SW_CALLEE_UNKNOWN_HASH",
                format!("sw:{sel}"),
            ));
        };
        let actual_arity = match template {
            ResolvedSwTarget::V1Callee(c) => c.arity,
            ResolvedSwTarget::V2Import(imp) => imp.arity,
        };
        if actual_arity != expected_arity {
            return Err(AstError::new(
                "E_SW_CALLEE_ARITY_MISMATCH",
                format!("expected arity {actual_arity}, got {expected_arity}"),
            ));
        }
        match template.clone() {
            ResolvedSwTarget::V1Callee(mut c) => {
                c.callee_idx = callee_idx;
                Ok(ResolvedSwTarget::V1Callee(c))
            }
            ResolvedSwTarget::V2Import(mut imp) => {
                imp.callee_idx = callee_idx;
                Ok(ResolvedSwTarget::V2Import(imp))
            }
        }
    }
}

fn load_prog_from_binding<S: SlotStoragePort>(
    storage: &S,
    binding: &TermBinding,
) -> Result<Option<(Blake3Hex32, ReconstructedStoreWorldProg)>, StoreError> {
    if storage.get_blob(&binding.dag_blob)?.is_none() {
        return Ok(None);
    }
    let expected = DagDigest::parse_hex(&binding.dag_root.to_hex())
        .map_err(|e| StoreError::Storage(e.to_string()))?;
    let arena = get_flat_dag(storage, &binding.dag_blob, expected)?;
    let prog = arena
        .to_store_world_prog()
        .map_err(|e| StoreError::Storage(e.to_string()))?;
    Ok(Some((binding.dag_blob.clone(), prog)))
}

fn find_reconstructed_prog_for_root<S: SlotStoragePort>(
    storage: &S,
    snap: &NamespaceSnapshot,
    rewritten_progs: &RewrittenProgCache,
    target_root: &Blake3Hex32,
) -> Result<Option<(Blake3Hex32, ReconstructedStoreWorldProg)>, StoreError> {
    if let Some(cached) = rewritten_progs.get(target_root) {
        return Ok(Some(cached.clone()));
    }
    for binding in snap.terms.values() {
        if &binding.dag_root == target_root {
            return load_prog_from_binding(storage, binding);
        }
    }
    let mut cursor = snap.parent_snapshot.clone();
    let mut visited_parents: BTreeSet<Blake3Hex32> = BTreeSet::new();
    for _ in 0..MAX_PROPAGATE_DEPTH {
        let Some(parent_digest) = cursor else {
            break;
        };
        if !visited_parents.insert(parent_digest.clone()) {
            break;
        }
        if storage.get_blob(&parent_digest)?.is_none() {
            break;
        }
        let parent_snap = get_snapshot(storage, &parent_digest)?;
        for binding in parent_snap.terms.values() {
            if &binding.dag_root == target_root {
                return load_prog_from_binding(storage, binding);
            }
        }
        cursor = parent_snap.parent_snapshot;
    }
    Ok(None)
}

fn compute_prog_static_stack_bytes(prog: &ReconstructedStoreWorldProg) -> usize {
    let mut max_callee_stack = 0usize;
    for c in &prog.callees {
        max_callee_stack = max_callee_stack.max(c.static_stack_bytes);
    }
    for c in &prog.sw_callees {
        max_callee_stack = max_callee_stack.max(c.static_stack_bytes);
    }
    for imp in &prog.sw_imports {
        max_callee_stack = max_callee_stack.max(imp.static_stack_bytes);
    }
    prog.frame_bytes.saturating_add(max_callee_stack)
}

fn compute_prog_depth(prog: &ReconstructedStoreWorldProg) -> usize {
    let mut max_child = 0usize;
    for c in &prog.sw_callees {
        max_child = max_child.max(c.depth.saturating_add(1));
    }
    for imp in &prog.sw_imports {
        max_child = max_child.max(imp.depth.saturating_add(1));
    }
    max_child
}

struct CalleeReplacement {
    new_blob: Blake3Hex32,
    new_root: Blake3Hex32,
    new_prog: ReconstructedStoreWorldProg,
    matched_by_root: bool,
    matched_by_ssa: bool,
}

fn insert_v1_sw_callees(
    resolver: &mut PropagateSwCalleeResolver,
    sw_callees: &[ResolvedSwCallee],
    v1_replacements: &BTreeMap<usize, CalleeReplacement>,
) -> Result<(), StoreError> {
    for (idx, orig) in sw_callees.iter().enumerate() {
        let replacement = match v1_replacements.get(&idx) {
            Some(rep) => {
                let new_ssa = rep
                    .new_prog
                    .canonical_ssa_blake3()
                    .map_err(|e| StoreError::Storage(e.to_string()))?;
                let new_raw_hex = Blake3Hex::from_digest_bytes(rep.new_blob.as_bytes());
                ResolvedSwTarget::V1Callee(ResolvedSwCallee {
                    callee_idx: orig.callee_idx,
                    canonical_name: orig.canonical_name.clone(),
                    depth: compute_prog_depth(&rep.new_prog),
                    arity: rep.new_prog.arity,
                    static_stack_bytes: compute_prog_static_stack_bytes(&rep.new_prog),
                    ssa_blake3: new_ssa,
                    raw_text_blake3: new_raw_hex,
                    entry_pre: rep.new_prog.entry_pre.clone(),
                })
            }
            None => ResolvedSwTarget::V1Callee(orig.clone()),
        };
        let rendered_name = if orig.canonical_name.is_empty() {
            format!("sw_callee_{}", orig.callee_idx)
        } else {
            orig.canonical_name.clone()
        };
        resolver.by_name.insert(rendered_name, replacement.clone());
        resolver
            .by_hash
            .insert(orig.ssa_blake3.as_str().to_string(), replacement.clone());
        resolver
            .by_hash
            .insert(orig.raw_text_blake3.as_str().to_string(), replacement);
    }
    Ok(())
}

fn insert_v2_sw_imports(
    resolver: &mut PropagateSwCalleeResolver,
    sw_imports: &[ResolvedSwImport],
    v2_replacements: &BTreeMap<usize, CalleeReplacement>,
) -> Result<(), StoreError> {
    for (idx, orig) in sw_imports.iter().enumerate() {
        let replacement = match v2_replacements.get(&idx) {
            Some(rep) => {
                let new_import_hex = if rep.matched_by_root {
                    Blake3Hex::from_digest_bytes(rep.new_root.as_bytes())
                } else if rep.matched_by_ssa {
                    rep.new_prog
                        .canonical_ssa_blake3()
                        .map_err(|e| StoreError::Storage(e.to_string()))?
                } else {
                    Blake3Hex::from_digest_bytes(rep.new_blob.as_bytes())
                };
                ResolvedSwTarget::V2Import(ResolvedSwImport {
                    callee_idx: orig.callee_idx,
                    diagnostic_label: orig.diagnostic_label.clone(),
                    import_id_hex: new_import_hex,
                    depth: compute_prog_depth(&rep.new_prog),
                    arity: rep.new_prog.arity,
                    static_stack_bytes: compute_prog_static_stack_bytes(&rep.new_prog),
                    entry_pre: rep.new_prog.entry_pre.clone(),
                })
            }
            None => ResolvedSwTarget::V2Import(orig.clone()),
        };
        let rendered_name = if orig.diagnostic_label.is_empty() {
            format!("sw_callee_{}", orig.callee_idx)
        } else {
            orig.diagnostic_label.clone()
        };
        resolver.by_name.insert(rendered_name, replacement.clone());
        resolver
            .by_hash
            .insert(orig.import_id_hex.as_str().to_string(), replacement);
    }
    Ok(())
}

fn build_sw_rewrite_resolver(
    reconstructed: &ReconstructedStoreWorldProg,
    v1_replacements: &BTreeMap<usize, CalleeReplacement>,
    v2_replacements: &BTreeMap<usize, CalleeReplacement>,
) -> Result<PropagateSwCalleeResolver, StoreError> {
    let mut resolver = PropagateSwCalleeResolver {
        by_name: BTreeMap::new(),
        by_hash: BTreeMap::new(),
    };
    insert_v1_sw_callees(&mut resolver, &reconstructed.sw_callees, v1_replacements)?;
    insert_v2_sw_imports(&mut resolver, &reconstructed.sw_imports, v2_replacements)?;
    Ok(resolver)
}

fn encode_or_persist_rewritten_arena<S: SlotStoragePort>(
    storage: &mut S,
    new_arena: &FlatDagArena,
    dry_run: bool,
) -> Result<DagRewriteResult, StoreError> {
    let (new_dag_blob, new_dag_root) = if dry_run {
        let wire = new_arena
            .encode_nfd1()
            .map_err(|e| StoreError::Storage(e.to_string()))?;
        (
            Blake3Hex32::of_bytes(&wire),
            Blake3Hex32::from_bytes(*new_arena.root_digest().as_bytes()),
        )
    } else {
        let receipt = put_flat_dag(storage, new_arena)?;
        (
            receipt.wire_blob_blake3().clone(),
            Blake3Hex32::from_bytes(*receipt.root_digest().as_bytes()),
        )
    };
    Ok(DagRewriteResult {
        new_dag_blob,
        new_dag_root,
    })
}

fn collect_callee_replacements<S: SlotStoragePort>(
    storage: &S,
    snap: &NamespaceSnapshot,
    rewritten_progs: &RewrittenProgCache,
    reconstructed: &ReconstructedStoreWorldProg,
    matched_rewrites: &[(Blake3Hex32, Blake3Hex32)],
) -> Result<(BTreeMap<usize, CalleeReplacement>, BTreeMap<usize, CalleeReplacement>), StoreError> {
    let mut v1_replacements: BTreeMap<usize, CalleeReplacement> = BTreeMap::new();
    let mut v2_replacements: BTreeMap<usize, CalleeReplacement> = BTreeMap::new();

    for (old_callee_root, new_callee_root) in matched_rewrites {
        let Some((new_blob, new_prog)) =
            find_reconstructed_prog_for_root(storage, snap, rewritten_progs, new_callee_root)?
        else {
            continue;
        };
        let old_root_hex = old_callee_root.to_hex();
        let old_prog_info =
            find_reconstructed_prog_for_root(storage, snap, rewritten_progs, old_callee_root)?;
        let old_blob_hex = old_prog_info.as_ref().map(|(b, _)| b.to_hex());
        let old_ssa_hex = old_prog_info
            .as_ref()
            .and_then(|(_, p)| p.canonical_ssa_blake3().ok())
            .map(|h| h.as_str().to_string());

        for (idx, c) in reconstructed.sw_callees.iter().enumerate() {
            let ssa_s = c.ssa_blake3.as_str();
            let raw_s = c.raw_text_blake3.as_str();
            let by_root = ssa_s == old_root_hex || raw_s == old_root_hex;
            let by_ssa = old_ssa_hex.as_deref() == Some(ssa_s)
                || old_ssa_hex.as_deref() == Some(raw_s);
            let by_blob = old_blob_hex.as_deref() == Some(raw_s);
            if by_root || by_ssa || by_blob {
                v1_replacements.insert(
                    idx,
                    CalleeReplacement {
                        new_blob: new_blob.clone(),
                        new_root: new_callee_root.clone(),
                        new_prog: new_prog.clone(),
                        matched_by_root: by_root,
                        matched_by_ssa: by_ssa,
                    },
                );
            }
        }

        for (idx, imp) in reconstructed.sw_imports.iter().enumerate() {
            let imp_s = imp.import_id_hex.as_str();
            let by_root = imp_s == old_root_hex;
            let by_ssa = old_ssa_hex.as_deref() == Some(imp_s);
            let by_blob = old_blob_hex.as_deref() == Some(imp_s);
            if by_root || by_ssa || by_blob {
                v2_replacements.insert(
                    idx,
                    CalleeReplacement {
                        new_blob: new_blob.clone(),
                        new_root: new_callee_root.clone(),
                        new_prog: new_prog.clone(),
                        matched_by_root: by_root,
                        matched_by_ssa: by_ssa,
                    },
                );
            }
        }
    }

    Ok((v1_replacements, v2_replacements))
}

fn rewrite_caller_nfd1_if_needed<S: SlotStoragePort>(
    storage: &mut S,
    snap: &NamespaceSnapshot,
    rewritten_progs: &mut RewrittenProgCache,
    caller_path: &str,
    caller_binding: &TermBinding,
    matched_rewrites: &[(Blake3Hex32, Blake3Hex32)],
    dry_run: bool,
) -> Result<Option<DagRewriteResult>, StoreError> {
    if storage.get_blob(&caller_binding.dag_blob)?.is_none() {
        return Ok(None);
    }
    let expected_root = DagDigest::parse_hex(&caller_binding.dag_root.to_hex())
        .map_err(|e| StoreError::Storage(e.to_string()))?;
    let arena = get_flat_dag(storage, &caller_binding.dag_blob, expected_root)?;
    let reconstructed = arena
        .to_store_world_prog()
        .map_err(|e| StoreError::Storage(e.to_string()))?;
    if reconstructed.sw_callees.is_empty() && reconstructed.sw_imports.is_empty() {
        return Ok(None);
    }

    let (v1_replacements, v2_replacements) = collect_callee_replacements(
        storage,
        snap,
        rewritten_progs,
        &reconstructed,
        matched_rewrites,
    )?;
    if v1_replacements.is_empty() && v2_replacements.is_empty() {
        return Ok(None);
    }

    let resolver = build_sw_rewrite_resolver(&reconstructed, &v1_replacements, &v2_replacements)?;
    let fn_name = derive_view_fn_name(caller_path);
    let rendered = render_store_world_prog_view(&reconstructed, DagViewStyle::Nssa, &fn_name)
        .map_err(StoreError::Storage)?;
    let reparsed = parse_store_world_ssa_with_resolver(&rendered, &resolver).map_err(|e| {
        StoreError::Storage(format!("re-parse rewritten caller `{caller_path}`: {e}"))
    })?;
    let new_arena = FlatDagArena::from_store_world_prog(&reparsed)
        .map_err(|e| StoreError::Storage(e.to_string()))?;
    let new_reconstructed = new_arena
        .to_store_world_prog()
        .map_err(|e| StoreError::Storage(e.to_string()))?;
    let result = encode_or_persist_rewritten_arena(storage, &new_arena, dry_run)?;
    rewritten_progs.insert(
        result.new_dag_root.clone(),
        (result.new_dag_blob.clone(), new_reconstructed),
    );
    Ok(Some(result))
}

// ---------------------------------------------------------------------------
// 1. `noble ucm propagate`
// ---------------------------------------------------------------------------

struct PropagateCliArgs {
    store_dir: PathBuf,
    branch: BranchName,
    explicit_pair: Option<(Blake3Hex32, Blake3Hex32)>,
    dry_run: bool,
    format: UcmOutputFormat,
}

struct PropagateFlagAcc {
    store: Option<PathBuf>,
    branch: Option<String>,
    from_raw: Option<String>,
    to_raw: Option<String>,
}

fn finish_propagate_cli_args(
    acc: PropagateFlagAcc,
    dry_run: bool,
    format: UcmOutputFormat,
) -> Result<PropagateCliArgs, UcmCliError> {
    let store_dir = acc
        .store
        .ok_or_else(|| ucm_usage_err("missing required `--store <dir>` for `noble ucm propagate`"))?;
    let explicit_pair = match (acc.from_raw.as_deref(), acc.to_raw.as_deref()) {
        (Some(f), Some(t)) => Some((parse_hex32_flag(f, "--from")?, parse_hex32_flag(t, "--to")?)),
        (None, None) => None,
        (Some(_), None) | (None, Some(_)) => {
            return Err(ucm_usage_err(
                "`--from <hex64>` and `--to <hex64>` must be supplied together for `noble ucm propagate`",
            ));
        }
    };
    Ok(PropagateCliArgs {
        store_dir,
        branch: parse_branch_opt(acc.branch.as_deref())?,
        explicit_pair,
        dry_run,
        format,
    })
}

fn parse_propagate_cli_args(args: &[String]) -> Result<Option<PropagateCliArgs>, UcmCliError> {
    let cmd = "noble ucm propagate";
    let mut acc = PropagateFlagAcc {
        store: None,
        branch: None,
        from_raw: None,
        to_raw: None,
    };
    let mut dry_run = false;
    let mut format = UcmOutputFormat::Text;

    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-h" | "--help" => {
                println!("{UCM_CLI_USAGE}");
                return Ok(None);
            }
            "--json" => {
                format = UcmOutputFormat::Json;
                i = i.saturating_add(1);
            }
            "--dry-run" => {
                dry_run = true;
                i = i.saturating_add(1);
            }
            "--store" | "--branch" | "--from" | "--to" => {
                let val = args
                    .get(i.saturating_add(1))
                    .ok_or_else(|| ucm_usage_err(format!("{arg} requires a value for `{cmd}`")))?;
                if val.starts_with("--") {
                    return Err(ucm_usage_err(format!(
                        "{arg} requires a value before `{val}` for `{cmd}`"
                    )));
                }
                assign_propagate_flag(arg, val, cmd, &mut acc)?;
                i = i.saturating_add(2);
            }
            other => {
                let Some((flag, val)) = other.split_once('=') else {
                    return Err(ucm_usage_err(format!("unexpected argument `{other}` for `{cmd}`")));
                };
                assign_propagate_flag(flag, val, cmd, &mut acc)?;
                i = i.saturating_add(1);
            }
        }
    }
    Ok(Some(finish_propagate_cli_args(acc, dry_run, format)?))
}

fn assign_propagate_flag(
    flag: &str,
    val: &str,
    cmd: &str,
    acc: &mut PropagateFlagAcc,
) -> Result<(), UcmCliError> {
    match flag {
        "--store" => assign_once_path(&mut acc.store, val, flag, cmd),
        "--branch" => assign_once_str(&mut acc.branch, val, flag, cmd),
        "--from" => assign_once_str(&mut acc.from_raw, val, flag, cmd),
        "--to" => assign_once_str(&mut acc.to_raw, val, flag, cmd),
        other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
    }
}

fn cutoff_reason_to_json(reason: &CutoffReason) -> Value {
    match reason {
        CutoffReason::AlphaIdentical => json!({
            "kind": reason.kind_str(),
            "zero_reproof": true,
        }),
        CutoffReason::EquivEdgeAdvisoryUnverified {
            proof_blob,
            dep_cut_mask,
        } => json!({
            "kind": reason.kind_str(),
            "proof_blob": proof_blob.to_hex(),
            "dep_cut_mask": dep_cut_mask,
            "zero_reproof": false,
            "status": "unverified_cas_blob_ref",
        }),
        CutoffReason::NoneReproofRequired => json!({
            "kind": reason.kind_str(),
            "zero_reproof": false,
        }),
    }
}

fn propagated_term_to_json(rec: &PropagatedTermRecord) -> Value {
    let PropagatedTermRecord {
        path,
        old_callee_root,
        new_callee_root,
        rewritten_callees,
        old_dag_root,
        new_dag_root,
        old_dag_blob,
        new_dag_blob,
        nfd1_rewritten,
        cutoff_reason,
        reproof_required,
        cleared_stale_npkg,
        depth,
    } = rec;
    let pairs_json: Vec<Value> = rewritten_callees
        .iter()
        .map(|(old_c, new_c)| {
            json!({
                "old": old_c.to_hex(),
                "new": new_c.to_hex(),
            })
        })
        .collect();
    json!({
        "path": path,
        "old_callee_root": old_callee_root.to_hex(),
        "new_callee_root": new_callee_root.to_hex(),
        "rewritten_callees": pairs_json,
        "old_dag_root": old_dag_root.to_hex(),
        "new_dag_root": new_dag_root.to_hex(),
        "old_dag_blob": old_dag_blob.to_hex(),
        "new_dag_blob": new_dag_blob.to_hex(),
        "nfd1_rewritten": nfd1_rewritten,
        "cutoff_reason": cutoff_reason_to_json(cutoff_reason),
        "reproof_required": reproof_required,
        "cleared_stale_npkg": cleared_stale_npkg,
        "depth": depth,
    })
}

fn emit_propagate_outcome(
    inp: &PropagateCliArgs,
    outcome: &noble_store_core::ucm_propagate::PropagationOutcome,
    snapshot_digest: &Blake3Hex32,
) -> Result<(), UcmCliError> {
    let rewritten_json: Vec<Value> = outcome
        .rewritten_terms()
        .iter()
        .map(propagated_term_to_json)
        .collect();
    let equiv_matched_hex = outcome.equiv_edge_matched().map(Blake3Hex32::to_hex);
    let json_val = json!({
        "schema": UCM_PROPAGATE_SCHEMA_V1,
        "ok": true,
        "branch": inp.branch.as_str(),
        "dry_run": inp.dry_run,
        "no_op": outcome.no_op(),
        "old_root": outcome.old_root().to_hex(),
        "new_root": outcome.new_root().to_hex(),
        "rewritten_terms": rewritten_json,
        "cutoff_terms": outcome.cutoff_terms(),
        "reproof_required_terms": outcome.reproof_required_terms(),
        "unaffected_terms": outcome.unaffected_terms(),
        "zero_reproof_cutoff": outcome.zero_reproof_cutoff(),
        "equiv_edge_matched": equiv_matched_hex,
        "equiv_edge_status": outcome.equiv_edge_status(),
        "patches_consumed": outcome.patches_consumed(),
        "alpha_patches_pruned": outcome.alpha_patches_pruned(),
        "snapshot_digest": snapshot_digest.to_hex(),
        "generation": outcome.new_snapshot().generation,
        "execution_admitted": outcome.execution_admitted(),
    });
    let rows = [
        ("branch", inp.branch.as_str().to_string()),
        ("dry_run", inp.dry_run.to_string()),
        ("no_op", outcome.no_op().to_string()),
        ("rewritten_terms", outcome.rewritten_terms().len().to_string()),
        ("cutoff_terms", outcome.cutoff_terms().len().to_string()),
        ("reproof_required", outcome.reproof_required_terms().len().to_string()),
        ("zero_reproof_cut", outcome.zero_reproof_cutoff().to_string()),
        ("equiv_edge_status", outcome.equiv_edge_status().to_string()),
        ("generation", outcome.new_snapshot().generation.to_string()),
        ("snapshot_digest", snapshot_digest.to_hex()),
    ];
    emit_ucm_report(inp.format, &json_val, "Noble UCM Propagate", &rows)
}

/// CLI entrypoint for `noble ucm propagate`.
pub fn run_ucm_propagate_cli(args: &[String]) -> Result<(), UcmCliError> {
    let Some(inp) = parse_propagate_cli_args(args)? else {
        return Ok(());
    };

    let mut ucm_store = if inp.dry_run {
        LocalOfflineStore::open_existing(inp.store_dir.clone())
            .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?
    } else {
        LocalOfflineStore::open(inp.store_dir.clone())
            .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?
    };
    let (prev_head, snap) = load_branch_snapshot(&ucm_store, &inp.store_dir, &inp.branch)?;
    let (sharded, world_snap) = load_optional_world_root_ro(&inp.store_dir)?;
    let equiv_root = world_snap.as_ref().and_then(|w| w.equiv_edges_root()).cloned();

    let snap_for_hook = snap.clone();
    let dry_run = inp.dry_run;
    let outcome = {
        let mut bridge = PropagateStorageBridge {
            reader: &sharded,
            writer: if dry_run { None } else { Some(&mut ucm_store) },
        };
        let mut rewritten_progs: RewrittenProgCache = BTreeMap::new();
        let hook = |st: &mut PropagateStorageBridge<'_>,
                    path: &str,
                    binding: &TermBinding,
                    matched: &[(Blake3Hex32, Blake3Hex32)],
                    _all_rewrites: &BTreeMap<Blake3Hex32, Blake3Hex32>| {
            rewrite_caller_nfd1_if_needed(
                st,
                &snap_for_hook,
                &mut rewritten_progs,
                path,
                binding,
                matched,
                dry_run,
            )
        };
        match &inp.explicit_pair {
            Some((old_r, new_r)) => propagate_explicit_rewrite_with_hook(
                &mut bridge,
                &snap,
                equiv_root.as_ref(),
                old_r,
                new_r,
                hook,
            ),
            None => {
                propagate_patch_in_snapshot_with_hook(&mut bridge, &snap, equiv_root.as_ref(), hook)
            }
        }
        .map_err(map_propagate_store_err)?
    };

    let snapshot_digest = if outcome.no_op() {
        prev_head
    } else if inp.dry_run {
        outcome
            .new_snapshot()
            .snapshot_digest()
            .map_err(map_propagate_store_err)?
    } else {
        let persisted =
            put_snapshot(&mut ucm_store, outcome.new_snapshot()).map_err(map_propagate_store_err)?;
        commit_branch_head_cas_inner(&inp.store_dir, &inp.branch, Some(&prev_head), &persisted)?;
        persisted
    };
    emit_propagate_outcome(&inp, &outcome, &snapshot_digest)
}

// ---------------------------------------------------------------------------
// 2. `noble ucm resolve`
// ---------------------------------------------------------------------------

struct ResolveCliArgs {
    selector: String,
    store_dir: PathBuf,
    branch: BranchName,
    budget: ParetoResolveBudget,
    format: UcmOutputFormat,
}

struct ResolveFlagAcc {
    store: Option<PathBuf>,
    branch: Option<String>,
    isa: Option<String>,
    max_stack: Option<String>,
    max_steps: Option<String>,
    ct_raw: Option<String>,
}

fn finish_resolve_cli_args(
    mut positionals: Vec<String>,
    acc: ResolveFlagAcc,
    allow_unadmitted_diagnostic: bool,
    explicit_require_proof_admitted: bool,
    format: UcmOutputFormat,
) -> Result<ResolveCliArgs, UcmCliError> {
    if allow_unadmitted_diagnostic && explicit_require_proof_admitted {
        return Err(ucm_usage_err(
            "cannot combine `--allow-unadmitted-diagnostic` with `--require-proof-admitted` \
             for `noble ucm resolve`",
        ));
    }
    if positionals.len() != 1 {
        return Err(ucm_usage_err(
            "usage: noble ucm resolve <path|#hash> --store <dir> --isa <isa> \
             [--max-stack <u64>] [--max-steps <u64>] [--ct <0..2>] \
             [--allow-unadmitted-diagnostic] [--branch main] [--json]",
        ));
    }
    let store_dir = acc
        .store
        .ok_or_else(|| ucm_usage_err("missing required `--store <dir>` for `noble ucm resolve`"))?;
    let isa_tag = acc
        .isa
        .ok_or_else(|| ucm_usage_err("missing required `--isa <isa>` for `noble ucm resolve`"))?;
    let max_stack_bytes = match acc.max_stack.as_deref() {
        Some(raw) => raw
            .parse::<u64>()
            .map_err(|e| ucm_usage_err(format!("invalid --max-stack `{raw}`: {e}")))?,
        None => u64::MAX,
    };
    let max_step_bound = match acc.max_steps.as_deref() {
        Some(raw) => Some(
            raw.parse::<u64>()
                .map_err(|e| ucm_usage_err(format!("invalid --max-steps `{raw}`: {e}")))?,
        ),
        None => None,
    };
    let min_ct_level = match acc.ct_raw.as_deref() {
        Some(raw) => raw
            .parse::<u8>()
            .map_err(|e| ucm_usage_err(format!("invalid --ct `{raw}`: {e}")))?,
        None => 0u8,
    };
    Ok(ResolveCliArgs {
        selector: positionals.remove(0),
        store_dir,
        branch: parse_branch_opt(acc.branch.as_deref())?,
        budget: ParetoResolveBudget {
            isa_tag,
            max_stack_bytes,
            max_step_bound,
            min_ct_level,
            require_proof_admitted: !allow_unadmitted_diagnostic,
        },
        format,
    })
}

fn parse_resolve_cli_args(args: &[String]) -> Result<Option<ResolveCliArgs>, UcmCliError> {
    let cmd = "noble ucm resolve";
    let mut positionals: Vec<String> = Vec::new();
    let mut acc = ResolveFlagAcc {
        store: None,
        branch: None,
        isa: None,
        max_stack: None,
        max_steps: None,
        ct_raw: None,
    };
    let mut allow_unadmitted_diagnostic = false;
    let mut explicit_require_proof_admitted = false;
    let mut format = UcmOutputFormat::Text;

    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-h" | "--help" => {
                println!("{UCM_CLI_USAGE}");
                return Ok(None);
            }
            "--json" => {
                format = UcmOutputFormat::Json;
                i = i.saturating_add(1);
            }
            "--allow-unadmitted-diagnostic" => {
                allow_unadmitted_diagnostic = true;
                i = i.saturating_add(1);
            }
            "--require-proof-admitted" => {
                explicit_require_proof_admitted = true;
                i = i.saturating_add(1);
            }
            "--store" | "--branch" | "--isa" | "--max-stack" | "--max-steps" | "--ct" => {
                let val = args
                    .get(i.saturating_add(1))
                    .ok_or_else(|| ucm_usage_err(format!("{arg} requires a value for `{cmd}`")))?;
                if val.starts_with("--") {
                    return Err(ucm_usage_err(format!(
                        "{arg} requires a value before `{val}` for `{cmd}`"
                    )));
                }
                assign_resolve_flag(arg, val, cmd, &mut acc)?;
                i = i.saturating_add(2);
            }
            other => {
                if let Some((flag, val)) = other.split_once('=') {
                    assign_resolve_flag(flag, val, cmd, &mut acc)?;
                } else if other.starts_with('-') {
                    return Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`")));
                } else {
                    if positionals.len() >= 2 {
                        return Err(ucm_usage_err(format!("too many positional arguments for `{cmd}`")));
                    }
                    positionals.push(other.to_string());
                }
                i = i.saturating_add(1);
            }
        }
    }
    Ok(Some(finish_resolve_cli_args(
        positionals,
        acc,
        allow_unadmitted_diagnostic,
        explicit_require_proof_admitted,
        format,
    )?))
}

fn assign_resolve_flag(
    flag: &str,
    val: &str,
    cmd: &str,
    acc: &mut ResolveFlagAcc,
) -> Result<(), UcmCliError> {
    match flag {
        "--store" => assign_once_path(&mut acc.store, val, flag, cmd),
        "--branch" => assign_once_str(&mut acc.branch, val, flag, cmd),
        "--isa" => assign_once_str(&mut acc.isa, val, flag, cmd),
        "--max-stack" => assign_once_str(&mut acc.max_stack, val, flag, cmd),
        "--max-steps" => assign_once_str(&mut acc.max_steps, val, flag, cmd),
        "--ct" => assign_once_str(&mut acc.ct_raw, val, flag, cmd),
        other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
    }
}

struct CandidateJsonFields<'a> {
    npkg_blob_blake3: &'a Blake3Hex32,
    proof_blob_blake3: &'a Blake3Hex32,
    admission_tier: &'static str,
    proof_admitted: bool,
    step_bound: u64,
    stack_bytes: u64,
    code_bytes: u64,
    ct_level: u8,
    dep_cut_mask: u64,
}

fn resolved_candidate_json(fields: &CandidateJsonFields<'_>) -> Value {
    json!({
        "npkg_blob_blake3": fields.npkg_blob_blake3.to_hex(),
        "proof_blob_blake3": fields.proof_blob_blake3.to_hex(),
        "admission_tier": fields.admission_tier,
        "proof_admitted": fields.proof_admitted,
        "metrics": {
            "step_bound": fields.step_bound,
            "stack_bytes": fields.stack_bytes,
            "code_bytes": fields.code_bytes,
            "ct_level": fields.ct_level,
            "dep_cut_mask": fields.dep_cut_mask,
        },
    })
}

enum ResolvedSelection<'a> {
    Admitted(CandidateJsonFields<'a>),
    UnadmittedDiagnostic(CandidateJsonFields<'a>),
}

impl<'a> ResolvedSelection<'a> {
    const fn fields(&self) -> &CandidateJsonFields<'a> {
        match self {
            Self::Admitted(f) | Self::UnadmittedDiagnostic(f) => f,
        }
    }
}

fn select_resolved_candidate<'a>(
    report: &'a noble_store_core::ucm_propagate::ParetoResolutionReport,
    resolved_path: &str,
) -> Result<ResolvedSelection<'a>, UcmCliError> {
    if let Some(cand) = report.admitted_candidate() {
        return Ok(ResolvedSelection::Admitted(CandidateJsonFields {
            npkg_blob_blake3: cand.npkg_blob_blake3(),
            proof_blob_blake3: cand.proof_blob_blake3(),
            admission_tier: cand.admission_tier().as_str(),
            proof_admitted: cand.is_proof_admitted(),
            step_bound: cand.step_bound(),
            stack_bytes: cand.stack_bytes(),
            code_bytes: cand.code_bytes(),
            ct_level: cand.ct_level(),
            dep_cut_mask: cand.dep_cut_mask(),
        }));
    }
    if let Some(summary) = report.unadmitted_fallback() {
        return Ok(ResolvedSelection::UnadmittedDiagnostic(
            summary_to_candidate_fields(summary),
        ));
    }
    Err(UcmCliError::fail(
        E_UCM_PARETO_NO_CANDIDATE,
        format!(
            "no Pareto candidate found for term `{resolved_path}` (spec_id={}, isa={}, \
             frontier_size={}) under requested budgets",
            report.matched_spec_id().to_hex(),
            report.canonical_isa(),
            report.frontier_size()
        ),
    ))
}

fn summary_to_candidate_fields(summary: &ParetoCandidateSummary) -> CandidateJsonFields<'_> {
    CandidateJsonFields {
        npkg_blob_blake3: summary.npkg_blob_blake3(),
        proof_blob_blake3: summary.proof_blob_blake3(),
        admission_tier: summary.admission_tier().as_str(),
        proof_admitted: summary.is_proof_admitted(),
        step_bound: summary.step_bound(),
        stack_bytes: summary.stack_bytes(),
        code_bytes: summary.code_bytes(),
        ct_level: summary.ct_level(),
        dep_cut_mask: summary.dep_cut_mask(),
    }
}

/// CLI entrypoint for `noble ucm resolve`.
pub fn run_ucm_resolve_cli(args: &[String]) -> Result<(), UcmCliError> {
    let Some(inp) = parse_resolve_cli_args(args)? else {
        return Ok(());
    };

    let ucm_store = LocalOfflineStore::open_existing(inp.store_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let (_head, snap) = load_branch_snapshot(&ucm_store, &inp.store_dir, &inp.branch)?;
    let (resolved_path, binding, _aliases) = resolve_term_selector(&snap, &inp.selector)?;

    let (sharded, world_snap) = load_optional_world_root_ro(&inp.store_dir)?;
    let pareto_root = world_snap.as_ref().and_then(|w| w.pareto_egraph_root()).cloned();
    let report = resolve_ucm_term_pareto(&sharded, pareto_root.as_ref(), binding, &inp.budget)
        .map_err(map_propagate_store_err)?;
    let selection = select_resolved_candidate(&report, &resolved_path)?;
    let fields = selection.fields();
    let (cand_json, fallback_json) = match &selection {
        ResolvedSelection::Admitted(f) => (resolved_candidate_json(f), Value::Null),
        ResolvedSelection::UnadmittedDiagnostic(f) => (Value::Null, resolved_candidate_json(f)),
    };

    let json_val = json!({
        "schema": UCM_RESOLVE_SCHEMA_V1,
        "ok": true,
        "branch": inp.branch.as_str(),
        "path": resolved_path,
        "matched_spec_id": report.matched_spec_id().to_hex(),
        "isa": report.canonical_isa(),
        "frontier_size": report.frontier_size(),
        "candidates_checked": report.candidates_checked(),
        "proof_admitted_in_frontier": report.proof_admitted_in_frontier(),
        "structural_unadmitted_in_frontier": report.structural_unadmitted_in_frontier(),
        "admission_tier": fields.admission_tier,
        "proof_admitted": fields.proof_admitted,
        "candidate": cand_json,
        "unadmitted_fallback": fallback_json,
        "execution_admitted": report.execution_admitted(),
    });
    let rows = [
        ("branch", inp.branch.as_str().to_string()),
        ("path", resolved_path),
        ("matched_spec_id", report.matched_spec_id().to_hex()),
        ("isa", report.canonical_isa().to_string()),
        ("admission_tier", fields.admission_tier.to_string()),
        ("proof_admitted", fields.proof_admitted.to_string()),
        ("npkg_blob", fields.npkg_blob_blake3.to_hex()),
        ("step_bound", fields.step_bound.to_string()),
        ("stack_bytes", fields.stack_bytes.to_string()),
        ("frontier_size", report.frontier_size().to_string()),
    ];
    emit_ucm_report(inp.format, &json_val, "Noble UCM Resolve", &rows)
}

// ---------------------------------------------------------------------------
// 3. `noble ucm equiv-register`
// ---------------------------------------------------------------------------

struct EquivRegisterCliArgs {
    lhs_raw: String,
    rhs_raw: String,
    proof_blob: Blake3Hex32,
    dep_cut_mask: u64,
    store_dir: PathBuf,
    branch: BranchName,
    format: UcmOutputFormat,
}

struct EquivFlagAcc {
    lhs: Option<String>,
    rhs: Option<String>,
    proof_blob_raw: Option<String>,
    dep_cut_raw: Option<String>,
    store: Option<PathBuf>,
    branch: Option<String>,
}

fn finish_equiv_register_args(
    acc: EquivFlagAcc,
    format: UcmOutputFormat,
) -> Result<EquivRegisterCliArgs, UcmCliError> {
    let lhs_raw = acc.lhs.ok_or_else(|| {
        ucm_usage_err("missing required `--lhs <path|#hash|hex64>` for `noble ucm equiv-register`")
    })?;
    let rhs_raw = acc.rhs.ok_or_else(|| {
        ucm_usage_err("missing required `--rhs <path|#hash|hex64>` for `noble ucm equiv-register`")
    })?;
    let proof_hex = acc.proof_blob_raw.ok_or_else(|| {
        ucm_usage_err("missing required `--proof-blob <hex64>` for `noble ucm equiv-register`")
    })?;
    let store_dir = acc.store.ok_or_else(|| {
        ucm_usage_err("missing required `--store <dir>` for `noble ucm equiv-register`")
    })?;
    let proof_blob = parse_hex32_flag(&proof_hex, "--proof-blob")?;
    let dep_cut_mask = match acc.dep_cut_raw.as_deref() {
        Some(raw) => raw
            .parse::<u64>()
            .map_err(|e| ucm_usage_err(format!("invalid --dep-cut-mask `{raw}`: {e}")))?,
        None => 0u64,
    };
    Ok(EquivRegisterCliArgs {
        lhs_raw,
        rhs_raw,
        proof_blob,
        dep_cut_mask,
        store_dir,
        branch: parse_branch_opt(acc.branch.as_deref())?,
        format,
    })
}

fn parse_equiv_register_cli_args(
    args: &[String],
) -> Result<Option<EquivRegisterCliArgs>, UcmCliError> {
    let cmd = "noble ucm equiv-register";
    let mut acc = EquivFlagAcc {
        lhs: None,
        rhs: None,
        proof_blob_raw: None,
        dep_cut_raw: None,
        store: None,
        branch: None,
    };
    let mut format = UcmOutputFormat::Text;

    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-h" | "--help" => {
                println!("{UCM_CLI_USAGE}");
                return Ok(None);
            }
            "--json" => {
                format = UcmOutputFormat::Json;
                i = i.saturating_add(1);
            }
            "--lhs" | "--rhs" | "--proof-blob" | "--dep-cut-mask" | "--store" | "--branch" => {
                let val = args
                    .get(i.saturating_add(1))
                    .ok_or_else(|| ucm_usage_err(format!("{arg} requires a value for `{cmd}`")))?;
                if val.starts_with("--") {
                    return Err(ucm_usage_err(format!(
                        "{arg} requires a value before `{val}` for `{cmd}`"
                    )));
                }
                assign_equiv_flag(arg, val, cmd, &mut acc)?;
                i = i.saturating_add(2);
            }
            other => {
                let Some((flag, val)) = other.split_once('=') else {
                    return Err(ucm_usage_err(format!("unexpected argument `{other}` for `{cmd}`")));
                };
                assign_equiv_flag(flag, val, cmd, &mut acc)?;
                i = i.saturating_add(1);
            }
        }
    }
    Ok(Some(finish_equiv_register_args(acc, format)?))
}

fn assign_equiv_flag(
    flag: &str,
    val: &str,
    cmd: &str,
    acc: &mut EquivFlagAcc,
) -> Result<(), UcmCliError> {
    match flag {
        "--lhs" => assign_once_str(&mut acc.lhs, val, flag, cmd),
        "--rhs" => assign_once_str(&mut acc.rhs, val, flag, cmd),
        "--proof-blob" => assign_once_str(&mut acc.proof_blob_raw, val, flag, cmd),
        "--dep-cut-mask" => assign_once_str(&mut acc.dep_cut_raw, val, flag, cmd),
        "--store" => assign_once_path(&mut acc.store, val, flag, cmd),
        "--branch" => assign_once_str(&mut acc.branch, val, flag, cmd),
        other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
    }
}

fn resolve_equiv_endpoint(
    raw: &str,
    snap_opt: Option<&NamespaceSnapshot>,
) -> Result<Blake3Hex32, UcmCliError> {
    if let Some(snap) = snap_opt {
        if let Some(binding) = snap.terms.get(raw) {
            return Ok(binding.dag_root.clone());
        }
        if raw.starts_with('#') {
            let (_path, binding, _aliases) = resolve_term_selector(snap, raw)?;
            return Ok(binding.dag_root.clone());
        }
    }
    if let Ok(digest) = Blake3Hex32::parse_hex(raw) {
        return Ok(digest);
    }
    let Some(snap) = snap_opt else {
        return Err(ucm_usage_err(format!(
            "endpoint `{raw}` is not a 64-char hex digest and branch is not initialized"
        )));
    };
    let (_path, binding, _aliases) = resolve_term_selector(snap, raw)?;
    Ok(binding.dag_root.clone())
}

fn resolve_equiv_endpoints(
    inp: &EquivRegisterCliArgs,
) -> Result<(Blake3Hex32, Blake3Hex32), UcmCliError> {
    if let (Ok(lhs), Ok(rhs)) = (
        Blake3Hex32::parse_hex(&inp.lhs_raw),
        Blake3Hex32::parse_hex(&inp.rhs_raw),
    ) {
        return Ok((lhs, rhs));
    }
    let branch_snap = match open_existing_store_if_present(&inp.store_dir)? {
        Some(ro_store) => match load_branch_snapshot(&ro_store, &inp.store_dir, &inp.branch) {
            Ok((_head, snap)) => Some(snap),
            Err(err) if err.code == E_NUCM_BRANCH_NOT_FOUND => None,
            Err(err) => return Err(err),
        },
        None => None,
    };
    let lhs_digest = resolve_equiv_endpoint(&inp.lhs_raw, branch_snap.as_ref())?;
    let rhs_digest = resolve_equiv_endpoint(&inp.rhs_raw, branch_snap.as_ref())?;
    Ok((lhs_digest, rhs_digest))
}

fn commit_equiv_world_root(
    sharded: &mut ShardedDiskBlobStore,
    world_ref: &AtomicWorldRootRef,
    existing_world: Option<&WorldRootSnapshot>,
    new_equiv_root: &Blake3Hex32,
) -> Result<WorldRootSnapshot, UcmCliError> {
    let parent_world_root = existing_world.map(|w| w.world_root_blake3().clone());
    let commit_input = match existing_world {
        Some(parent) => WorldRootCommitInput::next_from(
            parent,
            parent.spec_subgraph_root().cloned(),
            parent.pareto_egraph_root().cloned(),
            Some(new_equiv_root.clone()),
            parent.vein_promotions_blob().cloned(),
        )
        .map_err(map_propagate_store_err)?,
        None => WorldRootCommitInput::genesis(None, None, Some(new_equiv_root.clone()), None),
    };
    let committed = commit_world_root(sharded, commit_input).map_err(map_propagate_store_err)?;
    world_ref
        .compare_and_swap(parent_world_root.as_ref(), &committed)
        .map_err(|e| {
            let msg = e.to_string();
            if msg.contains(E_WORLD_ROOT_CAS_MISMATCH) {
                UcmCliError::fail(E_WORLD_ROOT_CAS_MISMATCH, msg)
            } else {
                UcmCliError::fail(E_NUCM_IO, msg)
            }
        })?;
    Ok(committed)
}

fn emit_equiv_register_report(
    format: UcmOutputFormat,
    receipt: &noble_store_core::merkle_world::EquivEdgeReceipt,
    committed: &WorldRootSnapshot,
    no_op: bool,
) -> Result<(), UcmCliError> {
    let new_pareto_hex = committed.pareto_egraph_root().map(Blake3Hex32::to_hex);
    let json_val = json!({
        "schema": UCM_EQUIV_REGISTER_SCHEMA_V1,
        "ok": true,
        "no_op": no_op,
        "lhs_digest": receipt.lhs_spec().to_hex(),
        "rhs_digest": receipt.rhs_spec().to_hex(),
        "proof_blob": receipt.proof_blob().to_hex(),
        "dep_cut_mask": receipt.dep_cut_mask(),
        "edge_key": receipt.edge_key().to_hex(),
        "edge_blob_blake3": receipt.edge_blob_blake3().to_hex(),
        "new_equiv_root": receipt.new_equiv_root().to_hex(),
        "new_pareto_root": new_pareto_hex,
        "new_world_root": committed.world_root_blake3().to_hex(),
        "world_generation": committed.generation(),
        "equiv_edge_status": "unverified_cas_blob_ref",
        "execution_admitted": false,
    });
    let rows = [
        ("no_op", no_op.to_string()),
        ("lhs_digest", receipt.lhs_spec().to_hex()),
        ("rhs_digest", receipt.rhs_spec().to_hex()),
        ("proof_blob", receipt.proof_blob().to_hex()),
        ("new_equiv_root", receipt.new_equiv_root().to_hex()),
        ("new_world_root", committed.world_root_blake3().to_hex()),
        ("world_generation", committed.generation().to_string()),
    ];
    emit_ucm_report(format, &json_val, "Noble UCM Equiv Register", &rows)
}

/// CLI entrypoint for `noble ucm equiv-register`.
pub fn run_ucm_equiv_register_cli(args: &[String]) -> Result<(), UcmCliError> {
    let Some(inp) = parse_equiv_register_cli_args(args)? else {
        return Ok(());
    };

    let (lhs_digest, rhs_digest) = resolve_equiv_endpoints(&inp)?;

    let world_ref = AtomicWorldRootRef::open(inp.store_dir.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, e.to_string()))?;
    let mut sharded = ShardedDiskBlobStore::open(inp.store_dir.join("blobs"))
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let existing_world = match world_ref
        .read_current()
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, e.to_string()))?
    {
        Some(root_digest) => {
            Some(load_world_root(&sharded, &root_digest).map_err(map_propagate_store_err)?)
        }
        None => None,
    };
    let existing_equiv_root = existing_world
        .as_ref()
        .and_then(|w| w.equiv_edges_root())
        .cloned();

    let receipt = register_ucm_equiv_edge(
        &mut sharded,
        existing_equiv_root.as_ref(),
        &lhs_digest,
        &rhs_digest,
        &inp.proof_blob,
        inp.dep_cut_mask,
    )
    .map_err(map_propagate_store_err)?;

    let (committed, no_op) = if existing_equiv_root.as_ref() == Some(receipt.new_equiv_root()) {
        match existing_world {
            Some(world) => (world, true),
            None => (
                commit_equiv_world_root(
                    &mut sharded,
                    &world_ref,
                    None,
                    receipt.new_equiv_root(),
                )?,
                false,
            ),
        }
    } else {
        (
            commit_equiv_world_root(
                &mut sharded,
                &world_ref,
                existing_world.as_ref(),
                receipt.new_equiv_root(),
            )?,
            false,
        )
    };
    emit_equiv_register_report(inp.format, &receipt, &committed, no_op)
}
