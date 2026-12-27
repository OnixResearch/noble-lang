#![forbid(unsafe_code)]
//! First-class Unison-style `noble dag` CLI backed by `noble_verify_ext::flat_ssa_dag::FlatDagArena` (`NFD1`)
//! and `noble_store_core::flat_dag_store` (`LocalOfflineStore` CAS persistence).
//!
//! Strictly outside Noble's Trusted Computing Base (`#![forbid(unsafe_code)]`,
//! ZERO `#[allow(...)]`, ZERO `#[cfg(test)]`, ZERO `..` struct wildcards).
//!
//! Note: `NFD1` is strictly an IR/store DAG encoding, NOT an executable container format
//! (executable containers remain `.npkg` v3 only; `execution_admitted` is always `false`).

use std::fs;
use std::path::{Path, PathBuf};

use noble_ssa_ast::{builtins::BuiltinCalleeResolver, parser::parse_store_world_ssa_with_resolver};
use noble_store_core::core::Blake3Hex32;
use noble_store_core::flat_dag_store::{
    get_flat_dag, put_flat_dag, E_FLAT_DAG_BLOB_NOT_FOUND, E_FLAT_DAG_ROOT_MISMATCH,
};
use noble_store_core::fs_slot::{read_regular_file_nofollow, ReadRegularFileError};
use noble_store_core::local_disk::{write_file_atomic_nofollow, LocalOfflineStore};
use noble_store_core::storage_port::StoreError;
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_ext::flat_ssa_dag::{
    count_canon_pred_tree_nodes, count_store_world_stmt_tree_nodes, DagDigest, FlatDagArena,
    FlatDagError, FlatDagNode, E_FLAT_DAG_DIGEST_MISMATCH, E_FLAT_DAG_EMPTY, FLAT_DAG_WIRE_MAGIC,
    MAX_FLAT_DAG_BYTES,
};
use serde_json::{json, Value};

use crate::nfd1_view::{
    render_nfd1_view, DagViewStyle, DEFAULT_NFD1_VIEW_FN_NAME, E_NFD1_VIEW_INVALID_FN_NAME,
    E_NFD1_VIEW_INVALID_PROG, E_NFD1_VIEW_INVALID_STYLE, E_NFD1_VIEW_PROJECTION_FAILED,
    E_NFD1_VIEW_UNSUPPORTED_ROOT,
};
use crate::workflow_cli::WorkflowError;

/// Error type returned by `noble dag` operations (shared fail-closed CLI error shape).
pub type DagCliError = WorkflowError;

/// Frozen JSON schema identifier for `noble dag encode --json`.
pub const DAG_ENCODE_SCHEMA_V1: &str = "noble.dag-encode.v1";

/// Frozen JSON schema identifier for `noble dag inspect --json`.
pub const DAG_INSPECT_SCHEMA_V1: &str = "noble.dag-inspect.v1";

/// Frozen JSON schema identifier for `noble dag diff --json`.
pub const DAG_DIFF_SCHEMA_V1: &str = "noble.dag-diff.v1";

/// Frozen JSON schema identifier for `noble dag store-put --json`.
pub const DAG_STORE_PUT_SCHEMA_V1: &str = "noble.dag-store-put.v1";

/// Frozen JSON schema identifier for `noble dag store-get --json`.
pub const DAG_STORE_GET_SCHEMA_V1: &str = "noble.dag-store-get.v1";

/// Frozen JSON schema identifier for `noble dag view --json`.
pub const DAG_VIEW_SCHEMA_V1: &str = "noble.dag-view.v1";

/// Machine-checkable error code: invalid CLI usage or arguments for `noble dag`.
pub const E_NDAG_USAGE: &str = "E_NDAG_USAGE";

/// Machine-checkable error code: filesystem, symlink, or bounded-read I/O error.
pub const E_NDAG_IO: &str = "E_NDAG_IO";

/// Machine-checkable error code: invalid UTF-8 or `.nssa` parse error.
pub const E_NDAG_INVALID_NSSA: &str = "E_NDAG_INVALID_NSSA";

/// Machine-checkable error code: `noble dag diff --fail-on-diff` detected non-equivalent DAGs.
pub const E_NDAG_DIFF_MISMATCH: &str = "E_NDAG_DIFF_MISMATCH";

/// Machine-checkable error code: JSON serialization failure.
pub const E_NDAG_JSON_ENCODE: &str = "E_NDAG_JSON_ENCODE";

/// Machine-checkable error code: CAS store read/write or integrity failure.
pub const E_NDAG_STORE: &str = "E_NDAG_STORE";

/// Usage text for `noble dag`.
pub const DAG_CLI_USAGE: &str = "\
usage: noble dag <encode|inspect|diff|store-put|store-get|view> [args...]
  noble dag encode <input.nssa> --out <out.nfd1> [--json]
      Parse canonical .nssa, lower to a hash-consed FlatDagArena, and write canonical NFD1 bytes.
  noble dag inspect <input.nfd1> [--json]
      Decode and cryptographically verify an NFD1 binary SSA DAG fail-closed and inspect its root.
  noble dag diff <a.nssa|a.nfd1> <b.nssa|b.nfd1> [--fail-on-diff] [--json]
      Compare two .nssa or .nfd1 inputs for structural alpha-equivalence and wire identity.
      Exits 0 with verdict by default, or non-zero (E_NDAG_DIFF_MISMATCH) with --fail-on-diff.
  noble dag store-put <in.nssa|in.nfd1> --store <dir> [--json]
      Lower/verify an .nssa or .nfd1 DAG and persist canonical NFD1 bytes into a LocalOfflineStore.
  noble dag store-get --store <dir> --blob <blake3_hex> --root <root_digest_hex> [--out <out.nfd1>] [--json]
      Fetch and verify a stored NFD1 DAG from a LocalOfflineStore, asserting exact root digest.
  noble dag view <in.nfd1> [--style nssa|rust|c|nssa-annotated] [--fn-name <name>] [--json]
      Project a verified NFD1 DAG into canonical .nssa or a read-only Rust/C/annotated view.";

const NFD1_PREFIX: &[u8; 4] = b"NFD1";

fn dag_usage_err(message: impl Into<String>) -> DagCliError {
    DagCliError {
        code: E_NDAG_USAGE,
        message: message.into(),
        exit_code: 2,
    }
}

fn dag_flat_err(err: FlatDagError) -> DagCliError {
    DagCliError {
        code: err.code,
        message: err.message,
        exit_code: 1,
    }
}

fn dag_store_err(err: StoreError) -> DagCliError {
    match err {
        StoreError::BlobDigestMismatch { expected, actual } => DagCliError::fail(
            E_FLAT_DAG_DIGEST_MISMATCH,
            format!(
                "blob BLAKE3 digest mismatch: expected={}, actual={}",
                expected.to_hex(),
                actual.to_hex()
            ),
        ),
        StoreError::Storage(msg) => {
            let code = if msg.starts_with(E_FLAT_DAG_BLOB_NOT_FOUND) {
                E_FLAT_DAG_BLOB_NOT_FOUND
            } else if msg.starts_with(E_FLAT_DAG_ROOT_MISMATCH) {
                E_FLAT_DAG_ROOT_MISMATCH
            } else {
                E_NDAG_STORE
            };
            DagCliError::fail(code, msg)
        }
        other => DagCliError::fail(E_NDAG_STORE, other.to_string()),
    }
}

fn dag_view_err(msg: String) -> DagCliError {
    if msg.starts_with(E_NFD1_VIEW_INVALID_STYLE) {
        DagCliError {
            code: E_NFD1_VIEW_INVALID_STYLE,
            message: msg,
            exit_code: 2,
        }
    } else if msg.starts_with(E_NFD1_VIEW_INVALID_FN_NAME) {
        DagCliError {
            code: E_NFD1_VIEW_INVALID_FN_NAME,
            message: msg,
            exit_code: 2,
        }
    } else if msg.starts_with(E_NFD1_VIEW_UNSUPPORTED_ROOT) {
        DagCliError::fail(E_NFD1_VIEW_UNSUPPORTED_ROOT, msg)
    } else if msg.starts_with(E_NFD1_VIEW_PROJECTION_FAILED) {
        DagCliError::fail(E_NFD1_VIEW_PROJECTION_FAILED, msg)
    } else {
        DagCliError::fail(E_NFD1_VIEW_INVALID_PROG, msg)
    }
}

/// Closed output format selector for `noble dag`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagOutputFormat {
    Text,
    Json,
}

/// Closed input representation kind detected by `noble dag`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagInputKind {
    Nssa,
    Nfd1,
}

impl DagInputKind {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Nssa => "nssa",
            Self::Nfd1 => "nfd1",
        }
    }
}

/// Closed root classification for a verified [`FlatDagArena`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DagRootDetail {
    StoreWorldProg {
        canonical_ssa_blake3: String,
        arity: usize,
        num_slots: usize,
        frame_bytes: usize,
        ret_slot: usize,
        tree_node_count: usize,
        callees_count: usize,
        sw_callees_count: usize,
        sw_imports_count: usize,
    },
    RefinedType {
        refine_type_id: String,
        base_prim: String,
        tree_node_count: usize,
    },
    StandaloneNode {
        node_variant: &'static str,
    },
}

impl DagRootDetail {
    #[must_use]
    pub const fn kind_str(&self) -> &'static str {
        match self {
            Self::StoreWorldProg {
                canonical_ssa_blake3: _,
                arity: _,
                num_slots: _,
                frame_bytes: _,
                ret_slot: _,
                tree_node_count: _,
                callees_count: _,
                sw_callees_count: _,
                sw_imports_count: _,
            } => "StoreWorldProgRoot",
            Self::RefinedType {
                refine_type_id: _,
                base_prim: _,
                tree_node_count: _,
            } => "RefinedTypeRoot",
            Self::StandaloneNode { node_variant: _ } => "StandaloneNode",
        }
    }

    /// Return `(canonical_ssa_blake3, refine_type_id)` for this classified root.
    #[must_use]
    pub fn identity_pair(&self) -> (Option<&str>, Option<&str>) {
        match self {
            Self::StoreWorldProg {
                canonical_ssa_blake3,
                arity: _,
                num_slots: _,
                frame_bytes: _,
                ret_slot: _,
                tree_node_count: _,
                callees_count: _,
                sw_callees_count: _,
                sw_imports_count: _,
            } => (Some(canonical_ssa_blake3.as_str()), None),
            Self::RefinedType {
                refine_type_id,
                base_prim: _,
                tree_node_count: _,
            } => (None, Some(refine_type_id.as_str())),
            Self::StandaloneNode { node_variant: _ } => (None, None),
        }
    }
}

/// Report emitted by `noble dag encode`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagEncodeReport {
    pub input_path: String,
    pub out_path: String,
    pub root_digest: String,
    pub wire_blake3: String,
    pub wire_bytes: usize,
    pub node_count: usize,
    pub tree_node_count: usize,
    pub ssa_blake3: String,
}

impl DagEncodeReport {
    #[must_use]
    pub fn to_json_value(&self) -> Value {
        let Self {
            input_path,
            out_path,
            root_digest,
            wire_blake3,
            wire_bytes,
            node_count,
            tree_node_count,
            ssa_blake3,
        } = self;
        json!({
            "schema": DAG_ENCODE_SCHEMA_V1,
            "ok": true,
            "format": "NFD1",
            "execution_admitted": false,
            "input_path": input_path,
            "out_path": out_path,
            "root_digest": root_digest,
            "wire_blake3": wire_blake3,
            "wire_bytes": wire_bytes,
            "node_count": node_count,
            "tree_node_count": tree_node_count,
            "ssa_blake3": ssa_blake3,
        })
    }
}

/// Report emitted by `noble dag inspect`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagInspectReport {
    pub input_path: String,
    pub root_index: u32,
    pub root_digest: String,
    pub wire_blake3: String,
    pub wire_bytes: usize,
    pub node_count: usize,
    pub root_detail: DagRootDetail,
}

impl DagInspectReport {
    #[must_use]
    pub fn to_json_value(&self) -> Value {
        let Self {
            input_path,
            root_index,
            root_digest,
            wire_blake3,
            wire_bytes,
            node_count,
            root_detail,
        } = self;
        let mut obj = json!({
            "schema": DAG_INSPECT_SCHEMA_V1,
            "ok": true,
            "format": "NFD1",
            "execution_admitted": false,
            "input_path": input_path,
            "root_kind": root_detail.kind_str(),
            "root_index": root_index,
            "root_digest": root_digest,
            "wire_blake3": wire_blake3,
            "wire_bytes": wire_bytes,
            "node_count": node_count,
        });
        insert_root_detail_json(&mut obj, root_detail);
        obj
    }
}

/// Summary of one side of `noble dag diff`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagSideSummary {
    pub path: String,
    pub input_kind: DagInputKind,
    pub root_kind: &'static str,
    pub root_digest: String,
    pub wire_blake3: String,
    pub wire_bytes: usize,
    pub node_count: usize,
    pub canonical_ssa_blake3: Option<String>,
    pub refine_type_id: Option<String>,
}

/// Report emitted by `noble dag diff`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagDiffReport {
    pub alpha_equivalent: bool,
    pub wire_identical: bool,
    pub node_count_delta: i64,
    pub side_a: DagSideSummary,
    pub side_b: DagSideSummary,
}

impl DagDiffReport {
    #[must_use]
    pub fn to_json_value(&self) -> Value {
        let Self {
            alpha_equivalent,
            wire_identical,
            node_count_delta,
            side_a,
            side_b,
        } = self;
        let DagSideSummary {
            path: path_a,
            input_kind: input_kind_a,
            root_kind: root_kind_a,
            root_digest: root_digest_a,
            wire_blake3: wire_blake3_a,
            wire_bytes: wire_bytes_a,
            node_count: node_count_a,
            canonical_ssa_blake3: canonical_ssa_blake3_a,
            refine_type_id: refine_type_id_a,
        } = side_a;
        let DagSideSummary {
            path: path_b,
            input_kind: input_kind_b,
            root_kind: root_kind_b,
            root_digest: root_digest_b,
            wire_blake3: wire_blake3_b,
            wire_bytes: wire_bytes_b,
            node_count: node_count_b,
            canonical_ssa_blake3: canonical_ssa_blake3_b,
            refine_type_id: refine_type_id_b,
        } = side_b;
        let mut val = json!({
            "schema": DAG_DIFF_SCHEMA_V1,
            "ok": true,
            "format": "NFD1",
            "execution_admitted": false,
            "alpha_equivalent": alpha_equivalent,
            "wire_identical": wire_identical,
            "node_count_delta": node_count_delta,
            "input_a": path_a,
            "input_kind_a": input_kind_a.as_str(),
            "root_kind_a": root_kind_a,
            "root_digest_a": root_digest_a,
            "wire_blake3_a": wire_blake3_a,
            "wire_bytes_a": wire_bytes_a,
            "node_count_a": node_count_a,
            "canonical_ssa_blake3_a": canonical_ssa_blake3_a,
            "refine_type_id_a": refine_type_id_a,
            "input_b": path_b,
            "input_kind_b": input_kind_b.as_str(),
            "root_kind_b": root_kind_b,
            "root_digest_b": root_digest_b,
            "wire_blake3_b": wire_blake3_b,
            "wire_bytes_b": wire_bytes_b,
            "node_count_b": node_count_b,
            "canonical_ssa_blake3_b": canonical_ssa_blake3_b,
            "refine_type_id_b": refine_type_id_b,
        });
        let _ = &mut val;
        val
    }

    #[must_use]
    pub fn to_json_value_with_ok(&self, ok: bool) -> Value {
        let mut val = self.to_json_value();
        if let Some(obj) = val.as_object_mut() {
            obj.insert("ok".to_string(), Value::Bool(ok));
            if !ok {
                obj.insert(
                    "error_code".to_string(),
                    Value::String(E_NDAG_DIFF_MISMATCH.to_string()),
                );
            }
        }
        val
    }
}

/// Report emitted by `noble dag store-put`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagStorePutReport {
    pub input_path: String,
    pub input_kind: DagInputKind,
    pub store_dir: String,
    pub root_digest: String,
    pub wire_blob_blake3: String,
    pub wire_bytes: usize,
    pub node_count: usize,
    pub root_detail: DagRootDetail,
}

impl DagStorePutReport {
    #[must_use]
    pub fn to_json_value(&self) -> Value {
        let Self {
            input_path,
            input_kind,
            store_dir,
            root_digest,
            wire_blob_blake3,
            wire_bytes,
            node_count,
            root_detail,
        } = self;
        let mut obj = json!({
            "schema": DAG_STORE_PUT_SCHEMA_V1,
            "ok": true,
            "format": "NFD1",
            "execution_admitted": false,
            "input_path": input_path,
            "input_kind": input_kind.as_str(),
            "store_dir": store_dir,
            "root_kind": root_detail.kind_str(),
            "root_digest": root_digest,
            "wire_blob_blake3": wire_blob_blake3,
            "wire_bytes": wire_bytes,
            "node_count": node_count,
        });
        insert_root_detail_json(&mut obj, root_detail);
        obj
    }
}

/// Report emitted by `noble dag store-get`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagStoreGetReport {
    pub store_dir: String,
    pub out_path: Option<String>,
    pub root_index: u32,
    pub root_digest: String,
    pub wire_blob_blake3: String,
    pub wire_bytes: usize,
    pub node_count: usize,
    pub root_detail: DagRootDetail,
}

impl DagStoreGetReport {
    #[must_use]
    pub fn to_json_value(&self) -> Value {
        let Self {
            store_dir,
            out_path,
            root_index,
            root_digest,
            wire_blob_blake3,
            wire_bytes,
            node_count,
            root_detail,
        } = self;
        let mut obj = json!({
            "schema": DAG_STORE_GET_SCHEMA_V1,
            "ok": true,
            "format": "NFD1",
            "execution_admitted": false,
            "store_dir": store_dir,
            "out_path": out_path,
            "root_kind": root_detail.kind_str(),
            "root_index": root_index,
            "root_digest": root_digest,
            "wire_blob_blake3": wire_blob_blake3,
            "wire_bytes": wire_bytes,
            "node_count": node_count,
        });
        insert_root_detail_json(&mut obj, root_detail);
        obj
    }
}

/// Report emitted by `noble dag view`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagViewReport {
    pub input_path: String,
    pub style: DagViewStyle,
    pub fn_name: String,
    pub root_index: u32,
    pub root_digest: String,
    pub wire_blake3: String,
    pub wire_bytes: usize,
    pub node_count: usize,
    pub root_detail: DagRootDetail,
    pub rendered: String,
}

impl DagViewReport {
    #[must_use]
    pub fn to_json_value(&self) -> Value {
        let Self {
            input_path,
            style,
            fn_name,
            root_index,
            root_digest,
            wire_blake3,
            wire_bytes,
            node_count,
            root_detail,
            rendered,
        } = self;
        let mut obj = json!({
            "schema": DAG_VIEW_SCHEMA_V1,
            "ok": true,
            "format": "NFD1",
            "execution_admitted": false,
            "non_authoritative_view_only": style.is_non_authoritative_projection(),
            "input_path": input_path,
            "style": style.as_str(),
            "fn_name": fn_name,
            "root_kind": root_detail.kind_str(),
            "root_index": root_index,
            "root_digest": root_digest,
            "wire_blake3": wire_blake3,
            "wire_bytes": wire_bytes,
            "node_count": node_count,
            "rendered": rendered,
        });
        insert_root_detail_json(&mut obj, root_detail);
        obj
    }
}

/// Encode a canonical `.nssa` file into an `NFD1` binary SSA DAG file on disk.
pub fn encode_nssa_file_to_nfd1(
    input_path: &Path,
    out_path: &Path,
) -> Result<DagEncodeReport, DagCliError> {
    let raw = read_bounded_dag_file(input_path, ".nssa input")?;
    let source = String::from_utf8(raw).map_err(|e| {
        DagCliError::fail(
            E_NDAG_INVALID_NSSA,
            format!("`{}` is not valid UTF-8: {e}", input_path.display()),
        )
    })?;
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa_with_resolver(&source, &resolver).map_err(|e| {
        DagCliError::fail(
            E_NDAG_INVALID_NSSA,
            format!(
                "failed to parse `{}` as StoreWorld .nssa: {e}",
                input_path.display()
            ),
        )
    })?;
    let arena = FlatDagArena::from_store_world_prog(&prog).map_err(dag_flat_err)?;
    let wire = arena.encode_nfd1().map_err(dag_flat_err)?;
    let wire_blake3 = encode_hex(blake3::hash(&wire).as_bytes());
    let tree_node_count = count_store_world_stmt_tree_nodes(prog.body());

    write_nfd1_atomic(out_path, &wire)?;

    Ok(DagEncodeReport {
        input_path: input_path.display().to_string(),
        out_path: out_path.display().to_string(),
        root_digest: arena.root_digest().to_hex().as_str().to_string(),
        wire_blake3,
        wire_bytes: wire.len(),
        node_count: arena.node_count(),
        tree_node_count,
        ssa_blake3: prog.ssa_blake3().to_string(),
    })
}

/// Cryptographically verify and inspect raw `NFD1` bytes fail-closed.
pub fn inspect_nfd1_bytes(
    bytes: &[u8],
    input_label: &str,
) -> Result<DagInspectReport, DagCliError> {
    let arena = FlatDagArena::decode_nfd1(bytes).map_err(dag_flat_err)?;
    let root_detail = classify_arena_root(&arena)?;
    let wire_blake3 = encode_hex(blake3::hash(bytes).as_bytes());

    Ok(DagInspectReport {
        input_path: input_label.to_string(),
        root_index: arena.root().index(),
        root_digest: arena.root_digest().to_hex().as_str().to_string(),
        wire_blake3,
        wire_bytes: bytes.len(),
        node_count: arena.node_count(),
        root_detail,
    })
}

/// Read, cryptographically verify, and inspect an `.nfd1` file fail-closed.
pub fn inspect_nfd1_file(input_path: &Path) -> Result<DagInspectReport, DagCliError> {
    let bytes = read_bounded_dag_file(input_path, ".nfd1 input")?;
    inspect_nfd1_bytes(&bytes, &input_path.display().to_string())
}

/// Compare two `.nssa` or `.nfd1` inputs for alpha-equivalence and wire identity.
pub fn diff_dag_files(path_a: &Path, path_b: &Path) -> Result<DagDiffReport, DagCliError> {
    let loaded_a = load_dag_input(path_a)?;
    let loaded_b = load_dag_input(path_b)?;
    let side_a = loaded_a.into_side_summary(path_a);
    let side_b = loaded_b.into_side_summary(path_b);
    let root_equal = side_a.root_digest == side_b.root_digest;
    let wire_identical = side_a.wire_blake3 == side_b.wire_blake3;
    let alpha_equivalent = root_equal && wire_identical;
    let count_a = i64::try_from(side_a.node_count).unwrap_or(i64::MAX);
    let count_b = i64::try_from(side_b.node_count).unwrap_or(i64::MAX);
    let node_count_delta = count_b.saturating_sub(count_a);

    Ok(DagDiffReport {
        alpha_equivalent,
        wire_identical,
        node_count_delta,
        side_a,
        side_b,
    })
}

/// Persist an `.nssa` or `.nfd1` DAG into a `LocalOfflineStore` via `put_flat_dag`.
pub fn store_put_dag_file(
    input_path: &Path,
    store_dir: &Path,
) -> Result<DagStorePutReport, DagCliError> {
    let loaded = load_dag_input(input_path)?;
    let mut store = LocalOfflineStore::open(store_dir.to_path_buf())
        .map_err(|e| DagCliError::fail(E_NDAG_STORE, e.to_string()))?;
    let receipt = put_flat_dag(&mut store, &loaded.arena).map_err(dag_store_err)?;

    Ok(DagStorePutReport {
        input_path: input_path.display().to_string(),
        input_kind: loaded.input_kind,
        store_dir: store_dir.display().to_string(),
        root_digest: receipt.root_digest().to_hex().as_str().to_string(),
        wire_blob_blake3: receipt.wire_blob_blake3().to_hex(),
        wire_bytes: receipt.wire_len(),
        node_count: receipt.node_count(),
        root_detail: loaded.root_detail,
    })
}

/// Fetch and verify an `NFD1` DAG from a `LocalOfflineStore` via `get_flat_dag`, enforcing exact
/// `expected_root_hex` parity fail-closed and optionally exporting canonical wire bytes to `out_path`.
pub fn store_get_dag_entry(
    store_dir: &Path,
    blob_hex: &str,
    expected_root_hex: &str,
    out_path: Option<&Path>,
) -> Result<DagStoreGetReport, DagCliError> {
    let blob_id = Blake3Hex32::parse_hex(blob_hex)
        .map_err(|e| dag_usage_err(format!("invalid --blob hex `{blob_hex}`: {e}")))?;
    let expected_root = DagDigest::parse_hex(expected_root_hex)
        .map_err(|e| dag_usage_err(format!("invalid --root hex `{expected_root_hex}`: {e}")))?;
    let store = LocalOfflineStore::open_existing(store_dir.to_path_buf())
        .map_err(|e| DagCliError::fail(E_NDAG_STORE, e.to_string()))?;

    let verified = get_flat_dag(&store, &blob_id, expected_root).map_err(dag_store_err)?;
    let root_detail = classify_arena_root(&verified)?;
    let wire = verified.encode_nfd1().map_err(dag_flat_err)?;
    let wire_blob_blake3 = Blake3Hex32::of_bytes(&wire);
    if wire_blob_blake3 != blob_id {
        return Err(DagCliError::fail(
            E_FLAT_DAG_DIGEST_MISMATCH,
            format!(
                "canonical re-encoded NFD1 digest {} != stored blob {}",
                wire_blob_blake3.to_hex(),
                blob_id.to_hex()
            ),
        ));
    }
    if let Some(dest) = out_path {
        write_nfd1_atomic(dest, &wire)?;
    }

    Ok(DagStoreGetReport {
        store_dir: store_dir.display().to_string(),
        out_path: out_path.map(|p| p.display().to_string()),
        root_index: verified.root().index(),
        root_digest: verified.root_digest().to_hex().as_str().to_string(),
        wire_blob_blake3: wire_blob_blake3.to_hex(),
        wire_bytes: wire.len(),
        node_count: verified.node_count(),
        root_detail,
    })
}

/// Cryptographically verify raw `NFD1` bytes fail-closed and render a store-native view.
pub fn view_nfd1_bytes(
    bytes: &[u8],
    input_label: &str,
    style: DagViewStyle,
    fn_name: &str,
) -> Result<DagViewReport, DagCliError> {
    let arena = FlatDagArena::decode_nfd1(bytes).map_err(dag_flat_err)?;
    let root_detail = classify_arena_root(&arena)?;
    let rendered = render_nfd1_view(&arena, style, fn_name).map_err(dag_view_err)?;
    let wire_blake3 = encode_hex(blake3::hash(bytes).as_bytes());

    Ok(DagViewReport {
        input_path: input_label.to_string(),
        style,
        fn_name: fn_name.to_string(),
        root_index: arena.root().index(),
        root_digest: arena.root_digest().to_hex().as_str().to_string(),
        wire_blake3,
        wire_bytes: bytes.len(),
        node_count: arena.node_count(),
        root_detail,
        rendered,
    })
}

/// Read (bounded `<= MAX_FLAT_DAG_BYTES`, `O_NOFOLLOW`), verify, and render an `.nfd1` file.
pub fn view_nfd1_file(
    input_path: &Path,
    style: DagViewStyle,
    fn_name: &str,
) -> Result<DagViewReport, DagCliError> {
    let bytes = read_bounded_dag_file(input_path, ".nfd1 input")?;
    view_nfd1_bytes(&bytes, &input_path.display().to_string(), style, fn_name)
}

/// CLI entrypoint for `noble dag <encode|inspect|diff|store-put|store-get|view> [args...]`.
pub fn run_dag_cli(args: &[String]) -> Result<(), DagCliError> {
    let Some(sub) = args.first().map(String::as_str) else {
        eprintln!("{DAG_CLI_USAGE}");
        return Err(dag_usage_err("missing subcommand for `noble dag`"));
    };
    let rest = &args[1..];
    match sub {
        "-h" | "--help" | "help" => {
            println!("{DAG_CLI_USAGE}");
            Ok(())
        }
        "encode" => run_dag_encode_cli(rest),
        "inspect" => run_dag_inspect_cli(rest),
        "diff" => run_dag_diff_cli(rest),
        "store-put" => run_dag_store_put_cli(rest),
        "store-get" => run_dag_store_get_cli(rest),
        "view" => run_dag_view_cli(rest),
        other => {
            eprintln!("{DAG_CLI_USAGE}");
            Err(dag_usage_err(format!(
                "unknown subcommand `{other}` for `noble dag` \
                 (expected `encode`, `inspect`, `diff`, `store-put`, `store-get`, or `view`)"
            )))
        }
    }
}

#[derive(Default)]
struct ParsedDagFlags {
    positionals: Vec<PathBuf>,
    input: Option<PathBuf>,
    out: Option<PathBuf>,
    store: Option<PathBuf>,
    blob: Option<String>,
    root: Option<String>,
    style: Option<String>,
    fn_name: Option<String>,
    fail_on_diff: bool,
    format: Option<DagOutputFormat>,
    help: bool,
}

fn parse_dag_flags(args: &[String], cmd_name: &str) -> Result<ParsedDagFlags, DagCliError> {
    let mut parsed = ParsedDagFlags::default();
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-h" | "--help" => {
                parsed.help = true;
                i += 1;
            }
            "--json" => {
                parsed.format = Some(DagOutputFormat::Json);
                i += 1;
            }
            "--fail-on-diff" => {
                parsed.fail_on_diff = true;
                i += 1;
            }
            "--in" | "--out" | "--store" | "--blob" | "--root" | "--style" | "--fn-name" => {
                let val = args.get(i + 1).ok_or_else(|| {
                    dag_usage_err(format!("{arg} requires a value for `{cmd_name}`"))
                })?;
                if val.starts_with("--") {
                    return Err(dag_usage_err(format!(
                        "{arg} requires a value before flag `{val}` for `{cmd_name}`"
                    )));
                }
                assign_flag_value(&mut parsed, arg, val, cmd_name)?;
                i += 2;
            }
            other => {
                if let Some((flag, val)) = split_eq_flag(other) {
                    assign_flag_value(&mut parsed, flag, val, cmd_name)?;
                } else if other.starts_with('-') {
                    return Err(dag_usage_err(format!(
                        "unknown argument `{other}` for `{cmd_name}`"
                    )));
                } else {
                    if other.is_empty() {
                        return Err(dag_usage_err(format!(
                            "empty positional path for `{cmd_name}`"
                        )));
                    }
                    parsed.positionals.push(PathBuf::from(other));
                }
                i += 1;
            }
        }
    }
    Ok(parsed)
}

fn split_eq_flag(raw: &str) -> Option<(&str, &str)> {
    let (flag, val) = raw.split_once('=')?;
    match flag {
        "--in" | "--out" | "--store" | "--blob" | "--root" | "--style" | "--fn-name" => {
            Some((flag, val))
        }
        _ => None,
    }
}

fn assign_flag_value(
    parsed: &mut ParsedDagFlags,
    flag: &str,
    val: &str,
    cmd_name: &str,
) -> Result<(), DagCliError> {
    match flag {
        "--in" => assign_once(&mut parsed.input, val, flag, cmd_name),
        "--out" => assign_once(&mut parsed.out, val, flag, cmd_name),
        "--store" => assign_once(&mut parsed.store, val, flag, cmd_name),
        "--blob" => assign_once(&mut parsed.blob, val, flag, cmd_name),
        "--root" => assign_once(&mut parsed.root, val, flag, cmd_name),
        "--style" => assign_once(&mut parsed.style, val, flag, cmd_name),
        "--fn-name" => assign_once(&mut parsed.fn_name, val, flag, cmd_name),
        other => Err(dag_usage_err(format!(
            "unknown flag `{other}` for `{cmd_name}`"
        ))),
    }
}

fn assign_once<T: From<String>>(
    slot: &mut Option<T>,
    val: &str,
    label: &str,
    cmd_name: &str,
) -> Result<(), DagCliError> {
    match (val.is_empty(), slot.is_some()) {
        (true, _) => Err(dag_usage_err(format!(
            "{label} requires a non-empty value for `{cmd_name}`"
        ))),
        (false, true) => Err(dag_usage_err(format!(
            "duplicate {label} argument for `{cmd_name}`"
        ))),
        (false, false) => {
            *slot = Some(T::from(val.to_string()));
            Ok(())
        }
    }
}

fn take_single_input(parsed: &mut ParsedDagFlags, cmd_name: &str) -> Result<PathBuf, DagCliError> {
    match (parsed.input.take(), parsed.positionals.len()) {
        (Some(path), 0) => Ok(path),
        (None, 1) => Ok(parsed.positionals.remove(0)),
        (Some(_), _) | (None, 2..) => Err(dag_usage_err(format!(
            "duplicate or extra input path for `{cmd_name}`"
        ))),
        (None, 0) => Err(dag_usage_err(format!(
            "missing input path for `{cmd_name}`"
        ))),
    }
}

fn reject_disallowed_flags(
    parsed: &ParsedDagFlags,
    allow_out: bool,
    allow_store: bool,
    allow_blob_root: bool,
    allow_fail_on_diff: bool,
    allow_view_flags: bool,
    cmd_name: &str,
) -> Result<(), DagCliError> {
    if !allow_out && parsed.out.is_some() {
        return Err(dag_usage_err(format!(
            "`--out` is not valid for `{cmd_name}`"
        )));
    }
    if !allow_store && parsed.store.is_some() {
        return Err(dag_usage_err(format!(
            "`--store` is not valid for `{cmd_name}`"
        )));
    }
    if !allow_blob_root && (parsed.blob.is_some() || parsed.root.is_some()) {
        return Err(dag_usage_err(format!(
            "`--blob`/`--root` are not valid for `{cmd_name}`"
        )));
    }
    if !allow_fail_on_diff && parsed.fail_on_diff {
        return Err(dag_usage_err(format!(
            "`--fail-on-diff` is not valid for `{cmd_name}`"
        )));
    }
    if !allow_view_flags && (parsed.style.is_some() || parsed.fn_name.is_some()) {
        return Err(dag_usage_err(format!(
            "`--style`/`--fn-name` are not valid for `{cmd_name}`"
        )));
    }
    Ok(())
}

fn emit_dag_report(
    format: Option<DagOutputFormat>,
    json_val: &Value,
    title: &str,
    rows: &[(&str, String)],
    detail: Option<&DagRootDetail>,
) -> Result<(), DagCliError> {
    match format.unwrap_or(DagOutputFormat::Text) {
        DagOutputFormat::Json => print_json_value(json_val),
        DagOutputFormat::Text => {
            println!("{title}");
            for (label, value) in rows {
                println!("  {label:<18} : {value}");
            }
            if let Some(root_detail) = detail {
                print_root_detail_text(root_detail);
            }
            println!("  execution_admitted : false");
            Ok(())
        }
    }
}

fn run_dag_encode_cli(args: &[String]) -> Result<(), DagCliError> {
    let mut parsed = parse_dag_flags(args, "noble dag encode")?;
    if parsed.help {
        println!("{DAG_CLI_USAGE}");
        return Ok(());
    }
    reject_disallowed_flags(
        &parsed,
        true,
        false,
        false,
        false,
        false,
        "noble dag encode",
    )?;
    let in_file = take_single_input(&mut parsed, "noble dag encode")?;
    let out_file = parsed.out.take().ok_or_else(|| {
        dag_usage_err("missing required `--out <out.nfd1>` for `noble dag encode`")
    })?;
    let report = encode_nssa_file_to_nfd1(&in_file, &out_file)?;
    let rows = [
        ("input_path", report.input_path.clone()),
        ("out_path", report.out_path.clone()),
        ("root_digest", report.root_digest.clone()),
        ("wire_blake3", report.wire_blake3.clone()),
        ("wire_bytes", report.wire_bytes.to_string()),
        ("node_count", report.node_count.to_string()),
        ("tree_node_count", report.tree_node_count.to_string()),
        ("ssa_blake3", report.ssa_blake3.clone()),
    ];
    emit_dag_report(
        parsed.format,
        &report.to_json_value(),
        "Noble Flat SSA DAG Encode (NFD1)",
        &rows,
        None,
    )
}

fn run_dag_inspect_cli(args: &[String]) -> Result<(), DagCliError> {
    let mut parsed = parse_dag_flags(args, "noble dag inspect")?;
    if parsed.help {
        println!("{DAG_CLI_USAGE}");
        return Ok(());
    }
    reject_disallowed_flags(
        &parsed,
        false,
        false,
        false,
        false,
        false,
        "noble dag inspect",
    )?;
    let in_file = take_single_input(&mut parsed, "noble dag inspect")?;
    let report = inspect_nfd1_file(&in_file)?;
    let rows = [
        ("input_path", report.input_path.clone()),
        ("root_kind", report.root_detail.kind_str().to_string()),
        ("root_index", report.root_index.to_string()),
        ("root_digest", report.root_digest.clone()),
        ("wire_blake3", report.wire_blake3.clone()),
        ("wire_bytes", report.wire_bytes.to_string()),
        ("node_count", report.node_count.to_string()),
    ];
    emit_dag_report(
        parsed.format,
        &report.to_json_value(),
        "Noble Flat SSA DAG Inspect (NFD1)",
        &rows,
        Some(&report.root_detail),
    )
}

fn run_dag_diff_cli(args: &[String]) -> Result<(), DagCliError> {
    let parsed = parse_dag_flags(args, "noble dag diff")?;
    if parsed.help {
        println!("{DAG_CLI_USAGE}");
        return Ok(());
    }
    reject_disallowed_flags(&parsed, false, false, false, true, false, "noble dag diff")?;
    if parsed.input.is_some() || parsed.positionals.len() != 2 {
        return Err(dag_usage_err(
            "usage: noble dag diff <a.nssa|a.nfd1> <b.nssa|b.nfd1> [--fail-on-diff] [--json]",
        ));
    }
    let report = diff_dag_files(&parsed.positionals[0], &parsed.positionals[1])?;
    let rows = [
        ("alpha_equivalent", report.alpha_equivalent.to_string()),
        ("wire_identical", report.wire_identical.to_string()),
        ("node_count_delta", report.node_count_delta.to_string()),
        (
            "side_a",
            format!(
                "{} [{} / {}] nodes={} bytes={}",
                report.side_a.path,
                report.side_a.input_kind.as_str(),
                report.side_a.root_kind,
                report.side_a.node_count,
                report.side_a.wire_bytes
            ),
        ),
        ("root_digest_a", report.side_a.root_digest.clone()),
        ("wire_blake3_a", report.side_a.wire_blake3.clone()),
        (
            "side_b",
            format!(
                "{} [{} / {}] nodes={} bytes={}",
                report.side_b.path,
                report.side_b.input_kind.as_str(),
                report.side_b.root_kind,
                report.side_b.node_count,
                report.side_b.wire_bytes
            ),
        ),
        ("root_digest_b", report.side_b.root_digest.clone()),
        ("wire_blake3_b", report.side_b.wire_blake3.clone()),
    ];
    let will_fail = parsed.fail_on_diff && !report.alpha_equivalent;
    emit_dag_report(
        parsed.format,
        &report.to_json_value_with_ok(!will_fail),
        "Noble Flat SSA DAG Diff (NFD1)",
        &rows,
        None,
    )?;

    if will_fail {
        return Err(DagCliError::fail(
            E_NDAG_DIFF_MISMATCH,
            format!(
                "DAG roots differ: {} != {}",
                report.side_a.root_digest, report.side_b.root_digest
            ),
        ));
    }
    Ok(())
}

fn run_dag_store_put_cli(args: &[String]) -> Result<(), DagCliError> {
    let mut parsed = parse_dag_flags(args, "noble dag store-put")?;
    if parsed.help {
        println!("{DAG_CLI_USAGE}");
        return Ok(());
    }
    reject_disallowed_flags(
        &parsed,
        false,
        true,
        false,
        false,
        false,
        "noble dag store-put",
    )?;
    let in_file = take_single_input(&mut parsed, "noble dag store-put")?;
    let store_dir = parsed.store.take().ok_or_else(|| {
        dag_usage_err("missing required `--store <dir>` for `noble dag store-put`")
    })?;
    let report = store_put_dag_file(&in_file, &store_dir)?;
    let rows = [
        ("input_path", report.input_path.clone()),
        ("input_kind", report.input_kind.as_str().to_string()),
        ("store_dir", report.store_dir.clone()),
        ("root_kind", report.root_detail.kind_str().to_string()),
        ("root_digest", report.root_digest.clone()),
        ("wire_blob_blake3", report.wire_blob_blake3.clone()),
        ("wire_bytes", report.wire_bytes.to_string()),
        ("node_count", report.node_count.to_string()),
    ];
    emit_dag_report(
        parsed.format,
        &report.to_json_value(),
        "Noble Flat SSA DAG Store Put (NFD1)",
        &rows,
        Some(&report.root_detail),
    )
}

fn run_dag_store_get_cli(args: &[String]) -> Result<(), DagCliError> {
    let mut parsed = parse_dag_flags(args, "noble dag store-get")?;
    if parsed.help {
        println!("{DAG_CLI_USAGE}");
        return Ok(());
    }
    reject_disallowed_flags(
        &parsed,
        true,
        true,
        true,
        false,
        false,
        "noble dag store-get",
    )?;
    if parsed.input.is_some() || !parsed.positionals.is_empty() {
        return Err(dag_usage_err(
            "unexpected positional argument for `noble dag store-get`",
        ));
    }
    let store_dir = parsed.store.take().ok_or_else(|| {
        dag_usage_err("missing required `--store <dir>` for `noble dag store-get`")
    })?;
    let blob_hex = parsed.blob.take().ok_or_else(|| {
        dag_usage_err("missing required `--blob <blake3_hex>` for `noble dag store-get`")
    })?;
    let root_hex = parsed.root.take().ok_or_else(|| {
        dag_usage_err("missing required `--root <root_digest_hex>` for `noble dag store-get`")
    })?;
    let report = store_get_dag_entry(&store_dir, &blob_hex, &root_hex, parsed.out.as_deref())?;
    let mut rows = vec![
        ("store_dir", report.store_dir.clone()),
        ("root_kind", report.root_detail.kind_str().to_string()),
        ("root_index", report.root_index.to_string()),
        ("root_digest", report.root_digest.clone()),
        ("wire_blob_blake3", report.wire_blob_blake3.clone()),
        ("wire_bytes", report.wire_bytes.to_string()),
        ("node_count", report.node_count.to_string()),
    ];
    if let Some(ref out) = report.out_path {
        rows.insert(1, ("out_path", out.clone()));
    }
    emit_dag_report(
        parsed.format,
        &report.to_json_value(),
        "Noble Flat SSA DAG Store Get (NFD1)",
        &rows,
        Some(&report.root_detail),
    )
}

fn run_dag_view_cli(args: &[String]) -> Result<(), DagCliError> {
    let mut parsed = parse_dag_flags(args, "noble dag view")?;
    if parsed.help {
        println!("{DAG_CLI_USAGE}");
        return Ok(());
    }
    reject_disallowed_flags(&parsed, false, false, false, false, true, "noble dag view")?;
    let in_file = take_single_input(&mut parsed, "noble dag view")?;
    let style = match parsed.style.as_deref() {
        Some(raw) => DagViewStyle::parse(raw).map_err(dag_view_err)?,
        None => DagViewStyle::Nssa,
    };
    let fn_name = parsed
        .fn_name
        .as_deref()
        .unwrap_or(DEFAULT_NFD1_VIEW_FN_NAME);
    let report = view_nfd1_file(&in_file, style, fn_name)?;
    match parsed.format.unwrap_or(DagOutputFormat::Text) {
        DagOutputFormat::Json => print_json_value(&report.to_json_value()),
        DagOutputFormat::Text => {
            print!("{}", report.rendered);
            Ok(())
        }
    }
}

struct LoadedDagInput {
    input_kind: DagInputKind,
    arena: FlatDagArena,
    wire_blake3: String,
    wire_bytes: usize,
    root_detail: DagRootDetail,
}

impl LoadedDagInput {
    fn into_side_summary(self, path: &Path) -> DagSideSummary {
        let (canonical_ssa_blake3, refine_type_id) = self.root_detail.identity_pair();
        DagSideSummary {
            path: path.display().to_string(),
            input_kind: self.input_kind,
            root_kind: self.root_detail.kind_str(),
            root_digest: self.arena.root_digest().to_hex().as_str().to_string(),
            wire_blake3: self.wire_blake3,
            wire_bytes: self.wire_bytes,
            node_count: self.arena.node_count(),
            canonical_ssa_blake3: canonical_ssa_blake3.map(str::to_string),
            refine_type_id: refine_type_id.map(str::to_string),
        }
    }
}

fn load_dag_input(path: &Path) -> Result<LoadedDagInput, DagCliError> {
    let raw = read_bounded_dag_file(path, "dag input")?;
    let has_nfd1_ext = path
        .extension()
        .and_then(|e| e.to_str())
        .is_some_and(|ext| ext.eq_ignore_ascii_case("nfd1"));
    let has_nfd1_magic = raw.starts_with(FLAT_DAG_WIRE_MAGIC) || raw.starts_with(NFD1_PREFIX);

    if has_nfd1_ext || has_nfd1_magic {
        let arena = FlatDagArena::decode_nfd1(&raw).map_err(dag_flat_err)?;
        let root_detail = classify_arena_root(&arena)?;
        let wire_blake3 = encode_hex(blake3::hash(&raw).as_bytes());
        Ok(LoadedDagInput {
            input_kind: DagInputKind::Nfd1,
            arena,
            wire_blake3,
            wire_bytes: raw.len(),
            root_detail,
        })
    } else {
        let source = String::from_utf8(raw).map_err(|e| {
            DagCliError::fail(
                E_NDAG_INVALID_NSSA,
                format!("`{}` is not valid UTF-8 .nssa: {e}", path.display()),
            )
        })?;
        let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();
        let prog = parse_store_world_ssa_with_resolver(&source, &resolver).map_err(|e| {
            DagCliError::fail(
                E_NDAG_INVALID_NSSA,
                format!(
                    "failed to parse `{}` as StoreWorld .nssa: {e}",
                    path.display()
                ),
            )
        })?;
        let arena = FlatDagArena::from_store_world_prog(&prog).map_err(dag_flat_err)?;
        let wire = arena.encode_nfd1().map_err(dag_flat_err)?;
        let wire_blake3 = encode_hex(blake3::hash(&wire).as_bytes());
        let root_detail = DagRootDetail::StoreWorldProg {
            canonical_ssa_blake3: prog.ssa_blake3().to_string(),
            arity: prog.arity(),
            num_slots: prog.num_slots(),
            frame_bytes: prog.frame_bytes(),
            ret_slot: prog.ret_slot(),
            tree_node_count: count_store_world_stmt_tree_nodes(prog.body()),
            callees_count: prog.callees().len(),
            sw_callees_count: prog.sw_callees().len(),
            sw_imports_count: prog.sw_imports().len(),
        };
        Ok(LoadedDagInput {
            input_kind: DagInputKind::Nssa,
            arena,
            wire_blake3,
            wire_bytes: wire.len(),
            root_detail,
        })
    }
}

fn insert_root_detail_json(obj: &mut Value, detail: &DagRootDetail) {
    let Value::Object(map) = obj else {
        return;
    };
    match detail {
        DagRootDetail::StoreWorldProg {
            canonical_ssa_blake3,
            arity,
            num_slots,
            frame_bytes,
            ret_slot,
            tree_node_count,
            callees_count,
            sw_callees_count,
            sw_imports_count,
        } => {
            map.insert(
                "canonical_ssa_blake3".to_string(),
                Value::String(canonical_ssa_blake3.clone()),
            );
            map.insert("arity".to_string(), json!(arity));
            map.insert("num_slots".to_string(), json!(num_slots));
            map.insert("frame_bytes".to_string(), json!(frame_bytes));
            map.insert("ret_slot".to_string(), json!(ret_slot));
            map.insert("tree_node_count".to_string(), json!(tree_node_count));
            map.insert("callees_count".to_string(), json!(callees_count));
            map.insert("sw_callees_count".to_string(), json!(sw_callees_count));
            map.insert("sw_imports_count".to_string(), json!(sw_imports_count));
        }
        DagRootDetail::RefinedType {
            refine_type_id,
            base_prim,
            tree_node_count,
        } => {
            map.insert(
                "refine_type_id".to_string(),
                Value::String(refine_type_id.clone()),
            );
            map.insert("base_prim".to_string(), Value::String(base_prim.clone()));
            map.insert("tree_node_count".to_string(), json!(tree_node_count));
        }
        DagRootDetail::StandaloneNode { node_variant } => {
            map.insert(
                "node_variant".to_string(),
                Value::String((*node_variant).to_string()),
            );
        }
    }
}

fn print_root_detail_text(detail: &DagRootDetail) {
    match detail {
        DagRootDetail::StoreWorldProg {
            canonical_ssa_blake3,
            arity,
            num_slots,
            frame_bytes,
            ret_slot,
            tree_node_count,
            callees_count,
            sw_callees_count,
            sw_imports_count,
        } => {
            println!("  canonical_ssa_b3   : {canonical_ssa_blake3}");
            println!(
                "  program_shape      : arity={arity} slots={num_slots} frame={frame_bytes} ret={ret_slot} tree_nodes={tree_node_count}"
            );
            println!(
                "  call_tables        : builtins={callees_count} sw_callees={sw_callees_count} sw_imports={sw_imports_count}"
            );
        }
        DagRootDetail::RefinedType {
            refine_type_id,
            base_prim,
            tree_node_count,
        } => {
            println!("  refine_type_id     : {refine_type_id}");
            println!("  base_prim          : {base_prim}");
            println!("  tree_node_count    : {tree_node_count}");
        }
        DagRootDetail::StandaloneNode { node_variant } => {
            println!("  node_variant       : {node_variant}");
        }
    }
}

fn classify_arena_root(arena: &FlatDagArena) -> Result<DagRootDetail, DagCliError> {
    let root_node = arena.node(arena.root()).ok_or_else(|| {
        DagCliError::fail(E_FLAT_DAG_EMPTY, "decoded FlatDagArena has no root node")
    })?;
    match root_node {
        FlatDagNode::StoreWorldProgRoot {
            arity: _,
            num_slots: _,
            frame_bytes: _,
            ret_slot: _,
            body: _,
            entry_pre: _,
            callees: _,
            sw_callees: _,
            sw_imports: _,
        } => {
            let rebuilt = arena.to_store_world_prog().map_err(dag_flat_err)?;
            let canonical_ssa_blake3 = rebuilt
                .canonical_ssa_blake3()
                .map_err(dag_flat_err)?
                .as_str()
                .to_string();
            let tree_node_count = count_store_world_stmt_tree_nodes(&rebuilt.body);
            Ok(DagRootDetail::StoreWorldProg {
                canonical_ssa_blake3,
                arity: rebuilt.arity,
                num_slots: rebuilt.num_slots,
                frame_bytes: rebuilt.frame_bytes,
                ret_slot: rebuilt.ret_slot,
                tree_node_count,
                callees_count: rebuilt.callees.len(),
                sw_callees_count: rebuilt.sw_callees.len(),
                sw_imports_count: rebuilt.sw_imports.len(),
            })
        }
        FlatDagNode::RefinedTypeRoot {
            base_prim: _,
            pred: _,
        } => {
            let rebuilt = arena.to_canonical_refined_type().map_err(dag_flat_err)?;
            let refine_type_id = rebuilt.refine_type_id().to_hex().as_str().to_string();
            let tree_node_count = count_canon_pred_tree_nodes(rebuilt.canon_pred());
            Ok(DagRootDetail::RefinedType {
                refine_type_id,
                base_prim: format!("{:?}", rebuilt.base_prim()),
                tree_node_count,
            })
        }
        other => Ok(DagRootDetail::StandaloneNode {
            node_variant: flat_dag_node_variant_name(other),
        }),
    }
}

const fn flat_dag_node_variant_name(node: &FlatDagNode) -> &'static str {
    match node {
        FlatDagNode::ExprDeBruijn(_) => "ExprDeBruijn",
        FlatDagNode::ExprImm(_) => "ExprImm",
        FlatDagNode::ExprVar(_) => "ExprVar",
        FlatDagNode::ExprFieldRef { base: _, field: _ } => "ExprFieldRef",
        FlatDagNode::ExprBinOp {
            op: _,
            lhs: _,
            rhs: _,
        } => "ExprBinOp",
        FlatDagNode::ExprBitNot(_) => "ExprBitNot",
        FlatDagNode::PredBool(_) => "PredBool",
        FlatDagNode::PredCmp {
            op: _,
            lhs: _,
            rhs: _,
        } => "PredCmp",
        FlatDagNode::PredNot(_) => "PredNot",
        FlatDagNode::PredAnd(_) => "PredAnd",
        FlatDagNode::PredOr(_) => "PredOr",
        FlatDagNode::RefinedTypeRoot {
            base_prim: _,
            pred: _,
        } => "RefinedTypeRoot",
        FlatDagNode::SwNop => "SwNop",
        FlatDagNode::SwSetConst { dst: _, imm: _ } => "SwSetConst",
        FlatDagNode::SwCopy { dst: _, src: _ } => "SwCopy",
        FlatDagNode::SwBinOp {
            op: _,
            dst: _,
            lhs: _,
            rhs: _,
        } => "SwBinOp",
        FlatDagNode::SwLoad {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        } => "SwLoad",
        FlatDagNode::SwLoadBE {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        } => "SwLoadBE",
        FlatDagNode::SwStore {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        } => "SwStore",
        FlatDagNode::SwStoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        } => "SwStoreBE",
        FlatDagNode::SwCall {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        } => "SwCall",
        FlatDagNode::SwCallSW {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        } => "SwCallSW",
        FlatDagNode::SwIfNz {
            cond: _,
            then_body: _,
            else_body: _,
        } => "SwIfNz",
        FlatDagNode::SwForLoop {
            count_slot: _,
            iter_slot: _,
            body: _,
        } => "SwForLoop",
        FlatDagNode::SwBreakIf { cond_slot: _ } => "SwBreakIf",
        FlatDagNode::SwPair {
            first: _,
            second: _,
        } => "SwPair",
        FlatDagNode::SwEntryPre {
            readable_const: _,
            writable_const: _,
            readable_slices: _,
            writable_tables: _,
            arg_bounds: _,
            has_world_token: _,
        } => "SwEntryPre",
        FlatDagNode::SwBuiltinCallee {
            callee_idx: _,
            arity: _,
            static_stack_bytes: _,
            builtin_kind: _,
            ssa_blake3: _,
            raw_text_blake3: _,
        } => "SwBuiltinCallee",
        FlatDagNode::SwCallee {
            callee_idx: _,
            depth: _,
            arity: _,
            static_stack_bytes: _,
            ssa_blake3: _,
            raw_text_blake3: _,
            entry_pre: _,
        } => "SwCallee",
        FlatDagNode::SwImport {
            callee_idx: _,
            depth: _,
            arity: _,
            static_stack_bytes: _,
            import_id: _,
            entry_pre: _,
        } => "SwImport",
        FlatDagNode::StoreWorldProgRoot {
            arity: _,
            num_slots: _,
            frame_bytes: _,
            ret_slot: _,
            body: _,
            entry_pre: _,
            callees: _,
            sw_callees: _,
            sw_imports: _,
        } => "StoreWorldProgRoot",
    }
}

fn read_bounded_dag_file(path: &Path, label: &str) -> Result<Vec<u8>, DagCliError> {
    read_regular_file_nofollow(path, MAX_FLAT_DAG_BYTES).map_err(|err| match err {
        ReadRegularFileError::SymlinkAttack(msg) => {
            DagCliError::fail(E_NDAG_IO, format!("refused symlink for {label}: {msg}"))
        }
        ReadRegularFileError::Other => DagCliError::fail(
            E_NDAG_IO,
            format!(
                "failed to read regular {label} `{}` within {MAX_FLAT_DAG_BYTES} bytes",
                path.display()
            ),
        ),
    })
}

fn write_nfd1_atomic(out_path: &Path, bytes: &[u8]) -> Result<(), DagCliError> {
    match fs::symlink_metadata(out_path) {
        Ok(meta) if meta.is_dir() => {
            return Err(DagCliError::fail(
                E_NDAG_IO,
                format!("output target `{}` is a directory", out_path.display()),
            ));
        }
        Ok(_) => {}
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
        Err(err) => {
            return Err(DagCliError::fail(
                E_NDAG_IO,
                format!(
                    "failed to stat output target `{}`: {err}",
                    out_path.display()
                ),
            ));
        }
    }
    write_file_atomic_nofollow(out_path, bytes)
        .map_err(|err| DagCliError::fail(E_NDAG_IO, err.to_string()))
}

fn print_json_value(value: &Value) -> Result<(), DagCliError> {
    let rendered = serde_json::to_string_pretty(value)
        .map_err(|e| DagCliError::fail(E_NDAG_JSON_ENCODE, e.to_string()))?;
    println!("{rendered}");
    Ok(())
}
