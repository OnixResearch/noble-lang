#![forbid(unsafe_code)]
//! End-to-end CLI integration tests for:
//! - `noble ucm propagate` (pending patch, explicit `--from`/`--to`, `--dry-run`, zero-reproof
//!   early cutoff, stale `.npkg` v3 invalidation, cycle rejection, CAS head protection)
//! - `noble ucm equiv-register` (UCM paths, `#hash_prefix`, raw 64-hex, world root MVCC commit,
//!   interoperability with `noble store world-status`, missing proof blob / self-loop refusal)
//! - `noble ucm resolve` (multi-ISA `x86_64_baseline` / `x86_64_avx512` / `aarch64` / `wasm32`,
//!   stack/step/CT budgets, `--require-proof-admitted` refusal of `StructuralUnadmitted`).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

use noble_ssa_ast::ast::{
    AstError, Blake3Hex, CalleeLookup, ResolvedBuiltinCallee, ResolvedSwCallee, ResolvedSwImport,
    ResolvedSwTarget, StoreWorldEntryPre,
};
use noble_ssa_ast::builtins::BuiltinCalleeResolver;
use noble_ssa_ast::parser::parse_store_world_ssa_with_resolver;
use noble_store_core::core::Blake3Hex32;
use noble_store_core::flat_dag_store::put_flat_dag;
use noble_store_core::local_disk::{AtomicWorldRootRef, LocalOfflineStore, ShardedDiskBlobStore};
use noble_store_core::merkle_world::{
    commit_world_root, insert_pareto_candidate, insert_pareto_candidate_unadmitted,
    AdmittedParetoCandidate, ParetoCandidate, ParetoCandidateMetrics, WorldRootCommitInput,
};
use noble_store_core::storage_port::SlotStoragePort;
use noble_store_core::ucm_namespace::{
    add_term, get_snapshot, put_snapshot, update_term, NamespaceSnapshot, TermBinding, UcmPath,
    E_UCM_CLOSURE_BLOB_MISSING,
};
use noble_store_core::ucm_propagate::{
    E_UCM_EQUIV_INVALID, E_UCM_PARETO_NO_CANDIDATE, E_UCM_PARETO_UNADMITTED, E_UCM_PROPAGATE_CYCLE,
};
use noble_tools::ucm_cli::{
    commit_branch_head_cas, compute_program_signature_digest, E_NUCM_BRANCH_CAS_MISMATCH,
    E_NUCM_STORE, E_NUCM_USAGE,
};
use noble_tools::ucm_propagate_cli::{
    UCM_EQUIV_REGISTER_SCHEMA_V1, UCM_PROPAGATE_SCHEMA_V1, UCM_RESOLVE_SCHEMA_V1,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit, verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_core::store_linked::StoreCasNode;
use noble_verify_ext::flat_ssa_dag::FlatDagArena;
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};
use serde_json::Value;

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(1);

fn noble_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble"))
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-ucm-prop-cli-e2e-{label}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_noble(args: &[&str]) -> Output {
    Command::new(noble_bin())
        .args(args)
        .output()
        .expect("execute noble binary")
}

fn run_ucm(args: &[&str]) -> Output {
    Command::new(noble_bin())
        .arg("ucm")
        .args(args)
        .output()
        .expect("execute noble ucm")
}

fn run_ucm_json_ok(args: &[&str]) -> Value {
    let out = run_ucm(args);
    assert!(
        out.status.success(),
        "expected success for `noble ucm {:?}`\nstdout={}\nstderr={}",
        args,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).expect("parse ucm JSON stdout")
}

const NSSA_LEAF_V1: &str = "\
fn leaf_v1(%a: i64, %b: i64) -> i64 {
  %s = i64.add %a, %b
  ret %s
}
";

const NSSA_LEAF_V2: &str = "\
fn leaf_v2(%a: i64, %b: i64) -> i64 {
  %t = i64.add %b, %a
  %z = const 0
  %r = i64.xor %t, %z
  ret %r
}
";

const NSSA_MID: &str = "\
fn mid_kernel(%x: i64, %y: i64) -> i64 {
  %r = i64.mul %x, %y
  ret %r
}
";

const NSSA_TOP: &str = "\
fn top_kernel(%x: i64, %y: i64) -> i64 {
  %r = i64.sub %x, %y
  ret %r
}
";

#[test]
fn cli_full_lifecycle_init_add_equiv_register_update_propagate_and_world_status() {
    let tmp = TempDirGuard::create("lifecycle");
    let store_dir = tmp.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store path");

    let leaf_v1_f = tmp.path().join("leaf_v1.nssa");
    let leaf_v2_f = tmp.path().join("leaf_v2.nssa");
    let mid_f = tmp.path().join("mid.nssa");
    let top_f = tmp.path().join("top.nssa");
    fs::write(&leaf_v1_f, NSSA_LEAF_V1).expect("write leaf_v1");
    fs::write(&leaf_v2_f, NSSA_LEAF_V2).expect("write leaf_v2");
    fs::write(&mid_f, NSSA_MID).expect("write mid");
    fs::write(&top_f, NSSA_TOP).expect("write top");

    // 1. init
    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);

    // 2. add leaf_v1, leaf_v2_alt (to register equiv edge by UCM path!), mid -> leaf_v1, top -> mid
    let add_leaf = run_ucm_json_ok(&[
        "add",
        leaf_v1_f.to_str().expect("utf8"),
        "--as",
        "math.leaf",
        "--store",
        store_s,
        "--json",
    ]);
    let leaf_v1_root = add_leaf["dag_root"].as_str().expect("leaf_v1 root").to_string();

    let add_leaf2_ref = run_ucm_json_ok(&[
        "add",
        leaf_v2_f.to_str().expect("utf8"),
        "--as",
        "math.leaf_candidate",
        "--store",
        store_s,
        "--json",
    ]);
    let leaf_v2_root = add_leaf2_ref["dag_root"]
        .as_str()
        .expect("leaf_v2 root")
        .to_string();
    assert_ne!(leaf_v1_root, leaf_v2_root);

    let add_mid = run_ucm_json_ok(&[
        "add",
        mid_f.to_str().expect("utf8"),
        "--as",
        "math.mid",
        "--store",
        store_s,
        "--callee-root",
        &leaf_v1_root,
        "--json",
    ]);
    let mid_root = add_mid["dag_root"].as_str().expect("mid root").to_string();

    let _ = run_ucm_json_ok(&[
        "add",
        top_f.to_str().expect("utf8"),
        "--as",
        "math.top",
        "--store",
        store_s,
        "--callee-root",
        &mid_root,
        "--json",
    ]);

    // 3. Seed a proof blob into LocalOfflineStore (flat layout) and verify equiv-register finds it!
    let proof_bytes = b"lean435-equiv-proof:leaf_v1==leaf_v2";
    let proof_digest = Blake3Hex32::of_bytes(proof_bytes);
    {
        let mut store = LocalOfflineStore::open(store_dir.clone()).expect("open store");
        store
            .put_blob_verified(&proof_digest, proof_bytes)
            .expect("put proof blob");
    }
    let proof_hex = proof_digest.to_hex();

    // Negative controls on equiv-register: self-loop and missing proof blob fail closed.
    let self_out = run_ucm(&[
        "equiv-register",
        "--lhs",
        "math.leaf",
        "--rhs",
        "math.leaf",
        "--proof-blob",
        &proof_hex,
        "--store",
        store_s,
        "--json",
    ]);
    assert!(!self_out.status.success());
    assert!(
        String::from_utf8_lossy(&self_out.stderr).contains(E_UCM_EQUIV_INVALID),
        "stderr={}",
        String::from_utf8_lossy(&self_out.stderr)
    );

    let missing_hex = Blake3Hex32::of_bytes(b"not-stored-proof").to_hex();
    let miss_out = run_ucm(&[
        "equiv-register",
        "--lhs",
        "math.leaf",
        "--rhs",
        "math.leaf_candidate",
        "--proof-blob",
        &missing_hex,
        "--store",
        store_s,
        "--json",
    ]);
    assert!(!miss_out.status.success());
    assert!(
        String::from_utf8_lossy(&miss_out.stderr).contains(E_UCM_CLOSURE_BLOB_MISSING),
        "stderr={}",
        String::from_utf8_lossy(&miss_out.stderr)
    );

    // 4. Register valid equivalence edge using UCM path + `#hash_prefix`!
    let hash_prefix = format!("#{}", &leaf_v2_root[..12]);
    let eq_json = run_ucm_json_ok(&[
        "equiv-register",
        "--lhs",
        "math.leaf",
        "--rhs",
        &hash_prefix,
        "--proof-blob",
        &proof_hex,
        "--store",
        store_s,
        "--json",
    ]);
    assert_eq!(
        eq_json["schema"].as_str(),
        Some(UCM_EQUIV_REGISTER_SCHEMA_V1)
    );
    assert_eq!(eq_json["no_op"].as_bool(), Some(false));
    assert_eq!(eq_json["execution_admitted"].as_bool(), Some(false));
    assert_eq!(eq_json["world_generation"].as_u64(), Some(1));
    let world_root_hex = eq_json["new_world_root"]
        .as_str()
        .expect("new_world_root")
        .to_string();

    // P3-3: Idempotent re-registration MUST NOT bump world_generation!
    let eq_idem = run_ucm_json_ok(&[
        "equiv-register",
        "--lhs",
        "math.leaf",
        "--rhs",
        &hash_prefix,
        "--proof-blob",
        &proof_hex,
        "--store",
        store_s,
        "--json",
    ]);
    assert_eq!(eq_idem["no_op"].as_bool(), Some(true));
    assert_eq!(eq_idem["world_generation"].as_u64(), Some(1));
    assert_eq!(eq_idem["new_world_root"].as_str(), Some(world_root_hex.as_str()));

    // Verify seamless interoperability with `noble store world-status`!
    let ws_out = run_noble(&["store", "world-status", "--store-dir", store_s, "--json"]);
    assert!(
        ws_out.status.success(),
        "world-status failed: {}",
        String::from_utf8_lossy(&ws_out.stderr)
    );
    let ws_json: Value = serde_json::from_slice(&ws_out.stdout).expect("parse world-status");
    assert_eq!(ws_json["world_root"].as_str(), Some(world_root_hex.as_str()));
    assert_eq!(ws_json["generation"].as_u64(), Some(1));
    assert_eq!(
        ws_json["equiv_edges_root"].as_str(),
        eq_json["new_equiv_root"].as_str()
    );

    // 5. Update math.leaf -> leaf_v2 and run `noble ucm propagate`!
    let _ = run_ucm_json_ok(&[
        "update",
        leaf_v2_f.to_str().expect("utf8"),
        "--as",
        "math.leaf",
        "--store",
        store_s,
        "--json",
    ]);

    // Dry-run first: branch head MUST NOT change!
    // Honest P0-2 boundary: CAS-blob-only equiv edge NEVER sets zero_reproof_cutoff=true!
    let head_path = store_dir.join("ucm-branches").join("main.head");
    let head_before_dry = fs::read_to_string(&head_path).expect("read head before dry-run");
    let dry_json = run_ucm_json_ok(&["propagate", "--store", store_s, "--dry-run", "--json"]);
    assert_eq!(dry_json["schema"].as_str(), Some(UCM_PROPAGATE_SCHEMA_V1));
    assert_eq!(dry_json["dry_run"].as_bool(), Some(true));
    assert_eq!(dry_json["no_op"].as_bool(), Some(false));
    assert_eq!(dry_json["zero_reproof_cutoff"].as_bool(), Some(false));
    assert_eq!(dry_json["equiv_edge_matched"].as_str(), Some(proof_hex.as_str()));
    assert_eq!(
        dry_json["equiv_edge_status"].as_str(),
        Some("unverified_cas_blob_ref")
    );
    assert_eq!(dry_json["execution_admitted"].as_bool(), Some(false));
    assert!(dry_json["cutoff_terms"]
        .as_array()
        .expect("cutoff_terms")
        .is_empty());
    assert_eq!(
        dry_json["reproof_required_terms"]
            .as_array()
            .expect("reproof")
            .iter()
            .filter_map(Value::as_str)
            .collect::<Vec<_>>(),
        vec!["math.mid", "math.top"]
    );
    let head_after_dry = fs::read_to_string(&head_path).expect("read head after dry-run");
    assert_eq!(head_before_dry, head_after_dry, "--dry-run must not mutate branch head");

    // Live propagate commits atomically!
    let prop_json = run_ucm_json_ok(&["propagate", "--store", store_s, "--json"]);
    assert_eq!(prop_json["dry_run"].as_bool(), Some(false));
    assert_eq!(prop_json["no_op"].as_bool(), Some(false));
    assert_eq!(prop_json["zero_reproof_cutoff"].as_bool(), Some(false));
    assert_eq!(prop_json["equiv_edge_matched"].as_str(), Some(proof_hex.as_str()));
    assert_eq!(prop_json["execution_admitted"].as_bool(), Some(false));
    let head_after_live = fs::read_to_string(&head_path).expect("read head after live");
    assert_ne!(head_before_dry, head_after_live);
    assert_eq!(
        head_after_live.trim(),
        prop_json["snapshot_digest"].as_str().expect("snapshot_digest")
    );

    // P3-2: No-op explicit --from/--to affecting 0 callers & 0 patches MUST NOT advance head or bump gen!
    let gen_before_noop = prop_json["generation"].as_u64().expect("gen");
    let unref_a = Blake3Hex32::of_bytes(b"unref_a").to_hex();
    let unref_b = Blake3Hex32::of_bytes(b"unref_b").to_hex();
    let noop_json = run_ucm_json_ok(&[
        "propagate",
        "--store",
        store_s,
        "--from",
        &unref_a,
        "--to",
        &unref_b,
        "--json",
    ]);
    assert_eq!(noop_json["no_op"].as_bool(), Some(true));
    assert_eq!(noop_json["zero_reproof_cutoff"].as_bool(), Some(false));
    assert_eq!(noop_json["generation"].as_u64(), Some(gen_before_noop));
    let head_after_noop = fs::read_to_string(&head_path).expect("read head after noop");
    assert_eq!(head_after_live, head_after_noop, "no-op propagate must not advance branch head");

    // Verify `noble ucm view math.mid` still projects cleanly after propagation!
    let view_json = run_ucm_json_ok(&["view", "math.mid", "--store", store_s, "--json"]);
    assert_eq!(view_json["ok"].as_bool(), Some(true));
    assert!(view_json["rendered"]
        .as_str()
        .expect("rendered")
        .contains("i64.mul"));
}

#[test]
fn cli_propagate_non_equiv_clears_stale_npkg_rejects_cycles_and_cas_conflict() {
    let tmp = TempDirGuard::create("non-equiv-cycle");
    let store_dir = tmp.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");

    let mut store = LocalOfflineStore::open(store_dir.clone()).expect("open store");
    let old_leaf_root = Blake3Hex32::of_bytes(b"old_leaf_root");
    let new_leaf_root = Blake3Hex32::of_bytes(b"new_leaf_root");
    let mid_root = Blake3Hex32::of_bytes(b"mid_root");
    let top_root = Blake3Hex32::of_bytes(b"top_root");

    let mid_b = TermBinding {
        dag_blob: Blake3Hex32::of_bytes(b"mid_blob"),
        dag_root: mid_root.clone(),
        signature_digest: Blake3Hex32::of_bytes(b"sig_m"),
        spec_id: None,
        npkg_v3_blob: Some(Blake3Hex32::of_bytes(b"stale_npkg_mid")),
        callee_roots: vec![old_leaf_root.clone()],
        doc_summary: "mid".to_string(),
    };
    let top_b = TermBinding {
        dag_blob: Blake3Hex32::of_bytes(b"top_blob"),
        dag_root: top_root,
        signature_digest: Blake3Hex32::of_bytes(b"sig_t"),
        spec_id: None,
        npkg_v3_blob: Some(Blake3Hex32::of_bytes(b"stale_npkg_top")),
        callee_roots: vec![mid_root],
        doc_summary: "top".to_string(),
    };

    let s0 = NamespaceSnapshot::empty();
    let s1 = add_term(&s0, &UcmPath::parse("app.mid").expect("p"), mid_b).expect("add mid");
    let s2 = add_term(&s1, &UcmPath::parse("app.top").expect("p"), top_b).expect("add top");
    let head = put_snapshot(&mut store, &s2).expect("put s2");
    commit_branch_head_cas(&store_dir, "main", None, &head).expect("commit main");

    // CAS mismatch negative control: trying to commit with wrong expected_prev fails closed.
    let cas_err = commit_branch_head_cas(
        &store_dir,
        "main",
        Some(&Blake3Hex32::of_bytes(b"wrong-prev")),
        &head,
    )
    .expect_err("CAS mismatch must fail");
    assert_eq!(cas_err.code, E_NUCM_BRANCH_CAS_MISMATCH);

    // Explicit --from/--to propagation without equiv edge invalidates mid & top and clears npkg!
    let prop = run_ucm_json_ok(&[
        "propagate",
        "--store",
        store_s,
        "--from",
        &old_leaf_root.to_hex(),
        "--to",
        &new_leaf_root.to_hex(),
        "--json",
    ]);
    assert_eq!(prop["zero_reproof_cutoff"].as_bool(), Some(false));
    assert_eq!(prop["execution_admitted"].as_bool(), Some(false));
    assert_eq!(
        prop["reproof_required_terms"]
            .as_array()
            .expect("reproof")
            .iter()
            .filter_map(Value::as_str)
            .collect::<Vec<_>>(),
        vec!["app.mid", "app.top"]
    );
    let new_head =
        Blake3Hex32::parse_hex(prop["snapshot_digest"].as_str().expect("digest")).expect("hex");
    let after_snap = get_snapshot(&store, &new_head).expect("load new snap");
    assert_eq!(after_snap.terms["app.mid"].npkg_v3_blob, None);
    assert_eq!(after_snap.terms["app.top"].npkg_v3_blob, None);
    assert_eq!(after_snap.terms["app.mid"].callee_roots, vec![new_leaf_root.clone()]);

    // Cycle branch negative control -> fails closed with E_UCM_PROPAGATE_CYCLE.
    let cyc_a_root = Blake3Hex32::of_bytes(b"cyc_a_root");
    let cyc_b_root = Blake3Hex32::of_bytes(b"cyc_b_root");
    let mut a_callees = vec![old_leaf_root.clone(), cyc_b_root.clone()];
    a_callees.sort();
    let cyc_a = TermBinding {
        dag_blob: Blake3Hex32::of_bytes(b"cyc_a_blob"),
        dag_root: cyc_a_root.clone(),
        signature_digest: Blake3Hex32::of_bytes(b"sig"),
        spec_id: None,
        npkg_v3_blob: None,
        callee_roots: a_callees,
        doc_summary: "cyc a".to_string(),
    };
    let cyc_b = TermBinding {
        dag_blob: Blake3Hex32::of_bytes(b"cyc_b_blob"),
        dag_root: cyc_b_root,
        signature_digest: Blake3Hex32::of_bytes(b"sig"),
        spec_id: None,
        npkg_v3_blob: None,
        callee_roots: vec![cyc_a_root],
        doc_summary: "cyc b".to_string(),
    };
    let cs = add_term(
        &add_term(&NamespaceSnapshot::empty(), &UcmPath::parse("c.a").expect("p"), cyc_a)
            .expect("add a"),
        &UcmPath::parse("c.b").expect("p"),
        cyc_b,
    )
    .expect("add b");
    let cyc_head = put_snapshot(&mut store, &cs).expect("put cyc");
    commit_branch_head_cas(&store_dir, "cyclic", None, &cyc_head).expect("commit cyclic");

    let cyc_out = run_ucm(&[
        "propagate",
        "--store",
        store_s,
        "--branch",
        "cyclic",
        "--from",
        &old_leaf_root.to_hex(),
        "--to",
        &new_leaf_root.to_hex(),
        "--json",
    ]);
    assert!(!cyc_out.status.success());
    assert!(
        String::from_utf8_lossy(&cyc_out.stderr).contains(E_UCM_PROPAGATE_CYCLE),
        "stderr={}",
        String::from_utf8_lossy(&cyc_out.stderr)
    );
}

// ---------------------------------------------------------------------------
// CLI Pareto Multi-ISA Resolution E2E (`noble ucm resolve`)
// ---------------------------------------------------------------------------

const PARETO_TARGET_ROOT: &str = "NobleUcmCliPareto.code_ok";
const PARETO_CODE_DEF: &str = "NobleUcmCliCode";
const PARETO_SYMBOL_NAME: &str = "ucm_cli_pareto_fn";

const PARETO_LEAN_BASE_SRC: &str = r#"
def ucmCliSem (xs : List UInt8) : Prop := xs = xs
theorem ucmCliSem_ok (xs : List UInt8) : ucmCliSem xs := rfl
def ucmCliAnchor : List UInt8 := [0x00, 0x01]
theorem ucmCliAnchor_ok : ucmCliSem ucmCliAnchor := ucmCliSem_ok ucmCliAnchor
"#;

struct CliParetoFixture {
    base_ndjson: String,
    checkpoint: BaseEnvCheckpoint,
    meaning_pin: [u8; 32],
    limits: KernelCheckLimits,
    next_in: u32,
    next_ie: u32,
    list_u8_ty_ie: u32,
    list_nil_u8_ie: u32,
    list_cons_u8_ie: u32,
    ofnat_u8_ie: u32,
    uint8_inst_ofnat_ie: u32,
    sem_ie: u32,
    sem_ok_ie: u32,
}

fn find_lean435_bin_dir() -> PathBuf {
    if let Ok(dir) = std::env::var("NOBLE_LEAN_BIN_DIR") {
        let p = PathBuf::from(dir);
        if p.join("lean").is_file() && p.join("leanexport").is_file() {
            return p;
        }
    }
    if let Ok(path_var) = std::env::var("PATH") {
        for entry in std::env::split_paths(&path_var) {
            if entry.join("lean").is_file() && entry.join("leanexport").is_file() {
                return entry;
            }
        }
    }
    if let Ok(entries) = fs::read_dir(Path::new("/nix").join("store")) {
        let mut candidates: Vec<PathBuf> = entries
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| {
                p.file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.ends_with("-noble-lean-release-4.35.0"))
            })
            .map(|p| p.join("bin"))
            .filter(|b| b.join("lean").is_file() && b.join("leanexport").is_file())
            .collect();
        candidates.sort();
        if let Some(found) = candidates.into_iter().next() {
            return found;
        }
    }
    panic!("Lean 4.35 not found");
}

fn cli_expected_stmt() -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app(
        OptionBNoStdExprAst::Const("ucmCliSem".to_string()),
        OptionBNoStdExprAst::Const(PARETO_CODE_DEF.to_string()),
    )
}

fn encode_cli_nld1(fix: &CliParetoFixture, code: &[u8]) -> Vec<u8> {
    let mut full = fix.base_ndjson.clone();
    let code_in = fix.next_in;
    let ns_in = fix.next_in + 1;
    let thm_in = fix.next_in + 2;
    full.push_str(&format!(
        "{{\"in\":{code_in},\"str\":{{\"pre\":0,\"str\":\"{PARETO_CODE_DEF}\"}}}}\n"
    ));
    full.push_str(&format!(
        "{{\"in\":{ns_in},\"str\":{{\"pre\":0,\"str\":\"NobleUcmCliPareto\"}}}}\n"
    ));
    full.push_str(&format!(
        "{{\"in\":{thm_in},\"str\":{{\"pre\":{ns_in},\"str\":\"code_ok\"}}}}\n"
    ));
    let mut next_ie = fix.next_ie;
    let mut tail_ie = fix.list_nil_u8_ie;
    for &b in code.iter().rev() {
        let lit_ie = next_ie;
        next_ie += 1;
        full.push_str(&format!("{{\"ie\":{lit_ie},\"natVal\":\"{b}\"}}\n"));
        let ofnat_lit = next_ie;
        next_ie += 1;
        full.push_str(&format!(
            "{{\"ie\":{ofnat_lit},\"app\":{{\"fn\":{},\"arg\":{lit_ie}}}}}\n",
            fix.ofnat_u8_ie
        ));
        let inst_lit = next_ie;
        next_ie += 1;
        full.push_str(&format!(
            "{{\"ie\":{inst_lit},\"app\":{{\"fn\":{},\"arg\":{lit_ie}}}}}\n",
            fix.uint8_inst_ofnat_ie
        ));
        let elem_ie = next_ie;
        next_ie += 1;
        full.push_str(&format!(
            "{{\"ie\":{elem_ie},\"app\":{{\"fn\":{ofnat_lit},\"arg\":{inst_lit}}}}}\n"
        ));
        let cons_elem = next_ie;
        next_ie += 1;
        full.push_str(&format!(
            "{{\"ie\":{cons_elem},\"app\":{{\"fn\":{},\"arg\":{elem_ie}}}}}\n",
            fix.list_cons_u8_ie
        ));
        let cons_full = next_ie;
        next_ie += 1;
        full.push_str(&format!(
            "{{\"ie\":{cons_full},\"app\":{{\"fn\":{cons_elem},\"arg\":{tail_ie}}}}}\n"
        ));
        tail_ie = cons_full;
    }
    let code_const_ie = next_ie;
    next_ie += 1;
    full.push_str(&format!(
        "{{\"ie\":{code_const_ie},\"const\":{{\"name\":{code_in},\"us\":[]}}}}\n"
    ));
    let thm_ty_ie = next_ie;
    next_ie += 1;
    full.push_str(&format!(
        "{{\"ie\":{thm_ty_ie},\"app\":{{\"fn\":{},\"arg\":{code_const_ie}}}}}\n",
        fix.sem_ie
    ));
    let thm_val_ie = next_ie;
    full.push_str(&format!(
        "{{\"ie\":{thm_val_ie},\"app\":{{\"fn\":{},\"arg\":{code_const_ie}}}}}\n",
        fix.sem_ok_ie
    ));
    full.push_str(&format!(
        "{{\"def\":{{\"name\":{code_in},\"type\":{},\"value\":{tail_ie},\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
        fix.list_u8_ty_ie
    ));
    full.push_str(&format!(
        "{{\"thm\":{{\"name\":{thm_in},\"type\":{thm_ty_ie},\"value\":{thm_val_ie},\"levelParams\":[]}}}}\n"
    ));
    encode_delta_from_text_export(
        &full,
        fix.checkpoint.base_decl_names(),
        fix.checkpoint.closure_blake3(),
    )
    .expect("encode NLD1")
}

fn cli_pareto_fixture() -> &'static CliParetoFixture {
    static FIX: OnceLock<CliParetoFixture> = OnceLock::new();
    FIX.get_or_init(|| {
        let bin_dir = find_lean435_bin_dir();
        let pid = std::process::id();
        let tmp_dir = std::env::temp_dir().join(format!("noble-ucm-cli-pareto-lean-{pid}"));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir).expect("mkdir");
        let lean_path = tmp_dir.join("UcmCliBase.lean");
        let olean_path = tmp_dir.join("UcmCliBase.olean");
        fs::write(&lean_path, PARETO_LEAN_BASE_SRC).expect("write lean");
        let path_env = format!(
            "{}:{}",
            bin_dir.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        let compile = Command::new(bin_dir.join("lean"))
            .env("PATH", &path_env)
            .env("LEAN_PATH", &tmp_dir)
            .arg("-R")
            .arg(&tmp_dir)
            .arg("-o")
            .arg(&olean_path)
            .arg(&lean_path)
            .output()
            .expect("lean");
        assert!(compile.status.success(), "lean failed");
        let export = Command::new(bin_dir.join("leanexport"))
            .env("PATH", &path_env)
            .env("LEAN_PATH", &tmp_dir)
            .arg("UcmCliBase")
            .arg("--")
            .arg("ucmCliAnchor_ok")
            .arg("ucmCliSem_ok")
            .output()
            .expect("leanexport");
        let _ = fs::remove_dir_all(&tmp_dir);
        assert!(export.status.success(), "leanexport failed");
        let mut base_ndjson = String::from_utf8(export.stdout).expect("utf8");
        if !base_ndjson.ends_with('\n') {
            base_ndjson.push('\n');
        }

        let mut max_in = 0u32;
        let mut max_ie = 0u32;
        let mut names: BTreeMap<u32, String> = BTreeMap::new();
        let mut apps: BTreeMap<u32, (u32, u32)> = BTreeMap::new();
        let mut consts: BTreeMap<u32, u32> = BTreeMap::new();
        let mut anchor_def: Option<(u32, u32)> = None;
        let mut anchor_thm_val: Option<u32> = None;
        for line in base_ndjson.lines() {
            let v: Value = serde_json::from_str(line).expect("ndjson");
            if let Some(id) = v.get("in").and_then(Value::as_u64) {
                let id = id as u32;
                max_in = max_in.max(id);
                if let Some(s) = v.get("str") {
                    let pre = s["pre"].as_u64().expect("pre") as u32;
                    let seg = s["str"].as_str().expect("str");
                    let full_name = if pre == 0 {
                        seg.to_string()
                    } else {
                        format!("{}.{seg}", names.get(&pre).map_or("", String::as_str))
                    };
                    names.insert(id, full_name);
                } else if let Some(n) = v.get("num") {
                    let pre = n["pre"].as_u64().expect("pre") as u32;
                    let num = n["i"].as_u64().expect("num");
                    let full_name = if pre == 0 {
                        num.to_string()
                    } else {
                        format!("{}.{num}", names.get(&pre).map_or("", String::as_str))
                    };
                    names.insert(id, full_name);
                }
            } else if let Some(id) = v.get("ie").and_then(Value::as_u64) {
                let id = id as u32;
                max_ie = max_ie.max(id);
                if let Some(app) = v.get("app") {
                    apps.insert(
                        id,
                        (
                            app["fn"].as_u64().expect("fn") as u32,
                            app["arg"].as_u64().expect("arg") as u32,
                        ),
                    );
                } else if let Some(c) = v.get("const") {
                    consts.insert(id, c["name"].as_u64().expect("cname") as u32);
                }
            } else if let Some(def) = v.get("def") {
                let nm_id = def["name"].as_u64().expect("name") as u32;
                if names.get(&nm_id).map(String::as_str) == Some("ucmCliAnchor") {
                    anchor_def = Some((
                        def["type"].as_u64().expect("ty") as u32,
                        def["value"].as_u64().expect("val") as u32,
                    ));
                }
            } else if let Some(thm) = v.get("thm") {
                let nm_id = thm["name"].as_u64().expect("name") as u32;
                if names.get(&nm_id).map(String::as_str) == Some("ucmCliAnchor_ok") {
                    anchor_thm_val = Some(thm["value"].as_u64().expect("val") as u32);
                }
            }
        }
        let (list_u8_ty_ie, anchor_val_ie) = anchor_def.expect("anchor");
        let (cons0_fn, tail1_ie) = apps[&anchor_val_ie];
        let (list_cons_u8_ie, elem0_ie) = apps[&cons0_fn];
        let (_, list_nil_u8_ie) = apps[&tail1_ie];
        let (ofnat_lit0_ie, inst_lit0_ie) = apps[&elem0_ie];
        let (ofnat_u8_ie, _) = apps[&ofnat_lit0_ie];
        let (uint8_inst_ofnat_ie, _) = apps[&inst_lit0_ie];
        let (sem_ok_ie, _) = apps[&anchor_thm_val.expect("anchor_ok")];
        let sem_ie = *consts
            .iter()
            .find(|(_, &nm)| names.get(&nm).map(String::as_str) == Some("ucmCliSem"))
            .expect("sem")
            .0;

        let limits = KernelCheckLimits {
            max_steps: 20_000_000,
            max_depth: 512,
            max_expr_nodes: 1_000_000,
            max_decls: 100_000,
        };
        let checkpoint = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            64 * 1024 * 1024,
            &limits,
        )
        .expect("checkpoint");
        let mut fix = CliParetoFixture {
            base_ndjson,
            checkpoint,
            meaning_pin: [0u8; 32],
            limits,
            next_in: max_in + 1,
            next_ie: max_ie + 1,
            list_u8_ty_ie,
            list_nil_u8_ie,
            list_cons_u8_ie,
            ofnat_u8_ie,
            uint8_inst_ofnat_ie,
            sem_ie,
            sem_ok_ie,
        };
        let spec_nld1 = encode_cli_nld1(&fix, &[]);
        fix.meaning_pin = derive_delta_meaning_closure_blake3(
            &fix.checkpoint,
            &spec_nld1,
            &cli_expected_stmt(),
            PARETO_CODE_DEF,
            ByteListLayout::FlatU8,
            limits,
        )
        .expect("meaning pin");
        fix
    })
}

fn build_cli_npkg(
    spec_id: &Blake3Hex32,
    tag: &str,
    isa: NpkgCoreIsaProfile,
    code_len: usize,
    stack_bound_bytes: u32,
) -> Vec<u8> {
    let fix = cli_pareto_fixture();
    let e_machine: u16 = match isa {
        NpkgCoreIsaProfile::Aarch64Neon => 183,
        NpkgCoreIsaProfile::X86_64Baseline
        | NpkgCoreIsaProfile::X86_64Avx2
        | NpkgCoreIsaProfile::X86_64Avx512Vl
        | NpkgCoreIsaProfile::Wasm32
        | NpkgCoreIsaProfile::Riscv64 => 62,
    };
    let mut code = Vec::with_capacity(code_len);
    let mut idx = 0u32;
    while code.len() < code_len {
        let h = blake3::hash(format!("cli:{tag}:{idx}").as_bytes());
        let rem = code_len - code.len();
        code.extend_from_slice(&h.as_bytes()[..rem.min(32)]);
        idx += 1;
    }
    let text_off = 4096usize;
    let mut elf = vec![0u8; text_off + code.len()];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes());
    elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&2u16.to_le_bytes());
    let p0 = 64usize;
    elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&176u64.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&176u64.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    let p1 = p0 + 56;
    let clen = code.len() as u64;
    elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    elf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    elf[text_off..text_off + code.len()].copy_from_slice(&code);

    let nld1 = encode_cli_nld1(fix, &code);
    let sym = NpkgV3BuildSymbol {
        name: PARETO_SYMBOL_NAME,
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes,
        isa_profile: isa,
        spec_id: *spec_id.as_bytes(),
        target_root: PARETO_TARGET_ROOT,
        nld1_bytes: &nld1,
    };
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id: *blake3::hash(format!("cc:{tag}").as_bytes()).as_bytes(),
        abi_id: *blake3::hash(format!("aa:{tag}").as_bytes()).as_bytes(),
        metadata_bytes: tag.as_bytes(),
        exec_text_bytes: &code,
        payload_bytes: &elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build npkg")
}

fn insert_admitted_on_disk(
    sharded: &mut ShardedDiskBlobStore,
    pareto_root: Option<&Blake3Hex32>,
    spec_id: &Blake3Hex32,
    tag: &str,
    isa: NpkgCoreIsaProfile,
    code_len: usize,
    stack_bytes: u32,
    step_bound: u64,
    ct_level: u8,
) -> (Blake3Hex32, Blake3Hex32) {
    let fix = cli_pareto_fixture();
    let npkg = build_cli_npkg(spec_id, tag, isa, code_len, stack_bytes);
    let view = verify_npkg_v3_structural_bytes(&npkg).expect("parse");
    let npkg_digest = Blake3Hex32::of_bytes(&npkg);
    let proof_digest = Blake3Hex32::from_bytes(*view.proof_table_blake3());
    sharded
        .put_blob_verified(&npkg_digest, &npkg)
        .expect("put npkg");
    sharded
        .put_blob_verified(&proof_digest, view.proof_table_slice())
        .expect("put proof");

    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*view.spec_id()),
        expected_exec_text_blake3: Some(*view.exec_text_blake3()),
        expected_artifact_blake3: Some(*view.artifact_blake3()),
    };
    let key = (isa.as_str().to_string(), PARETO_SYMBOL_NAME.to_string());
    let mut expected_statements = BTreeMap::new();
    expected_statements.insert(key.clone(), cli_expected_stmt());
    let mut symbol_bindings = BTreeMap::new();
    symbol_bindings.insert(
        key,
        DeltaCodeBinding {
            code_def: PARETO_CODE_DEF.to_string(),
            code_layout: ByteListLayout::FlatU8,
            meaning_closure_blake3: fix.meaning_pin,
        },
    );
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fix.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &expected_statements,
        symbol_bindings: &symbol_bindings,
        limits: fix.limits,
    };
    let admitted = verify_npkg_v3_and_admit(&npkg, &auth, &policy).expect("admit");
    let cand = AdmittedParetoCandidate::from_npkg_v3_admitted(
        &admitted,
        &npkg,
        ParetoCandidateMetrics {
            step_bound,
            ct_level,
            dep_cut_mask: 0,
        },
    )
    .expect("mint admitted");
    let receipt = insert_pareto_candidate(sharded, pareto_root, cand).expect("insert pareto");
    (receipt.new_pareto_root().clone(), npkg_digest)
}

#[test]
fn cli_ucm_resolve_multi_isa_budgets_and_require_proof_admitted_gate() {
    let tmp = TempDirGuard::create("resolve-cli");
    let store_dir = tmp.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");

    let leaf_f = tmp.path().join("kernel.nssa");
    fs::write(&leaf_f, NSSA_LEAF_V1).expect("write kernel");

    let spec_id = Blake3Hex32::of_bytes(b"spec:cli_multi_isa_kernel");
    let spec_hex = spec_id.to_hex();

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let add = run_ucm_json_ok(&[
        "add",
        leaf_f.to_str().expect("utf8"),
        "--as",
        "crypto.kernel",
        "--store",
        store_s,
        "--spec-id",
        &spec_hex,
        "--json",
    ]);
    let dag_root = add["dag_root"].as_str().expect("dag_root").to_string();

    // Populate Pareto frontiers in the exact same store via ShardedDiskBlobStore + AtomicWorldRootRef.
    let mut sharded = ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("open sharded");
    let world_ref = AtomicWorldRootRef::open(store_dir.clone()).expect("open world ref");
    let (r1, npkg_x86_fast) = insert_admitted_on_disk(
        &mut sharded,
        None,
        &spec_id,
        "base_fast",
        NpkgCoreIsaProfile::X86_64Baseline,
        32,
        256,
        50,
        1,
    );
    let (r2, npkg_x86_ct2) = insert_admitted_on_disk(
        &mut sharded,
        Some(&r1),
        &spec_id,
        "base_ct2",
        NpkgCoreIsaProfile::X86_64Baseline,
        16,
        64,
        110,
        2,
    );
    let (r3, npkg_avx512) = insert_admitted_on_disk(
        &mut sharded,
        Some(&r2),
        &spec_id,
        "avx512",
        NpkgCoreIsaProfile::X86_64Avx512Vl,
        48,
        128,
        12,
        2,
    );
    let (r4, npkg_arm64) = insert_admitted_on_disk(
        &mut sharded,
        Some(&r3),
        &spec_id,
        "arm64",
        NpkgCoreIsaProfile::Aarch64Neon,
        24,
        96,
        35,
        1,
    );

    // Insert StructuralUnadmitted candidate on x86_64-avx2.
    let avx2_npkg = build_cli_npkg(&spec_id, "avx2_raw", NpkgCoreIsaProfile::X86_64Avx2, 16, 32);
    let avx2_view = verify_npkg_v3_structural_bytes(&avx2_npkg).expect("parse avx2");
    let avx2_digest = Blake3Hex32::of_bytes(&avx2_npkg);
    let avx2_proof = Blake3Hex32::from_bytes(*avx2_view.proof_table_blake3());
    sharded
        .put_blob_verified(&avx2_digest, &avx2_npkg)
        .expect("put avx2 npkg");
    sharded
        .put_blob_verified(&avx2_proof, avx2_view.proof_table_slice())
        .expect("put avx2 proof");
    let cas_node =
        StoreCasNode::from_npkg_v3_structural_unadmitted(&avx2_npkg, vec![], &[0u64]).expect("cas");
    let unadmitted_cand = ParetoCandidate::from_store_cas_node_unadmitted(
        &cas_node,
        &avx2_npkg,
        ParetoCandidateMetrics {
            step_bound: 25,
            ct_level: 1,
            dep_cut_mask: 0,
        },
    )
    .expect("unadmitted cand");
    let pareto_root = insert_pareto_candidate_unadmitted(&mut sharded, Some(&r4), unadmitted_cand)
        .expect("insert avx2 unadmitted")
        .new_pareto_root()
        .clone();

    let world = commit_world_root(
        &mut sharded,
        WorldRootCommitInput::genesis(None, Some(pareto_root), None, None),
    )
    .expect("commit world");
    world_ref.compare_and_swap(None, &world).expect("cas world");

    // 1. x86_64_baseline with generous stack -> picks fast 50-step candidate.
    let res1 = run_ucm_json_ok(&[
        "resolve",
        "crypto.kernel",
        "--store",
        store_s,
        "--isa",
        "x86_64_baseline",
        "--max-stack",
        "512",
        "--max-steps",
        "80",
        "--ct",
        "1",
        "--require-proof-admitted",
        "--json",
    ]);
    assert_eq!(res1["schema"].as_str(), Some(UCM_RESOLVE_SCHEMA_V1));
    assert_eq!(res1["execution_admitted"].as_bool(), Some(false));
    assert_eq!(res1["proof_admitted"].as_bool(), Some(true));
    assert_eq!(res1["admission_tier"].as_str(), Some("proof_admitted"));
    assert_eq!(res1["frontier_size"].as_u64(), Some(2));
    assert_eq!(
        res1["candidate"]["npkg_blob_blake3"].as_str(),
        Some(npkg_x86_fast.to_hex().as_str())
    );

    // 2. x86_64_baseline with --max-stack 64 --ct 2 -> picks small-stack ct=2 candidate.
    let res2 = run_ucm_json_ok(&[
        "resolve",
        "crypto.kernel",
        "--store",
        store_s,
        "--isa",
        "x86_64_baseline",
        "--max-stack",
        "64",
        "--ct",
        "2",
        "--require-proof-admitted",
        "--json",
    ]);
    assert_eq!(
        res2["candidate"]["npkg_blob_blake3"].as_str(),
        Some(npkg_x86_ct2.to_hex().as_str())
    );

    // 3. Resolve by #hash_prefix on x86_64_avx512 with tight step budget!
    let hash_sel = format!("#{}", &dag_root[..10]);
    let res_avx = run_ucm_json_ok(&[
        "resolve",
        &hash_sel,
        "--store",
        store_s,
        "--isa",
        "x86_64_avx512",
        "--max-steps",
        "20",
        "--require-proof-admitted",
        "--json",
    ]);
    assert_eq!(res_avx["isa"].as_str(), Some("x86_64-avx512vl"));
    assert_eq!(
        res_avx["candidate"]["npkg_blob_blake3"].as_str(),
        Some(npkg_avx512.to_hex().as_str())
    );

    // 4. Resolve on aarch64 alias.
    let res_arm = run_ucm_json_ok(&[
        "resolve",
        "crypto.kernel",
        "--store",
        store_s,
        "--isa",
        "aarch64",
        "--json",
    ]);
    assert_eq!(res_arm["isa"].as_str(), Some("aarch64-neon"));
    assert_eq!(
        res_arm["candidate"]["npkg_blob_blake3"].as_str(),
        Some(npkg_arm64.to_hex().as_str())
    );

    // 5. P1-5: x86_64_avx2 FAILS CLOSED BY DEFAULT (no flag needed!) with E_UCM_PARETO_UNADMITTED.
    let avx2_default_fail = run_ucm(&[
        "resolve",
        "crypto.kernel",
        "--store",
        store_s,
        "--isa",
        "x86_64_avx2",
        "--json",
    ]);
    assert!(
        !avx2_default_fail.status.success(),
        "default resolve MUST fail closed on StructuralUnadmitted"
    );
    assert!(
        String::from_utf8_lossy(&avx2_default_fail.stderr).contains(E_UCM_PARETO_UNADMITTED),
        "stderr={}",
        String::from_utf8_lossy(&avx2_default_fail.stderr)
    );

    // Explicit --require-proof-admitted synonym also fails closed.
    let avx2_fail = run_ucm(&[
        "resolve",
        "crypto.kernel",
        "--store",
        store_s,
        "--isa",
        "x86_64_avx2",
        "--require-proof-admitted",
        "--json",
    ]);
    assert!(!avx2_fail.status.success());
    assert!(
        String::from_utf8_lossy(&avx2_fail.stderr).contains(E_UCM_PARETO_UNADMITTED),
        "stderr={}",
        String::from_utf8_lossy(&avx2_fail.stderr)
    );

    // Combining --allow-unadmitted-diagnostic and --require-proof-admitted fails closed.
    let conflict_out = run_ucm(&[
        "resolve",
        "crypto.kernel",
        "--store",
        store_s,
        "--isa",
        "x86_64_avx2",
        "--allow-unadmitted-diagnostic",
        "--require-proof-admitted",
        "--json",
    ]);
    assert!(!conflict_out.status.success());
    assert!(
        String::from_utf8_lossy(&conflict_out.stderr).contains(E_NUCM_USAGE),
        "stderr={}",
        String::from_utf8_lossy(&conflict_out.stderr)
    );

    // 6. With explicit --allow-unadmitted-diagnostic, candidate MUST be null and unadmitted goes
    //    strictly into unadmitted_fallback!
    let avx2_diag = run_ucm_json_ok(&[
        "resolve",
        "crypto.kernel",
        "--store",
        store_s,
        "--isa",
        "x86_64_avx2",
        "--allow-unadmitted-diagnostic",
        "--json",
    ]);
    assert_eq!(avx2_diag["proof_admitted"].as_bool(), Some(false));
    assert_eq!(
        avx2_diag["admission_tier"].as_str(),
        Some("structural_unadmitted")
    );
    assert_eq!(avx2_diag["execution_admitted"].as_bool(), Some(false));
    assert!(
        avx2_diag["candidate"].is_null(),
        "unadmitted candidate MUST NOT appear in `candidate`: {avx2_diag}"
    );
    assert_eq!(
        avx2_diag["unadmitted_fallback"]["npkg_blob_blake3"].as_str(),
        Some(avx2_digest.to_hex().as_str())
    );

    // 7. Impossible step budget fails closed with E_UCM_PARETO_NO_CANDIDATE.
    let step_fail = run_ucm(&[
        "resolve",
        "crypto.kernel",
        "--store",
        store_s,
        "--isa",
        "x86_64_baseline",
        "--max-steps",
        "5",
        "--json",
    ]);
    assert!(!step_fail.status.success());
    assert!(
        String::from_utf8_lossy(&step_fail.stderr).contains(E_UCM_PARETO_NO_CANDIDATE),
        "stderr={}",
        String::from_utf8_lossy(&step_fail.stderr)
    );
}

// ---------------------------------------------------------------------------
// P1-3 & P1-4: Real Multi-Hop & Diamond `call_sw` `.nssa` NFD1 Rewrite CLI E2E
// ---------------------------------------------------------------------------

struct TestSwResolver {
    by_hash: BTreeMap<String, ResolvedSwTarget>,
}

impl CalleeLookup for TestSwResolver {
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
        let Some(template) = self.by_hash.get(sel) else {
            return Err(AstError::new("E_SW_CALLEE_UNKNOWN_HASH", sel.to_string()));
        };
        match template.clone() {
            ResolvedSwTarget::V1Callee(mut c) => {
                assert_eq!(c.arity, expected_arity);
                c.callee_idx = callee_idx;
                Ok(ResolvedSwTarget::V1Callee(c))
            }
            ResolvedSwTarget::V2Import(mut imp) => {
                assert_eq!(imp.arity, expected_arity);
                imp.callee_idx = callee_idx;
                Ok(ResolvedSwTarget::V2Import(imp))
            }
        }
    }
}

fn lower_and_store_sw_nssa(
    store: &mut LocalOfflineStore,
    src: &str,
    resolver: &TestSwResolver,
    callee_roots: Vec<Blake3Hex32>,
    npkg: Option<Blake3Hex32>,
) -> (TermBinding, Blake3Hex, Blake3Hex) {
    let prog = parse_store_world_ssa_with_resolver(src, resolver).expect("parse call_sw .nssa");
    let sig = compute_program_signature_digest(&prog);
    let arena = FlatDagArena::from_store_world_prog(&prog).expect("lower NFD1");
    let receipt = put_flat_dag(store, &arena).expect("put NFD1");
    let dag_blob = receipt.wire_blob_blake3().clone();
    let dag_root = Blake3Hex32::from_bytes(*receipt.root_digest().as_bytes());
    let ssa_hex = Blake3Hex::parse(prog.ssa_blake3()).expect("valid ssa hex");
    let raw_hex = Blake3Hex::from_digest_bytes(dag_blob.as_bytes());
    let mut sorted_callees = callee_roots;
    sorted_callees.sort();
    sorted_callees.dedup();
    let binding = TermBinding {
        dag_blob,
        dag_root,
        signature_digest: sig,
        spec_id: None,
        npkg_v3_blob: npkg,
        callee_roots: sorted_callees,
        doc_summary: format!("fn {}", prog.fn_name()),
    };
    (binding, ssa_hex, raw_hex)
}

#[test]
fn cli_propagate_rewrites_real_multihop_and_diamond_call_sw_nfd1_dags_v1_and_v2() {
    let tmp = TempDirGuard::create("call-sw-nfd1");
    let store_dir = tmp.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");

    let mut store = LocalOfflineStore::open(store_dir.clone()).expect("open store");
    let empty_res = TestSwResolver {
        by_hash: BTreeMap::new(),
    };

    // 1. Leaf v1 and leaf v2 (real StoreWorld .nssa)
    let (leaf_v1, leaf_v1_ssa, leaf_v1_raw) = lower_and_store_sw_nssa(
        &mut store,
        NSSA_LEAF_V1,
        &empty_res,
        vec![],
        None,
    );
    let (leaf_v2, _leaf_v2_ssa, _leaf_v2_raw) = lower_and_store_sw_nssa(
        &mut store,
        NSSA_LEAF_V2,
        &empty_res,
        vec![],
        None,
    );

    // 2. Diamond callers mid_b (V1Callee call_sw) and mid_c (V2Import call_sw) calling leaf_v1
    let mut mid_res = TestSwResolver {
        by_hash: BTreeMap::new(),
    };
    mid_res.by_hash.insert(
        leaf_v1_raw.as_str().to_string(),
        ResolvedSwTarget::V1Callee(ResolvedSwCallee {
            callee_idx: 0,
            depth: 0,
            arity: 2,
            static_stack_bytes: 32,
            canonical_name: "leaf_v1".to_string(),
            ssa_blake3: leaf_v1_ssa.clone(),
            raw_text_blake3: leaf_v1_raw.clone(),
            entry_pre: StoreWorldEntryPre::default(),
        }),
    );
    mid_res.by_hash.insert(
        leaf_v1.dag_root.to_hex(),
        ResolvedSwTarget::V2Import(ResolvedSwImport {
            callee_idx: 0,
            depth: 0,
            arity: 2,
            static_stack_bytes: 32,
            diagnostic_label: "leaf_imp".to_string(),
            import_id_hex: Blake3Hex::from_digest_bytes(leaf_v1.dag_root.as_bytes()),
            entry_pre: StoreWorldEntryPre::default(),
        }),
    );

    let mid_b_src = format!(
        "fn mid_b(%a: i64, %b: i64) -> i64 {{\n  %t = call_sw @leaf_v1#{}(%a, %b)\n  %r = i64.add %t, %a\n  ret %r\n}}\n",
        leaf_v1_raw.as_str()
    );
    let (mid_b, mid_b_ssa, mid_b_raw) = lower_and_store_sw_nssa(
        &mut store,
        &mid_b_src,
        &mid_res,
        vec![leaf_v1.dag_root.clone()],
        Some(Blake3Hex32::of_bytes(b"stale_mid_b_npkg")),
    );

    let mid_c_src = format!(
        "fn mid_c(%a: i64, %b: i64) -> i64 {{\n  %t = call_sw @leaf_imp#{}(%a, %b)\n  %r = i64.mul %t, %b\n  ret %r\n}}\n",
        leaf_v1.dag_root.to_hex()
    );
    let (mid_c, mid_c_ssa, mid_c_raw) = lower_and_store_sw_nssa(
        &mut store,
        &mid_c_src,
        &mid_res,
        vec![leaf_v1.dag_root.clone()],
        Some(Blake3Hex32::of_bytes(b"stale_mid_c_npkg")),
    );

    // 3. Top diamond caller invoking BOTH mid_b (V1Callee) AND mid_c (V2Import)!
    let mut top_res = TestSwResolver {
        by_hash: BTreeMap::new(),
    };
    top_res.by_hash.insert(
        mid_b_raw.as_str().to_string(),
        ResolvedSwTarget::V1Callee(ResolvedSwCallee {
            callee_idx: 0,
            depth: 1,
            arity: 2,
            static_stack_bytes: 64,
            canonical_name: "mid_b".to_string(),
            ssa_blake3: mid_b_ssa,
            raw_text_blake3: mid_b_raw.clone(),
            entry_pre: StoreWorldEntryPre::default(),
        }),
    );
    top_res.by_hash.insert(
        mid_c_raw.as_str().to_string(),
        ResolvedSwTarget::V2Import(ResolvedSwImport {
            callee_idx: 1,
            depth: 1,
            arity: 2,
            static_stack_bytes: 64,
            diagnostic_label: "mid_c".to_string(),
            import_id_hex: mid_c_raw.clone(),
            entry_pre: StoreWorldEntryPre::default(),
        }),
    );
    let _ = mid_c_ssa;

    let top_src = format!(
        "fn top_diamond(%a: i64, %b: i64) -> i64 {{\n  %x = call_sw @mid_b#{}(%a, %b)\n  %y = call_sw @mid_c#{}(%a, %b)\n  %z = i64.add %x, %y\n  ret %z\n}}\n",
        mid_b_raw.as_str(),
        mid_c_raw.as_str()
    );
    let (top, _top_ssa, _top_raw) = lower_and_store_sw_nssa(
        &mut store,
        &top_src,
        &top_res,
        vec![mid_b.dag_root.clone(), mid_c.dag_root.clone()],
        Some(Blake3Hex32::of_bytes(b"stale_top_npkg")),
    );

    // 4. Persist parent snapshot with leaf_v1, then update math.leaf -> leaf_v2 so leaf_v1 only
    //    exists in parent_snapshot (directly exercising Bug #2 parent ancestry walk!).
    let s0 = NamespaceSnapshot::empty();
    let s1 = add_term(&s0, &UcmPath::parse("sw.leaf").expect("p"), leaf_v1).expect("add leaf");
    let s2 = add_term(&s1, &UcmPath::parse("sw.mid_b").expect("p"), mid_b.clone()).expect("add b");
    let s3 = add_term(&s2, &UcmPath::parse("sw.mid_c").expect("p"), mid_c.clone()).expect("add c");
    let s4 = add_term(&s3, &UcmPath::parse("sw.top").expect("p"), top.clone()).expect("add top");
    let _parent_head = put_snapshot(&mut store, &s4).expect("persist parent s4");

    let (s5, _patch) =
        update_term(&s4, &UcmPath::parse("sw.leaf").expect("p"), leaf_v2).expect("update leaf");
    let s5_head = put_snapshot(&mut store, &s5).expect("persist s5");
    commit_branch_head_cas(&store_dir, "main", None, &s5_head).expect("commit main");

    // 5. Dry-run MUST rewrite NFD1 across mid_b, mid_c, AND top in-memory without writing blobs!
    let dry = run_ucm_json_ok(&["propagate", "--store", store_s, "--dry-run", "--json"]);
    let dry_recs = dry["rewritten_terms"].as_array().expect("rewritten_terms");
    assert_eq!(dry_recs.len(), 3);
    for rec in dry_recs {
        assert_eq!(
            rec["nfd1_rewritten"].as_bool(),
            Some(true),
            "dry-run must rewrite NFD1 for `{}`: {rec}",
            rec["path"]
        );
        assert_ne!(rec["old_dag_root"], rec["new_dag_root"]);
        assert_eq!(rec["cleared_stale_npkg"].as_bool(), Some(true));
    }
    let dry_top = dry_recs
        .iter()
        .find(|r| r["path"].as_str() == Some("sw.top"))
        .expect("sw.top in dry-run");
    assert_eq!(
        dry_top["rewritten_callees"].as_array().expect("pairs").len(),
        2,
        "diamond top must rewrite BOTH mid_b and mid_c in one pass"
    );

    // 6. Live propagate persists rewritten NFD1 DAGs and clears stale .npkg v3!
    let live = run_ucm_json_ok(&["propagate", "--store", store_s, "--json"]);
    let live_recs = live["rewritten_terms"].as_array().expect("rewritten_terms");
    assert_eq!(live_recs.len(), 3);
    for rec in live_recs {
        assert_eq!(rec["nfd1_rewritten"].as_bool(), Some(true));
        assert_ne!(rec["old_dag_root"], rec["new_dag_root"]);
    }
    let new_head =
        Blake3Hex32::parse_hex(live["snapshot_digest"].as_str().expect("digest")).expect("hex");
    let after = get_snapshot(&store, &new_head).expect("load propagated snapshot");
    assert_ne!(after.terms["sw.mid_b"].dag_root, mid_b.dag_root);
    assert_ne!(after.terms["sw.mid_c"].dag_root, mid_c.dag_root);
    assert_ne!(after.terms["sw.top"].dag_root, top.dag_root);
    assert_eq!(after.terms["sw.top"].npkg_v3_blob, None);

    // Verify `noble ucm view sw.top` projects the rewritten multi-hop NFD1 cleanly!
    let view_top = run_ucm_json_ok(&["view", "sw.top", "--store", store_s, "--json"]);
    assert_eq!(view_top["ok"].as_bool(), Some(true));
    let rendered = view_top["rendered"].as_str().expect("rendered");
    assert!(
        rendered.contains("call_sw"),
        "rewritten top NFD1 view must preserve call_sw: {rendered}"
    );
}

#[test]
fn cli_equiv_register_supports_standalone_sharded_store_and_fails_closed_on_corrupt_branch() {
    // 1. P2-1: Standalone sharded merkle_world store (ONLY <store>/blobs, NO UCM branch/slots dirs)
    let tmp_standalone = TempDirGuard::create("equiv-standalone");
    let store_dir = tmp_standalone.path().join("world-only");
    let store_s = store_dir.to_str().expect("utf8");
    let mut sharded = ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("open blobs");
    let proof_bytes = b"standalone-merkle-world-equiv-blob";
    let proof_digest = Blake3Hex32::of_bytes(proof_bytes);
    sharded
        .put_blob_verified(&proof_digest, proof_bytes)
        .expect("put proof blob");

    let lhs_hex = Blake3Hex32::of_bytes(b"standalone_lhs").to_hex();
    let rhs_hex = Blake3Hex32::of_bytes(b"standalone_rhs").to_hex();
    let proof_hex = proof_digest.to_hex();
    let eq = run_ucm_json_ok(&[
        "equiv-register",
        "--lhs",
        &lhs_hex,
        "--rhs",
        &rhs_hex,
        "--proof-blob",
        &proof_hex,
        "--store",
        store_s,
        "--json",
    ]);
    assert_eq!(eq["schema"].as_str(), Some(UCM_EQUIV_REGISTER_SCHEMA_V1));
    assert_eq!(eq["no_op"].as_bool(), Some(false));
    assert_eq!(eq["world_generation"].as_u64(), Some(1));
    assert!(!store_dir.join("ucm-branches").exists());

    // 2. P2-1: Corrupt branch head when --lhs is a UCM path MUST fail closed (never swallowed by .ok()).
    let tmp_corrupt = TempDirGuard::create("equiv-corrupt-branch");
    let c_store = tmp_corrupt.path().join("store");
    let c_store_s = c_store.to_str().expect("utf8");
    let _ = run_ucm_json_ok(&["init", "--store", c_store_s, "--json"]);
    fs::write(c_store.join("ucm-branches").join("main.head"), b"not-a-valid-hex-digest\n")
        .expect("corrupt main.head");
    let corrupt_out = run_ucm(&[
        "equiv-register",
        "--lhs",
        "math.leaf",
        "--rhs",
        &rhs_hex,
        "--proof-blob",
        &proof_hex,
        "--store",
        c_store_s,
        "--json",
    ]);
    assert!(!corrupt_out.status.success());
    let stderr = String::from_utf8_lossy(&corrupt_out.stderr);
    assert!(
        stderr.contains(E_NUCM_STORE),
        "corrupt branch head must surface {E_NUCM_STORE}, got: {stderr}"
    );
}

#[test]
fn cli_propagate_and_equiv_register_fail_closed_on_nonexistent_store_without_mkdir() {
    let tmp = TempDirGuard::create("nonexistent-store-no-mkdir");

    // 1. Live `noble ucm propagate` against a nonexistent `--store` typo must fail closed AND
    //    leave the target directory absent on disk.
    let prop_missing = tmp.path().join("typo-propagate-store");
    let prop_missing_s = prop_missing.to_str().expect("utf8");
    assert!(!prop_missing.exists());
    let prop_out = run_ucm(&["propagate", "--store", prop_missing_s, "--json"]);
    assert!(!prop_out.status.success());
    assert!(
        String::from_utf8_lossy(&prop_out.stderr).contains(E_NUCM_STORE),
        "expected {E_NUCM_STORE}, got: {}",
        String::from_utf8_lossy(&prop_out.stderr)
    );
    assert!(
        !prop_missing.exists(),
        "propagate must never mkdir nonexistent `--store` path"
    );

    // 2. `noble ucm equiv-register` with hex digests against a nonexistent `--store` typo must
    //    fail closed AND leave the target directory absent on disk.
    let eq_missing = tmp.path().join("typo-equiv-store");
    let eq_missing_s = eq_missing.to_str().expect("utf8");
    assert!(!eq_missing.exists());
    let lhs_hex = Blake3Hex32::of_bytes(b"missing_store_lhs").to_hex();
    let rhs_hex = Blake3Hex32::of_bytes(b"missing_store_rhs").to_hex();
    let proof_hex = Blake3Hex32::of_bytes(b"missing_store_proof").to_hex();
    let eq_out = run_ucm(&[
        "equiv-register",
        "--lhs",
        &lhs_hex,
        "--rhs",
        &rhs_hex,
        "--proof-blob",
        &proof_hex,
        "--store",
        eq_missing_s,
        "--json",
    ]);
    assert!(!eq_out.status.success());
    assert!(
        !eq_missing.exists(),
        "equiv-register must never mkdir nonexistent `--store` path"
    );

    // 3. `noble ucm equiv-register` with a UCM path against a nonexistent `--store` typo must
    //    also fail closed without creating any directory.
    let eq_path_missing = tmp.path().join("typo-equiv-path-store");
    let eq_path_missing_s = eq_path_missing.to_str().expect("utf8");
    assert!(!eq_path_missing.exists());
    let eq_path_out = run_ucm(&[
        "equiv-register",
        "--lhs",
        "math.leaf",
        "--rhs",
        &rhs_hex,
        "--proof-blob",
        &proof_hex,
        "--store",
        eq_path_missing_s,
        "--json",
    ]);
    assert!(!eq_path_out.status.success());
    assert!(
        !eq_path_missing.exists(),
        "equiv-register with UCM path must never mkdir nonexistent `--store` path"
    );
}
