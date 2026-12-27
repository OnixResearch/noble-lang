#![forbid(unsafe_code)]
//! E2E integration tests for the Unison-style `noble dag` CLI (`encode`, `inspect`, `diff`)
//! backed by `noble_verify_ext::flat_ssa_dag::FlatDagArena` (`NFD1`).

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_ssa_ast::{
    ast::{
        Blake3Hex, ScalarBinOp, StoreWorldEntryPre, StoreWorldStmt, WritableTableExtent,
        MAX_SW_NESTING_DEPTH,
    },
    builtins::BuiltinCalleeResolver,
    parser::parse_store_world_ssa_with_resolver,
};
use noble_store_core::flat_dag_store::{E_FLAT_DAG_BLOB_NOT_FOUND, E_FLAT_DAG_ROOT_MISMATCH};
use noble_tools::dag_cli::{
    view_nfd1_bytes, DAG_DIFF_SCHEMA_V1, DAG_ENCODE_SCHEMA_V1, DAG_INSPECT_SCHEMA_V1,
    DAG_STORE_GET_SCHEMA_V1, DAG_STORE_PUT_SCHEMA_V1, DAG_VIEW_SCHEMA_V1, E_NDAG_DIFF_MISMATCH,
    E_NDAG_IO, E_NDAG_STORE, E_NDAG_USAGE,
};
use noble_tools::nfd1_view::{
    render_canon_refine_pred_as_nssa, render_store_world_prog_as_nssa, DagViewStyle,
    E_NFD1_VIEW_INVALID_FN_NAME, E_NFD1_VIEW_INVALID_PROG, E_NFD1_VIEW_INVALID_STYLE,
    E_NFD1_VIEW_UNSUPPORTED_ROOT,
};
use noble_tools::view::NON_AUTHORITATIVE_VIEW_BANNER_PREFIX;
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_ext::{
    flat_ssa_dag::{
        count_store_world_stmt_tree_nodes, FlatDagArena, ReconstructedStoreWorldProg,
        E_FLAT_DAG_DIGEST_MISMATCH, E_FLAT_DAG_MAGIC, E_FLAT_DAG_TRUNCATED, FLAT_DAG_WIRE_MAGIC,
        MAX_FLAT_DAG_BYTES,
    },
    recipe::alpha_rename_nssa_ident,
    refinement_types::{
        canonicalize_pred_with_binder, parse_refine_pred, parse_refined_type_ref, CanonCmpOp,
        CanonFieldBase, CanonRefineExpr, CanonRefinePred, RefineBaseType, RefinePrimType,
    },
};
use serde_json::Value;

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn noble_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble"))
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-dag-cli-e2e-{}-{}-{}",
            label,
            std::process::id(),
            id
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp test dir");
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

#[test]
fn noble_dag_encode_and_inspect_real_nssa_kernels_match_flat_dag_arena() {
    let root = repo_root();
    let dir = TempDirGuard::create("encode-inspect");
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();

    for (idx, rel) in [
        "kernels/os/os_linear_ring.nssa",
        "kernels/os/os_kv_engine.nssa",
    ]
    .iter()
    .enumerate()
    {
        let kernel_path = root.join(rel);
        let nssa_src = fs::read_to_string(&kernel_path).expect("read real .nssa kernel");
        let prog = parse_store_world_ssa_with_resolver(&nssa_src, &resolver)
            .expect("parse real .nssa kernel");
        let expected_arena = FlatDagArena::from_store_world_prog(&prog).expect("lower to flat DAG");
        let expected_wire = expected_arena.encode_nfd1().expect("encode expected NFD1");
        let expected_wire_b3 = encode_hex(blake3::hash(&expected_wire).as_bytes());
        let expected_root_digest = expected_arena.root_digest().to_hex().as_str().to_string();
        let expected_tree_nodes = count_store_world_stmt_tree_nodes(prog.body());

        let out_nfd1 = dir.path().join(format!("kernel_{idx}.nfd1"));
        let enc_out = Command::new(noble_bin())
            .args(["dag", "encode"])
            .arg(&kernel_path)
            .args(["--out"])
            .arg(&out_nfd1)
            .arg("--json")
            .output()
            .expect("run noble dag encode");
        assert!(
            enc_out.status.success(),
            "noble dag encode failed on {rel}: {}",
            String::from_utf8_lossy(&enc_out.stderr)
        );
        let enc_json: Value =
            serde_json::from_slice(&enc_out.stdout).expect("parse encode JSON output");
        assert_eq!(enc_json["schema"], DAG_ENCODE_SCHEMA_V1);
        assert_eq!(enc_json["ok"], true);
        assert_eq!(enc_json["format"], "NFD1");
        assert_eq!(enc_json["execution_admitted"], false);
        assert_eq!(enc_json["root_digest"], expected_root_digest);
        assert_eq!(enc_json["wire_blake3"], expected_wire_b3);
        assert_eq!(enc_json["wire_bytes"], expected_wire.len());
        assert_eq!(enc_json["node_count"], expected_arena.node_count());
        assert_eq!(enc_json["tree_node_count"], expected_tree_nodes);
        assert_eq!(enc_json["ssa_blake3"], prog.ssa_blake3());

        let written_bytes = fs::read(&out_nfd1).expect("read written .nfd1");
        assert!(written_bytes.starts_with(FLAT_DAG_WIRE_MAGIC));
        assert_eq!(written_bytes, expected_wire);

        // `noble dag inspect --json` must report exact parity for StoreWorldProgRoot.
        let ins_out = Command::new(noble_bin())
            .args(["dag", "inspect"])
            .arg(&out_nfd1)
            .arg("--json")
            .output()
            .expect("run noble dag inspect --json");
        assert!(
            ins_out.status.success(),
            "noble dag inspect failed: {}",
            String::from_utf8_lossy(&ins_out.stderr)
        );
        let ins_json: Value =
            serde_json::from_slice(&ins_out.stdout).expect("parse inspect JSON output");
        assert_eq!(ins_json["schema"], DAG_INSPECT_SCHEMA_V1);
        assert_eq!(ins_json["ok"], true);
        assert_eq!(ins_json["format"], "NFD1");
        assert_eq!(ins_json["execution_admitted"], false);
        assert_eq!(ins_json["root_kind"], "StoreWorldProgRoot");
        assert_eq!(ins_json["root_digest"], expected_root_digest);
        assert_eq!(ins_json["wire_blake3"], expected_wire_b3);
        assert_eq!(ins_json["wire_bytes"], expected_wire.len());
        assert_eq!(ins_json["node_count"], expected_arena.node_count());
        assert_eq!(ins_json["canonical_ssa_blake3"], prog.ssa_blake3());
        assert_eq!(ins_json["tree_node_count"], expected_tree_nodes);

        // Human-readable text mode also succeeds and renders root_digest + canonical_ssa_b3.
        let ins_text = Command::new(noble_bin())
            .args(["dag", "inspect"])
            .arg(&out_nfd1)
            .output()
            .expect("run noble dag inspect text");
        assert!(ins_text.status.success());
        let stdout = String::from_utf8_lossy(&ins_text.stdout);
        assert!(stdout.contains("StoreWorldProgRoot"));
        assert!(stdout.contains(&expected_root_digest));
        assert!(stdout.contains(prog.ssa_blake3()));
    }
}

#[test]
fn noble_dag_inspect_handles_refined_type_root_and_standalone_node() {
    let dir = TempDirGuard::create("inspect-variants");

    // 1. RefinedTypeRoot
    let pred = parse_refine_pred("1 <= x && x <= 4096 && (x & 7) == 0").expect("parse pred");
    let refined =
        canonicalize_pred_with_binder(RefinePrimType::U64, &pred, Some("x"), &BTreeSet::new())
            .expect("canonicalize refined type");
    let ref_arena =
        FlatDagArena::from_canonical_refined_type(&refined).expect("lower refined type");
    let ref_wire = ref_arena.encode_nfd1().expect("encode refined NFD1");
    let ref_path = dir.path().join("refined_type.nfd1");
    fs::write(&ref_path, &ref_wire).expect("write refined .nfd1");

    let ref_out = Command::new(noble_bin())
        .args(["dag", "inspect"])
        .arg(&ref_path)
        .arg("--json")
        .output()
        .expect("inspect refined .nfd1");
    assert!(
        ref_out.status.success(),
        "inspect refined failed: {}",
        String::from_utf8_lossy(&ref_out.stderr)
    );
    let ref_json: Value = serde_json::from_slice(&ref_out.stdout).expect("parse refined json");
    assert_eq!(ref_json["root_kind"], "RefinedTypeRoot");
    assert_eq!(
        ref_json["root_digest"],
        ref_arena.root_digest().to_hex().as_str()
    );
    assert_eq!(
        ref_json["refine_type_id"],
        refined.refine_type_id().to_hex().as_str()
    );
    assert_eq!(ref_json["node_count"], ref_arena.node_count());
    assert_eq!(ref_json["execution_admitted"], false);

    // 2. Standalone StoreWorldStmt node
    let stmt_arena =
        FlatDagArena::from_store_world_stmt(&StoreWorldStmt::SetConst { dst: 0, imm: 42 })
            .expect("lower standalone stmt");
    let stmt_wire = stmt_arena.encode_nfd1().expect("encode standalone stmt");
    let stmt_path = dir.path().join("standalone_stmt.nfd1");
    fs::write(&stmt_path, &stmt_wire).expect("write standalone .nfd1");

    let stmt_out = Command::new(noble_bin())
        .args(["dag", "inspect"])
        .arg(&stmt_path)
        .arg("--json")
        .output()
        .expect("inspect standalone .nfd1");
    assert!(stmt_out.status.success());
    let stmt_json: Value = serde_json::from_slice(&stmt_out.stdout).expect("parse standalone json");
    assert_eq!(stmt_json["root_kind"], "StandaloneNode");
    assert_eq!(stmt_json["node_variant"], "SwSetConst");
    assert_eq!(
        stmt_json["root_digest"],
        stmt_arena.root_digest().to_hex().as_str()
    );
}

#[test]
fn noble_dag_diff_alpha_equivalent_and_semantically_different_kernels() {
    let dir = TempDirGuard::create("diff");

    let src_a = "\
// Original alpha-equivalence kernel
@pre writable_const 0 128
@pre readable_const 1 128
fn alpha_orig(buf.u8 %dst, buf.u8 %src, %count: i64, %flag: i64) -> i64 {
  %zero = const 0
  %eight = const 8
  let mut %sum = copy %zero
  for %step in 0..%count {
    %word = buf.load.u64 %src, %zero
    %sum = i64.add %sum, %word
    %done = i64.eq %sum, %zero
    break_if %done
  }
  if %flag {
    buf.store.u64 %dst, %zero, %sum
  } else {
    buf.store.u64 %dst, %eight, %sum
  }
  ret %sum
}
";

    let mut src_alpha = src_a.to_string();
    for (from, to) in [
        ("alpha_orig", "renamed_kernel_fn"),
        ("%dst", "%out_buf"),
        ("%src", "%in_buf"),
        ("%count", "%iters"),
        ("%flag", "%mode_sel"),
        ("%zero", "%k0"),
        ("%eight", "%k8"),
        ("%sum", "%total_acc"),
        ("%step", "%loop_idx"),
        ("%word", "%loaded_word"),
        ("%done", "%stop_flag"),
    ] {
        src_alpha = alpha_rename_nssa_ident(&src_alpha, from, to).expect("alpha rename");
    }

    let src_diff = "\
@pre writable_const 0 128
@pre readable_const 1 128
fn diff_kernel(buf.u8 %dst, buf.u8 %src, %count: i64, %flag: i64) -> i64 {
  %zero = const 0
  %sixteen = const 16
  let mut %sum = copy %zero
  for %step in 0..%count {
    %word = buf.load.u64 %src, %zero
    %sum = i64.xor %sum, %word
    %done = i64.eq %sum, %zero
    break_if %done
  }
  if %flag {
    buf.store.u64 %dst, %zero, %sum
  } else {
    buf.store.u64 %dst, %sixteen, %sum
  }
  ret %sum
}
";

    let path_a = dir.path().join("a.nssa");
    let path_alpha = dir.path().join("alpha.nssa");
    let path_diff = dir.path().join("diff.nssa");
    let path_a_nfd1 = dir.path().join("a.nfd1");
    fs::write(&path_a, src_a).expect("write a.nssa");
    fs::write(&path_alpha, &src_alpha).expect("write alpha.nssa");
    fs::write(&path_diff, src_diff).expect("write diff.nssa");

    // 1. Alpha-renamed .nssa vs .nssa -> alpha_equivalent: true + bit-identical root_digest & wire_blake3.
    let eq_out = Command::new(noble_bin())
        .args(["dag", "diff"])
        .arg(&path_a)
        .arg(&path_alpha)
        .args(["--fail-on-diff", "--json"])
        .output()
        .expect("run noble dag diff alpha-equal");
    assert!(
        eq_out.status.success(),
        "alpha-equal diff failed: {}",
        String::from_utf8_lossy(&eq_out.stderr)
    );
    let eq_json: Value = serde_json::from_slice(&eq_out.stdout).expect("parse alpha-equal json");
    assert_eq!(eq_json["schema"], DAG_DIFF_SCHEMA_V1);
    assert_eq!(eq_json["ok"], true);
    assert_eq!(eq_json["execution_admitted"], false);
    assert_eq!(eq_json["alpha_equivalent"], true);
    assert_eq!(eq_json["wire_identical"], true);
    assert_eq!(eq_json["root_digest_a"], eq_json["root_digest_b"]);
    assert_eq!(eq_json["wire_blake3_a"], eq_json["wire_blake3_b"]);
    assert_eq!(eq_json["node_count_a"], eq_json["node_count_b"]);
    assert_eq!(eq_json["node_count_delta"], 0);
    assert_eq!(eq_json["input_kind_a"], "nssa");
    assert_eq!(eq_json["input_kind_b"], "nssa");

    // 2. Encode a.nssa -> a.nfd1, then cross-format diff a.nfd1 vs alpha.nssa -> bit-identical!
    let enc = Command::new(noble_bin())
        .args(["dag", "encode"])
        .arg(&path_a)
        .args(["--out"])
        .arg(&path_a_nfd1)
        .output()
        .expect("encode a.nssa");
    assert!(enc.status.success());

    let cross_out = Command::new(noble_bin())
        .args(["dag", "diff"])
        .arg(&path_a_nfd1)
        .arg(&path_alpha)
        .arg("--json")
        .output()
        .expect("run cross-format dag diff");
    assert!(cross_out.status.success());
    let cross_json: Value = serde_json::from_slice(&cross_out.stdout).expect("parse cross json");
    assert_eq!(cross_json["alpha_equivalent"], true);
    assert_eq!(cross_json["wire_identical"], true);
    assert_eq!(cross_json["input_kind_a"], "nfd1");
    assert_eq!(cross_json["input_kind_b"], "nssa");
    assert_eq!(cross_json["root_digest_a"], eq_json["root_digest_a"]);
    assert_eq!(cross_json["wire_blake3_a"], eq_json["wire_blake3_a"]);

    // 3. Semantically different kernels -> alpha_equivalent: false, exit 0 by default.
    let neq_out = Command::new(noble_bin())
        .args(["dag", "diff"])
        .arg(&path_a)
        .arg(&path_diff)
        .arg("--json")
        .output()
        .expect("run noble dag diff different");
    assert!(
        neq_out.status.success(),
        "default diff should exit 0 with verdict: {}",
        String::from_utf8_lossy(&neq_out.stderr)
    );
    let neq_json: Value = serde_json::from_slice(&neq_out.stdout).expect("parse diff json");
    assert_eq!(neq_json["alpha_equivalent"], false);
    assert_eq!(neq_json["wire_identical"], false);
    assert_ne!(neq_json["root_digest_a"], neq_json["root_digest_b"]);
    assert_ne!(neq_json["wire_blake3_a"], neq_json["wire_blake3_b"]);

    // 4. Semantically different kernels with `--fail-on-diff` -> non-zero exit + E_NDAG_DIFF_MISMATCH.
    let fail_out = Command::new(noble_bin())
        .args(["dag", "diff"])
        .arg(&path_a_nfd1)
        .arg(&path_diff)
        .args(["--fail-on-diff", "--json"])
        .output()
        .expect("run noble dag diff --fail-on-diff");
    assert!(!fail_out.status.success());
    let fail_json: Value = serde_json::from_slice(&fail_out.stdout).expect("parse fail diff json");
    assert_eq!(fail_json["alpha_equivalent"], false);
    assert!(
        String::from_utf8_lossy(&fail_out.stderr).contains(E_NDAG_DIFF_MISMATCH),
        "expected {E_NDAG_DIFF_MISMATCH}, got: {}",
        String::from_utf8_lossy(&fail_out.stderr)
    );
}

#[test]
fn noble_dag_inspect_and_diff_reject_tampered_or_corrupt_nfd1_fail_closed() {
    let root = repo_root();
    let dir = TempDirGuard::create("tamper");
    let kernel_path = root.join("kernels/os/os_nvme_boot_init.nssa");
    let valid_nfd1 = dir.path().join("valid.nfd1");

    let enc = Command::new(noble_bin())
        .args(["dag", "encode"])
        .arg(&kernel_path)
        .args(["--out"])
        .arg(&valid_nfd1)
        .output()
        .expect("encode valid .nfd1");
    assert!(enc.status.success());
    let valid_bytes = fs::read(&valid_nfd1).expect("read valid .nfd1");

    // 1. 1-bit tamper in header root_digest -> non-zero exit + E_FLAT_DAG_DIGEST_MISMATCH.
    let mut tamper_hdr = valid_bytes.clone();
    tamper_hdr[16] ^= 0x01;
    let tamper_hdr_path = dir.path().join("tamper_hdr.nfd1");
    fs::write(&tamper_hdr_path, &tamper_hdr).expect("write tamper_hdr.nfd1");

    let hdr_out = Command::new(noble_bin())
        .args(["dag", "inspect"])
        .arg(&tamper_hdr_path)
        .arg("--json")
        .output()
        .expect("inspect tampered header .nfd1");
    assert!(!hdr_out.status.success());
    let hdr_err = String::from_utf8_lossy(&hdr_out.stderr);
    assert!(
        hdr_err.contains(E_FLAT_DAG_DIGEST_MISMATCH),
        "expected {E_FLAT_DAG_DIGEST_MISMATCH}, got: {hdr_err}"
    );

    // 2. 1-bit tamper in node payload -> non-zero exit + E_FLAT_DAG_DIGEST_MISMATCH.
    // Find a TAG_SW_SET_CONST (0x21) node and flip 1 bit in its immediate.
    let mut tamper_body = valid_bytes.clone();
    let set_const_pos = valid_bytes[48..]
        .windows(13)
        .position(|w| w[0] == 0x21)
        .expect("locate TAG_SW_SET_CONST node");
    tamper_body[48 + set_const_pos + 5] ^= 0x01;
    let tamper_body_path = dir.path().join("tamper_body.nfd1");
    fs::write(&tamper_body_path, &tamper_body).expect("write tamper_body.nfd1");

    let body_out = Command::new(noble_bin())
        .args(["dag", "inspect"])
        .arg(&tamper_body_path)
        .output()
        .expect("inspect tampered body .nfd1");
    assert!(!body_out.status.success());
    let body_err = String::from_utf8_lossy(&body_out.stderr);
    assert!(
        body_err.contains(E_FLAT_DAG_DIGEST_MISMATCH),
        "expected {E_FLAT_DAG_DIGEST_MISMATCH}, got: {body_err}"
    );

    // 3. `noble dag diff` on a tampered .nfd1 also fails closed with E_FLAT_DAG_DIGEST_MISMATCH.
    let diff_tamper = Command::new(noble_bin())
        .args(["dag", "diff"])
        .arg(&valid_nfd1)
        .arg(&tamper_hdr_path)
        .output()
        .expect("diff tampered .nfd1");
    assert!(!diff_tamper.status.success());
    assert!(String::from_utf8_lossy(&diff_tamper.stderr).contains(E_FLAT_DAG_DIGEST_MISMATCH));

    // 4. Bad magic -> E_FLAT_DAG_MAGIC, truncated -> E_FLAT_DAG_TRUNCATED.
    let mut bad_magic = valid_bytes.clone();
    bad_magic[0] = b'X';
    let bad_magic_path = dir.path().join("bad_magic.nfd1");
    fs::write(&bad_magic_path, &bad_magic).expect("write bad_magic.nfd1");
    let magic_out = Command::new(noble_bin())
        .args(["dag", "inspect"])
        .arg(&bad_magic_path)
        .output()
        .expect("inspect bad magic");
    assert!(!magic_out.status.success());
    assert!(String::from_utf8_lossy(&magic_out.stderr).contains(E_FLAT_DAG_MAGIC));

    let trunc_path = dir.path().join("trunc.nfd1");
    fs::write(&trunc_path, &valid_bytes[..32]).expect("write trunc.nfd1");
    let trunc_out = Command::new(noble_bin())
        .args(["dag", "inspect"])
        .arg(&trunc_path)
        .output()
        .expect("inspect truncated");
    assert!(!trunc_out.status.success());
    assert!(String::from_utf8_lossy(&trunc_out.stderr).contains(E_FLAT_DAG_TRUNCATED));

    // 5. Usage/help checks.
    let help_out = Command::new(noble_bin())
        .args(["dag", "--help"])
        .output()
        .expect("run noble dag --help");
    assert!(help_out.status.success());
    assert!(String::from_utf8_lossy(&help_out.stdout).contains("noble dag encode"));

    let bad_sub = Command::new(noble_bin())
        .args(["dag", "unknown-cmd"])
        .output()
        .expect("run unknown dag subcommand");
    assert!(!bad_sub.status.success());
    assert!(String::from_utf8_lossy(&bad_sub.stderr).contains(E_NDAG_USAGE));
}

#[test]
fn noble_dag_store_put_and_store_get_roundtrip_and_fail_closed_controls() {
    let root = repo_root();
    let dir = TempDirGuard::create("store-put-get");
    let store_dir = dir.path().join("offline-store");
    let kernel_path = root.join("kernels/os/os_linear_ring.nssa");

    // 1. `noble dag store-put <kernel.nssa> --store <dir> --json`
    let put_out = Command::new(noble_bin())
        .args(["dag", "store-put"])
        .arg(&kernel_path)
        .args(["--store"])
        .arg(&store_dir)
        .arg("--json")
        .output()
        .expect("run noble dag store-put");
    assert!(
        put_out.status.success(),
        "store-put failed: {}",
        String::from_utf8_lossy(&put_out.stderr)
    );
    let put_json: Value = serde_json::from_slice(&put_out.stdout).expect("parse store-put json");
    assert_eq!(put_json["schema"], DAG_STORE_PUT_SCHEMA_V1);
    assert_eq!(put_json["ok"], true);
    assert_eq!(put_json["format"], "NFD1");
    assert_eq!(put_json["execution_admitted"], false);
    assert_eq!(put_json["input_kind"], "nssa");
    assert_eq!(put_json["root_kind"], "StoreWorldProgRoot");
    let blob_hex = put_json["wire_blob_blake3"]
        .as_str()
        .expect("wire_blob_blake3")
        .to_string();
    let root_hex = put_json["root_digest"]
        .as_str()
        .expect("root_digest")
        .to_string();
    let ssa_b3 = put_json["canonical_ssa_blake3"]
        .as_str()
        .expect("canonical_ssa_blake3")
        .to_string();

    // 2. `noble dag store-get --store <dir> --blob <hex> --root <hex> --out <exported.nfd1> --json`
    let exported_nfd1 = dir.path().join("exported.nfd1");
    let get_out = Command::new(noble_bin())
        .args(["dag", "store-get", "--store"])
        .arg(&store_dir)
        .args(["--blob", &blob_hex, "--root", &root_hex, "--out"])
        .arg(&exported_nfd1)
        .arg("--json")
        .output()
        .expect("run noble dag store-get");
    assert!(
        get_out.status.success(),
        "store-get failed: {}",
        String::from_utf8_lossy(&get_out.stderr)
    );
    let get_json: Value = serde_json::from_slice(&get_out.stdout).expect("parse store-get json");
    assert_eq!(get_json["schema"], DAG_STORE_GET_SCHEMA_V1);
    assert_eq!(get_json["ok"], true);
    assert_eq!(get_json["format"], "NFD1");
    assert_eq!(get_json["execution_admitted"], false);
    assert_eq!(get_json["root_kind"], "StoreWorldProgRoot");
    assert_eq!(get_json["root_digest"], root_hex);
    assert_eq!(get_json["wire_blob_blake3"], blob_hex);
    assert_eq!(get_json["canonical_ssa_blake3"], ssa_b3);
    assert_eq!(get_json["node_count"], put_json["node_count"]);

    // Exported `.nfd1` re-ingests idempotently via `store-put` with identical blob & root digest.
    let put_nfd1_out = Command::new(noble_bin())
        .args(["dag", "store-put"])
        .arg(&exported_nfd1)
        .args(["--store"])
        .arg(&store_dir)
        .arg("--json")
        .output()
        .expect("run noble dag store-put on exported .nfd1");
    assert!(put_nfd1_out.status.success());
    let put_nfd1_json: Value =
        serde_json::from_slice(&put_nfd1_out.stdout).expect("parse store-put nfd1 json");
    assert_eq!(put_nfd1_json["input_kind"], "nfd1");
    assert_eq!(put_nfd1_json["wire_blob_blake3"], blob_hex);
    assert_eq!(put_nfd1_json["root_digest"], root_hex);

    // 3. Fail-closed: wrong `--root` -> E_FLAT_DAG_ROOT_MISMATCH.
    let wrong_root = "0".repeat(64);
    let bad_root = Command::new(noble_bin())
        .args(["dag", "store-get", "--store"])
        .arg(&store_dir)
        .args(["--blob", &blob_hex, "--root", &wrong_root])
        .output()
        .expect("run store-get with wrong root");
    assert!(!bad_root.status.success());
    assert!(
        String::from_utf8_lossy(&bad_root.stderr).contains(E_FLAT_DAG_ROOT_MISMATCH),
        "expected {E_FLAT_DAG_ROOT_MISMATCH}, got: {}",
        String::from_utf8_lossy(&bad_root.stderr)
    );

    // 4. Fail-closed: missing `--blob` -> E_FLAT_DAG_BLOB_NOT_FOUND.
    let missing_blob = "f".repeat(64);
    let missing = Command::new(noble_bin())
        .args(["dag", "store-get", "--store"])
        .arg(&store_dir)
        .args(["--blob", &missing_blob, "--root", &root_hex])
        .output()
        .expect("run store-get with missing blob");
    assert!(!missing.status.success());
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains(E_FLAT_DAG_BLOB_NOT_FOUND),
        "expected {E_FLAT_DAG_BLOB_NOT_FOUND}, got: {}",
        String::from_utf8_lossy(&missing.stderr)
    );

    // 5. Fail-closed: 1-bit on-disk blob tamper rejected by store integrity check.
    let blob_path = store_dir.join("blobs").join(format!("{blob_hex}.blob"));
    let mut disk_bytes = fs::read(&blob_path).expect("read persisted blob on disk");
    let last_idx = disk_bytes.len() - 1;
    disk_bytes[last_idx] ^= 0x01;
    fs::write(&blob_path, &disk_bytes).expect("tamper blob on disk");

    let tampered = Command::new(noble_bin())
        .args(["dag", "store-get", "--store"])
        .arg(&store_dir)
        .args(["--blob", &blob_hex, "--root", &root_hex])
        .output()
        .expect("run store-get on tampered blob");
    assert!(!tampered.status.success());
    let tampered_err = String::from_utf8_lossy(&tampered.stderr);
    assert!(
        tampered_err.contains(E_NDAG_STORE) || tampered_err.contains("mismatch"),
        "expected store digest mismatch error, got: {tampered_err}"
    );
}

#[test]
fn noble_dag_view_unison_fixed_point_roundtrip_real_os_kernels() {
    let root = repo_root();
    let dir = TempDirGuard::create("dag-view-roundtrip");
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();

    let kernels = [
        ("os_nvme_boot_init", "kernels/os/os_nvme_boot_init.nssa"),
        ("os_linear_ring", "kernels/os/os_linear_ring.nssa"),
        ("os_cap_arena", "kernels/os/os_cap_arena.nssa"),
        ("os_nvme_queue", "kernels/os/os_nvme_queue.nssa"),
        ("os_kv_engine", "kernels/os/os_kv_engine.nssa"),
    ];

    for (label, rel) in kernels {
        let kernel_path = root.join(rel);
        let orig_src = fs::read_to_string(&kernel_path).expect("read OS kernel .nssa");
        let prog1 = parse_store_world_ssa_with_resolver(&orig_src, &resolver)
            .unwrap_or_else(|e| panic!("parse original {rel}: {e}"));
        let arena1 = FlatDagArena::from_store_world_prog(&prog1)
            .unwrap_or_else(|e| panic!("lower original {rel}: {e}"));
        let wire1 = arena1.encode_nfd1().expect("encode wire1");
        let root1 = arena1.root_digest().to_hex().as_str().to_string();
        let ssa_b3_1 = prog1.ssa_blake3().to_string();

        let nfd1_path = dir.path().join(format!("{label}.nfd1"));
        fs::write(&nfd1_path, &wire1).expect("write .nfd1");

        // 1. Project NFD1 -> canonical .nssa via `noble dag view --style nssa`.
        let fn_name = format!("{label}_projected");
        let view_out = Command::new(noble_bin())
            .args(["dag", "view"])
            .arg(&nfd1_path)
            .args(["--style", "nssa", "--fn-name", &fn_name])
            .output()
            .expect("run noble dag view --style nssa");
        assert!(
            view_out.status.success(),
            "noble dag view --style nssa failed for {rel}: {}",
            String::from_utf8_lossy(&view_out.stderr)
        );
        let rendered_nssa =
            String::from_utf8(view_out.stdout).expect("rendered .nssa is valid UTF-8");
        assert!(
            rendered_nssa.contains(&format!("fn {fn_name}(")),
            "rendered .nssa missing expected function name for {rel}"
        );

        // 2. Re-parse rendered .nssa -> re-lower -> re-encode NFD1: must be BIT-IDENTICAL!
        let prog2 = parse_store_world_ssa_with_resolver(&rendered_nssa, &resolver)
            .unwrap_or_else(|e| panic!("re-parse rendered .nssa for {rel}: {e}\n{rendered_nssa}"));
        let arena2 = FlatDagArena::from_store_world_prog(&prog2)
            .unwrap_or_else(|e| panic!("re-lower rendered .nssa for {rel}: {e}"));
        let wire2 = arena2.encode_nfd1().expect("encode wire2");
        let root2 = arena2.root_digest().to_hex().as_str().to_string();
        let ssa_b3_2 = prog2.ssa_blake3().to_string();

        assert_eq!(
            ssa_b3_2, ssa_b3_1,
            "canonical_ssa_blake3 mismatch after NFD1 -> .nssa -> NFD1 round-trip for {rel}"
        );
        assert_eq!(
            root2, root1,
            "root_digest mismatch after NFD1 -> .nssa -> NFD1 round-trip for {rel}"
        );
        assert_eq!(
            wire2, wire1,
            "NFD1 wire bytes not bit-identical after round-trip for {rel}"
        );

        // 3. `noble dag diff` between original .nfd1 and projected .nssa confirms wire identity.
        let projected_nssa_path = dir.path().join(format!("{label}.projected.nssa"));
        fs::write(&projected_nssa_path, &rendered_nssa).expect("write projected .nssa");
        let diff_out = Command::new(noble_bin())
            .args(["dag", "diff"])
            .arg(&nfd1_path)
            .arg(&projected_nssa_path)
            .args(["--fail-on-diff", "--json"])
            .output()
            .expect("run noble dag diff on projected .nssa");
        assert!(
            diff_out.status.success(),
            "dag diff failed for {rel}: {}",
            String::from_utf8_lossy(&diff_out.stderr)
        );
        let diff_json: Value = serde_json::from_slice(&diff_out.stdout).expect("parse diff json");
        assert_eq!(diff_json["alpha_equivalent"], true);
        assert_eq!(diff_json["wire_identical"], true);

        // 4. JSON mode reports schema, identity digests, and exact rendered .nssa text.
        let json_out = Command::new(noble_bin())
            .args(["dag", "view"])
            .arg(&nfd1_path)
            .args(["--style=nssa", "--fn-name", &fn_name, "--json"])
            .output()
            .expect("run noble dag view --json");
        assert!(json_out.status.success());
        let view_json: Value = serde_json::from_slice(&json_out.stdout).expect("parse view json");
        assert_eq!(view_json["schema"], DAG_VIEW_SCHEMA_V1);
        assert_eq!(view_json["ok"], true);
        assert_eq!(view_json["format"], "NFD1");
        assert_eq!(view_json["execution_admitted"], false);
        assert_eq!(view_json["non_authoritative_view_only"], false);
        assert_eq!(view_json["style"], "nssa");
        assert_eq!(view_json["root_kind"], "StoreWorldProgRoot");
        assert_eq!(view_json["root_digest"], root1);
        assert_eq!(view_json["canonical_ssa_blake3"], ssa_b3_1);
        assert_eq!(view_json["rendered"], rendered_nssa);
    }
}

#[test]
fn noble_dag_view_projects_rust_c_and_annotated_with_mandatory_banner() {
    let root = repo_root();
    let dir = TempDirGuard::create("dag-view-rust-c");
    let kernel_path = root.join("kernels/os/os_linear_ring.nssa");
    let nfd1_path = dir.path().join("os_linear_ring.nfd1");

    let enc = Command::new(noble_bin())
        .args(["dag", "encode"])
        .arg(&kernel_path)
        .args(["--out"])
        .arg(&nfd1_path)
        .output()
        .expect("encode os_linear_ring.nssa");
    assert!(enc.status.success());

    // 1. `--style rust` emits NON_AUTHORITATIVE_VIEW_ONLY banner on line 1 + Rust signature.
    let rust_out = Command::new(noble_bin())
        .args(["dag", "view"])
        .arg(&nfd1_path)
        .args(["--style", "rust", "--fn-name", "ring_step"])
        .output()
        .expect("run noble dag view --style rust");
    assert!(
        rust_out.status.success(),
        "noble dag view --style rust failed: {}",
        String::from_utf8_lossy(&rust_out.stderr)
    );
    let rust_text = String::from_utf8(rust_out.stdout).expect("rust view utf8");
    let rust_first = rust_text.lines().next().unwrap_or("");
    assert!(
        rust_first.starts_with(NON_AUTHORITATIVE_VIEW_BANNER_PREFIX),
        "rust view missing mandatory banner on line 1: {rust_first}"
    );
    assert!(rust_text.contains("pub fn ring_step("));
    assert!(rust_text.contains("&mut [u8]"));

    // 2. `--style c` emits NON_AUTHORITATIVE_VIEW_ONLY banner on line 1 + C signature.
    let c_out = Command::new(noble_bin())
        .args(["dag", "view"])
        .arg(&nfd1_path)
        .args(["--style", "c", "--fn-name", "ring_step"])
        .output()
        .expect("run noble dag view --style c");
    assert!(
        c_out.status.success(),
        "noble dag view --style c failed: {}",
        String::from_utf8_lossy(&c_out.stderr)
    );
    let c_text = String::from_utf8(c_out.stdout).expect("c view utf8");
    let c_first = c_text.lines().next().unwrap_or("");
    assert!(
        c_first.starts_with(NON_AUTHORITATIVE_VIEW_BANNER_PREFIX),
        "c view missing mandatory banner on line 1: {c_first}"
    );
    assert!(c_text.contains("int64_t ring_step("));
    assert!(c_text.contains("uint8_t *"));

    // 3. `--style nssa-annotated --json` sets non_authoritative_view_only: true & banner.
    let ann_out = Command::new(noble_bin())
        .args(["dag", "view"])
        .arg(&nfd1_path)
        .args(["--style", "nssa-annotated", "--json"])
        .output()
        .expect("run noble dag view --style nssa-annotated --json");
    assert!(
        ann_out.status.success(),
        "noble dag view --style nssa-annotated failed: {}",
        String::from_utf8_lossy(&ann_out.stderr)
    );
    let ann_json: Value = serde_json::from_slice(&ann_out.stdout).expect("parse annotated json");
    assert_eq!(ann_json["schema"], DAG_VIEW_SCHEMA_V1);
    assert_eq!(ann_json["non_authoritative_view_only"], true);
    assert_eq!(ann_json["execution_admitted"], false);
    assert_eq!(ann_json["style"], "nssa-annotated");
    let ann_rendered = ann_json["rendered"].as_str().expect("rendered string");
    assert!(ann_rendered.starts_with(NON_AUTHORITATIVE_VIEW_BANNER_PREFIX));
}

#[test]
fn noble_dag_view_roundtrips_all_pre_directives_be_volatile_break_and_builtin_call() {
    let dir = TempDirGuard::create("dag-view-extended");
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();

    let src = "\
@pre readable_const 0 64
@pre writable_const 1 64
@pre readable_slice 0 2 64
@pre writable_table 1 2 8 8
@pre arg_bounds 2 0 8
@pre has_world_token false
fn extended_probe(buf.u8 %in_buf, buf.u8 %out_buf, %n: i64, %seed: i64) -> i64 {
  %zero = const 0
  %one = const 1
  let mut %acc = copy %seed
  for %i in 0..%n {
    %w_be = buf.load_be.volatile.u32 %in_buf, %zero
    %acc = i64.xor %acc, %w_be
    buf.store_be.volatile.u32 %out_buf, %zero, %acc
    %stop = i64.eq %i, %one
    break_if %stop
  }
  %h = call @fnv1a_hash_u8#8e0f023e72f46726fd3e153f74f383f6980c586b5ecddbaaa8544639d65de2fe(%in_buf, %n)
  %res = i64.add %acc, %h
  ret %res
}
";
    let prog1 = parse_store_world_ssa_with_resolver(src, &resolver).expect("parse extended .nssa");
    let arena1 = FlatDagArena::from_store_world_prog(&prog1).expect("lower extended .nssa");
    let wire1 = arena1.encode_nfd1().expect("encode extended NFD1");
    let nfd1_path = dir.path().join("extended.nfd1");
    fs::write(&nfd1_path, &wire1).expect("write extended.nfd1");

    let view_out = Command::new(noble_bin())
        .args(["dag", "view"])
        .arg(&nfd1_path)
        .args(["--style", "nssa"])
        .output()
        .expect("run noble dag view on extended .nfd1");
    assert!(
        view_out.status.success(),
        "extended dag view failed: {}",
        String::from_utf8_lossy(&view_out.stderr)
    );
    let rendered = String::from_utf8(view_out.stdout).expect("extended rendered utf8");
    assert!(rendered.contains("@pre readable_const 0 64"));
    assert!(rendered.contains("@pre writable_const 1 64"));
    assert!(rendered.contains("@pre readable_slice 0 2 64"));
    assert!(rendered.contains("@pre writable_table 1 2 8 8"));
    assert!(rendered.contains("@pre arg_bounds 2 0 8"));
    assert!(rendered.contains("@pre has_world_token false"));
    assert!(rendered.contains("buf.load_be.volatile.u32"));
    assert!(rendered.contains("buf.store_be.volatile.u32"));
    assert!(rendered.contains("break_if "));
    assert!(rendered.contains("call @fnv1a_hash_u8#"));

    let prog2 =
        parse_store_world_ssa_with_resolver(&rendered, &resolver).expect("re-parse extended");
    let arena2 = FlatDagArena::from_store_world_prog(&prog2).expect("re-lower extended");
    let wire2 = arena2.encode_nfd1().expect("re-encode extended");
    assert_eq!(prog2.ssa_blake3(), prog1.ssa_blake3());
    assert_eq!(arena2.root_digest(), arena1.root_digest());
    assert_eq!(wire2, wire1);
}

#[test]
fn noble_dag_view_handles_refined_type_root_and_rejects_tampered_nfd1_fail_closed() {
    let dir = TempDirGuard::create("dag-view-refined-tamper");

    // 1. RefinedTypeRoot renders canonical refinement type cleanly under `--style nssa`.
    let pred = parse_refine_pred("1 <= x && x <= 4096 && (x & 7) == 0").expect("parse pred");
    let refined =
        canonicalize_pred_with_binder(RefinePrimType::U64, &pred, Some("x"), &BTreeSet::new())
            .expect("canonicalize refined type");
    let ref_arena =
        FlatDagArena::from_canonical_refined_type(&refined).expect("lower refined type");
    let ref_wire = ref_arena.encode_nfd1().expect("encode refined NFD1");
    let ref_path = dir.path().join("refined.nfd1");
    fs::write(&ref_path, &ref_wire).expect("write refined.nfd1");

    let ref_text_out = Command::new(noble_bin())
        .args(["dag", "view"])
        .arg(&ref_path)
        .output()
        .expect("run noble dag view on refined.nfd1");
    assert!(
        ref_text_out.status.success(),
        "dag view on refined.nfd1 failed: {}",
        String::from_utf8_lossy(&ref_text_out.stderr)
    );
    let ref_text = String::from_utf8(ref_text_out.stdout).expect("refined view utf8");
    assert!(
        !ref_text.contains("#0"),
        "refined view must project DeBruijn(0) to `self`, never `#0`: {ref_text}"
    );
    assert!(
        ref_text.starts_with("u64 where ") && ref_text.ends_with('\n'),
        "unexpected refined view shape: {ref_text}"
    );
    let reparsed = parse_refined_type_ref(ref_text.trim()).expect("re-parse rendered refined type");
    assert_eq!(reparsed.base, RefineBaseType::Prim(RefinePrimType::U64));
    let reparsed_pred = reparsed
        .inline_pred
        .expect("rendered refined type carries predicate");
    let recanon = canonicalize_pred_with_binder(
        RefinePrimType::U64,
        &reparsed_pred,
        reparsed.inline_binder.as_deref(),
        &BTreeSet::new(),
    )
    .expect("re-canonicalize rendered refined type");
    let re_arena =
        FlatDagArena::from_canonical_refined_type(&recanon).expect("re-lower refined type");
    assert_eq!(recanon.refine_type_id(), refined.refine_type_id());
    assert_eq!(re_arena.root_digest(), ref_arena.root_digest());
    assert_eq!(re_arena.encode_nfd1().expect("re-encode"), ref_wire);

    let ref_json_out = Command::new(noble_bin())
        .args(["dag", "view"])
        .arg(&ref_path)
        .arg("--json")
        .output()
        .expect("run noble dag view --json on refined.nfd1");
    assert!(ref_json_out.status.success());
    let ref_json: Value = serde_json::from_slice(&ref_json_out.stdout).expect("parse refined json");
    assert_eq!(ref_json["schema"], DAG_VIEW_SCHEMA_V1);
    assert_eq!(ref_json["root_kind"], "RefinedTypeRoot");
    assert_eq!(
        ref_json["refine_type_id"],
        refined.refine_type_id().to_hex().as_str()
    );
    assert_eq!(ref_json["rendered"], ref_text);
    assert_eq!(ref_json["execution_admitted"], false);

    // 2. RefinedTypeRoot rejects `--style rust` fail-closed.
    let ref_rust_out = Command::new(noble_bin())
        .args(["dag", "view"])
        .arg(&ref_path)
        .args(["--style", "rust"])
        .output()
        .expect("run dag view --style rust on refined.nfd1");
    assert!(!ref_rust_out.status.success());
    assert!(
        String::from_utf8_lossy(&ref_rust_out.stderr).contains(E_NFD1_VIEW_UNSUPPORTED_ROOT),
        "expected {E_NFD1_VIEW_UNSUPPORTED_ROOT}, got: {}",
        String::from_utf8_lossy(&ref_rust_out.stderr)
    );

    // 3. StandaloneNode rejects `noble dag view` fail-closed.
    let stmt_arena =
        FlatDagArena::from_store_world_stmt(&StoreWorldStmt::SetConst { dst: 0, imm: 42 })
            .expect("lower standalone stmt");
    let stmt_path = dir.path().join("standalone.nfd1");
    fs::write(&stmt_path, stmt_arena.encode_nfd1().expect("encode stmt")).expect("write stmt");
    let stmt_out = Command::new(noble_bin())
        .args(["dag", "view"])
        .arg(&stmt_path)
        .output()
        .expect("run dag view on standalone.nfd1");
    assert!(!stmt_out.status.success());
    assert!(String::from_utf8_lossy(&stmt_out.stderr).contains(E_NFD1_VIEW_UNSUPPORTED_ROOT));

    // 4. 1-bit tampered `.nfd1` fails closed with E_FLAT_DAG_DIGEST_MISMATCH.
    let mut tampered_wire = ref_wire.clone();
    tampered_wire[16] ^= 0x01;
    let tampered_path = dir.path().join("tampered.nfd1");
    fs::write(&tampered_path, &tampered_wire).expect("write tampered.nfd1");
    let tamper_out = Command::new(noble_bin())
        .args(["dag", "view"])
        .arg(&tampered_path)
        .output()
        .expect("run dag view on tampered.nfd1");
    assert!(!tamper_out.status.success());
    let tamper_err = String::from_utf8_lossy(&tamper_out.stderr);
    assert!(
        tamper_err.contains(E_FLAT_DAG_DIGEST_MISMATCH),
        "expected {E_FLAT_DAG_DIGEST_MISMATCH}, got: {tamper_err}"
    );

    // 5. Invalid `--style` and `--fn-name` fail closed.
    let bad_style = Command::new(noble_bin())
        .args(["dag", "view"])
        .arg(&ref_path)
        .args(["--style", "python"])
        .output()
        .expect("run dag view with bad style");
    assert!(!bad_style.status.success());
    assert!(String::from_utf8_lossy(&bad_style.stderr).contains(E_NFD1_VIEW_INVALID_STYLE));

    let bad_fn = Command::new(noble_bin())
        .args(["dag", "view"])
        .arg(&ref_path)
        .args(["--fn-name", "123-bad"])
        .output()
        .expect("run dag view with bad fn-name");
    assert!(!bad_fn.status.success());
    assert!(String::from_utf8_lossy(&bad_fn.stderr).contains(E_NFD1_VIEW_INVALID_FN_NAME));
}

#[test]
fn dag_cli_audit_negative_controls_symlinks_readonly_store_and_json_ok() {
    let dir = TempDirGuard::create("audit_neg");
    let kernel = repo_root().join("kernels/os/os_linear_ring.nssa");

    // 1. P1-1: symlinked `--out` parent directory and leaf symlink are both rejected fail-closed.
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let victim = dir.path().join("victim");
        fs::create_dir_all(&victim).expect("create victim");
        let link_parent = dir.path().join("out_link");
        symlink(&victim, &link_parent).expect("create parent symlink");
        let target_through_parent = link_parent.join("escaped.nfd1");
        let out_parent = Command::new(noble_bin())
            .args(["dag", "encode"])
            .arg(&kernel)
            .arg("--out")
            .arg(&target_through_parent)
            .output()
            .expect("run encode through parent symlink");
        assert!(!out_parent.status.success());
        assert!(!victim.join("escaped.nfd1").exists());

        let leaf_target = dir.path().join("leaf_victim.nfd1");
        let leaf_link = dir.path().join("leaf_link.nfd1");
        symlink(&leaf_target, &leaf_link).expect("create leaf symlink");
        let out_leaf = Command::new(noble_bin())
            .args(["dag", "encode"])
            .arg(&kernel)
            .arg("--out")
            .arg(&leaf_link)
            .output()
            .expect("run encode through leaf symlink");
        assert!(!out_leaf.status.success());
        assert!(!leaf_target.exists());
    }

    // 2. P2-2: read-only `store-get` on nonexistent `--store` fails closed without creating dirs.
    let missing_store = dir.path().join("nonexistent_store_dir");
    let zero_hex = "0".repeat(64);
    let get_missing = Command::new(noble_bin())
        .args(["dag", "store-get", "--store"])
        .arg(&missing_store)
        .args(["--blob", &zero_hex, "--root", &zero_hex])
        .output()
        .expect("run store-get on missing store");
    assert!(!get_missing.status.success());
    assert!(
        !missing_store.exists(),
        "read-only store-get must not create nonexistent store directory"
    );

    // 3. P2-3: `diff --fail-on-diff --json` emits `"ok": false` on non-zero exit.
    let other_kernel = repo_root().join("kernels/os/os_kv_engine.nssa");
    let diff_fail = Command::new(noble_bin())
        .args(["dag", "diff"])
        .arg(&kernel)
        .arg(&other_kernel)
        .args(["--fail-on-diff", "--json"])
        .output()
        .expect("run diff --fail-on-diff --json");
    assert!(!diff_fail.status.success());
    let diff_json: Value =
        serde_json::from_slice(&diff_fail.stdout).expect("parse diff --fail-on-diff json");
    assert_eq!(diff_json["ok"], false);
    assert_eq!(diff_json["alpha_equivalent"], false);
    assert_eq!(diff_json["error_code"], E_NDAG_DIFF_MISMATCH);

    // 4. P3-5 & P3-6: uppercase/short hex rejected, `--out --json` rejected, >4 MiB file rejected.
    let upper_hex = "A".repeat(64);
    let bad_hex = Command::new(noble_bin())
        .args(["dag", "store-get", "--store"])
        .arg(&missing_store)
        .args(["--blob", &upper_hex, "--root", &zero_hex])
        .output()
        .expect("run store-get uppercase hex");
    assert_eq!(bad_hex.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&bad_hex.stderr).contains(E_NDAG_USAGE));

    let bad_flag_val = Command::new(noble_bin())
        .args(["dag", "encode"])
        .arg(&kernel)
        .args(["--out", "--json"])
        .output()
        .expect("run encode --out --json");
    assert_eq!(bad_flag_val.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&bad_flag_val.stderr).contains(E_NDAG_USAGE));

    let huge_path = dir.path().join("huge.nfd1");
    fs::write(&huge_path, vec![0u8; MAX_FLAT_DAG_BYTES + 1]).expect("write >4MiB file");
    let huge_out = Command::new(noble_bin())
        .args(["dag", "inspect"])
        .arg(&huge_path)
        .output()
        .expect("run inspect on >4MiB file");
    assert!(!huge_out.status.success());
}

#[test]
fn wave3_p1_2_refined_type_root_roundtrips_bit_exact_and_rejects_nonzero_debruijn() {
    let dir = TempDirGuard::create("wave3-p1-2-refined");
    let cases = [
        ("simple_bound", RefinePrimType::U64, "u64 where self < 1024"),
        (
            "compound_and_or_bitnot",
            RefinePrimType::U64,
            "u64 where (self < 10 || self > 100) && ((~self & 7) != 0)",
        ),
        (
            "field_projection",
            RefinePrimType::U64,
            "u64 where self.len <= 64 && (self.flags == 0 || self.flags == 1)",
        ),
        (
            "negated_disjunction",
            RefinePrimType::U32,
            "u32 where !(self < 8 || self > 4096)",
        ),
    ];

    for (label, prim, surface_ty) in cases {
        let parsed1 = parse_refined_type_ref(surface_ty)
            .unwrap_or_else(|e| panic!("parse surface refined type {label}: {e}"));
        let pred1 = parsed1.inline_pred.expect("inline pred");
        let canon1 = canonicalize_pred_with_binder(
            prim,
            &pred1,
            parsed1.inline_binder.as_deref(),
            &BTreeSet::new(),
        )
        .unwrap_or_else(|e| panic!("canonicalize {label}: {e}"));
        let arena1 = FlatDagArena::from_canonical_refined_type(&canon1)
            .unwrap_or_else(|e| panic!("lower {label}: {e}"));
        let wire1 = arena1.encode_nfd1().expect("encode refined NFD1");
        let nfd1_path = dir.path().join(format!("{label}.nfd1"));
        fs::write(&nfd1_path, &wire1).expect("write refined .nfd1");

        let view_out = Command::new(noble_bin())
            .args(["dag", "view"])
            .arg(&nfd1_path)
            .args(["--style", "nssa"])
            .output()
            .expect("run noble dag view on refined .nfd1");
        assert!(
            view_out.status.success(),
            "noble dag view failed on {label}: {}",
            String::from_utf8_lossy(&view_out.stderr)
        );
        let rendered = String::from_utf8(view_out.stdout).expect("rendered refined utf8");
        assert!(
            !rendered.contains("#0"),
            "{label}: rendered refined type must not contain `#0`: {rendered}"
        );
        assert!(
            rendered.contains("self"),
            "{label}: rendered refined type must project binder to `self`: {rendered}"
        );

        let parsed2 = parse_refined_type_ref(rendered.trim())
            .unwrap_or_else(|e| panic!("re-parse rendered {label} `{rendered}`: {e}"));
        assert_eq!(parsed2.base, RefineBaseType::Prim(prim));
        let pred2 = parsed2.inline_pred.expect("re-parsed inline pred");
        let canon2 = canonicalize_pred_with_binder(
            prim,
            &pred2,
            parsed2.inline_binder.as_deref(),
            &BTreeSet::new(),
        )
        .unwrap_or_else(|e| panic!("re-canonicalize {label}: {e}"));
        let arena2 = FlatDagArena::from_canonical_refined_type(&canon2)
            .unwrap_or_else(|e| panic!("re-lower {label}: {e}"));
        let wire2 = arena2.encode_nfd1().expect("re-encode refined NFD1");

        assert_eq!(canon2.refine_type_id(), canon1.refine_type_id());
        assert_eq!(arena2.root_digest(), arena1.root_digest());
        assert_eq!(wire2, wire1);
    }

    // Non-zero DeBruijn index (expr and field base) must fail closed.
    let bad_expr = CanonRefinePred::Cmp {
        op: CanonCmpOp::Lt,
        lhs: CanonRefineExpr::DeBruijn(1),
        rhs: CanonRefineExpr::Imm(1024),
    };
    let err_expr = render_canon_refine_pred_as_nssa(&bad_expr).expect_err("reject DeBruijn(1)");
    assert!(
        err_expr.contains(E_NFD1_VIEW_INVALID_PROG),
        "got: {err_expr}"
    );

    let bad_field = CanonRefinePred::Cmp {
        op: CanonCmpOp::Le,
        lhs: CanonRefineExpr::FieldRef {
            base: CanonFieldBase::DeBruijn(2),
            field: "len".to_string(),
        },
        rhs: CanonRefineExpr::Imm(64),
    };
    let err_field =
        render_canon_refine_pred_as_nssa(&bad_field).expect_err("reject FieldRef DeBruijn(2)");
    assert!(
        err_field.contains(E_NFD1_VIEW_INVALID_PROG),
        "got: {err_field}"
    );
}

#[test]
fn wave3_p2_2_depth_64_nested_if_succeeds_in_all_dag_view_styles() {
    let dir = TempDirGuard::create("wave3-p2-2-depth64");
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();

    let mut src = String::from("fn depth64_probe(%x: i64) -> i64 {\n  let mut %acc = copy %x\n");
    for d in 0..MAX_SW_NESTING_DEPTH {
        let indent = "  ".repeat(d + 1);
        src.push_str(&format!("{indent}if %x {{\n"));
    }
    let inner_indent = "  ".repeat(MAX_SW_NESTING_DEPTH + 1);
    src.push_str(&format!("{inner_indent}%acc = i64.add %acc, %x\n"));
    for d in (0..MAX_SW_NESTING_DEPTH).rev() {
        let indent = "  ".repeat(d + 1);
        src.push_str(&format!("{indent}}}\n"));
    }
    src.push_str("  ret %acc\n}\n");

    let prog1 = parse_store_world_ssa_with_resolver(&src, &resolver)
        .expect("depth-64 nested if must parse in noble-ssa-ast");
    let arena1 = FlatDagArena::from_store_world_prog(&prog1).expect("lower depth-64 to NFD1");
    let wire1 = arena1.encode_nfd1().expect("encode depth-64 NFD1");
    let nfd1_path = dir.path().join("depth64.nfd1");
    fs::write(&nfd1_path, &wire1).expect("write depth64.nfd1");

    for style in ["nssa", "rust", "c", "nssa-annotated"] {
        let out = Command::new(noble_bin())
            .args(["dag", "view"])
            .arg(&nfd1_path)
            .args(["--style", style, "--fn-name", "depth64_ok"])
            .output()
            .expect("run noble dag view on depth-64");
        assert!(
            out.status.success(),
            "depth-64 failed under --style {style}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let text = String::from_utf8(out.stdout).expect("depth-64 view utf8");
        if style == "nssa" {
            let prog2 =
                parse_store_world_ssa_with_resolver(&text, &resolver).expect("re-parse depth-64");
            let arena2 = FlatDagArena::from_store_world_prog(&prog2).expect("re-lower depth-64");
            assert_eq!(arena2.root_digest(), arena1.root_digest());
            assert_eq!(arena2.encode_nfd1().expect("re-encode depth-64"), wire1);
        } else {
            assert!(
                text.starts_with(NON_AUTHORITATIVE_VIEW_BANNER_PREFIX),
                "--style {style} missing banner"
            );
        }
    }
}

fn minimal_valid_prog(body: StoreWorldStmt) -> ReconstructedStoreWorldProg {
    ReconstructedStoreWorldProg {
        arity: 2,
        num_slots: 4,
        frame_bytes: 32,
        ret_slot: 0,
        body,
        entry_pre: StoreWorldEntryPre::default(),
        callees: Vec::new(),
        sw_callees: Vec::new(),
        sw_imports: Vec::new(),
    }
}

#[test]
fn wave3_p2_1_and_p3_3_store_world_semantic_negative_controls_and_explicit_nop_else() {
    let dummy_hash = Blake3Hex::from_digest_bytes(&[0x11u8; 32]);

    // 1. Direct read of uninitialized slot.
    let mut uninit_read = minimal_valid_prog(StoreWorldStmt::Copy { dst: 0, src: 4 });
    uninit_read.num_slots = 5;
    uninit_read.frame_bytes = 48;
    let err = render_store_world_prog_as_nssa(&uninit_read, "neg").expect_err("uninit read");
    assert!(err.contains(E_NFD1_VIEW_INVALID_PROG), "got: {err}");

    // 2. IfNz branch-only init read after IfNz (intersection drops slot 4).
    let mut if_branch_only = minimal_valid_prog(StoreWorldStmt::Pair(
        Box::new(StoreWorldStmt::IfNz {
            cond: 0,
            then_body: Box::new(StoreWorldStmt::SetConst { dst: 4, imm: 7 }),
            else_body: Box::new(StoreWorldStmt::Nop),
        }),
        Box::new(StoreWorldStmt::Copy { dst: 0, src: 4 }),
    ));
    if_branch_only.num_slots = 5;
    if_branch_only.frame_bytes = 48;
    let err =
        render_store_world_prog_as_nssa(&if_branch_only, "neg").expect_err("if branch-only init");
    assert!(err.contains(E_NFD1_VIEW_INVALID_PROG), "got: {err}");

    // 3. ForLoop body-only init read after loop (post-loop restores pre-loop def_init).
    let mut for_body_only = minimal_valid_prog(StoreWorldStmt::ForLoop {
        count_slot: 0,
        iter_slot: 4,
        body: Box::new(StoreWorldStmt::SetConst { dst: 5, imm: 9 }),
    });
    for_body_only.num_slots = 6;
    for_body_only.frame_bytes = 48;
    for_body_only.ret_slot = 5;
    let err =
        render_store_world_prog_as_nssa(&for_body_only, "neg").expect_err("for body-only ret");
    assert!(err.contains(E_NFD1_VIEW_INVALID_PROG), "got: {err}");

    // 4. Top-level BreakIf outside any ForLoop.
    let top_break = minimal_valid_prog(StoreWorldStmt::BreakIf { cond_slot: 0 });
    let err = render_store_world_prog_as_nssa(&top_break, "neg").expect_err("top-level break_if");
    assert!(err.contains(E_NFD1_VIEW_INVALID_PROG), "got: {err}");

    // 5. ForLoop with iter_slot == count_slot.
    let self_iter = minimal_valid_prog(StoreWorldStmt::ForLoop {
        count_slot: 0,
        iter_slot: 0,
        body: Box::new(StoreWorldStmt::Nop),
    });
    let err = render_store_world_prog_as_nssa(&self_iter, "neg").expect_err("iter == count");
    assert!(err.contains(E_NFD1_VIEW_INVALID_PROG), "got: {err}");

    // 6. Bad frame_bytes (not matching canonical 16-byte aligned num_slots * 8).
    let mut bad_frame = minimal_valid_prog(StoreWorldStmt::Nop);
    bad_frame.frame_bytes = 40;
    let err = render_store_world_prog_as_nssa(&bad_frame, "neg").expect_err("bad frame_bytes");
    assert!(err.contains(E_NFD1_VIEW_INVALID_PROG), "got: {err}");

    // 7. Out-of-order first-definition slot assignment (slot 5 before slot 4).
    let mut out_of_order = minimal_valid_prog(StoreWorldStmt::Pair(
        Box::new(StoreWorldStmt::SetConst { dst: 5, imm: 1 }),
        Box::new(StoreWorldStmt::SetConst { dst: 4, imm: 2 }),
    ));
    out_of_order.num_slots = 6;
    out_of_order.frame_bytes = 48;
    let err = render_store_world_prog_as_nssa(&out_of_order, "neg").expect_err("out-of-order slot");
    assert!(err.contains(E_NFD1_VIEW_INVALID_PROG), "got: {err}");

    // 8. Reserved ABI slot write (arity=2, writing slot 2 which is in arity..4).
    let reserved_slot = minimal_valid_prog(StoreWorldStmt::SetConst { dst: 2, imm: 1 });
    let err =
        render_store_world_prog_as_nssa(&reserved_slot, "neg").expect_err("reserved slot write");
    assert!(err.contains(E_NFD1_VIEW_INVALID_PROG), "got: {err}");

    // 9. Call with > 4 args and CallSW with 0 args.
    let mut call_too_many = minimal_valid_prog(StoreWorldStmt::Call {
        dst: 4,
        callee_idx: 0,
        callee_hash: dummy_hash.clone(),
        args: vec![0, 1, 0, 1, 0],
    });
    call_too_many.num_slots = 5;
    call_too_many.frame_bytes = 48;
    let err = render_store_world_prog_as_nssa(&call_too_many, "neg").expect_err("call >4 args");
    assert!(err.contains(E_NFD1_VIEW_INVALID_PROG), "got: {err}");

    let mut call_sw_empty = minimal_valid_prog(StoreWorldStmt::CallSW {
        dst: 4,
        callee_idx: 0,
        callee_hash: dummy_hash,
        args: Vec::new(),
    });
    call_sw_empty.num_slots = 5;
    call_sw_empty.frame_bytes = 48;
    let err = render_store_world_prog_as_nssa(&call_sw_empty, "neg").expect_err("call_sw 0 args");
    assert!(err.contains(E_NFD1_VIEW_INVALID_PROG), "got: {err}");

    // 10. Invalid entry_pre bounds: arg >= arity, len >= 2^62, bad WritableTableExtent, lo > hi.
    let mut bad_pre_arg = minimal_valid_prog(StoreWorldStmt::Nop);
    bad_pre_arg.entry_pre.readable_const.push((2, 64));
    let err = render_store_world_prog_as_nssa(&bad_pre_arg, "neg").expect_err("pre arg >= arity");
    assert!(err.contains(E_NFD1_VIEW_INVALID_PROG), "got: {err}");

    let mut bad_pre_len = minimal_valid_prog(StoreWorldStmt::Nop);
    bad_pre_len.entry_pre.writable_const.push((0, 1u64 << 62));
    let err = render_store_world_prog_as_nssa(&bad_pre_len, "neg").expect_err("pre len >= 2^62");
    assert!(err.contains(E_NFD1_VIEW_INVALID_PROG), "got: {err}");

    let mut bad_pre_table = minimal_valid_prog(StoreWorldStmt::Nop);
    bad_pre_table
        .entry_pre
        .writable_tables
        .push(WritableTableExtent {
            ptr_arg: 0,
            cap_arg: 1,
            elem_stride: 3, // non-power-of-two stride
            max_cap: 16,
        });
    let err = render_store_world_prog_as_nssa(&bad_pre_table, "neg").expect_err("bad table stride");
    assert!(err.contains(E_NFD1_VIEW_INVALID_PROG), "got: {err}");

    let mut bad_pre_bounds = minimal_valid_prog(StoreWorldStmt::Nop);
    bad_pre_bounds.entry_pre.arg_bounds.push((1, 10, 5));
    let err = render_store_world_prog_as_nssa(&bad_pre_bounds, "neg").expect_err("lo > hi");
    assert!(err.contains(E_NFD1_VIEW_INVALID_PROG), "got: {err}");

    // 11. Nesting depth 65 rejected fail-closed.
    let mut deep_stmt = StoreWorldStmt::BinOp {
        op: ScalarBinOp::Add,
        dst: 0,
        lhs: 0,
        rhs: 1,
    };
    for _ in 0..=MAX_SW_NESTING_DEPTH {
        deep_stmt = StoreWorldStmt::IfNz {
            cond: 0,
            then_body: Box::new(deep_stmt),
            else_body: Box::new(StoreWorldStmt::Nop),
        };
    }
    let too_deep = minimal_valid_prog(deep_stmt);
    let err = render_store_world_prog_as_nssa(&too_deep, "neg").expect_err("depth 65");
    assert!(err.contains(E_NFD1_VIEW_INVALID_PROG), "got: {err}");

    // 12. P3-3: Explicit Pair(Nop, Nop) else tree is rendered as an explicit else block.
    let pair_nop_else = minimal_valid_prog(StoreWorldStmt::IfNz {
        cond: 0,
        then_body: Box::new(StoreWorldStmt::Nop),
        else_body: Box::new(StoreWorldStmt::Pair(
            Box::new(StoreWorldStmt::Nop),
            Box::new(StoreWorldStmt::Nop),
        )),
    });
    let rendered_pair_else =
        render_store_world_prog_as_nssa(&pair_nop_else, "explicit_else").expect("render else");
    assert!(
        rendered_pair_else.contains("} else {"),
        "explicit Pair(Nop, Nop) else must not be silently dropped: {rendered_pair_else}"
    );
}

#[test]
fn wave3_p3_1_and_p3_2_ancestor_symlink_read_rejection_and_upfront_fn_name_check() {
    let dir = TempDirGuard::create("wave3-p3-symlink-fn");
    let kernel = repo_root().join("kernels/os/os_linear_ring.nssa");

    // P3-2: invalid fn_name fails closed BEFORE decoding/lifting NFD1 bytes.
    let bad_fn_err = view_nfd1_bytes(b"BAD!", "bad.nfd1", DagViewStyle::Nssa, "123-bad")
        .expect_err("invalid fn_name must fail before decoding bytes");
    assert_eq!(bad_fn_err.code, E_NFD1_VIEW_INVALID_FN_NAME);
    assert_eq!(bad_fn_err.exit_code, 2);

    // P3-1: symlink in ancestor directory component is rejected by inspect and view.
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let real_dir = dir.path().join("real_dir");
        fs::create_dir_all(&real_dir).expect("create real_dir");
        let real_nfd1 = real_dir.join("valid.nfd1");
        let enc = Command::new(noble_bin())
            .args(["dag", "encode"])
            .arg(&kernel)
            .args(["--out"])
            .arg(&real_nfd1)
            .output()
            .expect("encode valid.nfd1");
        assert!(enc.status.success());

        let link_dir = dir.path().join("link_dir");
        symlink(&real_dir, &link_dir).expect("create ancestor symlink");
        let via_ancestor_symlink = link_dir.join("valid.nfd1");

        let ins_out = Command::new(noble_bin())
            .args(["dag", "inspect"])
            .arg(&via_ancestor_symlink)
            .output()
            .expect("run inspect via ancestor symlink");
        assert!(!ins_out.status.success());
        assert!(
            String::from_utf8_lossy(&ins_out.stderr).contains(E_NDAG_IO),
            "expected {E_NDAG_IO} from inspect, got: {}",
            String::from_utf8_lossy(&ins_out.stderr)
        );

        let view_out = Command::new(noble_bin())
            .args(["dag", "view"])
            .arg(&via_ancestor_symlink)
            .output()
            .expect("run view via ancestor symlink");
        assert!(!view_out.status.success());
        assert!(
            String::from_utf8_lossy(&view_out.stderr).contains(E_NDAG_IO),
            "expected {E_NDAG_IO} from view, got: {}",
            String::from_utf8_lossy(&view_out.stderr)
        );
    }
}
