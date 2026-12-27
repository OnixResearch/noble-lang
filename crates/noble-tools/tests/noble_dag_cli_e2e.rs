#![forbid(unsafe_code)]
//! E2E integration tests for the Unison-style `noble dag` CLI (`encode`, `inspect`, `diff`)
//! backed by `noble_verify_ext::flat_ssa_dag::FlatDagArena` (`NFD1`).

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_ssa_ast::{
    ast::StoreWorldStmt, builtins::BuiltinCalleeResolver,
    parser::parse_store_world_ssa_with_resolver,
};
use noble_store_core::flat_dag_store::{E_FLAT_DAG_BLOB_NOT_FOUND, E_FLAT_DAG_ROOT_MISMATCH};
use noble_tools::dag_cli::{
    DAG_DIFF_SCHEMA_V1, DAG_ENCODE_SCHEMA_V1, DAG_INSPECT_SCHEMA_V1, DAG_STORE_GET_SCHEMA_V1,
    DAG_STORE_PUT_SCHEMA_V1, E_NDAG_DIFF_MISMATCH, E_NDAG_STORE, E_NDAG_USAGE,
};
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_ext::{
    flat_ssa_dag::{
        count_store_world_stmt_tree_nodes, FlatDagArena, E_FLAT_DAG_DIGEST_MISMATCH,
        E_FLAT_DAG_MAGIC, E_FLAT_DAG_TRUNCATED, FLAT_DAG_WIRE_MAGIC,
    },
    recipe::alpha_rename_nssa_ident,
    refinement_types::{canonicalize_pred_with_binder, parse_refine_pred, RefinePrimType},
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
