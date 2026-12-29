#![forbid(unsafe_code)]
//! End-to-end integration tests for the Unison-grade `noble ucm` CLI across all 12 subcommands
//! plus fail-closed negative controls.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_store_core::merkle_world::NPKG_V3_MAGIC;
use noble_tools::ucm_cli::{
    UCM_ADD_SCHEMA_V1, UCM_ALIAS_SCHEMA_V1, UCM_DIFF_SCHEMA_V1, UCM_FIND_SCHEMA_V1,
    UCM_INIT_SCHEMA_V1, UCM_MERGE_SCHEMA_V1, UCM_MOVE_SCHEMA_V1, UCM_REMOTE_PACK_SCHEMA_V1,
    UCM_REMOTE_VERIFY_SCHEMA_V1, UCM_SCRATCH_SCHEMA_V1, UCM_UPDATE_SCHEMA_V1, UCM_VIEW_SCHEMA_V1,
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
            "noble-ucm-cli-e2e-{label}-{}-{id}",
            std::process::id()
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

const NSSA_ADD_V1: &str = "\
fn add_v1(%a: i64, %b: i64) -> i64 {
  %s = i64.add %a, %b
  ret %s
}
";

const NSSA_ADD_ALPHA_RENAMED: &str = "\
fn add_alpha(%x: i64, %y: i64) -> i64 {
  %sum = i64.add %x, %y
  ret %sum
}
";

const NSSA_ADD_V2: &str = "\
fn add_v2(%a: i64, %b: i64) -> i64 {
  %c = const 1
  %t = i64.add %a, %b
  %out = i64.add %t, %c
  ret %out
}
";

const NSSA_XOR_SAME_SIG: &str = "\
fn xor_pair(%a: i64, %b: i64) -> i64 {
  %out = i64.xor %a, %b
  ret %out
}
";

const NSSA_UNARY: &str = "\
fn inc_one(%x: i64) -> i64 {
  %one = const 1
  %out = i64.add %x, %one
  ret %out
}
";

#[test]
fn ucm_full_lifecycle_add_update_move_alias_view_find_diff_and_scratch() {
    let dir = TempDirGuard::create("lifecycle");
    let store = dir.path().join("store");
    let store_s = store.to_str().expect("utf8 path");

    let f_add_v1 = dir.path().join("add_v1.nssa");
    let f_add_alpha = dir.path().join("add_alpha.nssa");
    let f_add_v2 = dir.path().join("add_v2.nssa");
    let f_xor = dir.path().join("xor.nssa");
    let f_unary = dir.path().join("unary.nssa");
    fs::write(&f_add_v1, NSSA_ADD_V1).expect("write");
    fs::write(&f_add_alpha, NSSA_ADD_ALPHA_RENAMED).expect("write");
    fs::write(&f_add_v2, NSSA_ADD_V2).expect("write");
    fs::write(&f_xor, NSSA_XOR_SAME_SIG).expect("write");
    fs::write(&f_unary, NSSA_UNARY).expect("write");

    let spec_hex = "a".repeat(64);

    // 1. init main branch
    let init_j = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    assert_eq!(init_j["schema"], UCM_INIT_SCHEMA_V1);
    assert_eq!(init_j["branch"], "main");
    assert_eq!(init_j["generation"], 0);
    assert_eq!(init_j["execution_admitted"], false);

    // Duplicate init fails closed
    let dup_init = run_ucm(&["init", "--store", store_s]);
    assert!(!dup_init.status.success());
    assert!(String::from_utf8_lossy(&dup_init.stderr).contains("E_NUCM_BRANCH_EXISTS"));

    // 2. add leaf, mid (callee=leaf), top (callee=mid), and unary
    let add_leaf = run_ucm_json_ok(&[
        "add",
        f_add_v1.to_str().expect("p"),
        "--as",
        "math.leaf",
        "--store",
        store_s,
        "--spec-id",
        &spec_hex,
        "--json",
    ]);
    assert_eq!(add_leaf["schema"], UCM_ADD_SCHEMA_V1);
    let leaf_root = add_leaf["dag_root"].as_str().expect("root").to_string();
    let leaf_blob = add_leaf["dag_blob"].as_str().expect("blob").to_string();
    let pair_sig = add_leaf["signature_digest"]
        .as_str()
        .expect("sig")
        .to_string();

    let add_mid = run_ucm_json_ok(&[
        "add",
        f_xor.to_str().expect("p"),
        "--as",
        "math.mid",
        "--store",
        store_s,
        "--callee-root",
        &leaf_root,
        "--json",
    ]);
    let mid_root = add_mid["dag_root"].as_str().expect("mid root").to_string();
    // Same parameter/return signature as math.leaf!
    assert_eq!(add_mid["signature_digest"], pair_sig);

    let _add_top = run_ucm_json_ok(&[
        "add",
        f_unary.to_str().expect("p"),
        "--as",
        "app.top",
        "--store",
        store_s,
        "--callee-root",
        &mid_root,
        "--json",
    ]);

    // 3. scratchpad loop: first miss, second O(1) cache hit!
    let scr1 = run_ucm_json_ok(&[
        "scratch",
        f_add_v2.to_str().expect("p"),
        "--as",
        "math.leaf",
        "--store",
        store_s,
        "--once",
        "--json",
    ]);
    assert_eq!(scr1["schema"], UCM_SCRATCH_SCHEMA_V1);
    assert_eq!(scr1["cache_hit"], false);
    assert_eq!(scr1["exists_in_branch"], true);
    assert_eq!(scr1["alpha_equivalent"], false);
    assert_eq!(scr1["affected_dependents"], serde_json::json!(["app.top", "math.mid"]));
    assert_eq!(scr1["execution_admitted"], false);

    let scr2 = run_ucm_json_ok(&[
        "scratch",
        f_add_v2.to_str().expect("p"),
        "--as",
        "math.leaf",
        "--store",
        store_s,
        "--once",
        "--json",
    ]);
    assert_eq!(scr2["cache_hit"], true);
    assert_eq!(scr2["dag_root"], scr1["dag_root"]);

    // 4. update with alpha-renamed file -> alpha_equivalent=true, 0 affected dependents
    let upd_alpha = run_ucm_json_ok(&[
        "update",
        f_add_alpha.to_str().expect("p"),
        "--as",
        "math.leaf",
        "--store",
        store_s,
        "--json",
    ]);
    assert_eq!(upd_alpha["schema"], UCM_UPDATE_SCHEMA_V1);
    assert_eq!(upd_alpha["alpha_equivalent"], true);
    assert_eq!(upd_alpha["affected_dependents"], serde_json::json!([]));
    assert_eq!(upd_alpha["dag_root"], leaf_root);

    // 5. update with semantic change -> exact reverse-dep propagation frontier
    let upd_sem = run_ucm_json_ok(&[
        "update",
        f_add_v2.to_str().expect("p"),
        "--as",
        "math.leaf",
        "--store",
        store_s,
        "--json",
    ]);
    assert_eq!(upd_sem["alpha_equivalent"], false);
    assert_eq!(
        upd_sem["affected_dependents"],
        serde_json::json!(["app.top", "math.mid"])
    );
    let leaf_v2_root = upd_sem["dag_root"].as_str().expect("v2 root").to_string();
    let leaf_v2_blob = upd_sem["dag_blob"].as_str().expect("v2 blob").to_string();
    assert_ne!(leaf_v2_root, leaf_root);
    assert_ne!(leaf_v2_blob, leaf_blob);

    // 6. zero-cost move & alias preserve exact dag_blob and dag_root
    let mv_j = run_ucm_json_ok(&[
        "move",
        "math.leaf",
        "math.leaf_renamed",
        "--store",
        store_s,
        "--json",
    ]);
    assert_eq!(mv_j["schema"], UCM_MOVE_SCHEMA_V1);
    assert_eq!(mv_j["dag_root"], leaf_v2_root);
    assert_eq!(mv_j["dag_blob"], leaf_v2_blob);
    assert_eq!(mv_j["zero_cost_recompilation"], true);

    let al_j = run_ucm_json_ok(&[
        "alias",
        "math.leaf_renamed",
        "compat.leaf",
        "--store",
        store_s,
        "--json",
    ]);
    assert_eq!(al_j["schema"], UCM_ALIAS_SCHEMA_V1);
    assert_eq!(al_j["dag_root"], leaf_v2_root);
    assert_eq!(al_j["dag_blob"], leaf_v2_blob);

    // 7. view by path and by #hash_prefix + write scratchpad --out + rust style
    let view_out = dir.path().join("projected.nssa");
    let view_path = run_ucm_json_ok(&[
        "view",
        "math.leaf_renamed",
        "--store",
        store_s,
        "--style",
        "nssa",
        "--out",
        view_out.to_str().expect("out"),
        "--json",
    ]);
    assert_eq!(view_path["schema"], UCM_VIEW_SCHEMA_V1);
    assert_eq!(view_path["dag_root"], leaf_v2_root);
    let written_nssa = fs::read_to_string(&view_out).expect("read projected .nssa");
    assert!(written_nssa.contains("fn leaf_renamed("));

    let hash_sel = format!("#{}", &mid_root[..12]);
    let view_hash = run_ucm_json_ok(&[
        "view",
        &hash_sel,
        "--store",
        store_s,
        "--style",
        "rust",
        "--json",
    ]);
    assert_eq!(view_hash["path"], "math.mid");
    assert!(view_hash["rendered"]
        .as_str()
        .expect("rust view")
        .contains("NON_AUTHORITATIVE_VIEW_ONLY"));

    // 8. find by --sig, --prefix, --spec-id
    let found_sig = run_ucm_json_ok(&["find", "--store", store_s, "--sig", &pair_sig, "--json"]);
    assert_eq!(found_sig["schema"], UCM_FIND_SCHEMA_V1);
    assert_eq!(found_sig["count"], 3);

    let found_spec =
        run_ucm_json_ok(&["find", "--store", store_s, "--spec-id", &spec_hex, "--json"]);
    assert_eq!(found_spec["count"], 2);

    // 9. diff across branches detects same-hash rename
    let _init_b2 = run_ucm_json_ok(&["init", "--store", store_s, "--branch", "b2", "--json"]);
    let _ = run_ucm_json_ok(&[
        "add",
        f_add_v2.to_str().expect("p"),
        "--as",
        "old.name",
        "--store",
        store_s,
        "--branch",
        "b2",
        "--json",
    ]);
    let _init_b3 = run_ucm_json_ok(&["init", "--store", store_s, "--branch", "b3", "--json"]);
    let _ = run_ucm_json_ok(&[
        "add",
        f_add_v2.to_str().expect("p"),
        "--as",
        "new.name",
        "--store",
        store_s,
        "--branch",
        "b3",
        "--json",
    ]);
    let diff_j = run_ucm_json_ok(&["diff", "b2", "b3", "--store", store_s, "--json"]);
    assert_eq!(diff_j["schema"], UCM_DIFF_SCHEMA_V1);
    assert_eq!(diff_j["renamed_same_hash"].as_array().expect("arr").len(), 1);
    assert_eq!(diff_j["renamed_same_hash"][0]["old_path"], "old.name");
    assert_eq!(diff_j["renamed_same_hash"][0]["new_path"], "new.name");
}

#[test]
fn ucm_merge_clean_and_conflict_negative_control() {
    let dir = TempDirGuard::create("merge");
    let store = dir.path().join("store");
    let store_s = store.to_str().expect("utf8");

    let f_v1 = dir.path().join("v1.nssa");
    let f_v2 = dir.path().join("v2.nssa");
    let f_xor = dir.path().join("xor.nssa");
    fs::write(&f_v1, NSSA_ADD_V1).expect("write");
    fs::write(&f_v2, NSSA_ADD_V2).expect("write");
    fs::write(&f_xor, NSSA_XOR_SAME_SIG).expect("write");

    for b in ["base", "ours", "theirs", "div_ours", "div_theirs"] {
        let _ = run_ucm_json_ok(&["init", "--store", store_s, "--branch", b, "--json"]);
        let _ = run_ucm_json_ok(&[
            "add",
            f_v1.to_str().expect("p"),
            "--as",
            "shared.fn",
            "--store",
            store_s,
            "--branch",
            b,
            "--json",
        ]);
    }

    // Clean merge: ours adds a.one, theirs adds b.two, both update shared.fn to identical v2 hash
    let _ = run_ucm_json_ok(&[
        "add",
        f_xor.to_str().expect("p"),
        "--as",
        "a.one",
        "--store",
        store_s,
        "--branch",
        "ours",
        "--json",
    ]);
    let _ = run_ucm_json_ok(&[
        "update",
        f_v2.to_str().expect("p"),
        "--as",
        "shared.fn",
        "--store",
        store_s,
        "--branch",
        "ours",
        "--json",
    ]);
    let _ = run_ucm_json_ok(&[
        "add",
        f_v2.to_str().expect("p"),
        "--as",
        "b.two",
        "--store",
        store_s,
        "--branch",
        "theirs",
        "--json",
    ]);
    let _ = run_ucm_json_ok(&[
        "update",
        f_v2.to_str().expect("p"),
        "--as",
        "shared.fn",
        "--store",
        store_s,
        "--branch",
        "theirs",
        "--json",
    ]);

    let merged = run_ucm_json_ok(&[
        "merge",
        "--base",
        "base",
        "--ours",
        "ours",
        "--theirs",
        "theirs",
        "--into",
        "merged_clean",
        "--store",
        store_s,
        "--json",
    ]);
    assert_eq!(merged["schema"], UCM_MERGE_SCHEMA_V1);
    assert_eq!(merged["clean"], true);
    assert_eq!(merged["term_count"], 3);
    assert_eq!(merged["execution_admitted"], false);

    // Divergent conflict must fail closed and NOT create target branch
    let _ = run_ucm_json_ok(&[
        "update",
        f_v2.to_str().expect("p"),
        "--as",
        "shared.fn",
        "--store",
        store_s,
        "--branch",
        "div_ours",
        "--json",
    ]);
    let _ = run_ucm_json_ok(&[
        "update",
        f_xor.to_str().expect("p"),
        "--as",
        "shared.fn",
        "--store",
        store_s,
        "--branch",
        "div_theirs",
        "--json",
    ]);

    let conflict_out = run_ucm(&[
        "merge",
        "--base",
        "base",
        "--ours",
        "div_ours",
        "--theirs",
        "div_theirs",
        "--into",
        "merged_bad",
        "--store",
        store_s,
        "--json",
    ]);
    assert!(!conflict_out.status.success());
    assert!(String::from_utf8_lossy(&conflict_out.stderr).contains("E_NUCM_MERGE_CONFLICT"));
    let conflict_json: Value =
        serde_json::from_slice(&conflict_out.stdout).expect("conflict JSON");
    assert_eq!(conflict_json["clean"], false);
    assert_eq!(conflict_json["conflicts"].as_array().expect("arr").len(), 1);
    assert!(!store.join("ucm-branches/merged_bad.head").exists());
}

#[test]
fn ucm_remote_pack_and_verify_with_tamper_and_container_negative_controls() {
    let dir = TempDirGuard::create("remote");
    let src_store = dir.path().join("src_store");
    let dst_store = dir.path().join("dst_store");
    let src_s = src_store.to_str().expect("utf8");
    let dst_s = dst_store.to_str().expect("utf8");

    let f_leaf = dir.path().join("leaf.nssa");
    let f_top = dir.path().join("top.nssa");
    fs::write(&f_leaf, NSSA_ADD_V1).expect("write");
    fs::write(&f_top, NSSA_XOR_SAME_SIG).expect("write");

    let npkg_ok = dir.path().join("kernel.npkg");
    let mut npkg_bytes = NPKG_V3_MAGIC.to_vec();
    npkg_bytes.extend_from_slice(b"synthetic-npkg-v3-payload-bytes");
    fs::write(&npkg_ok, &npkg_bytes).expect("write npkg v3");

    let npkg_bad = dir.path().join("bad.unpkg");
    fs::write(&npkg_bad, b"UNPK\x01\x00\x00\x00not-npkg-v3").expect("write unpkg");

    let _ = run_ucm_json_ok(&["init", "--store", src_s, "--json"]);
    let leaf_j = run_ucm_json_ok(&[
        "add",
        f_leaf.to_str().expect("p"),
        "--as",
        "pkg.leaf",
        "--store",
        src_s,
        "--json",
    ]);
    let leaf_root = leaf_j["dag_root"].as_str().expect("root").to_string();
    let _ = run_ucm_json_ok(&[
        "add",
        f_top.to_str().expect("p"),
        "--as",
        "pkg.top",
        "--store",
        src_s,
        "--callee-root",
        &leaf_root,
        "--json",
    ]);

    let bundle_path = dir.path().join("bundle.json");
    let pack_j = run_ucm_json_ok(&[
        "remote-pack",
        "pkg.top",
        "--npkg",
        npkg_ok.to_str().expect("npkg"),
        "--store",
        src_s,
        "--out",
        bundle_path.to_str().expect("out"),
        "--json",
    ]);
    assert_eq!(pack_j["schema"], UCM_REMOTE_PACK_SCHEMA_V1);
    assert_eq!(pack_j["closure_blob_count"], 3);
    assert_eq!(pack_j["execution_admitted"], false);

    // Import into clean destination store
    let verify_j = run_ucm_json_ok(&[
        "remote-verify",
        "--bundle",
        bundle_path.to_str().expect("bundle"),
        "--store",
        dst_s,
        "--json",
    ]);
    assert_eq!(verify_j["schema"], UCM_REMOTE_VERIFY_SCHEMA_V1);
    assert_eq!(verify_j["verified_blobs"], 3);
    assert_eq!(verify_j["imported_blobs"], 3);
    assert_eq!(verify_j["execution_admitted"], false);
    assert!(verify_j["admission_note"]
        .as_str()
        .expect("note")
        .contains("Gate 17"));

    // Negative control 1: non-.npkg-v3 container rejected on remote-pack
    let bad_pack_out = dir.path().join("bad_pack.json");
    let bad_pack = run_ucm(&[
        "remote-pack",
        "pkg.top",
        "--npkg",
        npkg_bad.to_str().expect("bad"),
        "--store",
        src_s,
        "--out",
        bad_pack_out.to_str().expect("out"),
    ]);
    assert!(!bad_pack.status.success());
    assert!(String::from_utf8_lossy(&bad_pack.stderr).contains("E_UCM_INVALID_NPKG_V3"));

    // Negative control 2: 1-bit tamper in remote bundle payload rejected fail-closed
    let mut bundle_val: Value =
        serde_json::from_slice(&fs::read(&bundle_path).expect("read bundle")).expect("parse");
    let npkg_key = bundle_val["npkg_v3_blob"]
        .as_str()
        .expect("npkg key")
        .to_string();
    let orig_hex = bundle_val["blobs_hex"][&npkg_key]
        .as_str()
        .expect("orig hex")
        .to_string();
    let mut tampered_chars: Vec<char> = orig_hex.chars().collect();
    let last_idx = tampered_chars.len() - 1;
    tampered_chars[last_idx] = if tampered_chars[last_idx] == '0' {
        '1'
    } else {
        '0'
    };
    let tampered_hex: String = tampered_chars.into_iter().collect();
    bundle_val["blobs_hex"][&npkg_key] = Value::String(tampered_hex);
    let tampered_bundle = dir.path().join("tampered.json");
    fs::write(
        &tampered_bundle,
        serde_json::to_vec_pretty(&bundle_val).expect("ser"),
    )
    .expect("write tampered");

    let tamper_dst = dir.path().join("tamper_dst");
    let tamper_res = run_ucm(&[
        "remote-verify",
        "--bundle",
        tampered_bundle.to_str().expect("p"),
        "--store",
        tamper_dst.to_str().expect("p"),
    ]);
    assert!(!tamper_res.status.success());
    assert!(String::from_utf8_lossy(&tamper_res.stderr).contains("E_NUCM_REMOTE_TAMPER"));

    // Negative control 3: forged execution_admitted=true rejected fail-closed
    let mut forged_val: Value =
        serde_json::from_slice(&fs::read(&bundle_path).expect("read bundle")).expect("parse");
    forged_val["execution_admitted"] = Value::Bool(true);
    let forged_bundle = dir.path().join("forged.json");
    fs::write(
        &forged_bundle,
        serde_json::to_vec_pretty(&forged_val).expect("ser"),
    )
    .expect("write forged");
    let forged_res = run_ucm(&[
        "remote-verify",
        "--bundle",
        forged_bundle.to_str().expect("p"),
        "--store",
        dst_s,
    ]);
    assert!(!forged_res.status.success());
    assert!(String::from_utf8_lossy(&forged_res.stderr).contains("E_NUCM_REMOTE_BUNDLE_INVALID"));

    // Negative control 4: invalid UCM path rejected fail-closed
    let bad_path_res = run_ucm(&[
        "add",
        f_leaf.to_str().expect("p"),
        "--as",
        "../escape",
        "--store",
        src_s,
    ]);
    assert!(!bad_path_res.status.success());
    assert!(String::from_utf8_lossy(&bad_path_res.stderr).contains("E_UCM_INVALID_PATH"));
}
