#![forbid(unsafe_code)]
//! End-to-end CLI integration tests for `noble ucm effects` (single-term inspect/budget verification
//! and namespace capability-filtered queries, plus fail-closed negative controls).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_store_core::ucm_effects::{
    E_UCM_CAPABILITY_EXCEEDED, E_UCM_CT_LEVEL_BELOW_MIN, E_UCM_INVALID_EFFECT_MASK,
    E_UCM_INVALID_EFFECT_QUERY, UCM_CT_CLASSIFICATION_NOTE,
};
use noble_tools::ucm_cli::E_NUCM_AMBIGUOUS_HASH;
use noble_tools::ucm_effects_cli::{UCM_EFFECTS_QUERY_SCHEMA_V1, UCM_EFFECTS_SCHEMA_V1};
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
            "noble-ucm-effects-cli-e2e-{label}-{}-{id}",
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

const NSSA_PURE_ADD: &str = "\
@pre has_world_token false
fn pure_add(%a: i64, %b: i64) -> i64 {
  %s = i64.add %a, %b
  ret %s
}
";

const NSSA_READ_LOOP: &str = "\
@pre has_world_token false
@pre readable_const 0 64
fn read_loop_sum(buf.u8 %src, %n: i64) -> i64 {
  %acc = const 0
  %c8 = const 8
  %mask = const 56
  for %i in 0..%n {
    %off0 = i64.mul %i, %c8
    %off = i64.and %off0, %mask
    %v = buf.load.u64 %src, %off
    %acc = i64.add %acc, %v
  }
  ret %acc
}
";

const NSSA_WRITE_WORLD_BRANCH: &str = "\
@pre has_world_token true
@pre writable_table 0 1 8 16
fn os_kv_write_branch(buf.u8 %tbl, %cap: i64, %flag: i64, %val: i64) -> i64 {
  %c0 = const 0
  %out = const 0
  if %flag {
    buf.store.u64 %tbl, %c0, %val
    %out = const 1
  } else {
    %out = const 2
  }
  ret %out
}
";

#[test]
fn ucm_effects_cli_single_term_inspect_budget_and_transitive_refusal() {
    let guard = TempDirGuard::create("single-term");
    let store_dir = guard.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store path");

    let pure_file = guard.path().join("pure_add.nssa");
    let loop_file = guard.path().join("read_loop.nssa");
    let write_file = guard.path().join("write_branch.nssa");
    fs::write(&pure_file, NSSA_PURE_ADD).expect("write pure_add");
    fs::write(&loop_file, NSSA_READ_LOOP).expect("write read_loop");
    fs::write(&write_file, NSSA_WRITE_WORLD_BRANCH).expect("write write_branch");

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let added_pure = run_ucm_json_ok(&[
        "add",
        pure_file.to_str().expect("utf8"),
        "--as",
        "math.pure_add",
        "--store",
        store_s,
        "--json",
    ]);
    let pure_root = added_pure["dag_root"].as_str().expect("pure dag_root");

    let added_loop = run_ucm_json_ok(&[
        "add",
        loop_file.to_str().expect("utf8"),
        "--as",
        "buf.read_loop",
        "--store",
        store_s,
        "--json",
    ]);
    let loop_root = added_loop["dag_root"].as_str().expect("loop dag_root");
    let _ = run_ucm_json_ok(&[
        "alias",
        "buf.read_loop",
        "buf.read_loop_alias",
        "--store",
        store_s,
        "--json",
    ]);
    let added_write = run_ucm_json_ok(&[
        "add",
        write_file.to_str().expect("utf8"),
        "--as",
        "os.kv.put",
        "--store",
        store_s,
        "--json",
    ]);
    let write_root = added_write["dag_root"].as_str().expect("write dag_root");

    // Add a seemingly pure caller linked to `os.kv.put` via --callee-root.
    let _ = run_ucm_json_ok(&[
        "add",
        pure_file.to_str().expect("utf8"),
        "--as",
        "app.calls_kv",
        "--callee-root",
        write_root,
        "--store",
        store_s,
        "--json",
    ]);

    // 1. Single-term inspect of pure term with --pure --min-ct 2 succeeds.
    let pure_rep = run_ucm_json_ok(&[
        "effects",
        "math.pure_add",
        "--store",
        store_s,
        "--pure",
        "--min-ct",
        "2",
        "--json",
    ]);
    assert_eq!(pure_rep["schema"], UCM_EFFECTS_SCHEMA_V1);
    assert_eq!(pure_rep["ok"], true);
    assert_eq!(pure_rep["is_pure"], true);
    assert_eq!(pure_rep["static_ct_level"], 2);
    assert_eq!(pure_rep["direct_effects"], serde_json::json!(["pure"]));
    assert_eq!(pure_rep["transitive_effects"], serde_json::json!(["pure"]));
    assert_eq!(pure_rep["callee_chain_count"], 0);
    assert_eq!(pure_rep["budget_checked"], true);
    assert_eq!(pure_rep["ct_classification_note"], UCM_CT_CLASSIFICATION_NOTE);
    assert_eq!(pure_rep["execution_admitted"], false);

    // 2. Hash selector (`#<prefix>`) succeeds when all aliases agree on callee_roots & effects,
    //    and fails closed with E_NUCM_AMBIGUOUS_HASH when aliases diverge (pure_add vs calls_kv).
    let loop_hash_sel = format!("#{}", &loop_root[..12]);
    let hash_rep = run_ucm_json_ok(&["effects", &loop_hash_sel, "--store", store_s, "--json"]);
    assert_eq!(hash_rep["dag_root"], loop_root);
    assert_eq!(
        hash_rep["aliases"],
        serde_json::json!(["buf.read_loop_alias"])
    );
    assert_eq!(hash_rep["execution_admitted"], false);

    let ambig_pure_sel = format!("#{}", &pure_root[..12]);
    let ambig_out = run_ucm(&["effects", &ambig_pure_sel, "--store", store_s, "--json"]);
    assert!(!ambig_out.status.success());
    let ambig_stderr = String::from_utf8_lossy(&ambig_out.stderr);
    assert!(
        ambig_stderr.contains(E_NUCM_AMBIGUOUS_HASH),
        "expected {E_NUCM_AMBIGUOUS_HASH} for divergent pure_add/calls_kv aliases, got: {ambig_stderr}"
    );

    // 3. Read+loop passes --max-effect mem-read,loop --min-ct 1, fails --min-ct 2 & --pure.
    let loop_ok = run_ucm_json_ok(&[
        "effects",
        "buf.read_loop",
        "--store",
        store_s,
        "--max-effect",
        "mem-read,loop",
        "--min-ct",
        "1",
        "--json",
    ]);
    assert_eq!(loop_ok["static_ct_level"], 1);
    assert_eq!(
        loop_ok["direct_effects"],
        serde_json::json!(["mem-read", "loop"])
    );
    assert_eq!(loop_ok["execution_admitted"], false);

    let loop_ct_fail = run_ucm(&[
        "effects",
        "buf.read_loop",
        "--store",
        store_s,
        "--min-ct",
        "2",
        "--json",
    ]);
    assert!(!loop_ct_fail.status.success());
    let ct_stderr = String::from_utf8_lossy(&loop_ct_fail.stderr);
    assert!(
        ct_stderr.contains(E_UCM_CT_LEVEL_BELOW_MIN),
        "expected {E_UCM_CT_LEVEL_BELOW_MIN} in stderr, got: {ct_stderr}"
    );

    // 4. Transitive capability escalation: app.calls_kv has direct=["pure"] but fails --pure!
    let esc_inspect =
        run_ucm_json_ok(&["effects", "app.calls_kv", "--store", store_s, "--json"]);
    assert_eq!(esc_inspect["direct_effects"], serde_json::json!(["pure"]));
    assert_eq!(
        esc_inspect["transitive_effects"],
        serde_json::json!(["mem-write", "world", "branch"])
    );
    assert_eq!(
        esc_inspect["advisory_role_hints"],
        serde_json::json!(["cap-kv"])
    );
    assert_eq!(esc_inspect["static_ct_level"], 1);
    assert_eq!(esc_inspect["callee_chain_count"], 1);
    assert_eq!(esc_inspect["execution_admitted"], false);

    let esc_refused = run_ucm(&[
        "effects",
        "app.calls_kv",
        "--store",
        store_s,
        "--pure",
        "--json",
    ]);
    assert!(!esc_refused.status.success());
    let esc_stderr = String::from_utf8_lossy(&esc_refused.stderr);
    assert!(
        esc_stderr.contains(E_UCM_CAPABILITY_EXCEEDED),
        "expected {E_UCM_CAPABILITY_EXCEEDED} in stderr, got: {esc_stderr}"
    );
    assert!(
        esc_stderr.contains("mem-write") && esc_stderr.contains("world"),
        "expected forbidden capability labels in stderr, got: {esc_stderr}"
    );

    // 5. Text output mode also emits honest execution_admitted=false and note.
    let text_out = run_ucm(&["effects", "math.pure_add", "--store", store_s]);
    assert!(text_out.status.success());
    let text_stdout = String::from_utf8_lossy(&text_out.stdout);
    assert!(text_stdout.contains("execution_admitted : false"));
    assert!(text_stdout.contains(UCM_CT_CLASSIFICATION_NOTE));
}

#[test]
fn ucm_effects_cli_namespace_query_and_fail_closed_no_mkdir() {
    let guard = TempDirGuard::create("namespace-query");
    let store_dir = guard.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store path");

    let pure_file = guard.path().join("pure_add.nssa");
    let loop_file = guard.path().join("read_loop.nssa");
    let write_file = guard.path().join("write_branch.nssa");
    fs::write(&pure_file, NSSA_PURE_ADD).expect("write pure_add");
    fs::write(&loop_file, NSSA_READ_LOOP).expect("write read_loop");
    fs::write(&write_file, NSSA_WRITE_WORLD_BRANCH).expect("write write_branch");

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let _ = run_ucm_json_ok(&[
        "add",
        pure_file.to_str().expect("utf8"),
        "--as",
        "math.add",
        "--store",
        store_s,
        "--json",
    ]);
    let _ = run_ucm_json_ok(&[
        "add",
        loop_file.to_str().expect("utf8"),
        "--as",
        "buf.sum",
        "--store",
        store_s,
        "--json",
    ]);
    let write_added = run_ucm_json_ok(&[
        "add",
        write_file.to_str().expect("utf8"),
        "--as",
        "os.kv.put",
        "--store",
        store_s,
        "--json",
    ]);
    let write_root = write_added["dag_root"].as_str().expect("write root");
    let _ = run_ucm_json_ok(&[
        "add",
        pure_file.to_str().expect("utf8"),
        "--as",
        "app.wrapper",
        "--callee-root",
        write_root,
        "--store",
        store_s,
        "--json",
    ]);

    // 1. Namespace --pure query returns strictly `math.add` (excludes `app.wrapper`).
    let pure_q = run_ucm_json_ok(&["effects", "--store", store_s, "--pure", "--json"]);
    assert_eq!(pure_q["schema"], UCM_EFFECTS_QUERY_SCHEMA_V1);
    assert_eq!(pure_q["ok"], true);
    assert_eq!(pure_q["match_count"], 1);
    assert_eq!(pure_q["matches"][0]["path"], "math.add");
    assert_eq!(pure_q["ct_classification_note"], UCM_CT_CLASSIFICATION_NOTE);
    assert_eq!(pure_q["execution_admitted"], false);

    // 2. Namespace --max-effect mem-read,loop --min-ct 1 returns sorted ["buf.sum", "math.add"].
    let rl_q = run_ucm_json_ok(&[
        "effects",
        "--store",
        store_s,
        "--max-effect=mem-read,loop",
        "--min-ct=1",
        "--json",
    ]);
    assert_eq!(rl_q["match_count"], 2);
    assert_eq!(rl_q["matches"][0]["path"], "buf.sum");
    assert_eq!(rl_q["matches"][1]["path"], "math.add");
    assert_eq!(rl_q["execution_admitted"], false);

    // 3. Namespace --prefix os. returns strictly `os.kv.put`.
    let os_q = run_ucm_json_ok(&[
        "effects",
        "--store",
        store_s,
        "--prefix",
        "os.",
        "--json",
    ]);
    assert_eq!(os_q["match_count"], 1);
    assert_eq!(os_q["matches"][0]["path"], "os.kv.put");

    // 4. Negative control: nonexistent --store MUST fail closed AND NOT mkdir it!
    let typo_store = guard.path().join("nonexistent-typo-store");
    assert!(!typo_store.exists());
    let missing_out = run_ucm(&[
        "effects",
        "--store",
        typo_store.to_str().expect("utf8"),
        "--json",
    ]);
    assert!(!missing_out.status.success());
    assert!(
        !typo_store.exists(),
        "noble ucm effects MUST NEVER mkdir a nonexistent --store path"
    );

    // 5. Negative controls: invalid --max-effect, invalid --min-ct, conflicting flags.
    let bad_mask = run_ucm(&[
        "effects",
        "--store",
        store_s,
        "--max-effect",
        "not-a-cap",
        "--json",
    ]);
    assert!(!bad_mask.status.success());
    assert!(String::from_utf8_lossy(&bad_mask.stderr).contains(E_UCM_INVALID_EFFECT_MASK));

    let bad_ct = run_ucm(&["effects", "--store", store_s, "--min-ct", "3", "--json"]);
    assert!(!bad_ct.status.success());
    assert!(String::from_utf8_lossy(&bad_ct.stderr).contains(E_UCM_INVALID_EFFECT_QUERY));

    let conflict_pure_max = run_ucm(&[
        "effects",
        "--store",
        store_s,
        "--pure",
        "--max-effect",
        "mem-read",
    ]);
    assert!(!conflict_pure_max.status.success());

    let conflict_sel_prefix = run_ucm(&[
        "effects",
        "math.add",
        "--store",
        store_s,
        "--prefix",
        "math.",
    ]);
    assert!(!conflict_sel_prefix.status.success());
}

#[test]
fn ucm_effects_cli_p0_2_ambiguous_hash_with_divergent_callee_roots_fails_closed() {
    let guard = TempDirGuard::create("ambig-hash-aliases");
    let store_dir = guard.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store path");

    let pure_file = guard.path().join("pure_add.nssa");
    let write_file = guard.path().join("write_branch.nssa");
    fs::write(&pure_file, NSSA_PURE_ADD).expect("write pure_add");
    fs::write(&write_file, NSSA_WRITE_WORLD_BRANCH).expect("write write_branch");

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let added_write = run_ucm_json_ok(&[
        "add",
        write_file.to_str().expect("utf8"),
        "--as",
        "os.kv.put",
        "--store",
        store_s,
        "--json",
    ]);
    let write_root = added_write["dag_root"].as_str().expect("write root");

    // `a.pure_add` sorts BEFORE `z.calls_kv` and shares the exact same `pure_root`.
    let added_pure = run_ucm_json_ok(&[
        "add",
        pure_file.to_str().expect("utf8"),
        "--as",
        "a.pure_add",
        "--store",
        store_s,
        "--json",
    ]);
    let pure_root = added_pure["dag_root"].as_str().expect("pure root");
    let _ = run_ucm_json_ok(&[
        "add",
        pure_file.to_str().expect("utf8"),
        "--as",
        "z.calls_kv",
        "--callee-root",
        write_root,
        "--store",
        store_s,
        "--json",
    ]);

    let hash_sel = format!("#{pure_root}");
    for extra in [&[][..], &["--pure"][..]] {
        let mut args = vec!["effects", &hash_sel, "--store", store_s, "--json"];
        args.extend_from_slice(extra);
        let out = run_ucm(&args);
        assert!(
            !out.status.success(),
            "ambiguous hash selector with divergent aliases MUST fail closed for args={args:?}"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains(E_NUCM_AMBIGUOUS_HASH),
            "expected {E_NUCM_AMBIGUOUS_HASH} in stderr, got: {stderr}"
        );
    }

    // Exact path selectors remain unambiguous and enforce each binding's true effects.
    let ok_a = run_ucm_json_ok(&[
        "effects",
        "a.pure_add",
        "--store",
        store_s,
        "--pure",
        "--json",
    ]);
    assert_eq!(ok_a["is_pure"], true);

    let fail_z = run_ucm(&[
        "effects",
        "z.calls_kv",
        "--store",
        store_s,
        "--pure",
        "--json",
    ]);
    assert!(!fail_z.status.success());
    assert!(String::from_utf8_lossy(&fail_z.stderr).contains(E_UCM_CAPABILITY_EXCEEDED));
}

#[test]
fn ucm_effects_cli_p1_1_move_and_doc_do_not_alter_authoritative_effects() {
    let guard = TempDirGuard::create("move-and-doc-invariant");
    let store_dir = guard.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store path");

    let pure_file = guard.path().join("pure_add.nssa");
    let write_file = guard.path().join("write_branch.nssa");
    fs::write(&pure_file, NSSA_PURE_ADD).expect("write pure_add");
    fs::write(&write_file, NSSA_WRITE_WORLD_BRANCH).expect("write write_branch");

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let _ = run_ucm_json_ok(&[
        "add",
        pure_file.to_str().expect("utf8"),
        "--as",
        "math.pure_add",
        "--doc",
        "fn os_net_secret_doc (arity=2)",
        "--store",
        store_s,
        "--json",
    ]);
    let _ = run_ucm_json_ok(&[
        "move",
        "math.pure_add",
        "os.kv.pure_add",
        "--store",
        store_s,
        "--json",
    ]);

    let moved_pure = run_ucm_json_ok(&[
        "effects",
        "os.kv.pure_add",
        "--store",
        store_s,
        "--pure",
        "--min-ct",
        "2",
        "--json",
    ]);
    assert_eq!(moved_pure["direct_effects"], serde_json::json!(["pure"]));
    assert_eq!(
        moved_pure["transitive_effects"],
        serde_json::json!(["pure"])
    );
    assert_eq!(moved_pure["is_pure"], true);
    assert_eq!(
        moved_pure["advisory_role_hints"],
        serde_json::json!(["cap-kv", "cap-net"])
    );

    let _ = run_ucm_json_ok(&[
        "add",
        write_file.to_str().expect("utf8"),
        "--as",
        "os.kv.put",
        "--store",
        store_s,
        "--json",
    ]);
    let _ = run_ucm_json_ok(&[
        "move",
        "os.kv.put",
        "math.renamed_put",
        "--store",
        store_s,
        "--json",
    ]);
    let moved_write = run_ucm_json_ok(&[
        "effects",
        "math.renamed_put",
        "--store",
        store_s,
        "--json",
    ]);
    assert_eq!(
        moved_write["direct_effects"],
        serde_json::json!(["mem-write", "world", "branch"])
    );
    assert_eq!(
        moved_write["transitive_effects"],
        serde_json::json!(["mem-write", "world", "branch"])
    );
    let refused_write = run_ucm(&[
        "effects",
        "math.renamed_put",
        "--store",
        store_s,
        "--pure",
        "--json",
    ]);
    assert!(!refused_write.status.success());
    assert!(String::from_utf8_lossy(&refused_write.stderr).contains(E_UCM_CAPABILITY_EXCEEDED));
}
