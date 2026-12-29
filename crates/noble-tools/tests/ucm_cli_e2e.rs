#![forbid(unsafe_code)]
//! End-to-end integration tests for the Unison-grade `noble ucm` CLI across all 12 subcommands
//! plus fail-closed negative controls.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use noble_store_core::core::Blake3Hex32;
use noble_store_core::merkle_world::NPKG_V3_MAGIC;
use noble_tools::ucm_cli::{
    commit_branch_head_cas, E_NUCM_BRANCH_CAS_MISMATCH, UCM_ADD_SCHEMA_V1, UCM_ALIAS_SCHEMA_V1,
    UCM_DIFF_SCHEMA_V1, UCM_FIND_SCHEMA_V1, UCM_INIT_SCHEMA_V1, UCM_MERGE_SCHEMA_V1,
    UCM_MOVE_SCHEMA_V1, UCM_REMOTE_PACK_SCHEMA_V1, UCM_REMOTE_VERIFY_SCHEMA_V1,
    UCM_SCRATCH_SCHEMA_V1, UCM_SEED_SCHEMA_V1, UCM_SYNC_PULL_SCHEMA_V1, UCM_SYNC_PUSH_SCHEMA_V1,
    UCM_UPDATE_SCHEMA_V1, UCM_VIEW_SCHEMA_V1, UCM_WATCH_SCHEMA_V1,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, BaseCheckpointRoots, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_ext::encode_delta_from_text_export;
use noble_verify_ext::npkg_v3_builder::{
    build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};
use serde_json::Value;

fn build_minimal_nld1_delta(root_name: &str) -> Vec<u8> {
    let base_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleBaseId\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"bvar\":1}\n",
        "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
        "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
        "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1}}\n",
        "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":2,\"type\":0}}\n",
        "{\"thm\":{\"levelParams\":[],\"name\":1,\"type\":4,\"value\":6}}\n"
    );
    let checkpoint = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        1024 * 1024,
        &KernelCheckLimits::default_nostd(),
    )
    .expect("checkpoint base env");
    let base_decl_names: BTreeSet<String> = ["NobleBaseId".to_string()].into_iter().collect();
    let mut full = String::from(base_ndjson);
    let mut prev_id: u32 = 0;
    for (step, seg) in root_name.split('.').enumerate() {
        let next_id = 10u32 + (step as u32);
        full.push_str(&format!(
            "{{\"in\":{next_id},\"str\":{{\"pre\":{prev_id},\"str\":\"{seg}\"}}}}\n"
        ));
        prev_id = next_id;
    }
    full.push_str("{\"ie\":7,\"const\":{\"name\":1,\"us\":[]}}\n");
    full.push_str(&format!(
        "{{\"thm\":{{\"levelParams\":[],\"name\":{prev_id},\"type\":4,\"value\":7}}}}\n"
    ));
    encode_delta_from_text_export(&full, &base_decl_names, checkpoint.closure_blake3())
        .expect("encode NLD1 delta")
}

fn build_valid_structural_npkg_v3(tag: &str) -> Vec<u8> {
    let code = [0x90u8, 0x90u8, 0x90u8, 0xc3u8];
    let text_off = 4096usize;
    let mut elf = vec![0u8; text_off + code.len()];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes());
    elf[18..20].copy_from_slice(&62u16.to_le_bytes());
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

    let spec = *Blake3Hex32::of_bytes(format!("spec:{tag}").as_bytes()).as_bytes();
    let contract = *Blake3Hex32::of_bytes(format!("contract:{tag}").as_bytes()).as_bytes();
    let abi = *Blake3Hex32::of_bytes(format!("abi:{tag}").as_bytes()).as_bytes();
    let target_root = format!("Noble.Test.{tag}");
    let nld1 = build_minimal_nld1_delta(&target_root);
    let sym = NpkgV3BuildSymbol {
        name: "noble_test_fn",
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id: spec,
        target_root: &target_root,
        nld1_bytes: &nld1,
    };
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: spec,
        contract_id: contract,
        abi_id: abi,
        metadata_bytes: tag.as_bytes(),
        exec_text_bytes: &code,
        payload_bytes: &elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build valid structural .npkg v3")
}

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
    let npkg_bytes = build_valid_structural_npkg_v3("cli_remote_kernel");
    fs::write(&npkg_ok, &npkg_bytes).expect("write npkg v3");

    let npkg_bad = dir.path().join("bad.unpkg");
    let mut bad_magic_only = NPKG_V3_MAGIC.to_vec();
    bad_magic_only.extend_from_slice(b"magic-only-not-structural-v3");
    fs::write(&npkg_bad, &bad_magic_only).expect("write bad npkg");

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
    // P1-2: ZERO store pollution on failed remote-verify!
    assert!(
        !tamper_dst.exists(),
        "failed remote-verify must NOT create or pollute target store"
    );

    // Negative control 2b (P1-2): extra unknown blobs_hex key rejected fail-closed
    let mut extra_key_val: Value =
        serde_json::from_slice(&fs::read(&bundle_path).expect("read bundle")).expect("parse");
    let bogus_key = "0".repeat(64);
    extra_key_val["blobs_hex"][&bogus_key] = Value::String("deadbeef".to_string());
    let extra_bundle = dir.path().join("extra_key.json");
    fs::write(
        &extra_bundle,
        serde_json::to_vec_pretty(&extra_key_val).expect("ser"),
    )
    .expect("write extra");
    let extra_res = run_ucm(&[
        "remote-verify",
        "--bundle",
        extra_bundle.to_str().expect("p"),
        "--store",
        tamper_dst.to_str().expect("p"),
    ]);
    assert!(!extra_res.status.success());
    assert!(String::from_utf8_lossy(&extra_res.stderr).contains("E_NUCM_REMOTE_BUNDLE_INVALID"));
    assert!(!tamper_dst.exists());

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

#[test]
fn ucm_audit_hardening_cas_metadata_flags_aliases_and_scratch_controls() {
    let dir = TempDirGuard::create("hardening");
    let store = dir.path().join("store");
    let store_s = store.to_str().expect("utf8");
    let uninit_store = dir.path().join("uninit_store");
    let uninit_s = uninit_store.to_str().expect("utf8");

    let f_v1 = dir.path().join("v1.nssa");
    let f_alpha = dir.path().join("alpha.nssa");
    let f_v2 = dir.path().join("v2.nssa");
    let f_xor = dir.path().join("xor.nssa");
    fs::write(&f_v1, NSSA_ADD_V1).expect("write");
    fs::write(&f_alpha, NSSA_ADD_ALPHA_RENAMED).expect("write");
    fs::write(&f_v2, NSSA_ADD_V2).expect("write");
    fs::write(&f_xor, NSSA_XOR_SAME_SIG).expect("write");

    // P2-4: read-only scratch against nonexistent store must NOT create store dir
    let ro_scr = run_ucm_json_ok(&[
        "scratch",
        f_v1.to_str().expect("p"),
        "--as",
        "math.add",
        "--store",
        uninit_s,
        "--once",
        "--json",
    ]);
    assert_eq!(ro_scr["cache_hit"], false);
    assert_eq!(ro_scr["exists_in_branch"], false);
    assert!(!uninit_store.exists(), "scratch must not create missing store dir");

    // P2-5: BranchName rejects uppercase, leading/trailing punctuation, and ..
    for bad_branch in ["Main", "-lead", "trail-", ".dot", "dot.", "a..b"] {
        let res = run_ucm(&["init", "--store", store_s, "--branch", bad_branch]);
        assert!(!res.status.success(), "must reject branch `{bad_branch}`");
        assert!(String::from_utf8_lossy(&res.stderr).contains("E_NUCM_INVALID_BRANCH"));
    }

    // P2-6: inapplicable flags rejected per subcommand
    let bad_flag = run_ucm(&["init", "--store", store_s, "--as", "math.add"]);
    assert!(!bad_flag.status.success());
    assert!(String::from_utf8_lossy(&bad_flag.stderr).contains("E_NUCM_USAGE"));

    let init_j = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let head0 = Blake3Hex32::parse_hex(init_j["snapshot_digest"].as_str().expect("dig"))
        .expect("hex");

    // P1-4: CAS mismatch fails closed when expected_prev is stale
    let fake_prev = Blake3Hex32::of_bytes(b"stale");
    let next_dig = Blake3Hex32::of_bytes(b"next");
    let cas_err = commit_branch_head_cas(&store, "main", Some(&fake_prev), &next_dig)
        .expect_err("stale CAS must fail");
    assert_eq!(cas_err.code, E_NUCM_BRANCH_CAS_MISMATCH);
    let _ = head0;

    // P1-5: update preserves callee_roots when omitted, clears with --clear-callee-roots
    let leaf_j = run_ucm_json_ok(&[
        "add",
        f_v1.to_str().expect("p"),
        "--as",
        "math.leaf",
        "--store",
        store_s,
        "--json",
    ]);
    let leaf_root = leaf_j["dag_root"].as_str().expect("root").to_string();
    let _caller_j = run_ucm_json_ok(&[
        "add",
        f_xor.to_str().expect("p"),
        "--as",
        "math.caller",
        "--store",
        store_s,
        "--callee-root",
        &leaf_root,
        "--callee-root",
        &leaf_root, // duplicate deduped cleanly
        "--json",
    ]);
    // Update math.caller without --callee-root -> preserves callee_roots
    let _ = run_ucm_json_ok(&[
        "update",
        f_v2.to_str().expect("p"),
        "--as",
        "math.caller",
        "--store",
        store_s,
        "--json",
    ]);
    let find_after = run_ucm_json_ok(&[
        "find",
        "--store",
        store_s,
        "--prefix",
        "math.caller",
        "--json",
    ]);
    assert_eq!(
        find_after["matches"][0]["callee_roots"],
        serde_json::json!([leaf_root])
    );

    // Update math.caller with --clear-callee-roots -> clears to []
    let _ = run_ucm_json_ok(&[
        "update",
        f_v2.to_str().expect("p"),
        "--as",
        "math.caller",
        "--store",
        store_s,
        "--clear-callee-roots",
        "--json",
    ]);
    let find_cleared = run_ucm_json_ok(&[
        "find",
        "--store",
        store_s,
        "--prefix",
        "math.caller",
        "--json",
    ]);
    assert_eq!(find_cleared["matches"][0]["callee_roots"], serde_json::json!([]));

    // P2-7: view #<hash> succeeds on aliased paths and returns aliases in JSON
    let _ = run_ucm_json_ok(&[
        "alias",
        "math.leaf",
        "compat.leaf_alias",
        "--store",
        store_s,
        "--json",
    ]);
    let hash_sel = format!("#{}", &leaf_root[..12]);
    let view_alias = run_ucm_json_ok(&["view", &hash_sel, "--store", store_s, "--json"]);
    assert_eq!(view_alias["path"], "compat.leaf_alias");
    assert_eq!(view_alias["aliases"], serde_json::json!(["math.leaf"]));

    // P2-4: tampered ssa_blake3 in scratch cache rejected with E_NUCM_SCRATCH_CACHE_CORRUPT
    let scr1 = run_ucm_json_ok(&[
        "scratch",
        f_v1.to_str().expect("p"),
        "--as",
        "math.leaf",
        "--store",
        store_s,
        "--once",
        "--json",
    ]);
    let cache_path = store
        .join("ucm-scratch-cache")
        .join(format!("{}.json", scr1["dag_root"].as_str().expect("r")));
    let mut cache_val: Value =
        serde_json::from_slice(&fs::read(&cache_path).expect("read cache")).expect("parse");
    cache_val["ssa_blake3"] = Value::String("0".repeat(64));
    fs::write(&cache_path, serde_json::to_vec_pretty(&cache_val).expect("ser"))
        .expect("tamper cache");
    let bad_cache = run_ucm(&[
        "scratch",
        f_v1.to_str().expect("p"),
        "--as",
        "math.leaf",
        "--store",
        store_s,
        "--once",
    ]);
    assert!(!bad_cache.status.success());
    assert!(String::from_utf8_lossy(&bad_cache.stderr).contains("E_NUCM_SCRATCH_CACHE_CORRUPT"));

    // P1-4: merge refuses silent clobber of arbitrary existing branch (--into != --ours)
    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--branch", "other", "--json"]);
    let clobber = run_ucm(&[
        "merge",
        "--base",
        "main",
        "--ours",
        "main",
        "--theirs",
        "main",
        "--into",
        "other",
        "--store",
        store_s,
    ]);
    assert!(!clobber.status.success());
    assert!(String::from_utf8_lossy(&clobber.stderr).contains("E_NUCM_BRANCH_EXISTS"));

    // P1-4: merge --into equal to --ours succeeds via CAS
    let merge_self = run_ucm_json_ok(&[
        "merge",
        "--base",
        "main",
        "--ours",
        "main",
        "--theirs",
        "main",
        "--into",
        "main",
        "--store",
        store_s,
        "--json",
    ]);
    assert_eq!(merge_self["clean"], true);
}

#[test]
fn ucm_live_watch_seed_and_peer_sync_push_pull_e2e() {
    let dir = TempDirGuard::create("live_ucm");
    let store_a = dir.path().join("store_a");
    let store_b = dir.path().join("store_b");
    let store_c = dir.path().join("store_c");
    let a_s = store_a.to_str().expect("utf8");
    let b_s = store_b.to_str().expect("utf8");
    let c_s = store_c.to_str().expect("utf8");

    // 1. `noble ucm seed` on real `fixtures/pilot`
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates")
        .parent()
        .expect("repo root")
        .to_path_buf();
    let pilot_dir = repo_root.join("fixtures/pilot");
    let seed_j = run_ucm_json_ok(&[
        "seed",
        "--dir",
        pilot_dir.to_str().expect("pilot"),
        "--store",
        a_s,
        "--prefix",
        "pilot",
        "--json",
    ]);
    assert_eq!(seed_j["schema"], UCM_SEED_SCHEMA_V1);
    assert!(seed_j["seeded_count"].as_u64().expect("cnt") >= 1);
    assert_eq!(seed_j["execution_admitted"], false);
    assert_eq!(seed_j["generation"], 0);

    // Re-seeding skips already-bound paths cleanly
    let seed_again = run_ucm_json_ok(&[
        "seed",
        "--dir",
        pilot_dir.to_str().expect("pilot"),
        "--store",
        a_s,
        "--prefix",
        "pilot",
        "--json",
    ]);
    assert_eq!(seed_again["seeded_count"], 0);
    assert!(seed_again["skipped_count"].as_u64().expect("skip") >= 1);

    // 2. `noble ucm watch --max-events 2 --auto-update`
    let scratch_file = dir.path().join("live_scratch.nssa");
    fs::write(&scratch_file, NSSA_ADD_V1).expect("write v1");
    let watch_child = Command::new(noble_bin())
        .args([
            "ucm",
            "watch",
            scratch_file.to_str().expect("p"),
            "--as",
            "live.kernel",
            "--store",
            a_s,
            "--auto-update",
            "--interval-ms",
            "20",
            "--max-events",
            "2",
            "--json",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn watch");
    std::thread::sleep(Duration::from_millis(120));
    fs::write(&scratch_file, NSSA_ADD_V2).expect("write v2");
    let watch_out = watch_child.wait_with_output().expect("wait watch");
    assert!(
        watch_out.status.success(),
        "watch failed: stdout={}, stderr={}",
        String::from_utf8_lossy(&watch_out.stdout),
        String::from_utf8_lossy(&watch_out.stderr)
    );
    let stdout_text = String::from_utf8_lossy(&watch_out.stdout);
    let events: Vec<Value> = stdout_text
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("parse watch NDJSON line"))
        .collect();
    assert_eq!(events.len(), 2);
    assert_eq!(events[0]["schema"], UCM_WATCH_SCHEMA_V1);
    assert_eq!(events[0]["event_index"], 1);
    assert_eq!(events[0]["updated"], true);
    assert_eq!(events[0]["execution_admitted"], false);
    assert_eq!(events[1]["event_index"], 2);
    assert_eq!(events[1]["updated"], true);
    assert_ne!(events[0]["dag_root"], events[1]["dag_root"]);

    // 3. `noble ucm sync-push` from store_a -> store_b (full transfer)
    let push1 = run_ucm_json_ok(&[
        "sync-push",
        "--store",
        a_s,
        "--peer-store",
        b_s,
        "--branch",
        "main",
        "--json",
    ]);
    assert_eq!(push1["schema"], UCM_SYNC_PUSH_SCHEMA_V1);
    assert!(push1["transferred_blobs"].as_u64().expect("tx") >= 3);
    assert_eq!(push1["already_present_blobs"], 0);
    assert_eq!(push1["target_generation"], 2);
    assert_eq!(push1["execution_admitted"], false);

    // Add 1 more term on store_a, push again -> delta transfer ONLY!
    let f_xor = dir.path().join("xor.nssa");
    fs::write(&f_xor, NSSA_XOR_SAME_SIG).expect("write xor");
    let _ = run_ucm_json_ok(&[
        "add",
        f_xor.to_str().expect("p"),
        "--as",
        "live.xor",
        "--store",
        a_s,
        "--json",
    ]);
    let push2 = run_ucm_json_ok(&[
        "sync-push",
        "--store",
        a_s,
        "--peer-store",
        b_s,
        "--branch",
        "main",
        "--json",
    ]);
    assert_eq!(push2["transferred_blobs"], 2); // new snapshot + new xor DAG blob
    assert!(push2["already_present_blobs"].as_u64().expect("present") >= 2);
    assert_eq!(push2["target_generation"], 3);
    assert_eq!(push2["execution_admitted"], false);

    // 4. `noble ucm sync-pull` from store_b -> store_c
    let pull1 = run_ucm_json_ok(&[
        "sync-pull",
        "--store",
        c_s,
        "--peer-store",
        b_s,
        "--branch",
        "main",
        "--json",
    ]);
    assert_eq!(pull1["schema"], UCM_SYNC_PULL_SCHEMA_V1);
    assert!(pull1["transferred_blobs"].as_u64().expect("tx") >= 4);
    assert_eq!(pull1["target_generation"], 3);
    assert_eq!(pull1["execution_admitted"], false);

    // Verify synced term can be viewed directly from store_c
    let view_c = run_ucm_json_ok(&["view", "live.xor", "--store", c_s, "--json"]);
    assert_eq!(view_c["path"], "live.xor");

    // 5. Negative control: generation downgrade rejected with E_UCM_GENERATION_REGRESSION
    let old_store = dir.path().join("old_store");
    let old_s = old_store.to_str().expect("utf8");
    let _ = run_ucm_json_ok(&["init", "--store", old_s, "--json"]);
    let downgrade = run_ucm(&[
        "sync-push",
        "--store",
        old_s,
        "--peer-store",
        b_s,
        "--branch",
        "main",
    ]);
    assert!(!downgrade.status.success());
    assert!(String::from_utf8_lossy(&downgrade.stderr).contains("E_UCM_GENERATION_REGRESSION"));

    // 6. Negative control: 1-bit tamper in source blob store rejected with E_NUCM_REMOTE_TAMPER
    let xor_blob_hex = view_c["dag_blob"].as_str().expect("xor blob");
    let blob_path = store_b.join("blobs").join(format!("{xor_blob_hex}.blob"));
    let mut raw_blob = fs::read(&blob_path).expect("read blob on disk");
    raw_blob[0] ^= 0x01;
    fs::write(&blob_path, &raw_blob).expect("tamper blob");

    let clean_target = dir.path().join("clean_target");
    let tamper_pull = run_ucm(&[
        "sync-pull",
        "--store",
        clean_target.to_str().expect("utf8"),
        "--peer-store",
        b_s,
        "--branch",
        "main",
    ]);
    assert!(!tamper_pull.status.success());
    assert!(String::from_utf8_lossy(&tamper_pull.stderr).contains("E_NUCM_REMOTE_TAMPER"));
    assert!(
        !clean_target.exists(),
        "failed sync-pull must NOT create or pollute target store"
    );
}
