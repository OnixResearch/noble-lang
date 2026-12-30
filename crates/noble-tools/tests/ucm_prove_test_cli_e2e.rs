#![forbid(unsafe_code)]
//! End-to-end CLI tests for `noble ucm test` and `noble ucm prove`.
//!
//! Verifies:
//! 1. `noble ucm test`: cold evaluation (cache miss -> exact u64 result -> persists NPC1 PureTest)
//!    -> repeat run (O(1) `cache_hit: true`, identical `output_digest`, skipped eval)
//!    -> distinct `--args` (cache miss -> new deterministic result)
//!    -> `--no-cache` (forces re-evaluation without mutating cache)
//!    -> invalid args, symlink `--store`, nonexistent `--store`, and trapping memory-access term.
//! 2. `noble ucm prove`: one command populates `NPC1` cache (verified via `noble ucm cache-get`),
//!    updates `TermBinding.npkg_v3_blob` on branch (verified via `noble ucm find`), and records a
//!    `StructuralUnadmitted` Pareto candidate (verified via `noble ucm resolve
//!    --allow-unadmitted-diagnostic`) while strictly enforcing `execution_admitted: false`.
//! 3. Fail-closed negative controls for `noble ucm prove`: bad `--nanoda-stack`, incomplete kernel
//!    verification flags, 1-bit tampered `.npkg` v3 / `.nld1`, conflicting `--spec-id` / `--abi-id`,
//!    missing verification flags, flag-like values, and symlink `--npkg` / `--proof-nld1` — all
//!    leaving the branch head, proof cache root, and world root completely untouched.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_store_core::core::Blake3Hex32;
use noble_tools::ucm_cache_cli::{
    PROOF_CACHE_ROOT_FILENAME, UCM_CACHE_GET_SCHEMA_V1, UCM_CACHE_STATS_SCHEMA_V1,
};
use noble_tools::ucm_cli::{E_NUCM_AMBIGUOUS_HASH, E_NUCM_IO, E_NUCM_STORE, E_NUCM_USAGE};
use noble_tools::ucm_cutoff_cli::UCM_CUTOFF_CHECK_SCHEMA_V1;
use noble_tools::ucm_propagate_cli::UCM_RESOLVE_SCHEMA_V1;
use noble_tools::ucm_prove_test_cli::{
    DEFAULT_UCM_PROVE_CHECKER_ID, DEFAULT_UCM_TEST_CHECKER_ID, DEFAULT_UCM_TEST_ISA,
    E_NUCM_PROVE_ABI_MISMATCH, E_NUCM_PROVE_SPEC_MISMATCH, E_NUCM_PROVE_SYMLINK,
    E_NUCM_TEST_EVAL_FAILED, UCM_PROVE_SCHEMA_V1, UCM_PURE_TEST_SPEC_DOMAIN, UCM_TEST_SCHEMA_V1,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, BaseCheckpointRoots, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NFAT_PAYLOAD_HEADER_SIZE,
    NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
};
use noble_verify_ext::encode_delta_from_text_export;
use noble_verify_ext::npkg_v3_builder::{
    build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};
use serde_json::Value;

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(1);

fn noble_bin() -> &'static str {
    env!("CARGO_BIN_EXE_noble")
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-ucm-prove-test-e2e-{label}-{}-{id}",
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

const NSSA_PURE_MIX: &str = "\
fn mix(%a: i64, %b: i64) -> i64 {
  %s = i64.add %a, %b
  %c = const 3
  %r = i64.mul %s, %c
  ret %r
}
";

const NSSA_NEEDS_MEM: &str = "\
fn load_first(buf.u8 %ptr) -> i64 {
  %i = const 0
  %v = buf.load.u8 %ptr, %i
  ret %v
}
";

fn host_isa_profile() -> (NpkgCoreIsaProfile, u16) {
    #[cfg(target_arch = "aarch64")]
    {
        (NpkgCoreIsaProfile::Aarch64Neon, 183u16)
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        (NpkgCoreIsaProfile::X86_64Baseline, 62u16)
    }
}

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

struct StructuralNpkgFixture {
    npkg_bytes: Vec<u8>,
    nld1_bytes: Vec<u8>,
    spec_id: Blake3Hex32,
    abi_id: Blake3Hex32,
    isa_tag: &'static str,
}

fn build_structural_npkg_fixture(tag: &str, stack_bound_bytes: u32) -> StructuralNpkgFixture {
    let (isa_profile, e_machine) = host_isa_profile();
    let code = [0x90u8, 0x90u8, 0x90u8, 0xc3u8];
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

    let spec_id = Blake3Hex32::of_bytes(format!("spec:{tag}").as_bytes());
    let contract_id = Blake3Hex32::of_bytes(format!("contract:{tag}").as_bytes());
    let abi_id = Blake3Hex32::of_bytes(format!("abi:{tag}").as_bytes());
    let target_root = format!("Noble.ProveCli.{tag}");
    let nld1_bytes = build_minimal_nld1_delta(&target_root);
    let sym = NpkgV3BuildSymbol {
        name: "noble_prove_fn",
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes,
        isa_profile,
        spec_id: *spec_id.as_bytes(),
        target_root: &target_root,
        nld1_bytes: &nld1_bytes,
    };
    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id: *contract_id.as_bytes(),
        abi_id: *abi_id.as_bytes(),
        metadata_bytes: tag.as_bytes(),
        exec_text_bytes: &code,
        payload_bytes: &elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build structural .npkg v3");

    StructuralNpkgFixture {
        npkg_bytes,
        nld1_bytes,
        spec_id,
        abi_id,
        isa_tag: isa_profile.as_str(),
    }
}

#[test]
fn ucm_test_cold_cache_hit_distinct_args_no_cache_and_negatives() {
    let dir = TempDirGuard::create("ucm_test");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store");
    let mix_path = dir.path().join("mix.nssa");
    let mem_path = dir.path().join("mem.nssa");
    fs::write(&mix_path, NSSA_PURE_MIX).expect("write mix.nssa");
    fs::write(&mem_path, NSSA_NEEDS_MEM).expect("write mem.nssa");

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let added = run_ucm_json_ok(&[
        "add",
        mix_path.to_str().expect("utf8"),
        "--as",
        "math.mix",
        "--store",
        store_s,
        "--json",
    ]);
    let dag_root = added["dag_root"].as_str().expect("dag_root").to_string();

    let _ = run_ucm_json_ok(&[
        "add",
        mem_path.to_str().expect("utf8"),
        "--as",
        "mem.load_first",
        "--store",
        store_s,
        "--json",
    ]);

    // 1. Cold run -> cache_hit: false, deterministic return_value == (7 + 5) * 3 == 36
    let cold = run_ucm_json_ok(&[
        "test",
        "math.mix",
        "--store",
        store_s,
        "--args",
        "7,5",
        "--json",
    ]);
    assert_eq!(cold["schema"], UCM_TEST_SCHEMA_V1);
    assert_eq!(cold["ok"], true);
    assert_eq!(cold["term_path"], "math.mix");
    assert_eq!(cold["dag_root"], dag_root);
    assert!(cold["spec_id"].is_null());
    assert_eq!(
        cold["cache_key_spec_id"],
        Blake3Hex32::of_bytes(UCM_PURE_TEST_SPEC_DOMAIN).to_hex()
    );
    assert_eq!(cold["cache_key_abi_id"], cold["input_digest"]);
    assert_eq!(cold["checker_id"], DEFAULT_UCM_TEST_CHECKER_ID);
    assert_eq!(cold["isa_tag"], DEFAULT_UCM_TEST_ISA);
    assert_eq!(cold["args"], serde_json::json!([7, 5]));
    assert_eq!(cold["cache_hit"], false);
    assert_eq!(cold["return_value"], 36);
    assert!(cold["return_value_note"].is_null());
    assert!(cold["step_count"].as_u64().unwrap_or(0) >= 1);
    assert_eq!(cold["ast_stmt_count"], cold["step_count"]);
    assert_eq!(cold["step_count_kind"], "static_ast_stmt_count");
    assert!(cold["cache_root"].is_string());
    assert_eq!(cold["execution_admitted"], false);
    assert!(store_dir.join(PROOF_CACHE_ROOT_FILENAME).is_file());
    let cold_out_digest = cold["output_digest"]
        .as_str()
        .expect("cold output_digest")
        .to_string();

    // 2. Repeat run via #hash_prefix selector -> O(1) cache_hit: true, same output_digest
    let hash_sel = format!("#{}", &dag_root[..12]);
    let hit = run_ucm_json_ok(&[
        "test",
        &hash_sel,
        "--store",
        store_s,
        "--args",
        "7,5",
        "--json",
    ]);
    assert_eq!(hit["schema"], UCM_TEST_SCHEMA_V1);
    assert_eq!(hit["cache_hit"], true);
    assert_eq!(hit["output_digest"], cold_out_digest);
    assert!(hit["spec_id"].is_null());
    assert!(hit["return_value"].is_null());
    assert_eq!(
        hit["return_value_note"],
        "omitted_on_cache_hit_output_digest_verified"
    );
    assert_eq!(hit["step_count"], cold["step_count"]);
    assert_eq!(hit["ast_stmt_count"], cold["ast_stmt_count"]);
    assert_eq!(hit["step_count_kind"], "static_ast_stmt_count");
    assert_eq!(hit["execution_admitted"], false);

    // 3. Distinct --args -> cache miss and distinct result (10 + 3) * 3 == 39
    let distinct = run_ucm_json_ok(&[
        "test",
        "math.mix",
        "--store",
        store_s,
        "--args=10,3",
        "--json",
    ]);
    assert_eq!(distinct["cache_hit"], false);
    assert_eq!(distinct["return_value"], 39);
    assert_ne!(distinct["input_digest"], cold["input_digest"]);
    assert_ne!(distinct["output_digest"], cold_out_digest);
    assert_eq!(distinct["execution_admitted"], false);

    let stats = run_ucm_json_ok(&["cache-stats", "--store", store_s, "--json"]);
    assert_eq!(stats["schema"], UCM_CACHE_STATS_SCHEMA_V1);
    assert_eq!(stats["pure_tests"], 2);
    assert_eq!(stats["execution_admitted"], false);

    // 4. --no-cache forces re-evaluation even on cached inputs
    let nocache = run_ucm_json_ok(&[
        "test",
        "math.mix",
        "--store",
        store_s,
        "--args",
        "7,5",
        "--no-cache",
        "--json",
    ]);
    assert_eq!(nocache["cache_hit"], false);
    assert_eq!(nocache["no_cache"], true);
    assert_eq!(nocache["return_value"], 36);
    assert_eq!(nocache["output_digest"], cold_out_digest);
    assert_eq!(nocache["execution_admitted"], false);

    // 5. Text mode and --help succeed cleanly
    let text_out = run_ucm(&["test", "math.mix", "--store", store_s, "--args", "7,5"]);
    assert!(text_out.status.success());
    let text_stdout = String::from_utf8_lossy(&text_out.stdout);
    assert!(text_stdout.contains("Noble UCM Test"));
    assert!(text_stdout.contains("execution_admitted : false"));

    let help_out = run_ucm(&["test", "--help"]);
    assert!(help_out.status.success());

    // 6. Negative controls: invalid --args, duplicates, unknown flag, memory-trap, symlink, typo
    for bad_args in [
        vec!["test", "math.mix", "--store", store_s, "--args", "1,2,3,4,5"],
        vec!["test", "math.mix", "--store", store_s, "--args", "not_u64"],
        vec!["test", "math.mix", "--store", store_s, "--args", "1,,2"],
        vec!["test", "math.mix", "--store", store_s, "--args", "-1"],
        vec![
            "test",
            "math.mix",
            "--store",
            store_s,
            "--no-cache",
            "--no-cache",
        ],
        vec!["test", "math.mix", "--store", store_s, "--json", "--json"],
        vec!["test", "math.mix", "--store", store_s, "--unknown-flag"],
    ] {
        let out = run_ucm(&bad_args);
        assert!(!out.status.success(), "expected failure for {bad_args:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(E_NUCM_USAGE), "args={bad_args:?} stderr={stderr}");
    }

    let mem_eval_fail = run_ucm(&[
        "test",
        "mem.load_first",
        "--store",
        store_s,
        "--args",
        "0",
        "--json",
    ]);
    assert!(!mem_eval_fail.status.success());
    let mem_stderr = String::from_utf8_lossy(&mem_eval_fail.stderr);
    assert!(
        mem_stderr.contains(E_NUCM_TEST_EVAL_FAILED),
        "expected {E_NUCM_TEST_EVAL_FAILED}, got stderr={mem_stderr}"
    );

    let missing_store = dir.path().join("typo-nonexistent-test-store");
    let missing_out = run_ucm(&[
        "test",
        "math.mix",
        "--store",
        missing_store.to_str().expect("utf8"),
    ]);
    assert!(!missing_out.status.success());
    assert!(
        !missing_store.exists(),
        "noble ucm test must never mkdir nonexistent --store"
    );
    assert!(String::from_utf8_lossy(&missing_out.stderr).contains(E_NUCM_STORE));

    #[cfg(unix)]
    {
        let sym_store = dir.path().join("store-symlink");
        std::os::unix::fs::symlink(&store_dir, &sym_store).expect("symlink store");
        let sym_out = run_ucm(&[
            "test",
            "math.mix",
            "--store",
            sym_store.to_str().expect("utf8"),
        ]);
        assert!(!sym_out.status.success(), "symlink --store must fail closed");
    }
}

#[test]
fn ucm_prove_one_command_populates_cache_branch_and_pareto() {
    let dir = TempDirGuard::create("ucm_prove_ok");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store");
    let nssa_path = dir.path().join("kernel.nssa");
    fs::write(&nssa_path, NSSA_PURE_MIX).expect("write kernel.nssa");

    let fix = build_structural_npkg_fixture("prove_e2e", 64);
    let npkg_path = dir.path().join("kernel.npkg");
    let nld1_path = dir.path().join("kernel.nld1");
    fs::write(&npkg_path, &fix.npkg_bytes).expect("write .npkg");
    fs::write(&nld1_path, &fix.nld1_bytes).expect("write .nld1");

    let spec_hex = fix.spec_id.to_hex();
    let abi_hex = fix.abi_id.to_hex();
    let expected_npkg_hex = Blake3Hex32::of_bytes(&fix.npkg_bytes).to_hex();
    let expected_nld1_hex = Blake3Hex32::of_bytes(&fix.nld1_bytes).to_hex();

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let added = run_ucm_json_ok(&[
        "add",
        nssa_path.to_str().expect("utf8"),
        "--as",
        "math.kernel",
        "--store",
        store_s,
        "--spec-id",
        &spec_hex,
        "--json",
    ]);
    let dag_root = added["dag_root"].as_str().expect("dag_root").to_string();

    // Before prove: npkg_v3_blob on branch is null.
    let find_before = run_ucm_json_ok(&[
        "find",
        "--store",
        store_s,
        "--prefix",
        "math.kernel",
        "--json",
    ]);
    assert!(find_before["matches"][0]["npkg_v3_blob"].is_null());

    // Execute one-command `noble ucm prove`!
    let proved = run_ucm_json_ok(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_path.to_str().expect("utf8"),
        "--proof-nld1",
        nld1_path.to_str().expect("utf8"),
        "--isa",
        fix.isa_tag,
        "--step-bound",
        "370",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--ct",
        "1",
        "--json",
    ]);
    assert_eq!(proved["schema"], UCM_PROVE_SCHEMA_V1);
    assert_eq!(proved["ok"], true);
    assert_eq!(proved["term_path"], "math.kernel");
    assert_eq!(proved["branch"], "main");
    assert_eq!(proved["dag_root"], dag_root);
    assert_eq!(proved["spec_id"], spec_hex);
    assert_eq!(proved["abi_id"], abi_hex);
    assert_eq!(proved["isa_tag"], fix.isa_tag);
    assert_eq!(proved["npkg_v3_blob"], expected_npkg_hex);
    assert_eq!(proved["proof_nld1_blob"], expected_nld1_hex);
    assert!(proved["cache_root"].is_string());
    assert!(proved["world_root"].is_string());
    assert!(proved["snapshot_hash"].is_string());
    assert_eq!(proved["pareto_admission_tier"], "structural_unadmitted");
    assert_eq!(proved["pareto_admitted_to_frontier"], true);
    assert_eq!(proved["execution_admitted"], false);
    assert!(proved["admission_note"].is_string());

    // 1. Confirm NPC1 cache populated via `noble ucm cache-get`
    let cache_get = run_ucm_json_ok(&[
        "cache-get",
        "--store",
        store_s,
        "--kind",
        "proof",
        "--dag-root",
        &dag_root,
        "--spec-id",
        &spec_hex,
        "--abi-id",
        &abi_hex,
        "--checker-id",
        DEFAULT_UCM_PROVE_CHECKER_ID,
        "--isa",
        fix.isa_tag,
        "--json",
    ]);
    assert_eq!(cache_get["schema"], UCM_CACHE_GET_SCHEMA_V1);
    assert_eq!(cache_get["found"], true);
    assert_eq!(
        cache_get["entry"]["payload"]["npkg_v3_blob"],
        expected_npkg_hex
    );
    assert_eq!(
        cache_get["entry"]["payload"]["proof_nld1_blob"],
        expected_nld1_hex
    );
    assert_eq!(cache_get["entry"]["payload"]["nanoda_stack_bytes"], 8_388_608);
    assert_eq!(cache_get["entry"]["payload"]["con_ron_verified"], true);
    assert_eq!(cache_get["entry"]["payload"]["leanchecker_verified"], true);
    assert_eq!(cache_get["execution_admitted"], false);

    // 2. Confirm branch TermBinding.npkg_v3_blob updated via `noble ucm find`
    let find_after = run_ucm_json_ok(&[
        "find",
        "--store",
        store_s,
        "--prefix",
        "math.kernel",
        "--json",
    ]);
    assert_eq!(
        find_after["matches"][0]["npkg_v3_blob"],
        expected_npkg_hex
    );
    assert_eq!(find_after["matches"][0]["spec_id"], spec_hex);

    // 3. Confirm default `noble ucm resolve` fails closed (unadmitted!) while
    //    `--allow-unadmitted-diagnostic` resolves the StructuralUnadmitted candidate honestly!
    let strict_resolve = run_ucm(&[
        "resolve",
        "math.kernel",
        "--store",
        store_s,
        "--isa",
        fix.isa_tag,
        "--json",
    ]);
    assert!(!strict_resolve.status.success());
    assert!(
        String::from_utf8_lossy(&strict_resolve.stderr).contains("E_UCM_PARETO_UNADMITTED"),
        "stderr={}",
        String::from_utf8_lossy(&strict_resolve.stderr)
    );

    let diag_resolve = run_ucm_json_ok(&[
        "resolve",
        "math.kernel",
        "--store",
        store_s,
        "--isa",
        fix.isa_tag,
        "--allow-unadmitted-diagnostic",
        "--json",
    ]);
    assert_eq!(diag_resolve["schema"], UCM_RESOLVE_SCHEMA_V1);
    assert_eq!(diag_resolve["admission_tier"], "structural_unadmitted");
    assert_eq!(diag_resolve["proof_admitted"], false);
    assert_eq!(diag_resolve["execution_admitted"], false);
    assert!(diag_resolve["candidate"].is_null());
    assert_eq!(
        diag_resolve["unadmitted_fallback"]["npkg_blob_blake3"],
        expected_npkg_hex
    );
    assert_eq!(
        diag_resolve["unadmitted_fallback"]["metrics"]["step_bound"],
        370
    );
    assert_eq!(
        diag_resolve["unadmitted_fallback"]["metrics"]["stack_bytes"],
        64
    );
    assert_eq!(
        diag_resolve["unadmitted_fallback"]["metrics"]["ct_level"],
        1
    );

    // 4. Text mode & --help succeed cleanly
    let help_out = run_ucm(&["prove", "--help"]);
    assert!(help_out.status.success());
}

#[test]
fn ucm_prove_negative_controls_leave_branch_head_untouched() {
    let dir = TempDirGuard::create("ucm_prove_neg");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store");
    let nssa_path = dir.path().join("kernel.nssa");
    fs::write(&nssa_path, NSSA_PURE_MIX).expect("write kernel.nssa");

    let fix = build_structural_npkg_fixture("prove_neg", 64);
    let npkg_path = dir.path().join("kernel.npkg");
    let nld1_path = dir.path().join("kernel.nld1");
    fs::write(&npkg_path, &fix.npkg_bytes).expect("write .npkg");
    fs::write(&nld1_path, &fix.nld1_bytes).expect("write .nld1");

    let mut tampered_npkg = fix.npkg_bytes.clone();
    let mid_idx = tampered_npkg.len() / 2;
    tampered_npkg[mid_idx] ^= 0x01;
    let tampered_npkg_path = dir.path().join("tampered.npkg");
    fs::write(&tampered_npkg_path, &tampered_npkg).expect("write tampered .npkg");

    let mut tampered_nld1 = fix.nld1_bytes.clone();
    let nld_mid = tampered_nld1.len() / 2;
    tampered_nld1[nld_mid] ^= 0x01;
    let tampered_nld1_path = dir.path().join("tampered.nld1");
    fs::write(&tampered_nld1_path, &tampered_nld1).expect("write tampered .nld1");

    let spec_hex = fix.spec_id.to_hex();
    let other_spec_hex = Blake3Hex32::of_bytes(b"spec:conflicting_other").to_hex();
    let other_abi_hex = Blake3Hex32::of_bytes(b"abi:conflicting_other").to_hex();

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let _ = run_ucm_json_ok(&[
        "add",
        nssa_path.to_str().expect("utf8"),
        "--as",
        "math.kernel",
        "--store",
        store_s,
        "--spec-id",
        &spec_hex,
        "--json",
    ]);

    let head_file = store_dir.join("ucm-branches").join("main.head");
    let orig_head = fs::read_to_string(&head_file).expect("read original branch head");
    let cache_root_file = store_dir.join(PROOF_CACHE_ROOT_FILENAME);
    let world_root_file = store_dir.join("world_root.hex");

    let assert_store_untouched = |label: &str| {
        let cur_head = fs::read_to_string(&head_file).expect("read branch head");
        assert_eq!(cur_head, orig_head, "{label}: branch head must remain untouched");
        assert!(
            !cache_root_file.exists(),
            "{label}: proof cache root must remain untouched"
        );
        assert!(
            !world_root_file.exists(),
            "{label}: world_root.hex must remain untouched"
        );
    };

    let npkg_s = npkg_path.to_str().expect("utf8");
    let nld1_s = nld1_path.to_str().expect("utf8");
    let tampered_npkg_s = tampered_npkg_path.to_str().expect("utf8");
    let tampered_nld1_s = tampered_nld1_path.to_str().expect("utf8");

    // 1. nanoda-stack != 8388608 -> E_NPC1_INVALID_NANODA_STACK
    let out = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        fix.isa_tag,
        "--step-bound",
        "370",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "16777216",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
    ]);
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("E_NPC1_INVALID_NANODA_STACK"), "stderr={stderr}");
    assert_store_untouched("bad nanoda-stack");

    // 2. con-ron-verified false -> E_NPC1_INCOMPLETE_KERNEL_CHECK
    let out = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        fix.isa_tag,
        "--step-bound",
        "370",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "false",
        "--leanchecker-verified",
        "true",
    ]);
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("E_NPC1_INCOMPLETE_KERNEL_CHECK"), "stderr={stderr}");
    assert_store_untouched("con-ron false");

    // 3. leanchecker-verified false -> E_NPC1_INCOMPLETE_KERNEL_CHECK
    let out = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        fix.isa_tag,
        "--step-bound",
        "370",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "false",
    ]);
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("E_NPC1_INCOMPLETE_KERNEL_CHECK"), "stderr={stderr}");
    assert_store_untouched("leanchecker false");

    // 4. 1-bit tampered .npkg v3 -> E_NPC1_INVALID_NPKG
    let out = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        tampered_npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        fix.isa_tag,
        "--step-bound",
        "370",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
    ]);
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("E_NPC1_INVALID_NPKG"), "stderr={stderr}");
    assert_store_untouched("tampered npkg");

    // 5. 1-bit tampered .nld1 -> E_NPC1_INVALID_NLD1
    let out = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        tampered_nld1_s,
        "--isa",
        fix.isa_tag,
        "--step-bound",
        "370",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
    ]);
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("E_NPC1_INVALID_NLD1"), "stderr={stderr}");
    assert_store_untouched("tampered nld1");

    // 6. Conflicting --spec-id -> E_NUCM_PROVE_SPEC_MISMATCH
    let out = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        fix.isa_tag,
        "--step-bound",
        "370",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--spec-id",
        &other_spec_hex,
    ]);
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains(E_NUCM_PROVE_SPEC_MISMATCH), "stderr={stderr}");
    assert_store_untouched("conflicting spec-id");

    // 7. Conflicting --abi-id -> E_NUCM_PROVE_ABI_MISMATCH
    let out = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        fix.isa_tag,
        "--step-bound",
        "370",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--abi-id",
        &other_abi_hex,
    ]);
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains(E_NUCM_PROVE_ABI_MISMATCH), "stderr={stderr}");
    assert_store_untouched("conflicting abi-id");

    // 8. Missing mandatory verification flags -> E_NUCM_USAGE
    let out = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        fix.isa_tag,
        "--step-bound",
        "370",
        "--stack-bytes",
        "64",
    ]);
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains(E_NUCM_USAGE), "stderr={stderr}");
    assert_store_untouched("missing verification flags");

    // 9. Symlink --npkg and symlink --proof-nld1 -> E_NUCM_PROVE_SYMLINK
    #[cfg(unix)]
    {
        let sym_npkg = dir.path().join("sym.npkg");
        let sym_nld1 = dir.path().join("sym.nld1");
        std::os::unix::fs::symlink(&npkg_path, &sym_npkg).expect("symlink npkg");
        std::os::unix::fs::symlink(&nld1_path, &sym_nld1).expect("symlink nld1");

        let out_npkg = run_ucm(&[
            "prove",
            "math.kernel",
            "--store",
            store_s,
            "--npkg",
            sym_npkg.to_str().expect("utf8"),
            "--proof-nld1",
            nld1_s,
            "--isa",
            fix.isa_tag,
            "--step-bound",
            "370",
            "--stack-bytes",
            "64",
            "--nanoda-stack",
            "8388608",
            "--con-ron-verified",
            "true",
            "--leanchecker-verified",
            "true",
        ]);
        assert!(!out_npkg.status.success());
        let stderr = String::from_utf8_lossy(&out_npkg.stderr);
        assert!(stderr.contains(E_NUCM_PROVE_SYMLINK), "stderr={stderr}");
        assert_store_untouched("symlink npkg");

        let out_nld1 = run_ucm(&[
            "prove",
            "math.kernel",
            "--store",
            store_s,
            "--npkg",
            npkg_s,
            "--proof-nld1",
            sym_nld1.to_str().expect("utf8"),
            "--isa",
            fix.isa_tag,
            "--step-bound",
            "370",
            "--stack-bytes",
            "64",
            "--nanoda-stack",
            "8388608",
            "--con-ron-verified",
            "true",
            "--leanchecker-verified",
            "true",
        ]);
        assert!(!out_nld1.status.success());
        let stderr = String::from_utf8_lossy(&out_nld1.stderr);
        assert!(stderr.contains(E_NUCM_PROVE_SYMLINK), "stderr={stderr}");
        assert_store_untouched("symlink nld1");
    }
}

const NSSA_ID_1SLOT: &str = "\
fn id(%a: i64) -> i64 {
  ret %a
}
";

const NSSA_ADD_3SLOT: &str = "\
fn add(%a: i64, %b: i64) -> i64 {
  %r = i64.add %a, %b
  ret %r
}
";

const NSSA_SUM3: &str = "\
fn sum3(%a: i64, %b: i64, %c: i64) -> i64 {
  %s1 = i64.add %a, %b
  %r = i64.add %s1, %c
  ret %r
}
";

#[test]
fn ucm_test_small_slot_exact_arity_leading_plus_and_spoof_rejection() {
    let dir = TempDirGuard::create("ucm_test_p34");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store");
    let id_path = dir.path().join("id.nssa");
    let add_path = dir.path().join("add.nssa");
    let sum3_path = dir.path().join("sum3.nssa");
    fs::write(&id_path, NSSA_ID_1SLOT).expect("write id.nssa");
    fs::write(&add_path, NSSA_ADD_3SLOT).expect("write add.nssa");
    fs::write(&sum3_path, NSSA_SUM3).expect("write sum3.nssa");

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let id_added = run_ucm_json_ok(&[
        "add",
        id_path.to_str().expect("utf8"),
        "--as",
        "math.id",
        "--store",
        store_s,
        "--json",
    ]);
    let _ = run_ucm_json_ok(&[
        "add",
        add_path.to_str().expect("utf8"),
        "--as",
        "math.add",
        "--store",
        store_s,
        "--json",
    ]);
    let _ = run_ucm_json_ok(&[
        "add",
        sum3_path.to_str().expect("utf8"),
        "--as",
        "math.sum3",
        "--store",
        store_s,
        "--json",
    ]);

    // 1. 1-slot (`id`), 3-slot (`add`), and 3-arg (`sum3`) functions all work with exact arity!
    let id_res = run_ucm_json_ok(&["test", "math.id", "--store", store_s, "--args", "99", "--json"]);
    assert_eq!(id_res["return_value"], 99);
    assert_eq!(id_res["args"], serde_json::json!([99]));
    assert!(id_res["spec_id"].is_null());
    assert_eq!(id_res["step_count_kind"], "static_ast_stmt_count");
    assert_eq!(id_res["execution_admitted"], false);

    // Cross-query `noble ucm cache-get` using emitted cache_key_spec_id & cache_key_abi_id!
    let cache_get = run_ucm_json_ok(&[
        "cache-get",
        "--store",
        store_s,
        "--kind",
        "test",
        "--dag-root",
        id_added["dag_root"].as_str().expect("dag_root"),
        "--spec-id",
        id_res["cache_key_spec_id"].as_str().expect("cache_key_spec_id"),
        "--abi-id",
        id_res["cache_key_abi_id"].as_str().expect("cache_key_abi_id"),
        "--checker-id",
        DEFAULT_UCM_TEST_CHECKER_ID,
        "--isa",
        DEFAULT_UCM_TEST_ISA,
        "--json",
    ]);
    assert_eq!(cache_get["found"], true);
    assert_eq!(
        cache_get["entry"]["payload"]["output_digest"],
        id_res["output_digest"]
    );

    let add_res = run_ucm_json_ok(&[
        "test",
        "math.add",
        "--store",
        store_s,
        "--args",
        "17,25",
        "--json",
    ]);
    assert_eq!(add_res["return_value"], 42);
    assert_eq!(add_res["args"], serde_json::json!([17, 25]));

    let sum3_res = run_ucm_json_ok(&[
        "test",
        "math.sum3",
        "--store",
        store_s,
        "--args",
        "10,20,30",
        "--json",
    ]);
    assert_eq!(sum3_res["return_value"], 60);
    assert_eq!(sum3_res["args"], serde_json::json!([10, 20, 30]));

    // 2. Wrong --args arity (too few, too many, omitted on arity>0), leading '+', and
    //    --checker-id / --isa spoofing MUST fail closed with E_NUCM_USAGE!
    for bad in [
        vec!["test", "math.id", "--store", store_s, "--json"],
        vec!["test", "math.id", "--store", store_s, "--args", "1,2", "--json"],
        vec!["test", "math.add", "--store", store_s, "--args", "1", "--json"],
        vec!["test", "math.add", "--store", store_s, "--args", "1,2,3", "--json"],
        vec!["test", "math.sum3", "--store", store_s, "--args", "1,2", "--json"],
        vec!["test", "math.sum3", "--store", store_s, "--args", "1,2,3,4", "--json"],
        vec!["test", "math.id", "--store", store_s, "--args", "+1", "--json"],
        vec!["test", "math.id", "--store", store_s, "--args", "0x+1", "--json"],
        vec![
            "test",
            "math.id",
            "--store",
            store_s,
            "--args",
            "1",
            "--checker-id",
            "lean-4.35-oracle",
            "--json",
        ],
        vec![
            "test",
            "math.id",
            "--store",
            store_s,
            "--args",
            "1",
            "--isa",
            "aarch64-neon",
            "--json",
        ],
    ] {
        let out = run_ucm(&bad);
        assert!(!out.status.success(), "expected failure for {bad:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(E_NUCM_USAGE), "args={bad:?} stderr={stderr}");
    }
}

#[test]
fn ucm_prove_stack_mismatch_unfrozen_term_and_sibling_aliases_atomicity() {
    let dir = TempDirGuard::create("ucm_prove_p34");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store");
    let nssa_path = dir.path().join("kernel.nssa");
    fs::write(&nssa_path, NSSA_PURE_MIX).expect("write kernel.nssa");
    let nssa_s = nssa_path.to_str().expect("utf8");

    let fix = build_structural_npkg_fixture("prove_p34", 64);
    let npkg_path = dir.path().join("kernel.npkg");
    let nld1_path = dir.path().join("kernel.nld1");
    fs::write(&npkg_path, &fix.npkg_bytes).expect("write .npkg");
    fs::write(&nld1_path, &fix.nld1_bytes).expect("write .nld1");
    let npkg_s = npkg_path.to_str().expect("utf8");
    let nld1_s = nld1_path.to_str().expect("utf8");
    let spec_hex = fix.spec_id.to_hex();
    let expected_npkg_hex = Blake3Hex32::of_bytes(&fix.npkg_bytes).to_hex();

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);

    // Add unfrozen term (spec_id == None) and verify prove refuses retroactive --spec-id stamping!
    let _ = run_ucm_json_ok(&[
        "add",
        nssa_s,
        "--as",
        "math.unfrozen",
        "--store",
        store_s,
        "--json",
    ]);
    let head_file = store_dir.join("ucm-branches").join("main.head");
    let cache_root_file = store_dir.join(PROOF_CACHE_ROOT_FILENAME);
    let world_root_file = store_dir.join("world_root.hex");
    let head_unfrozen = fs::read_to_string(&head_file).expect("read head");

    let unfrozen_out = run_ucm(&[
        "prove",
        "math.unfrozen",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        fix.isa_tag,
        "--step-bound",
        "370",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--spec-id",
        &spec_hex,
    ]);
    assert!(!unfrozen_out.status.success());
    let unfrozen_err = String::from_utf8_lossy(&unfrozen_out.stderr);
    assert!(
        unfrozen_err.contains(E_NUCM_PROVE_SPEC_MISMATCH),
        "stderr={unfrozen_err}"
    );
    assert_eq!(fs::read_to_string(&head_file).expect("head"), head_unfrozen);
    assert!(!cache_root_file.exists());
    assert!(!world_root_file.exists());

    // Now set up a clean store with frozen term + sibling alias sharing the exact same dag_root!
    let store2_dir = dir.path().join("store2");
    let store2_s = store2_dir.to_str().expect("utf8 store2");
    let _ = run_ucm_json_ok(&["init", "--store", store2_s, "--json"]);
    let added = run_ucm_json_ok(&[
        "add",
        nssa_s,
        "--as",
        "math.kernel_a",
        "--store",
        store2_s,
        "--spec-id",
        &spec_hex,
        "--json",
    ]);
    let dag_root = added["dag_root"].as_str().expect("dag_root").to_string();
    let _ = run_ucm_json_ok(&[
        "alias",
        "math.kernel_a",
        "math.kernel_b",
        "--store",
        store2_s,
        "--json",
    ]);

    let head2_file = store2_dir.join("ucm-branches").join("main.head");
    let cache2_file = store2_dir.join(PROOF_CACHE_ROOT_FILENAME);
    let world2_file = store2_dir.join("world_root.hex");
    let orig_head2 = fs::read_to_string(&head2_file).expect("read head2");

    // 1. --stack-bytes mismatch (both higher 128 and lower 32 vs 64) -> E_NPC1_INVALID_NPKG,
    //    leaving ALL 3 root pointer files untouched!
    for bad_stack in ["128", "32"] {
        let out = run_ucm(&[
            "prove",
            "math.kernel_a",
            "--store",
            store2_s,
            "--npkg",
            npkg_s,
            "--proof-nld1",
            nld1_s,
            "--isa",
            fix.isa_tag,
            "--step-bound",
            "370",
            "--stack-bytes",
            bad_stack,
            "--nanoda-stack",
            "8388608",
            "--con-ron-verified",
            "true",
            "--leanchecker-verified",
            "true",
        ]);
        assert!(!out.status.success(), "bad_stack={bad_stack} must fail");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("E_NPC1_INVALID_NPKG"), "stderr={stderr}");
        assert_eq!(fs::read_to_string(&head2_file).expect("head2"), orig_head2);
        assert!(!cache2_file.exists());
        assert!(!world2_file.exists());
    }

    // 2. Leading '+' on numeric flags (--ct, --step-bound) -> E_NUCM_USAGE!
    for bad_plus in [
        vec!["--ct", "+1", "--step-bound", "370"],
        vec!["--ct", "1", "--step-bound", "+370"],
    ] {
        let mut cmd = vec![
            "prove",
            "math.kernel_a",
            "--store",
            store2_s,
            "--npkg",
            npkg_s,
            "--proof-nld1",
            nld1_s,
            "--isa",
            fix.isa_tag,
            "--stack-bytes",
            "64",
            "--nanoda-stack",
            "8388608",
            "--con-ron-verified",
            "true",
            "--leanchecker-verified",
            "true",
        ];
        cmd.extend_from_slice(&bad_plus);
        let out = run_ucm(&cmd);
        assert!(!out.status.success());
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(E_NUCM_USAGE), "stderr={stderr}");
    }

    // 3. #hash selector with sibling aliases -> E_NUCM_AMBIGUOUS_HASH, all 3 roots untouched!
    let hash_sel = format!("#{}", &dag_root[..12]);
    let ambig = run_ucm(&[
        "prove",
        &hash_sel,
        "--store",
        store2_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        fix.isa_tag,
        "--step-bound",
        "370",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
    ]);
    assert!(!ambig.status.success());
    let ambig_err = String::from_utf8_lossy(&ambig.stderr);
    assert!(
        ambig_err.contains(E_NUCM_AMBIGUOUS_HASH),
        "expected {E_NUCM_AMBIGUOUS_HASH}, got stderr={ambig_err}"
    );
    assert_eq!(fs::read_to_string(&head2_file).expect("head2"), orig_head2);
    assert!(!cache2_file.exists());
    assert!(!world2_file.exists());

    // 4. Explicit path prove updates ALL sibling aliases atomically!
    let proved1 = run_ucm_json_ok(&[
        "prove",
        "math.kernel_a",
        "--store",
        store2_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        fix.isa_tag,
        "--step-bound",
        "370",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--json",
    ]);
    let gen1 = proved1["generation"].as_u64().expect("generation");
    let snap1 = proved1["snapshot_hash"]
        .as_str()
        .expect("snapshot_hash")
        .to_string();
    assert_eq!(
        proved1["updated_paths"],
        serde_json::json!(["math.kernel_a", "math.kernel_b"])
    );

    let find_all = run_ucm_json_ok(&[
        "find",
        "--store",
        store2_s,
        "--prefix",
        "math.kernel_",
        "--json",
    ]);
    let matches = find_all["matches"].as_array().expect("matches array");
    assert_eq!(matches.len(), 2);
    for m in matches {
        assert_eq!(m["npkg_v3_blob"], expected_npkg_hex);
        assert_eq!(m["spec_id"], spec_hex);
    }

    // Confirm `noble ucm cutoff-check` succeeds cleanly on both sibling aliases!
    let cutoff = run_ucm_json_ok(&[
        "cutoff-check",
        "math.kernel_a",
        "--store",
        store2_s,
        "--json",
    ]);
    assert_eq!(cutoff["schema"], UCM_CUTOFF_CHECK_SCHEMA_V1);
    assert_eq!(cutoff["spec_id"], spec_hex);

    // 5. Idempotent re-prove MUST NOT bump generation or rewrite branch head!
    let proved2 = run_ucm_json_ok(&[
        "prove",
        "math.kernel_a",
        "--store",
        store2_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        fix.isa_tag,
        "--step-bound",
        "370",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--json",
    ]);
    assert_eq!(proved2["generation"].as_u64(), Some(gen1));
    assert_eq!(proved2["snapshot_hash"].as_str(), Some(snap1.as_str()));

    // 6. Conflicting sibling alias spec_id -> E_NUCM_PROVE_SPEC_MISMATCH, all 3 roots untouched!
    let store3_dir = dir.path().join("store3");
    let store3_s = store3_dir.to_str().expect("utf8 store3");
    let other_spec_hex = Blake3Hex32::of_bytes(b"spec:prove_p34_conflict_sibling").to_hex();
    let _ = run_ucm_json_ok(&["init", "--store", store3_s, "--json"]);
    let _ = run_ucm_json_ok(&[
        "add",
        nssa_s,
        "--as",
        "math.sib_a",
        "--store",
        store3_s,
        "--spec-id",
        &spec_hex,
        "--json",
    ]);
    let _ = run_ucm_json_ok(&[
        "add",
        nssa_s,
        "--as",
        "math.sib_b",
        "--store",
        store3_s,
        "--spec-id",
        &other_spec_hex,
        "--json",
    ]);
    let head3_file = store3_dir.join("ucm-branches").join("main.head");
    let orig_head3 = fs::read_to_string(&head3_file).expect("read head3");
    let conflict_out = run_ucm(&[
        "prove",
        "math.sib_a",
        "--store",
        store3_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        fix.isa_tag,
        "--step-bound",
        "370",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
    ]);
    assert!(!conflict_out.status.success());
    let conflict_err = String::from_utf8_lossy(&conflict_out.stderr);
    assert!(
        conflict_err.contains(E_NUCM_PROVE_SPEC_MISMATCH),
        "expected {E_NUCM_PROVE_SPEC_MISMATCH}, got stderr={conflict_err}"
    );
    assert_eq!(fs::read_to_string(&head3_file).expect("head3"), orig_head3);
    assert!(!store3_dir.join(PROOF_CACHE_ROOT_FILENAME).exists());
    assert!(!store3_dir.join("world_root.hex").exists());
}

fn build_mock_elf64(e_machine: u16, code: &[u8]) -> Vec<u8> {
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
    elf[text_off..text_off + code.len()].copy_from_slice(code);
    elf
}

fn build_nfat_payload(slices: &[(NpkgCoreIsaProfile, &[u8])]) -> Vec<u8> {
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
    let mut out = vec![0u8; dir_end];
    out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, &(profile, bytes)) in slices.iter().enumerate() {
        let off = out.len().div_ceil(16) * 16;
        out.resize(off, 0);
        out.extend_from_slice(bytes);
        let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
        out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        out[rec + 32..rec + 64].copy_from_slice(blake3::hash(bytes).as_bytes());
    }
    out
}

#[test]
fn ucm_prove_multi_symbol_heterogeneous_stack_and_fat_cross_isa_resolve() {
    let dir = TempDirGuard::create("ucm_prove_multi_fat");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store");
    let nssa_multi = dir.path().join("multi.nssa");
    let nssa_fat = dir.path().join("fat.nssa");
    fs::write(&nssa_multi, NSSA_PURE_MIX).expect("write multi.nssa");
    fs::write(&nssa_fat, NSSA_ADD_3SLOT).expect("write fat.nssa");

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);

    // 1. Multi-symbol SingleIsa container with heterogeneous stack bounds (64 vs 128).
    let (host_isa, host_machine) = host_isa_profile();
    let sym0_code = [0x90u8, 0x90, 0x90, 0xc3];
    let sym1_code = [0x90u8, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0xc3];
    let mut multi_exec = Vec::with_capacity(sym0_code.len() + sym1_code.len());
    multi_exec.extend_from_slice(&sym0_code);
    multi_exec.extend_from_slice(&sym1_code);
    let multi_elf = build_mock_elf64(host_machine, &multi_exec);
    let multi_spec = Blake3Hex32::of_bytes(b"spec:multi_hetero_stack");
    let multi_contract = Blake3Hex32::of_bytes(b"contract:multi_hetero_stack");
    let multi_abi = Blake3Hex32::of_bytes(b"abi:multi_hetero_stack");
    let nld1_small = build_minimal_nld1_delta("Noble.ProveCli.MultiSmall");
    let nld1_large = build_minimal_nld1_delta("Noble.ProveCli.MultiLarge");
    let multi_syms = [
        NpkgV3BuildSymbol {
            name: "sym_small",
            exec_offset: 0,
            size_bytes: sym0_code.len() as u32,
            stack_bound_bytes: 64,
            isa_profile: host_isa,
            spec_id: *multi_spec.as_bytes(),
            target_root: "Noble.ProveCli.MultiSmall",
            nld1_bytes: &nld1_small,
        },
        NpkgV3BuildSymbol {
            name: "sym_large",
            exec_offset: sym0_code.len() as u32,
            size_bytes: sym1_code.len() as u32,
            stack_bound_bytes: 128,
            isa_profile: host_isa,
            spec_id: *multi_spec.as_bytes(),
            target_root: "Noble.ProveCli.MultiLarge",
            nld1_bytes: &nld1_large,
        },
    ];
    let multi_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *multi_spec.as_bytes(),
        contract_id: *multi_contract.as_bytes(),
        abi_id: *multi_abi.as_bytes(),
        metadata_bytes: b"multi-hetero",
        exec_text_bytes: &multi_exec,
        payload_bytes: &multi_elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &multi_syms,
    })
    .expect("build multi-symbol .npkg v3");

    let multi_npkg_path = dir.path().join("multi.npkg");
    let nld1_small_path = dir.path().join("small.nld1");
    let nld1_large_path = dir.path().join("large.nld1");
    fs::write(&multi_npkg_path, &multi_npkg).expect("write multi.npkg");
    fs::write(&nld1_small_path, &nld1_small).expect("write small.nld1");
    fs::write(&nld1_large_path, &nld1_large).expect("write large.nld1");

    let multi_spec_hex = multi_spec.to_hex();
    let _ = run_ucm_json_ok(&[
        "add",
        nssa_multi.to_str().expect("utf8"),
        "--as",
        "math.multi",
        "--store",
        store_s,
        "--spec-id",
        &multi_spec_hex,
        "--json",
    ]);

    // Prove symbol 0 (stack=64, step=200) and symbol 1 (stack=128, step=100) cleanly!
    let p_small = run_ucm_json_ok(&[
        "prove",
        "math.multi",
        "--store",
        store_s,
        "--npkg",
        multi_npkg_path.to_str().expect("utf8"),
        "--proof-nld1",
        nld1_small_path.to_str().expect("utf8"),
        "--isa",
        host_isa.as_str(),
        "--step-bound",
        "200",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--json",
    ]);
    assert_eq!(p_small["pareto_admission_tier"], "structural_unadmitted");
    assert_eq!(p_small["execution_admitted"], false);

    let p_large = run_ucm_json_ok(&[
        "prove",
        "math.multi",
        "--store",
        store_s,
        "--npkg",
        multi_npkg_path.to_str().expect("utf8"),
        "--proof-nld1",
        nld1_large_path.to_str().expect("utf8"),
        "--isa",
        host_isa.as_str(),
        "--step-bound",
        "100",
        "--stack-bytes",
        "128",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--json",
    ]);
    assert_eq!(p_large["pareto_admission_tier"], "structural_unadmitted");
    assert_eq!(p_large["execution_admitted"], false);

    // Mismatched stack for large symbol (64 vs 128) MUST fail closed.
    let bad_stack = run_ucm(&[
        "prove",
        "math.multi",
        "--store",
        store_s,
        "--npkg",
        multi_npkg_path.to_str().expect("utf8"),
        "--proof-nld1",
        nld1_large_path.to_str().expect("utf8"),
        "--isa",
        host_isa.as_str(),
        "--step-bound",
        "100",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
    ]);
    assert!(!bad_stack.status.success());
    assert!(String::from_utf8_lossy(&bad_stack.stderr).contains("E_NPC1_INVALID_NPKG"));

    // Resolve under tight stack budget (64) selects sym_small; under 128 selects sym_large.
    let res_64 = run_ucm_json_ok(&[
        "resolve",
        "math.multi",
        "--store",
        store_s,
        "--isa",
        host_isa.as_str(),
        "--max-stack",
        "64",
        "--allow-unadmitted-diagnostic",
        "--json",
    ]);
    assert_eq!(res_64["unadmitted_fallback"]["metrics"]["stack_bytes"], 64);
    assert_eq!(res_64["unadmitted_fallback"]["metrics"]["step_bound"], 200);
    assert_eq!(res_64["execution_admitted"], false);

    let res_128 = run_ucm_json_ok(&[
        "resolve",
        "math.multi",
        "--store",
        store_s,
        "--isa",
        host_isa.as_str(),
        "--max-stack",
        "128",
        "--allow-unadmitted-diagnostic",
        "--json",
    ]);
    assert_eq!(res_128["unadmitted_fallback"]["metrics"]["stack_bytes"], 128);
    assert_eq!(res_128["unadmitted_fallback"]["metrics"]["step_bound"], 100);
    assert_eq!(res_128["execution_admitted"], false);

    // 2. FatMultiIsa container with cross-ISA `aarch64-neon` proved on x86_64 host.
    let x86_code = [0x90u8, 0x90, 0x90, 0xc3];
    let a64_code = [0x1fu8, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6];
    let a64_offset = 16usize;
    let mut fat_exec = vec![0u8; a64_offset + a64_code.len()];
    fat_exec[..x86_code.len()].copy_from_slice(&x86_code);
    fat_exec[a64_offset..].copy_from_slice(&a64_code);
    let x86_elf = build_mock_elf64(62, &x86_code);
    let a64_elf = build_mock_elf64(183, &a64_code);
    let fat_payload = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, &x86_elf),
        (NpkgCoreIsaProfile::Aarch64Neon, &a64_elf),
    ]);
    let fat_spec = Blake3Hex32::of_bytes(b"spec:fat_cross_isa");
    let fat_contract = Blake3Hex32::of_bytes(b"contract:fat_cross_isa");
    let fat_abi = Blake3Hex32::of_bytes(b"abi:fat_cross_isa");
    let fat_x86_nld1 = build_minimal_nld1_delta("Noble.ProveCli.FatX86");
    let fat_a64_nld1 = build_minimal_nld1_delta("Noble.ProveCli.FatA64");
    let fat_syms = [
        NpkgV3BuildSymbol {
            name: "fat_kernel",
            exec_offset: 0,
            size_bytes: x86_code.len() as u32,
            stack_bound_bytes: 64,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: *fat_spec.as_bytes(),
            target_root: "Noble.ProveCli.FatX86",
            nld1_bytes: &fat_x86_nld1,
        },
        NpkgV3BuildSymbol {
            name: "fat_kernel",
            exec_offset: a64_offset as u32,
            size_bytes: a64_code.len() as u32,
            stack_bound_bytes: 96,
            isa_profile: NpkgCoreIsaProfile::Aarch64Neon,
            spec_id: *fat_spec.as_bytes(),
            target_root: "Noble.ProveCli.FatA64",
            nld1_bytes: &fat_a64_nld1,
        },
    ];
    let fat_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::FatMultiIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *fat_spec.as_bytes(),
        contract_id: *fat_contract.as_bytes(),
        abi_id: *fat_abi.as_bytes(),
        metadata_bytes: b"fat-cross-isa",
        exec_text_bytes: &fat_exec,
        payload_bytes: &fat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &fat_syms,
    })
    .expect("build FatMultiIsa .npkg v3");

    let fat_npkg_path = dir.path().join("fat.npkg");
    let fat_a64_nld1_path = dir.path().join("fat_a64.nld1");
    fs::write(&fat_npkg_path, &fat_npkg).expect("write fat.npkg");
    fs::write(&fat_a64_nld1_path, &fat_a64_nld1).expect("write fat_a64.nld1");

    let fat_spec_hex = fat_spec.to_hex();
    let fat_abi_hex = fat_abi.to_hex();
    let expected_fat_npkg_hex = Blake3Hex32::of_bytes(&fat_npkg).to_hex();
    let expected_a64_nld1_hex = Blake3Hex32::of_bytes(&fat_a64_nld1).to_hex();

    let fat_added = run_ucm_json_ok(&[
        "add",
        nssa_fat.to_str().expect("utf8"),
        "--as",
        "math.fat",
        "--store",
        store_s,
        "--spec-id",
        &fat_spec_hex,
        "--json",
    ]);
    let fat_dag_root = fat_added["dag_root"].as_str().expect("dag_root").to_string();

    let fat_proved = run_ucm_json_ok(&[
        "prove",
        "math.fat",
        "--store",
        store_s,
        "--npkg",
        fat_npkg_path.to_str().expect("utf8"),
        "--proof-nld1",
        fat_a64_nld1_path.to_str().expect("utf8"),
        "--isa",
        "aarch64-neon",
        "--step-bound",
        "150",
        "--stack-bytes",
        "96",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--json",
    ]);
    assert_eq!(fat_proved["isa_tag"], "aarch64-neon");
    assert_eq!(fat_proved["npkg_v3_blob"], expected_fat_npkg_hex);
    assert_eq!(fat_proved["proof_nld1_blob"], expected_a64_nld1_hex);
    assert_eq!(fat_proved["pareto_admission_tier"], "structural_unadmitted");
    assert_eq!(fat_proved["execution_admitted"], false);
    let note = fat_proved["admission_note"]
        .as_str()
        .expect("admission_note");
    assert!(note.contains("spec_id/abi_id/isa/nld1"), "note={note}");
    assert!(note.contains("caller-supplied NPC1 metadata"), "note={note}");

    let fat_resolve = run_ucm_json_ok(&[
        "resolve",
        "math.fat",
        "--store",
        store_s,
        "--isa",
        "aarch64-neon",
        "--allow-unadmitted-diagnostic",
        "--json",
    ]);
    assert_eq!(fat_resolve["schema"], UCM_RESOLVE_SCHEMA_V1);
    assert_eq!(fat_resolve["admission_tier"], "structural_unadmitted");
    assert_eq!(fat_resolve["proof_admitted"], false);
    assert_eq!(fat_resolve["execution_admitted"], false);
    assert_eq!(
        fat_resolve["unadmitted_fallback"]["npkg_blob_blake3"],
        expected_fat_npkg_hex
    );
    assert_eq!(
        fat_resolve["unadmitted_fallback"]["metrics"]["stack_bytes"],
        96
    );
    assert_eq!(
        fat_resolve["unadmitted_fallback"]["metrics"]["step_bound"],
        150
    );

    let fat_cache = run_ucm_json_ok(&[
        "cache-get",
        "--store",
        store_s,
        "--kind",
        "proof",
        "--dag-root",
        &fat_dag_root,
        "--spec-id",
        &fat_spec_hex,
        "--abi-id",
        &fat_abi_hex,
        "--checker-id",
        DEFAULT_UCM_PROVE_CHECKER_ID,
        "--isa",
        "aarch64-neon",
        "--json",
    ]);
    assert_eq!(fat_cache["schema"], UCM_CACHE_GET_SCHEMA_V1);
    assert_eq!(fat_cache["found"], true);
    assert_eq!(
        fat_cache["entry"]["payload"]["npkg_v3_blob"],
        expected_fat_npkg_hex
    );
    assert_eq!(
        fat_cache["entry"]["payload"]["proof_nld1_blob"],
        expected_a64_nld1_hex
    );
    assert_eq!(fat_cache["entry"]["payload"]["proven_stack_bytes"], 96);
    assert_eq!(fat_cache["execution_admitted"], false);
}

#[cfg(unix)]
struct DirModeGuard {
    path: PathBuf,
    restore_mode: u32,
}

#[cfg(unix)]
impl DirModeGuard {
    fn set_mode(path: PathBuf, temp_mode: u32, restore_mode: u32) -> Self {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&path, fs::Permissions::from_mode(temp_mode))
            .expect("set temp dir permissions");
        Self { path, restore_mode }
    }
}

#[cfg(unix)]
impl Drop for DirModeGuard {
    fn drop(&mut self) {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(&self.path, fs::Permissions::from_mode(self.restore_mode));
    }
}

#[cfg(unix)]
#[test]
fn ucm_prove_step3_branch_write_failure_rolls_back_world_and_cache_roots() {
    let dir = TempDirGuard::create("ucm_prove_rollback");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store");
    let nssa1 = dir.path().join("k1.nssa");
    let nssa2 = dir.path().join("k2.nssa");
    fs::write(&nssa1, NSSA_PURE_MIX).expect("write k1.nssa");
    fs::write(&nssa2, NSSA_ADD_3SLOT).expect("write k2.nssa");

    let fix1 = build_structural_npkg_fixture("rb_one", 64);
    let npkg1 = dir.path().join("k1.npkg");
    let nld1 = dir.path().join("k1.nld1");
    fs::write(&npkg1, &fix1.npkg_bytes).expect("write k1.npkg");
    fs::write(&nld1, &fix1.nld1_bytes).expect("write k1.nld1");
    let spec1_hex = fix1.spec_id.to_hex();

    let fix2 = build_structural_npkg_fixture("rb_two", 128);
    let npkg2 = dir.path().join("k2.npkg");
    let nld2 = dir.path().join("k2.nld1");
    fs::write(&npkg2, &fix2.npkg_bytes).expect("write k2.npkg");
    fs::write(&nld2, &fix2.nld1_bytes).expect("write k2.nld1");
    let spec2_hex = fix2.spec_id.to_hex();

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let _ = run_ucm_json_ok(&[
        "add",
        nssa1.to_str().expect("utf8"),
        "--as",
        "math.rb1",
        "--store",
        store_s,
        "--spec-id",
        &spec1_hex,
        "--json",
    ]);

    let branches_dir = store_dir.join("ucm-branches");
    let head_file = branches_dir.join("main.head");
    let cache_root_file = store_dir.join(PROOF_CACHE_ROOT_FILENAME);
    let world_root_file = store_dir.join("world_root.hex");
    let orig_head = fs::read_to_string(&head_file).expect("read orig head");
    assert!(!cache_root_file.exists());
    assert!(!world_root_file.exists());

    // Case A: neither world_root.hex nor ucm-proof-cache.root existed before -> both removed!
    {
        let _ro_guard = DirModeGuard::set_mode(branches_dir.clone(), 0o500, 0o700);
        let out = run_ucm(&[
            "prove",
            "math.rb1",
            "--store",
            store_s,
            "--npkg",
            npkg1.to_str().expect("utf8"),
            "--proof-nld1",
            nld1.to_str().expect("utf8"),
            "--isa",
            fix1.isa_tag,
            "--step-bound",
            "370",
            "--stack-bytes",
            "64",
            "--nanoda-stack",
            "8388608",
            "--con-ron-verified",
            "true",
            "--leanchecker-verified",
            "true",
        ]);
        assert!(!out.status.success(), "read-only ucm-branches/ must fail prove");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(E_NUCM_IO), "expected {E_NUCM_IO}, stderr={stderr}");
    }
    assert_eq!(fs::read_to_string(&head_file).expect("head after A"), orig_head);
    assert!(
        !world_root_file.exists(),
        "world_root.hex must be rolled back (removed) on Step-3 failure"
    );
    assert!(
        !cache_root_file.exists(),
        "ucm-proof-cache.root must be rolled back (removed) on Step-3 failure"
    );

    // Case B: BOTH roots already existed before -> restored to exact pre-call hex digests!
    let _ = run_ucm_json_ok(&[
        "prove",
        "math.rb1",
        "--store",
        store_s,
        "--npkg",
        npkg1.to_str().expect("utf8"),
        "--proof-nld1",
        nld1.to_str().expect("utf8"),
        "--isa",
        fix1.isa_tag,
        "--step-bound",
        "370",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--json",
    ]);
    let pre_world = fs::read_to_string(&world_root_file).expect("pre world_root.hex");
    let pre_cache = fs::read_to_string(&cache_root_file).expect("pre ucm-proof-cache.root");

    let _ = run_ucm_json_ok(&[
        "add",
        nssa2.to_str().expect("utf8"),
        "--as",
        "math.rb2",
        "--store",
        store_s,
        "--spec-id",
        &spec2_hex,
        "--json",
    ]);
    let pre_head2 = fs::read_to_string(&head_file).expect("pre head2");

    {
        let _ro_guard = DirModeGuard::set_mode(branches_dir, 0o500, 0o700);
        let out = run_ucm(&[
            "prove",
            "math.rb2",
            "--store",
            store_s,
            "--npkg",
            npkg2.to_str().expect("utf8"),
            "--proof-nld1",
            nld2.to_str().expect("utf8"),
            "--isa",
            fix2.isa_tag,
            "--step-bound",
            "250",
            "--stack-bytes",
            "128",
            "--nanoda-stack",
            "8388608",
            "--con-ron-verified",
            "true",
            "--leanchecker-verified",
            "true",
        ]);
        assert!(!out.status.success(), "read-only ucm-branches/ must fail prove");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(E_NUCM_IO), "expected {E_NUCM_IO}, stderr={stderr}");
    }
    assert_eq!(fs::read_to_string(&head_file).expect("head after B"), pre_head2);
    assert_eq!(
        fs::read_to_string(&world_root_file).expect("world_root after B"),
        pre_world,
        "world_root.hex must roll back to exact pre-call root"
    );
    assert_eq!(
        fs::read_to_string(&cache_root_file).expect("cache_root after B"),
        pre_cache,
        "ucm-proof-cache.root must roll back to exact pre-call root"
    );
}

#[test]
fn ucm_prove_missing_file_with_rejected_fail_closed_name_returns_io_not_symlink() {
    let dir = TempDirGuard::create("ucm_prove_p31_name");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store");
    let nssa_path = dir.path().join("kernel.nssa");
    fs::write(&nssa_path, NSSA_PURE_MIX).expect("write kernel.nssa");

    let fix = build_structural_npkg_fixture("p31_name", 64);
    let npkg_path = dir.path().join("kernel.npkg");
    let nld1_path = dir.path().join("kernel.nld1");
    fs::write(&npkg_path, &fix.npkg_bytes).expect("write .npkg");
    fs::write(&nld1_path, &fix.nld1_bytes).expect("write .nld1");
    let spec_hex = fix.spec_id.to_hex();

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let _ = run_ucm_json_ok(&[
        "add",
        nssa_path.to_str().expect("utf8"),
        "--as",
        "math.kernel",
        "--store",
        store_s,
        "--spec-id",
        &spec_hex,
        "--json",
    ]);

    let missing_npkg = dir.path().join("missing (rejected fail-closed).npkg");
    let missing_nld1 = dir.path().join("missing (rejected fail-closed).nld1");

    let out_npkg = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        missing_npkg.to_str().expect("utf8"),
        "--proof-nld1",
        nld1_path.to_str().expect("utf8"),
        "--isa",
        fix.isa_tag,
        "--step-bound",
        "370",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
    ]);
    assert!(!out_npkg.status.success());
    let err_npkg = String::from_utf8_lossy(&out_npkg.stderr);
    assert!(err_npkg.contains(E_NUCM_IO), "stderr={err_npkg}");
    assert!(!err_npkg.contains(E_NUCM_PROVE_SYMLINK), "stderr={err_npkg}");

    let out_nld1 = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_path.to_str().expect("utf8"),
        "--proof-nld1",
        missing_nld1.to_str().expect("utf8"),
        "--isa",
        fix.isa_tag,
        "--step-bound",
        "370",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
    ]);
    assert!(!out_nld1.status.success());
    let err_nld1 = String::from_utf8_lossy(&out_nld1.stderr);
    assert!(err_nld1.contains(E_NUCM_IO), "stderr={err_nld1}");
    assert!(!err_nld1.contains(E_NUCM_PROVE_SYMLINK), "stderr={err_nld1}");
}
