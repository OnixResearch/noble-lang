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

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

use noble_store_core::core::Blake3Hex32;
use noble_store_core::local_disk::E_GC_INVALID_HISTORY_LIMIT;
use noble_tools::lms_signer::{decode_hex, encode_hex, TestLmsSigner};
use noble_tools::ucm_cache_cli::{
    PROOF_CACHE_ROOT_FILENAME, UCM_CACHE_GET_SCHEMA_V1, UCM_CACHE_STATS_SCHEMA_V1,
};
use noble_tools::ucm_cli::{E_NUCM_AMBIGUOUS_HASH, E_NUCM_IO, E_NUCM_STORE, E_NUCM_USAGE};
use noble_tools::ucm_cutoff_cli::UCM_CUTOFF_CHECK_SCHEMA_V1;
use noble_tools::ucm_propagate_cli::UCM_RESOLVE_SCHEMA_V1;
use noble_tools::ucm_prove_test_cli::{
    DEFAULT_UCM_PROVE_CHECKER_ID, DEFAULT_UCM_TEST_CHECKER_ID, DEFAULT_UCM_TEST_ISA,
    E_NUCM_PROVE_ABI_MISMATCH, E_NUCM_PROVE_POLICY_INVALID, E_NUCM_PROVE_SPEC_MISMATCH,
    E_NUCM_PROVE_SYMLINK, E_NUCM_TEST_EVAL_FAILED, UCM_COMPILE_ISA_X86_64_REGALLOC,
    UCM_COMPILE_SCHEMA_V1, UCM_GC_SCHEMA_V1, UCM_PROVE_KEYLESS_ADMISSION_NOTE,
    UCM_PROVE_LIVE_ADMISSION_NOTE, UCM_PROVE_SCHEMA_V1,
    UCM_PURE_TEST_SPEC_DOMAIN, UCM_TEST_SCHEMA_V1,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NFAT_PAYLOAD_HEADER_SIZE,
    NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, E_NPKG_V3_CODE_BINDING_MISMATCH,
    E_NPKG_V3_MEANING_CLOSURE_MISMATCH, E_RELEASE_DEV_KEY_FORBIDDEN,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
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
        "test", "math.mix", "--store", store_s, "--args", "7,5", "--json",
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
        "test", &hash_sel, "--store", store_s, "--args", "7,5", "--json",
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
        vec![
            "test",
            "math.mix",
            "--store",
            store_s,
            "--args",
            "1,2,3,4,5",
        ],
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
        assert!(
            stderr.contains(E_NUCM_USAGE),
            "args={bad_args:?} stderr={stderr}"
        );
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
        assert!(
            !sym_out.status.success(),
            "symlink --store must fail closed"
        );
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
    assert!(proved["proof_table_blob"].is_null());
    assert!(proved["cache_root"].is_string());
    assert!(proved["world_root"].is_string());
    assert!(proved["snapshot_hash"].is_string());
    assert_eq!(proved["pareto_admission_tier"], "structural_unadmitted");
    assert_eq!(proved["pareto_admitted_to_frontier"], true);
    assert_eq!(proved["auth_mode"], "structural_unadmitted");
    assert_eq!(proved["live_nostd_kernel_replayed"], false);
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
    assert_eq!(
        cache_get["entry"]["payload"]["nanoda_stack_bytes"],
        8_388_608
    );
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
    assert_eq!(find_after["matches"][0]["npkg_v3_blob"], expected_npkg_hex);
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
        assert_eq!(
            cur_head, orig_head,
            "{label}: branch head must remain untouched"
        );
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
    assert!(
        stderr.contains("E_NPC1_INVALID_NANODA_STACK"),
        "stderr={stderr}"
    );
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
    assert!(
        stderr.contains("E_NPC1_INCOMPLETE_KERNEL_CHECK"),
        "stderr={stderr}"
    );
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
    assert!(
        stderr.contains("E_NPC1_INCOMPLETE_KERNEL_CHECK"),
        "stderr={stderr}"
    );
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
    assert!(
        stderr.contains(E_NUCM_PROVE_SPEC_MISMATCH),
        "stderr={stderr}"
    );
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
    assert!(
        stderr.contains(E_NUCM_PROVE_ABI_MISMATCH),
        "stderr={stderr}"
    );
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
    let id_res = run_ucm_json_ok(&[
        "test", "math.id", "--store", store_s, "--args", "99", "--json",
    ]);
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
        id_res["cache_key_spec_id"]
            .as_str()
            .expect("cache_key_spec_id"),
        "--abi-id",
        id_res["cache_key_abi_id"]
            .as_str()
            .expect("cache_key_abi_id"),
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
        "test", "math.add", "--store", store_s, "--args", "17,25", "--json",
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
        vec![
            "test", "math.id", "--store", store_s, "--args", "1,2", "--json",
        ],
        vec![
            "test", "math.add", "--store", store_s, "--args", "1", "--json",
        ],
        vec![
            "test", "math.add", "--store", store_s, "--args", "1,2,3", "--json",
        ],
        vec![
            "test",
            "math.sum3",
            "--store",
            store_s,
            "--args",
            "1,2",
            "--json",
        ],
        vec![
            "test",
            "math.sum3",
            "--store",
            store_s,
            "--args",
            "1,2,3,4",
            "--json",
        ],
        vec![
            "test", "math.id", "--store", store_s, "--args", "+1", "--json",
        ],
        vec![
            "test", "math.id", "--store", store_s, "--args", "0x+1", "--json",
        ],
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
        assert!(
            stderr.contains(E_NUCM_USAGE),
            "args={bad:?} stderr={stderr}"
        );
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
    assert_eq!(
        res_128["unadmitted_fallback"]["metrics"]["stack_bytes"],
        128
    );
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
    let fat_dag_root = fat_added["dag_root"]
        .as_str()
        .expect("dag_root")
        .to_string();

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
    assert!(
        note.contains("caller-supplied NPC1 metadata"),
        "note={note}"
    );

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
        assert!(
            !out.status.success(),
            "read-only ucm-branches/ must fail prove"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains(E_NUCM_IO),
            "expected {E_NUCM_IO}, stderr={stderr}"
        );
    }
    assert_eq!(
        fs::read_to_string(&head_file).expect("head after A"),
        orig_head
    );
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
        assert!(
            !out.status.success(),
            "read-only ucm-branches/ must fail prove"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains(E_NUCM_IO),
            "expected {E_NUCM_IO}, stderr={stderr}"
        );
    }
    assert_eq!(
        fs::read_to_string(&head_file).expect("head after B"),
        pre_head2
    );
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
    assert!(
        !err_npkg.contains(E_NUCM_PROVE_SYMLINK),
        "stderr={err_npkg}"
    );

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
    assert!(
        !err_nld1.contains(E_NUCM_PROVE_SYMLINK),
        "stderr={err_nld1}"
    );
}

// ---------------------------------------------------------------------------
// Boundary #4 CLI E2E: `noble ucm gc --store <dir> [--keep-last <N>] [--dry-run] [--json]`
// ---------------------------------------------------------------------------

fn count_blob_files_recursive(dir: &Path) -> usize {
    let mut count = 0usize;
    if let Ok(entries) = fs::read_dir(dir) {
        for entry in entries.flatten() {
            let p = entry.path();
            if p.is_dir() {
                count += count_blob_files_recursive(&p);
            } else if p.extension().and_then(|e| e.to_str()) == Some("blob") {
                count += 1;
            }
        }
    }
    count
}

#[test]
fn ucm_gc_cli_dry_run_and_keep_last_compacts_history() {
    let dir = TempDirGuard::create("ucm_gc_cli");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store");
    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);

    // Add initial version + 4 updates => 5 distinct term DAGs & 6 snapshots in history.
    let src_path = dir.path().join("evolving.nssa");
    for version in 1u64..=5u64 {
        let src = format!(
            "fn mix(%a: i64, %b: i64) -> i64 {{\n\
               %s = i64.add %a, %b\n\
               %c = const {version}\n\
               %r = i64.mul %s, %c\n\
               ret %r\n\
             }}\n"
        );
        fs::write(&src_path, src).expect("write evolving.nssa");
        let sub = if version == 1 { "add" } else { "update" };
        let _ = run_ucm_json_ok(&[
            sub,
            src_path.to_str().expect("utf8"),
            "--as",
            "math.mix",
            "--store",
            store_s,
            "--json",
        ]);
    }

    let head_file = store_dir.join("ucm-branches").join("main.head");
    let head_before = fs::read_to_string(&head_file).expect("read main.head before gc");
    let blobs_dir = store_dir.join("blobs");
    let blob_count_before = count_blob_files_recursive(&blobs_dir);
    assert!(
        blob_count_before >= 10,
        "expected >= 10 blobs before GC, found {blob_count_before}"
    );

    // 1. Dry-run predicts deletions with 0 disk changes.
    let dry = run_ucm_json_ok(&[
        "gc",
        "--store",
        store_s,
        "--keep-last",
        "2",
        "--dry-run",
        "--json",
    ]);
    assert_eq!(dry["schema"], UCM_GC_SCHEMA_V1);
    assert_eq!(dry["ok"], true);
    assert_eq!(dry["history_policy"], "keep_last");
    assert_eq!(dry["keep_last"], 2);
    assert_eq!(dry["dry_run"], true);
    assert_eq!(dry["execution_admitted"], false);
    let predicted_deleted = dry["deleted_blobs"]
        .as_u64()
        .expect("predicted deleted_blobs");
    let predicted_reclaimed = dry["reclaimed_bytes"]
        .as_u64()
        .expect("predicted reclaimed_bytes");
    assert!(
        predicted_deleted > 0,
        "dry-run must predict deletions: {dry}"
    );
    assert!(
        predicted_reclaimed > 0,
        "dry-run must predict reclaimed bytes: {dry}"
    );
    assert_eq!(
        count_blob_files_recursive(&blobs_dir),
        blob_count_before,
        "dry-run must delete 0 blobs on disk"
    );
    assert_eq!(
        fs::read_to_string(&head_file).expect("head after dry-run"),
        head_before
    );

    // 2. Real GC reclaims exact predicted blobs while preserving `.head` and latest 2 snapshots.
    let live = run_ucm_json_ok(&["gc", "--store", store_s, "--keep-last", "2", "--json"]);
    assert_eq!(live["schema"], UCM_GC_SCHEMA_V1);
    assert_eq!(live["ok"], true);
    assert_eq!(live["history_policy"], "keep_last");
    assert_eq!(live["keep_last"], 2);
    assert_eq!(live["dry_run"], false);
    assert_eq!(live["deleted_blobs"], predicted_deleted);
    assert_eq!(live["reclaimed_bytes"], predicted_reclaimed);
    assert_eq!(live["execution_admitted"], false);
    assert_eq!(
        fs::read_to_string(&head_file).expect("head after live gc"),
        head_before,
        "GC must never mutate .head"
    );
    let blob_count_after = count_blob_files_recursive(&blobs_dir);
    assert_eq!(
        blob_count_after,
        blob_count_before - (predicted_deleted as usize),
        "live GC must delete exact predicted count"
    );

    // Latest term remains intact and readable via `noble ucm view`.
    let view = run_ucm_json_ok(&["view", "math.mix", "--store", store_s, "--json"]);
    assert_eq!(view["ok"], true);
    assert!(
        view["rendered"]
            .as_str()
            .expect("rendered")
            .contains("const 5"),
        "latest version must survive GC"
    );

    // Repeat GC is idempotent (0 deletions).
    let repeat = run_ucm_json_ok(&["gc", "--store", store_s, "--keep-last", "2", "--json"]);
    assert_eq!(repeat["deleted_blobs"], 0);
    assert_eq!(repeat["reclaimed_bytes"], 0);

    // Text mode & --help succeed cleanly.
    let text_out = run_ucm(&["gc", "--store", store_s, "--dry-run"]);
    assert!(text_out.status.success());
    assert!(String::from_utf8_lossy(&text_out.stdout).contains("execution_admitted : false"));
    assert!(run_ucm(&["gc", "--help"]).status.success());

    // 3. Negative controls: --keep-last 0 fails closed with E_GC_INVALID_HISTORY_LIMIT;
    //    missing --store fails closed without mkdir.
    let zero_out = run_ucm(&["gc", "--store", store_s, "--keep-last", "0", "--json"]);
    assert!(!zero_out.status.success());
    let zero_err = String::from_utf8_lossy(&zero_out.stderr);
    assert!(
        zero_err.contains(E_GC_INVALID_HISTORY_LIMIT),
        "expected {E_GC_INVALID_HISTORY_LIMIT}, stderr={zero_err}"
    );

    let missing_store = dir.path().join("nonexistent-gc-store");
    let missing_out = run_ucm(&[
        "gc",
        "--store",
        missing_store.to_str().expect("utf8"),
        "--json",
    ]);
    assert!(!missing_out.status.success());
    assert!(
        !missing_store.exists(),
        "noble ucm gc must never mkdir nonexistent --store"
    );
    assert!(String::from_utf8_lossy(&missing_out.stderr).contains(E_NUCM_STORE));
}

// ---------------------------------------------------------------------------
// Boundary #1a CLI E2E: `noble ucm compile <path|#hash> --store <dir> --out <out.bin>`
// ---------------------------------------------------------------------------

#[test]
fn ucm_compile_cli_emits_real_x86_64_bytes_from_cas() {
    let dir = TempDirGuard::create("ucm_compile_cli");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store");
    let mix_path = dir.path().join("mix.nssa");
    fs::write(&mix_path, NSSA_PURE_MIX).expect("write mix.nssa");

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

    let out_bin = dir.path().join("mix.bin");
    let compiled = run_ucm_json_ok(&[
        "compile",
        "math.mix",
        "--store",
        store_s,
        "--out",
        out_bin.to_str().expect("utf8"),
        "--json",
    ]);
    assert_eq!(compiled["schema"], UCM_COMPILE_SCHEMA_V1);
    assert_eq!(compiled["ok"], true);
    assert_eq!(compiled["term_path"], "math.mix");
    assert_eq!(compiled["branch"], "main");
    assert_eq!(compiled["dag_root"], dag_root);
    assert_eq!(compiled["isa"], UCM_COMPILE_ISA_X86_64_REGALLOC);
    assert_eq!(compiled["execution_admitted"], false);
    assert!(compiled["admission_note"].is_string());

    let code_bytes = compiled["code_bytes"].as_u64().expect("code_bytes") as usize;
    let code_blake3 = compiled["code_blake3"]
        .as_str()
        .expect("code_blake3")
        .to_string();
    assert!(code_bytes > 0, "compiled machine bytes must be non-empty");

    let disk_bytes = fs::read(&out_bin).expect("read compiled out.bin");
    assert_eq!(disk_bytes.len(), code_bytes);
    assert_eq!(Blake3Hex32::of_bytes(&disk_bytes).to_hex(), code_blake3);
    assert_eq!(
        disk_bytes.last().copied(),
        Some(0xc3u8),
        "compiled x86-64 leaf kernel should end with RET (0xc3)"
    );

    // Compile by #hash_prefix selector yields byte-identical output.
    let out_bin2 = dir.path().join("mix_hash.bin");
    let hash_sel = format!("#{}", &dag_root[..12]);
    let compiled2 = run_ucm_json_ok(&[
        "compile",
        &hash_sel,
        "--store",
        store_s,
        "--out",
        out_bin2.to_str().expect("utf8"),
        "--json",
    ]);
    assert_eq!(compiled2["code_blake3"], code_blake3);
    assert_eq!(fs::read(&out_bin2).expect("read out_bin2"), disk_bytes);

    // Text mode & --help succeed cleanly.
    let out_bin3 = dir.path().join("mix_text.bin");
    let text_out = run_ucm(&[
        "compile",
        "math.mix",
        "--store",
        store_s,
        "--out",
        out_bin3.to_str().expect("utf8"),
    ]);
    assert!(text_out.status.success());
    assert!(String::from_utf8_lossy(&text_out.stdout).contains("execution_admitted : false"));
    assert!(run_ucm(&["compile", "--help"]).status.success());

    // Negative control: symlink --out rejected fail-closed.
    #[cfg(unix)]
    {
        let target = dir.path().join("symlink_target.bin");
        fs::write(&target, b"keep").expect("write target");
        let sym_out = dir.path().join("out_link.bin");
        std::os::unix::fs::symlink(&target, &sym_out).expect("symlink --out");
        let res = run_ucm(&[
            "compile",
            "math.mix",
            "--store",
            store_s,
            "--out",
            sym_out.to_str().expect("utf8"),
        ]);
        assert!(!res.status.success(), "symlink --out must fail closed");
        assert_eq!(fs::read(&target).expect("read target"), b"keep");
    }
}

// ---------------------------------------------------------------------------
// Boundary #1b CLI E2E: Live Gate-17 `ProofAdmitted` promotion on `noble ucm prove`
// ---------------------------------------------------------------------------

const LIVE_PROVE_TARGET_ROOT: &str = "NobleUcmLiveProve.code_ok";
const LIVE_PROVE_CODE_DEF: &str = "NobleUcmLiveProveCode";
const LIVE_PROVE_SYMBOL_NAME: &str = "ucm_live_prove_fn";

const LIVE_PROVE_LEAN_BASE_SRC: &str = r#"
def ucmLiveSem (xs : List UInt8) : Prop := xs = xs
theorem ucmLiveSem_ok (xs : List UInt8) : ucmLiveSem xs := rfl
def ucmLiveAnchor : List UInt8 := [0x00, 0x01]
theorem ucmLiveAnchor_ok : ucmLiveSem ucmLiveAnchor := ucmLiveSem_ok ucmLiveAnchor
"#;

struct LiveGate17Fixture {
    base_ndjson: String,
    checkpoint: BaseEnvCheckpoint,
    meaning_pin: [u8; 32],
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

fn find_lean435_bin_dir_for_live_prove() -> PathBuf {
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
    panic!("Lean 4.35 (lean + leanexport) not found in NOBLE_LEAN_BIN_DIR or PATH");
}

fn live_gate17_expected_stmt() -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app(
        OptionBNoStdExprAst::Const("ucmLiveSem".to_string()),
        OptionBNoStdExprAst::Const(LIVE_PROVE_CODE_DEF.to_string()),
    )
}

fn live_gate17_encode_nld1(fix: &LiveGate17Fixture, code: &[u8]) -> Vec<u8> {
    let mut full = fix.base_ndjson.clone();
    let code_in = fix.next_in;
    let ns_in = fix.next_in + 1;
    let thm_in = fix.next_in + 2;
    full.push_str(&format!(
        "{{\"in\":{code_in},\"str\":{{\"pre\":0,\"str\":\"{LIVE_PROVE_CODE_DEF}\"}}}}\n"
    ));
    full.push_str(&format!(
        "{{\"in\":{ns_in},\"str\":{{\"pre\":0,\"str\":\"NobleUcmLiveProve\"}}}}\n"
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
    .expect("encode live Gate 17 NLD1")
}

fn live_gate17_fixture() -> &'static LiveGate17Fixture {
    static FIX: OnceLock<LiveGate17Fixture> = OnceLock::new();
    FIX.get_or_init(|| {
        let bin_dir = find_lean435_bin_dir_for_live_prove();
        let tmp_dir = TempDirGuard::create("live_gate17_lean");
        let lean_path = tmp_dir.path().join("UcmLiveProveBase.lean");
        let olean_path = tmp_dir.path().join("UcmLiveProveBase.olean");
        fs::write(&lean_path, LIVE_PROVE_LEAN_BASE_SRC).expect("write lean");
        let path_env = format!(
            "{}:{}",
            bin_dir.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        let compile = Command::new(bin_dir.join("lean"))
            .env("PATH", &path_env)
            .env("LEAN_PATH", tmp_dir.path())
            .arg("-R")
            .arg(tmp_dir.path())
            .arg("-o")
            .arg(&olean_path)
            .arg(&lean_path)
            .output()
            .expect("lean");
        assert!(compile.status.success(), "lean compile failed");
        let export = Command::new(bin_dir.join("leanexport"))
            .env("PATH", &path_env)
            .env("LEAN_PATH", tmp_dir.path())
            .args([
                "UcmLiveProveBase",
                "--",
                "ucmLiveAnchor_ok",
                "ucmLiveSem_ok",
            ])
            .output()
            .expect("leanexport");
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
                if names.get(&nm_id).map(String::as_str) == Some("ucmLiveAnchor") {
                    anchor_def = Some((
                        def["type"].as_u64().expect("ty") as u32,
                        def["value"].as_u64().expect("val") as u32,
                    ));
                }
            } else if let Some(thm) = v.get("thm") {
                let nm_id = thm["name"].as_u64().expect("name") as u32;
                if names.get(&nm_id).map(String::as_str) == Some("ucmLiveAnchor_ok") {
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
            .find(|(_, &nm)| names.get(&nm).map(String::as_str) == Some("ucmLiveSem"))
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
        let mut fix = LiveGate17Fixture {
            base_ndjson,
            checkpoint,
            meaning_pin: [0u8; 32],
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
        let spec_nld1 = live_gate17_encode_nld1(&fix, &[]);
        fix.meaning_pin = derive_delta_meaning_closure_blake3(
            &fix.checkpoint,
            &spec_nld1,
            &live_gate17_expected_stmt(),
            LIVE_PROVE_CODE_DEF,
            ByteListLayout::FlatU8,
            limits,
        )
        .expect("meaning pin");
        fix
    })
}

fn build_signed_live_gate17_npkg(
    fix: &LiveGate17Fixture,
    exec_code: &[u8],
    proof_code: &[u8],
    spec_id: &Blake3Hex32,
    abi_id: &Blake3Hex32,
    isa_profile: NpkgCoreIsaProfile,
    e_machine: u16,
    stack_bound_bytes: u32,
    signer: &TestLmsSigner,
) -> (Vec<u8>, Vec<u8>) {
    let text_off = 4096usize;
    let mut elf = vec![0u8; text_off + exec_code.len()];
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
    let clen = exec_code.len() as u64;
    elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    elf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    elf[text_off..text_off + exec_code.len()].copy_from_slice(exec_code);

    let contract_id = Blake3Hex32::of_bytes(b"contract:live_gate17_prove");
    let nld1 = live_gate17_encode_nld1(fix, proof_code);
    let sym = NpkgV3BuildSymbol {
        name: LIVE_PROVE_SYMBOL_NAME,
        exec_offset: 0,
        size_bytes: exec_code.len() as u32,
        stack_bound_bytes,
        isa_profile,
        spec_id: *spec_id.as_bytes(),
        target_root: LIVE_PROVE_TARGET_ROOT,
        nld1_bytes: &nld1,
    };
    let unsigned = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id: *contract_id.as_bytes(),
        abi_id: *abi_id.as_bytes(),
        metadata_bytes: b"live-gate17",
        exec_text_bytes: exec_code,
        payload_bytes: &elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build unsigned .npkg v3");

    let sig_msg = verify_npkg_v3_structural_bytes(&unsigned)
        .expect("structural view")
        .canonical_embedded_lms_signing_message_v3();
    let sig_hex = signer.sign_hex(0, &[0x7au8; 32], &sig_msg);
    let sig_bytes = decode_hex(&sig_hex).expect("decode sig bytes");

    let sym_signed = NpkgV3BuildSymbol {
        name: LIVE_PROVE_SYMBOL_NAME,
        exec_offset: 0,
        size_bytes: exec_code.len() as u32,
        stack_bound_bytes,
        isa_profile,
        spec_id: *spec_id.as_bytes(),
        target_root: LIVE_PROVE_TARGET_ROOT,
        nld1_bytes: &nld1,
    };
    let signed = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id: *contract_id.as_bytes(),
        abi_id: *abi_id.as_bytes(),
        metadata_bytes: b"live-gate17",
        exec_text_bytes: exec_code,
        payload_bytes: &elf,
        witness_bytes: &[],
        approval_bytes: &sig_bytes,
        symbols: &[sym_signed],
    })
    .expect("build signed .npkg v3");
    (signed, nld1)
}

#[test]
fn ucm_prove_live_gate17_admit_policy_promotes_to_proof_admitted_and_strict_resolve_succeeds() {
    let fix = live_gate17_fixture();
    let dir = TempDirGuard::create("ucm_prove_live_g17");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store");
    let nssa_path = dir.path().join("kernel.nssa");
    fs::write(&nssa_path, NSSA_PURE_MIX).expect("write kernel.nssa");

    let (isa_profile, e_machine) = (NpkgCoreIsaProfile::X86_64Baseline, 62u16);
    let isa_str = isa_profile.as_str();
    let spec_id = Blake3Hex32::of_bytes(b"spec:live_gate17_prove_e2e");
    let abi_id = Blake3Hex32::of_bytes(b"abi:live_gate17_prove_e2e");
    let spec_hex = spec_id.to_hex();

    // Non-dev LMS signer (ProductionRelease rejects DEV_CI_LMS_PUBKEY_BLAKE3!).
    let prod_signer = TestLmsSigner::from_seed([0x41; 16], [0x52; 32]);
    let other_signer = TestLmsSigner::from_seed([0x91; 16], [0x92; 32]);
    let dev_signer = TestLmsSigner::dev_ci_default();

    let honest_code = [0x31u8, 0xc0u8, 0xc3u8]; // xor eax, eax ; ret
    let swapped_code = [0x90u8, 0x90u8, 0xc3u8];
    let (signed_npkg, nld1_bytes) = build_signed_live_gate17_npkg(
        fix,
        &honest_code,
        &honest_code,
        &spec_id,
        &abi_id,
        isa_profile,
        e_machine,
        64,
        &prod_signer,
    );
    let expected_npkg_hex = Blake3Hex32::of_bytes(&signed_npkg).to_hex();

    let npkg_path = dir.path().join("signed.npkg");
    let nld1_path = dir.path().join("proof.nld1");
    let base_ndjson_path = dir.path().join("base.ndjson");
    let pk_bin_path = dir.path().join("prod_lms.pk.bin");
    let pk_hex_path = dir.path().join("prod_lms.pk.hex");
    let other_pk_path = dir.path().join("other_lms.pk.bin");
    let dev_pk_path = dir.path().join("dev_lms.pk.bin");
    let policy_path = dir.path().join("admit_policy.json");

    fs::write(&npkg_path, &signed_npkg).expect("write signed.npkg");
    fs::write(&nld1_path, &nld1_bytes).expect("write proof.nld1");
    fs::write(&base_ndjson_path, &fix.base_ndjson).expect("write base.ndjson");
    fs::write(
        &pk_bin_path,
        decode_hex(&prod_signer.public_key_hex()).expect("pk bytes"),
    )
    .expect("write prod pk bin");
    fs::write(&pk_hex_path, prod_signer.public_key_hex()).expect("write prod pk hex");
    fs::write(
        &other_pk_path,
        decode_hex(&other_signer.public_key_hex()).expect("other pk bytes"),
    )
    .expect("write other pk bin");
    fs::write(
        &dev_pk_path,
        decode_hex(&dev_signer.public_key_hex()).expect("dev pk bytes"),
    )
    .expect("write dev pk bin");

    let policy_json = serde_json::json!({
        "schema": "noble-npkg-v3-admission-policy/v1",
        "symbols": [{
            "isa": isa_str,
            "symbol": LIVE_PROVE_SYMBOL_NAME,
            "spec_id": spec_hex,
            "expected_statement": {
                "app": [
                    { "const": "ucmLiveSem" },
                    { "const": LIVE_PROVE_CODE_DEF }
                ]
            },
            "code_def": LIVE_PROVE_CODE_DEF,
            "code_layout": "flat_u8",
            "meaning_closure_blake3": encode_hex(&fix.meaning_pin)
        }]
    });
    fs::write(
        &policy_path,
        serde_json::to_string_pretty(&policy_json).expect("serialize policy"),
    )
    .expect("write policy.json");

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
    let orig_head = fs::read_to_string(&head_file).expect("orig head");
    let cache_root_file = store_dir.join(PROOF_CACHE_ROOT_FILENAME);
    let world_root_file = store_dir.join("world_root.hex");

    let assert_untouched = |label: &str| {
        assert_eq!(
            fs::read_to_string(&head_file).expect("read head"),
            orig_head,
            "{label}: branch head must remain untouched"
        );
        assert!(
            !cache_root_file.exists(),
            "{label}: cache root must remain untouched"
        );
        assert!(
            !world_root_file.exists(),
            "{label}: world root must remain untouched"
        );
    };

    let npkg_s = npkg_path.to_str().expect("utf8");
    let nld1_s = nld1_path.to_str().expect("utf8");
    let base_s = base_ndjson_path.to_str().expect("utf8");
    let pk_bin_s = pk_bin_path.to_str().expect("utf8");
    let pk_hex_s = pk_hex_path.to_str().expect("utf8");
    let other_pk_s = other_pk_path.to_str().expect("utf8");
    let dev_pk_s = dev_pk_path.to_str().expect("utf8");
    let policy_s = policy_path.to_str().expect("utf8");

    // --- Negative control 1: --admit-policy without --lms-pubkey -> E_NUCM_USAGE ---
    let miss_pk = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        isa_str,
        "--step-bound",
        "320",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--admit-policy",
        policy_s,
    ]);
    assert!(!miss_pk.status.success());
    assert!(String::from_utf8_lossy(&miss_pk.stderr).contains(E_NUCM_USAGE));
    assert_untouched("admit-policy without lms-pubkey");

    // --- Negative control 2: 1-bit tampered signed .npkg v3 -> fails closed ---
    let mut tampered = signed_npkg.clone();
    let idx = tampered.len() / 2;
    tampered[idx] ^= 0x01;
    let tampered_path = dir.path().join("tampered_signed.npkg");
    fs::write(&tampered_path, &tampered).expect("write tampered");
    let tamp_out = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        tampered_path.to_str().expect("utf8"),
        "--proof-nld1",
        nld1_s,
        "--isa",
        isa_str,
        "--step-bound",
        "320",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--admit-policy",
        policy_s,
        "--lms-pubkey",
        pk_bin_s,
        "--base-ndjson",
        base_s,
    ]);
    assert!(!tamp_out.status.success());
    assert_untouched("tampered .npkg v3");

    // --- Negative control 3: Wrong LMS pubkey -> fails closed ---
    let wrong_pk_out = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        isa_str,
        "--step-bound",
        "320",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--admit-policy",
        policy_s,
        "--lms-pubkey",
        other_pk_s,
        "--base-ndjson",
        base_s,
    ]);
    assert!(!wrong_pk_out.status.success());
    assert_untouched("wrong LMS pubkey");

    // --- Negative control 4: DEV_CI_LMS_PUBKEY_BLAKE3 -> E_RELEASE_DEV_KEY_FORBIDDEN ---
    let (dev_npkg, dev_nld1) = build_signed_live_gate17_npkg(
        fix,
        &honest_code,
        &honest_code,
        &spec_id,
        &abi_id,
        isa_profile,
        e_machine,
        64,
        &dev_signer,
    );
    let dev_npkg_path = dir.path().join("dev_signed.npkg");
    let dev_nld1_path = dir.path().join("dev_proof.nld1");
    fs::write(&dev_npkg_path, &dev_npkg).expect("write dev npkg");
    fs::write(&dev_nld1_path, &dev_nld1).expect("write dev nld1");
    let dev_out = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        dev_npkg_path.to_str().expect("utf8"),
        "--proof-nld1",
        dev_nld1_path.to_str().expect("utf8"),
        "--isa",
        isa_str,
        "--step-bound",
        "320",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--admit-policy",
        policy_s,
        "--lms-pubkey",
        dev_pk_s,
        "--base-ndjson",
        base_s,
    ]);
    assert!(!dev_out.status.success());
    let dev_err = String::from_utf8_lossy(&dev_out.stderr);
    assert!(
        dev_err.contains(E_RELEASE_DEV_KEY_FORBIDDEN),
        "expected {E_RELEASE_DEV_KEY_FORBIDDEN}, stderr={dev_err}"
    );
    assert_untouched("dev CI LMS key");

    // --- Negative control 5: Code-binding mismatch -> E_NPKG_V3_CODE_BINDING_MISMATCH ---
    let (swapped_npkg, swapped_nld1) = build_signed_live_gate17_npkg(
        fix,
        &swapped_code,
        &honest_code,
        &spec_id,
        &abi_id,
        isa_profile,
        e_machine,
        64,
        &prod_signer,
    );
    let swapped_npkg_path = dir.path().join("swapped.npkg");
    let swapped_nld1_path = dir.path().join("swapped.nld1");
    fs::write(&swapped_npkg_path, &swapped_npkg).expect("write swapped npkg");
    fs::write(&swapped_nld1_path, &swapped_nld1).expect("write swapped nld1");
    let swap_out = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        swapped_npkg_path.to_str().expect("utf8"),
        "--proof-nld1",
        swapped_nld1_path.to_str().expect("utf8"),
        "--isa",
        isa_str,
        "--step-bound",
        "320",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--admit-policy",
        policy_s,
        "--lms-pubkey",
        pk_bin_s,
        "--base-ndjson",
        base_s,
    ]);
    assert!(!swap_out.status.success());
    let swap_err = String::from_utf8_lossy(&swap_out.stderr);
    assert!(
        swap_err.contains(E_NPKG_V3_CODE_BINDING_MISMATCH),
        "expected {E_NPKG_V3_CODE_BINDING_MISMATCH}, stderr={swap_err}"
    );
    assert_untouched("code binding mismatch");

    // --- Negative control 6: Wrong meaning closure pin in policy.json ---
    let mut bad_pin = fix.meaning_pin;
    bad_pin[0] ^= 0xff;
    let bad_policy_json = serde_json::json!({
        "schema": "noble-npkg-v3-admission-policy/v1",
        "symbols": [{
            "isa": isa_str,
            "symbol": LIVE_PROVE_SYMBOL_NAME,
            "spec_id": spec_hex,
            "expected_statement": {
                "app": [
                    { "const": "ucmLiveSem" },
                    { "const": LIVE_PROVE_CODE_DEF }
                ]
            },
            "code_def": LIVE_PROVE_CODE_DEF,
            "code_layout": "flat_u8",
            "meaning_closure_blake3": encode_hex(&bad_pin)
        }]
    });
    let bad_policy_path = dir.path().join("bad_policy.json");
    fs::write(
        &bad_policy_path,
        serde_json::to_string_pretty(&bad_policy_json).expect("serialize bad policy"),
    )
    .expect("write bad policy");
    let bad_pin_out = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        isa_str,
        "--step-bound",
        "320",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--admit-policy",
        bad_policy_path.to_str().expect("utf8"),
        "--lms-pubkey",
        pk_bin_s,
        "--base-ndjson",
        base_s,
    ]);
    assert!(!bad_pin_out.status.success());
    let bad_pin_err = String::from_utf8_lossy(&bad_pin_out.stderr);
    assert!(
        bad_pin_err.contains(E_NPKG_V3_MEANING_CLOSURE_MISMATCH),
        "expected {E_NPKG_V3_MEANING_CLOSURE_MISMATCH}, stderr={bad_pin_err}"
    );
    assert_untouched("wrong meaning closure pin");

    // --- Negative control 7: Duplicate (isa, symbol) in --admit-policy ---
    let dup_sym_entry = serde_json::json!({
        "isa": isa_str,
        "symbol": LIVE_PROVE_SYMBOL_NAME,
        "spec_id": spec_hex,
        "expected_statement": {
            "app": [
                { "const": "ucmLiveSem" },
                { "const": LIVE_PROVE_CODE_DEF }
            ]
        },
        "code_def": LIVE_PROVE_CODE_DEF,
        "code_layout": "flat_u8",
        "meaning_closure_blake3": encode_hex(&fix.meaning_pin)
    });
    let dup_policy_json = serde_json::json!({
        "schema": "noble-npkg-v3-admission-policy/v1",
        "symbols": [dup_sym_entry.clone(), dup_sym_entry]
    });
    let dup_policy_path = dir.path().join("dup_policy.json");
    fs::write(
        &dup_policy_path,
        serde_json::to_string_pretty(&dup_policy_json).expect("serialize dup policy"),
    )
    .expect("write dup policy");
    let dup_out = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        isa_str,
        "--step-bound",
        "320",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--admit-policy",
        dup_policy_path.to_str().expect("utf8"),
        "--lms-pubkey",
        pk_bin_s,
        "--base-ndjson",
        base_s,
    ]);
    assert!(!dup_out.status.success());
    let dup_err = String::from_utf8_lossy(&dup_out.stderr);
    assert!(
        dup_err.contains(E_NUCM_PROVE_POLICY_INVALID),
        "expected {E_NUCM_PROVE_POLICY_INVALID} for duplicate (isa, symbol), stderr={dup_err}"
    );
    assert_untouched("duplicate (isa, symbol) in policy");

    // --- Negative control 8: Missing per-symbol `spec_id` in --admit-policy ---
    let no_spec_policy_json = serde_json::json!({
        "schema": "noble-npkg-v3-admission-policy/v1",
        "symbols": [{
            "isa": isa_str,
            "symbol": LIVE_PROVE_SYMBOL_NAME,
            "expected_statement": {
                "app": [
                    { "const": "ucmLiveSem" },
                    { "const": LIVE_PROVE_CODE_DEF }
                ]
            },
            "code_def": LIVE_PROVE_CODE_DEF,
            "code_layout": "flat_u8",
            "meaning_closure_blake3": encode_hex(&fix.meaning_pin)
        }]
    });
    let no_spec_policy_path = dir.path().join("no_spec_policy.json");
    fs::write(
        &no_spec_policy_path,
        serde_json::to_string_pretty(&no_spec_policy_json).expect("serialize no-spec policy"),
    )
    .expect("write no-spec policy");
    let no_spec_out = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        isa_str,
        "--step-bound",
        "320",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--admit-policy",
        no_spec_policy_path.to_str().expect("utf8"),
        "--lms-pubkey",
        pk_bin_s,
        "--base-ndjson",
        base_s,
    ]);
    assert!(!no_spec_out.status.success());
    let no_spec_err = String::from_utf8_lossy(&no_spec_out.stderr);
    assert!(
        no_spec_err.contains(E_NUCM_PROVE_POLICY_INVALID),
        "expected {E_NUCM_PROVE_POLICY_INVALID} for missing spec_id, stderr={no_spec_err}"
    );
    assert_untouched("missing spec_id in policy");

    // --- Negative control 9: --step-bound < certified_bound.steps_const ---
    let bounded_policy_json = serde_json::json!({
        "schema": "noble-npkg-v3-admission-policy/v1",
        "certified_bound": {
            "execution_model": "x86_64_store_world",
            "theorem_ref": "NobleUcmLiveProve.step_bound",
            "exec_fn": "ExecStoreWorld",
            "peak_stack_fn": "peakStack",
            "steps_const": 400
        },
        "symbols": [{
            "isa": isa_str,
            "symbol": LIVE_PROVE_SYMBOL_NAME,
            "spec_id": spec_hex,
            "expected_statement": {
                "app": [
                    { "const": "ucmLiveSem" },
                    { "const": LIVE_PROVE_CODE_DEF }
                ]
            },
            "code_def": LIVE_PROVE_CODE_DEF,
            "code_layout": "flat_u8",
            "meaning_closure_blake3": encode_hex(&fix.meaning_pin)
        }]
    });
    let bounded_policy_path = dir.path().join("bounded_policy.json");
    fs::write(
        &bounded_policy_path,
        serde_json::to_string_pretty(&bounded_policy_json).expect("serialize bounded policy"),
    )
    .expect("write bounded policy");
    let under_bound_out = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        isa_str,
        "--step-bound",
        "320",
        "--stack-bytes",
        "64",
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--admit-policy",
        bounded_policy_path.to_str().expect("utf8"),
        "--lms-pubkey",
        pk_bin_s,
        "--base-ndjson",
        base_s,
    ]);
    assert!(!under_bound_out.status.success());
    let under_bound_err = String::from_utf8_lossy(&under_bound_out.stderr);
    assert!(
        under_bound_err.contains(E_NUCM_PROVE_POLICY_INVALID),
        "expected {E_NUCM_PROVE_POLICY_INVALID} for undercut --step-bound, stderr={under_bound_err}"
    );
    assert_untouched("undercut certified_bound.steps_const");

    // --- Positive path: Live Gate 17 admission promotes to `proof_admitted`! ---
    let expected_proof_table_hex = Blake3Hex32::from_bytes(
        *verify_npkg_v3_structural_bytes(&signed_npkg)
            .expect("parse signed npkg")
            .proof_table_blake3(),
    )
    .to_hex();
    let proved = run_ucm_json_ok(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        isa_str,
        "--step-bound",
        "320",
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
        "--admit-policy",
        policy_s,
        "--lms-pubkey",
        pk_bin_s,
        "--base-ndjson",
        base_s,
        "--json",
    ]);
    assert_eq!(proved["schema"], UCM_PROVE_SCHEMA_V1);
    assert_eq!(proved["ok"], true);
    assert_eq!(proved["pareto_admission_tier"], "proof_admitted");
    assert_eq!(proved["pareto_admitted_to_frontier"], true);
    assert_eq!(proved["auth_mode"], "lms_production_release");
    assert_eq!(proved["live_nostd_kernel_replayed"], true);
    assert_eq!(proved["replayed_symbol_count"], 1);
    assert_eq!(proved["execution_admitted"], false);
    assert_eq!(proved["npkg_v3_blob"], expected_npkg_hex);
    assert_eq!(proved["proof_table_blob"], expected_proof_table_hex);
    assert_eq!(proved["admission_note"], UCM_PROVE_LIVE_ADMISSION_NOTE);
    assert!(
        proved["admission_note"]
            .as_str()
            .expect("admission_note str")
            .contains("caller-supplied metadata"),
        "admission_note must honestly disclose caller-supplied NPC1/Pareto metadata"
    );

    // STRICT `noble ucm resolve` (WITHOUT `--allow-unadmitted-diagnostic`) MUST SUCCEED!
    let strict_resolve = run_ucm_json_ok(&[
        "resolve",
        "math.kernel",
        "--store",
        store_s,
        "--isa",
        isa_str,
        "--json",
    ]);
    assert_eq!(strict_resolve["schema"], UCM_RESOLVE_SCHEMA_V1);
    assert_eq!(strict_resolve["ok"], true);
    assert_eq!(strict_resolve["proof_admitted"], true);
    assert_eq!(strict_resolve["admission_tier"], "proof_admitted");
    assert_eq!(strict_resolve["execution_admitted"], false);
    assert_eq!(
        strict_resolve["candidate"]["npkg_blob_blake3"],
        expected_npkg_hex
    );

    // Hex-encoded LMS pubkey file is also accepted identically (idempotent re-prove).
    let proved_hex = run_ucm_json_ok(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        isa_str,
        "--step-bound",
        "320",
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
        "--admit-policy",
        policy_s,
        "--lms-pubkey",
        pk_hex_s,
        "--base-ndjson",
        base_s,
        "--json",
    ]);
    assert_eq!(proved_hex["pareto_admission_tier"], "proof_admitted");
    assert_eq!(proved_hex["auth_mode"], "lms_production_release");
    assert_eq!(proved_hex["live_nostd_kernel_replayed"], true);
    assert_eq!(proved_hex["execution_admitted"], false);

    // Keyless BLAKE3 pin admission (`--keyless-exec-blake3` + `--keyless-artifact-blake3`):
    // 1. Mutual exclusion with `--lms-pubkey` fails closed with E_NUCM_USAGE.
    let exec_pin_hex = Blake3Hex32::of_bytes(&honest_code).to_hex();
    let artifact_pin_hex = encode_hex(
        verify_npkg_v3_structural_bytes(&signed_npkg)
            .expect("structural view")
            .artifact_blake3(),
    );
    let both_auth = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        isa_str,
        "--step-bound",
        "320",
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
        "--admit-policy",
        policy_s,
        "--lms-pubkey",
        pk_bin_s,
        "--keyless-exec-blake3",
        &exec_pin_hex,
        "--keyless-artifact-blake3",
        &artifact_pin_hex,
        "--base-ndjson",
        base_s,
    ]);
    assert!(!both_auth.status.success());
    assert!(String::from_utf8_lossy(&both_auth.stderr).contains(E_NUCM_USAGE));

    // 2. Wrong `--keyless-artifact-blake3` fails closed (zero LMS key ceremony, strict pin check).
    let wrong_pin_hex = "ab".repeat(32);
    let wrong_pin = run_ucm(&[
        "prove",
        "math.kernel",
        "--store",
        store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        isa_str,
        "--step-bound",
        "320",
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
        "--admit-policy",
        policy_s,
        "--keyless-exec-blake3",
        &exec_pin_hex,
        "--keyless-artifact-blake3",
        &wrong_pin_hex,
        "--base-ndjson",
        base_s,
    ]);
    assert!(
        !wrong_pin.status.success(),
        "wrong --keyless-artifact-blake3 must fail closed"
    );

    // 3. Exact `--keyless-exec-blake3` + `--keyless-artifact-blake3` promotes cleanly to
    //    `proof_admitted` into a fresh store WITHOUT any `--lms-pubkey` file!
    let keyless_store = dir.path().join("keyless_store");
    let keyless_store_s = keyless_store.to_str().expect("utf8");
    let _ = run_ucm_json_ok(&["init", "--store", keyless_store_s, "--json"]);
    let _ = run_ucm_json_ok(&[
        "add",
        nssa_path.to_str().expect("utf8"),
        "--as",
        "math.kernel",
        "--store",
        keyless_store_s,
        "--spec-id",
        &spec_hex,
        "--json",
    ]);
    let proved_keyless = run_ucm_json_ok(&[
        "prove",
        "math.kernel",
        "--store",
        keyless_store_s,
        "--npkg",
        npkg_s,
        "--proof-nld1",
        nld1_s,
        "--isa",
        isa_str,
        "--step-bound",
        "320",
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
        "--admit-policy",
        policy_s,
        "--keyless-exec-blake3",
        &exec_pin_hex,
        "--keyless-artifact-blake3",
        &artifact_pin_hex,
        "--base-ndjson",
        base_s,
        "--json",
    ]);
    assert_eq!(proved_keyless["ok"], true);
    assert_eq!(proved_keyless["pareto_admission_tier"], "proof_admitted");
    assert_eq!(proved_keyless["auth_mode"], "keyless_blake3_pins");
    assert_eq!(proved_keyless["live_nostd_kernel_replayed"], true);
    assert_eq!(proved_keyless["replayed_symbol_count"], 1);
    assert_eq!(proved_keyless["execution_admitted"], false);
    assert_eq!(
        proved_keyless["admission_note"],
        UCM_PROVE_KEYLESS_ADMISSION_NOTE
    );
    let keyless_note = proved_keyless["admission_note"]
        .as_str()
        .expect("keyless admission_note str");
    assert!(
        keyless_note.contains("caller-supplied metadata"),
        "keyless admission_note must disclose caller-supplied metadata: {keyless_note}"
    );
    assert!(
        !keyless_note.contains("LMS"),
        "keyless admission_note must never claim LMS signature verification: {keyless_note}"
    );

    let strict_keyless_resolve = run_ucm_json_ok(&[
        "resolve",
        "math.kernel",
        "--store",
        keyless_store_s,
        "--isa",
        isa_str,
        "--json",
    ]);
    assert_eq!(strict_keyless_resolve["ok"], true);
    assert_eq!(strict_keyless_resolve["proof_admitted"], true);
    assert_eq!(strict_keyless_resolve["admission_tier"], "proof_admitted");
}
