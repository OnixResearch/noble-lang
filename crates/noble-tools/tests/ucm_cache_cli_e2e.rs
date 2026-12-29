#![forbid(unsafe_code)]
//! End-to-end CLI tests for `noble ucm cache-put`, `noble ucm cache-get`, and
//! `noble ucm cache-stats`.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_store_core::core::Blake3Hex32;
use noble_store_core::local_disk::ShardedDiskBlobStore;
use noble_store_core::storage_port::SlotStoragePort;
use noble_tools::ucm_cache_cli::{
    PROOF_CACHE_ROOT_FILENAME, UCM_CACHE_GET_SCHEMA_V1, UCM_CACHE_PUT_SCHEMA_V1,
    UCM_CACHE_STATS_SCHEMA_V1,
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

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(1);

fn noble_bin() -> &'static str {
    env!("CARGO_BIN_EXE_noble")
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-ucm-cache-cli-e2e-{label}-{}-{id}",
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
    serde_json::from_slice(&out.stdout).expect("parse ucm cache JSON stdout")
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

fn build_valid_structural_npkg_v3(tag: &str) -> (Vec<u8>, Vec<u8>) {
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
    let target_root = format!("Noble.Cli.{tag}");
    let nld1 = build_minimal_nld1_delta(&target_root);
    let sym = NpkgV3BuildSymbol {
        name: "noble_cli_fn",
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id: spec,
        target_root: &target_root,
        nld1_bytes: &nld1,
    };
    let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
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
    .expect("build structural .npkg v3");
    (npkg, nld1)
}

#[test]
fn ucm_cache_cli_put_get_stats_all_three_kinds() {
    let dir = TempDirGuard::create("all_kinds");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store path");

    // Seed valid .npkg v3 and NLD1 delta blobs into <store>/blobs
    let mut disk_blobs =
        ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("open sharded blobs");
    let (npkg_bytes, nld1_bytes) = build_valid_structural_npkg_v3("cli_proof");
    let npkg_hex = Blake3Hex32::of_bytes(&npkg_bytes).to_hex();
    let nld1_hex = Blake3Hex32::of_bytes(&nld1_bytes).to_hex();
    disk_blobs
        .put_blob_verified(&Blake3Hex32::of_bytes(&npkg_bytes), &npkg_bytes)
        .expect("put npkg blob");
    disk_blobs
        .put_blob_verified(&Blake3Hex32::of_bytes(&nld1_bytes), &nld1_bytes)
        .expect("put nld1 blob");

    let dag_hex = Blake3Hex32::of_bytes(b"dag:cli_proof").to_hex();
    let spec_hex = Blake3Hex32::of_bytes(b"spec:cli_proof").to_hex();
    let abi_hex = Blake3Hex32::of_bytes(b"abi:cli_proof").to_hex();
    let sem_hex = Blake3Hex32::of_bytes(b"sem:cli").to_hex();
    let in_hex = Blake3Hex32::of_bytes(b"in:cli").to_hex();
    let out_hex = Blake3Hex32::of_bytes(b"out:cli").to_hex();

    // 1. cache-put proof (CLI normalizes alias `x86_64_baseline` -> `x86_64-baseline`)
    let put_proof = run_ucm_json_ok(&[
        "cache-put",
        "--store",
        store_s,
        "--kind",
        "proof",
        "--dag-root",
        &dag_hex,
        "--spec-id",
        &spec_hex,
        "--abi-id",
        &abi_hex,
        "--checker-id",
        "noble-pcc/4.35",
        "--isa",
        "x86_64_baseline",
        "--npkg-blob",
        &npkg_hex,
        "--proof-blob",
        &nld1_hex,
        "--semantics-blake3",
        &sem_hex,
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--step-bound",
        "370",
        "--stack-bytes",
        "128",
        "--json",
    ]);
    assert_eq!(put_proof["schema"], UCM_CACHE_PUT_SCHEMA_V1);
    assert_eq!(put_proof["kind"], "proof");
    assert_eq!(put_proof["key"]["isa_tag"], "x86_64-baseline");
    assert_eq!(put_proof["execution_admitted"], false);
    assert!(store_dir.join(PROOF_CACHE_ROOT_FILENAME).is_file());

    // 2. cache-put fuzz (explicit --guard-page-prot-none and --mismatches required;
    //    CLI normalizes alias `x86_64_avx512` -> `x86_64-avx512vl`)
    let put_fuzz = run_ucm_json_ok(&[
        "cache-put",
        "--store",
        store_s,
        "--kind",
        "fuzz",
        "--dag-root",
        &dag_hex,
        "--spec-id",
        &spec_hex,
        "--abi-id",
        &abi_hex,
        "--checker-id",
        "zen5-prot-none-fuzzer/v1",
        "--isa",
        "x86_64_avx512",
        "--calls",
        "5000",
        "--guard-page-prot-none",
        "true",
        "--poison-pattern",
        "0xdeadbeefcafebabe",
        "--mismatches",
        "0",
        "--json",
    ]);
    assert_eq!(put_fuzz["schema"], UCM_CACHE_PUT_SCHEMA_V1);
    assert_eq!(put_fuzz["kind"], "fuzz");
    assert_eq!(put_fuzz["key"]["isa_tag"], "x86_64-avx512vl");
    assert_eq!(put_fuzz["execution_admitted"], false);

    // 3. cache-put test
    let put_test = run_ucm_json_ok(&[
        "cache-put",
        "--store",
        store_s,
        "--kind",
        "test",
        "--dag-root",
        &dag_hex,
        "--spec-id",
        &spec_hex,
        "--abi-id",
        &abi_hex,
        "--checker-id",
        "nssa-eval/v1",
        "--isa",
        "x86_64_baseline",
        "--input-digest",
        &in_hex,
        "--output-digest",
        &out_hex,
        "--passed",
        "true",
        "--step-count",
        "19",
        "--json",
    ]);
    assert_eq!(put_test["schema"], UCM_CACHE_PUT_SCHEMA_V1);
    assert_eq!(put_test["kind"], "test");
    assert_eq!(put_test["execution_admitted"], false);

    // 4. cache-get hit for all 3 kinds
    let get_proof = run_ucm_json_ok(&[
        "cache-get",
        "--store",
        store_s,
        "--kind",
        "proof",
        "--dag-root",
        &dag_hex,
        "--spec-id",
        &spec_hex,
        "--abi-id",
        &abi_hex,
        "--checker-id",
        "noble-pcc/4.35",
        "--isa",
        "x86_64_baseline",
        "--json",
    ]);
    assert_eq!(get_proof["schema"], UCM_CACHE_GET_SCHEMA_V1);
    assert_eq!(get_proof["found"], true);
    assert_eq!(get_proof["entry"]["payload"]["nanoda_stack_bytes"], 8_388_608);
    assert_eq!(get_proof["execution_admitted"], false);

    let get_fuzz = run_ucm_json_ok(&[
        "cache-get",
        "--store",
        store_s,
        "--kind",
        "fuzz",
        "--dag-root",
        &dag_hex,
        "--spec-id",
        &spec_hex,
        "--abi-id",
        &abi_hex,
        "--checker-id",
        "zen5-prot-none-fuzzer/v1",
        "--isa",
        "x86_64_avx512",
        "--json",
    ]);
    assert_eq!(get_fuzz["found"], true);
    assert_eq!(get_fuzz["entry"]["payload"]["calls_executed"], 5000);
    assert_eq!(get_fuzz["execution_admitted"], false);

    let get_test = run_ucm_json_ok(&[
        "cache-get",
        "--store",
        store_s,
        "--kind",
        "test",
        "--dag-root",
        &dag_hex,
        "--spec-id",
        &spec_hex,
        "--abi-id",
        &abi_hex,
        "--checker-id",
        "nssa-eval/v1",
        "--isa",
        "x86_64_baseline",
        "--json",
    ]);
    assert_eq!(get_test["found"], true);
    assert_eq!(get_test["entry"]["payload"]["passed"], true);
    assert_eq!(get_test["entry"]["payload"]["step_count"], 19);
    assert_eq!(get_test["execution_admitted"], false);

    // 5. cache-get miss
    let miss_dag = Blake3Hex32::of_bytes(b"dag:missing").to_hex();
    let get_miss = run_ucm_json_ok(&[
        "cache-get",
        "--store",
        store_s,
        "--kind",
        "test",
        "--dag-root",
        &miss_dag,
        "--spec-id",
        &spec_hex,
        "--abi-id",
        &abi_hex,
        "--checker-id",
        "nssa-eval/v1",
        "--isa",
        "x86_64_baseline",
        "--json",
    ]);
    assert_eq!(get_miss["found"], false);
    assert_eq!(get_miss["execution_admitted"], false);

    // 6. cache-stats
    let stats = run_ucm_json_ok(&["cache-stats", "--store", store_s, "--json"]);
    assert_eq!(stats["schema"], UCM_CACHE_STATS_SCHEMA_V1);
    assert_eq!(stats["total_entries"], 3);
    assert_eq!(stats["option_b_proofs"], 1);
    assert_eq!(stats["silicon_fuzz"], 1);
    assert_eq!(stats["pure_tests"], 1);
    assert!(stats["hamt_blobs"].as_u64().unwrap_or(0) >= 4);
    assert_eq!(stats["execution_admitted"], false);
}

#[test]
fn ucm_cache_cli_rejects_bad_nanoda_stack_and_nonexistent_store_without_mkdir() {
    let dir = TempDirGuard::create("neg");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store path");

    let mut disk_blobs =
        ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("open sharded blobs");
    let (npkg_bytes, nld1_bytes) = build_valid_structural_npkg_v3("cli_neg");
    let npkg_hex = Blake3Hex32::of_bytes(&npkg_bytes).to_hex();
    let nld1_hex = Blake3Hex32::of_bytes(&nld1_bytes).to_hex();
    disk_blobs
        .put_blob_verified(&Blake3Hex32::of_bytes(&npkg_bytes), &npkg_bytes)
        .expect("put npkg");
    disk_blobs
        .put_blob_verified(&Blake3Hex32::of_bytes(&nld1_bytes), &nld1_bytes)
        .expect("put nld1");

    let dag_hex = Blake3Hex32::of_bytes(b"dag:cli_neg").to_hex();
    let spec_hex = Blake3Hex32::of_bytes(b"spec:cli_neg").to_hex();
    let abi_hex = Blake3Hex32::of_bytes(b"abi:cli_neg").to_hex();
    let sem_hex = Blake3Hex32::of_bytes(b"sem:neg").to_hex();

    // Non-8MiB nanoda stack must fail closed with E_NPC1_INVALID_NANODA_STACK
    let bad_stack = run_ucm(&[
        "cache-put",
        "--store",
        store_s,
        "--kind",
        "proof",
        "--dag-root",
        &dag_hex,
        "--spec-id",
        &spec_hex,
        "--abi-id",
        &abi_hex,
        "--checker-id",
        "noble-pcc/4.35",
        "--isa",
        "x86_64-baseline",
        "--npkg-blob",
        &npkg_hex,
        "--proof-blob",
        &nld1_hex,
        "--semantics-blake3",
        &sem_hex,
        "--nanoda-stack",
        "268435456",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--step-bound",
        "100",
        "--stack-bytes",
        "64",
    ]);
    assert!(!bad_stack.status.success());
    let stderr = String::from_utf8_lossy(&bad_stack.stderr);
    assert!(
        stderr.contains("E_NPC1_INVALID_NANODA_STACK"),
        "expected E_NPC1_INVALID_NANODA_STACK, got stderr={stderr}"
    );
    assert!(!store_dir.join(PROOF_CACHE_ROOT_FILENAME).exists());

    // P2-3: omitting --con-ron-verified / --leanchecker-verified / --nanoda-stack fails closed
    let missing_kernel_flags = run_ucm(&[
        "cache-put",
        "--store",
        store_s,
        "--kind",
        "proof",
        "--dag-root",
        &dag_hex,
        "--spec-id",
        &spec_hex,
        "--abi-id",
        &abi_hex,
        "--checker-id",
        "noble-pcc/4.35",
        "--isa",
        "x86_64-baseline",
        "--npkg-blob",
        &npkg_hex,
        "--proof-blob",
        &nld1_hex,
        "--semantics-blake3",
        &sem_hex,
        "--step-bound",
        "100",
        "--stack-bytes",
        "64",
    ]);
    assert!(!missing_kernel_flags.status.success());
    let missing_fuzz_flags = run_ucm(&[
        "cache-put",
        "--store",
        store_s,
        "--kind",
        "fuzz",
        "--dag-root",
        &dag_hex,
        "--spec-id",
        &spec_hex,
        "--abi-id",
        &abi_hex,
        "--checker-id",
        "zen5-prot-none-fuzzer/v1",
        "--isa",
        "x86_64-baseline",
        "--calls",
        "5000",
        "--poison-pattern",
        "0xaa55",
    ]);
    assert!(!missing_fuzz_flags.status.success());

    // P1-1: mismatched spec_id on cache-put proof fails closed with E_NPC1_INVALID_NPKG
    let wrong_spec = Blake3Hex32::of_bytes(b"spec:wrong_cli").to_hex();
    let bad_spec_put = run_ucm(&[
        "cache-put",
        "--store",
        store_s,
        "--kind",
        "proof",
        "--dag-root",
        &dag_hex,
        "--spec-id",
        &wrong_spec,
        "--abi-id",
        &abi_hex,
        "--checker-id",
        "noble-pcc/4.35",
        "--isa",
        "x86_64-baseline",
        "--npkg-blob",
        &npkg_hex,
        "--proof-blob",
        &nld1_hex,
        "--semantics-blake3",
        &sem_hex,
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--step-bound",
        "100",
        "--stack-bytes",
        "64",
    ]);
    assert!(!bad_spec_put.status.success());
    assert!(
        String::from_utf8_lossy(&bad_spec_put.stderr).contains("E_NPC1_INVALID_NPKG"),
        "expected E_NPC1_INVALID_NPKG on mismatched spec_id"
    );

    // Nonexistent --store on cache-get, cache-stats, AND cache-put --kind proof (P3-2)
    // must fail closed AND never mkdir!
    let typo_store = dir.path().join("does-not-exist-typo-store");
    let typo_s = typo_store.to_str().expect("utf8 typo path");

    let put_proof_typo = run_ucm(&[
        "cache-put",
        "--store",
        typo_s,
        "--kind",
        "proof",
        "--dag-root",
        &dag_hex,
        "--spec-id",
        &spec_hex,
        "--abi-id",
        &abi_hex,
        "--checker-id",
        "noble-pcc/4.35",
        "--isa",
        "x86_64-baseline",
        "--npkg-blob",
        &npkg_hex,
        "--proof-blob",
        &nld1_hex,
        "--semantics-blake3",
        &sem_hex,
        "--nanoda-stack",
        "8388608",
        "--con-ron-verified",
        "true",
        "--leanchecker-verified",
        "true",
        "--step-bound",
        "100",
        "--stack-bytes",
        "64",
    ]);
    assert!(!put_proof_typo.status.success());
    assert!(
        !typo_store.exists(),
        "cache-put --kind proof must never mkdir a nonexistent --store directory"
    );

    let get_typo = run_ucm(&[
        "cache-get",
        "--store",
        typo_s,
        "--kind",
        "test",
        "--dag-root",
        &dag_hex,
        "--spec-id",
        &spec_hex,
        "--abi-id",
        &abi_hex,
        "--checker-id",
        "nssa-eval/v1",
        "--isa",
        "x86_64_baseline",
    ]);
    assert!(!get_typo.status.success());
    assert!(
        !typo_store.exists(),
        "cache-get must never mkdir a nonexistent --store directory"
    );

    let stats_typo = run_ucm(&["cache-stats", "--store", typo_s]);
    assert!(!stats_typo.status.success());
    assert!(
        !typo_store.exists(),
        "cache-stats must never mkdir a nonexistent --store directory"
    );
}
