#![forbid(unsafe_code)]
//! End-to-end integration tests for Noble v1.4.0 Track V14-EXT6-EVOLVE:
//! 1. Compiled-in `NobleCanonicalIsaBase` compact 5-module base closure pin check
//!    (`verify_canonical_isa_base_source_pin`) passing on the live repo and failing closed
//!    with `E_CANONICAL_ISA_BASE_PIN_MISMATCH` on any 1-byte tamper or missing module.
//! 2. Live `noble ucm prove --auto --bytearray-ref`:
//!    - promotes a real decoded `Ext6` bounded linear loop kernel to genuine `ProofAdmitted`
//!      via Gate-17 `verify_npkg_v3_embed_admitted` with exact finite Lean-proved `step_bound`;
//!    - shatters the 8 KiB `ChunkedListU8` cap on a `> 8 KiB` kernel via native single-payload
//!      `ByteListLayout::Blake3ByteArrayRef` directly inside Gate-17 `verify_npkg_v3_embed_admitted`
//!      (exact `148` CIC steps, zero dual-payload `ChunkedListU8`) to honest `IntegrityAdmitted`,
//!      while refusing `--require-proof-admitted`.
//! 3. Live `noble evolve --synthesize --prove-admitted`:
//!    - promotes an `Ext5`/`Ext6`-supported straight-line/loop kernel to genuine `ProofAdmitted`
//!      (finite Lean-proved `step_bound < u64::MAX`, live Zen 5 `PROT_NONE` silicon benchmark,
//!      O(1) `148`-step `ByteArrayRef`);
//!    - keeps an unsupported kernel at `IntegrityAdmitted` (`step_bound == u64::MAX`) and proves
//!      lower-tier `IntegrityAdmitted` candidates NEVER evict a `ProofAdmitted` incumbent.

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_store_core::core::Blake3Hex32;
use noble_store_core::local_disk::{AtomicWorldRootRef, ShardedDiskBlobStore};
use noble_store_core::merkle_world::{load_pareto_frontier, load_world_root, ParetoAdmissionTier};
use noble_tools::evolve_cli::SYNTHESIS_FOUNDRY_RECEIPT_SCHEMA_V1;
use noble_tools::native_refine_cli::{
    verify_canonical_isa_base_source_pin, CANONICAL_ISA_BASE_CLOSURE_PINS,
    CANONICAL_ISA_BASE_PIN_REPORT_SCHEMA, E_CANONICAL_ISA_BASE_PIN_MISMATCH,
    NOBLE_LEAN_OLEAN_DIR_ENV, PINNED_CANONICAL_ISA_BASE_SOURCE_BLAKE3,
};
use noble_tools::ucm_prove_test_cli::{
    DEFAULT_UCM_PROVE_AUTO_CHECKER_ID, DEFAULT_UCM_PROVE_BEHAVIORAL_EXT6_CHECKER_ID,
    E_NUCM_AUTO_CODE_TOO_LARGE, E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED, UCM_PROVE_SCHEMA_V1,
};
use serde_json::Value;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(prefix: &str) -> Self {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-v14-bref-e2e-{prefix}-{}-{id}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).expect("create temp test dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        self.0.as_path()
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn noble_bin() -> &'static str {
    env!("CARGO_BIN_EXE_noble")
}

fn repo_proofs_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../verification/gpu-lower/proofs")
        .canonicalize()
        .expect("canonicalize verification/gpu-lower/proofs")
}

fn resolve_test_ext6_olean_dir() -> PathBuf {
    std::env::var_os("NOBLE_EXT6_TEST_OLEAN_DIR")
        .or_else(|| std::env::var_os(NOBLE_LEAN_OLEAN_DIR_ENV))
        .map(PathBuf::from)
        .filter(|p| {
            p.join("NobleNativeRefineExt6.olean").is_file()
                && p.join("NobleNativeRefineExt5.olean").is_file()
        })
        .unwrap_or_else(|| {
            panic!(
                "NOBLE_EXT6_TEST_OLEAN_DIR or {NOBLE_LEAN_OLEAN_DIR_ENV} containing \
                 NobleNativeRefineExt5.olean and NobleNativeRefineExt6.olean must be set"
            )
        })
}

fn run_ucm_json_ok(args: &[&str]) -> Value {
    let out = Command::new(noble_bin())
        .arg("ucm")
        .args(args)
        .output()
        .expect("spawn noble ucm");
    assert!(
        out.status.success(),
        "expected `noble ucm {}` success, stdout={}, stderr={}",
        args.join(" "),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).expect("parse ucm JSON stdout")
}

fn run_ucm_err_output(args: &[&str]) -> String {
    let out = Command::new(noble_bin())
        .arg("ucm")
        .args(args)
        .output()
        .expect("spawn noble ucm");
    assert!(
        !out.status.success(),
        "expected `noble ucm {}` failure, got success: stdout={}",
        args.join(" "),
        String::from_utf8_lossy(&out.stdout)
    );
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn run_evolve_json_ok(args: &[&str], olean_dir: &Path) -> Value {
    let out = Command::new(noble_bin())
        .arg("evolve")
        .args(args)
        .env(NOBLE_LEAN_OLEAN_DIR_ENV, olean_dir)
        .output()
        .expect("spawn noble evolve");
    assert!(
        out.status.success(),
        "expected `noble evolve {}` success, stdout={}, stderr={}",
        args.join(" "),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).expect("parse evolve JSON stdout")
}

const EXT6_LINEAR_LOOP_NSSA: &str = "\
fn linear_loop(%unused: i64) -> i64 {
  %n = const 8
  %step = const 7
  %acc = const 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
";

const EVOLVE_EXT6_LOOP_NSSA: &str = "\
fn evolve_ext6_loop(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %n = const 8
  %step = const 7
  %acc = const 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
";

const EVOLVE_EXT5_SCALAR_NSSA: &str = "\
fn evolve_ext5_scalar(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %x = i64.add %c, %d
  %y = i64.xor %x, %c
  %k = const 13
  %z = i64.add %y, %k
  ret %z
}
";

const EVOLVE_UNSUPPORTED_NONLINEAR_NSSA: &str = "\
fn evolve_unsup_nonlinear(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %n = const 4
  %acc = i64.add %c, %d
  for %i in 0..%n {
    %acc = i64.mul %acc, %c
    %acc = i64.xor %acc, %d
  }
  ret %acc
}
";

/// Build a deterministic `.nssa` kernel whose compiled x86-64 `.text` strictly exceeds the
/// `8192`-byte `ChunkedListU8` ceiling (`> 9 KiB`) and sits outside the `Ext5`/`Ext6` behavioral
/// fragment (`for` loop with nonlinear multiply), so `ucm prove --auto --bytearray-ref` routes
/// directly through single-payload `ByteListLayout::Blake3ByteArrayRef` inside Gate 17.
fn generate_large_over_8kib_nssa() -> String {
    let mut s = String::from(
        "fn large_over_8kib_kernel(%x: i64, %y: i64) -> i64 {\n\
         \x20 %n = const 2\n\
         \x20 %acc = i64.add %x, %y\n\
         \x20 for %i in 0..%n {\n\
         \x20   %acc = i64.mul %acc, %x\n\
         \x20 }\n",
    );
    // ~900 alternating 64-bit constant + arithmetic ops compile to > 9.5 KiB of x86-64 code.
    for idx in 0usize..900usize {
        let imm = 0x1_0000_0001u64.wrapping_add((idx as u64).wrapping_mul(0x0101_0103));
        let _ = writeln!(s, "  %k{idx} = const {imm}");
        let _ = writeln!(s, "  %acc = i64.xor %acc, %k{idx}");
    }
    s.push_str("  ret %acc\n}\n");
    s
}

// ============================================================================
// Test 1: NobleCanonicalIsaBase Pin Check + 1-Byte Tamper Fail-Closed Rejection
// ============================================================================

#[test]
fn test1_canonical_isa_base_source_pin_and_tamper_rejection() {
    let live_proofs = repo_proofs_dir();
    let report = verify_canonical_isa_base_source_pin(&live_proofs)
        .expect("live repo NobleCanonicalIsaBase closure must satisfy compiled-in source pins");

    assert_eq!(report.schema(), CANONICAL_ISA_BASE_PIN_REPORT_SCHEMA);
    assert!(!report.admitted());
    assert!(!report.execution_admitted());
    assert_eq!(
        report.canonical_isa_base_blake3(),
        PINNED_CANONICAL_ISA_BASE_SOURCE_BLAKE3
    );
    assert_eq!(report.module_count(), 5);
    assert_eq!(report.module_digests().len(), 5);
    assert!(
        report.total_loc() > 9_000 && report.total_loc() < 12_000,
        "expected compact ~9.8K LOC canonical base closure, got {}",
        report.total_loc()
    );
    for &(file_name, expected_digest) in CANONICAL_ISA_BASE_CLOSURE_PINS {
        assert_eq!(
            report.module_digests().get(file_name).map(String::as_str),
            Some(expected_digest),
            "pinned digest mismatch for {file_name}"
        );
    }

    // Copy all 5 closure files into an isolated temp directory and verify intact pass.
    let tmp = TempDirGuard::create("canonical_base_pin");
    for &(file_name, _) in CANONICAL_ISA_BASE_CLOSURE_PINS {
        fs::copy(live_proofs.join(file_name), tmp.path().join(file_name))
            .expect("copy canonical base module");
    }
    let copy_report =
        verify_canonical_isa_base_source_pin(tmp.path()).expect("intact copy must verify");
    assert_eq!(copy_report, report);

    // Negative control 1: 1-byte tamper in NobleCanonicalIsaBase.lean MUST fail closed.
    let base_copy = tmp.path().join("NobleCanonicalIsaBase.lean");
    let mut base_bytes = fs::read(&base_copy).expect("read copied NobleCanonicalIsaBase.lean");
    base_bytes[0] ^= 0x01;
    fs::write(&base_copy, &base_bytes).expect("write tampered NobleCanonicalIsaBase.lean");
    let err_root = verify_canonical_isa_base_source_pin(tmp.path())
        .expect_err("1-byte tampered NobleCanonicalIsaBase.lean MUST fail closed");
    assert_eq!(err_root.code, E_CANONICAL_ISA_BASE_PIN_MISMATCH);

    // Restore root and tamper 1 byte in a transitive closure dependency (NobleByteArrayReflectSem).
    fs::copy(live_proofs.join("NobleCanonicalIsaBase.lean"), &base_copy)
        .expect("restore NobleCanonicalIsaBase.lean");
    let dep_copy = tmp.path().join("NobleByteArrayReflectSem.lean");
    let mut dep_bytes = fs::read(&dep_copy).expect("read copied NobleByteArrayReflectSem.lean");
    let last_idx = dep_bytes.len().saturating_sub(1);
    dep_bytes[last_idx] ^= 0x01;
    fs::write(&dep_copy, &dep_bytes).expect("write tampered NobleByteArrayReflectSem.lean");
    let err_dep = verify_canonical_isa_base_source_pin(tmp.path())
        .expect_err("1-byte tampered transitive closure file MUST fail closed");
    assert_eq!(err_dep.code, E_CANONICAL_ISA_BASE_PIN_MISMATCH);

    // Negative control 3: missing closure file MUST fail closed.
    fs::remove_file(&dep_copy).expect("remove transitive closure file");
    let err_missing = verify_canonical_isa_base_source_pin(tmp.path())
        .expect_err("missing canonical base closure file MUST fail closed");
    assert_eq!(err_missing.code, E_CANONICAL_ISA_BASE_PIN_MISMATCH);

    // Negative control 4 (Audit #2B P2 #3): symlinked `.lean` module inside `proofs_dir`
    // AND symlinked `proofs_dir` itself MUST fail closed (even when pointing to exact pinned files).
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        fs::copy(live_proofs.join("NobleByteArrayReflectSem.lean"), &dep_copy)
            .expect("restore NobleByteArrayReflectSem.lean");
        verify_canonical_isa_base_source_pin(tmp.path())
            .expect("restored copy must verify before symlink negative test");

        fs::remove_file(&base_copy).expect("remove NobleCanonicalIsaBase.lean");
        symlink(live_proofs.join("NobleCanonicalIsaBase.lean"), &base_copy)
            .expect("create symlink for NobleCanonicalIsaBase.lean");
        let err_sym_file = verify_canonical_isa_base_source_pin(tmp.path())
            .expect_err("symlinked .lean module inside proofs_dir MUST fail closed");
        assert_eq!(err_sym_file.code, E_CANONICAL_ISA_BASE_PIN_MISMATCH);

        // Restore real file, then test symlinked proofs_dir itself.
        fs::remove_file(&base_copy).expect("remove symlink");
        fs::copy(live_proofs.join("NobleCanonicalIsaBase.lean"), &base_copy)
            .expect("restore NobleCanonicalIsaBase.lean");
        let link_parent = TempDirGuard::create("canonical_base_dir_symlink");
        let dir_symlink = link_parent.path().join("proofs_link");
        symlink(tmp.path(), &dir_symlink).expect("create symlink to proofs_dir");
        let err_sym_dir = verify_canonical_isa_base_source_pin(&dir_symlink)
            .expect_err("symlinked proofs_dir MUST fail closed");
        assert_eq!(err_sym_dir.code, E_CANONICAL_ISA_BASE_PIN_MISMATCH);
    }
}

// ============================================================================
// Test 2: Live `ucm prove --auto --bytearray-ref` Ext6 ProofAdmitted + >8 KiB
//         Single-Payload Blake3ByteArrayRef (148 CIC Steps) IntegrityAdmitted
// ============================================================================

#[test]
fn test2_ucm_prove_auto_bytearray_ref_ext6_proof_admitted_and_large_kernel_148_steps() {
    let olean_dir = resolve_test_ext6_olean_dir();
    let olean_s = olean_dir.to_str().expect("utf8 olean_dir");
    let dir = TempDirGuard::create("ucm_prove_bref");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store");

    let loop_path = dir.path().join("linear_loop.nssa");
    let large_nssa = generate_large_over_8kib_nssa();
    let large_compiled = compile_store_world_ssa_regalloc(&large_nssa, Some("large_over_8kib"))
        .expect("compile large > 8 KiB kernel");
    assert!(
        large_compiled.text_bytes.len() > 8192,
        "large kernel must exceed 8192 B ChunkedListU8 cap, got {} B",
        large_compiled.text_bytes.len()
    );
    let large_path = dir.path().join("large_over_8kib.nssa");
    fs::write(&loop_path, EXT6_LINEAR_LOOP_NSSA).expect("write linear_loop.nssa");
    fs::write(&large_path, &large_nssa).expect("write large_over_8kib.nssa");

    let spec_loop = Blake3Hex32::of_bytes(b"spec:v14_ucm_ext6_linear_loop").to_hex();
    let spec_large = Blake3Hex32::of_bytes(b"spec:v14_ucm_large_over_8kib").to_hex();

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    for (path, alias, spec_id) in [
        (&loop_path, "math.ext6_loop", &spec_loop),
        (&large_path, "math.large_over_8kib", &spec_large),
    ] {
        let _ = run_ucm_json_ok(&[
            "add",
            path.to_str().expect("utf8"),
            "--as",
            alias,
            "--store",
            store_s,
            "--spec-id",
            spec_id,
            "--json",
        ]);
    }

    // 1. Decoded Ext6 bounded linear loop -> genuine `ProofAdmitted` via Gate 17 with finite
    //    proved `step_bound` (< u64::MAX).
    let proved_loop = run_ucm_json_ok(&[
        "prove",
        "math.ext6_loop",
        "--store",
        store_s,
        "--auto",
        "--bytearray-ref",
        "--lean-olean-dir",
        olean_s,
        "--require-proof-admitted",
        "--json",
    ]);
    assert_eq!(proved_loop["ok"], true);
    assert_eq!(proved_loop["schema"], UCM_PROVE_SCHEMA_V1);
    assert_eq!(proved_loop["pareto_admission_tier"], "proof_admitted");
    assert_eq!(proved_loop["behavioral_proof_discharged"], true);
    assert_eq!(proved_loop["code_binding_only"], false);
    assert_eq!(proved_loop["live_nostd_kernel_replayed"], true);
    assert_eq!(proved_loop["pareto_admitted_to_frontier"], true);
    assert_eq!(proved_loop["execution_admitted"], false);
    assert_eq!(
        proved_loop["checker_id"],
        DEFAULT_UCM_PROVE_BEHAVIORAL_EXT6_CHECKER_ID
    );
    let loop_steps = proved_loop["step_bound"]
        .as_u64()
        .expect("finite Ext6 step_bound");
    assert_eq!(loop_steps, 47);
    assert!(loop_steps < u64::MAX);
    assert_eq!(proved_loop["bytearray_ref_o1_verified"], true);

    // 2. Large `> 8 KiB` kernel under default `ChunkedListU8` MUST hit `E_NUCM_AUTO_CODE_TOO_LARGE`.
    let chunked_err = run_ucm_err_output(&[
        "prove",
        "math.large_over_8kib",
        "--store",
        store_s,
        "--auto",
        "--json",
    ]);
    assert!(
        chunked_err.contains(E_NUCM_AUTO_CODE_TOO_LARGE),
        "expected {E_NUCM_AUTO_CODE_TOO_LARGE} under default chunked_list_u8, got: {chunked_err}"
    );

    // 3. Strict ProofAdmitted gating: `--bytearray-ref --require-proof-admitted` MUST fail closed
    //    on an integrity-only kernel (NEVER minting ProofAdmitted from ByteArrayRef alone!).
    let req_err = run_ucm_err_output(&[
        "prove",
        "math.large_over_8kib",
        "--store",
        store_s,
        "--auto",
        "--bytearray-ref",
        "--require-proof-admitted",
        "--json",
    ]);
    assert!(
        req_err.contains(E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED),
        "expected {E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED}, got: {req_err}"
    );

    // 4. Native single-payload `ByteListLayout::Blake3ByteArrayRef` directly inside Gate-17
    //    `verify_npkg_v3_embed_admitted` shatters the 8 KiB cap in exact `148` CIC steps!
    let proved_large = run_ucm_json_ok(&[
        "prove",
        "math.large_over_8kib",
        "--store",
        store_s,
        "--auto",
        "--bytearray-ref",
        "--json",
    ]);
    assert_eq!(proved_large["ok"], true);
    assert_eq!(proved_large["schema"], UCM_PROVE_SCHEMA_V1);
    assert_eq!(proved_large["code_layout"], "blake3_bytearray_ref");
    assert!(
        proved_large["compiled_code_bytes"]
            .as_u64()
            .expect("compiled_code_bytes")
            > 8192
    );
    assert_eq!(proved_large["kernel_replay_steps"].as_u64(), Some(148));
    assert_eq!(proved_large["bytearray_ref_o1_verified"], true);
    assert_eq!(proved_large["bytearray_ref_cic_steps"].as_u64(), Some(148));
    let nld1_len = proved_large["nld1_bytes_len"]
        .as_u64()
        .expect("nld1_bytes_len");
    assert!(
        nld1_len > 0 && nld1_len < 600,
        "single-payload ByteArrayRef NLD1 must be constant ~415 B, got {nld1_len} B"
    );
    assert_eq!(
        proved_large["bytearray_ref_nld1_bytes_len"].as_u64(),
        Some(nld1_len)
    );
    assert_eq!(proved_large["pareto_admission_tier"], "integrity_admitted");
    assert_eq!(proved_large["behavioral_proof_discharged"], false);
    assert_eq!(proved_large["code_binding_only"], true);
    assert_eq!(proved_large["live_nostd_kernel_replayed"], true);
    assert_eq!(proved_large["pareto_admitted_to_frontier"], true);
    assert_eq!(proved_large["step_bound"].as_u64(), Some(u64::MAX));
    assert_eq!(
        proved_large["checker_id"],
        DEFAULT_UCM_PROVE_AUTO_CHECKER_ID
    );
    assert_eq!(proved_large["execution_admitted"], false);
}

// ============================================================================
// Test 3: Live `noble evolve --synthesize --prove-admitted` Ext5/Ext6 Genuine
//         ProofAdmitted + Unsupported IntegrityAdmitted & Incumbent Protection
// ============================================================================

#[test]
fn test3_evolve_synthesize_prove_admitted_ext5_ext6_and_incumbent_preservation() {
    let olean_dir = resolve_test_ext6_olean_dir();
    let dir = TempDirGuard::create("evolve_proof_admitted");

    // 1. Ext6 bounded linear loop kernel -> `noble evolve --synthesize --prove-admitted`
    //    genuinely promotes to `ProofAdmitted` with finite Lean-proved `step_bound` and
    //    live Zen 5 PROT_NONE silicon benchmark!
    let loop_kernel = dir.path().join("evolve_ext6_loop.nssa");
    let loop_store = dir.path().join("store_loop");
    fs::write(&loop_kernel, EVOLVE_EXT6_LOOP_NSSA).expect("write evolve_ext6_loop.nssa");

    let loop_receipt = run_evolve_json_ok(
        &[
            loop_kernel.to_str().expect("utf8"),
            "--store",
            loop_store.to_str().expect("utf8"),
            "--synthesize",
            "--max-rounds",
            "1",
            "--bench-iters",
            "500",
            "--prove-admitted",
            "--json",
        ],
        &olean_dir,
    );
    assert_eq!(loop_receipt["schema"], SYNTHESIS_FOUNDRY_RECEIPT_SCHEMA_V1);
    assert_eq!(
        loop_receipt["trust_role"],
        "untrusted_synthesis_foundry_bytearray_ref_gate17_proof_admitted"
    );
    assert_eq!(loop_receipt["prove_admitted"], true);
    assert_eq!(loop_receipt["spec_id_preserved"], true);
    assert_eq!(loop_receipt["max_bytearray_ref_cic_steps"], 148);
    assert!(
        loop_receipt["promoted_count"].as_u64().unwrap_or(0) >= 1,
        "expected >= 1 promoted ProofAdmitted candidate: {loop_receipt}"
    );
    let loop_verdicts = loop_receipt["verdicts"]
        .as_array()
        .expect("loop verdicts array");
    assert!(
        loop_verdicts.iter().any(|v| {
            v["sound"] == true
                && v["admission_tier"] == "proof_admitted"
                && v["latency_ns_per_call"].as_f64().unwrap_or(0.0) > 0.0
        }),
        "expected sound ProofAdmitted verdict with live Zen 5 benchmark latency: {loop_verdicts:?}"
    );

    // Inspect the persisted Pareto frontier directly and confirm finite Lean-proved `step_bound`.
    let loop_spec_id = Blake3Hex32::parse_hex(loop_receipt["spec_id"].as_str().expect("spec_id"))
        .expect("parse loop spec_id");
    let loop_isa = loop_receipt["isa_tag"].as_str().expect("isa_tag");
    let sharded = ShardedDiskBlobStore::open_existing(loop_store.join("blobs"))
        .expect("open loop sharded blob store");
    let world_ref =
        AtomicWorldRootRef::open_existing(loop_store.clone()).expect("open loop world_ref");
    let world_digest = world_ref
        .read_current()
        .expect("read world_root")
        .expect("world_root present");
    let world_snap = load_world_root(&sharded, &world_digest).expect("load world_root");
    let frontier = load_pareto_frontier(
        &sharded,
        world_snap.pareto_egraph_root(),
        &loop_spec_id,
        loop_isa,
    )
    .expect("load loop pareto frontier");
    let proof_incumbents: Vec<_> = frontier
        .iter()
        .filter(|c| c.admission_tier() == ParetoAdmissionTier::ProofAdmitted)
        .collect();
    assert!(
        !proof_incumbents.is_empty(),
        "expected ProofAdmitted incumbent on Pareto frontier"
    );
    for inc in &proof_incumbents {
        assert!(
            inc.step_bound() > 0 && inc.step_bound() < u64::MAX,
            "ProofAdmitted incumbent must have finite Lean-proved step_bound, got {}",
            inc.step_bound()
        );
    }
    let incumbent_blobs: Vec<Blake3Hex32> = proof_incumbents
        .iter()
        .map(|c| c.npkg_blob_blake3().clone())
        .collect();

    // Re-run `noble evolve --synthesize` WITHOUT `--prove-admitted` on the SAME store/spec_id:
    // lower-tier `IntegrityAdmitted` candidates MUST NEVER evict the `ProofAdmitted` incumbent!
    let lower_receipt = run_evolve_json_ok(
        &[
            loop_kernel.to_str().expect("utf8"),
            "--store",
            loop_store.to_str().expect("utf8"),
            "--synthesize",
            "--max-rounds",
            "1",
            "--bench-iters",
            "500",
            "--json",
        ],
        &olean_dir,
    );
    assert_eq!(
        lower_receipt["trust_role"],
        "untrusted_synthesis_foundry_bytearray_ref_gate17_integrity_admitted"
    );
    assert!(
        lower_receipt["preserved_proof_admitted_incumbents"]
            .as_u64()
            .unwrap_or(0)
            >= incumbent_blobs.len() as u64,
        "ProofAdmitted incumbent must be preserved across lower-tier IntegrityAdmitted run: {lower_receipt}"
    );
    let world_digest_after = world_ref
        .read_current()
        .expect("read post world_root")
        .expect("post world_root present");
    let world_snap_after =
        load_world_root(&sharded, &world_digest_after).expect("load post world_root");
    let frontier_after = load_pareto_frontier(
        &sharded,
        world_snap_after.pareto_egraph_root(),
        &loop_spec_id,
        loop_isa,
    )
    .expect("load post pareto frontier");
    for required_blob in &incumbent_blobs {
        assert!(
            frontier_after.iter().any(|c| {
                c.admission_tier() == ParetoAdmissionTier::ProofAdmitted
                    && c.npkg_blob_blake3() == required_blob
            }),
            "ProofAdmitted incumbent `{}` was evicted by IntegrityAdmitted run!",
            required_blob.to_hex()
        );
    }

    // 1c. Audit #2B P1 #2 Negative Control: An altered external `.nssa` candidate supplied via
    //     `--candidates-dir` with `--prove-admitted` (constant-folded Ext5 straight-line `ret 66`
    //     that passes all differential vectors and compiles smaller/faster than the frozen loop)
    //     MUST NOT attain `ProofAdmitted` under `frozen_prog`'s `spec_id` and MUST NOT evict the
    //     `ProofAdmitted` incumbent!
    let cand_dir = dir.path().join("external_candidates");
    fs::create_dir_all(&cand_dir).expect("create external candidates dir");
    let altered_ext_nssa = "\
fn evolve_ext6_loop(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %k = const 66
  ret %k
}
";
    fs::write(cand_dir.join("spec_subst_const66.nssa"), altered_ext_nssa)
        .expect("write altered external candidate");
    let subst_receipt = run_evolve_json_ok(
        &[
            loop_kernel.to_str().expect("utf8"),
            "--store",
            loop_store.to_str().expect("utf8"),
            "--synthesize",
            "--candidates-dir",
            cand_dir.to_str().expect("utf8"),
            "--max-rounds",
            "1",
            "--bench-iters",
            "500",
            "--prove-admitted",
            "--json",
        ],
        &olean_dir,
    );
    let subst_verdicts = subst_receipt["verdicts"]
        .as_array()
        .expect("subst verdicts array");
    let ext_verdicts: Vec<&Value> = subst_verdicts
        .iter()
        .filter(|v| {
            v["profile"]
                .as_str()
                .is_some_and(|p| p.starts_with("ext:spec_subst_const66"))
        })
        .collect();
    assert!(
        !ext_verdicts.is_empty(),
        "expected external candidate verdicts in {subst_receipt}"
    );
    assert!(
        ext_verdicts
            .iter()
            .all(|v| v["admission_tier"] == "integrity_admitted"),
        "altered external candidate MUST stay strictly integrity_admitted (never proof_admitted): {ext_verdicts:?}"
    );
    let world_digest_subst = world_ref
        .read_current()
        .expect("read post-subst world_root")
        .expect("post-subst world_root present");
    let world_snap_subst =
        load_world_root(&sharded, &world_digest_subst).expect("load post-subst world_root");
    let frontier_subst = load_pareto_frontier(
        &sharded,
        world_snap_subst.pareto_egraph_root(),
        &loop_spec_id,
        loop_isa,
    )
    .expect("load post-subst pareto frontier");
    for required_blob in &incumbent_blobs {
        assert!(
            frontier_subst.iter().any(|c| {
                c.admission_tier() == ParetoAdmissionTier::ProofAdmitted
                    && c.npkg_blob_blake3() == required_blob
            }),
            "ProofAdmitted incumbent `{}` was evicted by altered external candidate!",
            required_blob.to_hex()
        );
    }

    // 2. Ext5 straight-line scalar kernel -> also genuinely promotes to `ProofAdmitted`!
    let scalar_kernel = dir.path().join("evolve_ext5_scalar.nssa");
    let scalar_store = dir.path().join("store_scalar");
    fs::write(&scalar_kernel, EVOLVE_EXT5_SCALAR_NSSA).expect("write evolve_ext5_scalar.nssa");
    let scalar_receipt = run_evolve_json_ok(
        &[
            scalar_kernel.to_str().expect("utf8"),
            "--store",
            scalar_store.to_str().expect("utf8"),
            "--synthesize",
            "--max-rounds",
            "1",
            "--bench-iters",
            "500",
            "--prove-admitted",
            "--json",
        ],
        &olean_dir,
    );
    assert_eq!(
        scalar_receipt["trust_role"],
        "untrusted_synthesis_foundry_bytearray_ref_gate17_proof_admitted"
    );
    let scalar_spec_id =
        Blake3Hex32::parse_hex(scalar_receipt["spec_id"].as_str().expect("scalar spec_id"))
            .expect("parse scalar spec_id");
    let scalar_sharded = ShardedDiskBlobStore::open_existing(scalar_store.join("blobs"))
        .expect("open scalar sharded blob store");
    let scalar_world_ref =
        AtomicWorldRootRef::open_existing(scalar_store).expect("open scalar world_ref");
    let scalar_wd = scalar_world_ref
        .read_current()
        .expect("read scalar world_root")
        .expect("scalar world_root present");
    let scalar_ws = load_world_root(&scalar_sharded, &scalar_wd).expect("load scalar world_root");
    let scalar_frontier = load_pareto_frontier(
        &scalar_sharded,
        scalar_ws.pareto_egraph_root(),
        &scalar_spec_id,
        scalar_receipt["isa_tag"].as_str().expect("scalar isa_tag"),
    )
    .expect("load scalar pareto frontier");
    assert!(
        scalar_frontier
            .iter()
            .any(|c| c.admission_tier() == ParetoAdmissionTier::ProofAdmitted
                && c.step_bound() > 0
                && c.step_bound() < u64::MAX),
        "Ext5 straight-line kernel must promote to ProofAdmitted with finite step_bound"
    );

    // 3. Unsupported nonlinear kernel -> stays `IntegrityAdmitted` (`step_bound == u64::MAX`)
    //    even when `--prove-admitted` is passed!
    let unsup_kernel = dir.path().join("evolve_unsup.nssa");
    let unsup_store = dir.path().join("store_unsup");
    fs::write(&unsup_kernel, EVOLVE_UNSUPPORTED_NONLINEAR_NSSA).expect("write evolve_unsup.nssa");
    let unsup_receipt = run_evolve_json_ok(
        &[
            unsup_kernel.to_str().expect("utf8"),
            "--store",
            unsup_store.to_str().expect("utf8"),
            "--synthesize",
            "--max-rounds",
            "1",
            "--bench-iters",
            "500",
            "--prove-admitted",
            "--json",
        ],
        &olean_dir,
    );
    assert_eq!(
        unsup_receipt["trust_role"],
        "untrusted_synthesis_foundry_bytearray_ref_gate17_integrity_admitted"
    );
    let unsup_verdicts = unsup_receipt["verdicts"]
        .as_array()
        .expect("unsup verdicts array");
    assert!(!unsup_verdicts.is_empty());
    assert!(
        unsup_verdicts
            .iter()
            .filter(|v| v["sound"] == true)
            .all(|v| v["admission_tier"] == "integrity_admitted"),
        "unsupported kernel must stay strictly IntegrityAdmitted: {unsup_verdicts:?}"
    );
    let unsup_spec_id =
        Blake3Hex32::parse_hex(unsup_receipt["spec_id"].as_str().expect("unsup spec_id"))
            .expect("parse unsup spec_id");
    let unsup_sharded = ShardedDiskBlobStore::open_existing(unsup_store.join("blobs"))
        .expect("open unsup sharded blob store");
    let unsup_world_ref =
        AtomicWorldRootRef::open_existing(unsup_store).expect("open unsup world_ref");
    let unsup_wd = unsup_world_ref
        .read_current()
        .expect("read unsup world_root")
        .expect("unsup world_root present");
    let unsup_ws = load_world_root(&unsup_sharded, &unsup_wd).expect("load unsup world_root");
    let unsup_frontier = load_pareto_frontier(
        &unsup_sharded,
        unsup_ws.pareto_egraph_root(),
        &unsup_spec_id,
        unsup_receipt["isa_tag"].as_str().expect("unsup isa_tag"),
    )
    .expect("load unsup pareto frontier");
    assert!(
        !unsup_frontier.is_empty()
            && unsup_frontier.iter().all(|c| {
                c.admission_tier() == ParetoAdmissionTier::IntegrityAdmitted
                    && c.step_bound() == u64::MAX
            }),
        "unsupported kernel frontier must contain ONLY IntegrityAdmitted candidates with step_bound=u64::MAX"
    );
}
