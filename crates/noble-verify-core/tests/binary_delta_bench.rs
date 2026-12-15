#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

use noble_verify_core::{
    check_export_dag_kernel, compute_base_closure_blake3, decode_binary_delta_export,
    encode_delta_from_text_export, seal_nld1_payload_digest, BaseCheckpointRoots,
    DeltaVerifyPolicy, ExportDag, KernelCheckLimits, NoStdLeanKernel, OptionBNoStdExprAst,
    E_DELTA_BASE_CLOSURE_MISMATCH, E_DELTA_DUPLICATE_DECL, E_DELTA_FORBIDDEN_AXIOM,
    E_DELTA_INVALID_FLAGS, E_DELTA_INVALID_INDEX, E_DELTA_INVALID_MAGIC,
    E_DELTA_PAYLOAD_HASH_MISMATCH, E_DELTA_SHADOWS_BASE_DECL, E_DELTA_TRAILING_BYTES,
    E_DELTA_TRUNCATED, E_DELTA_UNPINNED_NESTED_INDUCTIVE, E_DELTA_UNSUPPORTED_VERSION,
    E_KERNEL_CYCLIC_DECL, E_KERNEL_FORBIDDEN_AXIOM, E_KERNEL_INVALID_IND, E_KERNEL_TYPE_MISMATCH,
    E_NOSTD_OPTB_STMT_MISMATCH, NLD1_HEADER_BYTES,
};

const PINNED_LEAN_BIN_DIR: &str =
    "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin";

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(tag: &str) -> Self {
        let pid = std::process::id();
        let digest = blake3::hash(format!("noble-binary-delta-bench-{tag}-{pid}").as_bytes());
        let hex = digest.to_hex();
        let dir = std::env::temp_dir().join(format!("noble-bdelta-{tag}-{pid}-{}", &hex[..12]));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn compile_lean435_module(dir: &PathBuf, module: &str, source: &str) {
    let lean_path = dir.join(format!("{module}.lean"));
    let olean_path = dir.join(format!("{module}.olean"));
    std::fs::write(&lean_path, source).expect("write lean source");

    let lean_bin = format!("{PINNED_LEAN_BIN_DIR}/lean");
    let path_env = format!(
        "{PINNED_LEAN_BIN_DIR}:{}",
        std::env::var("PATH").unwrap_or_default()
    );
    let out = Command::new(&lean_bin)
        .env("PATH", &path_env)
        .env("LEAN_PATH", dir)
        .arg("-R")
        .arg(dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&lean_path)
        .output()
        .expect("run pinned lean 4.35");
    assert!(
        out.status.success(),
        "lean 4.35 compile failed for {module}:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn export_lean435_roots(dir: &PathBuf, module: &str, roots: &[&str]) -> Vec<u8> {
    let export_bin = format!("{PINNED_LEAN_BIN_DIR}/leanexport");
    let path_env = format!(
        "{PINNED_LEAN_BIN_DIR}:{}",
        std::env::var("PATH").unwrap_or_default()
    );
    let mut cmd = Command::new(&export_bin);
    cmd.env("PATH", &path_env)
        .env("LEAN_PATH", dir)
        .arg(module)
        .arg("--");
    for root in roots {
        cmd.arg(root);
    }
    let out = cmd.output().expect("run pinned leanexport 4.35");
    assert!(
        out.status.success(),
        "leanexport 4.35 failed for {module}:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    out.stdout
}

fn compile_base_and_delta_fixtures() -> (Vec<u8>, Vec<u8>, Vec<u8>) {
    let tmp = TempDirGuard::create("real-lean435");

    // Rich Lean 4.35 base semantics module pulling in a realistic Init closure
    // (Nat, Bool, UInt8, UInt32, UInt64, BitVec, List, Array, ByteArray, String, Option, Prod, Quot).
    let base_src = r#"
structure BaseRegState where
  rax : Nat
  rbx : Nat
  rcx : Nat
  rdx : Nat

def baseFoldBytes (xs : List UInt8) : Nat :=
  xs.foldl (fun acc b => acc + b.toNat) 0

def baseEqRel (_ _ : Bool) : Prop := True

def baseQuotVal (q : Quot baseEqRel) : Nat :=
  Quot.lift (fun _ => (7 : Nat)) (fun _ _ _ => Eq.refl 7) q

def baseStepMask (x : Nat) (y : Nat) : Nat :=
  (x * 3 + y) + 1

def baseCheckState (s : BaseRegState) : Bool :=
  (Nat.beq s.rax 0) && (Nat.beq s.rbx 0)

def baseAnchorBytes : List UInt8 := [0x48, 0x31, 0xc0, 0xc3]

theorem base_anchor_thm (p q : Prop) (hpq : p ↔ q) :
    (List.length baseAnchorBytes = 4) ∧
    (baseFoldBytes baseAnchorBytes = 508) ∧
    (baseQuotVal (Quot.mk baseEqRel true) = 7) ∧
    (baseCheckState { rax := 0, rbx := 0, rcx := 1, rdx := 2 } = true) ∧
    (baseStepMask 10 3 = 34) ∧
    (Nat.add 100 234 = 334) ∧
    (p = q) ∧
    (Quot.mk baseEqRel true = Quot.mk baseEqRel false) ∧
    (Option.getD (some (42 : Nat)) 0 = 42) ∧
    (BitVec.ofNat 8 255 = (255 : BitVec 8)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, propext hpq, Quot.sound trivial, rfl, rfl⟩
"#;

    let delta_src = r#"
import DeltaBaseSem

inductive DeltaOp : Type where
  | nop : DeltaOp
  | xorZero : DeltaOp
  | ret : DeltaOp

def deltaOpCost (op : DeltaOp) : Nat :=
  match op with
  | DeltaOp.nop => 1
  | DeltaOp.xorZero => 2
  | DeltaOp.ret => 1

def deltaArtifactBytes : List UInt8 := [0x48, 0x31, 0xc0, 0x90, 0xc3]

def deltaExpectedLen : Nat := 5

theorem delta_op_checks :
    (deltaOpCost DeltaOp.nop + deltaOpCost DeltaOp.xorZero + deltaOpCost DeltaOp.ret = 4) ∧
    (baseFoldBytes deltaArtifactBytes = 652) ∧
    (baseQuotVal (Quot.mk baseEqRel false) = 7) :=
  ⟨rfl, rfl, rfl⟩

theorem delta_master_thm : List.length deltaArtifactBytes = deltaExpectedLen := by
  have _hbase := base_anchor_thm True True Iff.rfl
  have _hop := delta_op_checks
  exact Eq.refl 5
"#;

    let delta2_src = r#"
import DeltaBaseSem

def delta2Bytes : List UInt8 := [0x90, 0x90, 0xc3]

theorem delta2_master_thm : List.length delta2Bytes = 3 := by
  have _hbase := base_anchor_thm True True Iff.rfl
  exact Eq.refl 3
"#;

    compile_lean435_module(&tmp.0, "DeltaBaseSem", base_src);
    compile_lean435_module(&tmp.0, "DeltaAppProof", delta_src);
    compile_lean435_module(&tmp.0, "DeltaAppProof2", delta2_src);

    let base_ndjson = export_lean435_roots(
        &tmp.0,
        "DeltaBaseSem",
        &[
            "base_anchor_thm",
            "baseFoldBytes",
            "baseQuotVal",
            "baseStepMask",
            "baseCheckState",
            "baseAnchorBytes",
        ],
    );
    let full_ndjson = export_lean435_roots(
        &tmp.0,
        "DeltaAppProof",
        &["delta_master_thm", "deltaArtifactBytes", "deltaExpectedLen"],
    );
    let full2_ndjson = export_lean435_roots(&tmp.0, "DeltaAppProof2", &["delta2_master_thm"]);
    (base_ndjson, full_ndjson, full2_ndjson)
}

fn median_ms(samples_ms: &mut [f64]) -> f64 {
    samples_ms.sort_by(|a, b| a.total_cmp(b));
    let mid = samples_ms.len() / 2;
    if samples_ms.len() % 2 == 0 {
        (samples_ms[mid - 1] + samples_ms[mid]) * 0.5
    } else {
        samples_ms[mid]
    }
}

#[test]
fn benchmark_real_lean435_full_text_vs_binary_merkle_delta() {
    let (base_ndjson, full_ndjson, full2_ndjson) = compile_base_and_delta_fixtures();
    let full_str = std::str::from_utf8(&full_ndjson).expect("full export UTF-8");
    let full2_str = std::str::from_utf8(&full2_ndjson).expect("full2 export UTF-8");

    let kernel = NoStdLeanKernel::new();
    let limits = KernelCheckLimits {
        max_steps: 20_000_000,
        max_depth: 512,
        max_expr_nodes: 1_000_000,
        max_decls: 100_000,
    };

    // 1. Pre-verify and freeze the base environment checkpoint ONCE.
    let ckpt_t0 = Instant::now();
    let checkpoint = kernel
        .checkpoint_base_env(
            &base_ndjson,
            BaseCheckpointRoots::AllDeclsInDag,
            64 * 1024 * 1024,
            &limits,
        )
        .expect("checkpoint real Lean 4.35 base environment");
    let ckpt_ms = ckpt_t0.elapsed().as_secs_f64() * 1_000.0;

    // 2. Encode deterministic NLD1 binary Merkle-delta wire payloads.
    let enc_t0 = Instant::now();
    let delta_wire = encode_delta_from_text_export(
        full_str,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode NLD1 binary Merkle-delta for DeltaAppProof");
    let enc_ms = enc_t0.elapsed().as_secs_f64() * 1_000.0;

    let delta2_wire = encode_delta_from_text_export(
        full2_str,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode NLD1 binary Merkle-delta for DeltaAppProof2");

    // 3. Full text leanexport parse + NoStdLeanKernel check (baseline).
    let full_dag_once =
        ExportDag::parse_ndjson(&full_ndjson, 64 * 1024 * 1024).expect("parse full text export");
    let full_report = check_export_dag_kernel(&full_dag_once, "delta_master_thm", &limits)
        .expect("full text kernel check must pass");

    // 4. Binary Merkle-delta replay with consumer-owned statement AST binding.
    let expected_stmt = OptionBNoStdExprAst::app_chain(
        OptionBNoStdExprAst::Const("Eq".to_string()),
        vec![
            OptionBNoStdExprAst::Const("Nat".to_string()),
            OptionBNoStdExprAst::app_chain(
                OptionBNoStdExprAst::Const("List.length".to_string()),
                vec![
                    OptionBNoStdExprAst::Const("UInt8".to_string()),
                    OptionBNoStdExprAst::Const("deltaArtifactBytes".to_string()),
                ],
            ),
            OptionBNoStdExprAst::Const("deltaExpectedLen".to_string()),
        ],
    );
    let mut policy = DeltaVerifyPolicy::for_target_root("delta_master_thm");
    policy.expected_statement = Some(expected_stmt);
    policy.limits = limits;

    let delta_report = kernel
        .verify_binary_delta_export(&checkpoint, &delta_wire, &policy)
        .expect("binary Merkle-delta verification must pass");

    // Verify second independent delta against the SAME immutable checkpoint (zero state pollution).
    let mut policy2 = DeltaVerifyPolicy::for_target_root("delta2_master_thm");
    policy2.limits = limits;
    let delta2_report = kernel
        .verify_delta_against_base_checkpoint(&checkpoint, &delta2_wire, &policy2)
        .expect("second independent binary Merkle-delta verification must pass");

    // Equivalence assertions.
    assert_eq!(delta_report.base_closure_blake3(), checkpoint.closure_blake3());
    assert_eq!(delta_report.target_root(), Some("delta_master_thm"));
    assert_eq!(delta_report.axioms_used(), full_report.axioms_used());
    assert!(
        delta_report.delta_checked_decls() < full_report.checked_decls(),
        "delta decl count ({}) must be strictly smaller than full decl count ({})",
        delta_report.delta_checked_decls(),
        full_report.checked_decls()
    );
    assert!(
        delta_wire.len() < full_ndjson.len(),
        "binary delta wire ({} B) must be strictly smaller than text NDJSON ({} B)",
        delta_wire.len(),
        full_ndjson.len()
    );
    assert_eq!(delta2_report.target_root(), Some("delta2_master_thm"));
    assert!(delta2_report.delta_checked_decls() <= 4);

    // 5. Wall-clock benchmark: Full text parse+check vs Binary Merkle-delta decode+check.
    let full_iters = if cfg!(debug_assertions) { 2 } else { 7 };
    let delta_iters = if cfg!(debug_assertions) { 10 } else { 100 };

    let mut full_samples_ms = Vec::with_capacity(full_iters);
    for _ in 0..full_iters {
        let t0 = Instant::now();
        let dag = ExportDag::parse_ndjson(&full_ndjson, 64 * 1024 * 1024).expect("parse full");
        let rep = check_export_dag_kernel(&dag, "delta_master_thm", &limits).expect("check full");
        assert_eq!(rep.checked_decls(), full_report.checked_decls());
        full_samples_ms.push(t0.elapsed().as_secs_f64() * 1_000.0);
    }

    let mut delta_samples_ms = Vec::with_capacity(delta_iters);
    for _ in 0..delta_iters {
        let t0 = Instant::now();
        let rep = kernel
            .verify_binary_delta_export(&checkpoint, &delta_wire, &policy)
            .expect("verify binary delta");
        assert_eq!(rep.delta_checked_decls(), delta_report.delta_checked_decls());
        delta_samples_ms.push(t0.elapsed().as_secs_f64() * 1_000.0);
    }

    let full_med_ms = median_ms(&mut full_samples_ms);
    let delta_med_ms = median_ms(&mut delta_samples_ms);
    let byte_reduction_x = (full_ndjson.len() as f64) / (delta_wire.len() as f64);
    let decl_reduction_x =
        (full_report.checked_decls() as f64) / (delta_report.delta_checked_decls().max(1) as f64);
    let speedup_x = full_med_ms / delta_med_ms.max(0.0001);

    eprintln!(
        "[binary-delta-bench] mode={} base_decls={} base_ckpt_ms={:.2} encode_ms={:.2}",
        if cfg!(debug_assertions) {
            "debug"
        } else {
            "release"
        },
        checkpoint.base_decl_count(),
        ckpt_ms,
        enc_ms
    );
    eprintln!(
        "[binary-delta-bench] full_text_bytes={} delta_wire_bytes={} byte_reduction={:.1}x",
        full_ndjson.len(),
        delta_wire.len(),
        byte_reduction_x
    );
    eprintln!(
        "[binary-delta-bench] full_checked_decls={} delta_checked_decls={} decl_reduction={:.1}x",
        full_report.checked_decls(),
        delta_report.delta_checked_decls(),
        decl_reduction_x
    );
    eprintln!(
        "[binary-delta-bench] full_median_ms={:.3} delta_median_ms={:.3} speedup={:.1}x delta_expr_nodes={} total_env_expr_nodes={}",
        full_med_ms,
        delta_med_ms,
        speedup_x,
        delta_report.delta_expr_nodes_allocated(),
        delta_report.total_expr_nodes_in_env()
    );

    if !cfg!(debug_assertions) {
        assert!(
            delta_med_ms < 5.0,
            "release binary Merkle-delta replay must be < 5 ms (observed {:.3} ms)",
            delta_med_ms
        );
        assert!(
            speedup_x >= 10.0,
            "release binary Merkle-delta replay must be >= 10x faster than full text check (observed {:.1}x)",
            speedup_x
        );
    }
}

#[test]
fn adversarial_negative_controls_fail_closed() {
    // Minimal clean base environment: `BaseTrue : Prop := ∀ (p : Prop), p -> p` (well-typed)
    // and `BaseId : BaseTrue := fun (p : Prop) (h : p) => h`.
    let base_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BaseTrue\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"BaseId\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"bvar\":1}\n",
        "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":4,\"type\":1}}\n",
        "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":3,\"type\":0}}\n",
        "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":4,\"type\":1}}\n",
        "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":3,\"type\":0}}\n",
        "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":4}}\n",
        "{\"ie\":7,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"thm\":{\"levelParams\":[],\"name\":2,\"type\":7,\"value\":6}}\n"
    );

    let full_valid_ndjson = format!(
        "{base_ndjson}\
{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"DeltaThm\"}}}}\n\
{{\"ie\":8,\"const\":{{\"name\":2,\"us\":[]}}}}\n\
{{\"thm\":{{\"levelParams\":[],\"name\":5,\"type\":7,\"value\":8}}}}\n"
    );

    let kernel = NoStdLeanKernel::new();
    let limits = KernelCheckLimits::default_nostd();
    let checkpoint = kernel
        .checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            1024 * 1024,
            &limits,
        )
        .expect("checkpoint synthetic base");

    // Confirm structural base closure digest matches independently.
    let base_dag = ExportDag::parse_ndjson(base_ndjson.as_bytes(), 1024 * 1024).expect("parse base");
    let recomputed_hash =
        compute_base_closure_blake3(&base_dag, checkpoint.base_decl_names()).expect("recompute");
    assert_eq!(recomputed_hash, checkpoint.closure_blake3());

    let valid_wire = encode_delta_from_text_export(
        &full_valid_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode valid delta");

    let policy = DeltaVerifyPolicy::for_target_root("DeltaThm");
    let ok_rep = kernel
        .verify_binary_delta_export(&checkpoint, &valid_wire, &policy)
        .expect("clean delta must pass");
    assert_eq!(ok_rep.delta_checked_decls(), 1);
    assert_eq!(ok_rep.delta_checked_theorems(), 1);

    // ------------------------------------------------------------------------
    // Negative Control 1: 1-bit payload tamper -> E_DELTA_PAYLOAD_HASH_MISMATCH
    // ------------------------------------------------------------------------
    let mut bad_payload = valid_wire.clone();
    let last = bad_payload.len() - 1;
    bad_payload[last] ^= 0x01;
    let err1 = kernel
        .verify_binary_delta_export(&checkpoint, &bad_payload, &policy)
        .expect_err("Control 1 (1-bit payload tamper) must fail closed");
    assert_eq!(err1.code, E_DELTA_PAYLOAD_HASH_MISMATCH);

    // ------------------------------------------------------------------------
    // Negative Control 2: Wrong base_closure_blake3 -> E_DELTA_BASE_CLOSURE_MISMATCH
    // ------------------------------------------------------------------------
    let mut wrong_base_hash = checkpoint.closure_blake3();
    wrong_base_hash[0] ^= 0x80;
    let wire_wrong_base = encode_delta_from_text_export(
        &full_valid_ndjson,
        checkpoint.base_decl_names(),
        wrong_base_hash,
    )
    .expect("encode with wrong base hash");
    let err2 = kernel
        .verify_binary_delta_export(&checkpoint, &wire_wrong_base, &policy)
        .expect_err("Control 2 (wrong base_closure_blake3) must fail closed");
    assert_eq!(err2.code, E_DELTA_BASE_CLOSURE_MISMATCH);

    // ------------------------------------------------------------------------
    // Negative Control 3: Shadowed base declaration -> E_DELTA_SHADOWS_BASE_DECL
    // ------------------------------------------------------------------------
    let mut partial_base_names = BTreeSet::new();
    partial_base_names.insert("BaseId".to_string());
    // Encode with `BaseTrue` omitted from base_decl_names so encoder emits `BaseTrue` in delta,
    // then patch header `base_decl_count` + `base_closure_blake3` and reseal digest to attack
    // the full checkpoint that ALREADY contains `BaseTrue`!
    let mut shadow_wire = encode_delta_from_text_export(
        &full_valid_ndjson,
        &partial_base_names,
        checkpoint.closure_blake3(),
    )
    .expect("encode shadow wire");
    shadow_wire[40..44].copy_from_slice(&(checkpoint.base_decl_count() as u32).to_le_bytes());
    seal_nld1_payload_digest(&mut shadow_wire).expect("reseal shadow wire");
    let err3 = kernel
        .verify_binary_delta_export(&checkpoint, &shadow_wire, &policy)
        .expect_err("Control 3 (shadowed base decl) must fail closed");
    assert_eq!(err3.code, E_DELTA_SHADOWS_BASE_DECL);

    // ------------------------------------------------------------------------
    // Negative Control 4: Forbidden `sorryAx` axiom -> E_DELTA_FORBIDDEN_AXIOM
    // ------------------------------------------------------------------------
    let sorry_ndjson = format!(
        "{base_ndjson}\
{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"sorryAx\"}}}}\n\
{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":5,\"type\":0}}}}\n"
    );
    let sorry_wire = encode_delta_from_text_export(
        &sorry_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode sorryAx wire");
    let err4 = kernel
        .verify_binary_delta_export(&checkpoint, &sorry_wire, &DeltaVerifyPolicy::default_nostd())
        .expect_err("Control 4 (sorryAx in delta) must fail closed");
    assert_eq!(err4.code, E_DELTA_FORBIDDEN_AXIOM);

    // ------------------------------------------------------------------------
    // Negative Control 5: Forbidden `Lean.ofReduceBool` axiom -> E_DELTA_FORBIDDEN_AXIOM
    // ------------------------------------------------------------------------
    let bv_ndjson = format!(
        "{base_ndjson}\
{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"Lean\"}}}}\n\
{{\"in\":6,\"str\":{{\"pre\":5,\"str\":\"ofReduceBool\"}}}}\n\
{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":6,\"type\":0}}}}\n"
    );
    let bv_wire = encode_delta_from_text_export(
        &bv_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode Lean.ofReduceBool wire");
    let err5 = kernel
        .verify_binary_delta_export(&checkpoint, &bv_wire, &DeltaVerifyPolicy::default_nostd())
        .expect_err("Control 5 (Lean.ofReduceBool in delta) must fail closed");
    assert_eq!(err5.code, E_DELTA_FORBIDDEN_AXIOM);

    // ------------------------------------------------------------------------
    // Negative Control 6: Trailing garbage bytes (resealed) -> E_DELTA_TRAILING_BYTES
    // ------------------------------------------------------------------------
    let mut trailing_wire = valid_wire.clone();
    trailing_wire.extend_from_slice(&[0xde, 0xad, 0xbe, 0xef]);
    seal_nld1_payload_digest(&mut trailing_wire).expect("reseal trailing");
    let err6 = kernel
        .verify_binary_delta_export(&checkpoint, &trailing_wire, &policy)
        .expect_err("Control 6 (trailing garbage bytes) must fail closed");
    assert_eq!(err6.code, E_DELTA_TRAILING_BYTES);

    // ------------------------------------------------------------------------
    // Negative Control 7: Truncated wire (resealed) -> E_DELTA_TRUNCATED
    // ------------------------------------------------------------------------
    let mut trunc_wire = valid_wire[..valid_wire.len() - 2].to_vec();
    seal_nld1_payload_digest(&mut trunc_wire).expect("reseal truncated");
    let err7 = kernel
        .verify_binary_delta_export(&checkpoint, &trunc_wire, &policy)
        .expect_err("Control 7 (truncated wire) must fail closed");
    assert_eq!(err7.code, E_DELTA_TRUNCATED);

    // ------------------------------------------------------------------------
    // Negative Control 8: Forged `num_nested != 0` inductive -> E_DELTA_UNPINNED_NESTED_INDUCTIVE
    // ------------------------------------------------------------------------
    let nested_ndjson = format!(
        "{base_ndjson}\
{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"EvilNested\"}}}}\n\
{{\"in\":6,\"str\":{{\"pre\":5,\"str\":\"mk\"}}}}\n\
{{\"il\":1,\"succ\":0}}\n\
{{\"ie\":8,\"sort\":1}}\n\
{{\"ie\":9,\"const\":{{\"name\":5,\"us\":[]}}}}\n\
{{\"inductive\":{{\"types\":[{{\"name\":5,\"levelParams\":[],\"type\":8,\"numParams\":0,\"numIndices\":0,\"all\":[5],\"ctors\":[6],\"numNested\":1,\"isRec\":true,\"isUnsafe\":false,\"isReflexive\":false}}],\"ctors\":[{{\"name\":6,\"levelParams\":[],\"type\":9,\"induct\":5,\"cidx\":0,\"numParams\":0,\"numFields\":0,\"isUnsafe\":false}}],\"recs\":[]}}}}\n"
    );
    let nested_wire = encode_delta_from_text_export(
        &nested_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode nested wire");
    let err8 = kernel
        .verify_binary_delta_export(
            &checkpoint,
            &nested_wire,
            &DeltaVerifyPolicy::default_nostd(),
        )
        .expect_err("Control 8 (forged num_nested != 0) must fail closed");
    assert_eq!(err8.code, E_DELTA_UNPINNED_NESTED_INDUCTIVE);

    // ------------------------------------------------------------------------
    // Negative Control 9: Malformed out-of-range expr index -> E_DELTA_INVALID_INDEX
    // ------------------------------------------------------------------------
    // `valid_wire` ends with `DeltaThm`: [DECL_TAG_THM=2, name_idx, lp_len=0, type_expr, value_expr].
    // Replace the trailing `value_expr` byte with an out-of-bounds index (0x7f = 127 >= expr_table_len)
    // and reseal the BLAKE3 header digest so the decoder reaches the index bounds check.
    let mut bad_idx_wire = valid_wire.clone();
    let end_idx = bad_idx_wire.len() - 1;
    bad_idx_wire[end_idx] = 0x7f;
    seal_nld1_payload_digest(&mut bad_idx_wire).expect("reseal bad expr idx");
    let err9 = kernel
        .verify_binary_delta_export(&checkpoint, &bad_idx_wire, &policy)
        .expect_err("Control 9 (malformed expr index) must fail closed");
    assert_eq!(err9.code, E_DELTA_INVALID_INDEX);

    // ------------------------------------------------------------------------
    // Negative Control 10: Wrong proof term (ill-typed theorem) -> E_KERNEL_TYPE_MISMATCH
    // ------------------------------------------------------------------------
    // Theorem claims `BaseTrue` (type `ie:7`) with proof term `ie:0` (`Sort 0 : Sort 1`, wrong type!).
    let ill_typed_ndjson = format!(
        "{base_ndjson}\
{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"BadThm\"}}}}\n\
{{\"thm\":{{\"levelParams\":[],\"name\":5,\"type\":7,\"value\":0}}}}\n"
    );
    let ill_typed_wire = encode_delta_from_text_export(
        &ill_typed_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode ill-typed wire");
    let err10 = kernel
        .verify_binary_delta_export(
            &checkpoint,
            &ill_typed_wire,
            &DeltaVerifyPolicy::for_target_root("BadThm"),
        )
        .expect_err("Control 10 (ill-typed theorem) must fail closed");
    assert_eq!(err10.code, E_KERNEL_TYPE_MISMATCH);

    // ------------------------------------------------------------------------
    // Negative Control 11: Cyclic delta definitions -> E_KERNEL_CYCLIC_DECL
    // ------------------------------------------------------------------------
    let cyc_ndjson = format!(
        "{base_ndjson}\
{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"cycA\"}}}}\n\
{{\"in\":6,\"str\":{{\"pre\":0,\"str\":\"cycB\"}}}}\n\
{{\"ie\":8,\"const\":{{\"name\":5,\"us\":[]}}}}\n\
{{\"ie\":9,\"const\":{{\"name\":6,\"us\":[]}}}}\n\
{{\"def\":{{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":5,\"safety\":\"safe\",\"type\":0,\"value\":9}}}}\n\
{{\"def\":{{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":6,\"safety\":\"safe\",\"type\":0,\"value\":8}}}}\n"
    );
    let cyc_wire = encode_delta_from_text_export(
        &cyc_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode cyclic wire");
    let err11 = kernel
        .verify_binary_delta_export(&checkpoint, &cyc_wire, &DeltaVerifyPolicy::default_nostd())
        .expect_err("Control 11 (cyclic delta def) must fail closed");
    assert_eq!(err11.code, E_KERNEL_CYCLIC_DECL);

    // ------------------------------------------------------------------------
    // Negative Control 12: Duplicate declaration in NLD1 wire -> E_DELTA_DUPLICATE_DECL
    // ------------------------------------------------------------------------
    let decoded_ok = decode_binary_delta_export(&valid_wire).expect("decode valid");
    assert_eq!(decoded_ok.delta_decl_count(), 1);
    let mut dup_wire = valid_wire.clone();
    // Duplicate the last 5 bytes (the single `DeltaThm` record) and bump `delta_decl_count` 1 -> 2.
    let decl_rec_bytes = valid_wire[valid_wire.len() - 5..].to_vec();
    dup_wire.extend_from_slice(&decl_rec_bytes);
    dup_wire[44..48].copy_from_slice(&2u32.to_le_bytes());
    seal_nld1_payload_digest(&mut dup_wire).expect("reseal dup wire");
    let err12 = kernel
        .verify_binary_delta_export(&checkpoint, &dup_wire, &policy)
        .expect_err("Control 12 (duplicate decl) must fail closed");
    assert_eq!(err12.code, E_DELTA_DUPLICATE_DECL);

    // ------------------------------------------------------------------------
    // Negative Control 13: Wrong consumer-owned expected statement -> E_NOSTD_OPTB_STMT_MISMATCH
    // ------------------------------------------------------------------------
    let mut bad_stmt_policy = DeltaVerifyPolicy::for_target_root("DeltaThm");
    bad_stmt_policy.expected_statement = Some(OptionBNoStdExprAst::Const("WrongProp".to_string()));
    let err13 = kernel
        .verify_binary_delta_export(&checkpoint, &valid_wire, &bad_stmt_policy)
        .expect_err("Control 13 (wrong statement AST) must fail closed");
    assert_eq!(err13.code, E_NOSTD_OPTB_STMT_MISMATCH);

    // ------------------------------------------------------------------------
    // Negative Control 14: Header magic, version, and flags guards
    // ------------------------------------------------------------------------
    let mut bad_magic = valid_wire.clone();
    bad_magic[0] = b'X';
    assert_eq!(
        decode_binary_delta_export(&bad_magic).unwrap_err().code,
        E_DELTA_INVALID_MAGIC
    );

    let mut bad_ver = valid_wire.clone();
    bad_ver[4..6].copy_from_slice(&2u16.to_le_bytes());
    seal_nld1_payload_digest(&mut bad_ver).expect("reseal bad ver");
    assert_eq!(
        decode_binary_delta_export(&bad_ver).unwrap_err().code,
        E_DELTA_UNSUPPORTED_VERSION
    );

    let mut bad_flags = valid_wire.clone();
    bad_flags[6..8].copy_from_slice(&1u16.to_le_bytes());
    seal_nld1_payload_digest(&mut bad_flags).expect("reseal bad flags");
    assert_eq!(
        decode_binary_delta_export(&bad_flags).unwrap_err().code,
        E_DELTA_INVALID_FLAGS
    );

    assert_eq!(
        decode_binary_delta_export(&valid_wire[..NLD1_HEADER_BYTES - 1])
            .unwrap_err()
            .code,
        E_DELTA_TRUNCATED
    );

    // ------------------------------------------------------------------------
    // Negative Control 15 (P0-1): Forged permitted axiom `Classical.choice : ∀ (P : Prop), P`
    // MUST fail closed in BOTH `verify_binary_delta_export` (`E_DELTA_FORBIDDEN_AXIOM`) AND
    // `check_export_dag_kernel` (`E_KERNEL_FORBIDDEN_AXIOM`)!
    // ------------------------------------------------------------------------
    let forged_choice_ndjson = format!(
        "{base_ndjson}\
{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"Classical\"}}}}\n\
{{\"in\":6,\"str\":{{\"pre\":5,\"str\":\"choice\"}}}}\n\
{{\"in\":7,\"str\":{{\"pre\":0,\"str\":\"forged_false_thm\"}}}}\n\
{{\"ie\":8,\"forallE\":{{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":0}}}}\n\
{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":6,\"type\":8}}}}\n\
{{\"ie\":9,\"const\":{{\"name\":6,\"us\":[]}}}}\n\
{{\"thm\":{{\"levelParams\":[],\"name\":7,\"type\":8,\"value\":9}}}}\n"
    );
    let forged_choice_wire = encode_delta_from_text_export(
        &forged_choice_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode forged Classical.choice wire");
    let err15_delta = kernel
        .verify_binary_delta_export(
            &checkpoint,
            &forged_choice_wire,
            &DeltaVerifyPolicy::for_target_root("forged_false_thm"),
        )
        .expect_err("Control 15a (P0-1 forged Classical.choice in delta) must fail closed");
    assert_eq!(err15_delta.code, E_DELTA_FORBIDDEN_AXIOM);

    let forged_choice_dag =
        ExportDag::parse_ndjson(forged_choice_ndjson.as_bytes(), 1024 * 1024)
            .expect("parse forged Classical.choice dag");
    let err15_full = check_export_dag_kernel(&forged_choice_dag, "forged_false_thm", &limits)
        .expect_err("Control 15b (P0-1 forged Classical.choice in full kernel) must fail closed");
    assert_eq!(err15_full.code, E_KERNEL_FORBIDDEN_AXIOM);

    // Also test forged `propext : ∀ (P : Prop), P` in full kernel & delta.
    let forged_propext_ndjson = format!(
        "{base_ndjson}\
{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"propext\"}}}}\n\
{{\"in\":6,\"str\":{{\"pre\":0,\"str\":\"forged_propext_thm\"}}}}\n\
{{\"ie\":8,\"forallE\":{{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":0}}}}\n\
{{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":5,\"type\":8}}}}\n\
{{\"ie\":9,\"const\":{{\"name\":5,\"us\":[]}}}}\n\
{{\"thm\":{{\"levelParams\":[],\"name\":6,\"type\":8,\"value\":9}}}}\n"
    );
    let forged_propext_wire = encode_delta_from_text_export(
        &forged_propext_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode forged propext wire");
    let err15_propext = kernel
        .verify_binary_delta_export(
            &checkpoint,
            &forged_propext_wire,
            &DeltaVerifyPolicy::for_target_root("forged_propext_thm"),
        )
        .expect_err("Control 15c (P0-1 forged propext in delta) must fail closed");
    assert_eq!(err15_propext.code, E_DELTA_FORBIDDEN_AXIOM);

    // ------------------------------------------------------------------------
    // Negative Control 16 (P0-2): Unpinned empty `inductive Nat : Prop where` + `theorem t : Nat := 0`
    // and empty `inductive String : Prop where` + `theorem s : String := "pwn"` MUST fail closed
    // with `E_KERNEL_INVALID_IND` in BOTH `verify_binary_delta_export` AND `check_export_dag_kernel`!
    // ------------------------------------------------------------------------
    let forged_nat_ndjson = format!(
        "{base_ndjson}\
{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"Nat\"}}}}\n\
{{\"in\":6,\"str\":{{\"pre\":0,\"str\":\"forged_nat_zero\"}}}}\n\
{{\"ie\":8,\"const\":{{\"name\":5,\"us\":[]}}}}\n\
{{\"ie\":9,\"natVal\":\"0\"}}\n\
{{\"inductive\":{{\"types\":[{{\"name\":5,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[5],\"ctors\":[],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}}],\"ctors\":[],\"recs\":[]}}}}\n\
{{\"thm\":{{\"levelParams\":[],\"name\":6,\"type\":8,\"value\":9}}}}\n"
    );
    let forged_nat_wire = encode_delta_from_text_export(
        &forged_nat_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode forged empty Nat delta");
    let err16_nat_delta = kernel
        .verify_binary_delta_export(
            &checkpoint,
            &forged_nat_wire,
            &DeltaVerifyPolicy::for_target_root("forged_nat_zero"),
        )
        .expect_err("Control 16a (P0-2 empty inductive Nat : Prop + lit 0 in delta) must fail closed");
    assert_eq!(err16_nat_delta.code, E_KERNEL_INVALID_IND);

    let forged_nat_dag = ExportDag::parse_ndjson(forged_nat_ndjson.as_bytes(), 1024 * 1024)
        .expect("parse forged empty Nat dag");
    let err16_nat_full = check_export_dag_kernel(&forged_nat_dag, "forged_nat_zero", &limits)
        .expect_err("Control 16b (P0-2 empty inductive Nat : Prop + lit 0 in full kernel) must fail closed");
    assert_eq!(err16_nat_full.code, E_KERNEL_INVALID_IND);

    let forged_str_ndjson = format!(
        "{base_ndjson}\
{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"String\"}}}}\n\
{{\"in\":6,\"str\":{{\"pre\":0,\"str\":\"forged_str_thm\"}}}}\n\
{{\"ie\":8,\"const\":{{\"name\":5,\"us\":[]}}}}\n\
{{\"ie\":9,\"strVal\":\"pwn\"}}\n\
{{\"inductive\":{{\"types\":[{{\"name\":5,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[5],\"ctors\":[],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}}],\"ctors\":[],\"recs\":[]}}}}\n\
{{\"thm\":{{\"levelParams\":[],\"name\":6,\"type\":8,\"value\":9}}}}\n"
    );
    let forged_str_wire = encode_delta_from_text_export(
        &forged_str_ndjson,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode forged empty String delta");
    let err16_str_delta = kernel
        .verify_binary_delta_export(
            &checkpoint,
            &forged_str_wire,
            &DeltaVerifyPolicy::for_target_root("forged_str_thm"),
        )
        .expect_err("Control 16c (P0-2 empty inductive String : Prop + strVal in delta) must fail closed");
    assert_eq!(err16_str_delta.code, E_KERNEL_INVALID_IND);

    let forged_str_dag = ExportDag::parse_ndjson(forged_str_ndjson.as_bytes(), 1024 * 1024)
        .expect("parse forged empty String dag");
    let err16_str_full = check_export_dag_kernel(&forged_str_dag, "forged_str_thm", &limits)
        .expect_err("Control 16d (P0-2 empty inductive String : Prop + strVal in full kernel) must fail closed");
    assert_eq!(err16_str_full.code, E_KERNEL_INVALID_IND);
}

#[test]
fn positive_delta_introducing_genuine_pinned_classical_choice_passes() {
    let tmp = TempDirGuard::create("genuine-choice-delta");

    // Base module intentionally omits `Classical.choice` (uses only `Eq` / `Nat`).
    let base_src = r#"
def baseTwo : Nat := 2
theorem base_two_eq : baseTwo = 2 := rfl
"#;

    // Delta module introduces genuine Lean 4.35 `Classical.choice` on top of base!
    let delta_src = r#"
import ChoiceBase

noncomputable def delta_uses_classical_choice : Nonempty Nat → Nat :=
  fun h => Classical.choice h

theorem delta_choice_thm : (baseTwo = 2) ∧ (delta_uses_classical_choice (Nonempty.intro 0) = delta_uses_classical_choice (Nonempty.intro 0)) :=
  ⟨base_two_eq, rfl⟩
"#;

    compile_lean435_module(&tmp.0, "ChoiceBase", base_src);
    compile_lean435_module(&tmp.0, "ChoiceDelta", delta_src);

    let base_ndjson = export_lean435_roots(&tmp.0, "ChoiceBase", &["base_two_eq"]);
    let full_ndjson = export_lean435_roots(&tmp.0, "ChoiceDelta", &["delta_choice_thm"]);
    let full_str = std::str::from_utf8(&full_ndjson).expect("utf8");

    let kernel = NoStdLeanKernel::new();
    let limits = KernelCheckLimits::default_nostd();
    let checkpoint = kernel
        .checkpoint_base_env(
            &base_ndjson,
            BaseCheckpointRoots::AllDeclsInDag,
            16 * 1024 * 1024,
            &limits,
        )
        .expect("checkpoint ChoiceBase");
    assert!(
        !checkpoint.base_decl_names().contains("Classical.choice"),
        "ChoiceBase must omit Classical.choice"
    );

    let delta_wire = encode_delta_from_text_export(
        full_str,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .expect("encode genuine Classical.choice delta");
    let report = kernel
        .verify_binary_delta_export(
            &checkpoint,
            &delta_wire,
            &DeltaVerifyPolicy::for_target_root("delta_choice_thm"),
        )
        .expect("genuine pinned Lean 4.35 Classical.choice in delta MUST pass");
    assert!(
        report.axioms_used().iter().any(|a| a == "Classical.choice"),
        "report must record Classical.choice"
    );
}
