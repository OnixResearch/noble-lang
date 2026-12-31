#![forbid(unsafe_code)]
//! End-to-end integration tests for Noble v1.3.0 Track A (`NobleNativeRefineExt6`):
//! (a) Live Lean 4.35 Ext6 decoded bounded linear loop & disjoint-slice buffer `ProofAdmitted`
//!     through `noble ucm prove --auto` + Gate 17 (`verify_npkg_v3_embed_admitted`),
//!     plus honest `IntegrityAdmitted` fallback for un-decoded kernels;
//! (b) Arbitrary-depth (depth-5) acyclic DAG `call_sw` composition (`MAX_SYNTH_CALL_DEPTH == 64`,
//!     `arbitrary_dag_ext6`) + cycle rejection (`E_SYNTH_CALL_CYCLE`) + depth > 64 rejection;
//! (c) Live Z3 counterexample extraction (`Z3LoopHintVerification`, `Vec<(String, i64)>`) on buggy
//!     loop invariant, overlapping `split_mut`, and out-of-bounds buffer slice contracts;
//! (d) Spoofed `NobleNativeRefineExt6.olean` base-pin fail-closed rejection
//!     (`E_EXT6_BASE_PIN_MISMATCH`), never silently demoting to `IntegrityAdmitted`;
//! (e) O(1) `ByteArrayRef` delta verification via `#![no_std]`
//!     `NoStdLeanKernel::verify_binary_delta_export_with_bytearray_ref` + 1-bit tamper rejection.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_store_core::core::Blake3Hex32;
use noble_tools::native_refine_cli::{
    elaborate_and_export_ext6_behavioral_nld1, generate_ext6_behavioral_certificate,
    generate_ext6_bytearray_ref_certificate, validate_ext6_dag_call_sw,
    verify_ext6_bytearray_ref_nld1_o1, Ext6BehavioralCertKind, Ext6DagCallNodeInput,
    BOUND_SYNTHESIS_MODE_ARBITRARY_DAG_EXT6, COMPOSED_EXT6_DAG_REPORT_SCHEMA,
    E_EXT6_BASE_PIN_MISMATCH, E_EXT6_BYTEARRAY_REF_VERIFY_FAILED, E_SYNTH_CALL_CYCLE,
    E_SYNTH_CALL_DEPTH_EXCEEDED, MAX_SYNTH_CALL_DEPTH, NOBLE_LEAN_OLEAN_DIR_ENV,
};
use noble_tools::ucm_prove_test_cli::{
    DEFAULT_UCM_PROVE_AUTO_CHECKER_ID, DEFAULT_UCM_PROVE_BEHAVIORAL_EXT6_CHECKER_ID,
    E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED, UCM_PROVE_SCHEMA_V1,
};
use noble_tools::z3_contract_oracle::{
    parse_contract_spec_block, verify_buffer_slice_contract_with_z3,
    verify_loop_hint_with_counterexample, verify_split_mut_contract_with_z3, BufferSliceAccessSpec,
    SplitMutContractSpec, Z3ContractKind, Z3OracleConfig, Z3_LOOP_HINT_VERIFICATION_SCHEMA,
};
use serde_json::Value;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(prefix: &str) -> Self {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-ext6-e2e-{prefix}-{}-{id}",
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

fn resolve_test_ext6_olean_dir() -> Option<PathBuf> {
    std::env::var_os("NOBLE_EXT6_TEST_OLEAN_DIR")
        .or_else(|| std::env::var_os(NOBLE_LEAN_OLEAN_DIR_ENV))
        .map(PathBuf::from)
        .filter(|p| p.join("NobleNativeRefineExt6.olean").is_file())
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

fn run_ucm_err_stderr(args: &[&str]) -> String {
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

const LINEAR_LOOP_NSSA: &str = "\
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

const BUF_COPY_NSSA: &str = "\
@pre readable_const 0 64
@pre writable_const 1 64
fn buf_copy_u64(buf.u8 %src, buf.u8 %dst) -> i64 {
  %z = const 0
  %v = buf.load.u64 %src, %z
  buf.store.u64 %dst, %z, %v
  ret %v
}
";

const BUF_COPY_OFFSET8_NSSA: &str = "\
@pre readable_const 0 64
@pre writable_const 1 64
fn buf_copy_u64_off8(buf.u8 %src, buf.u8 %dst) -> i64 {
  %off = const 8
  %v = buf.load.u64 %src, %off
  buf.store.u64 %dst, %off, %v
  ret %v
}
";

const BUF_UNDECLARED_PRE_NSSA: &str = "\
fn buf_undeclared(buf.u8 %src, buf.u8 %dst) -> i64 {
  %z = const 0
  %v = buf.load.u64 %src, %z
  buf.store.u64 %dst, %z, %v
  ret %v
}
";

const BUF_WRITE_READONLY_NSSA: &str = "\
@pre readable_const 0 64
@pre readable_const 1 64
fn buf_write_ro(buf.u8 %src, buf.u8 %dst) -> i64 {
  %z = const 0
  %v = buf.load.u64 %src, %z
  buf.store.u64 %dst, %z, %v
  ret %v
}
";

const BUF_OOB_STORE_NSSA: &str = "\
@pre readable_const 0 64
@pre writable_const 1 12
fn buf_oob_store(buf.u8 %src, buf.u8 %dst) -> i64 {
  %off = const 8
  %v = buf.load.u64 %src, %off
  buf.store.u64 %dst, %off, %v
  ret %v
}
";

const UNSUPPORTED_NONLINEAR_LOOP_NSSA: &str = "\
fn nonlinear_loop(%x: i64) -> i64 {
  %n = const 4
  %acc = i64.add %x, %x
  for %i in 0..%n {
    %acc = i64.mul %acc, %x
  }
  ret %acc
}
";

// ============================================================================
// (b) Arbitrary Depth-5 DAG call_sw Composition + Cycle & Depth>64 Rejection
// ============================================================================

#[test]
fn ext6_arbitrary_depth5_dag_call_sw_and_cycle_rejection() {
    assert_eq!(MAX_SYNTH_CALL_DEPTH, 64);

    // Depth-5 linear chain matching `witnessExt6DagDepth5` in `NobleNativeRefineExt6.lean`.
    let depth5_nodes = vec![
        Ext6DagCallNodeInput {
            node_id: 0,
            name: "leaf_0".to_string(),
            callees: vec![],
            local_frame_bytes: 0,
            local_step_slope: 2,
            local_step_offset: 3,
            callee_saved_preserved: true,
            frame_preserved: true,
        },
        Ext6DagCallNodeInput {
            node_id: 1,
            name: "mid_1".to_string(),
            callees: vec![0],
            local_frame_bytes: 8,
            local_step_slope: 1,
            local_step_offset: 2,
            callee_saved_preserved: true,
            frame_preserved: true,
        },
        Ext6DagCallNodeInput {
            node_id: 2,
            name: "mid_2".to_string(),
            callees: vec![1],
            local_frame_bytes: 8,
            local_step_slope: 1,
            local_step_offset: 2,
            callee_saved_preserved: true,
            frame_preserved: true,
        },
        Ext6DagCallNodeInput {
            node_id: 3,
            name: "mid_3".to_string(),
            callees: vec![2],
            local_frame_bytes: 8,
            local_step_slope: 1,
            local_step_offset: 2,
            callee_saved_preserved: true,
            frame_preserved: true,
        },
        Ext6DagCallNodeInput {
            node_id: 4,
            name: "mid_4".to_string(),
            callees: vec![3],
            local_frame_bytes: 8,
            local_step_slope: 1,
            local_step_offset: 2,
            callee_saved_preserved: true,
            frame_preserved: true,
        },
        Ext6DagCallNodeInput {
            node_id: 5,
            name: "top_5".to_string(),
            callees: vec![4],
            local_frame_bytes: 8,
            local_step_slope: 1,
            local_step_offset: 2,
            callee_saved_preserved: true,
            frame_preserved: true,
        },
    ];

    let report = validate_ext6_dag_call_sw(&depth5_nodes, 5, 7, 23, 80)
        .expect("depth-5 acyclic DAG must validate");
    assert_eq!(report.schema(), COMPOSED_EXT6_DAG_REPORT_SCHEMA);
    assert_eq!(
        report.bound_synthesis_mode(),
        BOUND_SYNTHESIS_MODE_ARBITRARY_DAG_EXT6
    );
    assert!(!report.admitted());
    assert!(!report.execution_admitted());
    assert!(report.acyclic_verified());
    assert_eq!(report.dag_depth(), 5);
    assert_eq!(report.composed_step_slope(), 7);
    assert_eq!(report.composed_step_offset(), 23);
    assert_eq!(report.composed_peak_stack_bytes(), 80);

    // Negative control 1: 3-node cycle `0 -> 1 -> 2 -> 0` MUST fail closed with E_SYNTH_CALL_CYCLE.
    let cyclic_nodes = vec![
        Ext6DagCallNodeInput {
            node_id: 0,
            name: "c0".to_string(),
            callees: vec![1],
            local_frame_bytes: 8,
            local_step_slope: 1,
            local_step_offset: 2,
            callee_saved_preserved: true,
            frame_preserved: true,
        },
        Ext6DagCallNodeInput {
            node_id: 1,
            name: "c1".to_string(),
            callees: vec![2],
            local_frame_bytes: 8,
            local_step_slope: 1,
            local_step_offset: 2,
            callee_saved_preserved: true,
            frame_preserved: true,
        },
        Ext6DagCallNodeInput {
            node_id: 2,
            name: "c2".to_string(),
            callees: vec![0],
            local_frame_bytes: 8,
            local_step_slope: 1,
            local_step_offset: 2,
            callee_saved_preserved: true,
            frame_preserved: true,
        },
    ];
    let cyc_err =
        validate_ext6_dag_call_sw(&cyclic_nodes, 0, 100, 100, 4096).expect_err("cycle rejected");
    assert_eq!(cyc_err.code, E_SYNTH_CALL_CYCLE);

    // Negative control 2: self-loop `0 -> 0` MUST fail closed with E_SYNTH_CALL_CYCLE.
    let self_loop = vec![Ext6DagCallNodeInput {
        node_id: 0,
        name: "self_rec".to_string(),
        callees: vec![0],
        local_frame_bytes: 8,
        local_step_slope: 1,
        local_step_offset: 2,
        callee_saved_preserved: true,
        frame_preserved: true,
    }];
    let self_err =
        validate_ext6_dag_call_sw(&self_loop, 0, 100, 100, 4096).expect_err("self-loop rejected");
    assert_eq!(self_err.code, E_SYNTH_CALL_CYCLE);

    // Negative control 3: depth 65 (> MAX_SYNTH_CALL_DEPTH=64) MUST fail closed.
    let mut deep_chain = Vec::new();
    for i in 0u32..=65u32 {
        deep_chain.push(Ext6DagCallNodeInput {
            node_id: i,
            name: format!("d_{i}"),
            callees: if i == 0 { vec![] } else { vec![i - 1] },
            local_frame_bytes: if i == 0 { 0 } else { 8 },
            local_step_slope: 0,
            local_step_offset: 1,
            callee_saved_preserved: true,
            frame_preserved: true,
        });
    }
    let depth_err = validate_ext6_dag_call_sw(&deep_chain, 65, 1000, 1000, 65536)
        .expect_err("depth 65 rejected");
    assert_eq!(depth_err.code, E_SYNTH_CALL_DEPTH_EXCEEDED);
}

// ============================================================================
// (c) Live Z3 Counterexample Extraction on Buggy Loop, split_mut, and Buffer
// ============================================================================

#[test]
fn ext6_z3_counterexample_extraction_loop_split_mut_and_buffer() {
    let cfg = Z3OracleConfig::new();

    // 1. Buggy loop invariant: step is 7, trips = 8, init = 10, but @invariant claims
    //    `%acc == 9 * %i + 10` (wrong slope -> inductive step refuted by Z3 with concrete counterexample!).
    let buggy_loop_spec = parse_contract_spec_block(
        "\
@invariant %acc == 9 * %i + 10
fn buggy_loop(%unused: u64) -> u64 {
  %n = const 8
  %step = const 7
  let mut %acc = 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
",
    )
    .expect("parse buggy loop spec");

    let loop_cex = verify_loop_hint_with_counterexample(&buggy_loop_spec, &cfg)
        .expect("run live Z3 loop counterexample check");
    assert_eq!(loop_cex.schema(), Z3_LOOP_HINT_VERIFICATION_SCHEMA);
    assert_eq!(loop_cex.contract_kind(), Z3ContractKind::BoundedLinearLoop);
    assert!(!loop_cex.trusted());
    assert!(!loop_cex.admitted());
    assert!(!loop_cex.execution_admitted());
    assert!(
        !loop_cex.verified_unsat(),
        "buggy loop invariant MUST NOT verify"
    );
    assert!(
        !loop_cex.counterexample_bindings().is_empty(),
        "buggy loop invariant MUST produce concrete counterexample bindings"
    );

    // 2. Overlapping `split_mut` write (`left_write_off=60, width=8` crossing `split_at=64` into
    //    right slice `[0x1040, 0x1080)`) MUST fail and return exact counterexample bindings!
    let overlap_res = verify_split_mut_contract_with_z3(
        &SplitMutContractSpec {
            fn_name: "overlap_split_mut".to_string(),
            parent_base: 0x1000,
            parent_len: 128,
            split_at: 64,
            left_write_off: 60,
            left_write_width: 8,
            right_read_off: 0,
            right_read_width: 8,
        },
        &cfg,
    )
    .expect("run live Z3 split_mut overlap check");
    assert_eq!(
        overlap_res.contract_kind(),
        Z3ContractKind::SplitMutDisjointContract
    );
    assert!(
        !overlap_res.verified_unsat(),
        "overlapping split_mut MUST fail"
    );
    assert!(!overlap_res.trusted());
    assert!(!overlap_res.admitted());
    assert!(
        !overlap_res.counterexample_bindings().is_empty(),
        "overlapping split_mut MUST yield counterexample bindings"
    );
    assert!(
        overlap_res
            .counterexample_bindings()
            .iter()
            .any(|(k, v)| k == "left_off" && *v == 60),
        "expected left_off=60 in counterexample, got: {:?}",
        overlap_res.counterexample_bindings()
    );

    // Disjoint `split_mut` (`left=[0..+8)` within `[0..64)`, `right=[0..+8)` within `[64..128)`)
    // MUST return UNSAT (verified).
    let disjoint_res = verify_split_mut_contract_with_z3(
        &SplitMutContractSpec {
            fn_name: "disjoint_split_mut".to_string(),
            parent_base: 0x1000,
            parent_len: 128,
            split_at: 64,
            left_write_off: 0,
            left_write_width: 8,
            right_read_off: 0,
            right_read_width: 8,
        },
        &cfg,
    )
    .expect("run live Z3 split_mut disjoint check");
    assert!(disjoint_res.verified_unsat());
    assert!(disjoint_res.counterexample_bindings().is_empty());

    // 3. Audit2-M4 regression: 64-bit address wrap in `split_mut` (`parent_base = u64::MAX - 10`,
    //    `parent_len = 128`) MUST be caught by `bad_wrap` with a concrete counterexample!
    let wrap_res = verify_split_mut_contract_with_z3(
        &SplitMutContractSpec {
            fn_name: "wrap_split_mut".to_string(),
            parent_base: u64::MAX - 10,
            parent_len: 128,
            split_at: 64,
            left_write_off: 0,
            left_write_width: 8,
            right_read_off: 0,
            right_read_width: 8,
        },
        &cfg,
    )
    .expect("run live Z3 split_mut 64-bit wrap check");
    assert_eq!(
        wrap_res.contract_kind(),
        Z3ContractKind::SplitMutDisjointContract
    );
    assert!(
        !wrap_res.verified_unsat(),
        "64-bit wrapping parent_base + parent_len MUST fail closed"
    );
    assert!(!wrap_res.trusted());
    assert!(!wrap_res.admitted());
    assert!(
        !wrap_res.counterexample_bindings().is_empty(),
        "64-bit wrap MUST yield concrete counterexample bindings"
    );
    assert_eq!(
        wrap_res.counterexample_u64().get("parent_base"),
        Some(&(u64::MAX - 10))
    );
    assert_eq!(wrap_res.counterexample_u64().get("parent_len"), Some(&128));

    // 4. Out-of-bounds buffer slice write (`offset=60`, `width=8`, `slice_len=64`) MUST produce
    //    concrete counterexample bindings.
    let oob_res = verify_buffer_slice_contract_with_z3(
        &BufferSliceAccessSpec {
            fn_name: "oob_buf_write".to_string(),
            slice_base: 0x1000,
            slice_len: 64,
            access_off: 60,
            access_width: 8,
            is_write: true,
            slice_writable: true,
        },
        &cfg,
    )
    .expect("run live Z3 buffer OOB check");
    assert_eq!(oob_res.contract_kind(), Z3ContractKind::BufferSliceContract);
    assert!(!oob_res.verified_unsat());
    assert!(!oob_res.counterexample_bindings().is_empty());
}

// ============================================================================
// (a) Live Lean 4.35 Ext6 Decoded Loop & Buffer ProofAdmitted E2E
// ============================================================================

#[test]
fn ext6_live_lean435_decoded_loop_and_buf_promote_to_proof_admitted() {
    let Some(olean_dir) = resolve_test_ext6_olean_dir() else {
        panic!(
            "NOBLE_EXT6_TEST_OLEAN_DIR or {NOBLE_LEAN_OLEAN_DIR_ENV} with NobleNativeRefineExt6.olean must be set"
        );
    };
    let olean_s = olean_dir.to_str().expect("utf8 olean_dir");
    let dir = TempDirGuard::create("ext6_proof_admitted");
    let store_dir = dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8 store");
    let loop_path = dir.path().join("linear_loop.nssa");
    let buf_path = dir.path().join("buf_copy_u64.nssa");
    let buf_off8_path = dir.path().join("buf_copy_u64_off8.nssa");
    let unsup_path = dir.path().join("nonlinear_loop.nssa");

    fs::write(&loop_path, LINEAR_LOOP_NSSA).expect("write linear_loop.nssa");
    fs::write(&buf_path, BUF_COPY_NSSA).expect("write buf_copy_u64.nssa");
    fs::write(&buf_off8_path, BUF_COPY_OFFSET8_NSSA).expect("write buf_copy_u64_off8.nssa");
    fs::write(&unsup_path, UNSUPPORTED_NONLINEAR_LOOP_NSSA).expect("write nonlinear_loop.nssa");

    let spec_loop = Blake3Hex32::of_bytes(b"spec:ext6_auto_linear_loop").to_hex();
    let spec_buf = Blake3Hex32::of_bytes(b"spec:ext6_auto_buf_copy_u64").to_hex();
    let spec_buf_off8 = Blake3Hex32::of_bytes(b"spec:ext6_auto_buf_copy_u64_off8").to_hex();
    let spec_unsup = Blake3Hex32::of_bytes(b"spec:ext6_auto_nonlinear_loop").to_hex();

    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    for (path, alias, spec_id) in [
        (&loop_path, "math.ext6_loop", &spec_loop),
        (&buf_path, "mem.ext6_buf_copy", &spec_buf),
        (&buf_off8_path, "mem.ext6_buf_copy_off8", &spec_buf_off8),
        (&unsup_path, "math.ext6_nonlinear", &spec_unsup),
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

    // 1. Bounded linear loop -> live Lean 4.35 Ext6DecodedLoopCert + O(1) ByteArrayRef + Gate 17
    //    -> genuine `ProofAdmitted` with exact finite step_bound = 47!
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
    assert_eq!(proved_loop["auth_mode"], "auto_keyless_behavioral_proof");
    assert_eq!(proved_loop["code_binding_only"], false);
    assert_eq!(proved_loop["behavioral_proof_discharged"], true);
    assert_eq!(proved_loop["live_nostd_kernel_replayed"], true);
    assert_eq!(proved_loop["pareto_admitted_to_frontier"], true);
    assert_eq!(proved_loop["execution_admitted"], false);
    assert_eq!(
        proved_loop["checker_id"],
        DEFAULT_UCM_PROVE_BEHAVIORAL_EXT6_CHECKER_ID
    );
    assert_eq!(proved_loop["step_bound"].as_u64(), Some(47));
    assert_eq!(
        proved_loop["behavioral_cert_kind"]["kind"],
        "decoded_bounded_loop_ext6"
    );
    assert_eq!(proved_loop["behavioral_cert_kind"]["trip_count"], 8);
    assert_eq!(proved_loop["behavioral_cert_kind"]["post_target"], 66);
    assert_eq!(proved_loop["bytearray_ref_o1_verified"], true);
    assert!(
        proved_loop["bytearray_ref_cic_steps"]
            .as_u64()
            .expect("bytearray_ref_cic_steps")
            > 0
    );

    // 2. Disjoint-slice buffer load/store kernel -> live Lean 4.35 Ext6BufKernelCert + Gate 17
    //    -> genuine `ProofAdmitted` with exact finite step_bound = 6!
    let proved_buf = run_ucm_json_ok(&[
        "prove",
        "mem.ext6_buf_copy",
        "--store",
        store_s,
        "--auto",
        "--lean-olean-dir",
        olean_s,
        "--require-proof-admitted",
        "--json",
    ]);
    assert_eq!(proved_buf["ok"], true);
    assert_eq!(proved_buf["pareto_admission_tier"], "proof_admitted");
    assert_eq!(proved_buf["behavioral_proof_discharged"], true);
    assert_eq!(proved_buf["step_bound"].as_u64(), Some(6));
    assert_eq!(
        proved_buf["behavioral_cert_kind"]["kind"],
        "decoded_buf_kernel_ext6"
    );
    assert_eq!(proved_buf["bytearray_ref_o1_verified"], true);

    // 2b. Audit2-H1 regression: Non-zero `u64` byte offset (offset `8`) MUST match exact x86-64
    //     byte-offset lowering (`[base + 8]`, NOT `[base + 64]`) and promote to `ProofAdmitted`!
    let proved_buf_off8 = run_ucm_json_ok(&[
        "prove",
        "mem.ext6_buf_copy_off8",
        "--store",
        store_s,
        "--auto",
        "--lean-olean-dir",
        olean_s,
        "--require-proof-admitted",
        "--json",
    ]);
    assert_eq!(proved_buf_off8["ok"], true);
    assert_eq!(proved_buf_off8["pareto_admission_tier"], "proof_admitted");
    assert_eq!(proved_buf_off8["behavioral_proof_discharged"], true);
    assert_eq!(
        proved_buf_off8["behavioral_cert_kind"]["kind"],
        "decoded_buf_kernel_ext6"
    );
    assert!(
        proved_buf_off8["step_bound"]
            .as_u64()
            .expect("finite step_bound")
            < u64::MAX
    );

    // 2c. Audit2-H1 negative controls: undeclared buffer (missing `@pre`), write to `@pre readable_const`,
    //     and out-of-declared-`@pre`-bounds `u64` store MUST all fail closed!
    for (label, nssa, fn_name) in [
        ("undeclared_pre", BUF_UNDECLARED_PRE_NSSA, "buf_undeclared"),
        ("write_readonly", BUF_WRITE_READONLY_NSSA, "buf_write_ro"),
        ("oob_store", BUF_OOB_STORE_NSSA, "buf_oob_store"),
    ] {
        let compiled =
            compile_store_world_ssa_regalloc(nssa, Some(fn_name)).expect("compile neg buf kernel");
        let err = generate_ext6_behavioral_certificate(nssa, &compiled.text_bytes, None)
            .expect_err(&format!("{label} MUST fail closed"));
        assert!(
            !err.message.is_empty(),
            "{label} error message must be non-empty"
        );
    }

    // 3. Un-decoded / nonlinear loop MUST still route honestly to `IntegrityAdmitted`
    //    (step_bound = u64::MAX) and fail closed with `--require-proof-admitted`!
    let req_err = run_ucm_err_stderr(&[
        "prove",
        "math.ext6_nonlinear",
        "--store",
        store_s,
        "--auto",
        "--lean-olean-dir",
        olean_s,
        "--require-proof-admitted",
        "--json",
    ]);
    assert!(
        req_err.contains(E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED),
        "expected {E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED}, got: {req_err}"
    );
    let fallback_unsup = run_ucm_json_ok(&[
        "prove",
        "math.ext6_nonlinear",
        "--store",
        store_s,
        "--auto",
        "--lean-olean-dir",
        olean_s,
        "--json",
    ]);
    assert_eq!(
        fallback_unsup["pareto_admission_tier"],
        "integrity_admitted"
    );
    assert_eq!(fallback_unsup["behavioral_proof_discharged"], false);
    assert_eq!(fallback_unsup["step_bound"].as_u64(), Some(u64::MAX));
    assert_eq!(
        fallback_unsup["checker_id"],
        DEFAULT_UCM_PROVE_AUTO_CHECKER_ID
    );
}

// ============================================================================
// (d) Spoofed NobleNativeRefineExt6.olean Base-Pin Fail-Closed Rejection
// ============================================================================

#[test]
fn ext6_spoofed_base_pin_fails_closed() {
    let Some(real_olean_dir) = resolve_test_ext6_olean_dir() else {
        panic!(
            "NOBLE_EXT6_TEST_OLEAN_DIR or {NOBLE_LEAN_OLEAN_DIR_ENV} with NobleNativeRefineExt6.olean must be set"
        );
    };
    let lean_bin_dir = std::env::var_os("NOBLE_LEAN_BIN_DIR")
        .map(PathBuf::from)
        .expect("NOBLE_LEAN_BIN_DIR must be set for spoofed olean test");

    // Compile a malicious/spoofed `NobleNativeRefineExt6.olean` whose `ext6DecodedLoopCert_of_validate`
    // is a trivial dummy definition (`True`), matching the exact same root names so `leanexport`
    // succeeds — proving that `PINNED_EXT6_MEANING_BLAKE3` catches it fail-closed!
    let spoof_dir = TempDirGuard::create("spoof_ext6_olean");
    let spoof_lean = spoof_dir.path().join("NobleNativeRefineExt6.lean");
    let spoof_olean = spoof_dir.path().join("NobleNativeRefineExt6.olean");
    fs::write(
        &spoof_lean,
        "\
namespace NobleNativeExt6
def Ext6DecodedLoopSpec := Nat
def Ext6DecodedLoopCert (_ : List (List UInt8)) (_ : Ext6DecodedLoopSpec) : Prop := True
theorem ext6DecodedLoopCert_of_validate (c : List (List UInt8)) (s : Ext6DecodedLoopSpec) :
    Ext6DecodedLoopCert c s := trivial
end NobleNativeExt6
",
    )
    .expect("write spoof NobleNativeRefineExt6.lean");

    let compile_out = Command::new(lean_bin_dir.join("lean"))
        .arg("-R")
        .arg(spoof_dir.path())
        .arg("-o")
        .arg(&spoof_olean)
        .arg(&spoof_lean)
        .output()
        .expect("compile spoofed NobleNativeRefineExt6.lean");
    assert!(
        compile_out.status.success(),
        "failed compiling spoofed Ext6 olean: {}",
        String::from_utf8_lossy(&compile_out.stderr)
    );

    let compiled =
        compile_store_world_ssa_regalloc(LINEAR_LOOP_NSSA, Some("linear_loop")).expect("compile");
    let plan = generate_ext6_behavioral_certificate(LINEAR_LOOP_NSSA, &compiled.text_bytes, None)
        .expect("plan")
        .expect("Ext6 loop plan");
    assert!(matches!(
        plan.cert_kind(),
        Ext6BehavioralCertKind::DecodedBoundedLoopExt6 {
            init_const: 10,
            step_const: 7,
            trip_count: 8,
            post_target: 66,
            iter_reg: _,
            acc_reg: _,
            head_pc: _,
            exit_pc: _,
            code_len_bytes: _,
        }
    ));

    // Direct API MUST reject spoofed olean with E_EXT6_BASE_PIN_MISMATCH.
    let err = elaborate_and_export_ext6_behavioral_nld1(&plan, Some(spoof_dir.path()))
        .expect_err("spoofed NobleNativeRefineExt6.olean MUST be rejected");
    assert_eq!(
        err.code, E_EXT6_BASE_PIN_MISMATCH,
        "expected {E_EXT6_BASE_PIN_MISMATCH}, got {}: {}",
        err.code, err.message
    );

    // End-to-end `noble ucm prove --auto` MUST ALSO hard-fail (NEVER silently demote to IntegrityAdmitted!).
    let store_dir = spoof_dir.path().join("store");
    let store_s = store_dir.to_str().expect("utf8");
    let loop_path = spoof_dir.path().join("loop.nssa");
    fs::write(&loop_path, LINEAR_LOOP_NSSA).expect("write loop.nssa");
    let spec_id = Blake3Hex32::of_bytes(b"spec:ext6_spoof_test").to_hex();
    let _ = run_ucm_json_ok(&["init", "--store", store_s, "--json"]);
    let _ = run_ucm_json_ok(&[
        "add",
        loop_path.to_str().expect("utf8"),
        "--as",
        "math.spoof_loop",
        "--store",
        store_s,
        "--spec-id",
        &spec_id,
        "--json",
    ]);
    let cli_err = run_ucm_err_stderr(&[
        "prove",
        "math.spoof_loop",
        "--store",
        store_s,
        "--auto",
        "--lean-olean-dir",
        spoof_dir.path().to_str().expect("utf8"),
        "--json",
    ]);
    assert!(
        cli_err.contains(E_EXT6_BASE_PIN_MISMATCH),
        "spoofed olean in `ucm prove --auto` MUST fail closed with {E_EXT6_BASE_PIN_MISMATCH}, got: {cli_err}"
    );
    let _ = real_olean_dir;
}

// ============================================================================
// (e) O(1) ByteArrayRef Delta Verification + 1-Bit Tamper Fail-Closed Rejection
// ============================================================================

#[test]
fn ext6_bytearray_ref_o1_delta_verification_and_tamper_rejection() {
    let Some(olean_dir) = resolve_test_ext6_olean_dir() else {
        panic!(
            "NOBLE_EXT6_TEST_OLEAN_DIR or {NOBLE_LEAN_OLEAN_DIR_ENV} with NobleNativeRefineExt6.olean must be set"
        );
    };
    let compiled =
        compile_store_world_ssa_regalloc(LINEAR_LOOP_NSSA, Some("linear_loop")).expect("compile");
    let plan = generate_ext6_bytearray_ref_certificate(
        "linear_loop",
        "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
        &compiled.text_bytes,
        47,
        "x86_64-ext6-decoded-loop",
    )
    .expect("generate ByteArrayRef plan");

    let report = verify_ext6_bytearray_ref_nld1_o1(&plan, &compiled.text_bytes, Some(&olean_dir))
        .expect("O(1) ByteArrayRef delta must verify");
    assert_eq!(report.code_len_bytes(), compiled.text_bytes.len());
    assert_eq!(report.step_bound(), 47);
    assert_eq!(report.profile_tag(), "x86_64-ext6-decoded-loop");
    assert!(report.cic_steps() > 0);

    // Verify O(1) scaling: verify a 16 KiB payload and assert identical CIC step count order!
    let big_code = vec![0x90u8; 16 * 1024];
    let big_plan = generate_ext6_bytearray_ref_certificate(
        "big_kernel",
        "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210",
        &big_code,
        16384,
        "x86_64-avx2-swar4",
    )
    .expect("generate big ByteArrayRef plan");
    let big_report = verify_ext6_bytearray_ref_nld1_o1(&big_plan, &big_code, Some(&olean_dir))
        .expect("16 KiB O(1) ByteArrayRef delta must verify");
    assert_eq!(big_report.code_len_bytes(), big_code.len());
    // Constant-time in code length: CIC steps for 16 KiB vs 38 B are within a tiny constant factor!
    assert!(
        big_report.cic_steps() <= report.cic_steps().saturating_mul(2),
        "ByteArrayRef verification must be O(1) in code size (38B={} steps, 16KiB={} steps)",
        report.cic_steps(),
        big_report.cic_steps()
    );

    // Negative control: 1-bit flip in actual code bytes MUST fail closed!
    let mut tampered = compiled.text_bytes.clone();
    tampered[0] ^= 0x01;
    let tamper_err = verify_ext6_bytearray_ref_nld1_o1(&plan, &tampered, Some(&olean_dir))
        .expect_err("1-bit tampered code bytes MUST be rejected by ByteArrayRef verifier");
    assert_eq!(tamper_err.code, E_EXT6_BYTEARRAY_REF_VERIFY_FAILED);

    // Audit2-M2 negative controls:
    // 1. O(1) ByteArrayRef cert MUST stay strictly blocked from `ProofAdmitted`
    //    (`refines_exact_machine_bytes() == false`).
    assert!(!plan.refines_exact_machine_bytes());
    // 2. Arbitrary/unknown profile_tag MUST fail closed.
    let bad_prof = generate_ext6_bytearray_ref_certificate(
        "linear_loop",
        "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
        &compiled.text_bytes,
        47,
        "arbitrary-untrusted-profile",
    )
    .expect_err("unknown profile_tag MUST be rejected");
    assert_eq!(bad_prof.code, E_EXT6_BYTEARRAY_REF_VERIFY_FAILED);
    // 3. Unconstrained/excessive step_bound (> code_len * 1024 + 64) MUST fail closed.
    let bad_bound = generate_ext6_bytearray_ref_certificate(
        "linear_loop",
        "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
        &compiled.text_bytes,
        (compiled.text_bytes.len() as u64) * 1024 + 65,
        "x86_64-ext6-decoded-loop",
    )
    .expect_err("excessive unconstrained step_bound MUST be rejected");
    assert_eq!(bad_bound.code, E_EXT6_BYTEARRAY_REF_VERIFY_FAILED);
}
