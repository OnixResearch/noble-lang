#![forbid(unsafe_code)]
//! A6 (`plain-way` `--no-memo --no-fastpath`) & D9 (`UnfoldObserver` Verdict-Invariance)
//! Differential CI Gate for `#![no_std]` `NoStdLeanKernel`.
//!
//! Asserts 100% bit-identical accept/reject verdicts and error codes across:
//! 1. `KernelEvalMode::Standard` vs `KernelEvalMode::PlainWayNoMemo` over:
//!    - real live Lean 4.35 exports (inductives, ι-recursors, `Nat` arithmetic, `List.length`,
//!      `UInt8`, `Quot.lift`/`Quot.sound`, `propext`, `Classical.choice`, structures, projections,
//!      structure-η, function-η, K-like reduction, nested `let`/β/ζ/δ definitions),
//!    - `NoStdLeanKernel::verify_option_b_export` (full C1 AST/DAG audit + CIC kernel check),
//!    - `NLD1` binary Merkle-delta replay (`checkpoint_base_env` + `verify_binary_delta_export`),
//!    - comprehensive adversarial forged exports covering every kernel rejection class.
//! 2. `NoOpUnfoldObserver` (zero-sized production observer) vs `RecordingUnfoldObserver` (bounded
//!    diagnostic observer) across all valid and forged exports — guaranteeing observer telemetry
//!    NEVER influences kernel verdicts (preventing AnTT `C54`/`C56`/`C128`).

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::Command;

use noble_verify_core::lean_kernel_nostd::E_KERNEL_INVALID_QUOT;
use noble_verify_core::{
    check_export_dag_kernel_with_mode,
    check_export_dag_kernel_with_observer,
    BaseCheckpointRoots,
    ByteListLayout,
    DeltaVerifyPolicy,
    ExportDag,
    KernelCheckLimits,
    KernelEvalMode,
    NoOpUnfoldObserver,
    NoStdLeanKernel,
    NoStdOptionBBinding,
    OptionBNoStdExpectedDef,
    OptionBNoStdExpectedDefValue,
    OptionBNoStdExprAst,
    RecordingUnfoldObserver,
    UnfoldObserver,
    E_DELTA_FORBIDDEN_AXIOM,
    E_DELTA_SHADOWS_BASE_DECL,
    E_KERNEL_CYCLIC_DECL,
    E_KERNEL_FORBIDDEN_AXIOM,
    E_KERNEL_INVALID_IND,
    E_KERNEL_INVALID_PROJ,
    E_KERNEL_LEVEL_ARITY_MISMATCH,
    E_KERNEL_NOT_A_FUNCTION,
    E_KERNEL_NOT_A_TYPE,
    E_KERNEL_THEOREM_NOT_PROP,
    E_KERNEL_TYPE_MISMATCH,
    E_KERNEL_UNBOUND_BVAR,
    E_KERNEL_UNBOUND_LEVEL_PARAM,
    E_KERNEL_UNKNOWN_CONST,
};
use noble_verify_ext::encode_delta_from_text_export;

fn find_lean435_bin_dir() -> PathBuf {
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
    // Fallback: discover pinned noble-lean-release-4.35.0 in store without hardcoding a store hash.
    if let Ok(entries) = std::fs::read_dir(std::path::Path::new("/nix").join("store")) {
        let mut candidates: Vec<PathBuf> = entries
            .filter_map(Result::ok)
            .map(|e| e.path())
            .filter(|p| {
                p.file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.ends_with("-noble-lean-release-4.35.0"))
            })
            .map(|p| p.join("bin"))
            .filter(|b| b.join("lean").is_file() && b.join("leanexport").is_file())
            .collect();
        candidates.sort();
        if let Some(found) = candidates.into_iter().next() {
            return found;
        }
    }
    panic!("Lean 4.35 (`lean` + `leanexport`) not found via NOBLE_LEAN_BIN_DIR, PATH, or store");
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(tag: &str) -> Self {
        let pid = std::process::id();
        let digest = blake3::hash(format!("noble-plainway-gate-{tag}-{pid}").as_bytes());
        let hex = digest.to_hex();
        let dir = std::env::temp_dir().join(format!("noble-pw-{tag}-{pid}-{}", &hex[..12]));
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

fn compile_and_export_lean435(tag: &str, module: &str, source: &str, roots: &[&str]) -> Vec<u8> {
    let tmp = TempDirGuard::create(tag);
    let lean_path = tmp.0.join(format!("{module}.lean"));
    let olean_path = tmp.0.join(format!("{module}.olean"));
    std::fs::write(&lean_path, source).expect("write lean file");

    let bin_dir = find_lean435_bin_dir();
    let lean_bin = bin_dir.join("lean");
    let export_bin = bin_dir.join("leanexport");
    let path_env = format!(
        "{}:{}",
        bin_dir.display(),
        std::env::var("PATH").unwrap_or_default()
    );

    let compile = Command::new(&lean_bin)
        .env("PATH", &path_env)
        .arg("-R")
        .arg(&tmp.0)
        .arg("-o")
        .arg(&olean_path)
        .arg(&lean_path)
        .output()
        .expect("run pinned lean 4.35");
    assert!(
        compile.status.success(),
        "lean 4.35 compile failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&compile.stdout),
        String::from_utf8_lossy(&compile.stderr)
    );

    let mut cmd = Command::new(&export_bin);
    cmd.env("PATH", &path_env)
        .env("LEAN_PATH", &tmp.0)
        .arg(module)
        .arg("--");
    for root in roots {
        cmd.arg(root);
    }
    let out = cmd.output().expect("run pinned leanexport 4.35");
    assert!(
        out.status.success(),
        "leanexport 4.35 failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    out.stdout
}

/// Assert 4-way differential parity on `dag` / `target_root`:
/// - `Standard + NoOpUnfoldObserver`
/// - `Standard + RecordingUnfoldObserver`
/// - `PlainWayNoMemo + NoOpUnfoldObserver`
/// - `PlainWayNoMemo + RecordingUnfoldObserver`
///
/// Guarantees:
/// 1. All 4 configurations produce identical `Ok`/`Err` verdicts.
/// 2. On `Ok`, `checked_decls`, `checked_theorems`, `checked_defs`, and `axioms_used` are
///    bit-identical across all 4 runs, AND `NoOp` vs `Recording` match even on `steps_used`
///    and `expr_nodes_allocated`.
/// 3. On `Err`, `err.code` is 100% identical across all 4 runs.
fn assert_four_way_dag_parity(
    case_name: &str,
    dag: &ExportDag,
    target_root: &str,
    limits: &KernelCheckLimits,
    expect_ok: bool,
    expected_err_code: Option<&str>,
) -> (
    Option<(u64, u64)>,
    RecordingUnfoldObserver,
    RecordingUnfoldObserver,
) {
    let mut std_noop = NoOpUnfoldObserver;
    let mut std_rec = RecordingUnfoldObserver::with_capacity_limit(4096);
    let mut pw_noop = NoOpUnfoldObserver;
    let mut pw_rec = RecordingUnfoldObserver::with_capacity_limit(4096);

    let r_std_noop = check_export_dag_kernel_with_observer(
        dag,
        target_root,
        limits,
        KernelEvalMode::Standard,
        &mut std_noop,
    );
    let r_std_rec = check_export_dag_kernel_with_observer(
        dag,
        target_root,
        limits,
        KernelEvalMode::Standard,
        &mut std_rec,
    );
    let r_pw_noop = check_export_dag_kernel_with_observer(
        dag,
        target_root,
        limits,
        KernelEvalMode::PlainWayNoMemo,
        &mut pw_noop,
    );
    let r_pw_rec = check_export_dag_kernel_with_observer(
        dag,
        target_root,
        limits,
        KernelEvalMode::PlainWayNoMemo,
        &mut pw_rec,
    );

    // D9 exact observer verdict invariance (even down to step count and arena node count!).
    assert_eq!(
        r_std_noop, r_std_rec,
        "[{case_name}] D9 violation: Standard NoOp vs Recording diverged"
    );
    assert_eq!(
        r_pw_noop, r_pw_rec,
        "[{case_name}] D9 violation: PlainWayNoMemo NoOp vs Recording diverged"
    );

    if expect_ok {
        let rep_std = r_std_noop.unwrap_or_else(|e| {
            panic!("[{case_name}] Standard unexpectedly rejected: {e}");
        });
        let rep_pw = r_pw_noop.unwrap_or_else(|e| {
            panic!("[{case_name}] PlainWayNoMemo unexpectedly rejected: {e}");
        });
        assert_eq!(rep_std.target_root(), rep_pw.target_root(), "[{case_name}] target_root");
        assert_eq!(rep_std.checked_decls(), rep_pw.checked_decls(), "[{case_name}] checked_decls");
        assert_eq!(
            rep_std.checked_theorems(),
            rep_pw.checked_theorems(),
            "[{case_name}] checked_theorems"
        );
        assert_eq!(rep_std.checked_defs(), rep_pw.checked_defs(), "[{case_name}] checked_defs");
        assert_eq!(rep_std.axioms_used(), rep_pw.axioms_used(), "[{case_name}] axioms_used");
        (
            Some((rep_std.steps_used(), rep_pw.steps_used())),
            std_rec,
            pw_rec,
        )
    } else {
        let err_std = r_std_noop.expect_err(&format!("[{case_name}] Standard MUST reject"));
        let err_pw = r_pw_noop.expect_err(&format!("[{case_name}] PlainWayNoMemo MUST reject"));
        assert_eq!(
            err_std.code, err_pw.code,
            "[{case_name}] A6 violation: Standard ({}) vs PlainWayNoMemo ({}) error code mismatch",
            err_std.code, err_pw.code
        );
        if let Some(exp_code) = expected_err_code {
            assert_eq!(
                err_std.code, exp_code,
                "[{case_name}] expected error code {exp_code}, got {}",
                err_std.code
            );
        }
        (None, std_rec, pw_rec)
    }
}

#[test]
fn a6_d9_live_lean435_real_exports_plain_way_and_observer_parity() {
    assert_eq!(core::mem::size_of::<NoOpUnfoldObserver>(), 0);
    assert!(NoOpUnfoldObserver::IS_NOOP);
    assert!(!RecordingUnfoldObserver::IS_NOOP);

    let lean_src = r#"
inductive Color : Type where
  | red : Color
  | green : Color
  | blue : Color

structure PairNat where
  fst : Nat
  snd : Nat

def colorWeight (c : Color) : Nat :=
  match c with
  | Color.red => 3
  | Color.green => 5
  | Color.blue => 7

def addPair (p : PairNat) : Nat :=
  Nat.add p.fst p.snd

def doubleWeight (c : Color) : Nat :=
  let w := colorWeight c
  Nat.add w w

def tripleSum (a b c : Nat) : Nat :=
  Nat.add (Nat.add a b) c

def artifact_bytes : List UInt8 := [1, 2, 3, 4]

def expected_len_def : Nat := 4

theorem color_arith_thm :
    tripleSum (doubleWeight Color.red) (addPair (PairNat.mk 2 4)) (colorWeight Color.blue) = 19 :=
  rfl

theorem struct_eta_thm (p : PairNat) : PairNat.mk p.fst p.snd = p :=
  rfl

theorem fun_eta_thm (f : Nat -> Nat) : (fun x => f x) = f :=
  rfl

theorem k_like_eq_thm (a : Nat) (h : a = a) : Eq.ndrec (motive := fun _ => Nat) 42 h = 42 :=
  rfl

theorem quot_sound_thm :
    Quot.lift (fun n : Nat => n) (fun _ _ h => h) (Quot.mk (fun a b : Nat => a = b) 3) = 3 :=
  rfl

theorem propext_thm (p : Prop) : (p ∧ True) = p :=
  propext ⟨fun h => h.1, fun h => ⟨h, True.intro⟩⟩

theorem master_verified_thm : artifact_bytes.length = expected_len_def :=
  rfl
"#;

    let roots = [
        "color_arith_thm",
        "struct_eta_thm",
        "fun_eta_thm",
        "k_like_eq_thm",
        "quot_sound_thm",
        "propext_thm",
        "master_verified_thm",
    ];
    let raw = compile_and_export_lean435("live_parity", "PlainWaySuite", lean_src, &roots);
    let dag = ExportDag::parse_ndjson(&raw, 16 * 1024 * 1024).expect("parse real Lean 4.35 DAG");
    let limits = KernelCheckLimits {
        max_steps: 20_000_000,
        max_depth: 512,
        max_expr_nodes: 1_000_000,
        max_decls: 50_000,
    };

    for root in roots {
        let (steps_opt, std_rec, pw_rec) =
            assert_four_way_dag_parity(root, &dag, root, &limits, true, None);
        let (std_steps, pw_steps) = steps_opt.expect("accepted");
        assert!(
            pw_steps >= std_steps,
            "[{root}] PlainWayNoMemo steps ({pw_steps}) should be >= Standard steps ({std_steps})"
        );
        if root == "color_arith_thm" {
            // Disabling memos + Nat.* u128 fast-path + lazy-delta MUST perform strictly more work!
            assert!(
                pw_steps > std_steps,
                "PlainWayNoMemo MUST disable memos/fastpaths on color_arith_thm (std={std_steps}, pw={pw_steps})"
            );
            let std_names = std_rec.unfolded_decl_names();
            let pw_names = pw_rec.unfolded_decl_names();
            assert!(
                std_names.contains("tripleSum") && std_names.contains("doubleWeight"),
                "RecordingUnfoldObserver must trace unfolded user Defs: {std_names:?}"
            );
            assert!(
                pw_names.contains("tripleSum") && pw_names.contains("colorWeight"),
                "PlainWayNoMemo RecordingUnfoldObserver must trace unfolded Defs: {pw_names:?}"
            );
            assert!(
                pw_rec.total_unfolds() > std_rec.total_unfolds(),
                "PlainWayNoMemo should perform strictly more δ-unfolds than Standard (std={}, pw={})",
                std_rec.total_unfolds(),
                pw_rec.total_unfolds()
            );
        }
    }

    // Verify bounded RecordingUnfoldObserver cap enforcement on a real Lean theorem.
    let mut capped_obs = RecordingUnfoldObserver::with_capacity_limit(3);
    let capped_rep = check_export_dag_kernel_with_observer(
        &dag,
        "color_arith_thm",
        &limits,
        KernelEvalMode::Standard,
        &mut capped_obs,
    )
    .expect("capped observer must not affect verdict");
    let baseline_rep = check_export_dag_kernel_with_mode(
        &dag,
        "color_arith_thm",
        &limits,
        KernelEvalMode::Standard,
    )
    .expect("baseline standard check");
    assert_eq!(capped_rep, baseline_rep);
    assert_eq!(capped_obs.events().len(), 3);
    assert_eq!(
        capped_obs.total_unfolds(),
        3 + capped_obs.dropped_events()
    );
    assert!(capped_obs.dropped_events() > 0);

    // Verify `NoStdLeanKernel` Option B end-to-end parity (Standard vs PlainWayNoMemo + Observer).
    let artifact_bytes: &[u8] = &[1, 2, 3, 4];
    let mut pinned_base_decls = BTreeMap::new();
    for anchor in [
        "Eq",
        "And",
        "Or",
        "Iff",
        "Nat",
        "Bool",
        "List",
        "List.length",
        "UInt8",
        "UInt8.instOfNat",
        "UInt8.ofNat",
        "OfNat.ofNat",
        "instOfNatNat",
        "BitVec.ofNat",
        "Quot",
        "Quot.mk",
        "Quot.lift",
        "propext",
        "Quot.sound",
    ] {
        if dag.get_decl_by_str(anchor).is_some() {
            let d = dag
                .compute_transitive_decl_digest(anchor)
                .expect("prelude digest");
            pinned_base_decls.insert(anchor.to_string(), d);
        }
    }
    let expected_statement = OptionBNoStdExprAst::app_chain(
        OptionBNoStdExprAst::Const("Eq".to_string()),
        vec![
            OptionBNoStdExprAst::Const("Nat".to_string()),
            OptionBNoStdExprAst::app_chain(
                OptionBNoStdExprAst::Const("List.length".to_string()),
                vec![
                    OptionBNoStdExprAst::Const("UInt8".to_string()),
                    OptionBNoStdExprAst::Const("artifact_bytes".to_string()),
                ],
            ),
            OptionBNoStdExprAst::Const("expected_len_def".to_string()),
        ],
    );
    let expected_len_ast = OptionBNoStdExprAst::app_chain(
        OptionBNoStdExprAst::Const("OfNat.ofNat".to_string()),
        vec![
            OptionBNoStdExprAst::Const("Nat".to_string()),
            OptionBNoStdExprAst::NatVal("4".to_string()),
            OptionBNoStdExprAst::app(
                OptionBNoStdExprAst::Const("instOfNatNat".to_string()),
                OptionBNoStdExprAst::NatVal("4".to_string()),
            ),
        ],
    );
    let binding = NoStdOptionBBinding {
        theorem_name: "master_verified_thm".to_string(),
        expected_statement,
        expected_defs: vec![
            OptionBNoStdExpectedDef {
                name: "artifact_bytes".to_string(),
                expected: OptionBNoStdExpectedDefValue::ByteListMatchingBlake3 {
                    layout: ByteListLayout::FlatU8,
                    expected_blake3: *blake3::hash(artifact_bytes).as_bytes(),
                    expected_len: artifact_bytes.len(),
                },
            },
            OptionBNoStdExpectedDef {
                name: "expected_len_def".to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(expected_len_ast),
            },
        ],
        pinned_base_decls,
        protected_namespaces: vec!["NobleMemSem".to_string()],
        max_export_bytes: 16 * 1024 * 1024,
    };

    let k_std = NoStdLeanKernel::new();
    let k_pw = NoStdLeanKernel::plain_way_no_memo();
    assert_eq!(k_std.eval_mode(), KernelEvalMode::Standard);
    assert_eq!(k_pw.eval_mode(), KernelEvalMode::PlainWayNoMemo);

    let r_std = k_std
        .verify_option_b_export(&raw, &binding, &limits)
        .expect("Standard NoStdLeanKernel::verify_option_b_export");
    let r_pw = k_pw
        .verify_option_b_export(&raw, &binding, &limits)
        .expect("PlainWayNoMemo NoStdLeanKernel::verify_option_b_export");
    let mut optb_obs = RecordingUnfoldObserver::with_capacity_limit(1024);
    let r_std_obs = k_std
        .verify_option_b_export_with_observer(&raw, &binding, &limits, &mut optb_obs)
        .expect("Standard verify_option_b_export_with_observer");

    assert_eq!(r_std, r_std_obs);
    assert_eq!(r_std.export_blake3(), r_pw.export_blake3());
    assert_eq!(r_std.theorem_name(), r_pw.theorem_name());
    assert_eq!(r_std.theorem_type_blake3(), r_pw.theorem_type_blake3());
    assert_eq!(r_std.checked_decls(), r_pw.checked_decls());
    assert_eq!(r_std.checked_theorems(), r_pw.checked_theorems());
    assert_eq!(r_std.checked_defs(), r_pw.checked_defs());
    assert_eq!(r_std.axioms(), r_pw.axioms());
    assert!(optb_obs.total_unfolds() > 0);
}

#[test]
fn a6_d9_adversarial_forged_exports_100_percent_verdict_and_code_parity() {
    let limits = KernelCheckLimits::default_nostd();

    // 1. Forbidden custom axiom
    let forged_custom_axiom = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"EvilAx\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"t\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"forallE\":{\"name\":2,\"type\":0,\"body\":1,\"binderInfo\":\"default\"}}\n",
        "{\"ie\":3,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":2,\"isUnsafe\":false}}\n",
        "{\"thm\":{\"name\":3,\"levelParams\":[],\"type\":2,\"value\":3}}\n",
    );
    let dag = ExportDag::parse_ndjson(forged_custom_axiom.as_bytes(), 1024 * 1024).unwrap();
    assert_four_way_dag_parity(
        "forged_custom_axiom",
        &dag,
        "t",
        &limits,
        false,
        Some(E_KERNEL_FORBIDDEN_AXIOM),
    );

    // 2. Forbidden sorryAx
    let forged_sorry = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"sorryAx\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"t\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"forallE\":{\"name\":2,\"type\":0,\"body\":1,\"binderInfo\":\"default\"}}\n",
        "{\"ie\":3,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":2,\"isUnsafe\":false}}\n",
        "{\"thm\":{\"name\":3,\"levelParams\":[],\"type\":2,\"value\":3}}\n",
    );
    let dag = ExportDag::parse_ndjson(forged_sorry.as_bytes(), 1024 * 1024).unwrap();
    assert_four_way_dag_parity(
        "forged_sorryAx",
        &dag,
        "t",
        &limits,
        false,
        Some(E_KERNEL_FORBIDDEN_AXIOM),
    );

    // 3. Forged propext with bogus type (`forall P : Prop, P`)
    let forged_propext = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"propext\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"t\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"forallE\":{\"name\":2,\"type\":0,\"body\":1,\"binderInfo\":\"default\"}}\n",
        "{\"ie\":3,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":2,\"isUnsafe\":false}}\n",
        "{\"thm\":{\"name\":3,\"levelParams\":[],\"type\":2,\"value\":3}}\n",
    );
    let dag = ExportDag::parse_ndjson(forged_propext.as_bytes(), 1024 * 1024).unwrap();
    assert_four_way_dag_parity(
        "forged_propext_wrong_type",
        &dag,
        "t",
        &limits,
        false,
        Some(E_KERNEL_FORBIDDEN_AXIOM),
    );

    // 4. Theorem not in Prop (`Type 0` instead of `Sort 0`)
    let thm_not_prop = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"bad_thm\"}}\n",
        "{\"il\":1,\"succ\":0}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"sort\":1}\n",
        "{\"thm\":{\"name\":1,\"levelParams\":[],\"type\":1,\"value\":0}}\n",
    );
    let dag = ExportDag::parse_ndjson(thm_not_prop.as_bytes(), 1024 * 1024).unwrap();
    assert_four_way_dag_parity(
        "thm_not_prop",
        &dag,
        "bad_thm",
        &limits,
        false,
        Some(E_KERNEL_THEOREM_NOT_PROP),
    );

    // 5. Type mismatch in theorem value (`Prop : Type 0` claiming `forall P : Prop, P`)
    let type_mismatch = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"bad_val\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"forallE\":{\"name\":2,\"type\":0,\"body\":1,\"binderInfo\":\"default\"}}\n",
        "{\"thm\":{\"name\":1,\"levelParams\":[],\"type\":2,\"value\":0}}\n",
    );
    let dag = ExportDag::parse_ndjson(type_mismatch.as_bytes(), 1024 * 1024).unwrap();
    assert_four_way_dag_parity(
        "type_mismatch",
        &dag,
        "bad_val",
        &limits,
        false,
        Some(E_KERNEL_TYPE_MISMATCH),
    );

    // 6. Cyclic definition (`d -> d`)
    let cyclic_def = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"loopDef\"}}\n",
        "{\"il\":1,\"succ\":0}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"sort\":1}\n",
        "{\"ie\":2,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"def\":{\"name\":1,\"levelParams\":[],\"type\":1,\"value\":2,\"hints\":\"abbrev\",\"safety\":\"safe\"}}\n",
    );
    let dag = ExportDag::parse_ndjson(cyclic_def.as_bytes(), 1024 * 1024).unwrap();
    assert_four_way_dag_parity(
        "cyclic_def",
        &dag,
        "loopDef",
        &limits,
        false,
        Some(E_KERNEL_CYCLIC_DECL),
    );

    // 7. Unknown target root
    assert_four_way_dag_parity(
        "unknown_root",
        &dag,
        "DoesNotExist",
        &limits,
        false,
        Some(E_KERNEL_UNKNOWN_CONST),
    );

    // 8. Unbound BVar escaping binder
    let unbound_bvar = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"dangling\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":1,\"hints\":\"abbrev\",\"safety\":\"safe\"}}\n",
    );
    let dag = ExportDag::parse_ndjson(unbound_bvar.as_bytes(), 1024 * 1024).unwrap();
    assert_four_way_dag_parity(
        "unbound_bvar",
        &dag,
        "dangling",
        &limits,
        false,
        Some(E_KERNEL_UNBOUND_BVAR),
    );

    // 9. Unbound universe level parameter
    let unbound_lvl = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"badUniv\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"u\"}}\n",
        "{\"il\":1,\"param\":2}\n",
        "{\"il\":2,\"succ\":1}\n",
        "{\"ie\":0,\"sort\":1}\n",
        "{\"ie\":1,\"sort\":2}\n",
        "{\"def\":{\"name\":1,\"levelParams\":[],\"type\":1,\"value\":0,\"hints\":\"abbrev\",\"safety\":\"safe\"}}\n",
    );
    let dag = ExportDag::parse_ndjson(unbound_lvl.as_bytes(), 1024 * 1024).unwrap();
    assert_four_way_dag_parity(
        "unbound_level_param",
        &dag,
        "badUniv",
        &limits,
        false,
        Some(E_KERNEL_UNBOUND_LEVEL_PARAM),
    );

    // 10. Universe arity mismatch on Const reference
    let lvl_arity = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"polyDef\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"u\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"caller\"}}\n",
        "{\"il\":1,\"param\":2}\n",
        "{\"il\":2,\"succ\":1}\n",
        "{\"il\":3,\"succ\":0}\n",
        "{\"ie\":0,\"sort\":1}\n",
        "{\"ie\":1,\"sort\":2}\n",
        "{\"ie\":2,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"ie\":3,\"sort\":3}\n",
        "{\"def\":{\"name\":1,\"levelParams\":[2],\"type\":1,\"value\":0,\"hints\":\"abbrev\",\"safety\":\"safe\"}}\n",
        "{\"def\":{\"name\":3,\"levelParams\":[],\"type\":3,\"value\":2,\"hints\":\"abbrev\",\"safety\":\"safe\"}}\n",
    );
    let dag = ExportDag::parse_ndjson(lvl_arity.as_bytes(), 1024 * 1024).unwrap();
    assert_four_way_dag_parity(
        "level_arity_mismatch",
        &dag,
        "caller",
        &limits,
        false,
        Some(E_KERNEL_LEVEL_ARITY_MISMATCH),
    );

    // 11. Forged empty `Nat` inductive with canonical natVal literal `"0"` (rejected by kernel pin check)
    let bad_nat_lit = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"badLit\"}}\n",
        "{\"il\":1,\"succ\":0}\n",
        "{\"ie\":0,\"sort\":1}\n",
        "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"ie\":2,\"natVal\":\"0\"}\n",
        "{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[],\"recs\":[]}}\n",
        "{\"def\":{\"name\":2,\"levelParams\":[],\"type\":1,\"value\":2,\"hints\":\"abbrev\",\"safety\":\"safe\"}}\n",
    );
    let dag = ExportDag::parse_ndjson(bad_nat_lit.as_bytes(), 1024 * 1024).unwrap();
    assert_four_way_dag_parity(
        "forged_empty_nat_lit",
        &dag,
        "badLit",
        &limits,
        false,
        Some(E_KERNEL_INVALID_IND),
    );

    // 12. App on non-function
    let not_a_fn = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"badApp\"}}\n",
        "{\"il\":1,\"succ\":0}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"sort\":1}\n",
        "{\"ie\":2,\"app\":{\"fn\":0,\"arg\":0}}\n",
        "{\"def\":{\"name\":1,\"levelParams\":[],\"type\":1,\"value\":2,\"hints\":\"abbrev\",\"safety\":\"safe\"}}\n",
    );
    let dag = ExportDag::parse_ndjson(not_a_fn.as_bytes(), 1024 * 1024).unwrap();
    assert_four_way_dag_parity(
        "not_a_function",
        &dag,
        "badApp",
        &limits,
        false,
        Some(E_KERNEL_NOT_A_FUNCTION),
    );

    // 13. Non-type domain in ForallE
    let not_a_type = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"badPi\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"lam\":{\"name\":2,\"type\":0,\"body\":1,\"binderInfo\":\"default\"}}\n",
        "{\"ie\":3,\"forallE\":{\"name\":2,\"type\":2,\"body\":0,\"binderInfo\":\"default\"}}\n",
        "{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":3,\"hints\":\"abbrev\",\"safety\":\"safe\"}}\n",
    );
    let dag = ExportDag::parse_ndjson(not_a_type.as_bytes(), 1024 * 1024).unwrap();
    assert_four_way_dag_parity(
        "not_a_type_domain",
        &dag,
        "badPi",
        &limits,
        false,
        Some(E_KERNEL_NOT_A_TYPE),
    );

    // 14. Unpinned nested inductive (`numNested = 1`)
    let unpinned_nested = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NestedEvil\"}}\n",
        "{\"il\":1,\"succ\":0}\n",
        "{\"ie\":0,\"sort\":1}\n",
        "{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[],\"numNested\":1,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[],\"recs\":[]}}\n",
    );
    let dag = ExportDag::parse_ndjson(unpinned_nested.as_bytes(), 1024 * 1024).unwrap();
    assert_four_way_dag_parity(
        "unpinned_nested_inductive",
        &dag,
        "NestedEvil",
        &limits,
        false,
        Some(E_KERNEL_INVALID_IND),
    );

    // 15. Empty-Eq Quot.lift forgery
    let bad_quot = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Eq\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Quot\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"lift\"}}\n",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"u\"}}\n",
        "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"v\"}}\n",
        "{\"il\":1,\"param\":4}\n",
        "{\"il\":2,\"param\":5}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[4],\"type\":0,\"numParams\":2,\"numIndices\":1,\"all\":[1],\"ctors\":[],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[],\"recs\":[]}}\n",
        "{\"quot\":{\"name\":2,\"levelParams\":[4],\"type\":0,\"kind\":\"type\"}}\n",
        "{\"quot\":{\"name\":3,\"levelParams\":[4,5],\"type\":0,\"kind\":\"lift\"}}\n",
    );
    let dag = ExportDag::parse_ndjson(bad_quot.as_bytes(), 1024 * 1024).unwrap();
    assert_four_way_dag_parity(
        "empty_eq_quot_lift",
        &dag,
        "Quot.lift",
        &limits,
        false,
        Some(E_KERNEL_INVALID_QUOT),
    );

    // 16. Out-of-bounds structure projection
    let bad_proj = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Box\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"mk\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"x\"}}\n",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"badProj\"}}\n",
        "{\"il\":1,\"succ\":0}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"sort\":1}\n",
        "{\"ie\":2,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"ie\":3,\"const\":{\"name\":2,\"us\":[]}}\n",
        "{\"ie\":4,\"proj\":{\"typeName\":1,\"idx\":5,\"struct\":3}}\n",
        "{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":1,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[2],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":2,\"levelParams\":[],\"type\":2,\"induct\":1,\"cidx\":0,\"numParams\":0,\"numFields\":0,\"isUnsafe\":false}],\"recs\":[]}}\n",
        "{\"def\":{\"name\":4,\"levelParams\":[],\"type\":1,\"value\":4,\"hints\":\"abbrev\",\"safety\":\"safe\"}}\n",
    );
    let dag = ExportDag::parse_ndjson(bad_proj.as_bytes(), 1024 * 1024).unwrap();
    assert_four_way_dag_parity(
        "invalid_proj_oob_field",
        &dag,
        "badProj",
        &limits,
        false,
        Some(E_KERNEL_INVALID_PROJ),
    );
}

#[test]
fn a6_d9_nld1_binary_delta_plain_way_and_observer_parity() {
    let base_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BaseIdProp\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"bvar\":1}\n",
        "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
        "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
        "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":4}}\n",
    );
    let limits = KernelCheckLimits::default_nostd();
    let k_std = NoStdLeanKernel::new();
    let k_pw = NoStdLeanKernel::plain_way_no_memo();

    let ckpt_std = k_std
        .checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            1024 * 1024,
            &limits,
        )
        .expect("Standard checkpoint_base_env");
    let ckpt_pw = k_pw
        .checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            1024 * 1024,
            &limits,
        )
        .expect("PlainWayNoMemo checkpoint_base_env");
    assert_eq!(ckpt_std.closure_blake3(), ckpt_pw.closure_blake3());
    assert_eq!(ckpt_std.base_decl_count(), ckpt_pw.base_decl_count());
    assert_eq!(ckpt_std.axioms_used(), ckpt_pw.axioms_used());

    let base_names: BTreeSet<String> = ["BaseIdProp".to_string()].into_iter().collect();

    // Positive delta theorem unfolding `BaseIdProp`
    let ok_delta_ndjson = format!(
        "{base_ndjson}\
         {{\"in\":10,\"str\":{{\"pre\":0,\"str\":\"DeltaOkThm\"}}}}\n\
         {{\"ie\":5,\"const\":{{\"name\":1,\"us\":[]}}}}\n\
         {{\"ie\":6,\"lam\":{{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1}}}}\n\
         {{\"ie\":7,\"lam\":{{\"binderInfo\":\"default\",\"body\":6,\"name\":2,\"type\":0}}}}\n\
         {{\"thm\":{{\"levelParams\":[],\"name\":10,\"type\":5,\"value\":7}}}}\n"
    );
    let ok_nld1 =
        encode_delta_from_text_export(&ok_delta_ndjson, &base_names, ckpt_std.closure_blake3())
            .expect("encode positive NLD1 delta");
    let policy = DeltaVerifyPolicy::for_target_root("DeltaOkThm");

    let mut obs_std = RecordingUnfoldObserver::with_capacity_limit(128);
    let mut obs_pw = RecordingUnfoldObserver::with_capacity_limit(128);
    let mut noop_std = NoOpUnfoldObserver;
    let mut noop_pw = NoOpUnfoldObserver;

    let rep_std_noop = k_std
        .verify_binary_delta_export_with_observer(&ckpt_std, &ok_nld1, &policy, &mut noop_std)
        .expect("Standard NoOp delta verify");
    let rep_std_obs = k_std
        .verify_binary_delta_export_with_observer(&ckpt_std, &ok_nld1, &policy, &mut obs_std)
        .expect("Standard Recording delta verify");
    let rep_pw_noop = k_pw
        .verify_binary_delta_export_with_observer(&ckpt_pw, &ok_nld1, &policy, &mut noop_pw)
        .expect("PlainWayNoMemo NoOp delta verify");
    let rep_pw_obs = k_pw
        .verify_binary_delta_export_with_observer(&ckpt_pw, &ok_nld1, &policy, &mut obs_pw)
        .expect("PlainWayNoMemo Recording delta verify");

    assert_eq!(rep_std_noop, rep_std_obs);
    assert_eq!(rep_pw_noop, rep_pw_obs);
    assert_eq!(rep_std_noop.base_closure_blake3(), rep_pw_noop.base_closure_blake3());
    assert_eq!(rep_std_noop.delta_payload_blake3(), rep_pw_noop.delta_payload_blake3());
    assert_eq!(rep_std_noop.delta_checked_decls(), rep_pw_noop.delta_checked_decls());
    assert_eq!(rep_std_noop.delta_checked_theorems(), rep_pw_noop.delta_checked_theorems());
    assert_eq!(rep_std_noop.axioms_used(), rep_pw_noop.axioms_used());
    assert!(
        obs_std.unfolded_decl_names().contains("BaseIdProp"),
        "delta RecordingUnfoldObserver must trace BaseIdProp unfold: {:?}",
        obs_std.events()
    );
    assert!(obs_pw.unfolded_decl_names().contains("BaseIdProp"));

    // Negative delta 1: forbidden axiom in delta
    let bad_ax_ndjson = format!(
        "{base_ndjson}\
         {{\"in\":10,\"str\":{{\"pre\":0,\"str\":\"DeltaEvilAx\"}}}}\n\
         {{\"ie\":5,\"const\":{{\"name\":1,\"us\":[]}}}}\n\
         {{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":10,\"type\":5}}}}\n"
    );
    let bad_ax_nld1 =
        encode_delta_from_text_export(&bad_ax_ndjson, &base_names, ckpt_std.closure_blake3())
            .expect("encode bad axiom NLD1");
    let e_std = k_std
        .verify_binary_delta_export(&ckpt_std, &bad_ax_nld1, &DeltaVerifyPolicy::default_nostd())
        .expect_err("Standard rejects forbidden delta axiom");
    let e_pw = k_pw
        .verify_binary_delta_export(&ckpt_pw, &bad_ax_nld1, &DeltaVerifyPolicy::default_nostd())
        .expect_err("PlainWayNoMemo rejects forbidden delta axiom");
    assert_eq!(e_std.code, E_DELTA_FORBIDDEN_AXIOM);
    assert_eq!(e_pw.code, E_DELTA_FORBIDDEN_AXIOM);

    // Negative delta 2: type mismatch in delta theorem
    let bad_thm_ndjson = format!(
        "{base_ndjson}\
         {{\"in\":10,\"str\":{{\"pre\":0,\"str\":\"DeltaBadThm\"}}}}\n\
         {{\"ie\":5,\"const\":{{\"name\":1,\"us\":[]}}}}\n\
         {{\"thm\":{{\"levelParams\":[],\"name\":10,\"type\":5,\"value\":0}}}}\n"
    );
    let bad_thm_nld1 =
        encode_delta_from_text_export(&bad_thm_ndjson, &base_names, ckpt_std.closure_blake3())
            .expect("encode bad thm NLD1");
    let mut bad_obs = RecordingUnfoldObserver::with_capacity_limit(64);
    let e_std = k_std
        .verify_binary_delta_export(&ckpt_std, &bad_thm_nld1, &DeltaVerifyPolicy::default_nostd())
        .expect_err("Standard rejects ill-typed delta theorem");
    let e_std_obs = k_std
        .verify_binary_delta_export_with_observer(
            &ckpt_std,
            &bad_thm_nld1,
            &DeltaVerifyPolicy::default_nostd(),
            &mut bad_obs,
        )
        .expect_err("Standard+Observer rejects ill-typed delta theorem");
    let e_pw = k_pw
        .verify_binary_delta_export(&ckpt_pw, &bad_thm_nld1, &DeltaVerifyPolicy::default_nostd())
        .expect_err("PlainWayNoMemo rejects ill-typed delta theorem");
    assert_eq!(e_std.code, E_KERNEL_TYPE_MISMATCH);
    assert_eq!(e_std_obs.code, E_KERNEL_TYPE_MISMATCH);
    assert_eq!(e_pw.code, E_KERNEL_TYPE_MISMATCH);

    // Negative delta 3: shadowing base declaration (matching base_decl_count=1 so overlay hits shadow guard)
    let fake_base_names: BTreeSet<String> = ["UnrelatedBaseName".to_string()].into_iter().collect();
    let shadow_delta =
        encode_delta_from_text_export(base_ndjson, &fake_base_names, ckpt_std.closure_blake3())
            .expect("encode shadowing NLD1");
    let e_std = k_std
        .verify_binary_delta_export(&ckpt_std, &shadow_delta, &DeltaVerifyPolicy::default_nostd())
        .expect_err("Standard rejects shadowed base decl");
    let e_pw = k_pw
        .verify_binary_delta_export(&ckpt_pw, &shadow_delta, &DeltaVerifyPolicy::default_nostd())
        .expect_err("PlainWayNoMemo rejects shadowed base decl");
    assert_eq!(e_std.code, E_DELTA_SHADOWS_BASE_DECL);
    assert_eq!(e_pw.code, E_DELTA_SHADOWS_BASE_DECL);
}
