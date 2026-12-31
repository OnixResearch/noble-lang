#![forbid(unsafe_code)]
//! End-to-End Tests for Noble v1.3.0 Track B:
//! 1. Universal O(1) `ByteArrayRef` replay (`cic_steps < 500` invariant up to 128 KiB+ + 1-bit tamper).
//! 2. Autonomous Spec-to-Silicon Synthesis Foundry Loop (`run_autonomous_synthesis_foundry`,
//!    `--synthesize`, `--max-rounds`, `--z3-triage`, `--candidates-dir` with `.nssa`/`.nsrc`,
//!    structured `CounterexampleFeedback`, live Zen 5 silicon benchmark, `--prove-admitted`, and
//!    strict `ProofAdmitted` Pareto tier monotonicity).
//! 3. `release_bundle` Universal `ByteArrayRef` + consumer-policy `admitted: true, spec_verified: true`
//!    (`build_admitted_bytearray_ref_bundle_policy`, `verify_code_bound_npkg_bundle_with_consumer_policy`,
//!    `verify_bytearray_ref_npkg_bundle_with_consumer_policy`, honest `CODE_BOUND_ONLY`, and 1-bit
//!    tamper fail-closed controls).

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::time::Instant;

use noble_embed::npkg_v3::verify_npkg_v3_embed_admitted;
use noble_lower::store_world_emit::compile_store_world_ssa_to_linked_elf;
use noble_ssa_ast::parse_store_world_ssa;
use noble_store_core::core::Blake3Hex32;
use noble_store_core::local_disk::{
    AtomicWorldRootRef, ShardedDiskBlobStore, StoreWriteBarrier, WorldStoreLock,
};
use noble_store_core::merkle_world::{
    commit_world_root, insert_pareto_candidate, load_pareto_frontier, load_world_root,
    resolve_pareto_optimal, AdmittedParetoCandidate, ParetoAdmissionTier, ParetoCandidateMetrics,
    WorldRootCommitInput,
};
use noble_store_core::storage_port::SlotStoragePort;
use noble_tools::crypto_so::{build_elf64_shared_object, ElfKernelInput};
use noble_tools::evolve_cli::{
    encode_evolve_bytearray_ref_nld1, encode_evolve_chunked_code_binding_nld1,
    evolve_base_checkpoint, evolve_bytearray_ref_base_checkpoint,
    evolve_bytearray_ref_expected_stmt, evolve_bytearray_ref_meaning_pin,
    evolve_chunked_expected_stmt, evolve_chunked_meaning_pin, parse_evolve_cli_args,
    promote_evolve_candidate_proof_admitted, run_autonomous_synthesis_foundry, run_evolve_command,
    run_evolve_engine, verify_code_bytes_bytearray_ref_o1, verify_nld1_bytearray_ref_o1,
    EvolveCliConfig, BYTEARRAY_REF_CODE_LAYOUT_TAG, EVOLVE_BYTEARRAY_REF_CODE_DEF,
    EVOLVE_BYTEARRAY_REF_TARGET_ROOT, EVOLVE_CHUNKED_CODE_DEF, EVOLVE_CHUNKED_TARGET_ROOT,
    E_EVOLVE_CANDIDATE_UNSOUND, E_EVOLVE_TAUTOLOGY_FORBIDDEN, SYNTHESIS_FOUNDRY_RECEIPT_SCHEMA_V1,
};
use noble_tools::release_bundle::{
    build_admitted_bytearray_ref_bundle_policy, build_and_verify_code_bound_npkg_bundle,
    verify_bytearray_ref_npkg_bundle_with_consumer_policy,
    verify_code_bound_npkg_bundle_with_consumer_policy, ByteArrayRefBundleSymbolInput,
    ADMISSION_POLICY_SCHEMA_V1, BYTEARRAY_REF_BUNDLE_SCHEMA_V1, CODE_BOUND_ONLY_TIER,
    E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID, E_RELEASE_BUNDLE_POLICY_MISMATCH,
    PINNED_SPEC_MANIFEST_SCHEMA_V2, SPEC_VERIFIED_TIER,
};
use noble_tools::rsi_store_loop::compute_store_world_4layer_identities;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit_integrity_only, NpkgV3AdmissionPolicy, NpkgV3Auth,
    ProofSemanticsClass, E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};
use serde_json::json;

const FROZEN_XOR_SPEC_NSSA: &str = r#"
@pre writable_const 0 256
@pre readable_const 1 256
fn foundry_dyn_xor(buf.u8 %dst, buf.u8 %src, %op: i64, %len: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c256 = const 256
  let mut %rc = -44
  %len_ok = i64.ule %len, %c256
  if %len_ok {
    %is_xor = i64.eq %op, %c1
    if %is_xor {
      for %i in 0..%len {
        %a = buf.load.u8 %dst, %i
        %b = buf.load.u8 %src, %i
        %x = i64.xor %a, %b
        buf.store.u8 %dst, %i, %x
      }
      set %rc = copy %len
    } else {
      for %j in 0..%len {
        %v = buf.load.u8 %src, %j
        buf.store.u8 %dst, %j, %v
      }
      set %rc = copy %len
    }
  } else {
    set %rc = const -1
  }
  ret %rc
}
"#;

/// Semantically equivalent external candidate `.nssa` (same observable semantics, different local
/// bindings & constant expressions).
const EQUIV_CANDIDATE_NSSA: &str = r#"
@pre writable_const 0 256
@pre readable_const 1 256
fn foundry_dyn_xor(buf.u8 %dst, buf.u8 %src, %op: i64, %len: i64) -> i64 {
  %c1 = const 1
  %c256 = const 256
  let mut %out = -44
  %ok = i64.ule %len, %c256
  if %ok {
    %mode = i64.eq %op, %c1
    if %mode {
      for %k in 0..%len {
        %lhs = buf.load.u8 %dst, %k
        %rhs = buf.load.u8 %src, %k
        %res = i64.xor %rhs, %lhs
        buf.store.u8 %dst, %k, %res
      }
      set %out = copy %len
    } else {
      for %m in 0..%len {
        %byte = buf.load.u8 %src, %m
        buf.store.u8 %dst, %m, %byte
      }
      set %out = copy %len
    }
  } else {
    set %out = const -1
  }
  ret %out
}
"#;

/// Deliberately buggy external candidate `.nssa` (returns `%len + 1` instead of `%len` on XOR path).
const BUGGY_CANDIDATE_NSSA: &str = r#"
@pre writable_const 0 256
@pre readable_const 1 256
fn foundry_dyn_xor(buf.u8 %dst, buf.u8 %src, %op: i64, %len: i64) -> i64 {
  %c1 = const 1
  %c256 = const 256
  let mut %rc = -44
  %len_ok = i64.ule %len, %c256
  if %len_ok {
    %is_xor = i64.eq %op, %c1
    if %is_xor {
      for %i in 0..%len {
        %a = buf.load.u8 %dst, %i
        %b = buf.load.u8 %src, %i
        %x = i64.xor %a, %b
        buf.store.u8 %dst, %i, %x
      }
      %wrong = i64.add %len, %c1
      set %rc = copy %wrong
    } else {
      for %j in 0..%len {
        %v = buf.load.u8 %src, %j
        buf.store.u8 %dst, %j, %v
      }
      set %rc = copy %len
    }
  } else {
    set %rc = const -1
  }
  ret %rc
}
"#;

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "noble-bref-foundry-e2e-{tag}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn test1_evolve_o1_bytearray_ref_replay_invariant_up_to_128k_and_tamper_rejection() {
    let sizes = [64usize, 1_024, 16_384, 65_536, 131_072];
    let mut step_counts: Vec<u64> = Vec::new();

    for &sz in &sizes {
        let mut code = vec![0u8; sz];
        for (i, b) in code.iter_mut().enumerate() {
            *b = ((i.wrapping_mul(41).wrapping_add(17)) & 0xff) as u8;
        }
        let (nld1, rep) = verify_code_bytes_bytearray_ref_o1(&code)
            .unwrap_or_else(|e| panic!("ByteArrayRef O(1) verify failed at {sz} B: {e}"));
        assert_eq!(rep.code_layout(), BYTEARRAY_REF_CODE_LAYOUT_TAG);
        assert_eq!(rep.code_bytes(), sz);
        assert!(
            rep.cic_steps() > 0 && rep.cic_steps() < 500,
            "expected O(1) cic_steps < 500 at {sz} B, got {}",
            rep.cic_steps()
        );
        eprintln!(
            "EVOLVE_BYTEARRAY_REF size={:>6}B nld1={:>3}B cic_steps={} verify_us={}",
            sz,
            rep.nld1_bytes_len(),
            rep.cic_steps(),
            rep.verify_us()
        );
        step_counts.push(rep.cic_steps());

        // 1-bit flip tamper MUST fail closed
        code[sz / 2] ^= 0x01;
        let err_tamper = verify_nld1_bytearray_ref_o1(&nld1, &code)
            .expect_err("1-bit flipped code MUST be rejected by ByteArrayRef replay");
        assert!(
            err_tamper.contains("E_EVOLVE_BYTEARRAY_REF_VERIFY"),
            "unexpected error: {err_tamper}"
        );
        code[sz / 2] ^= 0x01;

        // 1-byte truncation MUST fail closed
        let err_trunc = verify_nld1_bytearray_ref_o1(&nld1, &code[..sz - 1])
            .expect_err("truncated code MUST be rejected by ByteArrayRef replay");
        assert!(
            err_trunc.contains("E_EVOLVE_BYTEARRAY_REF_VERIFY"),
            "unexpected error: {err_trunc}"
        );
    }

    // Strict O(1) step-count invariance across 64 B -> 128 KiB!
    for w in step_counts.windows(2) {
        assert_eq!(
            w[0], w[1],
            "ByteArrayRef CIC steps MUST remain strictly O(1) invariant: {step_counts:?}"
        );
    }
}

#[test]
fn test2_autonomous_synthesis_foundry_counterexample_triage_and_proof_admitted_pareto() {
    let tmp = fresh_temp_dir("synthesis-foundry");
    let kernel_path = tmp.join("foundry_dyn_xor.nssa");
    fs::write(&kernel_path, FROZEN_XOR_SPEC_NSSA).expect("write frozen spec");

    let cand_dir = tmp.join("candidates");
    fs::create_dir_all(&cand_dir).expect("create candidates dir");
    fs::write(
        cand_dir.join("01_equiv_candidate.nssa"),
        EQUIV_CANDIDATE_NSSA,
    )
    .expect("write equiv candidate");
    fs::write(
        cand_dir.join("02_buggy_candidate.nssa"),
        BUGGY_CANDIDATE_NSSA,
    )
    .expect("write buggy candidate");
    // Audit2-L1: malformed `.nsrc` MUST be recorded as a per-candidate rejection without aborting!
    fs::write(
        cand_dir.join("03_malformed_structured.nsrc"),
        "fn broken( { not valid structured syntax !!!",
    )
    .expect("write malformed nsrc candidate");

    // Audit2-L1: symlink ANCESTOR of `--candidates-dir` MUST fail closed with E_EVOLVE_SYMLINK!
    let symlink_parent = tmp.join("symlink_ancestor");
    std::os::unix::fs::symlink(&tmp, &symlink_parent).expect("create symlink ancestor");
    let mut symlink_cfg = EvolveCliConfig::new(kernel_path.clone(), tmp.join("store-symlink"));
    symlink_cfg.synthesize = true;
    symlink_cfg.candidates_dir = Some(symlink_parent.join("candidates"));
    let symlink_err = run_autonomous_synthesis_foundry(&symlink_cfg)
        .expect_err("symlink ancestor of --candidates-dir MUST fail closed");
    assert!(
        symlink_err.contains("E_EVOLVE_SYMLINK"),
        "expected E_EVOLVE_SYMLINK, got: {symlink_err}"
    );

    // 1. Verify CLI flag parser accepts all new synthesis foundry flags.
    let parsed = parse_evolve_cli_args(&[
        kernel_path.display().to_string(),
        "--store".to_string(),
        tmp.join("store-cli").display().to_string(),
        "--synthesize".to_string(),
        "--max-rounds".to_string(),
        "2".to_string(),
        "--z3-triage".to_string(),
        "--compute-peer".to_string(),
        "127.0.0.1:4433".to_string(),
        "--candidates-dir".to_string(),
        cand_dir.display().to_string(),
        "--prove-admitted".to_string(),
        "--bench-iters".to_string(),
        "1000".to_string(),
        "--json".to_string(),
    ])
    .expect("parse synthesis foundry CLI flags");
    assert!(parsed.synthesize);
    assert_eq!(parsed.max_rounds, 2);
    assert!(parsed.z3_triage);
    assert_eq!(parsed.compute_peer.as_deref(), Some("127.0.0.1:4433"));
    assert_eq!(parsed.candidates_dir.as_deref(), Some(cand_dir.as_path()));
    assert!(parsed.prove_admitted);

    // 2. Run autonomous synthesis foundry with `--prove-admitted` + `--z3-triage` + `--candidates-dir`
    //    Audit2-C1: dynamic XOR kernel has NO discharged Lean 4.35 behavioral refinement proof, so
    //    `--prove-admitted` MUST NOT launder `Eq xs xs` into `ProofAdmitted` — it MUST route
    //    honestly to `IntegrityAdmitted` (`step_bound == u64::MAX`).
    let store_dir = tmp.join("ucm-store");
    let mut cfg = EvolveCliConfig::new(kernel_path.clone(), store_dir.clone());
    cfg.synthesize = true;
    cfg.max_rounds = 2;
    cfg.bench_iters = 2_000;
    cfg.z3_triage = true;
    cfg.inject_mutant = true;
    cfg.prove_admitted = true;
    cfg.candidates_dir = Some(cand_dir.clone());

    let receipt =
        run_autonomous_synthesis_foundry(&cfg).expect("autonomous synthesis foundry must succeed");
    assert_eq!(receipt.schema(), SYNTHESIS_FOUNDRY_RECEIPT_SCHEMA_V1);
    assert!(receipt.verify_receipt_digest());
    assert!(receipt.spec_id_preserved());
    assert_eq!(receipt.rounds_completed(), 2);
    assert!(receipt.prove_admitted());
    assert!(
        receipt.trust_role().ends_with("integrity_admitted"),
        "unproved --prove-admitted run must honestly report integrity_admitted trust_role, got {}",
        receipt.trust_role()
    );
    assert_eq!(receipt.external_candidates_evaluated(), 3);
    assert!(receipt.sound_candidates_count() >= 8);
    assert!(receipt.promoted_count() >= 1);
    assert!(
        receipt.max_bytearray_ref_cic_steps() > 0 && receipt.max_bytearray_ref_cic_steps() < 500,
        "foundry max ByteArrayRef CIC steps must stay < 500, got {}",
        receipt.max_bytearray_ref_cic_steps()
    );

    // Buggy candidate + malformed `.nsrc` + injected mutant MUST all be rejected with structured
    // CounterexampleFeedback without aborting valid candidates!
    assert_eq!(receipt.rejected_unsound_count(), 3);
    let buggy_cex = receipt
        .counterexamples()
        .iter()
        .find(|c| c.candidate_label.contains("02_buggy_candidate"))
        .expect("buggy external candidate counterexample must be recorded");
    assert_eq!(buggy_cex.error_code, E_EVOLVE_CANDIDATE_UNSOUND);
    assert!(!buggy_cex.feedback.inputs.is_empty());
    assert_ne!(
        buggy_cex.feedback.observed_rc,
        buggy_cex.feedback.expected_rc
    );
    assert!(
        buggy_cex.feedback.inputs.iter().any(|(k, _)| k == "op")
            && buggy_cex.feedback.inputs.iter().any(|(k, _)| k == "arg"),
        "counterexample must expose named (op, arg) inputs: {:?}",
        buggy_cex.feedback.inputs
    );
    let malformed_cex = receipt
        .counterexamples()
        .iter()
        .find(|c| c.candidate_label.contains("03_malformed_structured.nsrc"))
        .expect("malformed .nsrc candidate MUST be recorded as per-candidate rejection");
    assert_eq!(malformed_cex.error_code, E_EVOLVE_CANDIDATE_UNSOUND);

    // Verify ZERO `ProofAdmitted` promotions occurred from `Eq xs xs`, and all promoted candidates
    // sit honestly at `IntegrityAdmitted` with `step_bound == u64::MAX`!
    let spec_hex = Blake3Hex32::parse_hex(receipt.spec_id()).expect("spec_id hex");
    let sharded = ShardedDiskBlobStore::open_existing(store_dir.join("blobs")).expect("blobs");
    let wref = AtomicWorldRootRef::open_existing(store_dir.clone()).expect("world ref");
    let wroot = wref.read_current().expect("read").expect("world root");
    let world = load_world_root(&sharded, &wroot).expect("load world");
    let frontier_after = load_pareto_frontier(
        &sharded,
        world.pareto_egraph_root(),
        &spec_hex,
        receipt.isa_tag(),
    )
    .expect("load frontier");
    assert!(!frontier_after.is_empty());
    assert!(
        frontier_after.iter().all(
            |c| c.admission_tier() == ParetoAdmissionTier::IntegrityAdmitted
                && c.step_bound() == u64::MAX
        ),
        "unproved --prove-admitted MUST stay IntegrityAdmitted with step_bound=u64::MAX"
    );

    // 3. Re-run standard `noble evolve` (prove_admitted = false) against the SAME store.
    let mut integrity_cfg = EvolveCliConfig::new(kernel_path.clone(), store_dir.clone());
    integrity_cfg.bench_iters = 1_500;
    let integrity_receipt =
        run_evolve_engine(&integrity_cfg).expect("integrity evolve after foundry");
    assert!(integrity_receipt.verify_receipt_digest());
    for v in integrity_receipt.verdicts().iter().filter(|v| v.sound()) {
        assert_eq!(v.code_binding_layout(), BYTEARRAY_REF_CODE_LAYOUT_TAG);
        assert_eq!(v.admission_tier(), "integrity_admitted");
        assert!(
            v.bytearray_ref_cic_steps() > 0 && v.bytearray_ref_cic_steps() < 500,
            "every sound evolve verdict must have O(1) ByteArrayRef cic_steps < 500"
        );
    }

    // 4. Exercise CLI `--synthesize --json` smoke path
    let cli_store = tmp.join("store-cli-run");
    run_evolve_command(&[
        kernel_path.display().to_string(),
        "--store".to_string(),
        cli_store.display().to_string(),
        "--synthesize".to_string(),
        "--max-rounds".to_string(),
        "1".to_string(),
        "--bench-iters".to_string(),
        "1000".to_string(),
        "--json".to_string(),
    ])
    .expect("run_evolve_command --synthesize --json");

    eprintln!(
        "SYNTHESIS_FOUNDRY fn={} best={} code={}B->{}B lat={:.2}ns->{:.2}ns ({:.2}x) \
         max_bref_cic_steps={} ext_eval={} rejected={} promoted={} frontier={}",
        receipt.fn_name(),
        receipt.best_profile(),
        receipt.baseline_code_bytes(),
        receipt.best_code_bytes(),
        receipt.baseline_ns_per_call(),
        receipt.best_ns_per_call(),
        receipt.speedup_vs_baseline(),
        receipt.max_bytearray_ref_cic_steps(),
        receipt.external_candidates_evaluated(),
        receipt.rejected_unsound_count(),
        receipt.promoted_count(),
        receipt.frontier_len(),
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test3_release_bundle_bytearray_ref_consumer_policy_admitted_and_tamper_rejection() {
    let bref_checkpoint =
        evolve_bytearray_ref_base_checkpoint().expect("cached Lean 4.35 ByteArrayRef checkpoint");
    let spec_id = *blake3::hash(b"noble-v1.3.0-release-bundle-spec").as_bytes();
    let contract_id = *blake3::hash(b"noble-v1.3.0-release-bundle-contract").as_bytes();
    let abi_id = *blake3::hash(b"noble-v1.3.0-release-bundle-abi").as_bytes();

    // Multi-symbol x86-64 bundle (`xor eax, eax; ret` + `mov eax, 1; ret`)
    let sym0_code: [u8; 3] = [0x31, 0xC0, 0xC3];
    let sym1_code: [u8; 6] = [0xB8, 0x01, 0x00, 0x00, 0x00, 0xC3];
    let sym0_spec = *blake3::hash(b"sym:noble_zero_ret").as_bytes();
    let sym1_spec = *blake3::hash(b"sym:noble_one_ret").as_bytes();

    let artifacts = build_admitted_bytearray_ref_bundle_policy(
        &[
            ByteArrayRefBundleSymbolInput {
                symbol: "noble_zero_ret",
                isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
                code_bytes: &sym0_code,
                stack_bound_bytes: 0,
                spec_id: sym0_spec,
            },
            ByteArrayRefBundleSymbolInput {
                symbol: "noble_one_ret",
                isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
                code_bytes: &sym1_code,
                stack_bound_bytes: 8,
                spec_id: sym1_spec,
            },
        ],
        spec_id,
        contract_id,
        abi_id,
    )
    .expect("build admitted ByteArrayRef bundle policy");

    assert_eq!(artifacts.policy_json["schema"], ADMISSION_POLICY_SCHEMA_V1);
    assert_eq!(
        artifacts.pinned_spec_manifest_v2["schema"],
        PINNED_SPEC_MANIFEST_SCHEMA_V2
    );
    assert_eq!(
        artifacts.pinned_spec_manifest_v2["code_layout"],
        BYTEARRAY_REF_CODE_LAYOUT_TAG
    );
    assert_eq!(
        artifacts.npkg_bytes, artifacts.bytearray_ref_npkg_bytes,
        "single-payload ByteArrayRef bundle must have zero dual-payload ChunkedListU8 fallback"
    );
    assert_eq!(artifacts.expected_statements.len(), 2);
    assert_eq!(artifacts.symbol_bindings.len(), 2);
    assert!(artifacts
        .symbol_bindings
        .values()
        .all(|b| b.code_layout == ByteListLayout::Blake3ByteArrayRef));

    // 1. Audit2-C2 + v1.4 P1: Auto-generated `NobleEvolveAuto.codeSpec` (`Blake3ByteArrayRef`)
    //    MUST NEVER earn `SPEC_VERIFIED`, `spec_verified: true`, or `semantic_admission: true`
    //    (rejected fail-closed directly at TCB `verify_npkg_v3_and_admit`)!
    let auth = artifacts.pinned_auth();
    let consumer_policy = artifacts.consumer_admission_policy(bref_checkpoint);
    let taut_err = verify_code_bound_npkg_bundle_with_consumer_policy(
        &artifacts.npkg_bytes,
        &auth,
        &consumer_policy,
        artifacts.policy_json.clone(),
    )
    .expect_err("NobleEvolveAuto.codeSpec (Blake3ByteArrayRef) MUST be rejected from SPEC_VERIFIED");
    assert!(
        taut_err.contains(E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT),
        "expected {E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT}, got: {taut_err}"
    );

    // 1b. Genuine non-reflexive consumer behavioral predicate earns SPEC_VERIFIED, while forged
    //     `policy_json` (`json!({})` or mutated fields) MUST fail closed!
    let beh =
        build_non_reflexive_consumer_behavioral_fixture(&sym0_code, spec_id, contract_id, abi_id);
    let beh_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &beh.checkpoint,
        expected_symbol_spec_ids: Some(&beh.spec_ids),
        expected_statements: &beh.statements,
        symbol_bindings: &beh.bindings,
        limits: KernelCheckLimits::default_nostd(),
    };
    let t0 = Instant::now();
    let verified = verify_code_bound_npkg_bundle_with_consumer_policy(
        &beh.npkg_bytes,
        &beh.auth,
        &beh_policy,
        beh.policy_json.clone(),
    )
    .expect("genuine non-reflexive consumer behavioral policy MUST pass with SPEC_VERIFIED");
    let gate17_us = t0.elapsed().as_micros();
    assert_eq!(verified.evidence_tier(), SPEC_VERIFIED_TIER);
    assert!(verified.admitted());
    assert!(verified.spec_verified());
    assert!(verified.semantic_admission());
    assert!(verified.code_bound());
    assert_eq!(verified.replayed_symbol_count(), 1);

    // Forged empty `json!({})` MUST be rejected fail-closed!
    let empty_pol_err = verify_code_bound_npkg_bundle_with_consumer_policy(
        &beh.npkg_bytes,
        &beh.auth,
        &beh_policy,
        json!({}),
    )
    .expect_err("forged json!({}) policy_json MUST fail closed");
    assert!(
        empty_pol_err.contains(E_RELEASE_BUNDLE_POLICY_MISMATCH),
        "expected {E_RELEASE_BUNDLE_POLICY_MISMATCH}, got: {empty_pol_err}"
    );

    // Tampered `target_root` in `policy_json` MUST fail closed!
    let mut bad_tr_json = beh.policy_json.clone();
    bad_tr_json["symbols"][0]["target_root"] = json!("Forged.target_root");
    let bad_tr_err = verify_code_bound_npkg_bundle_with_consumer_policy(
        &beh.npkg_bytes,
        &beh.auth,
        &beh_policy,
        bad_tr_json,
    )
    .expect_err("mismatched target_root in policy_json MUST fail closed");
    assert!(
        bad_tr_err.contains(E_RELEASE_BUNDLE_POLICY_MISMATCH),
        "expected {E_RELEASE_BUNDLE_POLICY_MISMATCH}, got: {bad_tr_err}"
    );

    // Tampered `code_def` in `policy_json` MUST fail closed!
    let mut bad_def_json = beh.policy_json.clone();
    bad_def_json["symbols"][0]["code_def"] = json!("WrongCodeDef");
    let bad_def_err = verify_code_bound_npkg_bundle_with_consumer_policy(
        &beh.npkg_bytes,
        &beh.auth,
        &beh_policy,
        bad_def_json,
    )
    .expect_err("mismatched code_def in policy_json MUST fail closed");
    assert!(
        bad_def_err.contains(E_RELEASE_BUNDLE_POLICY_MISMATCH),
        "expected {E_RELEASE_BUNDLE_POLICY_MISMATCH}, got: {bad_def_err}"
    );

    // 2. Honest CODE_BOUND_ONLY path without consumer policy MUST still report admitted=false!
    let code_bound_only = build_and_verify_code_bound_npkg_bundle(
        &artifacts.npkg_bytes,
        bref_checkpoint,
        &std::collections::BTreeMap::new(),
    )
    .expect("self-derived code-bound check");
    assert_eq!(code_bound_only.evidence_tier(), CODE_BOUND_ONLY_TIER);
    assert!(!code_bound_only.admitted());
    assert!(!code_bound_only.spec_verified());
    assert!(code_bound_only.code_bound());

    // 3. Single-payload native `ByteListLayout::Blake3ByteArrayRef` Gate-17 admission on
    //    BOTH 64 KiB and 128 KiB binaries (`148` CIC steps, `< 1 ms`, ZERO 8 KiB cap!).
    let mut big_artifacts_64k = None;
    for (sz, sym_name) in [
        (65_536usize, "noble_large_64k_kernel"),
        (131_072usize, "noble_large_128k_kernel"),
    ] {
        let mut big_code = vec![0x90u8; sz];
        big_code[sz - 1] = 0xC3;
        let big_artifacts = build_admitted_bytearray_ref_bundle_policy(
            &[ByteArrayRefBundleSymbolInput {
                symbol: sym_name,
                isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
                code_bytes: &big_code,
                stack_bound_bytes: 16,
                spec_id: sym0_spec,
            }],
            spec_id,
            contract_id,
            abi_id,
        )
        .unwrap_or_else(|e| panic!("build {sz} B single-payload ByteArrayRef bundle failed: {e}"));
        assert_eq!(big_artifacts.expected_statements.len(), 1);
        assert_eq!(big_artifacts.symbol_bindings.len(), 1);
        assert!(big_artifacts
            .symbol_bindings
            .values()
            .all(|b| b.code_layout == ByteListLayout::Blake3ByteArrayRef));
        assert_eq!(
            big_artifacts.npkg_bytes, big_artifacts.bytearray_ref_npkg_bytes,
            "single-payload {sz} B bundle npkg_bytes must match ByteArrayRef container"
        );
        assert_eq!(
            big_artifacts.policy_json["symbols"][0]["code_layout"],
            BYTEARRAY_REF_CODE_LAYOUT_TAG
        );
        assert_eq!(
            big_artifacts.policy_json["symbols"][0]["target_root"],
            EVOLVE_BYTEARRAY_REF_TARGET_ROOT
        );

        // Direct FullIsaAdmit (`verify_npkg_v3_embed_admitted`) MUST reject `Blake3ByteArrayRef`
        // fail-closed (`E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT`), while
        // `verify_npkg_v3_and_admit_integrity_only` admits 64 KiB / 128 KiB in exact 148 steps!
        let big_auth = big_artifacts.pinned_auth();
        let big_g17_pol = big_artifacts.consumer_admission_policy(bref_checkpoint);
        let isa_err =
            verify_npkg_v3_embed_admitted(&big_artifacts.npkg_bytes, &big_auth, &big_g17_pol)
                .expect_err("FullIsaAdmit verify_npkg_v3_embed_admitted MUST reject Blake3ByteArrayRef");
        assert_eq!(isa_err.code, E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT);
        let big_admitted = verify_npkg_v3_and_admit_integrity_only(
            &big_artifacts.npkg_bytes,
            &big_auth,
            &big_g17_pol,
        )
        .unwrap_or_else(|e| {
            panic!("direct Gate-17 integrity ByteArrayRef admission failed at {sz} B: {e}")
        });
        assert_eq!(
            big_admitted.semantics_class(),
            ProofSemanticsClass::IntegrityByteBindingOnly
        );
        assert!(big_admitted.view().code_bound());
        assert!(big_admitted.view().authenticated());
        assert_eq!(big_admitted.view().replayed_symbols().len(), 1);
        assert_eq!(
            big_admitted.view().replayed_symbols()[0]
                .kernel_report()
                .steps_used(),
            148
        );

        // Honest CODE_BOUND_ONLY self-derived verification also works on 64 KiB / 128 KiB!
        let big_cbo = build_and_verify_code_bound_npkg_bundle(
            &big_artifacts.npkg_bytes,
            bref_checkpoint,
            &BTreeMap::new(),
        )
        .unwrap_or_else(|e| panic!("CODE_BOUND_ONLY verify failed at {sz} B: {e}"));
        assert_eq!(big_cbo.evidence_tier(), CODE_BOUND_ONLY_TIER);
        assert!(!big_cbo.admitted());
        assert!(!big_cbo.spec_verified());
        assert!(big_cbo.code_bound());

        let bref_verified = verify_bytearray_ref_npkg_bundle_with_consumer_policy(
            &big_artifacts.npkg_bytes,
            &big_auth,
            bref_checkpoint,
            &big_artifacts.expected_symbol_spec_ids,
            &big_artifacts.reflective_statements,
            &big_artifacts.reflective_bindings,
        )
        .unwrap_or_else(|e| panic!("{sz} B ByteArrayRef bundle must verify via Gate-17: {e}"));
        assert_eq!(bref_verified.schema(), BYTEARRAY_REF_BUNDLE_SCHEMA_V1);
        assert!(bref_verified.bytearray_ref_verified());
        assert!(bref_verified.code_bound());
        assert!(bref_verified.gate17_admitted());
        assert_eq!(
            bref_verified.max_cic_steps(),
            148,
            "expected exact 148 O(1) CIC steps for {sz} B Gate-17 bundle"
        );
        eprintln!(
            "RELEASE_BUNDLE_VERIFY size={:>6}B gate17_1sym_us={} bref_cic_steps={} bref_verify_us={}",
            sz,
            gate17_us,
            bref_verified.max_cic_steps(),
            bref_verified.total_verify_us(),
        );
        if sz == 65_536 {
            big_artifacts_64k = Some(big_artifacts);
        }
    }
    let big_artifacts = big_artifacts_64k.expect("64 KiB artifacts");
    let big_auth = big_artifacts.pinned_auth();

    // 3b. Audit2-M3: 1-symbol `.npkg` MUST be REJECTED against a 2-symbol consumer policy!
    let single_sym_artifacts = build_admitted_bytearray_ref_bundle_policy(
        &[ByteArrayRefBundleSymbolInput {
            symbol: "noble_zero_ret",
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            code_bytes: &sym0_code,
            stack_bound_bytes: 0,
            spec_id: sym0_spec,
        }],
        spec_id,
        contract_id,
        abi_id,
    )
    .expect("build 1-symbol ByteArrayRef bundle");
    let single_auth = single_sym_artifacts.pinned_auth();
    let err_missing_sym = verify_bytearray_ref_npkg_bundle_with_consumer_policy(
        &single_sym_artifacts.bytearray_ref_npkg_bytes,
        &single_auth,
        bref_checkpoint,
        &artifacts.expected_symbol_spec_ids,
        &artifacts.reflective_statements,
        &artifacts.reflective_bindings,
    )
    .expect_err("1-symbol .npkg MUST be rejected against 2-symbol consumer policy");
    assert!(
        err_missing_sym.contains(E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID),
        "expected {E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}, got: {err_missing_sym}"
    );

    // 4. Negative controls: 1-bit tamper in Gate-17 `.npkg` v3 MUST fail closed!
    let mut tampered_npkg = beh.npkg_bytes.clone();
    let mid = tampered_npkg.len() / 2;
    tampered_npkg[mid] ^= 0x01;
    let err_g17_tamper = verify_code_bound_npkg_bundle_with_consumer_policy(
        &tampered_npkg,
        &beh.auth,
        &beh_policy,
        beh.policy_json,
    )
    .expect_err("1-bit tampered Gate-17 .npkg v3 MUST fail closed");
    assert!(!err_g17_tamper.is_empty());

    // 5. Negative controls: 1-bit tamper in 64 KiB ByteArrayRef `.npkg` v3 MUST fail closed!
    let mut tampered_bref = big_artifacts.bytearray_ref_npkg_bytes.clone();
    let bmid = tampered_bref.len() / 2;
    tampered_bref[bmid] ^= 0x80;
    let err_bref_tamper = verify_bytearray_ref_npkg_bundle_with_consumer_policy(
        &tampered_bref,
        &big_auth,
        bref_checkpoint,
        &big_artifacts.expected_symbol_spec_ids,
        &big_artifacts.reflective_statements,
        &big_artifacts.reflective_bindings,
    )
    .expect_err("1-bit tampered ByteArrayRef .npkg v3 MUST fail closed");
    assert!(err_bref_tamper.contains(E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID));

    // 6. Unauthenticated ByteArrayRef `.npkg` v3 MUST fail closed!
    let unauth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: None,
        expected_artifact_blake3: None,
    };
    let err_unauth = verify_bytearray_ref_npkg_bundle_with_consumer_policy(
        &big_artifacts.bytearray_ref_npkg_bytes,
        &unauth,
        bref_checkpoint,
        &big_artifacts.expected_symbol_spec_ids,
        &big_artifacts.reflective_statements,
        &big_artifacts.reflective_bindings,
    )
    .expect_err("unauthenticated ByteArrayRef bundle MUST fail closed");
    assert!(err_unauth.contains(E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID));
}

struct ConsumerBehavioralFixture {
    checkpoint: noble_verify_core::lean_kernel_nostd::BaseEnvCheckpoint,
    npkg_bytes: Vec<u8>,
    auth: NpkgV3Auth<'static>,
    statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
    bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    spec_ids: BTreeMap<(String, String), [u8; 32]>,
    policy_json: serde_json::Value,
}

fn build_non_reflexive_consumer_behavioral_fixture(
    code: &[u8],
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
) -> ConsumerBehavioralFixture {
    const CONSUMER_BASE: &str = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}\n",
        "{\"il\":1,\"succ\":0}\n",
        "{\"ie\":0,\"sort\":1}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"zero\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"succ\"}}\n",
        "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}\n",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"n\"}}\n",
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":4,\"type\":1},\"ie\":2}\n",
        "{\"in\":5,\"str\":{\"pre\":1,\"str\":\"rec\"}}\n",
        "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"u\"}}\n",
        "{\"il\":2,\"param\":6}\n",
        "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"motive\"}}\n",
        "{\"in\":8,\"str\":{\"pre\":0,\"str\":\"t\"}}\n",
        "{\"ie\":3,\"sort\":2}\n",
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":8,\"type\":1},\"ie\":4}\n",
        "{\"in\":9,\"str\":{\"pre\":0,\"str\":\"zero\"}}\n",
        "{\"bvar\":0,\"ie\":5}\n",
        "{\"const\":{\"name\":2,\"us\":[]},\"ie\":6}\n",
        "{\"app\":{\"arg\":6,\"fn\":5},\"ie\":7}\n",
        "{\"in\":10,\"str\":{\"pre\":0,\"str\":\"succ\"}}\n",
        "{\"in\":11,\"str\":{\"pre\":0,\"str\":\"n_ih\"}}\n",
        "{\"bvar\":2,\"ie\":8}\n",
        "{\"app\":{\"arg\":5,\"fn\":8},\"ie\":9}\n",
        "{\"bvar\":3,\"ie\":10}\n",
        "{\"const\":{\"name\":3,\"us\":[]},\"ie\":11}\n",
        "{\"bvar\":1,\"ie\":12}\n",
        "{\"app\":{\"arg\":12,\"fn\":11},\"ie\":13}\n",
        "{\"app\":{\"arg\":13,\"fn\":10},\"ie\":14}\n",
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":14,\"name\":11,\"type\":9},\"ie\":15}\n",
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":15,\"name\":4,\"type\":1},\"ie\":16}\n",
        "{\"app\":{\"arg\":5,\"fn\":10},\"ie\":17}\n",
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":17,\"name\":8,\"type\":1},\"ie\":18}\n",
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":18,\"name\":10,\"type\":16},\"ie\":19}\n",
        "{\"forallE\":{\"binderInfo\":\"default\",\"body\":19,\"name\":9,\"type\":7},\"ie\":20}\n",
        "{\"forallE\":{\"binderInfo\":\"implicit\",\"body\":20,\"name\":7,\"type\":4},\"ie\":21}\n",
        "{\"ie\":22,\"lam\":{\"binderInfo\":\"default\",\"body\":12,\"name\":10,\"type\":16}}\n",
        "{\"ie\":23,\"lam\":{\"binderInfo\":\"default\",\"body\":22,\"name\":9,\"type\":7}}\n",
        "{\"ie\":24,\"lam\":{\"binderInfo\":\"default\",\"body\":23,\"name\":7,\"type\":4}}\n",
        "{\"app\":{\"arg\":5,\"fn\":12},\"ie\":25}\n",
        "{\"const\":{\"name\":5,\"us\":[2]},\"ie\":26}\n",
        "{\"app\":{\"arg\":10,\"fn\":26},\"ie\":27}\n",
        "{\"app\":{\"arg\":8,\"fn\":27},\"ie\":28}\n",
        "{\"app\":{\"arg\":12,\"fn\":28},\"ie\":29}\n",
        "{\"app\":{\"arg\":5,\"fn\":29},\"ie\":30}\n",
        "{\"app\":{\"arg\":30,\"fn\":25},\"ie\":31}\n",
        "{\"ie\":32,\"lam\":{\"binderInfo\":\"default\",\"body\":31,\"name\":4,\"type\":1}}\n",
        "{\"ie\":33,\"lam\":{\"binderInfo\":\"default\",\"body\":32,\"name\":10,\"type\":16}}\n",
        "{\"ie\":34,\"lam\":{\"binderInfo\":\"default\",\"body\":33,\"name\":9,\"type\":7}}\n",
        "{\"ie\":35,\"lam\":{\"binderInfo\":\"default\",\"body\":34,\"name\":7,\"type\":4}}\n",
        "{\"inductive\":{\"ctors\":[{\"cidx\":0,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[],",
        "\"name\":2,\"numFields\":0,\"numParams\":0,\"type\":1},{\"cidx\":1,\"induct\":1,",
        "\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"numFields\":1,\"numParams\":0,\"type\":2}],",
        "\"recs\":[{\"all\":[1],\"isUnsafe\":false,\"k\":false,\"levelParams\":[6],\"name\":5,",
        "\"numIndices\":0,\"numMinors\":2,\"numMotives\":1,\"numParams\":0,\"rules\":[",
        "{\"ctor\":2,\"nfields\":0,\"rhs\":24},{\"ctor\":3,\"nfields\":1,\"rhs\":35}],\"type\":21}],",
        "\"types\":[{\"all\":[1],\"ctors\":[2,3],\"isRec\":true,\"isReflexive\":false,",
        "\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,",
        "\"numParams\":0,\"type\":0}]}}\n",
        "{\"in\":12,\"str\":{\"pre\":0,\"str\":\"a\"}}\n",
        "{\"in\":13,\"str\":{\"pre\":0,\"str\":\"b\"}}\n",
        "{\"in\":14,\"str\":{\"pre\":0,\"str\":\"x\"}}\n",
        "{\"in\":15,\"str\":{\"pre\":0,\"str\":\"xs\"}}\n",
        "{\"in\":16,\"str\":{\"pre\":0,\"str\":\"inst\"}}\n",
        "{\"in\":17,\"str\":{\"pre\":0,\"str\":\"UInt8\"}}\n",
        "{\"in\":18,\"str\":{\"pre\":17,\"str\":\"mk\"}}\n",
        "{\"in\":19,\"str\":{\"pre\":0,\"str\":\"List\"}}\n",
        "{\"in\":20,\"str\":{\"pre\":19,\"str\":\"nil\"}}\n",
        "{\"in\":21,\"str\":{\"pre\":19,\"str\":\"cons\"}}\n",
        "{\"in\":22,\"str\":{\"pre\":0,\"str\":\"OfNat\"}}\n",
        "{\"in\":23,\"str\":{\"pre\":22,\"str\":\"mk\"}}\n",
        "{\"in\":24,\"str\":{\"pre\":22,\"str\":\"ofNat\"}}\n",
        "{\"in\":25,\"str\":{\"pre\":17,\"str\":\"instOfNat\"}}\n",
        "{\"in\":26,\"str\":{\"pre\":0,\"str\":\"Eq\"}}\n",
        "{\"in\":27,\"str\":{\"pre\":26,\"str\":\"refl\"}}\n",
        "{\"in\":28,\"str\":{\"pre\":0,\"str\":\"ConsumerBehaviorFlat\"}}\n",
        "{\"in\":29,\"str\":{\"pre\":0,\"str\":\"ConsumerBehaviorFlat_ok\"}}\n",
        "{\"in\":30,\"str\":{\"pre\":0,\"str\":\"ConsumerBehaviorChunked\"}}\n",
        "{\"in\":31,\"str\":{\"pre\":0,\"str\":\"ConsumerBehaviorChunked_ok\"}}\n",
        "{\"il\":3,\"succ\":2}\n",
        "{\"ie\":36,\"sort\":0}\n",
        "{\"ie\":37,\"sort\":3}\n",
        "{\"ie\":38,\"const\":{\"name\":17,\"us\":[]}}\n",
        "{\"ie\":39,\"forallE\":{\"binderInfo\":\"default\",\"body\":38,\"name\":4,\"type\":1}}\n",
        "{\"ie\":40,\"const\":{\"name\":18,\"us\":[]}}\n",
        "{\"inductive\":{\"types\":[{\"name\":17,\"levelParams\":[],\"type\":0,\"numParams\":0,",
        "\"numIndices\":0,\"all\":[17],\"ctors\":[18],\"numNested\":0,\"isRec\":false,",
        "\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":18,\"levelParams\":[],",
        "\"type\":39,\"induct\":17,\"cidx\":0,\"numParams\":0,\"numFields\":1,",
        "\"isUnsafe\":false}],\"recs\":[]}}\n",
        "{\"ie\":41,\"forallE\":{\"binderInfo\":\"default\",\"body\":37,\"name\":12,\"type\":37}}\n",
        "{\"ie\":42,\"const\":{\"name\":19,\"us\":[2]}}\n",
        "{\"ie\":43,\"app\":{\"arg\":5,\"fn\":42}}\n",
        "{\"ie\":44,\"forallE\":{\"binderInfo\":\"default\",\"body\":43,\"name\":12,\"type\":37}}\n",
        "{\"ie\":45,\"app\":{\"arg\":12,\"fn\":42}}\n",
        "{\"ie\":46,\"app\":{\"arg\":8,\"fn\":42}}\n",
        "{\"ie\":47,\"forallE\":{\"binderInfo\":\"default\",\"body\":46,\"name\":15,\"type\":45}}\n",
        "{\"ie\":48,\"forallE\":{\"binderInfo\":\"default\",\"body\":47,\"name\":14,\"type\":5}}\n",
        "{\"ie\":49,\"forallE\":{\"binderInfo\":\"default\",\"body\":48,\"name\":12,\"type\":37}}\n",
        "{\"inductive\":{\"types\":[{\"name\":19,\"levelParams\":[6],\"type\":41,\"numParams\":1,",
        "\"numIndices\":0,\"all\":[19],\"ctors\":[20,21],\"numNested\":0,\"isRec\":true,",
        "\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":20,\"levelParams\":[6],",
        "\"type\":44,\"induct\":19,\"cidx\":0,\"numParams\":1,\"numFields\":0,\"isUnsafe\":false},",
        "{\"name\":21,\"levelParams\":[6],\"type\":49,\"induct\":19,\"cidx\":1,\"numParams\":1,",
        "\"numFields\":2,\"isUnsafe\":false}],\"recs\":[]}}\n",
        "{\"ie\":50,\"forallE\":{\"binderInfo\":\"default\",\"body\":37,\"name\":4,\"type\":1}}\n",
        "{\"ie\":51,\"forallE\":{\"binderInfo\":\"default\",\"body\":50,\"name\":12,\"type\":37}}\n",
        "{\"ie\":52,\"const\":{\"name\":22,\"us\":[2]}}\n",
        "{\"ie\":53,\"app\":{\"arg\":8,\"fn\":52}}\n",
        "{\"ie\":54,\"app\":{\"arg\":12,\"fn\":53}}\n",
        "{\"ie\":55,\"forallE\":{\"binderInfo\":\"default\",\"body\":54,\"name\":14,\"type\":12}}\n",
        "{\"ie\":56,\"forallE\":{\"binderInfo\":\"default\",\"body\":55,\"name\":4,\"type\":1}}\n",
        "{\"ie\":57,\"forallE\":{\"binderInfo\":\"default\",\"body\":56,\"name\":12,\"type\":37}}\n",
        "{\"inductive\":{\"types\":[{\"name\":22,\"levelParams\":[6],\"type\":51,\"numParams\":2,",
        "\"numIndices\":0,\"all\":[22],\"ctors\":[23],\"numNested\":0,\"isRec\":false,",
        "\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":23,\"levelParams\":[6],",
        "\"type\":57,\"induct\":22,\"cidx\":0,\"numParams\":2,\"numFields\":1,",
        "\"isUnsafe\":false}],\"recs\":[]}}\n",
        "{\"ie\":58,\"app\":{\"arg\":12,\"fn\":52}}\n",
        "{\"ie\":59,\"app\":{\"arg\":5,\"fn\":58}}\n",
        "{\"ie\":60,\"forallE\":{\"binderInfo\":\"default\",\"body\":8,\"name\":16,\"type\":59}}\n",
        "{\"ie\":61,\"forallE\":{\"binderInfo\":\"default\",\"body\":60,\"name\":4,\"type\":1}}\n",
        "{\"ie\":62,\"forallE\":{\"binderInfo\":\"default\",\"body\":61,\"name\":12,\"type\":37}}\n",
        "{\"ie\":63,\"proj\":{\"idx\":0,\"struct\":5,\"typeName\":22}}\n",
        "{\"ie\":64,\"lam\":{\"binderInfo\":\"default\",\"body\":63,\"name\":16,\"type\":59}}\n",
        "{\"ie\":65,\"lam\":{\"binderInfo\":\"default\",\"body\":64,\"name\":4,\"type\":1}}\n",
        "{\"ie\":66,\"lam\":{\"binderInfo\":\"default\",\"body\":65,\"name\":12,\"type\":37}}\n",
        "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[6],\"name\":24,\"safety\":\"safe\",\"type\":62,\"value\":66}}\n",
        "{\"ie\":67,\"const\":{\"name\":22,\"us\":[0]}}\n",
        "{\"ie\":68,\"app\":{\"arg\":38,\"fn\":67}}\n",
        "{\"ie\":69,\"app\":{\"arg\":5,\"fn\":68}}\n",
        "{\"ie\":70,\"forallE\":{\"binderInfo\":\"default\",\"body\":69,\"name\":4,\"type\":1}}\n",
        "{\"ie\":71,\"const\":{\"name\":23,\"us\":[0]}}\n",
        "{\"ie\":72,\"app\":{\"arg\":38,\"fn\":71}}\n",
        "{\"ie\":73,\"app\":{\"arg\":5,\"fn\":72}}\n",
        "{\"ie\":74,\"app\":{\"arg\":5,\"fn\":40}}\n",
        "{\"ie\":75,\"app\":{\"arg\":74,\"fn\":73}}\n",
        "{\"ie\":76,\"lam\":{\"binderInfo\":\"default\",\"body\":75,\"name\":4,\"type\":1}}\n",
        "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":25,\"safety\":\"safe\",\"type\":70,\"value\":76}}\n",
        "{\"ie\":77,\"forallE\":{\"binderInfo\":\"default\",\"body\":36,\"name\":13,\"type\":12}}\n",
        "{\"ie\":78,\"forallE\":{\"binderInfo\":\"default\",\"body\":77,\"name\":14,\"type\":5}}\n",
        "{\"ie\":79,\"forallE\":{\"binderInfo\":\"default\",\"body\":78,\"name\":12,\"type\":3}}\n",
        "{\"ie\":80,\"const\":{\"name\":26,\"us\":[2]}}\n",
        "{\"ie\":81,\"app\":{\"arg\":12,\"fn\":80}}\n",
        "{\"ie\":82,\"app\":{\"arg\":5,\"fn\":81}}\n",
        "{\"ie\":83,\"app\":{\"arg\":5,\"fn\":82}}\n",
        "{\"ie\":84,\"forallE\":{\"binderInfo\":\"default\",\"body\":83,\"name\":14,\"type\":5}}\n",
        "{\"ie\":85,\"forallE\":{\"binderInfo\":\"default\",\"body\":84,\"name\":12,\"type\":3}}\n",
        "{\"inductive\":{\"types\":[{\"name\":26,\"levelParams\":[6],\"type\":79,\"numParams\":2,",
        "\"numIndices\":1,\"all\":[26],\"ctors\":[27],\"numNested\":0,\"isRec\":false,",
        "\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":27,\"levelParams\":[6],",
        "\"type\":85,\"induct\":26,\"cidx\":0,\"numParams\":2,\"numFields\":0,",
        "\"isUnsafe\":false}],\"recs\":[]}}\n",
        "{\"ie\":86,\"const\":{\"name\":19,\"us\":[0]}}\n",
        "{\"ie\":87,\"app\":{\"arg\":38,\"fn\":86}}\n",
        "{\"ie\":88,\"app\":{\"arg\":87,\"fn\":86}}\n",
        "{\"ie\":89,\"const\":{\"name\":26,\"us\":[1]}}\n",
        "{\"ie\":90,\"const\":{\"name\":27,\"us\":[1]}}\n",
        "{\"ie\":91,\"app\":{\"arg\":87,\"fn\":89}}\n",
        "{\"ie\":92,\"app\":{\"arg\":5,\"fn\":91}}\n",
        "{\"ie\":93,\"app\":{\"arg\":5,\"fn\":92}}\n",
        "{\"ie\":94,\"forallE\":{\"binderInfo\":\"default\",\"body\":36,\"name\":15,\"type\":87}}\n",
        "{\"ie\":95,\"lam\":{\"binderInfo\":\"default\",\"body\":93,\"name\":15,\"type\":87}}\n",
        "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":28,\"safety\":\"safe\",\"type\":94,\"value\":95}}\n",
        "{\"ie\":96,\"const\":{\"name\":28,\"us\":[]}}\n",
        "{\"ie\":97,\"app\":{\"arg\":5,\"fn\":96}}\n",
        "{\"ie\":98,\"forallE\":{\"binderInfo\":\"default\",\"body\":97,\"name\":15,\"type\":87}}\n",
        "{\"ie\":99,\"app\":{\"arg\":87,\"fn\":90}}\n",
        "{\"ie\":100,\"app\":{\"arg\":5,\"fn\":99}}\n",
        "{\"ie\":101,\"lam\":{\"binderInfo\":\"default\",\"body\":100,\"name\":15,\"type\":87}}\n",
        "{\"thm\":{\"levelParams\":[],\"name\":29,\"type\":98,\"value\":101}}\n",
        "{\"ie\":102,\"app\":{\"arg\":88,\"fn\":89}}\n",
        "{\"ie\":103,\"app\":{\"arg\":5,\"fn\":102}}\n",
        "{\"ie\":104,\"app\":{\"arg\":5,\"fn\":103}}\n",
        "{\"ie\":105,\"forallE\":{\"binderInfo\":\"default\",\"body\":36,\"name\":15,\"type\":88}}\n",
        "{\"ie\":106,\"lam\":{\"binderInfo\":\"default\",\"body\":104,\"name\":15,\"type\":88}}\n",
        "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":30,\"safety\":\"safe\",\"type\":105,\"value\":106}}\n",
        "{\"ie\":107,\"const\":{\"name\":30,\"us\":[]}}\n",
        "{\"ie\":108,\"app\":{\"arg\":5,\"fn\":107}}\n",
        "{\"ie\":109,\"forallE\":{\"binderInfo\":\"default\",\"body\":108,\"name\":15,\"type\":88}}\n",
        "{\"ie\":110,\"app\":{\"arg\":88,\"fn\":90}}\n",
        "{\"ie\":111,\"app\":{\"arg\":5,\"fn\":110}}\n",
        "{\"ie\":112,\"lam\":{\"binderInfo\":\"default\",\"body\":111,\"name\":15,\"type\":88}}\n",
        "{\"thm\":{\"levelParams\":[],\"name\":31,\"type\":109,\"value\":112}}\n",
        "{\"ie\":113,\"const\":{\"name\":20,\"us\":[0]}}\n",
        "{\"ie\":114,\"app\":{\"arg\":38,\"fn\":113}}\n",
        "{\"ie\":115,\"app\":{\"arg\":87,\"fn\":113}}\n",
        "{\"ie\":116,\"const\":{\"name\":21,\"us\":[0]}}\n",
        "{\"ie\":117,\"app\":{\"arg\":38,\"fn\":116}}\n",
        "{\"ie\":118,\"app\":{\"arg\":87,\"fn\":116}}\n",
        "{\"ie\":119,\"const\":{\"name\":24,\"us\":[0]}}\n",
        "{\"ie\":120,\"app\":{\"arg\":38,\"fn\":119}}\n",
        "{\"ie\":121,\"const\":{\"name\":25,\"us\":[]}}\n",
        "{\"ie\":122,\"const\":{\"name\":29,\"us\":[]}}\n",
        "{\"ie\":123,\"const\":{\"name\":31,\"us\":[]}}\n"
    );

    let limits = KernelCheckLimits::default_nostd();
    let cp = checkpoint_base_env(
        CONSUMER_BASE.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        8 * 1024 * 1024,
        &limits,
    )
    .expect("consumer base checkpoint");

    let encode_nld1 = |bytes: &[u8]| -> Vec<u8> {
        let mut full = String::from(CONSUMER_BASE);
        full.push_str(
            "{\"in\":32,\"str\":{\"pre\":0,\"str\":\"ConsumerCode\"}}\n\
             {\"in\":33,\"str\":{\"pre\":0,\"str\":\"ConsumerSpec\"}}\n\
             {\"in\":34,\"str\":{\"pre\":33,\"str\":\"refines_ok\"}}\n",
        );
        let mut next_ie: u32 = 124;
        let mut bcache = [None; 256];
        let mut outer_tail = 115u32;
        for chunk in bytes.chunks(16).rev() {
            let mut inner = 114u32;
            for &b in chunk.iter().rev() {
                let elem = if let Some(e) = bcache[usize::from(b)] {
                    e
                } else {
                    let lit = next_ie;
                    next_ie += 1;
                    full.push_str(&format!("{{\"ie\":{lit},\"natVal\":\"{b}\"}}\n"));
                    let ofn = next_ie;
                    next_ie += 1;
                    full.push_str(&format!(
                        "{{\"ie\":{ofn},\"app\":{{\"fn\":120,\"arg\":{lit}}}}}\n"
                    ));
                    let inst = next_ie;
                    next_ie += 1;
                    full.push_str(&format!(
                        "{{\"ie\":{inst},\"app\":{{\"fn\":121,\"arg\":{lit}}}}}\n"
                    ));
                    let el = next_ie;
                    next_ie += 1;
                    full.push_str(&format!(
                        "{{\"ie\":{el},\"app\":{{\"fn\":{ofn},\"arg\":{inst}}}}}\n"
                    ));
                    bcache[usize::from(b)] = Some(el);
                    el
                };
                let c1 = next_ie;
                next_ie += 1;
                full.push_str(&format!(
                    "{{\"ie\":{c1},\"app\":{{\"fn\":117,\"arg\":{elem}}}}}\n"
                ));
                let c2 = next_ie;
                next_ie += 1;
                full.push_str(&format!(
                    "{{\"ie\":{c2},\"app\":{{\"fn\":{c1},\"arg\":{inner}}}}}\n"
                ));
                inner = c2;
            }
            let oc1 = next_ie;
            next_ie += 1;
            full.push_str(&format!(
                "{{\"ie\":{oc1},\"app\":{{\"fn\":118,\"arg\":{inner}}}}}\n"
            ));
            let oc2 = next_ie;
            next_ie += 1;
            full.push_str(&format!(
                "{{\"ie\":{oc2},\"app\":{{\"fn\":{oc1},\"arg\":{outer_tail}}}}}\n"
            ));
            outer_tail = oc2;
        }
        let code_c = next_ie;
        let ty = next_ie + 1;
        let val = next_ie + 2;
        full.push_str(&format!(
            "{{\"ie\":{code_c},\"const\":{{\"name\":32,\"us\":[]}}}}\n\
             {{\"ie\":{ty},\"app\":{{\"fn\":107,\"arg\":{code_c}}}}}\n\
             {{\"ie\":{val},\"app\":{{\"fn\":123,\"arg\":{code_c}}}}}\n\
             {{\"def\":{{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":32,\
             \"safety\":\"safe\",\"type\":88,\"value\":{outer_tail}}}}}\n\
             {{\"thm\":{{\"levelParams\":[],\"name\":34,\"type\":{ty},\"value\":{val}}}}}\n"
        ));
        encode_delta_from_text_export(&full, cp.base_decl_names(), cp.closure_blake3())
            .expect("encode consumer nld1")
    };

    let stmt = OptionBNoStdExprAst::app(
        OptionBNoStdExprAst::Const("ConsumerBehaviorChunked".to_string()),
        OptionBNoStdExprAst::Const("ConsumerCode".to_string()),
    );
    let empty_nld1 = encode_nld1(&[]);
    let meaning_pin = derive_delta_meaning_closure_blake3(
        &cp,
        &empty_nld1,
        &stmt,
        "ConsumerCode",
        ByteListLayout::ChunkedListU8,
        limits,
    )
    .expect("consumer meaning pin");

    let nld1 = encode_nld1(code);
    let built_elf = build_elf64_shared_object(
        &[ElfKernelInput {
            symbol: "noble_zero_ret".to_string(),
            bytes: code.to_vec(),
            stack_bound_bytes: 0,
        }],
        62,
    )
    .expect("build elf");
    let sym = NpkgV3BuildSymbol {
        name: "noble_zero_ret",
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id,
        target_root: "ConsumerSpec.refines_ok",
        nld1_bytes: &nld1,
    };
    let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: b"consumer-behavioral-fixture",
        exec_text_bytes: &built_elf.text_bytes,
        payload_bytes: &built_elf.elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build consumer npkg");
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(spec_id),
        expected_exec_text_blake3: Some(*blake3::hash(&built_elf.text_bytes).as_bytes()),
        expected_artifact_blake3: Some(*blake3::hash(&built_elf.elf).as_bytes()),
    };
    let key = (
        NpkgCoreIsaProfile::X86_64Avx2.as_str().to_string(),
        "noble_zero_ret".to_string(),
    );
    let mut stmts = BTreeMap::new();
    stmts.insert(key.clone(), stmt);
    let mut bindings = BTreeMap::new();
    bindings.insert(
        key.clone(),
        DeltaCodeBinding {
            code_def: "ConsumerCode".to_string(),
            code_layout: ByteListLayout::ChunkedListU8,
            meaning_closure_blake3: meaning_pin,
        },
    );
    let mut spec_ids = BTreeMap::new();
    spec_ids.insert(key, spec_id);
    let policy_json = json!({
        "schema": ADMISSION_POLICY_SCHEMA_V1,
        "symbols": [{
            "isa": NpkgCoreIsaProfile::X86_64Avx2.as_str(),
            "symbol": "noble_zero_ret",
            "spec_id": encode_hex(&spec_id),
            "target_root": "ConsumerSpec.refines_ok",
            "expected_statement": {
                "app": [
                    { "const": "ConsumerBehaviorChunked" },
                    { "const": "ConsumerCode" }
                ]
            },
            "code_def": "ConsumerCode",
            "code_layout": "chunked_list_u8",
            "meaning_closure_blake3": encode_hex(&meaning_pin),
        }],
    });
    ConsumerBehavioralFixture {
        checkpoint: cp,
        npkg_bytes: npkg,
        auth,
        statements: stmts,
        bindings,
        spec_ids,
        policy_json,
    }
}

#[test]
fn test4_audit2_c1_prove_admitted_cannot_launder_tautology_or_evict_proof_incumbent() {
    let tmp = fresh_temp_dir("audit2-c1-incumbent");
    let kernel_path = tmp.join("foundry_dyn_xor.nssa");
    fs::write(&kernel_path, FROZEN_XOR_SPEC_NSSA).expect("write frozen spec");
    let store_dir = tmp.join("ucm-store");
    fs::create_dir_all(&store_dir).expect("create store dir");

    let prog = parse_store_world_ssa(FROZEN_XOR_SPEC_NSSA).expect("parse kernel");
    let (spec_id_bytes, contract_id, abi_id) = compute_store_world_4layer_identities(
        &prog,
        None,
        b"x86_64-avx2\0sysv_amd64_storeworld_4arg",
    )
    .expect("4-layer identities");
    let spec_hex = Blake3Hex32::from_bytes(spec_id_bytes);

    // 1. Direct regression check: `promote_evolve_candidate_proof_admitted` MUST reject any
    //    Gate-17 `NpkgV3Admitted` built from `NobleEvolveAutoCodeBoundChunked` (`Eq xs xs`)!
    let base_art =
        compile_store_world_ssa_to_linked_elf(FROZEN_XOR_SPEC_NSSA, None).expect("baseline");
    let text_bytes = &base_art.linked_text_bytes;
    let built_elf = build_elf64_shared_object(
        &[ElfKernelInput {
            symbol: prog.fn_name().to_string(),
            bytes: text_bytes.clone(),
            stack_bound_bytes: base_art.static_stack_bound_bytes as u64,
        }],
        62,
    )
    .expect("build elf64");
    let taut_nld1 = encode_evolve_chunked_code_binding_nld1(text_bytes).expect("chunked nld1");
    let taut_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: spec_id_bytes,
        contract_id,
        abi_id,
        metadata_bytes: b"tautology-attack",
        exec_text_bytes: text_bytes,
        payload_bytes: &built_elf.elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[NpkgV3BuildSymbol {
            name: prog.fn_name(),
            exec_offset: 0,
            size_bytes: text_bytes.len() as u32,
            stack_bound_bytes: base_art.static_stack_bound_bytes as u32,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: spec_id_bytes,
            target_root: EVOLVE_CHUNKED_TARGET_ROOT,
            nld1_bytes: &taut_nld1,
        }],
    })
    .expect("build taut npkg");
    let evolve_cp = evolve_base_checkpoint().expect("evolve cp");
    let evolve_pin = evolve_chunked_meaning_pin().expect("evolve pin");
    let key = (
        NpkgCoreIsaProfile::X86_64Avx2.as_str().to_string(),
        prog.fn_name().to_string(),
    );
    let mut taut_stmts = BTreeMap::new();
    taut_stmts.insert(key.clone(), evolve_chunked_expected_stmt());
    let mut taut_bindings = BTreeMap::new();
    taut_bindings.insert(
        key.clone(),
        DeltaCodeBinding {
            code_def: EVOLVE_CHUNKED_CODE_DEF.to_string(),
            code_layout: ByteListLayout::ChunkedListU8,
            meaning_closure_blake3: evolve_pin,
        },
    );
    let mut taut_specs = BTreeMap::new();
    taut_specs.insert(key.clone(), spec_id_bytes);
    let taut_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(spec_id_bytes),
        expected_exec_text_blake3: Some(*blake3::hash(text_bytes).as_bytes()),
        expected_artifact_blake3: Some(*blake3::hash(&built_elf.elf).as_bytes()),
    };
    let taut_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: evolve_cp,
        expected_symbol_spec_ids: Some(&taut_specs),
        expected_statements: &taut_stmts,
        symbol_bindings: &taut_bindings,
        limits: KernelCheckLimits {
            max_steps: 50_000_000,
            max_depth: 4096,
            max_expr_nodes: 4_000_000,
            max_decls: 100_000,
        },
    };
    let (_, taut_admitted) =
        verify_npkg_v3_embed_admitted(&taut_npkg, &taut_auth, &taut_policy).expect("g17 admit");

    {
        let mut sharded = ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("sharded");
        let taut_err = promote_evolve_candidate_proof_admitted(
            &mut sharded,
            None,
            &taut_admitted,
            &taut_npkg,
            ParetoCandidateMetrics {
                step_bound: 10,
                ct_level: 0,
                dep_cut_mask: 0,
            },
        )
        .expect_err("Eq xs xs tautology MUST be forbidden from ProofAdmitted");
        assert!(
            taut_err.contains(E_EVOLVE_TAUTOLOGY_FORBIDDEN),
            "expected {E_EVOLVE_TAUTOLOGY_FORBIDDEN}, got: {taut_err}"
        );

        // 1b. Native single-payload ByteArrayRef Gate-17 `NpkgV3Admitted` (64 KiB, 148 CIC steps)
        //     MUST ALSO be rejected from `ProofAdmitted` by `promote_evolve_candidate_proof_admitted`!
        let mut large_code = vec![0x90u8; 65_536];
        large_code[65_535] = 0xC3;
        let large_elf = build_elf64_shared_object(
            &[ElfKernelInput {
                symbol: prog.fn_name().to_string(),
                bytes: large_code.clone(),
                stack_bound_bytes: 0,
            }],
            62,
        )
        .expect("build 64k elf64");
        let bref_nld1 = encode_evolve_bytearray_ref_nld1(&large_code).expect("64k bref nld1");
        let bref_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: spec_id_bytes,
            contract_id,
            abi_id,
            metadata_bytes: b"bref-tautology-attack",
            exec_text_bytes: &large_code,
            payload_bytes: &large_elf.elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &[NpkgV3BuildSymbol {
                name: prog.fn_name(),
                exec_offset: 0,
                size_bytes: large_code.len() as u32,
                stack_bound_bytes: 0,
                isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
                spec_id: spec_id_bytes,
                target_root: EVOLVE_BYTEARRAY_REF_TARGET_ROOT,
                nld1_bytes: &bref_nld1,
            }],
        })
        .expect("build 64k bref npkg");
        let bref_cp = evolve_bytearray_ref_base_checkpoint().expect("bref cp");
        let bref_pin = evolve_bytearray_ref_meaning_pin().expect("bref pin");
        let mut bref_stmts = BTreeMap::new();
        bref_stmts.insert(key.clone(), evolve_bytearray_ref_expected_stmt());
        let mut bref_bindings = BTreeMap::new();
        bref_bindings.insert(
            key.clone(),
            DeltaCodeBinding {
                code_def: EVOLVE_BYTEARRAY_REF_CODE_DEF.to_string(),
                code_layout: ByteListLayout::Blake3ByteArrayRef,
                meaning_closure_blake3: bref_pin,
            },
        );
        let bref_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: Some(spec_id_bytes),
            expected_exec_text_blake3: Some(*blake3::hash(&large_code).as_bytes()),
            expected_artifact_blake3: Some(*blake3::hash(&large_elf.elf).as_bytes()),
        };
        let bref_policy = NpkgV3AdmissionPolicy {
            base_checkpoint: bref_cp,
            expected_symbol_spec_ids: Some(&taut_specs),
            expected_statements: &bref_stmts,
            symbol_bindings: &bref_bindings,
            limits: KernelCheckLimits {
                max_steps: 20_000_000,
                max_depth: 512,
                max_expr_nodes: 1_000_000,
                max_decls: 100_000,
            },
        };
        // FullIsaAdmit (`verify_npkg_v3_embed_admitted`) MUST reject `Blake3ByteArrayRef` at the
        // TCB boundary so `NpkgV3Admitted` (and thus `ProofAdmitted`) can NEVER be minted from it!
        let bref_isa_err =
            verify_npkg_v3_embed_admitted(&bref_npkg, &bref_auth, &bref_policy)
                .expect_err("64k ByteArrayRef MUST be rejected from FullIsaAdmit");
        assert_eq!(bref_isa_err.code, E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT);
        // IntegrityOnlyAdmit succeeds in exact 148 CIC steps and yields `NpkgV3IntegrityAdmitted`
        // (`ProofSemanticsClass::IntegrityByteBindingOnly`), which cannot satisfy `ProofAdmitted`.
        let bref_admitted =
            verify_npkg_v3_and_admit_integrity_only(&bref_npkg, &bref_auth, &bref_policy)
                .expect("64k ByteArrayRef integrity-only Gate-17 admit");
        assert_eq!(
            bref_admitted.semantics_class(),
            ProofSemanticsClass::IntegrityByteBindingOnly
        );
        assert_eq!(
            bref_admitted.view().replayed_symbols()[0]
                .kernel_report()
                .steps_used(),
            148
        );
    }

    // 2. Seed a pre-existing `ProofAdmitted` incumbent with HUGE step_bound (999_999_999) so any
    //    faster/smaller evolved candidate WOULD evict it if `--prove-admitted` laundered tiers!
    let inc_cand = AdmittedParetoCandidate::from_npkg_v3_admitted(
        &taut_admitted,
        &taut_npkg,
        ParetoCandidateMetrics {
            step_bound: 999_999_999,
            ct_level: 0,
            dep_cut_mask: 0,
        },
    )
    .expect("seed ProofAdmitted incumbent");
    let inc_npkg_blob = inc_cand.npkg_blob_blake3().clone();
    let inc_pt_bytes = taut_admitted
        .view()
        .structure()
        .proof_table_slice()
        .to_vec();
    let inc_pt_blob = Blake3Hex32::of_bytes(&inc_pt_bytes);
    {
        let mut sharded = ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("sharded");
        let barrier = StoreWriteBarrier::acquire(&store_dir).expect("barrier");
        let wlock = WorldStoreLock::acquire_under_barrier(&store_dir, &barrier).expect("wlock");
        let wref = AtomicWorldRootRef::open(store_dir.clone()).expect("wref");
        sharded
            .put_blob_verified(&inc_npkg_blob, &taut_npkg)
            .expect("put inc npkg");
        sharded
            .put_blob_verified(&inc_pt_blob, &inc_pt_bytes)
            .expect("put inc pt");
        let ins = insert_pareto_candidate(&mut sharded, None, inc_cand).expect("insert incumbent");
        assert!(ins.admitted_to_frontier());
        let world = commit_world_root(
            &mut sharded,
            WorldRootCommitInput::genesis(None, Some(ins.new_pareto_root().clone()), None, None),
        )
        .expect("commit world");
        wref.compare_and_swap_under_lock(&wlock, None, &world)
            .expect("cas world root");
    }

    // 3. Run BOTH `run_evolve_engine(--prove-admitted)` AND `run_autonomous_synthesis_foundry(--prove-admitted)`
    //    on the SAME store: unproved candidates CANNOT promote to ProofAdmitted and CANNOT evict
    //    the pre-existing ProofAdmitted incumbent!
    let mut evolve_cfg = EvolveCliConfig::new(kernel_path.clone(), store_dir.clone());
    evolve_cfg.prove_admitted = true;
    evolve_cfg.bench_iters = 1_500;
    let evolve_rec = run_evolve_engine(&evolve_cfg).expect("evolve --prove-admitted");
    assert_eq!(evolve_rec.preserved_proof_admitted_incumbents(), 1);
    assert!(evolve_rec
        .verdicts()
        .iter()
        .filter(|v| v.sound())
        .all(|v| v.admission_tier() == "integrity_admitted"));

    let mut foundry_cfg = EvolveCliConfig::new(kernel_path, store_dir.clone());
    foundry_cfg.synthesize = true;
    foundry_cfg.max_rounds = 1;
    foundry_cfg.prove_admitted = true;
    foundry_cfg.bench_iters = 1_500;
    let foundry_rec =
        run_autonomous_synthesis_foundry(&foundry_cfg).expect("foundry --prove-admitted");
    assert_eq!(foundry_rec.preserved_proof_admitted_incumbents(), 1);
    assert!(foundry_rec
        .verdicts()
        .iter()
        .filter(|v| v.sound())
        .all(|v| v.admission_tier() == "integrity_admitted"));

    let sharded = ShardedDiskBlobStore::open_existing(store_dir.join("blobs")).expect("blobs");
    let wref = AtomicWorldRootRef::open_existing(store_dir.clone()).expect("wref");
    let wroot = wref.read_current().expect("read").expect("root");
    let world = load_world_root(&sharded, &wroot).expect("load world");
    let frontier = load_pareto_frontier(
        &sharded,
        world.pareto_egraph_root(),
        &spec_hex,
        NpkgCoreIsaProfile::X86_64Avx2.as_str(),
    )
    .expect("load frontier");
    let proof_entries: Vec<_> = frontier
        .iter()
        .filter(|c| c.admission_tier() == ParetoAdmissionTier::ProofAdmitted)
        .collect();
    assert_eq!(
        proof_entries.len(),
        1,
        "ONLY the pre-existing ProofAdmitted incumbent may sit at ProofAdmitted tier"
    );
    assert_eq!(proof_entries[0].npkg_blob_blake3(), &inc_npkg_blob);
    let optimal = resolve_pareto_optimal(
        &sharded,
        world.pareto_egraph_root(),
        &spec_hex,
        NpkgCoreIsaProfile::X86_64Avx2.as_str(),
        u64::MAX,
        0,
    )
    .expect("resolve optimal")
    .expect("ProofAdmitted incumbent must still resolve");
    assert_eq!(optimal.admission_tier(), ParetoAdmissionTier::ProofAdmitted);
    assert_eq!(optimal.npkg_blob_blake3(), &inc_npkg_blob);

    let _ = fs::remove_dir_all(&tmp);
}
