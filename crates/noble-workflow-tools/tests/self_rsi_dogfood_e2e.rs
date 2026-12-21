#![forbid(unsafe_code)]
//! End-to-end integration tests for the Self-Dogfooding Closed-Loop RSI Foundry
//! (`noble-workflow-tools::self_rsi_loop` + `workflows/noble-self-dogfood-100x-rsi.ncl`).

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_workflow_tools::common::blake3_hex;
use noble_workflow_tools::self_rsi_loop::{
    audit_nssa_spec_contract_two_level_purity, compute_frozen_spec_pin, compute_valence_key_hash,
    enforce_frozen_spec_guard, evaluate_pareto_dominance, find_target, resolve_noble_lower_bin,
    run_fastvc_prefilter, run_self_rsi_campaign, run_stage0_freeze_specs, run_stage1_prefilter,
    run_stage3_distill_feedback, DistilledHintsStoreJson, LoweringRoute, ParetoDecision,
    RouteLoweringMetrics, SelfRsiCampaignConfig, ValenceCacheEntryJson, ValenceCacheStoreJson,
    ValenceCacheVerdict, DISTILL_HINTS_TRUST_ROLE, E_FASTVC_FORBIDDEN_TOKEN, E_FASTVC_OOB_ACCESS,
    E_FASTVC_RO_WRITE, E_FASTVC_SHIFT_OOB, E_FASTVC_TAUTOLOGY_STUB, E_PARETO_REGRESSION,
    E_SPEC_WRITE_FORBIDDEN, E_TWO_LEVEL_SPEC_LEAK, E_VALENCE_CACHE_INVALID, SELF_DOGFOOD_TARGETS,
    SELF_RSI_CAMPAIGN_SCHEMA, SELF_RSI_TRUST_ROLE, TWO_LEVEL_AUDIT_TRUST_ROLE,
    VALENCE_DISTILLED_HINTS_SCHEMA, VALENCE_VERIFICATION_CACHE_SCHEMA,
    VALENCE_VERIFICATION_RECEIPT_SCHEMA, VALENCE_VERIFIER_KIND_NOBLE_NPKG,
};

static E2E_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

fn fresh_tmp_dir(tag: &str) -> PathBuf {
    let n = E2E_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-self-rsi-e2e-{tag}-{}-{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create tmp dir");
    dir
}

#[test]
fn self_rsi_campaign_promotes_pareto_and_grows_distilled_hints_across_rounds() {
    let root = repo_root();
    let tmp = fresh_tmp_dir("campaign");
    let cache_path = tmp.join("valence.verification-cache.v1.json");
    let hints_path = tmp.join("valence.distilled-hints.v1.json");

    let lower_bin = resolve_noble_lower_bin(&root, None)
        .expect("noble-lower binary must be built in target/ or CARGO_TARGET_DIR");

    // Round 1 across the full 12-target self-dogfooding catalog.
    let cfg_r1 = SelfRsiCampaignConfig {
        repo_root: root.clone(),
        out_dir: tmp.clone(),
        round: 1,
        targets: SELF_DOGFOOD_TARGETS.to_vec(),
        cache_path: cache_path.clone(),
        hints_path: hints_path.clone(),
        noble_lower_bin: Some(lower_bin.clone()),
    };
    let r1 = run_self_rsi_campaign(&cfg_r1).expect("Round 1 self-RSI campaign must succeed");

    // Honest trust flags across all stages.
    assert_eq!(r1.schema, SELF_RSI_CAMPAIGN_SCHEMA);
    assert_eq!(r1.trust_role, SELF_RSI_TRUST_ROLE);
    assert!(!r1.independent_kernel_verified);
    assert!(!r1.execution_admitted);
    assert!(!r1.stage0_frozen_specs.independent_kernel_verified);
    assert!(!r1.stage0_frozen_specs.execution_admitted);
    assert!(!r1.stage1_prefilter.independent_kernel_verified);
    assert!(!r1.stage1_prefilter.execution_admitted);
    assert!(!r1.stage2_pareto.independent_kernel_verified);
    assert!(!r1.stage2_pareto.execution_admitted);

    // Stage 0: all 12 self-dogfooding targets frozen & two-level spec purity verified.
    assert_eq!(r1.stage0_frozen_specs.target_count, 12);
    assert!(r1.stage0_frozen_specs.all_frozen);
    assert!(r1.stage0_frozen_specs.two_level_purity_verified);
    assert_eq!(r1.stage0_frozen_specs.two_level_leaks_found, 0);

    // Campaign receipt records two_level_purity_verified, homotopic_routes_evaluated, and two_level_audit.
    assert!(r1.two_level_purity_verified);
    assert!(
        r1.homotopic_routes_evaluated >= 24,
        "expected >= 24 homotopic routes evaluated across 12 targets, got {}",
        r1.homotopic_routes_evaluated
    );
    assert_eq!(r1.two_level_audit.trust_role, TWO_LEVEL_AUDIT_TRUST_ROLE);
    assert!(!r1.two_level_audit.execution_admitted);
    assert!(r1.two_level_audit.two_level_purity_verified);
    assert_eq!(r1.two_level_audit.targets_spec_audited, 12);
    assert_eq!(r1.two_level_audit.level1_leaks_found, 0);
    assert_eq!(
        r1.two_level_audit.homotopic_routes_evaluated,
        r1.homotopic_routes_evaluated
    );
    assert_eq!(
        r1.two_level_audit.homotopic_pareto_dedup.targets_evaluated,
        12
    );
    assert!(
        r1.two_level_audit
            .homotopic_pareto_dedup
            .strictly_separated_targets
            >= 10
    );
    assert_eq!(
        r1.two_level_audit
            .homotopic_pareto_dedup
            .distinct_level0_byte_variants
            + r1.two_level_audit
                .homotopic_pareto_dedup
                .duplicate_byte_routes_deduped,
        r1.homotopic_routes_evaluated
    );

    // Stage 1: all 12 targets pass FastVC with 0 rejections; cache records honest Unknown misses.
    assert_eq!(r1.stage1_prefilter.passed_count, 12);
    assert_eq!(r1.stage1_prefilter.rejected_count, 0);
    assert_eq!(r1.stage1_prefilter.early_cutoff_hits, 0);
    assert_eq!(r1.stage1_prefilter.early_cutoff_misses, 12);

    let cache_after_r1 = ValenceCacheStoreJson::load_or_empty(&cache_path)
        .expect("valence.verification-cache.v1 must validate after Round 1");
    assert_eq!(cache_after_r1.schema, VALENCE_VERIFICATION_CACHE_SCHEMA);
    assert_eq!(cache_after_r1.entries.len(), 12);
    for entry in cache_after_r1.entries.values() {
        assert_eq!(
            entry.verdict,
            ValenceCacheVerdict::Unknown,
            "untrusted self-RSI prefilter must NEVER fabricate verdict=verified"
        );
        assert!(entry.proof_artifact_hash.is_none());
    }

    // Stage 2: real multi-route Pareto promotions across blake3_compress, tv_peephole_equiv, etc.
    assert!(
        r1.stage2_pareto.promoted_count >= 10,
        "expected >= 10 strict Pareto promotions, got {}",
        r1.stage2_pareto.promoted_count
    );
    assert!(r1.stage2_pareto.total_text_bytes_saved > 50_000);
    assert!(r1.stage2_pareto.total_stack_bytes_saved > 15_000);
    for t in &r1.stage2_pareto.targets {
        assert!(
            t.best_text_bytes <= t.baseline_text_bytes,
            "text regression on {}",
            t.target_id
        );
        assert!(
            t.best_stack_bytes <= t.baseline_stack_bytes,
            "stack regression on {}",
            t.target_id
        );
    }
    let blake3_res = r1
        .stage2_pareto
        .targets
        .iter()
        .find(|t| t.target_id == "blake3_compress")
        .expect("blake3_compress target");
    assert!(blake3_res.promoted);
    assert_eq!(blake3_res.promoted_route, LoweringRoute::Superopt);
    assert!(blake3_res.best_text_bytes < blake3_res.baseline_text_bytes);
    assert!(blake3_res.best_stack_bytes < blake3_res.baseline_stack_bytes);

    let tv_peep_res = r1
        .stage2_pareto
        .targets
        .iter()
        .find(|t| t.target_id == "tv_peephole_equiv")
        .expect("tv_peephole_equiv target");
    assert!(tv_peep_res.promoted);
    assert!(tv_peep_res.best_text_bytes < tv_peep_res.baseline_text_bytes);

    // Stage 3: proof_oracle::run_distill produced real hints in valence.distilled-hints.v1.
    let hints_r1 = DistilledHintsStoreJson::load_or_empty(&hints_path)
        .expect("Round 1 valence.distilled-hints.v1 must validate");
    assert_eq!(hints_r1.schema, VALENCE_DISTILLED_HINTS_SCHEMA);
    assert_eq!(hints_r1.trust_role, DISTILL_HINTS_TRUST_ROLE);
    assert!(!hints_r1.independent_kernel_verified);
    assert!(!hints_r1.execution_admitted);
    assert!(hints_r1.total_modules >= 8);
    assert!(hints_r1.total_theorems > 500);
    assert!(hints_r1.total_hints > 100);
    assert_eq!(r1.hints_count_before_round, 0);
    assert_eq!(r1.hints_count_after_round, hints_r1.total_hints);

    // Seed ONE externally verified Valence receipt for `blake3_compress` to verify early-cutoff hit.
    let blake3_spec = r1
        .stage0_frozen_specs
        .specs
        .iter()
        .find(|s| s.target_id == "blake3_compress")
        .expect("blake3_compress frozen spec");
    let mut seeded_cache = cache_after_r1;
    let verified_key = compute_valence_key_hash(
        &blake3_spec.canonical_fn_blake3,
        &blake3_spec.contract_id,
        &blake3_spec.policy_hash,
        VALENCE_VERIFIER_KIND_NOBLE_NPKG,
    );
    let mut repos = BTreeSet::new();
    repos.insert("OnixResearch/noble-lang".to_string());
    let verified_entry = ValenceCacheEntryJson {
        schema: VALENCE_VERIFICATION_RECEIPT_SCHEMA.to_string(),
        key_hash: verified_key.clone(),
        canonical_fn_blake3: blake3_spec.canonical_fn_blake3.clone(),
        contract_hash: blake3_spec.contract_id.clone(),
        policy_hash: blake3_spec.policy_hash.clone(),
        verifier_kind: VALENCE_VERIFIER_KIND_NOBLE_NPKG.to_string(),
        verifier_version: "noble-pcc-option-b/v1".to_string(),
        verdict: ValenceCacheVerdict::Verified,
        proof_artifact_hash: Some(blake3_hex(b"external-triple-kernel-npkg-v3-proof")),
        provenance_badge: ValenceCacheVerdict::Verified.badge().to_string(),
        observed_repos: repos,
    };
    verified_entry.validate().expect("seeded receipt valid");
    seeded_cache.entries.insert(verified_key, verified_entry);
    fs::write(
        &cache_path,
        serde_json::to_string_pretty(&seeded_cache).expect("serialize seeded cache"),
    )
    .expect("write seeded cache");

    // Round 2: must hit early cutoff on blake3_compress, consume Round 1 hints, and grow hints strictly!
    let cfg_r2 = SelfRsiCampaignConfig {
        repo_root: root.clone(),
        out_dir: tmp.clone(),
        round: 2,
        targets: SELF_DOGFOOD_TARGETS.to_vec(),
        cache_path: cache_path.clone(),
        hints_path: hints_path.clone(),
        noble_lower_bin: Some(lower_bin),
    };
    let r2 = run_self_rsi_campaign(&cfg_r2).expect("Round 2 self-RSI campaign must succeed");

    assert_eq!(r2.stage1_prefilter.early_cutoff_hits, 1);
    assert_eq!(r2.stage1_prefilter.early_cutoff_misses, 11);
    assert_eq!(r2.stage1_prefilter.loaded_hints_count, hints_r1.total_hints);
    assert_eq!(r2.hints_count_before_round, hints_r1.total_hints);
    assert!(
        r2.hints_count_after_round > r1.hints_count_after_round,
        "Round 2 must accumulate strictly richer distilled hints ({} > {})",
        r2.hints_count_after_round,
        r1.hints_count_after_round
    );

    let hints_r2 = DistilledHintsStoreJson::load_or_empty(&hints_path)
        .expect("Round 2 valence.distilled-hints.v1 must validate");
    assert!(hints_r2.total_modules > hints_r1.total_modules);
    assert_ne!(hints_r2.hints_digest_blake3, hints_r1.hints_digest_blake3);

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn frozen_spec_guard_rejects_mutated_spec_id_and_tautology_stubs_fail_closed() {
    let root = repo_root();
    let blake3_target = find_target("blake3_compress").expect("blake3_compress target");
    let blake3_src = fs::read_to_string(root.join(blake3_target.nssa_rel))
        .expect("read blake3_compress.nssa");
    let frozen = compute_frozen_spec_pin(&blake3_target, &blake3_src).expect("freeze spec");

    // 1. Alpha-renaming internal variable `%rc` -> `%result_code` preserves frozen spec_id & passes!
    let alpha_renamed = blake3_src.replace("%rc", "%result_code");
    let ok = enforce_frozen_spec_guard(&frozen, &alpha_renamed, None)
        .expect("alpha-renamed body must preserve frozen spec_id");
    assert!(ok.spec_preserved);
    assert!(ok.anti_tautology_ok);
    assert!(ok.two_level_purity_ok);
    assert_eq!(ok.candidate_spec_id, frozen.spec_id);

    // 1b. Injecting Level-0 tokens into frozen Level-1 spec contract MUST fail closed with E_TWO_LEVEL_SPEC_LEAK!
    for leaked_clause in [
        "// @spec return register rax",
        "// @spec load via vmovdqu",
        "// @contract abi sysv_amd64",
        "// @spec load_base 0x401000",
        "// @contract isa x86_64+avx512f",
        "// @spec max_stack_bytes 128",
        "// @contract container NPKG",
        "// @spec isolation wrpkru",
    ] {
        let leaked_src = format!("{leaked_clause}\n{blake3_src}");
        let err_leak = enforce_frozen_spec_guard(&frozen, &leaked_src, None)
            .expect_err("Level-0 leak in spec contract must fail closed");
        assert_eq!(
            err_leak.code, E_TWO_LEVEL_SPEC_LEAK,
            "expected E_TWO_LEVEL_SPEC_LEAK for `{leaked_clause}`, got {err_leak:?}"
        );
        let err_pin = compute_frozen_spec_pin(&blake3_target, &leaked_src)
            .expect_err("Stage 0 pin must reject Level-0 leak in spec contract");
        assert_eq!(err_pin.code, E_TWO_LEVEL_SPEC_LEAK);
    }

    // Parameter named after x86 register `%rax` in signature also fails closed with E_TWO_LEVEL_SPEC_LEAK.
    let reg_param_src = blake3_src.replacen(
        "fn noble_blake3_compress(buf.u8 %ctx, buf.u8 %io, %op: i64, %len: i64) -> i64 {",
        "fn noble_blake3_compress(buf.u8 %ctx, buf.u8 %io, %rax: i64, %len: i64) -> i64 {",
        1,
    );
    let err_reg = audit_nssa_spec_contract_two_level_purity("blake3_compress", &reg_param_src)
        .expect_err("register-named parameter must fail closed");
    assert_eq!(err_reg.code, E_TWO_LEVEL_SPEC_LEAK);

    // 2. Mutating frozen `@pre writable_const 0 128` -> `64` MUST fail closed with E_SPEC_WRITE_FORBIDDEN!
    let mutated_pre = blake3_src.replacen(
        "@pre writable_const 0 128",
        "@pre writable_const 0 64",
        1,
    );
    let err = enforce_frozen_spec_guard(&frozen, &mutated_pre, None)
        .expect_err("mutating @pre contract must be rejected fail-closed");
    assert_eq!(err.code, E_SPEC_WRITE_FORBIDDEN);

    // 3. Explicit forged spec_id override MUST fail closed with E_SPEC_WRITE_FORBIDDEN!
    let forged_spec_id = blake3_hex(b"forged-spec-id");
    let err_override = enforce_frozen_spec_guard(&frozen, &blake3_src, Some(&forged_spec_id))
        .expect_err("forged spec_id override must fail closed");
    assert_eq!(err_override.code, E_SPEC_WRITE_FORBIDDEN);

    // 4. Anti-Goodharting guard MUST reject trivial constant-return stub preserving `@pre`!
    let tautology_stub = r#"
@pre writable_const 0 128
@pre writable_const 1 128
fn noble_blake3_compress(buf.u8 %ctx, buf.u8 %io, %op: i64, %len: i64) -> i64 {
  %c0 = const 0
  ret %c0
}
"#;
    let err_stub = enforce_frozen_spec_guard(&frozen, tautology_stub, None)
        .expect_err("trivial stub must fail closed with E_FASTVC_TAUTOLOGY_STUB");
    assert_eq!(err_stub.code, E_FASTVC_TAUTOLOGY_STUB);
}

#[test]
fn fastvc_rejects_injected_oob_ro_write_shift_and_forbidden_token_under_50ms() {
    let root = repo_root();

    // 1. Injected static OOB load into real blake3_compress.nssa (offset 128 + 4 > 128 B).
    let blake3_src = fs::read_to_string(root.join("kernels/crypto/blake3_compress.nssa"))
        .expect("read blake3_compress.nssa");
    let oob_blake3 = blake3_src.replacen(
        "%cv0 = buf.load.u32 %ctx, %c0",
        "%c128 = const 128\n    %cv0 = buf.load.u32 %ctx, %c128",
        1,
    );
    let oob_res = run_fastvc_prefilter("blake3_compress_oob", &oob_blake3);
    assert!(!oob_res.ok, "injected OOB load must be rejected");
    assert!(
        oob_res.within_50ms_budget,
        "OOB rejection must complete in <50 ms (got {} us)",
        oob_res.elapsed_us
    );
    assert!(oob_res
        .diagnostics
        .iter()
        .any(|d| d.code == E_FASTVC_OOB_ACCESS));
    assert!(!oob_res.independent_kernel_verified);
    assert!(!oob_res.execution_admitted);

    // 2. Injected write into read-only `%src` buffer of real noble_hygiene_scan.nssa.
    let hygiene_src = fs::read_to_string(root.join("kernels/dogfood/noble_hygiene_scan.nssa"))
        .expect("read noble_hygiene_scan.nssa");
    let ro_hygiene = hygiene_src.replacen(
        "buf.store.u64 %out, %c0, %c0",
        "buf.store.u64 %src, %c0, %c0\n  buf.store.u64 %out, %c0, %c0",
        1,
    );
    let ro_res = run_fastvc_prefilter("noble_hygiene_scan_ro", &ro_hygiene);
    assert!(!ro_res.ok, "injected write to read-only buffer must fail");
    assert!(ro_res.within_50ms_budget);
    assert!(ro_res
        .diagnostics
        .iter()
        .any(|d| d.code == E_FASTVC_RO_WRITE));

    // 3. Injected shift >= 64 into real tv_peephole_equiv.nssa.
    let tv_src = fs::read_to_string(root.join("kernels/verify/tv_peephole_equiv.nssa"))
        .expect("read tv_peephole_equiv.nssa");
    let shift_tv = tv_src.replacen(
        "%res_hi = i64.shr %w_after_res, %c8",
        "%res_hi = i64.shr %w_after_res, %c64",
        1,
    );
    let sh_res = run_fastvc_prefilter("tv_peephole_shift64", &shift_tv);
    assert!(!sh_res.ok, "injected shift >= 64 must fail");
    assert!(sh_res.within_50ms_budget);
    assert!(sh_res
        .diagnostics
        .iter()
        .any(|d| d.code == E_FASTVC_SHIFT_OOB));

    // 4. Injected forbidden `sorry` token in real lms_ct_root_eq.nssa.
    let lms_src = fs::read_to_string(root.join("kernels/crypto/lms_ct_root_eq.nssa"))
        .expect("read lms_ct_root_eq.nssa");
    let sorry_lms = lms_src.replacen("ret %rc", "sorry\n  ret %rc", 1);
    let sorry_res = run_fastvc_prefilter("lms_sorry", &sorry_lms);
    assert!(!sorry_res.ok);
    assert!(sorry_res.within_50ms_budget);
    assert!(sorry_res
        .diagnostics
        .iter()
        .any(|d| d.code == E_FASTVC_FORBIDDEN_TOKEN));

    // 5. Pareto regression fails closed and refuses promotion.
    let inc = RouteLoweringMetrics {
        route: LoweringRoute::Canonical,
        ok: true,
        text_bytes: 700,
        static_stack_bound_bytes: 232,
        frame_bytes: 224,
        text_blake3: None,
        ssa_blake3: None,
        error: None,
    };
    let reg = RouteLoweringMetrics {
        route: LoweringRoute::Superopt,
        ok: true,
        text_bytes: 708,
        static_stack_bound_bytes: 232,
        frame_bytes: 224,
        text_blake3: None,
        ssa_blake3: None,
        error: None,
    };
    let cmp = evaluate_pareto_dominance("lms_ct_root_eq", &inc, &reg, true, true)
        .expect("pareto compare");
    assert_eq!(cmp.decision, ParetoDecision::RejectedRegression);
    assert_eq!(cmp.denial_code, Some(E_PARETO_REGRESSION));
}

#[test]
fn valence_cache_rejects_forged_verified_and_dag_has_zero_host_paths() {
    let root = repo_root();
    let tmp = fresh_tmp_dir("cache-neg");

    // Forged cache claiming verdict=verified without proof_artifact_hash MUST fail closed.
    let fn_b3 = blake3_hex(b"unverified-fn");
    let contract_b3 = blake3_hex(b"contract");
    let policy_b3 = blake3_hex(b"policy");
    let key_hash = compute_valence_key_hash(
        &fn_b3,
        &contract_b3,
        &policy_b3,
        VALENCE_VERIFIER_KIND_NOBLE_NPKG,
    );
    let forged_cache_path = tmp.join("forged-cache.json");
    let forged_json = serde_json::json!({
        "schema": VALENCE_VERIFICATION_CACHE_SCHEMA,
        "entries": {
            key_hash.clone(): {
                "schema": VALENCE_VERIFICATION_RECEIPT_SCHEMA,
                "key_hash": key_hash,
                "canonical_fn_blake3": fn_b3,
                "contract_hash": contract_b3,
                "policy_hash": policy_b3,
                "verifier_kind": VALENCE_VERIFIER_KIND_NOBLE_NPKG,
                "verifier_version": "forged",
                "verdict": "verified",
                "proof_artifact_hash": null,
                "provenance_badge": "forged",
                "observed_repos": ["OnixResearch/noble-lang"]
            }
        }
    });
    fs::write(
        &forged_cache_path,
        serde_json::to_string_pretty(&forged_json).expect("json"),
    )
    .expect("write forged cache");

    let stage0 = run_stage0_freeze_specs(&root, &[find_target("lms_ct_root_eq").expect("t")])
        .expect("stage0");
    let err = run_stage1_prefilter(
        &root,
        &stage0.specs,
        &[find_target("lms_ct_root_eq").expect("t")],
        &forged_cache_path,
        &tmp.join("hints.json"),
    )
    .expect_err("forged verified cache entry must fail closed");
    assert_eq!(err.code, E_VALENCE_CACHE_INVALID);

    // Stage 3 standalone distillation check.
    let distilled = run_stage3_distill_feedback(
        &root,
        &[find_target("blake3_compress").expect("t")],
        1,
        None,
        &[],
    )
    .expect("distill feedback");
    assert_eq!(distilled.schema, VALENCE_DISTILLED_HINTS_SCHEMA);
    assert!(!distilled.independent_kernel_verified);
    assert!(!distilled.execution_admitted);
    assert!(distilled.total_hints > 0);

    // Typed Lattice Nickel DAG hygiene check (zero host-local paths, zero permissive defaults in code lines).
    let dag_src = fs::read_to_string(root.join("workflows/noble-self-dogfood-100x-rsi.ncl"))
        .expect("read workflows/noble-self-dogfood-100x-rsi.ncl");
    let dag_code_lines: String = dag_src
        .lines()
        .filter(|l| !l.trim_start().starts_with('#'))
        .collect::<Vec<_>>()
        .join("\n");
    assert!(!dag_src.contains("/home/"));
    assert!(!dag_src.contains("/Users/"));
    assert!(!dag_src.contains("/nix/store/"));
    assert!(!dag_code_lines.contains(":-pass"));
    assert!(dag_src.contains("freeze_self_specs_and_dogfood_gate"));
    assert!(dag_src.contains("fastvc_and_valence_prefilter"));
    assert!(dag_src.contains("compiler_tv_evolve_hott_and_lower"));
    assert!(dag_src.contains("execd_pku_eval_and_market_hotswap"));
    assert!(dag_src.contains("condition_pareto_and_soundness"));
    assert!(dag_src.contains("promote_hotswap_and_distill_hints"));
    assert!(dag_src.contains("fail_closed_rsi_denied"));
    assert!(dag_src.contains("merge_self_rsi_receipt"));
    assert!(dag_code_lines.contains("dogfood-gate"));
    assert!(dag_code_lines.contains("evolve-passes"));
    assert!(dag_code_lines.contains("rep-transport-rsi"));
    assert!(dag_code_lines.contains("opt-path-groupoid"));
    assert!(dag_code_lines.contains("rsi-eval"));
    assert!(dag_code_lines.contains("rsi-market-hotswap"));
    assert!(dag_code_lines.contains("distill-feedback"));

    let _ = fs::remove_dir_all(&tmp);
}
