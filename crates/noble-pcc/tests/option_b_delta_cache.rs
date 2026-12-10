#![forbid(unsafe_code)]
//! Wave 10 Track 2: Content-Addressed Merkle Delta Proof Cache & Pre-Replay Tamper Detection
//! tests for `AdmittedBaseDeclCache`, `DeltaAnalysis`, `DeltaReplaySummary`, and
//! `replay_option_b_export_triple_kernel_with_delta_cache`.

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use noble_pcc::pcc_elf::LeanTrustOptions;
use noble_pcc::release::custody::{
    PinnedToolchain, RELEASE_NANODA_STACK_BYTES, RELEASE_TRUST_MODEL,
};
use noble_pcc::release::option_b_sandbox::{
    elaborate_and_export_in_sandbox_sealed, replay_option_b_export_triple_kernel,
    replay_option_b_export_triple_kernel_with_delta_cache, verify_option_b_export_file,
    AdmittedBaseDeclCache, OptionBExpectedDef, OptionBExpectedDefValue, OptionBExprAst,
    OptionBPinnedBaseClosure, OptionBSandboxPolicy, OptionBTargetBinding,
    E_OPTB_DELTA_BASE_DIGEST_MISMATCH, OPTB_BINDING_DEF_ABI_ID, OPTB_BINDING_DEF_ARTIFACT,
    OPTB_BINDING_DEF_CANDIDATE_SSA, OPTB_BINDING_DEF_CONTRACT_ID, OPTB_BINDING_DEF_SPEC_ID,
    PINNED_PERMITTED_AXIOM_MERKLE_PINS,
};

struct PrivateTempDir {
    path: PathBuf,
}

impl PrivateTempDir {
    fn create(prefix: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock after UNIX_EPOCH")
            .as_nanos();
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble-pcc-{prefix}-{pid}-{nanos}"));
        fs::create_dir_all(&path).expect("create private temp dir");
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700))
            .expect("chmod 0o700 private temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for PrivateTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root two levels above crates/noble-pcc")
        .to_path_buf()
}

fn hex32(b: &[u8; 32]) -> String {
    const H: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(64);
    for &x in b {
        s.push(H[(x >> 4) as usize] as char);
        s.push(H[(x & 0x0f) as usize] as char);
    }
    s
}

fn pinned_toolchain_if_available() -> Option<PinnedToolchain> {
    let lean_bin = Path::new(
        "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean",
    );
    if !lean_bin.exists() || !Path::new("/run/current-system/sw/bin/bwrap").exists() {
        return None;
    }
    PinnedToolchain::verify(lean_bin, &LeanTrustOptions::default()).ok()
}

fn make_binding(
    tag: &str,
    theorem_name: &str,
    artifact_def_name: &str,
    artifact_bytes: &[u8],
) -> OptionBTargetBinding {
    let spec_id = *blake3::hash(format!("delta-spec-{tag}").as_bytes()).as_bytes();
    let contract_id = *blake3::hash(format!("delta-contract-{tag}").as_bytes()).as_bytes();
    let abi_id = *blake3::hash(format!("delta-abi-{tag}").as_bytes()).as_bytes();
    let candidate_ssa_blake3 = *blake3::hash(format!("delta-ssa-{tag}").as_bytes()).as_bytes();
    let artifact_blake3 = *blake3::hash(artifact_bytes).as_bytes();
    OptionBTargetBinding {
        spec_id,
        contract_id,
        abi_id,
        candidate_ssa_blake3,
        artifact_blake3,
        theorem_name: theorem_name.to_string(),
        expected_defs: vec![OptionBExpectedDef {
            name: artifact_def_name.to_string(),
            expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                is_chunked_list: false,
                expected_blake3: artifact_blake3,
                expected_len: artifact_bytes.len(),
            },
        }],
    }
}

fn render_lean_binding_defs(
    binding: &OptionBTargetBinding,
    artifact_def: &str,
    bytes: &[u8],
) -> String {
    let byte_lits: Vec<String> = bytes.iter().map(|b| format!("0x{b:02x}")).collect();
    format!(
        concat!(
            "def {spec_def} : String := \"{spec}\"\n",
            "def {contract_def} : String := \"{contract}\"\n",
            "def {abi_def} : String := \"{abi}\"\n",
            "def {ssa_def} : String := \"{ssa}\"\n",
            "def {art_def} : String := \"{art}\"\n",
            "def {artifact_def} : List UInt8 := [{bytes}]\n",
        ),
        spec_def = OPTB_BINDING_DEF_SPEC_ID,
        contract_def = OPTB_BINDING_DEF_CONTRACT_ID,
        abi_def = OPTB_BINDING_DEF_ABI_ID,
        ssa_def = OPTB_BINDING_DEF_CANDIDATE_SSA,
        art_def = OPTB_BINDING_DEF_ARTIFACT,
        spec = hex32(&binding.spec_id),
        contract = hex32(&binding.contract_id),
        abi = hex32(&binding.abi_id),
        ssa = hex32(&binding.candidate_ssa_blake3),
        art = hex32(&binding.artifact_blake3),
        artifact_def = artifact_def,
        bytes = byte_lits.join(", "),
    )
}

#[test]
fn delta_cache_empty_is_order_independent_and_deterministic() {
    let cache = AdmittedBaseDeclCache::new();
    assert!(cache.is_empty());
    assert_eq!(cache.len(), 0);
    assert_eq!(cache.admitted_replay_count(), 0);

    let ndjson_a = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Alpha\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Beta\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"def\":{\"name\":1,\"type\":0,\"value\":0,\"levelParams\":[],\"safety\":\"safe\"}}\n",
        "{\"def\":{\"name\":2,\"type\":0,\"value\":0,\"levelParams\":[],\"safety\":\"safe\"}}\n",
    );
    let ndjson_b = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Beta\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Alpha\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"def\":{\"name\":1,\"type\":0,\"value\":0,\"levelParams\":[],\"safety\":\"safe\"}}\n",
        "{\"def\":{\"name\":2,\"type\":0,\"value\":0,\"levelParams\":[],\"safety\":\"safe\"}}\n",
    );

    let a = cache
        .analyze_delta_bytes(ndjson_a.as_bytes())
        .expect("empty cache delta analysis A");
    let b = cache
        .analyze_delta_bytes(ndjson_b.as_bytes())
        .expect("empty cache delta analysis B");

    assert_eq!(a.total_decls(), 2);
    assert_eq!(a.cached_base_decls(), 0);
    assert_eq!(a.delta_decls(), 2);
    assert!(a.all_base_digests_matched());
    assert_eq!(
        a.delta_closure_blake3(),
        b.delta_closure_blake3(),
        "delta_closure_blake3 must be invariant to NDJSON declaration order"
    );
}

#[test]
fn delta_cache_rejects_duplicate_decl_name_across_distinct_name_ids() {
    let cache = AdmittedBaseDeclCache::new();
    let dup_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Alpha\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Alpha\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"def\":{\"name\":1,\"type\":0,\"value\":0,\"levelParams\":[],\"safety\":\"safe\"}}\n",
        "{\"def\":{\"name\":2,\"type\":0,\"value\":0,\"levelParams\":[],\"safety\":\"safe\"}}\n",
    );
    let err = cache
        .analyze_delta_bytes(dup_ndjson.as_bytes())
        .expect_err("duplicate decl_name across distinct name_ids must fail closed");
    assert_eq!(err.code, "E_OPTB_EXPORT_INVALID");
    assert!(
        err.message.contains("Alpha"),
        "expected duplicate decl name `Alpha` in error, got: {}",
        err.message
    );
}

#[test]
fn delta_cache_live_real_lean_export_delta_closure_determinism() {
    let Some(toolchain) = pinned_toolchain_if_available() else {
        eprintln!("[delta-cache] pinned Lean 4.35 + bwrap not present; skipping live export test");
        return;
    };
    let policy = OptionBSandboxPolicy::default_hardened().expect("default hardened policy");
    let cache = AdmittedBaseDeclCache::new();
    let src_a = "theorem delta_live_a : True := trivial\n";
    let src_b = "theorem delta_live_b (n : Nat) : n = n := rfl\n";

    let sealed_a1 = elaborate_and_export_in_sandbox_sealed(
        &policy, &toolchain, "NobleDeltaDetA1", src_a, &["delta_live_a"], None,
    )
    .expect("sealed export A1");
    let sealed_a2 = elaborate_and_export_in_sandbox_sealed(
        &policy, &toolchain, "NobleDeltaDetA2", src_a, &["delta_live_a"], None,
    )
    .expect("sealed export A2");
    let sealed_b = elaborate_and_export_in_sandbox_sealed(
        &policy, &toolchain, "NobleDeltaDetB", src_b, &["delta_live_b"], None,
    )
    .expect("sealed export B");

    let da1 = cache.analyze_delta_sealed(sealed_a1.sealed_export()).expect("delta A1");
    let da2 = cache.analyze_delta_sealed(sealed_a2.sealed_export()).expect("delta A2");
    let db = cache.analyze_delta_sealed(sealed_b.sealed_export()).expect("delta B");

    assert!(da1.all_base_digests_matched());
    assert!(da1.total_decls() > 0);
    assert_eq!(da1.delta_decls(), da1.total_decls());
    assert_eq!(da1.delta_closure_blake3(), da2.delta_closure_blake3());
    assert_ne!(da1.delta_closure_blake3(), db.delta_closure_blake3());
}

#[test]
#[ignore = "compiles full X86_64StoreWorldSem closure and runs triple-kernel replay (~2 min)"]
fn delta_cache_live_base_population_candidate_delta_and_tamper_kills() {
    let Some(toolchain) = pinned_toolchain_if_available() else {
        eprintln!("[delta-cache] pinned Lean 4.35 + bwrap not present; skipping live replay test");
        return;
    };

    let base_policy = OptionBSandboxPolicy::default_hardened().expect("default hardened policy");
    let policy = base_policy
        .with_quotas(180, 8 * 1024 * 1024 * 1024, 180_000, 128 * 1024 * 1024)
        .expect("quotas");
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();

    let proof_dir = repo_root().join("verification/gpu-lower/proofs");
    let staged_base = PrivateTempDir::create("delta-sw-base");
    let base_modules = [
        "NobleMemSem",
        "X86_64MemSem",
        "X86_64LoopInv",
        "X86_64Avx2Sem",
        "X86_64Fnv1aSem",
        "X86_64MemEqSem",
        "X86_64CksumSem",
        "X86_64RespIndexSem",
        "X86_64CallLinkSem",
        "X86_64StoreWorldSem",
    ];
    for module in base_modules {
        let src = proof_dir.join(format!("{module}.lean"));
        let out_olean = staged_base.path().join(format!("{module}.olean"));
        let status = Command::new(toolchain.lean_bin())
            .env("LEAN_PATH", staged_base.path())
            .arg("-R")
            .arg(&proof_dir)
            .arg("-o")
            .arg(&out_olean)
            .arg(&src)
            .status()
            .expect("spawn pinned lean");
        assert!(status.success(), "base module `{module}` compile failed");
    }

    let expected_prop = OptionBExprAst::Const("True".to_string());
    let base_bytes = [0x90u8, 0xc3u8];
    let base_binding = make_binding("base", "delta_base_thm", "delta_base_artifact", &base_bytes);
    let sw_anchor_roots: &[&str] = &[
        "X86_64StoreWorldSem.StoreWorldProg",
        "X86_64StoreWorldSem.StoreWorldStmt",
        "X86_64StoreWorldSem.StoreWorldEntryPre",
        "X86_64StoreWorldSem.SWEntryPreSat",
        "X86_64StoreWorldSem.evalStoreWorldProg",
        "X86_64StoreWorldSem.ExecStoreWorldLinked",
        "X86_64StoreWorldSem.swStepBound",
        "X86_64CallLinkSem.CallLinkState",
        "X86_64CallLinkSem.LinkedCallee",
        "X86_64CallLinkSem.initCallLinkState",
        "X86_64CallLinkSem.CallerSavedHavoc",
        "X86_64CallLinkSem.StackMemDisjoint",
        "X86_64MemSem.MemAbiInitState",
        "NobleMemSem.memFramePreserved",
        "NobleMemSem.MemRange",
        "NobleMemSem.Mem",
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
        "delta_base_artifact",
        "delta_base_uses_propext",
    ];

    // 1. Base export: imports `X86_64StoreWorldSem`, uses `propext`, proves `delta_base_thm`.
    let base_src = format!(
        "import X86_64StoreWorldSem\n{}\n\
         theorem delta_base_uses_propext (a b : Prop) (h : a ↔ b) : a = b := propext h\n\
         theorem delta_base_thm : True := trivial\n",
        render_lean_binding_defs(&base_binding, "delta_base_artifact", &base_bytes),
    );
    let mut base_roots: Vec<&str> = sw_anchor_roots.to_vec();
    base_roots.push("delta_base_thm");
    let base_sealed = elaborate_and_export_in_sandbox_sealed(
        &policy,
        &toolchain,
        "NobleDeltaCacheBase",
        &base_src,
        &base_roots,
        Some(staged_base.path()),
    )
    .expect("base sandbox elaboration + export");
    let base_verified = verify_option_b_export_file(
        base_sealed.sealed_export(),
        &base_binding,
        &expected_prop,
        &pinned_base,
    )
    .expect("base export verification");
    let base_verdict =
        replay_option_b_export_triple_kernel(&base_verified, &toolchain, 60_000)
            .expect("base triple-kernel replay");

    let mut cache = AdmittedBaseDeclCache::from_admitted_replay(&base_verified, &base_verdict)
        .expect("populate AdmittedBaseDeclCache from verified base replay");
    assert_eq!(cache.len(), base_verified.dag_decl_count());
    assert_eq!(cache.admitted_replay_count(), 1);
    let (_, expected_propext_hex) = PINNED_PERMITTED_AXIOM_MERKLE_PINS[0];
    let cached_propext = cache
        .get_digest("propext")
        .expect("propext must be cached from base export");
    assert_eq!(hex32(&cached_propext), expected_propext_hex);
    assert!(cache.get_digest("X86_64StoreWorldSem.StoreWorldProg").is_some());
    assert!(cache.get_digest("delta_base_thm").is_some());

    // 2. Second candidate sharing the exact same `X86_64StoreWorldSem` base closure + adding
    //    `delta_cand_helper` and `delta_cand_thm`.
    let cand_binding = OptionBTargetBinding {
        spec_id: base_binding.spec_id,
        contract_id: base_binding.contract_id,
        abi_id: base_binding.abi_id,
        candidate_ssa_blake3: base_binding.candidate_ssa_blake3,
        artifact_blake3: base_binding.artifact_blake3,
        theorem_name: "delta_cand_thm".to_string(),
        expected_defs: base_binding.expected_defs.clone(),
    };
    let cand_src = format!(
        "import X86_64StoreWorldSem\n{}\n\
         theorem delta_base_uses_propext (a b : Prop) (h : a ↔ b) : a = b := propext h\n\
         theorem delta_cand_helper (n : Nat) : n = n := rfl\n\
         theorem delta_cand_thm : True := trivial\n",
        render_lean_binding_defs(&cand_binding, "delta_base_artifact", &base_bytes),
    );
    let mut cand_roots: Vec<&str> = sw_anchor_roots.to_vec();
    cand_roots.push("delta_cand_helper");
    cand_roots.push("delta_cand_thm");
    let cand_sealed = elaborate_and_export_in_sandbox_sealed(
        &policy,
        &toolchain,
        "NobleDeltaCacheCand",
        &cand_src,
        &cand_roots,
        Some(staged_base.path()),
    )
    .expect("candidate sandbox elaboration + export");
    let cand_verified = verify_option_b_export_file(
        cand_sealed.sealed_export(),
        &cand_binding,
        &expected_prop,
        &pinned_base,
    )
    .expect("candidate export verification");

    // Negative control A: mismatched verdict cannot populate cache (fail closed!).
    let wrong_verdict_err =
        AdmittedBaseDeclCache::from_admitted_replay(&cand_verified, &base_verdict)
            .expect_err("mismatched verdict for different export must fail closed");
    assert_eq!(wrong_verdict_err.code, "E_OPTB_DELTA_CACHE_UNVERIFIED");

    // Positive control: pre-replay delta analysis + mandatory full triple-kernel replay!
    let summary = replay_option_b_export_triple_kernel_with_delta_cache(
        &cand_verified,
        &cache,
        &toolchain,
        60_000,
    )
    .expect("candidate delta analysis + full triple-kernel replay");
    let delta = summary.delta();
    let verdict = summary.verdict();

    eprintln!(
        "[delta-cache] base_cached_total={} cand_total={} cached_base_decls={} delta_decls={} delta_closure_blake3={}",
        cache.len(),
        delta.total_decls(),
        delta.cached_base_decls(),
        delta.delta_decls(),
        hex32(&delta.delta_closure_blake3()),
    );

    assert!(delta.all_base_digests_matched());
    assert!(
        delta.cached_base_decls() > 100,
        "candidate must reuse StoreWorld base decls, got {}",
        delta.cached_base_decls()
    );
    assert_eq!(
        delta.delta_decls(),
        2,
        "only delta_cand_helper and delta_cand_thm should be delta decls"
    );
    assert_eq!(
        delta.total_decls(),
        delta.cached_base_decls() + delta.delta_decls()
    );
    assert_eq!(delta.total_decls(), cand_verified.dag_decl_count());
    assert_eq!(verdict.trust_model(), RELEASE_TRUST_MODEL);
    assert_eq!(verdict.nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);
    assert!(verdict.leanchecker_paranoid_passed());
    assert_eq!(
        verdict.nanoda_declarations_checked(),
        cand_verified.dag_decl_count()
    );
    assert_eq!(
        verdict.con_ron_declarations_checked(),
        cand_verified.dag_top_level_decl_count()
    );

    // Determinism check: repeating analysis produces identical `delta_closure_blake3`.
    let delta_repeat = cache
        .analyze_delta_verified(&cand_verified)
        .expect("repeat delta analysis");
    assert_eq!(delta_repeat, *delta);

    // 3. Negative control B: forged `axiom propext : False` fails closed with
    //    `E_OPTB_DELTA_BASE_DIGEST_MISMATCH` immediately!
    let forged_propext = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"ForgedFalse\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"propext\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"inductive\":{\"types\":[{\"name\":1,\"type\":0,\"levelParams\":[]}],\"ctors\":[],\"recs\":[]}}\n",
        "{\"axiom\":{\"name\":2,\"type\":1,\"levelParams\":[]}}\n",
    );
    let err_propext = cache
        .analyze_delta_bytes(forged_propext.as_bytes())
        .expect_err("forged `axiom propext : False` must fail closed");
    assert_eq!(err_propext.code, E_OPTB_DELTA_BASE_DIGEST_MISMATCH);
    assert!(
        err_propext.message.contains("propext"),
        "expected propext mismatch message, got: {}",
        err_propext.message
    );

    // 4. Negative control C: mutated cached base theorem `delta_base_thm` fails closed with
    //    `E_OPTB_DELTA_BASE_DIGEST_MISMATCH`!
    let mutated_base_decl = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"delta_base_thm\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"def\":{\"name\":1,\"type\":0,\"value\":0,\"levelParams\":[],\"safety\":\"safe\"}}\n",
    );
    let err_mutated = cache
        .analyze_delta_bytes(mutated_base_decl.as_bytes())
        .expect_err("mutated cached base declaration must fail closed");
    assert_eq!(err_mutated.code, E_OPTB_DELTA_BASE_DIGEST_MISMATCH);
    assert!(
        err_mutated.message.contains("delta_base_thm"),
        "expected delta_base_thm mismatch message, got: {}",
        err_mutated.message
    );

    // 5. Negative control D: mutated `X86_64StoreWorldSem.StoreWorldProg` fails closed!
    let mutated_sw_decl = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"X86_64StoreWorldSem\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"StoreWorldProg\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"def\":{\"name\":2,\"type\":0,\"value\":0,\"levelParams\":[],\"safety\":\"safe\"}}\n",
    );
    let err_sw = cache
        .analyze_delta_bytes(mutated_sw_decl.as_bytes())
        .expect_err("mutated X86_64StoreWorldSem.StoreWorldProg must fail closed");
    assert_eq!(err_sw.code, E_OPTB_DELTA_BASE_DIGEST_MISMATCH);
    assert!(
        err_sw.message.contains("X86_64StoreWorldSem.StoreWorldProg"),
        "expected StoreWorldProg mismatch message, got: {}",
        err_sw.message
    );

    // 6. Admitting the second verified candidate into the cache adds exactly the 2 new delta
    //    declarations; re-analyzing the candidate afterward yields 0 delta decls!
    let root_before = cache.cache_merkle_root();
    let newly_admitted = cache
        .admit_verified_replay(&cand_verified, verdict)
        .expect("admit verified candidate replay into cache");
    assert_eq!(newly_admitted, 2);
    assert_eq!(cache.admitted_replay_count(), 2);
    assert_ne!(cache.cache_merkle_root(), root_before);

    let after_admit = cache
        .analyze_delta_verified(&cand_verified)
        .expect("re-analyze candidate after admission");
    assert_eq!(after_admit.delta_decls(), 0);
    assert_eq!(
        after_admit.cached_base_decls(),
        cand_verified.dag_decl_count()
    );
    assert!(after_admit.all_base_digests_matched());
}
