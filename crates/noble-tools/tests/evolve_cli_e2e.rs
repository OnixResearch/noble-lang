#![forbid(unsafe_code)]
//! End-to-End Tests for `noble evolve` Closed-Loop Verified Superoptimization & SIMD Pareto Engine.
//!
//! Verifies all 5 locks + security invariants:
//! 1. Frozen `spec_id` immutability across multi-iteration evolution (`--iterations 2`).
//! 2. Multi-profile candidate portfolio (`BaselineRegalloc`, `SuperoptPeephole`, `SwarUnrolled4x`,
//!    `SimdAvx2Vectorized`) with real live AMD Zen 5 hardware execution timing (`ns/call`) &
//!    code-size reduction.
//! 3. Fail-closed `E_EVOLVE_CANDIDATE_UNSOUND` rejection of mutated/miscompiled candidates (both
//!    direct silicon evaluator and `--inject-mutant` loop gate).
//! 4. Gate-17 `.npkg` v3 admission + UCM store Merkle World frontier promotion.
//! 5. Strict `ParetoAdmissionTier` non-eviction: a pre-existing `ProofAdmitted` incumbent can
//!    NEVER be evicted by a faster/smaller `IntegrityAdmitted` evolved candidate, and
//!    `resolve_pareto_optimal` continues returning ONLY the `ProofAdmitted` incumbent.
//! 6. Live AMD Zen 5 benchmark comparing evolved Noble kernels vs `BaselineRegalloc` (and optional
//!    informational Clang `-O3` comparison when `clang` is present on `PATH`).

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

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
    evaluate_candidate_soundness_on_silicon, parse_evolve_cli_args, run_evolve_command,
    run_evolve_engine, EvolveCliConfig, EVOLVE_PROMOTION_RECEIPT_SCHEMA_V1,
    E_EVOLVE_CANDIDATE_UNSOUND,
};
use noble_tools::rsi_store_loop::compute_store_world_4layer_identities;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{NpkgV3AdmissionPolicy, NpkgV3Auth};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

const EVOLVE_DYN_AVX2_KERNEL_NSSA: &str = r#"
@pre writable_const 0 256
@pre readable_const 1 256
fn evolve_dyn_avx2_xor(buf.u8 %dst, buf.u8 %src, %op: i64, %len: i64) -> i64 {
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

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("noble-evolve-e2e-{tag}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

#[test]
fn evolve_cli_args_and_fail_closed_unsound_candidate_rejection() {
    // 1. CLI argument parsing checks
    let parsed = parse_evolve_cli_args(&[
        "kernels/crypto/adler32_swar.nssa".to_string(),
        "--store".to_string(),
        "/tmp/evolve-store".to_string(),
        "--iterations".to_string(),
        "3".to_string(),
        "--bench-iters".to_string(),
        "2500".to_string(),
        "--json".to_string(),
    ])
    .expect("parse valid evolve args");
    assert_eq!(parsed.iterations, 3);
    assert_eq!(parsed.bench_iters, 2500);
    assert!(parsed.json);

    let err_zero_iters = parse_evolve_cli_args(&[
        "k.nssa".to_string(),
        "--store".to_string(),
        "s".to_string(),
        "--iterations".to_string(),
        "0".to_string(),
    ])
    .unwrap_err();
    assert!(err_zero_iters.contains("E_EVOLVE_ARGS"));

    // 1b. `noble evolve --help` and `-h` print usage to stdout and exit 0 (Audit2-MEDIUM-4)
    assert!(run_evolve_command(&["--help".to_string()]).is_ok());
    assert!(run_evolve_command(&["-h".to_string()]).is_ok());
    let noble_bin = env!("CARGO_BIN_EXE_noble");
    let help_out = std::process::Command::new(noble_bin)
        .args(["evolve", "--help"])
        .output()
        .expect("run `noble evolve --help`");
    assert!(
        help_out.status.success(),
        "`noble evolve --help` must exit 0, got {:?}",
        help_out.status
    );
    let help_stdout = String::from_utf8_lossy(&help_out.stdout);
    assert!(
        help_stdout.contains("usage: noble evolve"),
        "expected usage on stdout, got: {help_stdout}"
    );
    let top_help = std::process::Command::new(noble_bin)
        .arg("--help")
        .output()
        .expect("run `noble --help`");
    assert!(top_help.status.success());
    let top_help_text = String::from_utf8_lossy(&top_help.stderr);
    assert!(
        top_help_text.contains("evolve <FILE.nssa|.nsrc>"),
        "top-level help must document `evolve`"
    );
    assert!(
        top_help_text.contains("|prove|test|"),
        "top-level help must document `ucm prove`/`test`"
    );

    // 2. Direct fail-closed unsound candidate rejection (`E_EVOLVE_CANDIDATE_UNSOUND`)
    let tmp = fresh_temp_dir("unsound-reject");
    let prog = parse_store_world_ssa(EVOLVE_DYN_AVX2_KERNEL_NSSA).expect("parse kernel");
    // Well-formed x86-64 PIC that returns wrong constant `0x1337` (`mov eax, 0x1337; ret`)
    let bad_code: [u8; 6] = [0xB8, 0x37, 0x13, 0x00, 0x00, 0xC3];
    let err = evaluate_candidate_soundness_on_silicon(
        &tmp.join("run"),
        "miscompiled_bad_candidate",
        &bad_code,
        &prog,
        24,
    )
    .expect_err("miscompiled candidate MUST fail closed");
    assert!(
        err.contains(E_EVOLVE_CANDIDATE_UNSOUND),
        "expected {E_EVOLVE_CANDIDATE_UNSOUND}, got: {err}"
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn evolve_flagship_kernels_zen5_benchmark_and_ucm_frontier_promotion() {
    let root = repo_root();
    let tmp = fresh_temp_dir("flagship-zen5");
    let dyn_kernel_path = tmp.join("evolve_dyn_avx2_xor.nssa");
    fs::write(&dyn_kernel_path, EVOLVE_DYN_AVX2_KERNEL_NSSA).expect("write dyn avx2 kernel");

    let cases: [(&str, PathBuf, bool); 4] = [
        (
            "adler32_swar",
            root.join("kernels/crypto/adler32_swar.nssa"),
            true,
        ),
        (
            "blake3_compress",
            root.join("kernels/crypto/blake3_compress.nssa"),
            false,
        ),
        (
            "rfc8439_ct_verify",
            root.join("kernels/crypto/rfc8439_ct_verify.nssa"),
            true,
        ),
        ("evolve_dyn_avx2_xor", dyn_kernel_path.clone(), true),
    ];

    eprintln!("=== Live AMD Zen 5 `noble evolve` Closed-Loop Benchmark Table ===");
    for (label, kpath, clang_cmp) in &cases {
        let store_dir = tmp.join(format!("store-{label}"));
        let mut cfg = EvolveCliConfig::new(kpath.clone(), store_dir.clone());
        cfg.iterations = 2;
        cfg.bench_iters = 5_000;
        cfg.inject_mutant = true;
        cfg.clang_compare = *clang_cmp;

        let receipt =
            run_evolve_engine(&cfg).unwrap_or_else(|e| panic!("evolve failed for {label}: {e}"));
        assert_eq!(receipt.schema(), EVOLVE_PROMOTION_RECEIPT_SCHEMA_V1);
        assert!(receipt.verify_receipt_digest());
        assert!(receipt.spec_id_preserved());
        assert_eq!(receipt.iterations_completed(), 2);
        assert_eq!(receipt.rejected_unsound_count(), 1);
        assert!(receipt.promoted_count() >= 1);
        assert!(receipt.frontier_len() >= 1);
        assert!(!receipt.world_root_blake3().is_empty());
        assert!(!receipt.pareto_egraph_root_blake3().is_empty());
        assert!(
            receipt.best_code_bytes() <= receipt.baseline_code_bytes(),
            "{label}: best code bytes {} > baseline {}",
            receipt.best_code_bytes(),
            receipt.baseline_code_bytes()
        );
        // Verify injected mutant verdict recorded E_EVOLVE_CANDIDATE_UNSOUND and was NOT promoted
        let mutant_verdict = receipt
            .verdicts()
            .iter()
            .find(|v| v.profile() == "injected_hostile_mutant")
            .expect("injected mutant verdict present");
        assert!(!mutant_verdict.sound());
        assert_eq!(
            mutant_verdict.error_code(),
            Some(E_EVOLVE_CANDIDATE_UNSOUND)
        );
        assert!(!mutant_verdict.admitted_to_frontier());
        assert!(mutant_verdict.npkg_v3_blake3().is_none());

        // Verify all 4 portfolio profiles passed semantic differential equivalence
        let sound_count = receipt.verdicts().iter().filter(|v| v.sound()).count();
        assert_eq!(
            sound_count, 4,
            "{label}: expected 4 sound portfolio profiles"
        );

        // Verify UCM store frontier persisted cleanly on disk
        let sharded = ShardedDiskBlobStore::open_existing(store_dir.join("blobs"))
            .expect("open sharded store");
        let world_ref = AtomicWorldRootRef::open_existing(store_dir.clone()).expect("world ref");
        let world_hash = world_ref
            .read_current()
            .expect("read world root")
            .expect("world root committed");
        assert_eq!(world_hash.to_hex(), receipt.world_root_blake3());
        let world = load_world_root(&sharded, &world_hash).expect("load world root");
        let spec_hex = Blake3Hex32::parse_hex(receipt.spec_id()).expect("spec_id hex");
        let frontier = load_pareto_frontier(
            &sharded,
            world.pareto_egraph_root(),
            &spec_hex,
            receipt.isa_tag(),
        )
        .expect("load persisted pareto frontier");
        assert_eq!(frontier.len(), receipt.frontier_len());
        assert!(frontier
            .iter()
            .all(|c| c.admission_tier() == ParetoAdmissionTier::IntegrityAdmitted));

        let clang_str = match (
            receipt.clang_o3_ns_per_call(),
            receipt.speedup_vs_clang_o3(),
        ) {
            (Some(c), Some(sp)) => format!(" | clang-O3={c:.2}ns (vs_clang={sp:.2}x)"),
            _ => String::new(),
        };
        eprintln!(
            "  {label:<20} best={:<20} code={:>4}B->{:>4}B (-{:>4}B) lat={:>7.2}ns->{:>6.2}ns ({:>5.2}x) frontier={}{clang_str}",
            receipt.best_profile(),
            receipt.baseline_code_bytes(),
            receipt.best_code_bytes(),
            receipt.code_bytes_saved(),
            receipt.baseline_ns_per_call(),
            receipt.best_ns_per_call(),
            receipt.speedup_vs_baseline(),
            receipt.frontier_len(),
        );

        // On dynamic AVX2 XOR kernel, evolved AVX2 MUST achieve >= 5x speedup over baseline!
        if *label == "evolve_dyn_avx2_xor" {
            assert!(
                receipt.speedup_vs_baseline() >= 5.0,
                "expected >= 5x AVX2 speedup on evolve_dyn_avx2_xor, got {:.2}x",
                receipt.speedup_vs_baseline()
            );
        }
    }

    // Exercise public CLI entrypoint `run_evolve_command` with `--json`
    let cli_store = tmp.join("store-cli-smoke");
    run_evolve_command(&[
        dyn_kernel_path.display().to_string(),
        "--store".to_string(),
        cli_store.display().to_string(),
        "--iterations".to_string(),
        "1".to_string(),
        "--bench-iters".to_string(),
        "2000".to_string(),
        "--json".to_string(),
    ])
    .expect("run_evolve_command CLI smoke");

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn evolve_never_evicts_proof_admitted_incumbent_from_ucm_frontier() {
    let tmp = fresh_temp_dir("tier-preservation");
    let kernel_path = tmp.join("evolve_dyn_avx2_xor.nssa");
    fs::write(&kernel_path, EVOLVE_DYN_AVX2_KERNEL_NSSA).expect("write kernel");
    let store_dir = tmp.join("ucm-store");
    fs::create_dir_all(&store_dir).expect("create store dir");

    let prog = parse_store_world_ssa(EVOLVE_DYN_AVX2_KERNEL_NSSA).expect("parse kernel");
    let (spec_id_bytes, contract_id, abi_id) = compute_store_world_4layer_identities(
        &prog,
        None,
        b"x86_64-avx2\0sysv_amd64_storeworld_4arg",
    )
    .expect("4-layer identities");
    let spec_hex = Blake3Hex32::from_bytes(spec_id_bytes);

    // Pre-seed the UCM store frontier with a REAL `ProofAdmitted` incumbent (`AdmittedParetoCandidate`
    // minted via Gate 17 `verify_npkg_v3_embed_admitted`), using the slower/larger baseline
    // linked-ELF realization + large `step_bound` so any lower-tier candidate looks "faster/smaller"!
    let base_art =
        compile_store_world_ssa_to_linked_elf(EVOLVE_DYN_AVX2_KERNEL_NSSA, None).expect("baseline");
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

    // Build minimal self-contained NLD1 code-binding proof for the ProofAdmitted incumbent
    // using the exact valid Lean 4.35 export schema (with `Nat.rec` + `Eq.refl`).
    const MINI_BASE: &str = concat!(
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
        "{\"inductive\":{\"ctors\":[{\"cidx\":0,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"numFields\":0,\"numParams\":0,\"type\":1},{\"cidx\":1,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"numFields\":1,\"numParams\":0,\"type\":2}],\"recs\":[{\"all\":[1],\"isUnsafe\":false,\"k\":false,\"levelParams\":[6],\"name\":5,\"numIndices\":0,\"numMinors\":2,\"numMotives\":1,\"numParams\":0,\"rules\":[{\"ctor\":2,\"nfields\":0,\"rhs\":24},{\"ctor\":3,\"nfields\":1,\"rhs\":35}],\"type\":21}],\"types\":[{\"all\":[1],\"ctors\":[2,3],\"isRec\":true,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}]}}\n",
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
        "{\"in\":28,\"str\":{\"pre\":0,\"str\":\"IncumbentPredFlat\"}}\n",
        "{\"in\":29,\"str\":{\"pre\":0,\"str\":\"IncumbentPredFlat_ok\"}}\n",
        "{\"in\":30,\"str\":{\"pre\":0,\"str\":\"IncumbentPred\"}}\n",
        "{\"in\":31,\"str\":{\"pre\":0,\"str\":\"IncumbentPred_ok\"}}\n",
        "{\"il\":3,\"succ\":2}\n",
        "{\"ie\":36,\"sort\":0}\n",
        "{\"ie\":37,\"sort\":3}\n",
        "{\"ie\":38,\"const\":{\"name\":17,\"us\":[]}}\n",
        "{\"ie\":39,\"forallE\":{\"binderInfo\":\"default\",\"body\":38,\"name\":4,\"type\":1}}\n",
        "{\"ie\":40,\"const\":{\"name\":18,\"us\":[]}}\n",
        "{\"inductive\":{\"types\":[{\"name\":17,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[17],\"ctors\":[18],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":18,\"levelParams\":[],\"type\":39,\"induct\":17,\"cidx\":0,\"numParams\":0,\"numFields\":1,\"isUnsafe\":false}],\"recs\":[]}}\n",
        "{\"ie\":41,\"forallE\":{\"binderInfo\":\"default\",\"body\":37,\"name\":12,\"type\":37}}\n",
        "{\"ie\":42,\"const\":{\"name\":19,\"us\":[2]}}\n",
        "{\"ie\":43,\"app\":{\"arg\":5,\"fn\":42}}\n",
        "{\"ie\":44,\"forallE\":{\"binderInfo\":\"default\",\"body\":43,\"name\":12,\"type\":37}}\n",
        "{\"ie\":45,\"app\":{\"arg\":12,\"fn\":42}}\n",
        "{\"ie\":46,\"app\":{\"arg\":8,\"fn\":42}}\n",
        "{\"ie\":47,\"forallE\":{\"binderInfo\":\"default\",\"body\":46,\"name\":15,\"type\":45}}\n",
        "{\"ie\":48,\"forallE\":{\"binderInfo\":\"default\",\"body\":47,\"name\":14,\"type\":5}}\n",
        "{\"ie\":49,\"forallE\":{\"binderInfo\":\"default\",\"body\":48,\"name\":12,\"type\":37}}\n",
        "{\"inductive\":{\"types\":[{\"name\":19,\"levelParams\":[6],\"type\":41,\"numParams\":1,\"numIndices\":0,\"all\":[19],\"ctors\":[20,21],\"numNested\":0,\"isRec\":true,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":20,\"levelParams\":[6],\"type\":44,\"induct\":19,\"cidx\":0,\"numParams\":1,\"numFields\":0,\"isUnsafe\":false},{\"name\":21,\"levelParams\":[6],\"type\":49,\"induct\":19,\"cidx\":1,\"numParams\":1,\"numFields\":2,\"isUnsafe\":false}],\"recs\":[]}}\n",
        "{\"ie\":50,\"forallE\":{\"binderInfo\":\"default\",\"body\":37,\"name\":4,\"type\":1}}\n",
        "{\"ie\":51,\"forallE\":{\"binderInfo\":\"default\",\"body\":50,\"name\":12,\"type\":37}}\n",
        "{\"ie\":52,\"const\":{\"name\":22,\"us\":[2]}}\n",
        "{\"ie\":53,\"app\":{\"arg\":8,\"fn\":52}}\n",
        "{\"ie\":54,\"app\":{\"arg\":12,\"fn\":53}}\n",
        "{\"ie\":55,\"forallE\":{\"binderInfo\":\"default\",\"body\":54,\"name\":14,\"type\":12}}\n",
        "{\"ie\":56,\"forallE\":{\"binderInfo\":\"default\",\"body\":55,\"name\":4,\"type\":1}}\n",
        "{\"ie\":57,\"forallE\":{\"binderInfo\":\"default\",\"body\":56,\"name\":12,\"type\":37}}\n",
        "{\"inductive\":{\"types\":[{\"name\":22,\"levelParams\":[6],\"type\":51,\"numParams\":2,\"numIndices\":0,\"all\":[22],\"ctors\":[23],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":23,\"levelParams\":[6],\"type\":57,\"induct\":22,\"cidx\":0,\"numParams\":2,\"numFields\":1,\"isUnsafe\":false}],\"recs\":[]}}\n",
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
        "{\"inductive\":{\"types\":[{\"name\":26,\"levelParams\":[6],\"type\":79,\"numParams\":2,\"numIndices\":1,\"all\":[26],\"ctors\":[27],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":27,\"levelParams\":[6],\"type\":85,\"induct\":26,\"cidx\":0,\"numParams\":2,\"numFields\":0,\"isUnsafe\":false}],\"recs\":[]}}\n",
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

    let limits = KernelCheckLimits {
        max_steps: 50_000_000,
        max_depth: 4096,
        max_expr_nodes: 4_000_000,
        max_decls: 100_000,
    };
    let cp = checkpoint_base_env(
        MINI_BASE.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        8 * 1024 * 1024,
        &limits,
    )
    .expect("mini base checkpoint");

    let encode_incumbent_nld1 = |bytes: &[u8]| -> Vec<u8> {
        let mut full = String::from(MINI_BASE);
        full.push_str(
            "{\"in\":32,\"str\":{\"pre\":0,\"str\":\"IncCode\"}}\n\
             {\"in\":33,\"str\":{\"pre\":0,\"str\":\"IncNs\"}}\n\
             {\"in\":34,\"str\":{\"pre\":33,\"str\":\"ok\"}}\n",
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
             {{\"def\":{{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":32,\"safety\":\"safe\",\"type\":88,\"value\":{outer_tail}}}}}\n\
             {{\"thm\":{{\"levelParams\":[],\"name\":34,\"type\":{ty},\"value\":{val}}}}}\n"
        ));
        encode_delta_from_text_export(&full, cp.base_decl_names(), cp.closure_blake3())
            .expect("encode incumbent nld1")
    };

    let stmt = OptionBNoStdExprAst::app(
        OptionBNoStdExprAst::Const("IncumbentPred".to_string()),
        OptionBNoStdExprAst::Const("IncCode".to_string()),
    );
    let empty_nld1 = encode_incumbent_nld1(&[]);
    let meaning_pin = derive_delta_meaning_closure_blake3(
        &cp,
        &empty_nld1,
        &stmt,
        "IncCode",
        ByteListLayout::ChunkedListU8,
        limits,
    )
    .expect("meaning pin");

    let inc_nld1 = encode_incumbent_nld1(text_bytes);
    let sym = NpkgV3BuildSymbol {
        name: prog.fn_name(),
        exec_offset: 0,
        size_bytes: text_bytes.len() as u32,
        stack_bound_bytes: base_art.static_stack_bound_bytes as u32,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id: spec_id_bytes,
        target_root: "IncNs.ok",
        nld1_bytes: &inc_nld1,
    };
    let inc_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: spec_id_bytes,
        contract_id,
        abi_id,
        metadata_bytes: b"proof-admitted-incumbent",
        exec_text_bytes: text_bytes,
        payload_bytes: &built_elf.elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build incumbent npkg v3");

    let key = (
        NpkgCoreIsaProfile::X86_64Avx2.as_str().to_string(),
        prog.fn_name().to_string(),
    );
    let mut stmts = BTreeMap::new();
    stmts.insert(key.clone(), stmt);
    let mut bindings = BTreeMap::new();
    bindings.insert(
        key.clone(),
        DeltaCodeBinding {
            code_def: "IncCode".to_string(),
            code_layout: ByteListLayout::ChunkedListU8,
            meaning_closure_blake3: meaning_pin,
        },
    );
    let mut spec_ids = BTreeMap::new();
    spec_ids.insert(key, spec_id_bytes);
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(spec_id_bytes),
        expected_exec_text_blake3: Some(*blake3::hash(text_bytes).as_bytes()),
        expected_artifact_blake3: Some(*blake3::hash(&built_elf.elf).as_bytes()),
    };
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &cp,
        expected_symbol_spec_ids: Some(&spec_ids),
        expected_statements: &stmts,
        symbol_bindings: &bindings,
        limits,
    };
    let (_, admitted) =
        verify_npkg_v3_embed_admitted(&inc_npkg, &auth, &policy).expect("admit incumbent");
    let proof_incumbent = AdmittedParetoCandidate::from_npkg_v3_admitted(
        &admitted,
        &inc_npkg,
        ParetoCandidateMetrics {
            step_bound: 999_999_999,
            ct_level: 0,
            dep_cut_mask: 0,
        },
    )
    .expect("mint ProofAdmitted incumbent");
    let inc_npkg_blob = proof_incumbent.npkg_blob_blake3().clone();
    let inc_pt_bytes = admitted.view().structure().proof_table_slice().to_vec();
    let inc_pt_blob = Blake3Hex32::of_bytes(&inc_pt_bytes);

    {
        let mut sharded = ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("sharded");
        let barrier = StoreWriteBarrier::acquire(&store_dir).expect("barrier");
        let wlock = WorldStoreLock::acquire_under_barrier(&store_dir, &barrier).expect("wlock");
        let wref = AtomicWorldRootRef::open(store_dir.clone()).expect("wref");
        sharded
            .put_blob_verified(&inc_npkg_blob, &inc_npkg)
            .expect("put inc npkg");
        sharded
            .put_blob_verified(&inc_pt_blob, &inc_pt_bytes)
            .expect("put inc pt");
        let ins =
            insert_pareto_candidate(&mut sharded, None, proof_incumbent).expect("insert incumbent");
        assert!(ins.admitted_to_frontier());
        let world = commit_world_root(
            &mut sharded,
            WorldRootCommitInput::genesis(None, Some(ins.new_pareto_root().clone()), None, None),
        )
        .expect("commit world");
        wref.compare_and_swap_under_lock(&wlock, None, &world)
            .expect("cas world root");
    }

    // Now run `noble evolve` on the SAME kernel & store: evolved IntegrityAdmitted candidates
    // are MUCH smaller & faster than the baseline ProofAdmitted incumbent, yet MUST NEVER evict it!
    let mut cfg = EvolveCliConfig::new(kernel_path, store_dir.clone());
    cfg.bench_iters = 2_000;
    let receipt = run_evolve_engine(&cfg).expect("run evolve with ProofAdmitted incumbent");
    assert_eq!(receipt.preserved_proof_admitted_incumbents(), 1);
    assert!(receipt.verify_receipt_digest());

    let sharded = ShardedDiskBlobStore::open_existing(store_dir.join("blobs")).expect("sharded");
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

    // 1. ProofAdmitted incumbent MUST still be present in the frontier!
    assert!(
        frontier.iter().any(|c| {
            c.admission_tier() == ParetoAdmissionTier::ProofAdmitted
                && c.npkg_blob_blake3() == &inc_npkg_blob
        }),
        "ProofAdmitted incumbent was evicted!"
    );
    // 2. `resolve_pareto_optimal` MUST STILL return ONLY the ProofAdmitted incumbent!
    let resolved = resolve_pareto_optimal(
        &sharded,
        world.pareto_egraph_root(),
        &spec_hex,
        NpkgCoreIsaProfile::X86_64Avx2.as_str(),
        u64::MAX,
        0,
    )
    .expect("resolve optimal")
    .expect("ProofAdmitted candidate resolved");
    assert_eq!(
        resolved.admission_tier(),
        ParetoAdmissionTier::ProofAdmitted
    );
    assert_eq!(resolved.npkg_blob_blake3(), &inc_npkg_blob);

    let _ = fs::remove_dir_all(&tmp);
}
