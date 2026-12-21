#![forbid(unsafe_code)]
//! Live E2E Suite for RSI Loop #2: Self-Evolving Compiler Passes Gated by Noble's
//! Own Self-Hosted Translation Validators (`kernels/verify/tv_*.nssa`).
//!
//! Proves:
//! 1. Multi-round corpus evolution across 10 real Noble `.nssa` kernels (`kv_slot_commit`,
//!    `pvh_tcp_arp_tx`, `resp_cmd_router`, `resp_reply_format`, `os_blake3_auth`,
//!    `os_cap_arena`, `blake3_compress`, `adler32_swar`, `rfc8439_ct_verify`, `literal_find`)
//!    produces **strict positive code-size & instruction reduction** with a strictly monotonic
//!    Pareto archive and honest `noble.self-evolving-passes.v1` JSON receipt.
//! 2. **100% fail-closed rejection (`E_SELF_TV_REJECTED`)** across 17 adversarial/unsound
//!    compiler pass mutants covering ALL 4 self-hosted translation validators
//!    (`tv_peephole_equiv.nssa`, `tv_cfg_regalloc.nssa`, `tv_autovec_equiv.nssa`,
//!    `tv_nsto_dag_link.nssa`), plus tampered live `FastTvWitnessBundle` text-binding &
//!    witness-byte attacks.
//! 3. **Live AMD Zen 5 `PROT_NONE` guard-page + `0xA5A5A5A5DEADBEEF` poisoned-stack +
//!    callee-saved/RSP canary differential parity** (`>= 6,000` guarded hardware calls) between
//!    baseline and evolved compiled x86-64 machine code AND exact `eval_store_world_ssa`
//!    interpreter parity across 6 real corpus kernels (`0` mismatches, `0` clobbers, `0` SIGSEGV).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::nssa_fast_codegen::compile_store_world_fast_with_tv;
use noble_lower::self_evolving_passes::{
    load_default_evolution_corpus, run_self_evolving_pass_campaign,
    validate_candidate_with_self_tv, validate_fast_tv_bundle_with_self_tv, AutoVecStrategy,
    CompilerPassCandidate, CompilerPassSpec, DagLinkStrategy, PeepholePassRule, RegAllocStrategy,
    SelfTvValidatorSuite, E_SELF_TV_REJECTED, SELF_EVOLVING_PASSES_SCHEMA,
    SELF_EVOLVING_PASSES_TRUST_ROLE,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn find_clang_binary() -> String {
    for var in ["NOBLE_CLANG", "CLANG", "CC"] {
        if let Ok(val) = std::env::var(var) {
            let trimmed = val.trim();
            if !trimmed.is_empty() && Path::new(trimmed).is_file() {
                return trimmed.to_string();
            }
        }
    }
    for cand in ["clang", "cc", "gcc"] {
        if Command::new(cand)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            return cand.to_string();
        }
    }
    "cc".to_string()
}

fn artifact_work_dir(subdir: &str) -> PathBuf {
    let dir = std::env::temp_dir()
        .join(format!("noble-rsi2-passes-{}", std::process::id()))
        .join(subdir);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create rsi2 work dir");
    dir
}

#[test]
fn rsi_loop2_corpus_evolution_campaign_e2e() {
    let root = repo_root();
    let suite = SelfTvValidatorSuite::load_from_repo_root(&root)
        .expect("load all 4 self-hosted TV validators");
    let corpus = load_default_evolution_corpus(&root).expect("load 10-kernel Noble corpus");
    assert_eq!(corpus.len(), 10);

    let output = run_self_evolving_pass_campaign(&suite, &corpus)
        .expect("RSI Loop #2 evolutionary campaign must succeed");
    let receipt = &output.receipt;

    // 1. Honest schema, trust role, and tamper-evident receipt digest.
    assert_eq!(receipt.schema, SELF_EVOLVING_PASSES_SCHEMA);
    assert_eq!(receipt.trust_role, SELF_EVOLVING_PASSES_TRUST_ROLE);
    assert!(!receipt.execution_admitted);
    receipt
        .verify_receipt_blake3()
        .expect("receipt_blake3 must verify cleanly");

    let json_text = serde_json::to_string_pretty(receipt).expect("serialize receipt JSON");
    assert!(
        !json_text.contains("independent_kernel_verified"),
        "untrusted compiler receipt must NEVER claim independent kernel verification"
    );

    // 2. Strict positive code-size AND instruction reduction across the real corpus
    //    (with exact per-kernel accounting sum parity).
    let sum_base_bytes: usize = receipt
        .corpus_kernels
        .iter()
        .map(|k| k.baseline_text_bytes)
        .sum();
    let sum_evo_bytes: usize = receipt
        .corpus_kernels
        .iter()
        .map(|k| k.evolved_text_bytes)
        .sum();
    let sum_base_insts: usize = receipt
        .corpus_kernels
        .iter()
        .map(|k| k.baseline_inst_count)
        .sum();
    let sum_evo_insts: usize = receipt
        .corpus_kernels
        .iter()
        .map(|k| k.evolved_inst_count)
        .sum();
    assert_eq!(sum_base_bytes, receipt.baseline_total_text_bytes);
    assert_eq!(sum_evo_bytes, receipt.evolved_total_text_bytes);
    assert_eq!(sum_base_insts, receipt.baseline_total_insts);
    assert_eq!(sum_evo_insts, receipt.evolved_total_insts);

    assert!(
        receipt.evolved_total_text_bytes < receipt.baseline_total_text_bytes,
        "evolved text bytes ({}) must be strictly smaller than baseline ({})",
        receipt.evolved_total_text_bytes,
        receipt.baseline_total_text_bytes
    );
    assert!(
        receipt.total_text_bytes_saved > 0,
        "must achieve strict positive byte reduction across corpus"
    );
    assert!(
        receipt.total_insts_saved > 0,
        "must achieve strict positive instruction reduction across corpus"
    );
    assert!(
        receipt.total_text_reduction_pct > 5.0,
        "expected meaningful >5% code-size reduction across real Noble kernels, got {:.2}%",
        receipt.total_text_reduction_pct
    );

    // 3. Strictly monotonic Pareto frontier across all 3 evolutionary rounds.
    assert_eq!(receipt.rounds.len(), 3);
    let mut prev_best = receipt.baseline_total_text_bytes;
    for r in &receipt.rounds {
        assert!(
            r.round_best_text_bytes <= prev_best,
            "round {} regressed best_text_bytes ({} > {})",
            r.round,
            r.round_best_text_bytes,
            prev_best
        );
        prev_best = r.round_best_text_bytes;
    }
    assert!(
        !receipt.pareto_archive.entries().is_empty(),
        "Pareto archive must contain TV-validated promoted passes"
    );
    for entry in receipt.pareto_archive.entries() {
        assert!(
            !entry.candidate.spec.is_adversarial_mutant(),
            "adversarial mutant `{}` must NEVER enter Pareto archive!",
            entry.candidate.candidate_id
        );
        entry
            .candidate
            .verify_rule_blake3()
            .expect("promoted candidate rule_blake3 must verify");
    }

    // 4. Live emitted FastTvWitnessBundle checks across real corpus kernels + DAG compaction.
    assert!(
        receipt.live_tv_cfg_witnesses_verified > 0,
        "expected live tv_cfg_regalloc checks on real corpus kernels"
    );
    assert!(
        receipt.live_tv_peephole_rules_verified > 0,
        "expected live tv_peephole_equiv checks on real corpus kernels"
    );
    assert!(
        receipt.live_tv_autovec_records_verified > 0,
        "expected live tv_autovec_equiv checks on real auto-vectorized corpus kernels"
    );
    assert!(
        receipt.vectorized_loops_verified > 0,
        "expected >= 1 real corpus loop vectorized and TV-verified"
    );
    assert!(
        receipt.dag_evolved_inclusive_stack_bytes < receipt.dag_baseline_inclusive_stack_bytes,
        "expected TV-verified NSTO DAG schedule to compact transitive stack ({} vs {})",
        receipt.dag_evolved_inclusive_stack_bytes,
        receipt.dag_baseline_inclusive_stack_bytes
    );

    // 5. 100% fail-closed rejection of EVERY adversarial mutant proposed in the campaign.
    assert!(
        receipt.mutants_tested >= 13,
        "expected >= 13 adversarial mutants tested in campaign, got {}",
        receipt.mutants_tested
    );
    assert_eq!(
        receipt.mutants_killed, receipt.mutants_tested,
        "every adversarial mutant must be killed by self-hosted TV"
    );
    assert!((receipt.mutant_kill_rate_pct - 100.0).abs() < f64::EPSILON);
    for rej in &receipt.rejected_candidates {
        assert_eq!(rej.error_code, E_SELF_TV_REJECTED);
        assert!(
            rej.checker_rc.is_some_and(|rc| rc < 0),
            "rejected candidate `{}` must carry negative TV denial code",
            rej.candidate_id
        );
    }

    eprintln!(
        "RSI_LOOP2_CAMPAIGN_OK: corpus={} baseline={}B ({} insts) -> evolved={}B ({} insts) saved={}B ({:.2}%, -{} insts) live_tv(cfg={}, peep_rules={}, autovec={}) dag_stack({}B->{}B) pareto_promoted={} mutants_killed={}/{} ({:.1}%)",
        receipt.corpus_count,
        receipt.baseline_total_text_bytes,
        receipt.baseline_total_insts,
        receipt.evolved_total_text_bytes,
        receipt.evolved_total_insts,
        receipt.total_text_bytes_saved,
        receipt.total_text_reduction_pct,
        receipt.total_insts_saved,
        receipt.live_tv_cfg_witnesses_verified,
        receipt.live_tv_peephole_rules_verified,
        receipt.live_tv_autovec_records_verified,
        receipt.dag_baseline_inclusive_stack_bytes,
        receipt.dag_evolved_inclusive_stack_bytes,
        receipt.pareto_archive.entries().len(),
        receipt.mutants_killed,
        receipt.mutants_tested,
        receipt.mutant_kill_rate_pct
    );
    for k in &receipt.corpus_kernels {
        eprintln!(
            "  kernel={:<20} base={:5}B -> evo={:5}B (saved={:+5}B {:+6.2}%) stack={}B->{}B rw_rules={} mir_steps={} autovec=({},{}) tv=(cfg:{},peep:{},avec:{})",
            k.kernel_name,
            k.baseline_text_bytes,
            k.evolved_text_bytes,
            k.bytes_saved,
            k.reduction_pct,
            k.baseline_stack_bytes,
            k.evolved_stack_bytes,
            k.rewrite_trace_rules_applied,
            k.mir_superopt_steps,
            k.autovec_loops_vectorized,
            k.autovec_reductions_vectorized,
            k.live_tv_cfg_checked,
            k.live_tv_peephole_rules_checked,
            k.live_tv_autovec_records_checked
        );
    }
}

#[test]
fn rsi_loop2_all_four_tv_kernels_fail_closed_on_adversarial_mutants_and_tampered_bundles() {
    let root = repo_root();
    let suite = SelfTvValidatorSuite::load_from_repo_root(&root)
        .expect("load all 4 self-hosted TV validators");

    // 1. Direct adversarial mutants across ALL 4 self-hosted TV kernels (17 mutants total).
    let mutants: &[(&str, CompilerPassSpec, &str, i64)] = &[
        // tv_peephole_equiv.nssa
        (
            "bad_peep_mov1_xor",
            CompilerPassSpec::Peephole(PeepholePassRule::MutantMovNonZeroToXor),
            "tv_peephole_equiv",
            -6,
        ),
        (
            "bad_peep_flags_live",
            CompilerPassSpec::Peephole(PeepholePassRule::MutantFlagsLiveClobber),
            "tv_peephole_equiv",
            -3,
        ),
        (
            "bad_peep_zext32_del",
            CompilerPassSpec::Peephole(PeepholePassRule::MutantDeadMove32BitZeroExt),
            "tv_peephole_equiv",
            -6,
        ),
        (
            "bad_peep_lea_alias",
            CompilerPassSpec::Peephole(PeepholePassRule::MutantLeaAliasClobber),
            "tv_peephole_equiv",
            -5,
        ),
        // tv_cfg_regalloc.nssa
        (
            "bad_ra_rbx_clobber",
            CompilerPassSpec::RegAlloc(RegAllocStrategy::MutantDroppedCalleeSavedRestore),
            "tv_cfg_regalloc",
            -8,
        ),
        (
            "bad_ra_uninit_reload",
            CompilerPassSpec::RegAlloc(RegAllocStrategy::MutantDroppedSpillReadUninit),
            "tv_cfg_regalloc",
            -4,
        ),
        (
            "bad_ra_stack_overflow",
            CompilerPassSpec::RegAlloc(RegAllocStrategy::MutantStackBoundOverflow),
            "tv_cfg_regalloc",
            -5,
        ),
        (
            "bad_ra_parcopy_clash",
            CompilerPassSpec::RegAlloc(RegAllocStrategy::MutantParCopyInterference),
            "tv_cfg_regalloc",
            -7,
        ),
        // tv_autovec_equiv.nssa
        (
            "bad_avec_lane7",
            CompilerPassSpec::AutoVec(AutoVecStrategy::MutantMismatchedLaneWidth),
            "tv_autovec_equiv",
            -4,
        ),
        (
            "bad_avec_stride2",
            CompilerPassSpec::AutoVec(AutoVecStrategy::MutantNonContiguousStride),
            "tv_autovec_equiv",
            -3,
        ),
        (
            "bad_avec_alias_io",
            CompilerPassSpec::AutoVec(AutoVecStrategy::MutantAliasedInOutBuffers),
            "tv_autovec_equiv",
            -9,
        ),
        (
            "bad_avec_no_tail",
            CompilerPassSpec::AutoVec(AutoVecStrategy::MutantMissingScalarTail),
            "tv_autovec_equiv",
            -8,
        ),
        (
            "bad_avec_and_id0",
            CompilerPassSpec::AutoVec(AutoVecStrategy::MutantBadMonoidIdentity),
            "tv_autovec_equiv",
            -5,
        ),
        // tv_nsto_dag_link.nssa
        (
            "bad_dag_cycle",
            CompilerPassSpec::NstoDagLink(DagLinkStrategy::MutantCyclicCalleeEdge),
            "tv_nsto_dag_link",
            -6,
        ),
        (
            "bad_dag_ct_downgrade",
            CompilerPassSpec::NstoDagLink(DagLinkStrategy::MutantCtPolicyDowngrade),
            "tv_nsto_dag_link",
            -11,
        ),
        (
            "bad_dag_stack_limit",
            CompilerPassSpec::NstoDagLink(DagLinkStrategy::MutantStackBudgetExceeded),
            "tv_nsto_dag_link",
            -9,
        ),
        (
            "bad_dag_forged_stack",
            CompilerPassSpec::NstoDagLink(DagLinkStrategy::MutantForgedInclusiveStack),
            "tv_nsto_dag_link",
            -10,
        ),
    ];

    for &(name, spec, exp_checker, exp_rc) in mutants {
        let cand = CompilerPassCandidate::new(name, 1, None, spec, "adversarial mutant");
        let err = validate_candidate_with_self_tv(&suite, &cand)
            .expect_err(&format!("mutant `{name}` MUST fail closed with E_SELF_TV_REJECTED"));
        assert_eq!(err.code, E_SELF_TV_REJECTED);
        assert_eq!(err.checker, exp_checker);
        assert_eq!(
            err.checker_rc,
            Some(exp_rc),
            "mutant `{name}` expected denial rc={exp_rc}, got {:?}",
            err.checker_rc
        );
    }

    // 2. Live FastTvWitnessBundle tamper controls on real `kernels/search/literal_find.nssa`!
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let lit_src = std::fs::read_to_string(root.join("kernels/search/literal_find.nssa"))
        .expect("read literal_find.nssa");
    let lit_prog = parse_store_world_ssa(&lit_src, &reg).expect("parse literal_find.nssa");
    let (lit_art, lit_bundle) =
        compile_store_world_fast_with_tv(&lit_prog).expect("compile literal_find with TV");

    let clean_verdict = validate_fast_tv_bundle_with_self_tv(&suite, &lit_bundle, &lit_art.text_bytes)
        .expect("unmodified literal_find TV bundle must pass all self-hosted TV checkers");
    assert!(clean_verdict.cfg_witnesses_checked() >= 1);
    assert!(clean_verdict.autovec_records_checked() >= 1);

    // 2a. Flip 1 byte in compiled machine code -> text binding MUST fail closed.
    let mut tampered_text = lit_art.text_bytes.clone();
    tampered_text[0] ^= 0x01;
    let err_bind = validate_fast_tv_bundle_with_self_tv(&suite, &lit_bundle, &tampered_text)
        .expect_err("tampered .text bytes must fail witness bundle binding");
    assert_eq!(err_bind.code, E_SELF_TV_REJECTED);

    // 2b. Tamper live autovec witness stride (`1 -> 2`) -> `tv_autovec_equiv.nssa` MUST fail closed!
    let mut tampered_bundle = lit_bundle.clone();
    tampered_bundle.autovec[0].bytes[64 + 8] = 2;
    let err_avec = validate_fast_tv_bundle_with_self_tv(&suite, &tampered_bundle, &lit_art.text_bytes)
        .expect_err("tampered live autovec witness stride must fail closed");
    assert_eq!(err_avec.code, E_SELF_TV_REJECTED);
    assert_eq!(err_avec.checker, "tv_autovec_equiv");
    assert_eq!(err_avec.checker_rc, Some(-3));
}

// ============================================================================
// Live AMD Zen 5 PROT_NONE + 0xA5A5A5A5DEADBEEF Poisoned-Stack Parity Harness
// ============================================================================

const ABI_TRAMPOLINE_ASM: &str = r#"
.text
.globl call_abi_checked
.type call_abi_checked, @function
call_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)
    movq %r9, 16(%rsp)

    movq %rsi, %rdi
    movq %rdx, %rsi
    movq %rcx, %rdx
    movq %r8,  %rcx

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -4096(%rsp), %r11
    movq $512, %rbx
.Lpoison_loop:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison_loop

    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r10
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je .Lok_rbx
    orq $1, %rcx
.Lok_rbx:
    movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je .Lok_rbp
    orq $2, %rcx
.Lok_rbp:
    movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je .Lok_r12
    orq $4, %rcx
.Lok_r12:
    movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je .Lok_r13
    orq $8, %rcx
.Lok_r13:
    movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je .Lok_r14
    orq $16, %rcx
.Lok_r14:
    movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je .Lok_r15
    orq $32, %rcx
.Lok_r15:
    cmpq 8(%rsp), %rsp
    je .Lok_rsp
    orq $64, %rcx
.Lok_rsp:
    movq 16(%rsp), %r9
    movq %rcx, (%r9)

    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_abi_checked, .-call_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

const ZEN5_PARITY_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

extern int64_t call_abi_checked(
    void *fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *clobber_mask
);

typedef struct {
    uint8_t *base;
    uint8_t *data;
    size_t data_size;
} GuardedMem;

static GuardedMem alloc_guarded_rw(size_t data_pages_bytes) {
    const size_t page = 4096;
    size_t total = page + data_pages_bytes + page;
    void *raw = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap rw"); exit(2); }
    uint8_t *b = (uint8_t *)raw;
    if (mprotect(b, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
    if (mprotect(b + page + data_pages_bytes, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
    GuardedMem g = { b, b + page, data_pages_bytes };
    return g;
}

static GuardedMem load_guarded_rx(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    if (fseek(f, 0, SEEK_END) != 0) { perror("fseek"); exit(2); }
    long sz = ftell(f);
    if (sz <= 0) { fprintf(stderr, "empty bin %s\n", path); exit(2); }
    rewind(f);
    size_t n = (size_t)sz;
    size_t pages = ((n + 4095) / 4096) * 4096;
    GuardedMem g = alloc_guarded_rw(pages);
    memset(g.data, 0xCC, pages);
    if (fread(g.data, 1, n, f) != n) { perror("fread"); exit(2); }
    fclose(f);
    if (mprotect(g.data, pages, PROT_READ | PROT_EXEC) != 0) { perror("mprotect rx"); exit(2); }
    return g;
}

static uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *st = x;
    return x;
}

static void fill_rand(uint8_t *dst, size_t len, uint64_t *rng) {
    for (size_t i = 0; i < len; i++) {
        dst[i] = (uint8_t)(xorshift64(rng) & 0xFF);
    }
}

int main(int argc, char **argv) {
    /* argv[1..12]: 6 pairs of (base.bin, evo.bin) for:
       0: kv_slot_commit
       1: rfc8439_ct_verify
       2: blake3_compress
       3: adler32_swar
       4: literal_find
       5: os_blake3_auth
       argv[13]: ref_vectors.bin (deterministic interpreter golden checks) */
    if (argc != 14) {
        fprintf(stderr, "usage: harness b0 e0 b1 e1 b2 e2 b3 e3 b4 e4 b5 e5 refs.bin\n");
        return 2;
    }

    GuardedMem bins[6][2];
    for (int k = 0; k < 6; k++) {
        bins[k][0] = load_guarded_rx(argv[1 + k * 2]);
        bins[k][1] = load_guarded_rx(argv[1 + k * 2 + 1]);
    }

    GuardedMem buf0_b = alloc_guarded_rw(4096);
    GuardedMem buf1_b = alloc_guarded_rw(4096);
    GuardedMem buf0_e = alloc_guarded_rw(4096);
    GuardedMem buf1_e = alloc_guarded_rw(4096);

    uint64_t total_calls = 0;
    uint64_t total_mismatches = 0;
    uint64_t total_clobbers = 0;

    /* 1. Verify exact interpreter-golden vectors from refs.bin */
    FILE *rf = fopen(argv[13], "rb");
    if (!rf) { perror(argv[13]); return 2; }
    uint32_t num_refs = 0;
    if (fread(&num_refs, 4, 1, rf) != 1) { perror("read num_refs"); return 2; }
    for (uint32_t i = 0; i < num_refs; i++) {
        uint32_t kid = 0, b0_len = 0, b1_len = 0, a1_is_ptr = 0;
        uint64_t a1_val = 0, a2 = 0, a3 = 0;
        int64_t exp_rc = 0;
        if (fread(&kid, 4, 1, rf) != 1 || fread(&b0_len, 4, 1, rf) != 1 ||
            fread(&b1_len, 4, 1, rf) != 1 || fread(&a1_is_ptr, 4, 1, rf) != 1 ||
            fread(&a1_val, 8, 1, rf) != 1 || fread(&a2, 8, 1, rf) != 1 ||
            fread(&a3, 8, 1, rf) != 1 || fread(&exp_rc, 8, 1, rf) != 1) {
            perror("read ref hdr");
            return 2;
        }
        memset(buf0_b.data, 0, 4096);
        memset(buf1_b.data, 0, 4096);
        if (b0_len > 0 && fread(buf0_b.data, 1, b0_len, rf) != b0_len) { perror("read b0"); return 2; }
        if (b1_len > 0 && fread(buf1_b.data, 1, b1_len, rf) != b1_len) { perror("read b1"); return 2; }
        memcpy(buf0_e.data, buf0_b.data, 4096);
        memcpy(buf1_e.data, buf1_b.data, 4096);

        uint64_t clob_b = 0, clob_e = 0;
        uint64_t arg1_b = a1_is_ptr ? (uint64_t)(uintptr_t)buf1_b.data : a1_val;
        uint64_t arg1_e = a1_is_ptr ? (uint64_t)(uintptr_t)buf1_e.data : a1_val;
        int64_t rc_b = call_abi_checked(bins[kid][0].data, (uint64_t)(uintptr_t)buf0_b.data, arg1_b, a2, a3, &clob_b);
        int64_t rc_e = call_abi_checked(bins[kid][1].data, (uint64_t)(uintptr_t)buf0_e.data, arg1_e, a2, a3, &clob_e);
        total_calls += 2;
        if (clob_b != 0 || clob_e != 0) total_clobbers++;
        if (rc_b != exp_rc || rc_e != exp_rc ||
            memcmp(buf0_b.data, buf0_e.data, 4096) != 0 ||
            memcmp(buf1_b.data, buf1_e.data, 4096) != 0) {
            fprintf(stderr, "REF_MISMATCH idx=%u kid=%u exp=%lld base=%lld evo=%lld\n",
                i, kid, (long long)exp_rc, (long long)rc_b, (long long)rc_e);
            total_mismatches++;
        }
    }
    fclose(rf);

    /* 2. 6,000 live Zen 5 PROT_NONE + poisoned-stack randomized differential fuzz calls
       (500 iterations x 2 binaries x 6 real kernels = 6,000 guarded hardware calls). */
    uint64_t rng = 0xD1B54A32D192ED03ULL;
    for (int iter = 0; iter < 500; iter++) {
        for (int kid = 0; kid < 6; kid++) {
            memset(buf0_b.data, 0, 4096);
            memset(buf1_b.data, 0, 4096);
            uint64_t a1_val = 0, a2 = 0, a3 = 0;
            int a1_is_ptr = 1;

            if (kid == 0) {
                /* kv_slot_commit(%slot[64], %op in {0,1}, %val, %delta) */
                fill_rand(buf0_b.data, 64, &rng);
                a1_is_ptr = 0;
                a1_val = (uint64_t)(iter & 1);
                a2 = xorshift64(&rng);
                a3 = xorshift64(&rng);
            } else if (kid == 1) {
                /* rfc8439_ct_verify(%tags[64], %out[64], %op, %arg) */
                fill_rand(buf0_b.data, 32, &rng);
                if ((iter & 1) == 0) {
                    memcpy(buf0_b.data + 16, buf0_b.data, 16);
                }
                fill_rand(buf1_b.data, 64, &rng);
                a2 = 0;
                a3 = 0;
            } else if (kid == 2) {
                /* blake3_compress(%ctx[128], %io[128], %op in {1,2,3}, %len) */
                fill_rand(buf0_b.data, 48, &rng);
                uint32_t blk_len = (uint32_t)(xorshift64(&rng) % 65);
                memcpy(buf0_b.data + 40, &blk_len, 4);
                fill_rand(buf1_b.data, 64, &rng);
                a2 = (uint64_t)((iter % 3) + 1);
                a3 = blk_len;
            } else if (kid == 3) {
                /* adler32_swar(%ctx, %io[len], %init_adler, %len <= 2048) */
                size_t len = (size_t)(xorshift64(&rng) % 1025);
                fill_rand(buf1_b.data, len, &rng);
                a2 = (iter % 4 == 0) ? 1ULL : (xorshift64(&rng) & 0xFFFFFFFFULL);
                a3 = (uint64_t)len;
            } else if (kid == 4) {
                /* literal_find(%ctx[72], %io[len], %op=1, %len <= 1024) */
                size_t hlen = (size_t)((xorshift64(&rng) % 512) + 16);
                uint64_t nlen = (xorshift64(&rng) % 16) + 1;
                if (nlen > hlen) nlen = hlen;
                fill_rand(buf1_b.data, hlen, &rng);
                memcpy(buf0_b.data, &nlen, 8);
                if ((iter & 1) == 0) {
                    size_t pos = (size_t)(xorshift64(&rng) % (hlen - (size_t)nlen + 1));
                    memcpy(buf0_b.data + 8, buf1_b.data + pos, (size_t)nlen);
                } else {
                    fill_rand(buf0_b.data + 8, (size_t)nlen, &rng);
                }
                a2 = 1;
                a3 = (uint64_t)hlen;
            } else {
                /* os_blake3_auth(%ctx[2048], %pkt[1024], %op=1 SIGN, %arg=payload_len) */
                fill_rand(buf0_b.data, 128, &rng);
                size_t plen = (size_t)(xorshift64(&rng) % 256);
                uint32_t magic = 0x48534D4EU;
                memcpy(buf1_b.data + 0, &magic, 4);
                buf1_b.data[4] = 1;
                buf1_b.data[5] = 1;
                buf1_b.data[6] = 0x1F;
                uint32_t seq = (uint32_t)(iter + 1);
                memcpy(buf1_b.data + 12, &seq, 4);
                uint32_t plen32 = (uint32_t)plen;
                memcpy(buf1_b.data + 16, &plen32, 4);
                fill_rand(buf1_b.data + 24, plen, &rng);
                a2 = 1;
                a3 = (uint64_t)plen;
            }

            memcpy(buf0_e.data, buf0_b.data, 4096);
            memcpy(buf1_e.data, buf1_b.data, 4096);

            uint64_t clob_b = 0, clob_e = 0;
            uint64_t arg1_b = a1_is_ptr ? (uint64_t)(uintptr_t)buf1_b.data : a1_val;
            uint64_t arg1_e = a1_is_ptr ? (uint64_t)(uintptr_t)buf1_e.data : a1_val;
            int64_t rc_b = call_abi_checked(bins[kid][0].data, (uint64_t)(uintptr_t)buf0_b.data, arg1_b, a2, a3, &clob_b);
            int64_t rc_e = call_abi_checked(bins[kid][1].data, (uint64_t)(uintptr_t)buf0_e.data, arg1_e, a2, a3, &clob_e);
            total_calls += 2;
            if (clob_b != 0 || clob_e != 0) total_clobbers++;
            if (rc_b != rc_e ||
                memcmp(buf0_b.data, buf0_e.data, 4096) != 0 ||
                memcmp(buf1_b.data, buf1_e.data, 4096) != 0) {
                fprintf(stderr, "FUZZ_MISMATCH kid=%d iter=%d base=%lld evo=%lld\n",
                    kid, iter, (long long)rc_b, (long long)rc_e);
                total_mismatches++;
            }
        }
    }

    printf("ZEN5_PARITY_SUMMARY %llu %llu %llu\n",
        (unsigned long long)total_calls,
        (unsigned long long)total_mismatches,
        (unsigned long long)total_clobbers);
    return (total_mismatches == 0 && total_clobbers == 0) ? 0 : 1;
}
"#;

#[test]
fn rsi_loop2_zen5_prot_none_differential_parity_baseline_vs_evolved() {
    let root = repo_root();
    let suite = SelfTvValidatorSuite::load_from_repo_root(&root)
        .expect("load self-hosted TV suite");
    let corpus = load_default_evolution_corpus(&root).expect("load corpus");
    let output = run_self_evolving_pass_campaign(&suite, &corpus)
        .expect("run campaign for baseline vs evolved binaries");

    let target_names = [
        "kv_slot_commit",
        "rfc8439_ct_verify",
        "blake3_compress",
        "adler32_swar",
        "literal_find",
        "os_blake3_auth",
    ];

    let work_dir = artifact_work_dir("zen5-parity");
    let mut bin_args: Vec<PathBuf> = Vec::with_capacity(12);
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut parsed_targets = Vec::with_capacity(6);

    for &name in &target_names {
        let pair = output
            .compiled_pairs
            .iter()
            .find(|p| p.kernel_name == name)
            .unwrap_or_else(|| panic!("missing compiled pair for {name}"));
        let base_p = work_dir.join(format!("{name}.base.bin"));
        let evo_p = work_dir.join(format!("{name}.evo.bin"));
        std::fs::write(&base_p, &pair.baseline_text_bytes).expect("write base bin");
        std::fs::write(&evo_p, &pair.evolved_text_bytes).expect("write evo bin");
        bin_args.push(base_p);
        bin_args.push(evo_p);

        let src = corpus
            .iter()
            .find(|c| c.name == name)
            .expect("corpus source");
        parsed_targets.push(parse_store_world_ssa(&src.source, &reg).expect("parse target"));
    }

    // Build deterministic StoreWorld interpreter golden vectors for all 6 kernels.
    const B0_BASE: u64 = 0x10_0000;
    const B1_BASE: u64 = 0x20_0000;
    let mut refs_bin = Vec::new();
    let mut ref_records: Vec<(u32, Vec<u8>, Vec<u8>, bool, u64, u64, u64, i64)> = Vec::new();

    let eval_golden = |kid: usize, b0: &[u8], b1: &[u8], a1_is_ptr: bool, a1_val: u64, a2: u64, a3: u64| -> i64 {
        let mut mem: BTreeMap<u64, u8> = BTreeMap::new();
        for (i, &v) in b0.iter().enumerate() {
            mem.insert(B0_BASE + i as u64, v);
        }
        for (i, &v) in b1.iter().enumerate() {
            mem.insert(B1_BASE + i as u64, v);
        }
        let arg1 = if a1_is_ptr { B1_BASE } else { a1_val };
        eval_store_world_ssa(&parsed_targets[kid], [B0_BASE, arg1, a2, a3], &mut mem)
            .unwrap_or_else(|e| panic!("interpreter failed on {}: {e}", target_names[kid]))
            as i64
    };

    // 0: kv_slot_commit SET_ADD
    let kv_b0 = vec![0u8; 64];
    let rc0 = eval_golden(0, &kv_b0, &[], false, 1, 1000, 337);
    assert_eq!(rc0, 1337);
    ref_records.push((0, kv_b0, vec![], false, 1, 1000, 337, rc0));

    // 1: rfc8439_ct_verify match + mismatch
    let mut tag_match = vec![0u8; 64];
    for i in 0..16 {
        tag_match[i] = (i as u8).wrapping_mul(11);
        tag_match[16 + i] = tag_match[i];
    }
    let out_buf = vec![0x5Au8; 64];
    let rc1a = eval_golden(1, &tag_match, &out_buf, true, 0, 0, 0);
    assert_eq!(rc1a, 0);
    ref_records.push((1, tag_match.clone(), out_buf.clone(), true, 0, 0, 0, rc1a));
    let mut tag_diff = tag_match;
    tag_diff[0] ^= 0x80;
    let rc1b = eval_golden(1, &tag_diff, &out_buf, true, 0, 0, 0);
    assert_eq!(rc1b, -33);
    ref_records.push((1, tag_diff, out_buf, true, 0, 0, 0, rc1b));

    // 2: blake3_compress FULL
    let mut b3_ctx = vec![0u8; 128];
    b3_ctx[40] = 64;
    let b3_io = vec![0x42u8; 128];
    let rc2 = eval_golden(2, &b3_ctx, &b3_io, true, 0, 1, 64);
    assert_eq!(rc2, 64);
    ref_records.push((2, b3_ctx, b3_io, true, 0, 1, 64, rc2));

    // 3: adler32_swar ("Wikipedia" -> 0x11E60398)
    let wiki = b"Wikipedia".to_vec();
    let adler_ctx = vec![0u8; 16];
    let rc3 = eval_golden(3, &adler_ctx, &wiki, true, 0, 1, wiki.len() as u64);
    assert_eq!(rc3, 0x11E6_0398);
    ref_records.push((3, adler_ctx, wiki, true, 0, 1, 9, rc3));

    // 4: literal_find match at offset 41 inside 128-byte haystack (exercises AVX2 32B fast path!)
    let mut lit_ctx = vec![0u8; 72];
    let needle = b"NOBLE_TV";
    lit_ctx[0..8].copy_from_slice(&(needle.len() as u64).to_le_bytes());
    lit_ctx[8..8 + needle.len()].copy_from_slice(needle);
    let mut hay = vec![b'x'; 128];
    hay[41..41 + needle.len()].copy_from_slice(needle);
    let rc4 = eval_golden(4, &lit_ctx, &hay, true, 0, 1, hay.len() as u64);
    assert_eq!(rc4, 41);
    ref_records.push((4, lit_ctx, hay, true, 0, 1, 128, rc4));

    // 5: os_blake3_auth SIGN_NMSH_CAP
    let mut auth_ctx = vec![0u8; 2048];
    auth_ctx[0] = 0x77;
    let mut auth_pkt = vec![0u8; 1024];
    auth_pkt[0..4].copy_from_slice(&0x4853_4D4Eu32.to_le_bytes());
    auth_pkt[4] = 1;
    auth_pkt[5] = 1;
    auth_pkt[6] = 0x1F;
    auth_pkt[12..16].copy_from_slice(&1u32.to_le_bytes());
    auth_pkt[16..20].copy_from_slice(&32u32.to_le_bytes());
    let rc5 = eval_golden(5, &auth_ctx, &auth_pkt, true, 0, 1, 32);
    ref_records.push((5, auth_ctx, auth_pkt, true, 0, 1, 32, rc5));

    refs_bin.extend_from_slice(&(ref_records.len() as u32).to_le_bytes());
    for (kid, b0, b1, a1_is_ptr, a1_val, a2, a3, exp_rc) in ref_records {
        refs_bin.extend_from_slice(&kid.to_le_bytes());
        refs_bin.extend_from_slice(&(b0.len() as u32).to_le_bytes());
        refs_bin.extend_from_slice(&(b1.len() as u32).to_le_bytes());
        refs_bin.extend_from_slice(&u32::from(a1_is_ptr).to_le_bytes());
        refs_bin.extend_from_slice(&a1_val.to_le_bytes());
        refs_bin.extend_from_slice(&a2.to_le_bytes());
        refs_bin.extend_from_slice(&a3.to_le_bytes());
        refs_bin.extend_from_slice(&exp_rc.to_le_bytes());
        refs_bin.extend_from_slice(&b0);
        refs_bin.extend_from_slice(&b1);
    }

    let refs_path = work_dir.join("refs.bin");
    let tramp_path = work_dir.join("tramp.S");
    let c_path = work_dir.join("harness.c");
    let exe_path = work_dir.join("zen5_rsi2_parity");
    std::fs::write(&refs_path, &refs_bin).expect("write refs.bin");
    std::fs::write(&tramp_path, ABI_TRAMPOLINE_ASM).expect("write tramp.S");
    std::fs::write(&c_path, ZEN5_PARITY_HARNESS_C).expect("write harness.c");

    let clang = find_clang_binary();
    let cc = Command::new(&clang)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-o"])
        .arg(&exe_path)
        .arg(&c_path)
        .arg(&tramp_path)
        .output()
        .expect("invoke clang for Zen 5 PROT_NONE parity harness");
    assert!(
        cc.status.success(),
        "clang build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&cc.stdout),
        String::from_utf8_lossy(&cc.stderr)
    );

    let mut run_cmd = Command::new(&exe_path);
    for p in &bin_args {
        run_cmd.arg(p);
    }
    run_cmd.arg(&refs_path);
    let out = run_cmd.output().expect("execute Zen 5 PROT_NONE parity harness");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "Zen 5 PROT_NONE differential parity failed!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );

    let summary_line = stdout
        .lines()
        .find(|l| l.starts_with("ZEN5_PARITY_SUMMARY "))
        .unwrap_or_else(|| panic!("missing ZEN5_PARITY_SUMMARY in stdout:\n{stdout}"));
    let parts: Vec<&str> = summary_line.split_whitespace().collect();
    assert_eq!(parts.len(), 4);
    let calls: u64 = parts[1].parse().expect("parse calls");
    let mismatches: u64 = parts[2].parse().expect("parse mismatches");
    let clobbers: u64 = parts[3].parse().expect("parse clobbers");
    assert!(calls >= 6_000, "expected >= 6,000 guarded calls, got {calls}");
    assert_eq!(mismatches, 0, "expected 0 parity mismatches");
    assert_eq!(clobbers, 0, "expected 0 callee-saved/RSP clobbers");

    eprintln!(
        "RSI_LOOP2_ZEN5_PARITY_OK: calls={calls} mismatches={mismatches} clobbers={clobbers} (6 real kernels x baseline vs evolved + eval_store_world_ssa golden vectors, PROT_NONE + 0xA5A5A5A5DEADBEEF poisoned stack)"
    );
}
