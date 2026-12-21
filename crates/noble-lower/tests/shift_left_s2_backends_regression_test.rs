//! Regression tests for Shift-Left Compiler Backends (Worker S2):
//! - CRITICAL-1: Full 6-arg System V AMD64 support in `nssa_fast_codegen` & `store_world_superopt`
//!   and fail-closed `arity > 4` guard in `store_world_emit` (`rising_tide_promotion_gate.nssa`).
//! - CRITICAL-2 + MEDIUM-1: `BeladyCache` `[rsp+0]` stack-slot aliasing made unrepresentable
//!   under General Loop Spill Promotion + post-autovec `entry_live` recomputation.
//! - CRITICAL-3: Self-hosted TV witness cryptographic binding to `text_bytes`, zero `rbp`
//!   fake-stack-slot lies, and fail-closed `> 32` stack spill budget enforcement.
//! - HIGH-1: AVX2 `ByteScan` auto-vectorizer OOB read elimination (`len=33, disp=16` and
//!   unbounded sentinel-terminated buffers immediately preceding a `PROT_NONE` guard page).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::nssa_fast_codegen::{
    compile_store_world_fast, compile_store_world_fast_with_tv, compile_store_world_ssa_fast,
    FastTvCheckerKind,
};
use noble_lower::store_world_emit::{
    compile_parsed_store_world_with_link_inputs, compile_store_world_ssa_to_linked_elf,
    SwLinkInputTable,
};
use noble_lower::store_world_superopt::compile_store_world_superopt;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{
    eval_store_world_ssa, eval_store_world_ssa_args, parse_store_world_ssa,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn work_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("noble_s2_reg_{}_{}", tag, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp workdir");
    dir
}

fn find_c_compiler() -> String {
    for env_key in ["CC", "NOBLE_CLANG"] {
        if let Ok(val) = std::env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty()
                && (Path::new(trimmed).is_file()
                    || Command::new(trimmed)
                        .arg("--version")
                        .output()
                        .is_ok_and(|o| o.status.success()))
            {
                return trimmed.to_string();
            }
        }
    }
    for cand in ["cc", "gcc", "clang"] {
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

fn compile_and_run_c(dir: &Path, name: &str, c_src: &str, args: &[&str]) -> String {
    let c_path = dir.join(format!("{name}.c"));
    let exe_path = dir.join(name);
    fs::write(&c_path, c_src).expect("write C harness");
    let cc = find_c_compiler();
    let build = Command::new(&cc)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-o"])
        .arg(&exe_path)
        .arg(&c_path)
        .output()
        .expect("spawn C compiler");
    assert!(
        build.status.success(),
        "C harness `{name}` failed to compile:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    let run = Command::new(&exe_path)
        .args(args)
        .output()
        .expect("run C harness");
    assert!(
        run.status.success(),
        "C harness `{name}` failed (status={:?}):\nstdout: {}\nstderr: {}",
        run.status.code(),
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    String::from_utf8_lossy(&run.stdout).into_owned()
}

// ============================================================================
// CRITICAL-1: 6-Arg SysV6 Compilation & Live Native Parity (rising_tide_promotion_gate)
// ============================================================================

#[test]
fn critical1_rising_tide_6arg_parity_and_store_world_emit_fail_closed() {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let src = fs::read_to_string(root.join("kernels/fleet/rising_tide_promotion_gate.nssa"))
        .expect("read rising_tide_promotion_gate.nssa");
    let prog = parse_store_world_ssa(&src, &reg).expect("parse rising_tide_promotion_gate");
    assert_eq!(prog.arity(), 6);

    // 1. `store_world_emit` (canonical 4-arg stack-slot emitter) MUST fail closed for arity > 4
    //    both via the parsed entry point (`E_STORE_WORLD_ARITY_EXCEEDED`) and source entry point.
    let empty_links = SwLinkInputTable::new();
    let parsed_emit_err = compile_parsed_store_world_with_link_inputs(&prog, None, &empty_links)
        .expect_err("compile_parsed_store_world_with_link_inputs must fail closed on 6-arg kernel");
    assert_eq!(parsed_emit_err.code, "E_STORE_WORLD_ARITY_EXCEEDED");
    assert!(
        compile_store_world_ssa_to_linked_elf(&src, None).is_err(),
        "compile_store_world_ssa_to_linked_elf must fail closed on 6-arg kernel"
    );

    // 2. `nssa_fast_codegen` (with TV witness) MUST compile 6-arg kernel cleanly & verify!
    let (fast_art, fast_tv) =
        compile_store_world_fast_with_tv(&prog).expect("compile 6-arg kernel via fast_codegen");
    fast_tv
        .verify_bound_to_text_bytes(&fast_art.text_bytes)
        .expect("TV bundle must bind to exact fast_codegen text_bytes");
    assert_eq!(fast_tv.cfg_regalloc.len(), 1);
    assert_eq!(
        fast_tv.cfg_regalloc[0].checker,
        FastTvCheckerKind::CfgRegAlloc
    );

    // Validate the emitted 6-arg CFG witness against the self-hosted `tv_cfg_regalloc.nssa` checker.
    let cfg_checker_src = fs::read_to_string(root.join("kernels/verify/tv_cfg_regalloc.nssa"))
        .expect("read tv_cfg_regalloc.nssa");
    let cfg_checker_prog =
        parse_store_world_ssa(&cfg_checker_src, &reg).expect("parse tv_cfg_regalloc");
    let mut tv_mem = BTreeMap::new();
    const W_BASE: u64 = 0x10_0000;
    const WORK_BASE: u64 = 0x20_0000;
    for (i, &b) in fast_tv.cfg_regalloc[0].bytes.iter().enumerate() {
        tv_mem.insert(W_BASE + i as u64, b);
    }
    for i in 0..4096u64 {
        tv_mem.insert(WORK_BASE + i, 0);
    }
    let tv_rc = eval_store_world_ssa(
        &cfg_checker_prog,
        [W_BASE, WORK_BASE, fast_tv.cfg_regalloc[0].witness_len, 0],
        &mut tv_mem,
    )
    .expect("eval tv_cfg_regalloc on 6-arg witness") as i64;
    assert_eq!(tv_rc, 0, "tv_cfg_regalloc must accept 6-arg witness");

    // 3. `store_world_superopt` MUST compile 6-arg kernel cleanly!
    let superopt_art =
        compile_store_world_superopt(&prog).expect("compile 6-arg kernel via superopt");

    // 4. Exhaustive decision matrix: check interpreter AND live x86-64 native execution!
    let cases: [([u64; 6], i64); 10] = [
        // Regression anchor: r8 = empty_non_claims = 1 MUST return -4 (NEVER zeroed to ALLOW 0!)
        ([0x3, 0x3, 0, 0, 1, 0], -4),
        // Law 1 beats break-glass override (r8 = 1, r9 = 1 -> -4)
        ([0x3, 0x3, 0, 0, 1, 1], -4),
        // Law 2 beats break-glass override (rdx = 1, r9 = 1 -> -2)
        ([0x3, 0x3, 1, 0, 0, 1], -2),
        // Law 3 hardware override permits missing provenance when r8=0, rdx=0, r9=1 -> 0
        ([0x3, 0x0, 0, 0, 0, 1], 0),
        // Non-boolean hardware_override (r9 = 2) fails closed with E_INVALID_FLAG (-6)
        ([0x3, 0x0, 0, 0, 0, 2], -6),
        // Law 4 stale receipt -> -3
        ([0x3, 0x3, 0, 1, 0, 0], -3),
        // Law 5 empty required mask -> -5
        ([0x0, 0x3, 0, 0, 0, 0], -5),
        // Law 6 missing required provenance -> -1
        ([0x7, 0x3, 0, 0, 0, 0], -1),
        // Law 6 full coverage -> 0
        ([0x3, 0x7, 0, 0, 0, 0], 0),
        // Non-boolean high-bit empty_non_claims fails closed with E_INVALID_FLAG (-6)
        ([0x1, 0x1, 0, 0, 0x8000_0000_0000_0000, 1], -6),
    ];

    for (args, expected) in cases {
        let mut mem = BTreeMap::new();
        let eval_got =
            eval_store_world_ssa_args(&prog, &args, &mut mem).expect("eval rising_tide") as i64;
        assert_eq!(eval_got, expected, "eval mismatch for args={args:?}");
    }

    let dir = work_dir("critical1");
    let fast_bin = dir.join("rising_tide_fast.bin");
    let superopt_bin = dir.join("rising_tide_superopt.bin");
    fs::write(&fast_bin, &fast_art.text_bytes).expect("write fast bin");
    fs::write(&superopt_bin, &superopt_art.text_bytes).expect("write superopt bin");

    let mut c_cases = String::new();
    for (args, expected) in cases {
        c_cases.push_str(&format!(
            "    {{ {{ {:#x}ULL, {:#x}ULL, {:#x}ULL, {:#x}ULL, {:#x}ULL, {:#x}ULL }}, {}LL }},\n",
            args[0], args[1], args[2], args[3], args[4], args[5], expected
        ));
    }

    let c_src = format!(
        r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

typedef int64_t (*fn6_t)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

static void *load_rx(const char *path, size_t *out_len) {{
    FILE *f = fopen(path, "rb");
    if (!f) {{ perror(path); exit(2); }}
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    rewind(f);
    size_t pages = (((size_t)sz + 4095) / 4096) * 4096;
    void *p = mmap(NULL, pages, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) {{ perror("mmap"); exit(2); }}
    if (fread(p, 1, (size_t)sz, f) != (size_t)sz) {{ perror("fread"); exit(2); }}
    fclose(f);
    if (mprotect(p, pages, PROT_READ | PROT_EXEC) != 0) {{ perror("mprotect"); exit(2); }}
    *out_len = pages;
    return p;
}}

int main(int argc, char **argv) {{
    if (argc != 3) return 2;
    size_t len1 = 0, len2 = 0;
    fn6_t f_fast = (fn6_t)load_rx(argv[1], &len1);
    fn6_t f_super = (fn6_t)load_rx(argv[2], &len2);
    struct {{ uint64_t a[6]; int64_t exp; }} cases[] = {{
{c_cases}
    }};
    size_t n = sizeof(cases) / sizeof(cases[0]);
    for (size_t i = 0; i < n; i++) {{
        int64_t r1 = f_fast(cases[i].a[0], cases[i].a[1], cases[i].a[2], cases[i].a[3], cases[i].a[4], cases[i].a[5]);
        int64_t r2 = f_super(cases[i].a[0], cases[i].a[1], cases[i].a[2], cases[i].a[3], cases[i].a[4], cases[i].a[5]);
        if (r1 != cases[i].exp || r2 != cases[i].exp) {{
            fprintf(stderr, "MISMATCH case %zu: exp=%" PRId64 " fast=%" PRId64 " superopt=%" PRId64 "\n",
                    i, cases[i].exp, r1, r2);
            return 1;
        }}
    }}
    munmap((void *)f_fast, len1);
    munmap((void *)f_super, len2);
    printf("OK %zu\n", n);
    return 0;
}}
"#
    );

    let out = compile_and_run_c(
        &dir,
        "test_rising_tide",
        &c_src,
        &[fast_bin.to_str().unwrap(), superopt_bin.to_str().unwrap()],
    );
    assert!(out.contains("OK 10"), "unexpected harness output: {out}");
    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// CRITICAL-2: BeladyCache Must NEVER Corrupt `[rsp+0]` Under Loop Spill Promotion
// ============================================================================

#[test]
fn critical2_belady_promoted_loop_slot_never_corrupts_rsp_zero() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    // Construct a kernel with 18 live slots (forcing >= 4 stack spills including [rsp+0]),
    // then a loop that touches only a subset of registers (triggering General Loop Spill
    // Promotion on a spilled slot) alongside other spilled slots (triggering BeladyCache
    // eviction inside the loop). Every one of the 18 live slots is folded into the return value
    // with distinct prime multipliers so ANY `[rsp+0]` corruption is detected immediately!
    let src = r#"
fn belady_rsp0_guard(%a0: i64, %a1: i64, %a2: i64, %n: i64) -> i64 {
  %k1 = const 101
  %k2 = const 211
  %k3 = const 307
  %k4 = const 401
  %k5 = const 503
  %k6 = const 601
  %k7 = const 701
  %k8 = const 809
  %k9 = const 907
  %k10 = const 1009
  %k11 = const 1103
  %k12 = const 1201
  %k13 = const 1301
  %k14 = const 1409
  %k15 = const 1511
  %k16 = const 1601
  %k17 = const 1709
  %k18 = const 1801

  let mut %v0 = i64.xor %a0, %k1
  let mut %v1 = i64.add %a1, %k2
  let mut %v2 = i64.xor %a2, %k3
  let mut %v3 = i64.add %v0, %k4
  let mut %v4 = i64.xor %v1, %k5
  let mut %v5 = i64.add %v2, %k6
  let mut %v6 = i64.xor %v3, %k7
  let mut %v7 = i64.add %v4, %k8
  let mut %v8 = i64.xor %v5, %k9
  let mut %v9 = i64.add %v6, %k10
  let mut %v10 = i64.xor %v7, %k11
  let mut %v11 = i64.add %v8, %k12
  let mut %v12 = i64.xor %v9, %k13
  let mut %v13 = i64.add %v10, %k14
  let mut %v14 = i64.xor %v11, %k15
  let mut %v15 = i64.add %v12, %k16
  let mut %v16 = i64.xor %v13, %k17
  let mut %v17 = i64.add %v14, %k18

  // Loop touches spilled slots repeatedly while all v0..v17 remain live after the loop!
  for %i in 0..%n {
    %t0 = i64.add %v14, %v15
    %t1 = i64.xor %t0, %v16
    %t2 = i64.add %t1, %v17
    %t3 = i64.xor %t2, %v0
    %t4 = i64.add %t3, %v1
    %t5 = i64.xor %t4, %v2
    %t6 = i64.add %t5, %v3
    %t7 = i64.xor %t6, %v4
    %t8 = i64.add %t7, %v5
    %t9 = i64.xor %t8, %v6
    %t10 = i64.add %t9, %v7
    %t11 = i64.xor %t10, %v8
    %t12 = i64.add %t11, %v9
    %t13 = i64.xor %t12, %v10
    %t14 = i64.add %t13, %v11
    %t15 = i64.xor %t14, %v12
    %t16 = i64.add %t15, %v13
    %v14 = i64.add %v14, %t16
    %v15 = i64.xor %v15, %t0
    %v16 = i64.add %v16, %t1
    %v17 = i64.xor %v17, %t2
  }

  // Second loop uses only a small subset of slots so General Loop Spill Promotion promotes
  // spilled slots into free GPRs while still touching another spilled slot!
  for %j in 0..%n {
    %p1 = i64.add %v15, %v16
    %p2 = i64.xor %p1, %v17
    %p3 = i64.add %p2, %v0
    %p4 = i64.xor %p3, %v14
    %v15 = i64.add %v15, %p4
    %v17 = i64.xor %v17, %p1
  }

  // Combine ALL 18 live slots with distinct shifts/multipliers so any clobber changes output!
  %c3 = const 3
  %c5 = const 5
  %c7 = const 7
  %c11 = const 11
  %c13 = const 13
  %c17 = const 17
  %c19 = const 19
  %c23 = const 23
  %c29 = const 29
  %c31 = const 31
  %c37 = const 37
  %c41 = const 41
  %c43 = const 43
  %c47 = const 47
  %c53 = const 53
  %c59 = const 59
  %c61 = const 61
  %c67 = const 67

  let mut %acc = i64.mul %v0, %c3
  %m1 = i64.mul %v1, %c5
  %acc = i64.add %acc, %m1
  %m2 = i64.mul %v2, %c7
  %acc = i64.add %acc, %m2
  %m3 = i64.mul %v3, %c11
  %acc = i64.add %acc, %m3
  %m4 = i64.mul %v4, %c13
  %acc = i64.add %acc, %m4
  %m5 = i64.mul %v5, %c17
  %acc = i64.add %acc, %m5
  %m6 = i64.mul %v6, %c19
  %acc = i64.add %acc, %m6
  %m7 = i64.mul %v7, %c23
  %acc = i64.add %acc, %m7
  %m8 = i64.mul %v8, %c29
  %acc = i64.add %acc, %m8
  %m9 = i64.mul %v9, %c31
  %acc = i64.add %acc, %m9
  %m10 = i64.mul %v10, %c37
  %acc = i64.add %acc, %m10
  %m11 = i64.mul %v11, %c41
  %acc = i64.add %acc, %m11
  %m12 = i64.mul %v12, %c43
  %acc = i64.add %acc, %m12
  %m13 = i64.mul %v13, %c47
  %acc = i64.add %acc, %m13
  %m14 = i64.mul %v14, %c53
  %acc = i64.add %acc, %m14
  %m15 = i64.mul %v15, %c59
  %acc = i64.add %acc, %m15
  %m16 = i64.mul %v16, %c61
  %acc = i64.add %acc, %m16
  %m17 = i64.mul %v17, %c67
  %acc = i64.add %acc, %m17
  ret %acc
}
"#;

    let prog = parse_store_world_ssa(src, &reg).expect("parse belady_rsp0_guard");
    let art = compile_store_world_fast(&prog).expect("compile belady_rsp0_guard");
    assert!(
        art.stats.spilled_slots >= 4,
        "expected >= 4 spilled slots to exercise BeladyCache + loop promotion, got {}",
        art.stats.spilled_slots
    );

    let vectors: [[u64; 4]; 5] = [
        [1, 2, 3, 0],
        [1, 2, 3, 1],
        [0x1234_5678, 0x9abc_def0, 0xdead_beef, 7],
        [0xffff_ffff_ffff_fffe, 42, 999_999, 25],
        [0x0102_0304_0506_0708, 0x8070_6050_4030_2010, 77, 100],
    ];
    let mut expected = Vec::new();
    for v in vectors {
        let mut mem = BTreeMap::new();
        expected.push(eval_store_world_ssa(&prog, v, &mut mem).expect("eval belady_rsp0_guard"));
    }

    let dir = work_dir("critical2");
    let bin = dir.join("belady_rsp0_guard.bin");
    fs::write(&bin, &art.text_bytes).expect("write bin");

    let mut c_cases = String::new();
    for (v, exp) in vectors.iter().zip(expected.iter()) {
        c_cases.push_str(&format!(
            "    {{ {:#x}ULL, {:#x}ULL, {:#x}ULL, {:#x}ULL, {:#x}ULL }},\n",
            v[0], v[1], v[2], v[3], exp
        ));
    }
    let c_src = format!(
        r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>

typedef uint64_t (*fn4_t)(uint64_t, uint64_t, uint64_t, uint64_t);

int main(int argc, char **argv) {{
    if (argc != 2) return 2;
    FILE *f = fopen(argv[1], "rb");
    if (!f) {{ perror("fopen"); return 2; }}
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    rewind(f);
    size_t pages = (((size_t)sz + 4095) / 4096) * 4096;
    void *p = mmap(NULL, pages, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (fread(p, 1, (size_t)sz, f) != (size_t)sz) return 2;
    fclose(f);
    if (mprotect(p, pages, PROT_READ | PROT_EXEC) != 0) return 2;
    fn4_t fn = (fn4_t)p;

    struct {{ uint64_t a0, a1, a2, a3, exp; }} cases[] = {{
{c_cases}
    }};
    for (size_t i = 0; i < sizeof(cases)/sizeof(cases[0]); i++) {{
        uint64_t got = fn(cases[i].a0, cases[i].a1, cases[i].a2, cases[i].a3);
        if (got != cases[i].exp) {{
            fprintf(stderr, "MISMATCH %zu: got=0x%" PRIx64 " exp=0x%" PRIx64 "\n", i, got, cases[i].exp);
            return 1;
        }}
    }}
    munmap(p, pages);
    printf("OK\n");
    return 0;
}}
"#
    );

    let out = compile_and_run_c(&dir, "test_belady", &c_src, &[bin.to_str().unwrap()]);
    assert!(out.contains("OK"));
    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// CRITICAL-3: TV Witness Bound to text_bytes, Zero rbp Lie, >32 Spill Fail-Closed
// ============================================================================

#[test]
fn critical3_tv_witness_text_binding_no_rbp_and_over32_spill_fail_closed() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    // 1. Spilled kernel (18 live values -> fits in 32 slots): must compile with TV,
    //    bind to `text_bytes`, reject single-byte flip, and NEVER allocate `rbp` in TV mode!
    let mut src18 =
        String::from("fn tv_18_live(%a0: i64, %a1: i64, %a2: i64, %a3: i64) -> i64 {\n");
    for i in 0..18 {
        src18.push_str(&format!("  %k{i} = const {}\n", (i + 1) * 131));
        src18.push_str(&format!("  %v{i} = i64.xor %a{}, %k{i}\n", i % 4));
    }
    src18.push_str("  let mut %acc = copy %v0\n");
    for i in 1..18 {
        src18.push_str(&format!("  %acc = i64.add %acc, %v{i}\n"));
    }
    src18.push_str("  ret %acc\n}\n");

    let prog18 = parse_store_world_ssa(&src18, &reg).expect("parse tv_18_live");
    let (art18, tv18) =
        compile_store_world_fast_with_tv(&prog18).expect("compile tv_18_live with TV");
    assert!(
        !art18.saved_callee_regs.iter().any(|r| r == "rbp"),
        "TV mode must not allocate unmodeled rbp register, got {:?}",
        art18.saved_callee_regs
    );
    tv18.verify_bound_to_text_bytes(&art18.text_bytes)
        .expect("witness bundle must match exact text_bytes");
    assert_eq!(tv18.text_bytes_len, art18.text_bytes.len());
    assert_eq!(tv18.text_bytes_blake3, art18.raw_text_blake3);
    assert_eq!(tv18.pcc_text_blake3, art18.text_blake3);

    // Flipping a single byte in text_bytes MUST fail closed!
    let mut tampered_text = art18.text_bytes.clone();
    tampered_text[0] ^= 0x01;
    let err_flip = tv18
        .verify_bound_to_text_bytes(&tampered_text)
        .expect_err("tampered text_bytes must fail closed");
    assert_eq!(err_flip.code, "E_FAST_TV_TEXT_BINDING_MISMATCH");

    let err_empty = tv18
        .verify_bound_to_text_bytes(&[])
        .expect_err("empty text_bytes must fail closed");
    assert_eq!(err_empty.code, "E_FAST_TV_EMPTY_TEXT");

    // 2. Massive clique (48 simultaneously live slots -> 35+ spills + 5 callee-saved > 32 slots):
    //    MUST fail closed with `E_FAST_TV_SPILL_BUDGET_EXCEEDED` instead of aliasing onto r11!
    let mut src48 =
        String::from("fn tv_48_live(%a0: i64, %a1: i64, %a2: i64, %a3: i64) -> i64 {\n");
    for i in 0..48 {
        src48.push_str(&format!("  %k{i} = const {}\n", (i + 1) * 97));
        src48.push_str(&format!("  %v{i} = i64.xor %a{}, %k{i}\n", i % 4));
    }
    src48.push_str("  let mut %acc = copy %v0\n");
    for i in 1..48 {
        src48.push_str(&format!("  %acc = i64.add %acc, %v{i}\n"));
    }
    src48.push_str("  ret %acc\n}\n");

    let prog48 = parse_store_world_ssa(&src48, &reg).expect("parse tv_48_live");
    let err_spill = compile_store_world_fast_with_tv(&prog48)
        .expect_err("> 32 stack spill slots in TV mode must fail closed instead of aliasing r11");
    assert_eq!(err_spill.code, "E_FAST_TV_SPILL_BUDGET_EXCEEDED");
}

// ============================================================================
// HIGH-1: AVX2 ByteScan OOB Read Elimination (len=33, disp=16 + Unbounded Sentinel)
// ============================================================================

#[test]
fn high1_bytescan_oob_disp16_and_unbounded_sentinel_prot_none_guard() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    // Case A: Scan reading `buf[i + 16]` with `@pre readable_slice 1 3 65536` and `len = 33`.
    // Previously `avail = len - p = 33 -> k_guard = 1` emitted a 32-byte `vmovdqu` at `[buf + 16 .. buf + 48]`,
    // reading 15 bytes past the end of the 33-byte buffer into the `PROT_NONE` guard page!
    let src_disp16 = r#"
@pre readable_const 0 16
@pre readable_slice 1 3 65536
fn scan_disp16(buf.u8 %ctx, buf.u8 %io, %unused: i64, %len: i64) -> i64 {
  %c0 = const 0
  %c16 = const 16
  %needle = buf.load.u8 %ctx, %c0
  let mut %found = -1
  %has_room = i64.uge %len, %c16
  if %has_room {
    %lim = i64.sub %len, %c16
    for %i in 0..%lim {
      %off = i64.add %i, %c16
      %b = buf.load.u8 %io, %off
      %eq = i64.eq %b, %needle
      if %eq {
        %found = copy %i
      } else {
      }
      break_if %eq
    }
  } else {
  }
  ret %found
}
"#;

    // Case B: Unbounded sentinel-terminated loop (NO `@pre readable_slice`, NO in-loop bounds guard).
    // Caller passes a 5-byte buffer `b"abcd\0"` right before a `PROT_NONE` guard page with `max_iters = 10000`.
    // Compiler MUST refuse speculative AVX2 32B/64B vector over-reads and stay scalar!
    let src_sentinel = r#"
fn scan_sentinel(buf.u8 %buf, %max_iters: i64, %needle: i64, %unused: i64) -> i64 {
  let mut %found = -1
  for %i in 0..%max_iters {
    %b = buf.load.u8 %buf, %i
    %eq = i64.eq %b, %needle
    if %eq {
      %found = copy %i
    } else {
    }
    break_if %eq
  }
  ret %found
}
"#;

    let art_disp16 = compile_store_world_ssa_fast(src_disp16, &reg).expect("compile scan_disp16");
    assert!(
        art_disp16.stats.autovec_loops_vectorized >= 1,
        "scan_disp16 with @pre readable_slice should vectorize safely with max_disp guard"
    );

    let art_sentinel =
        compile_store_world_ssa_fast(src_sentinel, &reg).expect("compile scan_sentinel");
    assert_eq!(
        art_sentinel.stats.autovec_loops_vectorized, 0,
        "unbounded sentinel loop without bounds_guard or @pre readable_slice MUST NOT speculatively vectorize"
    );

    let dir = work_dir("high1");
    let bin_disp16 = dir.join("scan_disp16.bin");
    let bin_sentinel = dir.join("scan_sentinel.bin");
    fs::write(&bin_disp16, &art_disp16.text_bytes).expect("write disp16 bin");
    fs::write(&bin_sentinel, &art_sentinel.text_bytes).expect("write sentinel bin");

    // Live PROT_NONE guard-page harness:
    // Both buffers are right-aligned against a `PROT_NONE` guard page so ANY 1-byte OOB read
    // immediately triggers SIGSEGV!
    let c_src = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

typedef int64_t (*fn4_t)(uint64_t, uint64_t, uint64_t, uint64_t);

static void *load_rx(const char *path, size_t *out_pages) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    rewind(f);
    size_t pages = (((size_t)sz + 4095) / 4096) * 4096;
    void *p = mmap(NULL, pages, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) { perror("mmap"); exit(2); }
    if (fread(p, 1, (size_t)sz, f) != (size_t)sz) { perror("fread"); exit(2); }
    fclose(f);
    if (mprotect(p, pages, PROT_READ | PROT_EXEC) != 0) { perror("mprotect"); exit(2); }
    *out_pages = pages;
    return p;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    size_t p1 = 0, p2 = 0;
    fn4_t f_disp16 = (fn4_t)load_rx(argv[1], &p1);
    fn4_t f_sentinel = (fn4_t)load_rx(argv[2], &p2);

    // Allocate 2 pages: page 0 is RW, page 1 is PROT_NONE guard page!
    uint8_t *region = mmap(NULL, 8192, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (region == MAP_FAILED) { perror("mmap region"); return 2; }
    if (mprotect(region + 4096, 4096, PROT_NONE) != 0) { perror("mprotect guard"); return 2; }

    uint8_t ctx[16];
    memset(ctx, 0, sizeof(ctx));
    ctx[0] = 'Z';

    // Case A: sweep len = 16..=96 right-aligned against PROT_NONE guard page (including len=33, 47, 48, 49!)
    for (size_t len = 16; len <= 96; len++) {
        uint8_t *buf = region + 4096 - len;
        memset(buf, 'a', len);
        int64_t r_none = f_disp16((uint64_t)(uintptr_t)ctx, (uint64_t)(uintptr_t)buf, 0, (uint64_t)len);
        if (r_none != -1) {
            fprintf(stderr, "disp16 nomatch mismatch len=%zu got=%" PRId64 "\n", len, r_none);
            return 1;
        }
        if (len > 16) {
            buf[len - 1] = 'Z';
            int64_t r_last = f_disp16((uint64_t)(uintptr_t)ctx, (uint64_t)(uintptr_t)buf, 0, (uint64_t)len);
            int64_t exp = (int64_t)(len - 1 - 16);
            if (r_last != exp) {
                fprintf(stderr, "disp16 match mismatch len=%zu got=%" PRId64 " exp=%" PRId64 "\n", len, r_last, exp);
                return 1;
            }
        }
    }

    // Case B: 5-byte sentinel buffer "abcd\0" right-aligned against PROT_NONE guard page with max_iters=10000!
    uint8_t *sbuf = region + 4096 - 5;
    sbuf[0] = 'a'; sbuf[1] = 'b'; sbuf[2] = 'c'; sbuf[3] = 'd'; sbuf[4] = 0;
    int64_t r_sent = f_sentinel((uint64_t)(uintptr_t)sbuf, 10000ULL, 0ULL, 0ULL);
    if (r_sent != 4) {
        fprintf(stderr, "sentinel mismatch got=%" PRId64 " exp=4\n", r_sent);
        return 1;
    }

    munmap(region, 8192);
    munmap((void *)f_disp16, p1);
    munmap((void *)f_sentinel, p2);
    printf("PROT_NONE_OK\n");
    return 0;
}
"#;

    let out = compile_and_run_c(
        &dir,
        "test_high1_prot_none",
        c_src,
        &[bin_disp16.to_str().unwrap(), bin_sentinel.to_str().unwrap()],
    );
    assert!(out.contains("PROT_NONE_OK"));
    let _ = fs::remove_dir_all(&dir);
}
