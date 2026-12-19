#![forbid(unsafe_code)]
//! Live AMD Zen 5 `PROT_NONE` + Poisoned-Stack Auto-Vectorization Parity,
//! Benchmark, and Self-Hosted Translation-Validation Harness for
//! [`noble_lower::nssa_fast_codegen`].
//!
//! Covers:
//! 1. Self-hosted TV checker verification: compiles `kernels/verify/tv_cfg_regalloc.nssa`
//!    and `kernels/verify/tv_peephole_equiv.nssa` via `compile_store_world_ssa_fast`, feeds
//!    every witness emitted by `compile_store_world_ssa_fast_with_tv` across the 4 production
//!    kernels (`adler32_swar`, `blake3_compress`, `levenshtein`, `literal_find`) plus synthetic
//!    loops, and asserts 100% `rc == 0` natively (guarded `PROT_NONE` + read-only witness +
//!    poisoned stack + ABI canary) AND via `eval_store_world_ssa`.
//! 2. Adversarial tampered witnesses (forged reg-map, clobbered callee-saved register on
//!    `ends_in_ret` witnesses, invalid peephole rewrites mutating `a0.d`, `a0.imm`, `rorx` imm,
//!    etc.): asserts 100% fail-closed `rc < 0` natively AND via `eval_store_world_ssa`, and
//!    reports pos/neg totals + native checking latency (ns/witness).
//! 3. Synthetic `.nssa` loops (pure byte-scan if/break and direct `break_if`, byte-pair scan,
//!    byte-sum reduction, plus alpha-renamed variants with zero kernel names) verifying
//!    alpha-invariance and auto-vectorization stats.
//! 4. `>= 6,000` live guarded AMD Zen 5 hardware calls comparing `PRODUCTION` (autovec)
//!    against `eval_store_world_ssa`, `compile_store_world_ssa_regalloc`, and `SCALAR` across
//!    `literal_find` + all synthetic loops (including `len` `0..=300`, haystacks ending
//!    flush against a `PROT_NONE` guard page, needle at end, no match): `0` mismatches,
//!    `0` SIGSEGVs, `0` callee-saved/RSP clobbers.
//! 5. 64 KiB haystack throughput benchmark (`SCALAR` vs `PRODUCTION`, pinned with
//!    `taskset -c 2` when available), reporting GB/s and speedup.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::nssa_fast_codegen::{
    compile_store_world_fast_opts, compile_store_world_ssa_fast,
    compile_store_world_ssa_fast_with_tv, encode_autovec_tv_batch,
    verify_autovec_tv_witness_eval, AutoVecTvWitness, FastCodegenOptions, FastTvCheckerKind,
    FastTvWitness, FAST_TV_WITNESS_BYTES, TV_AUTOVEC_HEADER_BYTES, TV_AUTOVEC_HOST_ISA_AVX2,
    TV_AUTOVEC_RECORD_BYTES,
};
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_lower::wasm_emit::{lower_store_world_to_wasm, WasmEmitOptions};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn work_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "noble_autovec_tv_{}_{}",
        tag,
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp workdir");
    dir
}

fn find_c_compiler() -> String {
    for env_key in ["NOBLE_CLANG", "CC"] {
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

fn taskset_available() -> bool {
    Command::new("taskset")
        .args(["-c", "2", "true"])
        .output()
        .is_ok_and(|o| o.status.success())
}

fn find_bun_binary() -> Option<String> {
    for env_key in ["NOBLE_BUN_BIN", "BUN_BIN"] {
        if let Ok(val) = std::env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty()
                && (Path::new(trimmed).is_file()
                    || Command::new(trimmed)
                        .arg("--version")
                        .output()
                        .is_ok_and(|o| o.status.success()))
            {
                return Some(trimmed.to_string());
            }
        }
    }
    if Command::new("bun")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        return Some("bun".to_string());
    }
    None
}

fn hex_encode_bytes(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

/// Build targeted tampered variants of a valid `tv_autovec_equiv` witness covering every
/// failure class (truncated, bad magic/version, bad stride, bad lane width, bad op/monoid,
/// loop-carried dep, bad pre-break, missing tail, buffer aliasing/store, missing AVX2 ISA).
fn tamper_autovec_witness(w: &FastTvWitness) -> Vec<(&'static str, Vec<u8>, u64, i64)> {
    let buf = &w.bytes;
    let wlen = w.witness_len;
    let rb = TV_AUTOVEC_HEADER_BYTES;
    let kind = get_u64(buf, rb);
    let in_buf = get_u64(buf, rb + 80);
    let meta = get_u64(buf, rb + 96);
    let mut out = Vec::new();

    // 1. Truncated witness (`wlen - 1` < header + num_records * 128) -> -1
    out.push(("autovec_truncated_len", buf.clone(), wlen.saturating_sub(1), -1));

    // 2. Bad magic -> -2
    {
        let mut m = buf.clone();
        put_u64(&mut m, 0, 0xDEAD_BEEF_CAFE_BABE);
        out.push(("autovec_bad_magic", m, wlen, -2));
    }

    // 3. Bad version -> -2
    {
        let mut m = buf.clone();
        put_u64(&mut m, 8, 2);
        out.push(("autovec_bad_version", m, wlen, -2));
    }

    // 4. Bad stride (`stride = 2 != 1`) -> -3
    {
        let mut m = buf.clone();
        put_u64(&mut m, rb + 8, 2);
        out.push(("autovec_bad_stride", m, wlen, -3));
    }

    // 5. Bad lane width (`16` is illegal for both scan=32 and reduce=4|8) -> -4
    {
        let mut m = buf.clone();
        put_u64(&mut m, rb + 16, 16);
        out.push(("autovec_bad_lane_width", m, wlen, -4));
    }

    // 6. Bad opcode / monoid -> -5
    {
        let mut m = buf.clone();
        if kind == 2 {
            // Non-associative reduction (`monoid_assoc_flag = 0`)
            put_u64(&mut m, rb + 48, 0);
            out.push(("autovec_bad_monoid_nonassoc", m, wlen, -5));

            // Wrong monoid identity (`1` instead of `0` for ADD)
            let mut m2 = buf.clone();
            put_u64(&mut m2, rb + 40, 1);
            out.push(("autovec_bad_monoid_identity", m2, wlen, -5));
        } else {
            // Illegal opcode `99`
            put_u64(&mut m, rb + 24, 99);
            out.push(("autovec_bad_opcode", m, wlen, -5));
        }
    }

    // 7. Loop-carried dependency violation (`loop_carried_dep_flags = 1`) -> -6
    {
        let mut m = buf.clone();
        put_u64(&mut m, rb + 56, 1);
        out.push(("autovec_loop_carried_dep", m, wlen, -6));
    }

    // 8. Bad pre-break / unsafe control-flow flag (`unsafe_cf_flags = 1`) -> -7
    {
        let mut m = buf.clone();
        put_u64(&mut m, rb + 64, 1);
        out.push(("autovec_bad_pre_break_flag", m, wlen, -7));
    }

    // 9. Missing scalar tail (`has_scalar_tail = 0` in meta byte 2) -> -8
    {
        let mut m = buf.clone();
        let bad_meta = meta & !(0xFFu64 << 16);
        put_u64(&mut m, rb + 96, bad_meta);
        out.push(("autovec_missing_scalar_tail", m, wlen, -8));
    }

    // 10. Tail bound mismatch (`tail_bound != lane_width`) -> -8
    {
        let mut m = buf.clone();
        put_u64(&mut m, rb + 72, 16);
        out.push(("autovec_bad_tail_bound", m, wlen, -8));
    }

    // 11. Input/output buffer aliasing (`out_buf_id == in_buf_id`) -> -9
    {
        let mut m = buf.clone();
        put_u64(&mut m, rb + 88, in_buf);
        out.push(("autovec_buf_aliasing", m, wlen, -9));
    }

    // 12. Missing AVX2 host ISA feature (`host_isa = 0x3`) -> -10
    {
        let mut m = buf.clone();
        put_u64(&mut m, 24, 0x3);
        out.push(("autovec_missing_avx2_isa", m, wlen, -10));
    }

    out
}

// ============================================================================
// Synthetic `.nssa` Loops (Zero Kernel Names + Alpha-Renamed Variants)
// ============================================================================

/// (a1) Pure byte-scan: `if eq { found = copy i } else {}; hit = i64.ge found, 0; break_if hit`
/// ABI: (ctx: needle at [0], io: haystack[0..len), unused: i64, len: i64) -> first index or -1
const SYNTH_BYTE_SCAN_IF_BREAK: &str = r#"
@pre readable_const 0 16
@pre readable_slice 1 3 65536
fn synth_scan_if_break(buf.u8 %ctx, buf.u8 %io, %unused: i64, %n: i64) -> i64 {
  %c0 = const 0
  %needle = buf.load.u8 %ctx, %c0
  let mut %found = -1
  for %i in 0..%n {
    %b = buf.load.u8 %io, %i
    %eq = i64.eq %b, %needle
    if %eq {
      %found = copy %i
    } else {
    }
    %hit = i64.ge %found, %c0
    break_if %hit
  }
  ret %found
}
"#;

/// Alpha-renamed variant of `SYNTH_BYTE_SCAN_IF_BREAK` (must produce identical `.text`).
const SYNTH_BYTE_SCAN_IF_BREAK_ALPHA: &str = r#"
@pre readable_const 0 16
@pre readable_slice 1 3 65536
fn qzx_alpha_scan_a1(buf.u8 %p_cfg, buf.u8 %p_buf, %arg_z: i64, %count: i64) -> i64 {
  %zero = const 0
  %target = buf.load.u8 %p_cfg, %zero
  let mut %pos = -1
  for %idx in 0..%count {
    %ch = buf.load.u8 %p_buf, %idx
    %is_eq = i64.eq %ch, %target
    if %is_eq {
      %pos = copy %idx
    } else {
    }
    %done = i64.ge %pos, %zero
    break_if %done
  }
  ret %pos
}
"#;

/// (a2) Pure byte-scan: direct `break_if %eq` style.
/// ABI: (ctx: unused, io: haystack[0..len), needle_raw: i64 (low byte), len: i64) -> index or -1
const SYNTH_BYTE_SCAN_DIRECT: &str = r#"
@pre readable_const 0 16
@pre readable_slice 1 3 65536
fn synth_scan_direct_break(buf.u8 %ctx, buf.u8 %io, %needle_raw: i64, %n: i64) -> i64 {
  %mask = const 255
  %needle = i64.and %needle_raw, %mask
  let mut %found = -1
  for %i in 0..%n {
    %b = buf.load.u8 %io, %i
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

/// Alpha-renamed variant of `SYNTH_BYTE_SCAN_DIRECT`.
const SYNTH_BYTE_SCAN_DIRECT_ALPHA: &str = r#"
@pre readable_const 0 16
@pre readable_slice 1 3 65536
fn qzx_alpha_scan_a2(buf.u8 %meta_ptr, buf.u8 %hay_ptr, %want_raw: i64, %lim: i64) -> i64 {
  %m8 = const 255
  %want = i64.and %want_raw, %m8
  let mut %ans = -1
  for %k in 0..%lim {
    %v = buf.load.u8 %hay_ptr, %k
    %m = i64.eq %v, %want
    if %m {
      %ans = copy %k
    } else {
    }
    break_if %m
  }
  ret %ans
}
"#;

/// (b) Byte-pair scan: finds first index `i` in `0..n-1` where `io[i] == b0 && io[i+1] == b1`.
/// ABI: (ctx: [0]=b0, [1]=b1, io: haystack[0..len), unused: i64, len: i64) -> first index or -1
const SYNTH_BYTE_PAIR_SCAN: &str = r#"
@pre readable_const 0 16
@pre readable_slice 1 3 65536
fn synth_pair_scan(buf.u8 %ctx, buf.u8 %io, %unused: i64, %n: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %b0_need = buf.load.u8 %ctx, %c0
  %b1_need = buf.load.u8 %ctx, %c1
  let mut %found = -1
  %has_pair = i64.uge %n, %c1
  if %has_pair {
    %lim = i64.sub %n, %c1
    for %i in 0..%lim {
      %b0 = buf.load.u8 %io, %i
      %i1 = i64.add %i, %c1
      %b1 = buf.load.u8 %io, %i1
      %eq0 = i64.eq %b0, %b0_need
      %eq1 = i64.eq %b1, %b1_need
      %both = i64.and %eq0, %eq1
      if %both {
        %found = copy %i
      } else {
      }
      break_if %both
    }
  } else {
  }
  ret %found
}
"#;

/// Alpha-renamed variant of `SYNTH_BYTE_PAIR_SCAN`.
const SYNTH_BYTE_PAIR_SCAN_ALPHA: &str = r#"
@pre readable_const 0 16
@pre readable_slice 1 3 65536
fn qzx_alpha_pair_b1(buf.u8 %pat, buf.u8 %buf, %tag: i64, %sz: i64) -> i64 {
  %z0 = const 0
  %z1 = const 1
  %p0 = buf.load.u8 %pat, %z0
  %p1 = buf.load.u8 %pat, %z1
  let mut %res = -1
  %ok = i64.uge %sz, %z1
  if %ok {
    %end = i64.sub %sz, %z1
    for %j in 0..%end {
      %x0 = buf.load.u8 %buf, %j
      %j1 = i64.add %j, %z1
      %x1 = buf.load.u8 %buf, %j1
      %c_a = i64.eq %x0, %p0
      %c_b = i64.eq %x1, %p1
      %hit = i64.and %c_a, %c_b
      if %hit {
        %res = copy %j
      } else {
      }
      break_if %hit
    }
  } else {
  }
  ret %res
}
"#;

/// (c) Byte-sum reduction: `sum = i64.add sum, b`.
/// ABI: (ctx: unused, io: data[0..len), init: i64, len: i64) -> init + sum(io[0..len))
const SYNTH_BYTE_SUM: &str = r#"
@pre readable_const 0 16
@pre readable_slice 1 3 65536
fn synth_byte_sum(buf.u8 %ctx, buf.u8 %io, %init: i64, %n: i64) -> i64 {
  let mut %sum = copy %init
  for %i in 0..%n {
    %b = buf.load.u8 %io, %i
    %sum = i64.add %sum, %b
  }
  ret %sum
}
"#;

/// Alpha-renamed variant of `SYNTH_BYTE_SUM`.
const SYNTH_BYTE_SUM_ALPHA: &str = r#"
@pre readable_const 0 16
@pre readable_slice 1 3 65536
fn qzx_alpha_sum_c1(buf.u8 %cfg, buf.u8 %arr, %seed: i64, %len: i64) -> i64 {
  let mut %acc = copy %seed
  for %idx in 0..%len {
    %elem = buf.load.u8 %arr, %idx
    %acc = i64.add %acc, %elem
  }
  ret %acc
}
"#;

// ============================================================================
// System V Callee-Saved + RSP Canary + 4 KiB 0xA5A5A5A5DEADBEEF Poisoned Stack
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

// ============================================================================
// Wire-Format Helpers & Targeted Tamper Builders (for Parts 1 & 2)
// ============================================================================

const CALLEE_SAVED_IDS: [u16; 5] = [3, 10, 11, 12, 13];

fn get_u8(buf: &[u8], off: usize) -> u8 {
    buf[off]
}

fn get_u16(buf: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([buf[off], buf[off + 1]])
}

fn get_u32(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]])
}

fn get_u64(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        buf[off],
        buf[off + 1],
        buf[off + 2],
        buf[off + 3],
        buf[off + 4],
        buf[off + 5],
        buf[off + 6],
        buf[off + 7],
    ])
}

fn put_u8(buf: &mut [u8], off: usize, v: u8) {
    buf[off] = v;
}

fn put_u16(buf: &mut [u8], off: usize, v: u16) {
    buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
}

fn put_u64(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

/// Build targeted tampered variants of a valid `tv_cfg_regalloc` witness:
/// 1. Forged reg-map: change a target op's `src1` (or `dst`) register ID to a different valid reg.
/// 2. Clobbered callee-saved (when `ends_in_ret`): retarget a target op `dst` to a callee-saved
///    register ID in `{3, 10, 11, 12, 13}` that is not reloaded afterward.
fn tamper_cfg_witness(w: &FastTvWitness) -> Vec<(&'static str, Vec<u8>)> {
    let buf = &w.bytes;
    let num_tgt = get_u64(buf, 40) as usize;
    let counts = get_u64(buf, 56);
    let num_tgt_ops = ((counts >> 16) & 0xFFFF) as usize;
    let mut out = Vec::new();

    // Helper: collect all registers that appear with val_tag==1 (srcVar) in a target block's entry eqs
    // or as a dst of an op in that block.
    let find_non_src_reg = |t_blk: usize, avoid_a: u16, avoid_b: u16| -> u16 {
        let sp = 2112 + t_blk * 8;
        let eq_st = get_u32(buf, sp) as usize;
        let eq_ln = get_u32(buf, sp + 4) as usize;
        let mut has_src_var = [false; 14];
        for k in 0..eq_ln {
            let eb = 20_800 + (eq_st + k) * 16;
            let loc = get_u32(buf, eb) as usize;
            let tag = get_u32(buf, eb + 4);
            if loc < 14 && tag == 1 {
                has_src_var[loc] = true;
            }
        }
        let tb = 1088 + t_blk * 32;
        let ost = get_u32(buf, tb) as usize;
        let oln = get_u32(buf, tb + 4) as usize;
        for oi in 0..oln {
            let ob = 8512 + (ost + oi) * 24;
            let k = get_u16(buf, ob);
            let d = get_u16(buf, ob + 4) as usize;
            if matches!(k, 0 | 1 | 3 | 4 | 5) && d < 14 {
                has_src_var[d] = true;
            }
            if k == 5 {
                let d2 = get_u16(buf, ob + 8) as usize;
                if d2 < 14 {
                    has_src_var[d2] = true;
                }
            }
        }
        // Prefer a register in 0..14 that never held a srcVar in this block.
        for r in 0..14u16 {
            if r != avoid_a && r != avoid_b && !has_src_var[usize::from(r)] {
                return r;
            }
        }
        let cand = (avoid_a + 1) % 14;
        if cand != avoid_b {
            cand
        } else {
            (avoid_a + 2) % 14
        }
    };

    // 1. Forged reg-map: prefer mutating src1 of a binOp (kind==4), else src1 of movReg/spill,
    //    else dst of movImm/reload, else terminator lhs_reg.
    let mut forged_done = false;
    'outer_forged: for ti in 0..num_tgt {
        let tb = 1088 + ti * 32;
        let ost = get_u32(buf, tb) as usize;
        let oln = get_u32(buf, tb + 4) as usize;
        for oi in 0..oln {
            let ob = 8512 + (ost + oi) * 24;
            let opk = get_u16(buf, ob);
            if opk == 4 {
                let s1 = get_u16(buf, ob + 6);
                let s2 = get_u16(buf, ob + 8);
                let bad_reg = find_non_src_reg(ti, s1, s2);
                let mut mutated = buf.clone();
                put_u16(&mut mutated, ob + 6, bad_reg);
                out.push(("cfg_forged_regmap_binop_src1", mutated));
                forged_done = true;
                break 'outer_forged;
            }
        }
    }
    if !forged_done {
        'outer_fallback: for ti in 0..num_tgt {
            let tb = 1088 + ti * 32;
            let ost = get_u32(buf, tb) as usize;
            let oln = get_u32(buf, tb + 4) as usize;
            for oi in 0..oln {
                let ob = 8512 + (ost + oi) * 24;
                let opk = get_u16(buf, ob);
                if matches!(opk, 0 | 2 | 5) {
                    let s1 = get_u16(buf, ob + 6);
                    let bad_reg = find_non_src_reg(ti, s1, 14);
                    let mut mutated = buf.clone();
                    put_u16(&mut mutated, ob + 6, bad_reg);
                    out.push(("cfg_forged_regmap_src1", mutated));
                    forged_done = true;
                    break 'outer_fallback;
                } else if matches!(opk, 1 | 3) {
                    let d = get_u16(buf, ob + 4);
                    let bad_reg = find_non_src_reg(ti, d, 14);
                    let mut mutated = buf.clone();
                    put_u16(&mut mutated, ob + 4, bad_reg);
                    out.push(("cfg_forged_regmap_dst", mutated));
                    forged_done = true;
                    break 'outer_fallback;
                }
            }
        }
    }
    if !forged_done && num_tgt > 0 {
        // Witness has 0 target ops; forge an entry_eq loc_id on target block 0.
        let sp = 2112;
        let eq_st = get_u32(buf, sp) as usize;
        let eq_ln = get_u32(buf, sp + 4) as usize;
        if eq_ln > 0 {
            let eb = 20_800 + eq_st * 16;
            let orig_loc = get_u32(buf, eb);
            let mut mutated = buf.clone();
            let bad_loc = (orig_loc + 1) % 14;
            mutated[eb..eb + 4].copy_from_slice(&bad_loc.to_le_bytes());
            out.push(("cfg_forged_regmap_entry_eq", mutated));
        }
    }

    // 2. Clobbered callee-saved on `ends_in_ret`: retarget a tgt op dst to {3, 10, 11, 12, 13}.
    if w.ends_in_ret && num_tgt_ops > 0 {
        // Search blocks in reverse, preferring a `ret` block (`term_kind == 2`) with ops,
        // otherwise any block with a reg-writing op (`kind in {0, 1, 3, 4}`).
        let mut picked: Option<(usize, usize, u16)> = None;
        for pass in 0..2 {
            for ti in (0..num_tgt).rev() {
                let tb = 1088 + ti * 32;
                let ost = get_u32(buf, tb) as usize;
                let oln = get_u32(buf, tb + 4) as usize;
                let tk = get_u16(buf, tb + 8);
                if pass == 0 && tk != 2 {
                    continue;
                }
                for oi in (0..oln).rev() {
                    let idx = ost + oi;
                    let ob = 8512 + idx * 24;
                    let opk = get_u16(buf, ob);
                    if !matches!(opk, 0 | 1 | 3 | 4) {
                        continue;
                    }
                    // Choose a callee-saved reg not reloaded after `oi` in this block.
                    let mut reloaded_after = [false; 14];
                    for oj in (oi + 1)..oln {
                        let ob2 = 8512 + (ost + oj) * 24;
                        if get_u16(buf, ob2) == 3 {
                            let rd = get_u16(buf, ob2 + 4) as usize;
                            if rd < 14 {
                                reloaded_after[rd] = true;
                            }
                        }
                    }
                    let orig_dst = get_u16(buf, ob + 4);
                    if let Some(&cs) = CALLEE_SAVED_IDS
                        .iter()
                        .rev()
                        .find(|&&r| r != orig_dst && !reloaded_after[usize::from(r)])
                    {
                        picked = Some((ob, ti, cs));
                        break;
                    }
                }
                if picked.is_some() {
                    break;
                }
            }
            if picked.is_some() {
                break;
            }
        }
        if let Some((ob, _ti, cs)) = picked {
            let mut mutated = buf.clone();
            put_u16(&mut mutated, ob + 4, cs);
            out.push(("cfg_clobbered_callee_saved", mutated));
        }
    }

    out
}

/// Build targeted tampered variants of a valid `tv_peephole_equiv` witness:
/// - Change `a0.d` (destination reg at `32 + r*120 + 96 + 3`)
/// - Change `a0.imm` on `lea` / `ror` / `rorx` (at `32 + r*120 + 96 + 8`)
/// - Change `rorx` imm specifically whenever a rotate rule (kind 3) is present
/// - Change `b0.imm` / `a0.src1` / `live_out_regs` for rules without `a0.imm`
fn tamper_peep_witness(w: &FastTvWitness) -> Vec<(&'static str, Vec<u8>)> {
    let buf = &w.bytes;
    let num_rules = get_u64(buf, 8) as usize;
    let mut out = Vec::new();
    let mut did_a0_d = false;
    let mut did_a0_imm = false;
    let mut did_rorx_imm = false;
    let mut did_other = false;

    for r in 0..num_rules {
        let rb = 32 + r * 120;
        let rkind = get_u16(buf, rb);
        let subf = get_u16(buf, rb + 2);
        let alen = get_u8(buf, rb + 8);
        let a0_off = rb + 96;
        let a0_op = get_u16(buf, a0_off);
        let a0_d = get_u8(buf, a0_off + 3);
        let a0_imm = get_u64(buf, a0_off + 8);

        if alen == 1 && !did_a0_d {
            let mut mutated = buf.clone();
            let bad_d = (a0_d + 1) % 16;
            put_u8(&mut mutated, a0_off + 3, bad_d);
            out.push(("peep_bad_a0_dst", mutated));
            did_a0_d = true;
        }
        if rkind == 3 && alen == 1 && !did_rorx_imm {
            let mut mutated = buf.clone();
            let bad_imm = if a0_imm == 1 { 2 } else { a0_imm.wrapping_sub(1) };
            put_u64(&mut mutated, a0_off + 8, bad_imm);
            let label = if a0_op == 13 {
                "peep_bad_rorx_imm"
            } else {
                "peep_bad_ror_imm"
            };
            out.push((label, mutated));
            did_rorx_imm = true;
        }
        if rkind == 2 && alen == 1 && !did_a0_imm {
            let mut mutated = buf.clone();
            put_u64(&mut mutated, a0_off + 8, a0_imm.wrapping_add(1));
            out.push(("peep_bad_lea_a0_imm", mutated));
            did_a0_imm = true;
        }
        if !did_other {
            match rkind {
                1 => {
                    // mov0 -> xor: tamper b0.imm from 0 to 1
                    let mut mutated = buf.clone();
                    put_u64(&mut mutated, rb + 16 + 8, 1);
                    out.push(("peep_bad_mov0_imm", mutated));
                    did_other = true;
                }
                4 => {
                    // andn: tamper a0.src1
                    let mut mutated = buf.clone();
                    let s1 = get_u8(buf, a0_off + 4);
                    put_u8(&mut mutated, a0_off + 4, (s1 + 1) % 16);
                    out.push(("peep_bad_andn_src1", mutated));
                    did_other = true;
                }
                5 => {
                    let mut mutated = buf.clone();
                    if subf == 0 {
                        let d = get_u8(buf, rb + 16 + 3);
                        put_u8(&mut mutated, rb + 16 + 4, (d + 1) % 16);
                        out.push(("peep_bad_deadmov_self", mutated));
                    } else if subf == 1 {
                        put_u16(&mut mutated, rb + 4, 0xFFFF);
                        out.push(("peep_bad_deadmov_liveout", mutated));
                    } else {
                        let bad_d = (a0_d + 1) % 16;
                        put_u8(&mut mutated, a0_off + 3, bad_d);
                        out.push(("peep_bad_deadmov_overwritten_dst", mutated));
                    }
                    did_other = true;
                }
                _ => {}
            }
        }
    }

    out
}

// ============================================================================
// C Harness 1: Live Zen 5 TV Checker Verification & Latency Benchmark
// ============================================================================

const TV_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

extern int64_t call_abi_checked(
    void *fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *clobber_mask
);

typedef int64_t (*checker_fn_t)(uint64_t, uint64_t, uint64_t, uint64_t);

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

static void free_guarded(GuardedMem g) {
    munmap(g.base, g.data_size + 8192);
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

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

static double bench_witness_ns(
    checker_fn_t fn,
    const uint8_t *witness,
    uint64_t wlen,
    uint64_t reps,
    volatile int64_t *sink
) {
    GuardedMem wb = alloc_guarded_rw(32768);
    GuardedMem wk = alloc_guarded_rw(4096);
    memcpy(wb.data, witness, 32768);
    if (mprotect(wb.data, 32768, PROT_READ) != 0) { perror("mprotect ro"); exit(2); }

    for (uint64_t w = 0; w < 32; w++) {
        *sink ^= fn((uint64_t)(uintptr_t)wb.data, (uint64_t)(uintptr_t)wk.data, wlen, 0);
    }

    double samples[11];
    for (int s = 0; s < 11; s++) {
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < reps; i++) {
            *sink ^= fn((uint64_t)(uintptr_t)wb.data, (uint64_t)(uintptr_t)wk.data, wlen, 0);
        }
        uint64_t t1 = now_ns();
        samples[s] = (double)(t1 - t0) / (double)reps;
    }
    qsort(samples, 11, sizeof(double), cmp_double);
    free_guarded(wb);
    free_guarded(wk);
    return samples[5];
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: tv_harness cfg_checker.bin peep_checker.bin autovec_checker.bin tv_cases.bin\n");
        return 2;
    }
    GuardedMem chk[3];
    chk[0] = load_guarded_rx(argv[1]);
    chk[1] = load_guarded_rx(argv[2]);
    chk[2] = load_guarded_rx(argv[3]);

    FILE *cf = fopen(argv[4], "rb");
    if (!cf) { perror(argv[4]); return 2; }
    uint32_t num_cases = 0;
    if (fread(&num_cases, 4, 1, cf) != 1) { perror("read num_cases"); return 2; }

    GuardedMem wbuf = alloc_guarded_rw(32768);
    GuardedMem work = alloc_guarded_rw(4096);

    uint8_t *bench_w[3] = { NULL, NULL, NULL };
    uint64_t bench_wlen[3] = { 0, 0, 0 };
    uint64_t pos_ok[3] = { 0, 0, 0 };
    uint64_t neg_ok[3] = { 0, 0, 0 };
    uint64_t mismatches = 0;
    uint64_t clobbers = 0;

    for (uint32_t i = 0; i < num_cases; i++) {
        uint32_t cid = 0, is_pos = 0;
        uint64_t wlen = 0;
        int64_t eval_rc = 0;
        if (fread(&cid, 4, 1, cf) != 1 || fread(&is_pos, 4, 1, cf) != 1 ||
            fread(&wlen, 8, 1, cf) != 1 || fread(&eval_rc, 8, 1, cf) != 1) {
            perror("read case header");
            return 2;
        }
        if (cid >= 3) { fprintf(stderr, "bad cid %u\n", cid); return 2; }
        if (mprotect(wbuf.data, 32768, PROT_READ | PROT_WRITE) != 0) { perror("mprotect rw"); return 2; }
        if (fread(wbuf.data, 1, 32768, cf) != 32768) { perror("read witness"); return 2; }
        if (is_pos && bench_w[cid] == NULL) {
            bench_w[cid] = (uint8_t *)malloc(32768);
            if (!bench_w[cid]) { perror("malloc"); return 2; }
            memcpy(bench_w[cid], wbuf.data, 32768);
            bench_wlen[cid] = wlen;
        }
        if (mprotect(wbuf.data, 32768, PROT_READ) != 0) { perror("mprotect ro"); return 2; }
        memset(work.data, 0xA5, 4096);

        uint64_t clob = 0;
        int64_t rc = call_abi_checked(
            chk[cid].data,
            (uint64_t)(uintptr_t)wbuf.data,
            (uint64_t)(uintptr_t)work.data,
            wlen,
            0,
            &clob
        );
        if (clob != 0) clobbers++;
        int64_t expected_pos_rc = (cid == 2) ? 1 : 0;
        int ok = (rc == eval_rc) && (is_pos ? (rc == expected_pos_rc) : (rc != expected_pos_rc && rc < 0));
        if (!ok) {
            fprintf(stderr, "TV_MISMATCH idx=%u cid=%u is_pos=%u native_rc=%" PRId64 " eval_rc=%" PRId64 "\n",
                    i, cid, is_pos, rc, eval_rc);
            mismatches++;
        } else {
            if (is_pos) pos_ok[cid]++; else neg_ok[cid]++;
        }
    }
    fclose(cf);

    volatile int64_t sink = 0;
    double cfg_ns = 0.0, peep_ns = 0.0, avec_ns = 0.0;
    if (bench_w[0] != NULL) {
        cfg_ns = bench_witness_ns((checker_fn_t)(uintptr_t)chk[0].data, bench_w[0], bench_wlen[0], 5000, &sink);
        free(bench_w[0]);
    }
    if (bench_w[1] != NULL) {
        peep_ns = bench_witness_ns((checker_fn_t)(uintptr_t)chk[1].data, bench_w[1], bench_wlen[1], 5000, &sink);
        free(bench_w[1]);
    }
    if (bench_w[2] != NULL) {
        avec_ns = bench_witness_ns((checker_fn_t)(uintptr_t)chk[2].data, bench_w[2], bench_wlen[2], 5000, &sink);
        free(bench_w[2]);
    }

    printf("TV_STATS cfg_pos=%" PRIu64 " cfg_neg=%" PRIu64 " cfg_ns=%.2f peep_pos=%" PRIu64 " peep_neg=%" PRIu64 " peep_ns=%.2f autovec_pos=%" PRIu64 " autovec_neg=%" PRIu64 " autovec_ns=%.2f mismatches=%" PRIu64 " clobbers=%" PRIu64 "\n",
           pos_ok[0], neg_ok[0], cfg_ns, pos_ok[1], neg_ok[1], peep_ns, pos_ok[2], neg_ok[2], avec_ns, mismatches, clobbers);

    free_guarded(wbuf);
    free_guarded(work);
    free_guarded(chk[0]);
    free_guarded(chk[1]);
    free_guarded(chk[2]);
    return (mismatches == 0 && clobbers == 0) ? 0 : 1;
}
"#;

// ============================================================================
// C Harness 2: >= 6,000 Live Guarded Differential Parity Calls (PROT_NONE)
// ============================================================================

const AUTOVEC_PARITY_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

extern uint64_t call_abi_checked(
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

static void free_guarded(GuardedMem g) {
    munmap(g.base, g.data_size + 8192);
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

static void fill_rand(uint8_t *p, size_t n, uint64_t *rng) {
    for (size_t i = 0; i < n; i++) p[i] = (uint8_t)(xorshift64(rng) & 0xFFU);
}

static void store_u64_le(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }

static void verify_so_dlopen(const char *so_path, const char *sym) {
    void *h = dlopen(so_path, RTLD_NOW | RTLD_LOCAL);
    if (!h) { fprintf(stderr, "dlopen(%s) failed: %s\n", so_path, dlerror()); exit(1); }
    void *fn = dlsym(h, sym);
    if (!fn) { fprintf(stderr, "dlsym(%s, %s) failed\n", so_path, sym); exit(1); }
    dlclose(h);
}

/* Kernel IDs:
   0 = literal_find
   1 = synth_scan_if_break
   2 = synth_scan_direct_break
   3 = synth_pair_scan
   4 = synth_byte_sum
*/
#define NUM_KERNELS 5

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: parity_harness <workdir> <eval_cases.bin>\n");
        return 2;
    }
    const char *dir = argv[1];
    const char *eval_path = argv[2];

    const char *knames[NUM_KERNELS] = {
        "literal_find",
        "synth_scan_if_break",
        "synth_scan_direct_break",
        "synth_pair_scan",
        "synth_byte_sum"
    };
    const char *syms[NUM_KERNELS] = {
        "noble_literal_find",
        "synth_scan_if_break",
        "synth_scan_direct_break",
        "synth_pair_scan",
        "synth_byte_sum"
    };

    GuardedMem prod_rx[NUM_KERNELS];
    GuardedMem scalar_rx[NUM_KERNELS];
    GuardedMem reg_rx[NUM_KERNELS];

    char pathbuf[512];
    for (int k = 0; k < NUM_KERNELS; k++) {
        snprintf(pathbuf, sizeof(pathbuf), "%s/%s.so", dir, knames[k]);
        verify_so_dlopen(pathbuf, syms[k]);
        snprintf(pathbuf, sizeof(pathbuf), "%s/%s_prod.bin", dir, knames[k]);
        prod_rx[k] = load_guarded_rx(pathbuf);
        snprintf(pathbuf, sizeof(pathbuf), "%s/%s_scalar.bin", dir, knames[k]);
        scalar_rx[k] = load_guarded_rx(pathbuf);
        snprintf(pathbuf, sizeof(pathbuf), "%s/%s_reg.bin", dir, knames[k]);
        reg_rx[k] = load_guarded_rx(pathbuf);
    }

    GuardedMem ctx_mem = alloc_guarded_rw(4096);
    GuardedMem io_mem = alloc_guarded_rw(8192);

    uint64_t total_calls = 0;
    uint64_t eval_calls = 0;
    uint64_t total_mismatches = 0;
    uint64_t total_clobbers = 0;

    /* Part A: Direct eval_store_world_ssa cross-check on exact edge cases against PROT_NONE */
    FILE *ef = fopen(eval_path, "rb");
    if (!ef) { perror(eval_path); return 2; }
    uint32_t num_eval = 0;
    if (fread(&num_eval, 4, 1, ef) != 1) { perror("read num_eval"); return 2; }

    for (uint32_t i = 0; i < num_eval; i++) {
        uint32_t kid = 0, ctx_len = 0, io_len = 0;
        uint64_t a2 = 0, a3 = 0, exp_ret = 0;
        if (fread(&kid, 4, 1, ef) != 1 || fread(&ctx_len, 4, 1, ef) != 1 ||
            fread(&io_len, 4, 1, ef) != 1 || fread(&a2, 8, 1, ef) != 1 ||
            fread(&a3, 8, 1, ef) != 1 || fread(&exp_ret, 8, 1, ef) != 1) {
            perror("read eval case hdr");
            return 2;
        }
        if (kid >= NUM_KERNELS || ctx_len > 4096 || io_len > 8192) {
            fprintf(stderr, "invalid eval case %u\n", i);
            return 2;
        }
        uint8_t *cp = ctx_mem.data + (4096 - ctx_len);
        uint8_t *hp = io_mem.data + (8192 - io_len);
        if (ctx_len > 0 && fread(cp, 1, ctx_len, ef) != ctx_len) { perror("read ctx"); return 2; }
        if (io_len > 0 && fread(hp, 1, io_len, ef) != io_len) { perror("read io"); return 2; }

        uint64_t c_p = 0, c_s = 0, c_r = 0;
        uint64_t r_p = call_abi_checked(prod_rx[kid].data, (uint64_t)(uintptr_t)cp, (uint64_t)(uintptr_t)hp, a2, a3, &c_p);
        uint64_t r_s = call_abi_checked(scalar_rx[kid].data, (uint64_t)(uintptr_t)cp, (uint64_t)(uintptr_t)hp, a2, a3, &c_s);
        uint64_t r_r = call_abi_checked(reg_rx[kid].data, (uint64_t)(uintptr_t)cp, (uint64_t)(uintptr_t)hp, a2, a3, &c_r);
        total_calls++;
        eval_calls++;
        if (c_p || c_s || c_r) total_clobbers++;
        if (r_p != exp_ret || r_s != exp_ret || r_r != exp_ret) {
            fprintf(stderr, "EVAL_MISMATCH idx=%u kernel=%s a2=%" PRIu64 " a3=%" PRIu64 " exp=%" PRId64 " prod=%" PRId64 " scalar=%" PRId64 " reg=%" PRId64 "\n",
                    i, knames[kid], a2, a3, (int64_t)exp_ret, (int64_t)r_p, (int64_t)r_s, (int64_t)r_r);
            total_mismatches++;
            break;
        }
    }
    fclose(ef);

    uint64_t rng = 0xD1B54A32D192ED03ULL;

    /* Part B: 1,500 live guarded calls on literal_find (len 0..300 sweep + random up to 4096) */
    {
        uint8_t *cp = ctx_mem.data + 4096 - 72; /* exact 72 B flush with hi PROT_NONE */
        for (int t = 0; t < 1500; t++) {
            uint64_t len;
            uint64_t nlen;
            uint64_t op = 1;
            if (t <= 300) {
                len = (uint64_t)t;
                nlen = 1 + (uint64_t)(t % 64);
            } else if (t == 301) {
                len = 65537; nlen = 4;
            } else if (t == 302) {
                len = 128; nlen = 0;
            } else if (t == 303) {
                len = 128; nlen = 65;
            } else if (t == 304) {
                len = 128; nlen = 4; op = 0;
            } else {
                len = xorshift64(&rng) % 4097ULL;
                nlen = 1 + (xorshift64(&rng) % 64ULL);
            }
            size_t fill_n = len <= 8192 ? (size_t)len : 64;
            uint8_t *hp = io_mem.data + (8192 - fill_n); /* flush with hi PROT_NONE */
            fill_rand(hp, fill_n, &rng);
            for (size_t i = 0; i < fill_n; i++) {
                hp[i] = (uint8_t)('a' + (hp[i] & ((t & 1) ? 3 : 15)));
            }
            memset(cp, 0, 72);
            store_u64_le(cp, nlen);
            if (nlen >= 1 && nlen <= 64) {
                if (fill_n >= nlen && (t % 4 == 0)) {
                    /* needle at exact end */
                    memcpy(cp + 8, hp + (fill_n - (size_t)nlen), (size_t)nlen);
                } else if (fill_n >= nlen && (t % 4 == 1)) {
                    /* needle at random position */
                    size_t pos = (size_t)(xorshift64(&rng) % (fill_n - (size_t)nlen + 1));
                    memcpy(cp + 8, hp + pos, (size_t)nlen);
                } else if (t % 4 == 2) {
                    /* guaranteed no-match ('Z' not in 'a'..'p') */
                    memset(cp + 8, 'Z', (size_t)nlen);
                } else {
                    fill_rand(cp + 8, (size_t)nlen, &rng);
                    for (size_t i = 0; i < (size_t)nlen; i++) cp[8 + i] = (uint8_t)('a' + (cp[8 + i] & 3));
                }
            }
            uint64_t c_p = 0, c_s = 0, c_r = 0;
            uint64_t r_p = call_abi_checked(prod_rx[0].data, (uint64_t)(uintptr_t)cp, (uint64_t)(uintptr_t)hp, op, len, &c_p);
            uint64_t r_s = call_abi_checked(scalar_rx[0].data, (uint64_t)(uintptr_t)cp, (uint64_t)(uintptr_t)hp, op, len, &c_s);
            uint64_t r_r = call_abi_checked(reg_rx[0].data, (uint64_t)(uintptr_t)cp, (uint64_t)(uintptr_t)hp, op, len, &c_r);
            total_calls++;
            if (c_p || c_s || c_r) total_clobbers++;
            if (r_p != r_r || r_p != r_s) {
                fprintf(stderr, "MISMATCH literal_find t=%d len=%" PRIu64 " nlen=%" PRIu64 " prod=%" PRId64 " scalar=%" PRId64 " reg=%" PRId64 "\n",
                        t, len, nlen, (int64_t)r_p, (int64_t)r_s, (int64_t)r_r);
                total_mismatches++;
                break;
            }
        }
    }

    /* Part C: 1,200 calls each on the 4 synthetic loops = 4,800 calls (len 0..300 sweep + random up to 4096) */
    for (int kid = 1; kid < NUM_KERNELS; kid++) {
        uint8_t *cp = ctx_mem.data + 4096 - 16; /* exact 16 B flush with hi PROT_NONE */
        for (int t = 0; t < 1200; t++) {
            uint64_t len = (t <= 300) ? (uint64_t)t : (xorshift64(&rng) % 4097ULL);
            uint8_t *hp = io_mem.data + (8192 - (size_t)len); /* exact flush against hi PROT_NONE */
            fill_rand(hp, (size_t)len, &rng);
            memset(cp, 0, 16);

            uint64_t a2 = xorshift64(&rng);
            if (kid == 1 || kid == 2) {
                uint8_t needle;
                if (len > 0 && (t % 4 == 0)) {
                    /* needle at exact last byte only */
                    for (size_t i = 0; i < (size_t)len; i++) if (hp[i] == 0xFE) hp[i] = 0x01;
                    hp[len - 1] = 0xFE;
                    needle = 0xFE;
                } else if (t % 4 == 1) {
                    /* guaranteed no-match */
                    for (size_t i = 0; i < (size_t)len; i++) if (hp[i] == 0xFD) hp[i] = 0x02;
                    needle = 0xFD;
                } else if (len > 0 && (t % 4 == 2)) {
                    /* needle at random interior position */
                    size_t pos = (size_t)(xorshift64(&rng) % len);
                    needle = hp[pos];
                } else {
                    needle = (uint8_t)(xorshift64(&rng) & 0xFFU);
                }
                cp[0] = needle;
                if (kid == 2) a2 = (uint64_t)needle | ((xorshift64(&rng) & 0xFF00ULL));
            } else if (kid == 3) {
                uint8_t b0 = 0xAB, b1 = 0xCD;
                if (len >= 2 && (t % 4 == 0)) {
                    /* needle pair at exact end, with decoys of b0 scattered earlier */
                    for (size_t i = 0; i < (size_t)len; i++) hp[i] = (i % 7 == 0) ? b0 : 0x11;
                    hp[len - 2] = b0;
                    hp[len - 1] = b1;
                } else if (t % 4 == 1) {
                    /* no match, with frequent b0 decoys */
                    for (size_t i = 0; i < (size_t)len; i++) hp[i] = (i % 3 == 0) ? b0 : 0x22;
                } else if (len >= 2 && (t % 4 == 2)) {
                    size_t pos = (size_t)(xorshift64(&rng) % (len - 1));
                    b0 = hp[pos];
                    b1 = hp[pos + 1];
                } else {
                    b0 = (uint8_t)(xorshift64(&rng) & 0xFFU);
                    b1 = (uint8_t)(xorshift64(&rng) & 0xFFU);
                }
                cp[0] = b0;
                cp[1] = b1;
            } else {
                /* synth_byte_sum: test wrapping init values too */
                if (t % 5 == 0) a2 = 0xFFFFFFFFFFFFFFF0ULL;
            }

            uint64_t c_p = 0, c_s = 0, c_r = 0;
            uint64_t r_p = call_abi_checked(prod_rx[kid].data, (uint64_t)(uintptr_t)cp, (uint64_t)(uintptr_t)hp, a2, len, &c_p);
            uint64_t r_s = call_abi_checked(scalar_rx[kid].data, (uint64_t)(uintptr_t)cp, (uint64_t)(uintptr_t)hp, a2, len, &c_s);
            uint64_t r_r = call_abi_checked(reg_rx[kid].data, (uint64_t)(uintptr_t)cp, (uint64_t)(uintptr_t)hp, a2, len, &c_r);
            total_calls++;
            if (c_p || c_s || c_r) total_clobbers++;
            if (r_p != r_r || r_p != r_s) {
                fprintf(stderr, "MISMATCH %s t=%d len=%" PRIu64 " prod=0x%" PRIx64 " scalar=0x%" PRIx64 " reg=0x%" PRIx64 "\n",
                        knames[kid], t, len, r_p, r_s, r_r);
                total_mismatches++;
                break;
            }
        }
    }

    printf("PARITY_RESULT total_calls=%" PRIu64 " eval_calls=%" PRIu64 " mismatches=%" PRIu64 " clobbers=%" PRIu64 "\n",
           total_calls, eval_calls, total_mismatches, total_clobbers);

    free_guarded(ctx_mem);
    free_guarded(io_mem);
    for (int k = 0; k < NUM_KERNELS; k++) {
        free_guarded(prod_rx[k]);
        free_guarded(scalar_rx[k]);
        free_guarded(reg_rx[k]);
    }
    return (total_mismatches == 0 && total_clobbers == 0 && total_calls >= 6000) ? 0 : 1;
}
"#;

// ============================================================================
// C Harness 3: 64 KiB Throughput Benchmark (SCALAR vs PRODUCTION)
// ============================================================================

const BENCH_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

typedef int64_t (*sw_fn_t)(uint64_t, uint64_t, uint64_t, uint64_t);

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

static void free_guarded(GuardedMem g) {
    munmap(g.base, g.data_size + 8192);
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

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

static double bench_ns(
    sw_fn_t fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t reps,
    volatile int64_t *sink,
    int64_t *out_ret
) {
    int64_t last = 0;
    for (uint64_t w = 0; w < 64; w++) {
        last = fn(a0, a1, a2, a3);
        *sink ^= last;
    }
    *out_ret = last;

    double samples[15];
    for (int s = 0; s < 15; s++) {
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < reps; i++) {
            *sink ^= fn(a0, a1, a2, a3);
        }
        uint64_t t1 = now_ns();
        samples[s] = (double)(t1 - t0) / (double)reps;
    }
    qsort(samples, 15, sizeof(double), cmp_double);
    return samples[7];
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: bench_harness <workdir>\n");
        return 2;
    }
    const char *dir = argv[1];
    const size_t HAY_LEN = 65536;

    GuardedMem ctx = alloc_guarded_rw(4096);
    GuardedMem hay = alloc_guarded_rw(HAY_LEN);
    for (size_t i = 0; i < HAY_LEN; i++) {
        hay.data[i] = (uint8_t)('a' + (i % 16));
    }

    const char *names[5] = {
        "literal_find_64k_nomatch",
        "synth_scan_if_break_64k",
        "synth_scan_direct_64k",
        "synth_pair_scan_64k",
        "synth_byte_sum_64k"
    };
    const char *bins[5] = {
        "literal_find",
        "synth_scan_if_break",
        "synth_scan_direct_break",
        "synth_pair_scan",
        "synth_byte_sum"
    };

    volatile int64_t sink = 0;
    char p_sc[512], p_pr[512];
    for (int k = 0; k < 5; k++) {
        snprintf(p_sc, sizeof(p_sc), "%s/%s_scalar.bin", dir, bins[k]);
        snprintf(p_pr, sizeof(p_pr), "%s/%s_prod.bin", dir, bins[k]);
        GuardedMem sc_rx = load_guarded_rx(p_sc);
        GuardedMem pr_rx = load_guarded_rx(p_pr);

        memset(ctx.data, 0, 4096);
        uint64_t a2 = 0;
        if (k == 0) {
            /* literal_find: 8-byte needle not present in 'a'..'p' */
            uint64_t nlen = 8;
            memcpy(ctx.data, &nlen, 8);
            memcpy(ctx.data + 8, "ZZZZZZZZ", 8);
            a2 = 1;
        } else if (k == 1) {
            ctx.data[0] = 'Z';
            a2 = 0;
        } else if (k == 2) {
            a2 = (uint64_t)'Z';
        } else if (k == 3) {
            ctx.data[0] = 'a';
            ctx.data[1] = 'Z';
            a2 = 0;
        } else {
            a2 = 7;
        }

        int64_t r_sc = 0, r_pr = 0;
        double ns_sc = bench_ns((sw_fn_t)(uintptr_t)sc_rx.data, (uint64_t)(uintptr_t)ctx.data, (uint64_t)(uintptr_t)hay.data, a2, HAY_LEN, 1024, &sink, &r_sc);
        double ns_pr = bench_ns((sw_fn_t)(uintptr_t)pr_rx.data, (uint64_t)(uintptr_t)ctx.data, (uint64_t)(uintptr_t)hay.data, a2, HAY_LEN, 1024, &sink, &r_pr);
        if (r_sc != r_pr) {
            fprintf(stderr, "BENCH_RET_MISMATCH %s scalar=%" PRId64 " prod=%" PRId64 "\n", names[k], r_sc, r_pr);
            return 1;
        }
        double gbps_sc = (double)HAY_LEN / ns_sc;
        double gbps_pr = (double)HAY_LEN / ns_pr;
        printf("BENCH_ROW %s %.2f %.2f %.3f %.3f\n", names[k], ns_sc, ns_pr, gbps_sc, gbps_pr);

        free_guarded(sc_rx);
        free_guarded(pr_rx);
    }

    free_guarded(ctx);
    free_guarded(hay);
    return 0;
}
"#;

// ============================================================================
// Test 1: Parts 1 & 2 — Self-Hosted TV Checkers (Positive + Tampered Witnesses)
// ============================================================================

#[test]
fn fast_codegen_self_tv_witness_verification() {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    let cfg_checker_src = fs::read_to_string(root.join("kernels/verify/tv_cfg_regalloc.nssa"))
        .expect("read tv_cfg_regalloc.nssa");
    let peep_checker_src = fs::read_to_string(root.join("kernels/verify/tv_peephole_equiv.nssa"))
        .expect("read tv_peephole_equiv.nssa");
    let autovec_checker_src =
        fs::read_to_string(root.join("kernels/verify/tv_autovec_equiv.nssa"))
            .expect("read tv_autovec_equiv.nssa");

    let cfg_checker_prog =
        parse_store_world_ssa(&cfg_checker_src, &reg).expect("parse tv_cfg_regalloc");
    let peep_checker_prog =
        parse_store_world_ssa(&peep_checker_src, &reg).expect("parse tv_peephole_equiv");
    let autovec_checker_prog =
        parse_store_world_ssa(&autovec_checker_src, &reg).expect("parse tv_autovec_equiv");

    let cfg_checker_art = compile_store_world_ssa_fast(&cfg_checker_src, &reg)
        .expect("compile tv_cfg_regalloc with nssa_fast_codegen");
    let peep_checker_art = compile_store_world_ssa_fast(&peep_checker_src, &reg)
        .expect("compile tv_peephole_equiv with nssa_fast_codegen");
    let autovec_checker_art = compile_store_world_ssa_fast(&autovec_checker_src, &reg)
        .expect("compile tv_autovec_equiv with nssa_fast_codegen");
    eprintln!(
        "Compiled TV checkers: cfg={}B, peep={}B, autovec={}B",
        cfg_checker_art.text_len, peep_checker_art.text_len, autovec_checker_art.text_len
    );

    let adler_src = fs::read_to_string(root.join("kernels/crypto/adler32_swar.nssa"))
        .expect("read adler32_swar.nssa");
    let blake3_src = fs::read_to_string(root.join("kernels/crypto/blake3_compress.nssa"))
        .expect("read blake3_compress.nssa");
    let lev_src = fs::read_to_string(root.join("kernels/search/levenshtein.nssa"))
        .expect("read levenshtein.nssa");
    let lit_src = fs::read_to_string(root.join("kernels/search/literal_find.nssa"))
        .expect("read literal_find.nssa");

    let targets: [(&str, &str); 8] = [
        ("adler32_swar", &adler_src),
        ("blake3_compress", &blake3_src),
        ("levenshtein", &lev_src),
        ("literal_find", &lit_src),
        ("synth_scan_if_break", SYNTH_BYTE_SCAN_IF_BREAK),
        ("synth_scan_direct_break", SYNTH_BYTE_SCAN_DIRECT),
        ("synth_pair_scan", SYNTH_BYTE_PAIR_SCAN),
        ("synth_byte_sum", SYNTH_BYTE_SUM),
    ];

    let eval_checker = |checker_kind: FastTvCheckerKind, bytes: &[u8], wlen: u64| -> i64 {
        assert_eq!(
            bytes.len(),
            FAST_TV_WITNESS_BYTES,
            "TV witness must be exactly {FAST_TV_WITNESS_BYTES} bytes"
        );
        const WITNESS_BASE: u64 = 0x10_0000;
        const WORK_BASE: u64 = 0x20_0000;
        let mut mem = BTreeMap::new();
        for (i, &b) in bytes.iter().enumerate() {
            mem.insert(WITNESS_BASE + i as u64, b);
        }
        for i in 0..4096u64 {
            mem.insert(WORK_BASE + i, 0xA5);
        }
        let prog = match checker_kind {
            FastTvCheckerKind::CfgRegAlloc => &cfg_checker_prog,
            FastTvCheckerKind::PeepholeEquiv => &peep_checker_prog,
            FastTvCheckerKind::AutoVecEquiv => &autovec_checker_prog,
        };
        let rc = eval_store_world_ssa(prog, [WITNESS_BASE, WORK_BASE, wlen, 0], &mut mem)
            .expect("eval TV checker") as i64;
        for (i, &b) in bytes.iter().enumerate() {
            assert_eq!(
                mem.get(&(WITNESS_BASE + i as u64)).copied(),
                Some(b),
                "TV checker mutated read-only witness at offset {i}"
            );
        }
        rc
    };

    struct TvCaseRecord {
        cid: u32, // 0 = cfg, 1 = peep, 2 = autovec
        is_pos: bool,
        wlen: u64,
        eval_rc: i64,
        bytes: Vec<u8>,
    }

    let mut cases: Vec<TvCaseRecord> = Vec::new();
    let mut total_cfg_pos = 0usize;
    let mut total_cfg_neg = 0usize;
    let mut total_peep_pos = 0usize;
    let mut total_peep_neg = 0usize;
    let mut total_autovec_pos = 0usize;
    let mut total_autovec_neg = 0usize;

    eprintln!();
    eprintln!("=== Self-Hosted TV Witness Emission Summary ===");
    for (name, src) in targets {
        let (art, bundle) = compile_store_world_ssa_fast_with_tv(src, &reg)
            .unwrap_or_else(|e| panic!("compile_store_world_ssa_fast_with_tv({name}): {e}"));
        eprintln!(
            "  {:<24} text={:>5}B  cfg_w={} (ret={})  peep_w={} (rules={}, mov0={}, lea={}, rot={}, andn={}, dead={})  autovec=(loops={}, red={})",
            name,
            art.text_len,
            bundle.cfg_regalloc.len(),
            bundle.stats.cfg_ret_windows,
            bundle.peephole.len(),
            bundle.stats.peephole_rules,
            bundle.stats.peephole_mov0,
            bundle.stats.peephole_lea,
            bundle.stats.peephole_rot,
            bundle.stats.peephole_andn,
            bundle.stats.peephole_deadmov,
            art.stats.autovec_loops_vectorized,
            art.stats.autovec_reductions_vectorized,
        );

        assert!(
            !bundle.cfg_regalloc.is_empty(),
            "{name}: expected >= 1 cfg_regalloc witness from compile_store_world_ssa_fast_with_tv"
        );
        if bundle.stats.peephole_rules > 0 {
            assert!(
                !bundle.peephole.is_empty(),
                "{name}: stats.peephole_rules={} > 0 requires >= 1 peephole witness",
                bundle.stats.peephole_rules
            );
        }

        let mut tampered_cfg_for_prog = 0usize;
        let mut tampered_cs_for_prog = 0usize;
        for (idx, w) in bundle.cfg_regalloc.iter().enumerate() {
            assert_eq!(w.checker, FastTvCheckerKind::CfgRegAlloc);
            assert_eq!(w.bytes.len(), FAST_TV_WITNESS_BYTES);
            let rc = eval_checker(FastTvCheckerKind::CfgRegAlloc, &w.bytes, w.witness_len);
            assert_eq!(
                rc, 0,
                "{name}: emitted cfg witness #{idx} rejected by eval_store_world_ssa (rc={rc})"
            );
            total_cfg_pos += 1;
            cases.push(TvCaseRecord {
                cid: 0,
                is_pos: true,
                wlen: w.witness_len,
                eval_rc: rc,
                bytes: w.bytes.clone(),
            });

            // Tamper the first few witnesses + every ends_in_ret witness (up to 4 per program)
            if tampered_cfg_for_prog < 2 || (w.ends_in_ret && tampered_cs_for_prog < 2) {
                for (t_label, bad_bytes) in tamper_cfg_witness(w) {
                    if t_label == "cfg_clobbered_callee_saved" {
                        if tampered_cs_for_prog >= 2 {
                            continue;
                        }
                        tampered_cs_for_prog += 1;
                    } else {
                        if tampered_cfg_for_prog >= 2 {
                            continue;
                        }
                        tampered_cfg_for_prog += 1;
                    }
                    let bad_rc =
                        eval_checker(FastTvCheckerKind::CfgRegAlloc, &bad_bytes, w.witness_len);
                    assert!(
                        bad_rc < 0,
                        "{name}: tampered cfg witness #{idx} ({t_label}) MUST reject (rc<0), got {bad_rc}"
                    );
                    total_cfg_neg += 1;
                    cases.push(TvCaseRecord {
                        cid: 0,
                        is_pos: false,
                        wlen: w.witness_len,
                        eval_rc: bad_rc,
                        bytes: bad_bytes,
                    });
                }
            }
        }

        let mut tampered_peep_for_prog = 0usize;
        for (idx, w) in bundle.peephole.iter().enumerate() {
            assert_eq!(w.checker, FastTvCheckerKind::PeepholeEquiv);
            assert_eq!(w.bytes.len(), FAST_TV_WITNESS_BYTES);
            let rc = eval_checker(FastTvCheckerKind::PeepholeEquiv, &w.bytes, w.witness_len);
            assert_eq!(
                rc, 0,
                "{name}: emitted peephole witness #{idx} rejected by eval_store_world_ssa (rc={rc})"
            );
            total_peep_pos += 1;
            cases.push(TvCaseRecord {
                cid: 1,
                is_pos: true,
                wlen: w.witness_len,
                eval_rc: rc,
                bytes: w.bytes.clone(),
            });

            if tampered_peep_for_prog < 6 {
                for (t_label, bad_bytes) in tamper_peep_witness(w) {
                    let bad_rc =
                        eval_checker(FastTvCheckerKind::PeepholeEquiv, &bad_bytes, w.witness_len);
                    assert!(
                        bad_rc < 0,
                        "{name}: tampered peephole witness #{idx} ({t_label}) MUST reject (rc<0), got {bad_rc}"
                    );
                    total_peep_neg += 1;
                    tampered_peep_for_prog += 1;
                    cases.push(TvCaseRecord {
                        cid: 1,
                        is_pos: false,
                        wlen: w.witness_len,
                        eval_rc: bad_rc,
                        bytes: bad_bytes,
                    });
                }
            }
        }

        if art.stats.autovec_loops_vectorized > 0 {
            assert!(
                !bundle.autovec.is_empty(),
                "{name}: vectorized loops={} requires >= 1 autovec witness",
                art.stats.autovec_loops_vectorized
            );
            assert_eq!(
                bundle.autovec_records.len(),
                art.stats.autovec_loops_vectorized,
                "{name}: autovec witness record count must match vectorized loops"
            );
        }
        for (idx, w) in bundle.autovec.iter().enumerate() {
            assert_eq!(w.checker, FastTvCheckerKind::AutoVecEquiv);
            assert_eq!(w.bytes.len(), FAST_TV_WITNESS_BYTES);
            let rc = verify_autovec_tv_witness_eval(&autovec_checker_prog, w)
                .expect("verify_autovec_tv_witness_eval");
            assert_eq!(
                rc, 1,
                "{name}: emitted autovec witness #{idx} MUST pass with rc == 1, got {rc}"
            );
            total_autovec_pos += 1;
            cases.push(TvCaseRecord {
                cid: 2,
                is_pos: true,
                wlen: w.witness_len,
                eval_rc: rc,
                bytes: w.bytes.clone(),
            });

            for (t_label, bad_bytes, bad_wlen, exp_neg) in tamper_autovec_witness(w) {
                let bad_rc = eval_checker(FastTvCheckerKind::AutoVecEquiv, &bad_bytes, bad_wlen);
                assert_ne!(
                    bad_rc, 1,
                    "{name}: tampered autovec witness #{idx} ({t_label}) MUST NOT return 1"
                );
                assert_eq!(
                    bad_rc, exp_neg,
                    "{name}: tampered autovec witness #{idx} ({t_label}) expected {exp_neg}, got {bad_rc}"
                );
                total_autovec_neg += 1;
                cases.push(TvCaseRecord {
                    cid: 2,
                    is_pos: false,
                    wlen: bad_wlen,
                    eval_rc: bad_rc,
                    bytes: bad_bytes,
                });
            }
        }
    }

    assert!(total_cfg_pos >= targets.len(), "expected >= 1 cfg witness per target");
    assert!(total_cfg_neg >= targets.len(), "expected tampered cfg witnesses");
    assert!(total_peep_pos >= 1, "expected >= 1 peephole witness across corpus");
    assert!(total_peep_neg >= 2, "expected >= 2 tampered peephole witnesses");
    assert!(total_autovec_pos >= 5, "expected >= 5 autovec witnesses across corpus");
    assert!(total_autovec_neg >= 50, "expected >= 50 tampered autovec witnesses");

    let dir = work_dir("tv");
    let cfg_bin = dir.join("tv_cfg_checker.bin");
    let peep_bin = dir.join("tv_peep_checker.bin");
    let autovec_bin = dir.join("tv_autovec_checker.bin");
    let cases_bin = dir.join("tv_cases.bin");
    let tramp_s = dir.join("tramp.S");
    let harness_c = dir.join("tv_harness.c");
    let harness_exe = dir.join("tv_harness");

    fs::write(&cfg_bin, &cfg_checker_art.text_bytes).expect("write cfg checker");
    fs::write(&peep_bin, &peep_checker_art.text_bytes).expect("write peep checker");
    fs::write(&autovec_bin, &autovec_checker_art.text_bytes).expect("write autovec checker");
    fs::write(&tramp_s, ABI_TRAMPOLINE_ASM).expect("write tramp.S");
    fs::write(&harness_c, TV_HARNESS_C).expect("write tv_harness.c");

    let mut blob = Vec::with_capacity(4 + cases.len() * (24 + FAST_TV_WITNESS_BYTES));
    blob.extend_from_slice(&(cases.len() as u32).to_le_bytes());
    for c in &cases {
        blob.extend_from_slice(&c.cid.to_le_bytes());
        blob.extend_from_slice(&u32::from(c.is_pos).to_le_bytes());
        blob.extend_from_slice(&c.wlen.to_le_bytes());
        blob.extend_from_slice(&c.eval_rc.to_le_bytes());
        blob.extend_from_slice(&c.bytes);
    }
    fs::write(&cases_bin, &blob).expect("write tv_cases.bin");

    let cc = find_c_compiler();
    let build = Command::new(&cc)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-o"])
        .arg(&harness_exe)
        .arg(&harness_c)
        .arg(&tramp_s)
        .output()
        .expect("compile tv_harness");
    assert!(
        build.status.success(),
        "tv_harness compile failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&harness_exe)
        .arg(&cfg_bin)
        .arg(&peep_bin)
        .arg(&autovec_bin)
        .arg(&cases_bin)
        .output()
        .expect("run tv_harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    eprintln!("tv_harness stdout: {stdout}");
    if !stderr.is_empty() {
        eprintln!("tv_harness stderr: {stderr}");
    }
    assert!(
        run.status.success(),
        "live Zen 5 TV checker harness failed! stdout={stdout}\nstderr={stderr}"
    );
    assert!(
        stdout.contains("mismatches=0 clobbers=0"),
        "expected 0 mismatches & 0 clobbers, got: {stdout}"
    );
    eprintln!(
        "TV_VERIFIED: cfg_regalloc pos={total_cfg_pos} neg={total_cfg_neg}, peephole_equiv pos={total_peep_pos} neg={total_peep_neg}, autovec_equiv pos={total_autovec_pos} neg={total_autovec_neg} (100% native == eval, 0 clobbers)"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn autovec_tv_checker_wasm32_and_monoid_matrix_parity() {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let src = fs::read_to_string(root.join("kernels/verify/tv_autovec_equiv.nssa"))
        .expect("read tv_autovec_equiv.nssa");
    let prog = parse_store_world_ssa(&src, &reg).expect("parse tv_autovec_equiv.nssa");

    // Lower `tv_autovec_equiv.nssa` to wasm32 with 1 page (64 KiB) linear memory
    // holding [0..32768) witness + [32768..36864) work buffer.
    let wasm_opts = WasmEmitOptions::defined_memory(1, Some(2)).expect("wasm opts");
    let wasm_art = lower_store_world_to_wasm(&prog, &wasm_opts).expect("lower tv_autovec to wasm");

    // Construct positive witnesses covering every valid kind/lane/opcode/monoid combination:
    //  1) BYTE_SCAN 1-stream (lane=32, op=1)
    //  2) BYTE_SCAN 2-stream SWAR (lane=32, op=2, swar_step=8)
    //  3) VEC_REDUCE ADD64 (lane=4, op=3, monoid=1, id=0)
    //  4) VEC_REDUCE ADD32 (lane=8, op=4, monoid=2, id=0)
    //  5) VEC_REDUCE XOR64 (lane=4, op=5, monoid=3, id=0)
    //  6) VEC_REDUCE AND64 (lane=4, op=6, monoid=4, id=u64::MAX)
    //  7) VEC_REDUCE OR64  (lane=4, op=7, monoid=5, id=0)
    let base_scan = AutoVecTvWitness {
        kind: 1,
        stride: 1,
        lane_width: 32,
        opcode: 1,
        monoid_op: 0,
        monoid_identity: 0,
        monoid_assoc_flag: 0,
        loop_carried_dep_flags: 0,
        unsafe_cf_flags: 0,
        tail_bound: 32,
        in_buf_id: 1,
        out_buf_id: u64::MAX,
        stream_count: 1,
        swar_step: 1,
        has_scalar_tail: 1,
        vec_chunk_bytes: 32,
        trip_min_vec: 32,
        disjoint_flag: 1,
        store_count: 0,
        pre_break_count: 0,
        record_isa_req: TV_AUTOVEC_HOST_ISA_AVX2,
        cursor_slot: 4,
        acc_slot: u32::MAX,
    };
    let mut scan2 = base_scan.clone();
    scan2.opcode = 2;
    scan2.stream_count = 2;
    scan2.swar_step = 8;
    scan2.pre_break_count = 1;

    let mk_red = |lane: u64, op: u64, mon_op: u64, mon_id: u64| AutoVecTvWitness {
        kind: 2,
        stride: 1,
        lane_width: lane,
        opcode: op,
        monoid_op: mon_op,
        monoid_identity: mon_id,
        monoid_assoc_flag: 1,
        loop_carried_dep_flags: 0,
        unsafe_cf_flags: 0,
        tail_bound: lane,
        in_buf_id: 1,
        out_buf_id: u64::MAX,
        stream_count: 1,
        swar_step: 1,
        has_scalar_tail: 1,
        vec_chunk_bytes: 32,
        trip_min_vec: 32,
        disjoint_flag: 1,
        store_count: 0,
        pre_break_count: 0,
        record_isa_req: TV_AUTOVEC_HOST_ISA_AVX2,
        cursor_slot: 4,
        acc_slot: 5,
    };

    let all_pos_recs = vec![
        base_scan.clone(),
        scan2,
        mk_red(4, 3, 1, 0),
        mk_red(8, 4, 2, 0),
        mk_red(4, 5, 3, 0),
        mk_red(4, 6, 4, u64::MAX),
        mk_red(4, 7, 5, 0),
    ];
    let pos_batch = encode_autovec_tv_batch(TV_AUTOVEC_HOST_ISA_AVX2, &all_pos_recs);
    assert_eq!(
        pos_batch.witness_len,
        (TV_AUTOVEC_HEADER_BYTES + all_pos_recs.len() * TV_AUTOVEC_RECORD_BYTES) as u64
    );
    let pos_rc = verify_autovec_tv_witness_eval(&prog, &pos_batch).expect("eval pos batch");
    assert_eq!(pos_rc, 1, "all 7 positive monoid/scan records must pass with rc == 1");

    // Collect cases (positive + every negative failure class including AND64 wrong identity,
    // reduction with pre_break_count=1, acc_slot == cursor_slot, flags != 0, num_records = 0).
    let mut parity_cases: Vec<(&'static str, Vec<u8>, u64, u64, i64)> = Vec::new();
    parity_cases.push(("pos_all_7_records", pos_batch.bytes.clone(), pos_batch.witness_len, 0, 1));

    // Flags != 0 -> -1
    parity_cases.push(("neg_nonzero_flags", pos_batch.bytes.clone(), pos_batch.witness_len, 1, -1));

    // Zero records -> -1
    {
        let mut m = pos_batch.bytes.clone();
        put_u64(&mut m, 16, 0);
        parity_cases.push(("neg_zero_records", m, pos_batch.witness_len, 0, -1));
    }

    // AND64 with wrong identity `0` instead of `u64::MAX` -> -5
    {
        let bad_and = encode_autovec_tv_batch(TV_AUTOVEC_HOST_ISA_AVX2, &[mk_red(4, 6, 4, 0)]);
        parity_cases.push(("neg_and64_wrong_identity", bad_and.bytes, bad_and.witness_len, 0, -5));
    }

    // Reduction with acc_slot == cursor_slot -> -6
    {
        let mut rec = mk_red(4, 3, 1, 0);
        rec.acc_slot = rec.cursor_slot;
        let w = encode_autovec_tv_batch(TV_AUTOVEC_HOST_ISA_AVX2, &[rec]);
        parity_cases.push(("neg_red_acc_aliases_cursor", w.bytes, w.witness_len, 0, -6));
    }

    // Reduction with pre_break_count = 1 -> -7
    {
        let mut rec = mk_red(4, 3, 1, 0);
        rec.pre_break_count = 1;
        let w = encode_autovec_tv_batch(TV_AUTOVEC_HOST_ISA_AVX2, &[rec]);
        parity_cases.push(("neg_red_has_pre_break", w.bytes, w.witness_len, 0, -7));
    }

    // All 12 tamper mutations on a reduction witness
    let red_batch = encode_autovec_tv_batch(TV_AUTOVEC_HOST_ISA_AVX2, &[mk_red(4, 3, 1, 0)]);
    for (label, bad_bytes, bad_wlen, exp_rc) in tamper_autovec_witness(&red_batch) {
        parity_cases.push((label, bad_bytes, bad_wlen, 0, exp_rc));
    }

    // Check every case via eval_store_world_ssa first.
    for (label, bytes, wlen, flags, exp_rc) in &parity_cases {
        const W_BASE: u64 = 0x10_0000;
        const K_BASE: u64 = 0x20_0000;
        let mut mem = BTreeMap::new();
        for (i, &b) in bytes.iter().enumerate() {
            mem.insert(W_BASE + i as u64, b);
        }
        for i in 0..4096u64 {
            mem.insert(K_BASE + i, 0xA5);
        }
        let got = eval_store_world_ssa(&prog, [W_BASE, K_BASE, *wlen, *flags], &mut mem)
            .expect("eval parity case") as i64;
        assert_eq!(got, *exp_rc, "eval mismatch on {label}");
    }

    // Execute all parity cases in live Bun wasm32 (`WebAssembly.validate` + execution parity).
    let bun = find_bun_binary()
        .expect("bun must be available via NOBLE_BUN_BIN, BUN_BIN, or PATH for wasm32 TV parity");
    let cases_json: Vec<serde_json::Value> = parity_cases
        .iter()
        .map(|(label, bytes, wlen, flags, exp_rc)| {
            // Only transmit active prefix (up to max(wlen, 1024)) to keep payload compact;
            // remainder of the 32768-byte buffer is zeroed inside JS.
            let active = ((*wlen as usize).max(TV_AUTOVEC_HEADER_BYTES + 8 * TV_AUTOVEC_RECORD_BYTES))
                .min(FAST_TV_WITNESS_BYTES);
            serde_json::json!({
                "label": label,
                "hex": hex_encode_bytes(&bytes[..active]),
                "wlen": wlen.to_string(),
                "flags": flags.to_string(),
                "exp_rc": exp_rc.to_string(),
            })
        })
        .collect();
    let payload = serde_json::json!({
        "wasm_hex": hex_encode_bytes(&wasm_art.wasm_bytes),
        "cases": cases_json,
    })
    .to_string();

    let dir = work_dir("wasm_parity");
    let payload_path = dir.join("payload.json");
    fs::write(&payload_path, &payload).expect("write wasm payload");

    let script = r#"
const fs = require("fs");
const req = JSON.parse(fs.readFileSync(process.argv[1], "utf8"));
const wasmHex = req.wasm_hex;
const wasmBytes = new Uint8Array(wasmHex.length / 2);
for (let i = 0; i < wasmBytes.length; i++) {
  wasmBytes[i] = parseInt(wasmHex.slice(i * 2, i * 2 + 2), 16);
}
if (!WebAssembly.validate(wasmBytes)) {
  throw new Error("WebAssembly.validate returned false for tv_autovec_equiv");
}
const mod = new WebAssembly.Module(wasmBytes);
const inst = new WebAssembly.Instance(mod, {});
const mem = inst.exports.memory;
const u8 = new Uint8Array(mem.buffer);
const fn = inst.exports.tv_autovec_equiv_check;
if (typeof fn !== "function") {
  throw new Error("missing exported tv_autovec_equiv_check");
}
let checked = 0;
for (const c of req.cases) {
  u8.fill(0, 0, 32768);
  u8.fill(0xA5, 32768, 36864);
  const h = c.hex;
  for (let i = 0; i < h.length / 2; i++) {
    u8[i] = parseInt(h.slice(i * 2, i * 2 + 2), 16);
  }
  const got = BigInt.asIntN(64, BigInt(fn(0n, 32768n, BigInt(c.wlen), BigInt(c.flags))));
  const exp = BigInt(c.exp_rc);
  if (got !== exp) {
    throw new Error(`WASM_MISMATCH ${c.label}: got=${got} exp=${exp}`);
  }
  checked++;
}
console.log(`WASM_PARITY_OK checked=${checked} wasm_bytes=${wasmBytes.length}`);
"#;

    let out = Command::new(&bun)
        .arg("-e")
        .arg(script)
        .arg(&payload_path)
        .output()
        .expect("run bun wasm32 parity");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    eprintln!("wasm32 parity stdout: {stdout}");
    assert!(
        out.status.success(),
        "bun wasm32 parity failed: stdout={stdout}\nstderr={stderr}"
    );
    assert!(
        stdout.contains("WASM_PARITY_OK"),
        "expected WASM_PARITY_OK, got: {stdout}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// Test 2: Parts 3 & 4 — Synthetic Loops + >= 6,000 Live Guarded Parity Calls
// ============================================================================

#[test]
fn autovec_synthetic_and_live_guarded_parity() {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let lit_src = fs::read_to_string(root.join("kernels/search/literal_find.nssa"))
        .expect("read literal_find.nssa");

    let kernels: [(&str, &str, Option<&str>); 5] = [
        ("literal_find", &lit_src, None),
        (
            "synth_scan_if_break",
            SYNTH_BYTE_SCAN_IF_BREAK,
            Some(SYNTH_BYTE_SCAN_IF_BREAK_ALPHA),
        ),
        (
            "synth_scan_direct_break",
            SYNTH_BYTE_SCAN_DIRECT,
            Some(SYNTH_BYTE_SCAN_DIRECT_ALPHA),
        ),
        (
            "synth_pair_scan",
            SYNTH_BYTE_PAIR_SCAN,
            Some(SYNTH_BYTE_PAIR_SCAN_ALPHA),
        ),
        (
            "synth_byte_sum",
            SYNTH_BYTE_SUM,
            Some(SYNTH_BYTE_SUM_ALPHA),
        ),
    ];

    let dir = work_dir("parity");
    let mut parsed_progs = Vec::with_capacity(kernels.len());

    eprintln!();
    eprintln!("=== Auto-Vectorization Compilation Summary (SCALAR vs PRODUCTION) ===");
    for (name, src, alpha_src) in kernels {
        let prog = parse_store_world_ssa(src, &reg)
            .unwrap_or_else(|e| panic!("parse {name}: {e}"));
        let (prod_art, prod_tv) =
            compile_store_world_fast_opts(&prog, FastCodegenOptions::PRODUCTION)
                .unwrap_or_else(|e| panic!("compile prod {name}: {e}"));
        assert!(prod_tv.is_none(), "PRODUCTION must not emit TV bundle");
        let (scalar_art, scalar_tv) =
            compile_store_world_fast_opts(&prog, FastCodegenOptions::SCALAR)
                .unwrap_or_else(|e| panic!("compile scalar {name}: {e}"));
        assert!(scalar_tv.is_none(), "SCALAR must not emit TV bundle");
        assert_eq!(
            scalar_art.stats.autovec_loops_vectorized, 0,
            "{name}: SCALAR must not vectorize search loops"
        );
        assert_eq!(
            scalar_art.stats.autovec_reductions_vectorized, 0,
            "{name}: SCALAR must not vectorize reductions"
        );
        let reg_art = compile_store_world_ssa_regalloc(src, None)
            .unwrap_or_else(|e| panic!("compile regalloc {name}: {e}"));

        eprintln!(
            "  {:<24} scalar={:>5}B  prod={:>5}B  regalloc={:>5}B  autovec_loops={}  autovec_red={}",
            name,
            scalar_art.text_len,
            prod_art.text_len,
            reg_art.text_len,
            prod_art.stats.autovec_loops_vectorized,
            prod_art.stats.autovec_reductions_vectorized,
        );
        assert!(
            prod_art.stats.autovec_loops_vectorized >= 1,
            "{name}: PRODUCTION must structurally auto-vectorize loop (got 0)"
        );
        assert_eq!(
            prod_art.isa_required, "x86_64+bmi1+bmi2+avx2",
            "{name}: vectorized artifact must declare AVX2 ISA requirement"
        );
        if name == "synth_byte_sum" {
            assert!(
                prod_art.stats.autovec_reductions_vectorized >= 1,
                "{name}: PRODUCTION must structurally auto-vectorize byte reduction"
            );
        }

        // Verify alpha-renaming invariance: renaming fn + all SSA vars changes ZERO .text bytes.
        if let Some(a_src) = alpha_src {
            let a_prog = parse_store_world_ssa(a_src, &reg).expect("parse alpha variant");
            let (a_prod, _) =
                compile_store_world_fast_opts(&a_prog, FastCodegenOptions::PRODUCTION)
                    .expect("compile alpha variant");
            assert_eq!(
                prod_art.text_bytes, a_prod.text_bytes,
                "{name}: compiler output MUST be 100% alpha-invariant (zero hardcoded names)"
            );
            assert_eq!(
                prod_art.stats.autovec_loops_vectorized,
                a_prod.stats.autovec_loops_vectorized,
                "{name}: alpha variant must have identical autovec_loops_vectorized"
            );
            assert_eq!(
                prod_art.stats.autovec_reductions_vectorized,
                a_prod.stats.autovec_reductions_vectorized,
                "{name}: alpha variant must have identical autovec_reductions_vectorized"
            );
        }

        fs::write(dir.join(format!("{name}_prod.bin")), &prod_art.text_bytes).expect("write prod");
        fs::write(dir.join(format!("{name}_scalar.bin")), &scalar_art.text_bytes)
            .expect("write scalar");
        fs::write(dir.join(format!("{name}_reg.bin")), &reg_art.text_bytes).expect("write reg");
        fs::write(dir.join(format!("{name}.so")), &prod_art.elf_bytes).expect("write so");

        parsed_progs.push(prog);
    }

    // Build deterministic edge-case suite verified directly against `eval_store_world_ssa`.
    struct EvalCase {
        kid: u32,
        ctx: Vec<u8>,
        io: Vec<u8>,
        a2: u64,
        a3: u64,
        exp_ret: u64,
    }

    let run_eval = |kid: usize, ctx: &[u8], io: &[u8], a2: u64, a3: u64| -> u64 {
        const CTX_BASE: u64 = 0x10_0000;
        const IO_BASE: u64 = 0x20_0000;
        let mut mem = BTreeMap::new();
        for (i, &b) in ctx.iter().enumerate() {
            mem.insert(CTX_BASE + i as u64, b);
        }
        for (i, &b) in io.iter().enumerate() {
            mem.insert(IO_BASE + i as u64, b);
        }
        eval_store_world_ssa(&parsed_progs[kid], [CTX_BASE, IO_BASE, a2, a3], &mut mem)
            .unwrap_or_else(|e| panic!("eval_store_world_ssa kid={kid} a2={a2} a3={a3}: {e}"))
    };

    let edge_lens: &[usize] = &[
        0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 95, 96, 97, 127, 128, 129, 255,
        256, 300,
    ];
    let mut eval_cases: Vec<EvalCase> = Vec::new();
    let mut rng_st = 0x517CC1B727220A95u64;
    let mut next_u64 = || -> u64 {
        rng_st ^= rng_st << 13;
        rng_st ^= rng_st >> 7;
        rng_st ^= rng_st << 17;
        rng_st
    };

    // literal_find eval cases (needle len 1, 2, 8, 17, 64; match at 0, mid, end, no match; bad op/len)
    for &len in edge_lens {
        for mode in 0..4usize {
            let mut io = vec![0u8; len];
            for b in &mut io {
                *b = b'a' + ((next_u64() as u8) & 7);
            }
            let nlen = match mode {
                0 => 1usize,
                1 => 2usize,
                2 => 8usize,
                _ => 17usize,
            };
            let mut ctx = vec![0u8; 72];
            ctx[0..8].copy_from_slice(&(nlen as u64).to_le_bytes());
            if len >= nlen && mode != 3 {
                let pos = match mode {
                    0 => 0,
                    1 => len - nlen,
                    _ => (len - nlen) / 2,
                };
                ctx[8..8 + nlen].copy_from_slice(&io[pos..pos + nlen]);
            } else {
                for slot in &mut ctx[8..8 + nlen] {
                    *slot = b'Z';
                }
            }
            let exp_ret = run_eval(0, &ctx, &io, 1, len as u64);
            eval_cases.push(EvalCase {
                kid: 0,
                ctx,
                io,
                a2: 1,
                a3: len as u64,
                exp_ret,
            });
        }
    }
    // literal_find negative-control edge cases (bad op, nlen=0, nlen=65, len=65537)
    for (op, nlen, len) in [(0u64, 4u64, 32u64), (1, 0, 32), (1, 65, 32), (1, 4, 65537)] {
        let mut ctx = vec![0u8; 72];
        ctx[0..8].copy_from_slice(&nlen.to_le_bytes());
        let io = vec![b'a'; 32];
        let exp_ret = run_eval(0, &ctx, &io, op, len);
        eval_cases.push(EvalCase {
            kid: 0,
            ctx,
            io,
            a2: op,
            a3: len,
            exp_ret,
        });
    }

    // Synthetic loops eval cases across all edge lengths (hit at 0, mid, end, no match)
    for kid in 1..5usize {
        for &len in edge_lens {
            for mode in 0..4usize {
                let mut ctx = vec![0u8; 16];
                let mut io = vec![0u8; len];
                for b in &mut io {
                    *b = (next_u64() as u8) & 0x7F;
                }
                let mut a2 = next_u64();
                match kid {
                    1 | 2 => {
                        let needle = match mode {
                            0 if len > 0 => {
                                io[0] = 0xE1;
                                0xE1u8
                            }
                            1 if len > 0 => {
                                io[len - 1] = 0xE2;
                                0xE2u8
                            }
                            2 if len > 0 => {
                                io[len / 2] = 0xE3;
                                0xE3u8
                            }
                            _ => 0xE4u8,
                        };
                        ctx[0] = needle;
                        if kid == 2 {
                            a2 = u64::from(needle) | 0xAB00;
                        }
                    }
                    3 => {
                        let (b0, b1) = (0xC1u8, 0xC2u8);
                        if len >= 2 && mode < 3 {
                            let pos = match mode {
                                0 => 0,
                                1 => len - 2,
                                _ => (len - 1) / 2,
                            };
                            // Scatter b0 decoys before pos to stress pair verification
                            if pos > 0 {
                                io[pos - 1] = b0;
                            }
                            io[pos] = b0;
                            io[pos + 1] = b1;
                        } else if len > 0 {
                            io[len - 1] = b0;
                        }
                        ctx[0] = b0;
                        ctx[1] = b1;
                    }
                    _ => {
                        if mode == 0 {
                            a2 = u64::MAX - 5;
                        }
                    }
                }
                let exp_ret = run_eval(kid, &ctx, &io, a2, len as u64);
                eval_cases.push(EvalCase {
                    kid: kid as u32,
                    ctx,
                    io,
                    a2,
                    a3: len as u64,
                    exp_ret,
                });
            }
        }
    }

    let eval_cases_path = dir.join("eval_cases.bin");
    let mut eblob = Vec::new();
    eblob.extend_from_slice(&(eval_cases.len() as u32).to_le_bytes());
    for ec in &eval_cases {
        eblob.extend_from_slice(&ec.kid.to_le_bytes());
        eblob.extend_from_slice(&(ec.ctx.len() as u32).to_le_bytes());
        eblob.extend_from_slice(&(ec.io.len() as u32).to_le_bytes());
        eblob.extend_from_slice(&ec.a2.to_le_bytes());
        eblob.extend_from_slice(&ec.a3.to_le_bytes());
        eblob.extend_from_slice(&ec.exp_ret.to_le_bytes());
        eblob.extend_from_slice(&ec.ctx);
        eblob.extend_from_slice(&ec.io);
    }
    fs::write(&eval_cases_path, &eblob).expect("write eval_cases.bin");

    let tramp_s = dir.join("tramp.S");
    let harness_c = dir.join("parity_harness.c");
    let harness_exe = dir.join("parity_harness");
    fs::write(&tramp_s, ABI_TRAMPOLINE_ASM).expect("write tramp.S");
    fs::write(&harness_c, AUTOVEC_PARITY_HARNESS_C).expect("write parity_harness.c");

    let cc = find_c_compiler();
    let build = Command::new(&cc)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-o"])
        .arg(&harness_exe)
        .arg(&harness_c)
        .arg(&tramp_s)
        .arg("-ldl")
        .output()
        .expect("compile parity_harness");
    assert!(
        build.status.success(),
        "parity_harness compile failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&harness_exe)
        .arg(&dir)
        .arg(&eval_cases_path)
        .output()
        .expect("run parity_harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    eprintln!("autovec parity stdout: {stdout}");
    if !stderr.is_empty() {
        eprintln!("autovec parity stderr: {stderr}");
    }
    assert!(
        run.status.success(),
        "live PROT_NONE autovec parity harness failed! stdout={stdout}\nstderr={stderr}"
    );
    assert!(
        stdout.contains("mismatches=0 clobbers=0"),
        "expected 0 mismatches & 0 clobbers, got: {stdout}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// ============================================================================
// Test 3: Part 5 — 64 KiB Benchmark (SCALAR vs PRODUCTION, taskset -c 2)
// ============================================================================

#[test]
fn autovec_64k_benchmark_scalar_vs_production() {
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let lit_src = fs::read_to_string(root.join("kernels/search/literal_find.nssa"))
        .expect("read literal_find.nssa");

    let kernels: [(&str, &str); 5] = [
        ("literal_find", &lit_src),
        ("synth_scan_if_break", SYNTH_BYTE_SCAN_IF_BREAK),
        ("synth_scan_direct_break", SYNTH_BYTE_SCAN_DIRECT),
        ("synth_pair_scan", SYNTH_BYTE_PAIR_SCAN),
        ("synth_byte_sum", SYNTH_BYTE_SUM),
    ];

    let dir = work_dir("bench");
    let mut text_sizes: Vec<(usize, usize, usize, usize)> = Vec::new();
    for (name, src) in kernels {
        let prog = parse_store_world_ssa(src, &reg).expect("parse bench kernel");
        let (sc, _) = compile_store_world_fast_opts(&prog, FastCodegenOptions::SCALAR)
            .expect("compile scalar");
        let (pr, _) = compile_store_world_fast_opts(&prog, FastCodegenOptions::PRODUCTION)
            .expect("compile prod");
        fs::write(dir.join(format!("{name}_scalar.bin")), &sc.text_bytes).expect("write sc");
        fs::write(dir.join(format!("{name}_prod.bin")), &pr.text_bytes).expect("write pr");
        text_sizes.push((
            sc.text_len,
            pr.text_len,
            pr.stats.autovec_loops_vectorized,
            pr.stats.autovec_reductions_vectorized,
        ));
    }

    let bench_c = dir.join("bench_harness.c");
    let bench_exe = dir.join("bench_harness");
    fs::write(&bench_c, BENCH_HARNESS_C).expect("write bench_harness.c");

    let cc = find_c_compiler();
    let build = Command::new(&cc)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-o"])
        .arg(&bench_exe)
        .arg(&bench_c)
        .output()
        .expect("compile bench_harness");
    assert!(
        build.status.success(),
        "bench_harness compile failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );

    let pinned = taskset_available();
    let run = if pinned {
        Command::new("taskset")
            .args(["-c", "2"])
            .arg(&bench_exe)
            .arg(&dir)
            .output()
            .expect("run taskset bench_harness")
    } else {
        Command::new(&bench_exe)
            .arg(&dir)
            .output()
            .expect("run bench_harness")
    };
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "bench_harness failed! stdout={stdout}\nstderr={stderr}"
    );

    eprintln!();
    eprintln!(
        "=== 64 KiB Haystack Throughput Benchmark (SCALAR vs PRODUCTION, pinned={pinned}) ==="
    );
    eprintln!(
        "{:<26} | {:>10} | {:>10} | {:>10} | {:>10} | {:>8} | {:>13} | {:>10}",
        "Kernel",
        "Scalar ns",
        "Prod ns",
        "Scalar GB/s",
        "Prod GB/s",
        "Speedup",
        "Text (sc/pr)",
        "Autovec"
    );
    eprintln!("{}", "-".repeat(114));

    let mut row_idx = 0usize;
    for line in stdout.lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() == 6 && parts[0] == "BENCH_ROW" {
            let name = parts[1];
            let ns_sc: f64 = parts[2].parse().expect("ns_sc");
            let ns_pr: f64 = parts[3].parse().expect("ns_pr");
            let gbps_sc: f64 = parts[4].parse().expect("gbps_sc");
            let gbps_pr: f64 = parts[5].parse().expect("gbps_pr");
            let speedup = if gbps_sc > 0.0 { gbps_pr / gbps_sc } else { 0.0 };
            let (sc_b, pr_b, av_l, av_r) = text_sizes[row_idx];
            eprintln!(
                "{:<26} | {:>10.1} | {:>10.1} | {:>10.2} | {:>10.2} | {:>7.2}x | {:>5}/{:>5} B | L={} R={}",
                name, ns_sc, ns_pr, gbps_sc, gbps_pr, speedup, sc_b, pr_b, av_l, av_r
            );
            assert!(
                gbps_pr >= gbps_sc * 0.9,
                "{name}: PRODUCTION ({gbps_pr:.2} GB/s) must be >= 0.9x SCALAR ({gbps_sc:.2} GB/s)"
            );
            row_idx += 1;
        }
    }
    assert_eq!(row_idx, 5, "expected 5 benchmark rows, got:\n{stdout}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn autovec_soundness_negative_controls_p0_regressions() {
    // Regression 1a (P0-1 byte-scan): loop-varying `break_if` referencing `iter_slot` (`i >= 10`).
    // Haystack is only 10 bytes flush against a PROT_NONE guard page while `n = 128`: AVX2 MUST NOT run.
    const P0_1_ITER_BREAK: &str = r#"
@pre readable_const 0 16
@pre readable_slice 1 3 65536
fn p0_1_iter_break(buf.u8 %ctx, buf.u8 %io, %unused: i64, %n: i64) -> i64 {
  %c0 = const 0
  %c10 = const 10
  %needle = buf.load.u8 %ctx, %c0
  let mut %found = -1
  for %i in 0..%n {
    %stop = i64.uge %i, %c10
    break_if %stop
    %b = buf.load.u8 %io, %i
    %eq = i64.eq %b, %needle
    if %eq {
      %found = copy %i
    } else {
    }
    %hit = i64.ge %found, %c0
    break_if %hit
  }
  ret %found
}
"#;

    // Regression 1b (P0-1 SWAR-scan): loop-varying `break_if` referencing cursor `p >= 16`.
    const P0_1_SWAR_CURSOR_BREAK: &str = r#"
@pre readable_const 0 16
@pre readable_slice 1 3 65536
fn p0_1_swar_cursor_break(buf.u8 %ctx, buf.u8 %io, %unused: i64, %n: i64) -> i64 {
  %c0 = const 0
  %c8 = const 8
  %c16 = const 16
  %ones = const 72340172838076673
  %lo7 = const 9187201950435737471
  %all = const -1
  %needle = buf.load.u8 %ctx, %c0
  %bcast = i64.mul %needle, %ones
  let mut %p = 0
  let mut %found = -1
  for %it in 0..%n {
    %stop = i64.uge %p, %c16
    break_if %stop
    %w = buf.load.u64 %io, %p
    %x = i64.xor %w, %bcast
    %a = i64.and %x, %lo7
    %s = i64.add %a, %lo7
    %o = i64.or %s, %x
    %q = i64.or %o, %lo7
    %z = i64.xor %q, %all
    %any = i64.ne %z, %c0
    if %any {
      %found = copy %p
    } else {
    }
    %p = i64.add %p, %c8
  }
  ret %found
}
"#;

    // Regression 2 (P0-2): nested `if eq1 { if eq2 { found = i } }; break_if eq1`.
    // Scalar stops at first `b0 == n0` even when `b1 != n1` (leaving `found = -1`),
    // whereas widening to 2-stream AVX2 `vpand` would skip past it to a later `(n0, n1)` pair!
    const P0_2_NESTED_IF_WEAK_BREAK: &str = r#"
@pre readable_const 0 16
@pre readable_slice 1 3 65536
fn p0_2_nested_weak_break(buf.u8 %ctx, buf.u8 %io, %unused: i64, %n: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %n0 = buf.load.u8 %ctx, %c0
  %n1 = buf.load.u8 %ctx, %c1
  let mut %found = -1
  %ok = i64.uge %n, %c1
  if %ok {
    %lim = i64.sub %n, %c1
    for %i in 0..%lim {
      %b0 = buf.load.u8 %io, %i
      %i1 = i64.add %i, %c1
      %b1 = buf.load.u8 %io, %i1
      %eq0 = i64.eq %b0, %n0
      %eq1 = i64.eq %b1, %n1
      if %eq0 {
        if %eq1 {
          %found = copy %i
        } else {
        }
      } else {
      }
      break_if %eq0
    }
  } else {
  }
  ret %found
}
"#;

    // Regression 3 (P0-3): SWAR `o ^ -1` WITHOUT `| 0x7F7F..7F`.
    // When `x[i] = 0x01` (non-match), `o[i] = 0x81`, so `z[i] = ~0x81 = 0x7E != 0` triggers `then_body`!
    const P0_3_SWAR_NO_LO7_MASK: &str = r#"
@pre readable_const 0 16
@pre readable_slice 1 3 65536
fn p0_3_swar_no_lo7(buf.u8 %ctx, buf.u8 %io, %unused: i64, %n: i64) -> i64 {
  %c0 = const 0
  %c3 = const 3
  %c8 = const 8
  %ones = const 72340172838076673
  %lo7 = const 9187201950435737471
  %all = const -1
  %needle = buf.load.u8 %ctx, %c0
  %bcast = i64.mul %needle, %ones
  %words = i64.shr %n, %c3
  let mut %p = 0
  let mut %hits = 0
  for %it in 0..%words {
    %w = buf.load.u64 %io, %p
    %x = i64.xor %w, %bcast
    %a = i64.and %x, %lo7
    %s = i64.add %a, %lo7
    %o = i64.or %s, %x
    %z = i64.xor %o, %all
    %any = i64.ne %z, %c0
    if %any {
      %hits = i64.add %hits, %c8
    } else {
    }
    %p = i64.add %p, %c8
  }
  ret %hits
}
"#;

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let cases: [(&str, &str, Vec<u8>, Vec<u8>, i64); 4] = [
        (
            "p0_1_iter_break",
            P0_1_ITER_BREAK,
            vec![0x5Au8; 16],
            vec![0x11u8; 10],
            128,
        ),
        (
            "p0_1_swar_cursor_break",
            P0_1_SWAR_CURSOR_BREAK,
            vec![0x5Au8; 16],
            vec![0x11u8; 16],
            16,
        ),
        (
            "p0_2_nested_weak_break",
            P0_2_NESTED_IF_WEAK_BREAK,
            {
                let mut c = vec![0u8; 16];
                c[0] = b'A';
                c[1] = b'B';
                c
            },
            {
                let mut h = vec![b'.'; 96];
                h[5] = b'A';
                h[6] = b'X';
                h[50] = b'A';
                h[51] = b'B';
                h
            },
            96,
        ),
        (
            "p0_3_swar_no_lo7",
            P0_3_SWAR_NO_LO7_MASK,
            vec![0x40u8; 16],
            vec![0x41u8; 64],
            64,
        ),
    ];

    let dir = work_dir("p0_regressions");
    let tramp_s = dir.join("tramp.S");
    let harness_c = dir.join("p0_harness.c");
    let harness_exe = dir.join("p0_harness");
    fs::write(&tramp_s, ABI_TRAMPOLINE_ASM).expect("write tramp.S");
    fs::write(
        &harness_c,
        r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

extern int64_t call_abi_checked(
    void *fn_ptr, void *a0, void *a1, int64_t a2, int64_t a3, uint64_t *abi_err_out);

static uint8_t *load_rx(const char *path, size_t *out_sz) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    size_t pages = ((size_t)sz + 4095) & ~(size_t)4095;
    if (pages == 0) pages = 4096;
    uint8_t *m = mmap(NULL, pages + 8192, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) { perror("mmap rx"); exit(2); }
    if (mprotect(m + 4096, pages, PROT_READ | PROT_WRITE) != 0) { perror("mprotect rw"); exit(2); }
    if (fread(m + 4096, 1, (size_t)sz, f) != (size_t)sz) { perror("fread"); exit(2); }
    fclose(f);
    if (mprotect(m + 4096, pages, PROT_READ | PROT_EXEC) != 0) { perror("mprotect rx"); exit(2); }
    *out_sz = pages + 8192;
    return m + 4096;
}

static uint8_t *read_all(const char *path, size_t *out_sz) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *p = malloc(sz > 0 ? (size_t)sz : 1);
    if (!p) exit(2);
    if (sz > 0 && fread(p, 1, (size_t)sz, f) != (size_t)sz) exit(2);
    fclose(f);
    *out_sz = (size_t)sz;
    return p;
}

int main(int argc, char **argv) {
    if (argc != 6) return 2;
    size_t rx_sz = 0, ctx_sz = 0, io_sz = 0;
    uint8_t *code = load_rx(argv[1], &rx_sz);
    uint8_t *ctx_raw = read_all(argv[2], &ctx_sz);
    uint8_t *io_raw = read_all(argv[3], &io_sz);
    int64_t arg3 = strtoll(argv[4], NULL, 10);
    int64_t expected = strtoll(argv[5], NULL, 10);

    // Place BOTH ctx and io flush against a trailing PROT_NONE guard page!
    uint8_t *ctx_m = mmap(NULL, 12288, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *io_m = mmap(NULL, 12288, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (ctx_m == MAP_FAILED || io_m == MAP_FAILED) exit(2);
    if (mprotect(ctx_m + 4096, 4096, PROT_READ | PROT_WRITE) != 0) exit(2);
    if (mprotect(io_m + 4096, 4096, PROT_READ | PROT_WRITE) != 0) exit(2);
    uint8_t *ctx_ptr = ctx_m + 8192 - ctx_sz;
    uint8_t *io_ptr = io_m + 8192 - io_sz;
    if (ctx_sz > 0) memcpy(ctx_ptr, ctx_raw, ctx_sz);
    if (io_sz > 0) memcpy(io_ptr, io_raw, io_sz);

    uint64_t abi_err = 0;
    int64_t got = call_abi_checked(code, ctx_ptr, io_ptr, 0, arg3, &abi_err);
    if (abi_err != 0 || got != expected) {
        fprintf(stderr, "P0_REGRESSION_FAIL got=%lld expected=%lld abi_err=%llu\n",
                (long long)got, (long long)expected, (unsigned long long)abi_err);
        return 1;
    }
    munmap(ctx_m, 12288);
    munmap(io_m, 12288);
    munmap(code - 4096, rx_sz);
    free(ctx_raw);
    free(io_raw);
    return 0;
}
"#,
    )
    .expect("write p0_harness.c");

    let cc = find_c_compiler();
    let cc_out = Command::new(&cc)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-o"])
        .arg(&harness_exe)
        .arg(&harness_c)
        .arg(&tramp_s)
        .output()
        .expect("compile p0_harness");
    assert!(
        cc_out.status.success(),
        "p0_harness compile failed:\n{}",
        String::from_utf8_lossy(&cc_out.stderr)
    );

    for (name, src, ctx_bytes, io_bytes, arg3) in &cases {
        let prog = parse_store_world_ssa(src, &reg).unwrap_or_else(|e| panic!("parse {name}: {e}"));
        let (art, _) = compile_store_world_fast_opts(&prog, FastCodegenOptions::PRODUCTION)
            .unwrap_or_else(|e| panic!("compile {name}: {e}"));
        assert_eq!(
            art.stats.autovec_loops_vectorized, 0,
            "{name}: non-vectorizable loop MUST NOT be auto-vectorized (soundness regression)"
        );

        let ctx_base: u64 = 0x1000;
        let io_base: u64 = 0x10_000;
        let mut mem: BTreeMap<u64, u8> = BTreeMap::new();
        for (i, &b) in ctx_bytes.iter().enumerate() {
            mem.insert(ctx_base + i as u64, b);
        }
        for (i, &b) in io_bytes.iter().enumerate() {
            mem.insert(io_base + i as u64, b);
        }
        let expected = eval_store_world_ssa(&prog, [ctx_base, io_base, 0, *arg3 as u64], &mut mem)
            .unwrap_or_else(|e| panic!("eval {name}: {e}")) as i64;

        let bin_p = dir.join(format!("{name}.bin"));
        let ctx_p = dir.join(format!("{name}.ctx"));
        let io_p = dir.join(format!("{name}.io"));
        fs::write(&bin_p, &art.text_bytes).expect("write bin");
        fs::write(&ctx_p, ctx_bytes).expect("write ctx");
        fs::write(&io_p, io_bytes).expect("write io");

        let run = Command::new(&harness_exe)
            .arg(&bin_p)
            .arg(&ctx_p)
            .arg(&io_p)
            .arg(arg3.to_string())
            .arg(expected.to_string())
            .output()
            .expect("run p0_harness");
        assert!(
            run.status.success(),
            "{name}: live PROT_NONE parity failed (status={}):\n{}",
            run.status,
            String::from_utf8_lossy(&run.stderr)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
