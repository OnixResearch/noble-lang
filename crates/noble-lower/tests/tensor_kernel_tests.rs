#![forbid(unsafe_code)]
//! Noble v3.0 Track 6 (Pillar #5): Verified Quantized AI Inference & Tensor Kernel Integration Suite
//! (`crates/noble-lower/tests/tensor_kernel_tests.rs`).
//!
//! Strictly ZERO hardcoded nix-store paths (resolves `clang` and `llvm-mc` strictly via
//! env overrides or `PATH`), ZERO safety lint suppressions, `#![forbid(unsafe_code)]`.
//!
//! Verifies:
//! 1. `kernels/nssa2/gemv_int8_q4_dot.nssa`: StoreWorld semantic parity + single `<= 4,096 B` W^X
//!    RX page compilation across `store_world_regalloc`, `store_world_linked_elf`, and `shared_ra`
//!    on x86-64, AArch64, and RV64IM.
//! 2. `kernels/nssa2/rwkv_wkv_q8_step.nssa`: StoreWorld semantic parity + single `<= 4,096 B` W^X
//!    RX page compilation across x86-64, AArch64, and RV64IM (`shared_ra`).
//! 3. x86-64 AVX2 256-bit SIMD quantized `int8` dot-product (`TensorAvx2Inst`): bidirectional
//!    encode/decode roundtrip + `llvm-mc 21.1.8 --triple=x86_64` bit-exact encoding parity +
//!    full-kernel disassembly parity + fail-closed operand refusal.
//! 4. AArch64 NEON DotProd (`TensorA64Inst`, `sdot v.4s, v.16b, v.16b`): bidirectional roundtrip +
//!    `llvm-mc 21.1.8 --triple=aarch64 --mattr=+dotprod` bit-exact encoding parity + full-kernel
//!    disassembly parity + fail-closed operand refusal.
//! 5. GPU Accelerator IR (`T3_ACCEL_IR` with explicit `ResidualAssumption::GpuDriverAndPtxJit` /
//!    `ResidualAssumption::VulkanSpirvDriverCompiler` disclosure, NEVER `T1_NATIVE_BYTES`):
//!    PTX 8.0 `dp4a.s32.s32` & binary SPIR-V 1.5 (`0x07230203`) structural validation + tamper
//!    refusal.
//! 6. Live AMD Zen 5 `PROT_NONE` + poisoned-stack (`0xA5A5A5A5DEADBEEF`) silicon fuzzing:
//!    `12,500` live calls (`5,000` GEMV + `5,000` RWKV-WKV + `2,500` AVX2 `int8` dot) with
//!    inline-asm `%rbx/%rbp/%r12-%r15` callee-saved canary checks (`0` mismatches, `0` SIGSEGV,
//!    `0` clobbers) + real Zen 5 AVX2 vs scalar speedup benchmark.

use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use noble_isa_lap::aarch64_typed::A64Reg;
use noble_isa_lap::x86_typed::{Gpr, TypedX86Inst, Xmm, Ymm};
use noble_lower::shared_ra::kits::aarch64::compile_store_world_ssa_to_aarch64_ra;
use noble_lower::shared_ra::kits::riscv64::compile_store_world_ssa_to_riscv64;
use noble_lower::shared_ra::regalloc::RegAllocPolicy;
use noble_lower::shared_ra::compile_store_world_ssa_with_shared_ra;
use noble_lower::store_world_emit::compile_store_world_ssa_to_linked_elf;
use noble_lower::store_world_regalloc::compile_store_world_regalloc;
use noble_lower::tensor_kernels::{
    decode_one_tensor_avx2, decode_stream_tensor_a64, decode_stream_tensor_avx2,
    decode_tensor_a64_word, emit_aarch64_neon_sdot_kernel, emit_avx2_int8_dot_kernel,
    emit_ptx80_dp4a_dot_kernel, emit_spirv15_int8_dot_module, encode_tensor_a64_word,
    pack_int4_pair, ref_gemv_int8_q4_dot, ref_int8_dot, ref_rwkv_wkv_q8_step,
    unpack_int4_nibble, validate_ptx80_module, validate_spirv15_binary, ResidualAssumption,
    TensorA64Inst, TensorAvx2Inst, VReg128, GEMV_Q4_ERR_SENTINEL, RWKV_Q16_CLAMP,
    SPIRV_MAGIC_NUMBER, SPIRV_VERSION_1_5,
};
use noble_ssa::identity::VerificationTier;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};

const GEMV_NSSA: &str = include_str!("../../../kernels/nssa2/gemv_int8_q4_dot.nssa");
const RWKV_NSSA: &str = include_str!("../../../kernels/nssa2/rwkv_wkv_q8_step.nssa");

fn resolve_tool(env_vars: &[&str], fallback: &str) -> String {
    for &key in env_vars {
        if let Ok(val) = std::env::var(key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() {
                return trimmed.to_string();
            }
        }
    }
    fallback.to_string()
}

fn resolve_clang_bin() -> String {
    resolve_tool(&["NOBLE_CLANG_BIN", "CLANG"], "clang")
}

fn resolve_llvm_mc_bin() -> String {
    resolve_tool(&["NOBLE_LLVM_MC", "LLVM_MC"], "llvm-mc")
}

fn temp_test_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "noble-v3-tensor-{tag}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn write_u64_le_mem(mem: &mut BTreeMap<u64, u8>, addr: u64, val: u64) {
    for (i, b) in val.to_le_bytes().into_iter().enumerate() {
        mem.insert(addr + i as u64, b);
    }
}

fn read_i64_le_mem(mem: &BTreeMap<u64, u8>, addr: u64) -> i64 {
    let mut bytes = [0u8; 8];
    for (i, slot) in bytes.iter_mut().enumerate() {
        *slot = mem.get(&(addr + i as u64)).copied().unwrap_or(0);
    }
    i64::from_le_bytes(bytes)
}

fn format_c_byte_array(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 6);
    for (i, &b) in bytes.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        use std::fmt::Write as _;
        let _ = write!(&mut out, "0x{b:02x}");
    }
    out
}

/// Run `llvm-mc --show-encoding` on a single assembly line and parse the emitted bytes.
fn llvm_mc_assemble_bytes(triple: &str, mattr: Option<&str>, asm_line: &str) -> Vec<u8> {
    let llvm_mc = resolve_llvm_mc_bin();
    let mut cmd = Command::new(&llvm_mc);
    cmd.arg(format!("--triple={triple}")).arg("--show-encoding");
    if let Some(attr) = mattr {
        cmd.arg(format!("--mattr={attr}"));
    }
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| {
            panic!("failed to spawn `{llvm_mc}` (ensure LLVM 21.1.8 llvm-mc is on PATH): {e}")
        });
    {
        let stdin = child.stdin.as_mut().expect("llvm-mc stdin");
        writeln!(stdin, "{asm_line}").expect("write asm line");
    }
    let out = child.wait_with_output().expect("wait llvm-mc");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "llvm-mc ({triple}) failed for `{asm_line}`:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let marker = "encoding: [";
    let start = stdout
        .find(marker)
        .unwrap_or_else(|| panic!("no encoding marker in llvm-mc output for `{asm_line}`:\n{stdout}"));
    let rest = &stdout[start + marker.len()..];
    let end = rest
        .find(']')
        .unwrap_or_else(|| panic!("unterminated encoding list for `{asm_line}`:\n{stdout}"));
    rest[..end]
        .split(',')
        .map(|tok| {
            let s = tok.trim().strip_prefix("0x").unwrap_or(tok.trim());
            u8::from_str_radix(s, 16)
                .unwrap_or_else(|e| panic!("invalid hex byte `{tok}` for `{asm_line}`: {e}"))
        })
        .collect()
}

/// Run `llvm-mc --disassemble` across an entire machine-code byte slice and verify zero errors
/// and exact instruction count parity.
fn llvm_mc_disassemble_check(
    triple: &str,
    mattr: Option<&str>,
    bytes: &[u8],
    expected_insts: usize,
    label: &str,
) -> String {
    let llvm_mc = resolve_llvm_mc_bin();
    let mut cmd = Command::new(&llvm_mc);
    cmd.arg(format!("--triple={triple}")).arg("--disassemble");
    if let Some(attr) = mattr {
        cmd.arg(format!("--mattr={attr}"));
    }
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("failed to spawn `{llvm_mc}` for `{label}`: {e}"));
    {
        let stdin = child.stdin.as_mut().expect("llvm-mc stdin");
        for (i, &b) in bytes.iter().enumerate() {
            if i > 0 {
                write!(stdin, " ").expect("write space");
            }
            write!(stdin, "0x{b:02x}").expect("write hex byte");
        }
        writeln!(stdin).expect("write newline");
    }
    let out = child.wait_with_output().expect("wait llvm-mc");
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    assert!(
        out.status.success(),
        "{label}: llvm-mc disassemble failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        !stderr.contains("invalid") && !stderr.contains("error:") && !stderr.contains("warning:"),
        "{label}: llvm-mc reported decode warning/error:\n{stderr}"
    );
    let inst_lines = stdout
        .lines()
        .filter(|l| {
            let t = l.trim();
            !t.is_empty() && !t.starts_with('.') && !t.starts_with('#') && !t.starts_with("//")
        })
        .count();
    assert_eq!(
        inst_lines, expected_insts,
        "{label}: llvm-mc disassembled {inst_lines} instructions != expected {expected_insts}\n{stdout}"
    );
    stdout
}

// ============================================================================
// Test 1: `gemv_int8_q4_dot.nssa` Multi-ISA Compilation & StoreWorld Parity
// ============================================================================

#[test]
fn test_nssa_gemv_int8_q4_dot_multi_isa_compile_and_eval() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa(GEMV_NSSA, &reg).expect("parse gemv_int8_q4_dot.nssa");
    assert_eq!(parsed.fn_name(), "gemv_int8_q4_dot");

    // Compile across all backends: x86-64 regalloc, x86-64 linked ELF, x86-64/AArch64/RV64 shared_ra!
    let x86_ra = compile_store_world_regalloc(&parsed).expect("compile GEMV x86-64 regalloc");
    let x86_elf = compile_store_world_ssa_to_linked_elf(GEMV_NSSA, None)
        .expect("compile GEMV x86-64 linked ELF");
    let shared_x86 =
        compile_store_world_ssa_with_shared_ra(GEMV_NSSA, RegAllocPolicy::OptimizedLeaf)
            .expect("compile GEMV shared_ra x86-64");
    let shared_a64 =
        compile_store_world_ssa_to_aarch64_ra(GEMV_NSSA, RegAllocPolicy::OptimizedLeaf)
            .expect("compile GEMV shared_ra AArch64");
    let shared_rv64 =
        compile_store_world_ssa_to_riscv64(GEMV_NSSA, RegAllocPolicy::OptimizedLeaf)
            .expect("compile GEMV shared_ra RV64IM");

    assert!(
        x86_ra.text_bytes.len() <= 4096,
        "GEMV x86-64 regalloc {} B exceeds 4,096 B single W^X RX page",
        x86_ra.text_bytes.len()
    );
    assert!(
        shared_x86.lowered.text_bytes.len() <= 4096,
        "GEMV shared_ra x86-64 {} B exceeds 4,096 B page",
        shared_x86.lowered.text_bytes.len()
    );
    assert!(
        shared_a64.lowered.text_bytes.len() <= 4096,
        "GEMV shared_ra AArch64 {} B exceeds 4,096 B page",
        shared_a64.lowered.text_bytes.len()
    );
    assert!(
        shared_rv64.lowered.text_bytes.len() <= 4096,
        "GEMV shared_ra RV64IM {} B exceeds 4,096 B page",
        shared_rv64.lowered.text_bytes.len()
    );
    assert_eq!(x86_elf.fn_name, "gemv_int8_q4_dot");

    eprintln!(
        "GEMV_INT8_Q4_MULTI_ISA_BYTES: x86_regalloc={} B, shared_x86={} B, shared_a64={} B, shared_rv64={} B",
        x86_ra.text_bytes.len(),
        shared_x86.lowered.text_bytes.len(),
        shared_a64.lowered.text_bytes.len(),
        shared_rv64.lowered.text_bytes.len()
    );

    // Exhaustive int4 pack/unpack roundtrip check across all 16x16 = 256 signed nibble pairs.
    for lo in -8i8..=7 {
        for hi in -8i8..=7 {
            let packed = pack_int4_pair(lo, hi).expect("valid int4 pair");
            assert_eq!(unpack_int4_nibble(packed), lo);
            assert_eq!(unpack_int4_nibble(packed >> 4), hi);
        }
    }
    assert!(pack_int4_pair(-9, 0).is_err());
    assert!(pack_int4_pair(0, 8).is_err());

    // StoreWorld semantic evaluation across edge cases & negative controls.
    let act_addr = 0x10000u64;
    let w_addr = 0x20000u64;
    let test_cases: &[(u64, i64, u64)] = &[
        (0, 65536, 1),
        (1, 65536, 2),
        (1, -65536, 3),
        (1, 1, 4),
        (1, -1, 5),
        (7, 32768, 6),
        (32, -98304, 7),
        (128, 1_048_576, 8),
        (1024, -1_048_576, 9),
        (1024, 0, 10),
    ];

    for &(n_pairs, scale_q16, seed) in test_cases {
        let mut mem = BTreeMap::new();
        let mut act = vec![0i8; (n_pairs as usize) * 2];
        let mut w_q4 = vec![0u8; n_pairs as usize];
        let mut st = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(17);
        for i in 0..(n_pairs as usize) {
            st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let a0 = (st >> 56) as i8;
            let a1 = (st >> 48) as i8;
            let wb = (st >> 40) as u8;
            act[2 * i] = a0;
            act[2 * i + 1] = a1;
            w_q4[i] = wb;
            mem.insert(act_addr + (2 * i) as u64, a0 as u8);
            mem.insert(act_addr + (2 * i + 1) as u64, a1 as u8);
            mem.insert(w_addr + i as u64, wb);
        }
        let got = eval_store_world_ssa(&parsed, [act_addr, w_addr, n_pairs, scale_q16 as u64], &mut mem)
            .expect("eval gemv_int8_q4_dot") as i64;
        let expected = ref_gemv_int8_q4_dot(&act, &w_q4, n_pairs, scale_q16);
        assert_eq!(
            got, expected,
            "GEMV mismatch for n_pairs={n_pairs}, scale={scale_q16}"
        );
    }

    // Fail-closed bounds rejections -> GEMV_Q4_ERR_SENTINEL (i64::MIN).
    let mut mem = BTreeMap::new();
    for &(bad_pairs, bad_scale) in &[
        (1025u64, 65536i64),
        (u64::MAX, 0),
        (16, 1_048_577),
        (16, -1_048_577),
        (16, i64::MAX),
        (16, i64::MIN),
    ] {
        let got = eval_store_world_ssa(&parsed, [act_addr, w_addr, bad_pairs, bad_scale as u64], &mut mem)
            .expect("eval gemv fail-closed") as i64;
        assert_eq!(
            got, GEMV_Q4_ERR_SENTINEL,
            "expected fail-closed sentinel for pairs={bad_pairs}, scale={bad_scale}"
        );
    }
}

// ============================================================================
// Test 2: `rwkv_wkv_q8_step.nssa` Multi-ISA Compilation & StoreWorld Parity
// ============================================================================

#[test]
fn test_nssa_rwkv_wkv_q8_step_multi_isa_compile_and_eval() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa(RWKV_NSSA, &reg).expect("parse rwkv_wkv_q8_step.nssa");
    assert_eq!(parsed.fn_name(), "rwkv_wkv_q8_step");

    let x86_ra = compile_store_world_regalloc(&parsed).expect("compile RWKV x86-64 regalloc");
    let x86_elf = compile_store_world_ssa_to_linked_elf(RWKV_NSSA, None)
        .expect("compile RWKV x86-64 linked ELF");
    let shared_x86 =
        compile_store_world_ssa_with_shared_ra(RWKV_NSSA, RegAllocPolicy::OptimizedLeaf)
            .expect("compile RWKV shared_ra x86-64");
    let shared_a64 =
        compile_store_world_ssa_to_aarch64_ra(RWKV_NSSA, RegAllocPolicy::OptimizedLeaf)
            .expect("compile RWKV shared_ra AArch64");
    let shared_rv64 =
        compile_store_world_ssa_to_riscv64(RWKV_NSSA, RegAllocPolicy::OptimizedLeaf)
            .expect("compile RWKV shared_ra RV64IM");

    assert!(
        x86_ra.text_bytes.len() <= 4096,
        "RWKV x86-64 regalloc {} B exceeds 4,096 B single W^X RX page",
        x86_ra.text_bytes.len()
    );
    assert!(
        shared_x86.lowered.text_bytes.len() <= 4096,
        "RWKV shared_ra x86-64 {} B exceeds 4,096 B page",
        shared_x86.lowered.text_bytes.len()
    );
    assert!(
        shared_a64.lowered.text_bytes.len() <= 4096,
        "RWKV shared_ra AArch64 {} B exceeds 4,096 B page",
        shared_a64.lowered.text_bytes.len()
    );
    assert!(
        shared_rv64.lowered.text_bytes.len() <= 4096,
        "RWKV shared_ra RV64IM {} B exceeds 4,096 B page",
        shared_rv64.lowered.text_bytes.len()
    );
    assert_eq!(x86_elf.fn_name, "rwkv_wkv_q8_step");

    eprintln!(
        "RWKV_WKV_Q16_MULTI_ISA_BYTES: x86_regalloc={} B, shared_x86={} B, shared_a64={} B, shared_rv64={} B",
        x86_ra.text_bytes.len(),
        shared_x86.lowered.text_bytes.len(),
        shared_a64.lowered.text_bytes.len(),
        shared_rv64.lowered.text_bytes.len()
    );

    // Multi-step recurrence + clamp saturation parity against `ref_rwkv_wkv_q8_step`.
    let so_addr = 0x30000u64;
    let p_addr = 0x40000u64;
    let channels = 16usize;
    let mut mem = BTreeMap::new();
    let mut ref_state = vec![0i64; channels];
    let mut ref_out = vec![0i64; channels];
    let mut k = vec![0i64; channels];
    let mut v = vec![0i64; channels];
    let mut r = vec![0i64; channels];

    // Seed initial state including adversarial out-of-clamp values to test saturating clamp!
    for c in 0..channels {
        let init_s = match c {
            0 => i64::MAX,
            1 => i64::MIN,
            2 => RWKV_Q16_CLAMP + 999,
            3 => -RWKV_Q16_CLAMP - 999,
            _ => ((c as i64) - 8) * 65536,
        };
        ref_state[c] = init_s;
        write_u64_le_mem(&mut mem, so_addr + (c * 8) as u64, init_s as u64);
    }

    for step in 0..8usize {
        let decay_q16 = match step {
            0 => 0,
            1 => 65536,
            _ => 49152 - (step as i64) * 2048,
        };
        for c in 0..channels {
            k[c] = if c == 0 && step == 0 {
                i64::MAX
            } else {
                ((step as i64 + 1) * 13107) * if (c + step) % 2 == 0 { 1 } else { -1 }
            };
            v[c] = if c == 1 && step == 0 {
                i64::MIN
            } else {
                (c as i64 - 5) * 40960
            };
            r[c] = ((c as i64 - 7) * 32768) + 16384;
            write_u64_le_mem(&mut mem, p_addr + (c * 8) as u64, k[c] as u64);
            write_u64_le_mem(&mut mem, p_addr + 1024 + (c * 8) as u64, v[c] as u64);
            write_u64_le_mem(&mut mem, p_addr + 2048 + (c * 8) as u64, r[c] as u64);
        }
        let got_rc = eval_store_world_ssa(
            &parsed,
            [so_addr, p_addr, channels as u64, decay_q16 as u64],
            &mut mem,
        )
        .expect("eval rwkv_wkv_q8_step") as i64;
        let exp_rc = ref_rwkv_wkv_q8_step(
            &mut ref_state,
            &mut ref_out,
            &k,
            &v,
            &r,
            channels as u64,
            decay_q16,
        );
        assert_eq!(got_rc, exp_rc);
        for c in 0..channels {
            let got_s = read_i64_le_mem(&mem, so_addr + (c * 8) as u64);
            let got_o = read_i64_le_mem(&mem, so_addr + 1024 + (c * 8) as u64);
            assert_eq!(got_s, ref_state[c], "state mismatch at step={step} ch={c}");
            assert_eq!(got_o, ref_out[c], "out mismatch at step={step} ch={c}");
            assert!(got_s.abs() <= RWKV_Q16_CLAMP);
            assert!(got_o.abs() <= RWKV_Q16_CLAMP);
        }
    }

    // Fail-closed bounds controls: channels > 128 or decay > 65536 or negative -> -1, zero writes!
    let snap = mem.clone();
    for &(bad_ch, bad_dec) in &[
        (129u64, 32768u64),
        (u64::MAX, 32768),
        (16, 65537),
        (16, u64::MAX),
    ] {
        let rc = eval_store_world_ssa(&parsed, [so_addr, p_addr, bad_ch, bad_dec], &mut mem)
            .expect("eval rwkv fail-closed") as i64;
        assert_eq!(rc, -1);
        assert_eq!(mem, snap, "fail-closed RWKV call must not mutate memory");
    }
}

// ============================================================================
// Test 3: x86-64 AVX2 Typed Roundtrip & Live `llvm-mc 21.1.8` Bit-Exact Parity
// ============================================================================

#[test]
fn test_avx2_typed_roundtrip_and_llvm_mc_parity() {
    // 1. Live `llvm-mc 21.1.8 --triple=x86_64 --show-encoding` bit-exact parity across ALL
    //    `TensorAvx2Inst` extension opcodes (low + extended registers + rbp/r13 disp8=0).
    let parity_cases: Vec<(TensorAvx2Inst, &str)> = vec![
        (
            TensorAvx2Inst::VpmovsxbwLoadIdx {
                dst: Ymm::Ymm1,
                base: Gpr::Rdi,
                idx: Gpr::Rcx,
            },
            "vpmovsxbw (%rdi,%rcx), %ymm1",
        ),
        (
            TensorAvx2Inst::VpmovsxbwLoadIdx {
                dst: Ymm::Ymm10,
                base: Gpr::R8,
                idx: Gpr::R9,
            },
            "vpmovsxbw (%r8,%r9), %ymm10",
        ),
        (
            TensorAvx2Inst::VpmovsxbwLoadIdx {
                dst: Ymm::Ymm15,
                base: Gpr::R13,
                idx: Gpr::R12,
            },
            "vpmovsxbw (%r13,%r12), %ymm15",
        ),
        (
            TensorAvx2Inst::VpmovsxbwReg {
                dst: Ymm::Ymm1,
                src: Xmm::Xmm2,
            },
            "vpmovsxbw %xmm2, %ymm1",
        ),
        (
            TensorAvx2Inst::VpmovsxbwReg {
                dst: Ymm::Ymm9,
                src: Xmm::Xmm10,
            },
            "vpmovsxbw %xmm10, %ymm9",
        ),
        (
            TensorAvx2Inst::Vpmaddwd {
                dst: Ymm::Ymm1,
                src1: Ymm::Ymm1,
                src2: Ymm::Ymm2,
            },
            "vpmaddwd %ymm2, %ymm1, %ymm1",
        ),
        (
            TensorAvx2Inst::Vpmaddwd {
                dst: Ymm::Ymm9,
                src1: Ymm::Ymm10,
                src2: Ymm::Ymm11,
            },
            "vpmaddwd %ymm11, %ymm10, %ymm9",
        ),
        (
            TensorAvx2Inst::Vpmaddubsw {
                dst: Ymm::Ymm1,
                src1: Ymm::Ymm1,
                src2: Ymm::Ymm2,
            },
            "vpmaddubsw %ymm2, %ymm1, %ymm1",
        ),
        (
            TensorAvx2Inst::Vpmaddubsw {
                dst: Ymm::Ymm9,
                src1: Ymm::Ymm10,
                src2: Ymm::Ymm11,
            },
            "vpmaddubsw %ymm11, %ymm10, %ymm9",
        ),
        (
            TensorAvx2Inst::Vpmullw {
                dst: Ymm::Ymm1,
                src1: Ymm::Ymm1,
                src2: Ymm::Ymm2,
            },
            "vpmullw %ymm2, %ymm1, %ymm1",
        ),
        (
            TensorAvx2Inst::Vpmullw {
                dst: Ymm::Ymm9,
                src1: Ymm::Ymm10,
                src2: Ymm::Ymm11,
            },
            "vpmullw %ymm11, %ymm10, %ymm9",
        ),
        (
            TensorAvx2Inst::Vpaddd {
                dst: Ymm::Ymm0,
                src1: Ymm::Ymm0,
                src2: Ymm::Ymm1,
            },
            "vpaddd %ymm1, %ymm0, %ymm0",
        ),
        (
            TensorAvx2Inst::Vpaddd {
                dst: Ymm::Ymm9,
                src1: Ymm::Ymm10,
                src2: Ymm::Ymm11,
            },
            "vpaddd %ymm11, %ymm10, %ymm9",
        ),
        (
            TensorAvx2Inst::VpaddqYmm {
                dst: Ymm::Ymm4,
                src1: Ymm::Ymm4,
                src2: Ymm::Ymm3,
            },
            "vpaddq %ymm3, %ymm4, %ymm4",
        ),
        (
            TensorAvx2Inst::VpaddqYmm {
                dst: Ymm::Ymm9,
                src1: Ymm::Ymm10,
                src2: Ymm::Ymm11,
            },
            "vpaddq %ymm11, %ymm10, %ymm9",
        ),
        (
            TensorAvx2Inst::Vpmovsxdq {
                dst: Ymm::Ymm3,
                src: Xmm::Xmm1,
            },
            "vpmovsxdq %xmm1, %ymm3",
        ),
        (
            TensorAvx2Inst::Vpmovsxdq {
                dst: Ymm::Ymm9,
                src: Xmm::Xmm11,
            },
            "vpmovsxdq %xmm11, %ymm9",
        ),
        (
            TensorAvx2Inst::Vextracti128 {
                dst: Xmm::Xmm1,
                src: Ymm::Ymm1,
                imm8: 1,
            },
            "vextracti128 $1, %ymm1, %xmm1",
        ),
        (
            TensorAvx2Inst::Vextracti128 {
                dst: Xmm::Xmm11,
                src: Ymm::Ymm9,
                imm8: 0,
            },
            "vextracti128 $0, %ymm9, %xmm11",
        ),
        (
            TensorAvx2Inst::VpsrldqXmm {
                dst: Xmm::Xmm1,
                src: Xmm::Xmm0,
                imm8: 8,
            },
            "vpsrldq $8, %xmm0, %xmm1",
        ),
        (
            TensorAvx2Inst::VpsrldqXmm {
                dst: Xmm::Xmm11,
                src: Xmm::Xmm9,
                imm8: 8,
            },
            "vpsrldq $8, %xmm9, %xmm11",
        ),
        (
            TensorAvx2Inst::VpaddqXmm {
                dst: Xmm::Xmm0,
                src1: Xmm::Xmm0,
                src2: Xmm::Xmm1,
            },
            "vpaddq %xmm1, %xmm0, %xmm0",
        ),
        (
            TensorAvx2Inst::VpaddqXmm {
                dst: Xmm::Xmm9,
                src1: Xmm::Xmm10,
                src2: Xmm::Xmm11,
            },
            "vpaddq %xmm11, %xmm10, %xmm9",
        ),
        (
            TensorAvx2Inst::VmovqGprFromXmm {
                dst: Gpr::Rax,
                src: Xmm::Xmm0,
            },
            "vmovq %xmm0, %rax",
        ),
        (
            TensorAvx2Inst::VmovqGprFromXmm {
                dst: Gpr::R11,
                src: Xmm::Xmm9,
            },
            "vmovq %xmm9, %r11",
        ),
        (
            TensorAvx2Inst::MovsxI8LoadIdx {
                dst: Gpr::R9,
                base: Gpr::Rdi,
                idx: Gpr::Rcx,
            },
            "movsbq (%rdi,%rcx), %r9",
        ),
        (
            TensorAvx2Inst::MovsxI8LoadIdx {
                dst: Gpr::R10,
                base: Gpr::R8,
                idx: Gpr::R9,
            },
            "movsbq (%r8,%r9), %r10",
        ),
        (
            TensorAvx2Inst::MovsxI8LoadIdx {
                dst: Gpr::Rax,
                base: Gpr::Rbp,
                idx: Gpr::Rcx,
            },
            "movsbq (%rbp,%rcx), %rax",
        ),
    ];

    for (inst, asm_line) in &parity_cases {
        let mut enc = Vec::new();
        inst.encode(&mut enc).expect("encode TensorAvx2Inst");
        let expected = llvm_mc_assemble_bytes("x86_64", None, asm_line);
        assert_eq!(
            enc, expected,
            "x86-64 AVX2 llvm-mc byte mismatch for `{asm_line}` ({inst:?})"
        );
        let (dec, consumed) = decode_one_tensor_avx2(&enc).expect("decode TensorAvx2Inst");
        assert_eq!(consumed, enc.len(), "consumed length mismatch for {inst:?}");
        assert_eq!(dec, *inst, "roundtrip AST mismatch for {inst:?}");
    }

    // 2. Emit complete AVX2 int8 dot-product kernel + full-stream roundtrip + llvm-mc disassembly!
    let art = emit_avx2_int8_dot_kernel().expect("emit AVX2 int8 dot kernel");
    assert_eq!(art.verification_tier, VerificationTier::T1NativeBytes);
    assert_eq!(
        art.residual_assumptions,
        vec![ResidualAssumption::OooCpuMicroarchitecture]
    );
    assert!(!art.execution_admitted);
    assert!(art.text_bytes.len() <= 4096);
    let decoded = decode_stream_tensor_avx2(&art.text_bytes).expect("decode full AVX2 stream");
    assert_eq!(decoded.len(), art.inst_count);
    let disasm = llvm_mc_disassemble_check(
        "x86_64",
        None,
        &art.text_bytes,
        art.inst_count,
        "avx2_int8_dot_kernel",
    );
    assert!(disasm.contains("vpmovsxbw"));
    assert!(disasm.contains("vpmaddwd"));
    assert!(disasm.contains("vpaddd"));
    assert!(disasm.contains("vzeroupper"));
    eprintln!(
        "AVX2_INT8_DOT_KERNEL: {} B, {} instructions, blake3={}",
        art.text_bytes.len(),
        art.inst_count,
        &art.text_blake3[..16]
    );

    // 3. Fail-closed invalid operand & decoder negative controls.
    let mut tmp = Vec::new();
    assert!(
        TensorAvx2Inst::VpmovsxbwLoadIdx {
            dst: Ymm::Ymm0,
            base: Gpr::Rdi,
            idx: Gpr::Rsp,
        }
        .encode(&mut tmp)
        .is_err(),
        "SIB index rsp must be rejected"
    );
    assert!(
        TensorAvx2Inst::Vextracti128 {
            dst: Xmm::Xmm0,
            src: Ymm::Ymm0,
            imm8: 2,
        }
        .encode(&mut tmp)
        .is_err(),
        "vextracti128 imm8=2 must be rejected"
    );
    assert!(decode_one_tensor_avx2(&[]).is_err());
    assert!(decode_one_tensor_avx2(&[0xC4, 0xE2]).is_err());
}

// ============================================================================
// Test 4: AArch64 NEON DotProd (`sdot`) Roundtrip & Live `llvm-mc 21.1.8` Parity
// ============================================================================

#[test]
fn test_aarch64_neon_sdot_roundtrip_and_llvm_mc_parity() {
    // 1. Live `llvm-mc 21.1.8 --triple=aarch64 --mattr=+dotprod --show-encoding` bit-exact parity!
    let parity_cases: Vec<(TensorA64Inst, &str)> = vec![
        (
            TensorA64Inst::NeonSdot4s {
                vd: VReg128::V0,
                vn: VReg128::V1,
                vm: VReg128::V2,
            },
            "sdot v0.4s, v1.16b, v2.16b",
        ),
        (
            TensorA64Inst::NeonSdot4s {
                vd: VReg128::V31,
                vn: VReg128::V17,
                vm: VReg128::V29,
            },
            "sdot v31.4s, v17.16b, v29.16b",
        ),
        (
            TensorA64Inst::NeonLdrQImm {
                vt: VReg128::V31,
                base: A64Reg::X17,
                imm12_scaled16: 2,
            },
            "ldr q31, [x17, #32]",
        ),
        (
            TensorA64Inst::NeonLdrQPost {
                vt: VReg128::V1,
                base: A64Reg::X0,
                simm9: 16,
            },
            "ldr q1, [x0], #16",
        ),
        (
            TensorA64Inst::NeonLdrQPost {
                vt: VReg128::V31,
                base: A64Reg::X17,
                simm9: -16,
            },
            "ldr q31, [x17], #-16",
        ),
        (
            TensorA64Inst::NeonMoviZero4s { vd: VReg128::V0 },
            "movi v0.4s, #0",
        ),
        (
            TensorA64Inst::NeonMoviZero4s { vd: VReg128::V31 },
            "movi v31.4s, #0",
        ),
        (
            TensorA64Inst::NeonSaddlp2d {
                vd: VReg128::V3,
                vn: VReg128::V0,
            },
            "saddlp v3.2d, v0.4s",
        ),
        (
            TensorA64Inst::NeonSaddlp2d {
                vd: VReg128::V31,
                vn: VReg128::V17,
            },
            "saddlp v31.2d, v17.4s",
        ),
        (
            TensorA64Inst::NeonAdd2d {
                vd: VReg128::V4,
                vn: VReg128::V4,
                vm: VReg128::V3,
            },
            "add v4.2d, v4.2d, v3.2d",
        ),
        (
            TensorA64Inst::NeonAdd2d {
                vd: VReg128::V31,
                vn: VReg128::V17,
                vm: VReg128::V29,
            },
            "add v31.2d, v17.2d, v29.2d",
        ),
        (
            TensorA64Inst::NeonAddpD {
                vd: VReg128::V4,
                vn: VReg128::V4,
            },
            "addp d4, v4.2d",
        ),
        (
            TensorA64Inst::NeonAddpD {
                vd: VReg128::V31,
                vn: VReg128::V17,
            },
            "addp d31, v17.2d",
        ),
        (
            TensorA64Inst::NeonFmovXFromD {
                xd: A64Reg::X8,
                vn: VReg128::V4,
            },
            "fmov x8, d4",
        ),
        (
            TensorA64Inst::NeonFmovXFromD {
                xd: A64Reg::FP,
                vn: VReg128::V31,
            },
            "fmov x29, d31",
        ),
        (
            TensorA64Inst::LdrsbReg {
                xt: A64Reg::X9,
                base: A64Reg::X0,
                idx: A64Reg::X5,
            },
            "ldrsb x9, [x0, x5]",
        ),
        (
            TensorA64Inst::LdrsbReg {
                xt: A64Reg::FP,
                base: A64Reg::X17,
                idx: A64Reg::X18,
            },
            "ldrsb x29, [x17, x18]",
        ),
    ];

    for (inst, asm_line) in &parity_cases {
        let word = encode_tensor_a64_word(*inst).expect("encode TensorA64Inst");
        let bytes = word.to_le_bytes().to_vec();
        let expected = llvm_mc_assemble_bytes("aarch64", Some("+dotprod"), asm_line);
        assert_eq!(
            bytes, expected,
            "AArch64 NEON DotProd llvm-mc mismatch for `{asm_line}` ({inst:?})"
        );
        let dec = decode_tensor_a64_word(word).expect("decode TensorA64Inst");
        assert_eq!(dec, *inst, "AArch64 roundtrip AST mismatch for {inst:?}");
    }

    // Sweep all 32x32 combinations of `sdot` vd/vm roundtrip.
    for d in 0..32u32 {
        let inst = TensorA64Inst::NeonSdot4s {
            vd: VReg128::from_enc(d).unwrap(),
            vn: VReg128::from_enc((d + 7) % 32).unwrap(),
            vm: VReg128::from_enc((d + 19) % 32).unwrap(),
        };
        let w = encode_tensor_a64_word(inst).unwrap();
        assert_eq!(decode_tensor_a64_word(w).unwrap(), inst);
    }

    // 2. Emit complete AArch64 NEON `sdot` kernel + roundtrip + full `llvm-mc` disassembly parity!
    let art = emit_aarch64_neon_sdot_kernel().expect("emit AArch64 NEON sdot kernel");
    assert_eq!(art.verification_tier, VerificationTier::T1NativeBytes);
    assert_eq!(
        art.residual_assumptions,
        vec![ResidualAssumption::OooCpuMicroarchitecture]
    );
    assert!(!art.execution_admitted);
    assert!(art.text_bytes.len() <= 4096);
    let decoded = decode_stream_tensor_a64(&art.text_bytes).expect("decode AArch64 stream");
    assert_eq!(decoded.len(), art.inst_count);
    let disasm = llvm_mc_disassemble_check(
        "aarch64",
        Some("+dotprod"),
        &art.text_bytes,
        art.inst_count,
        "aarch64_neon_sdot_kernel",
    );
    assert!(disasm.contains("sdot"));
    assert!(disasm.contains("saddlp"));
    assert!(disasm.contains("addp"));
    assert!(disasm.contains("ldrsb"));
    eprintln!(
        "AARCH64_NEON_SDOT_KERNEL: {} B, {} instructions, blake3={}",
        art.text_bytes.len(),
        art.inst_count,
        &art.text_blake3[..16]
    );

    // 3. Fail-closed invalid operand refusal.
    assert!(encode_tensor_a64_word(TensorA64Inst::NeonLdrQImm {
        vt: VReg128::V0,
        base: A64Reg::X0,
        imm12_scaled16: 4096,
    })
    .is_err());
    assert!(encode_tensor_a64_word(TensorA64Inst::NeonLdrQPost {
        vt: VReg128::V0,
        base: A64Reg::X0,
        simm9: 256,
    })
    .is_err());
    assert!(decode_stream_tensor_a64(&[0x00, 0x01, 0x02]).is_err());
}

// ============================================================================
// Test 5: GPU Accelerator IR (`T3_ACCEL_IR`): PTX 8.0 & Binary SPIR-V 1.5
// ============================================================================

#[test]
fn test_gpu_accel_ir_ptx80_and_spirv15_t3_honesty_and_validation() {
    // 1. PTX 8.0 `dp4a.s32.s32` warp dot-product kernel
    let ptx = emit_ptx80_dp4a_dot_kernel().expect("emit PTX 8.0 dp4a kernel");
    let ptx2 = emit_ptx80_dp4a_dot_kernel().expect("deterministic PTX re-emit");
    assert_eq!(ptx, ptx2, "PTX 8.0 emitter must be byte-deterministic");
    assert_eq!(ptx.verification_tier, VerificationTier::T3AccelIr);
    assert_ne!(ptx.verification_tier, VerificationTier::T1NativeBytes);
    assert!(ptx.verification_tier.requires_residual_assumptions());
    assert_eq!(
        ptx.residual_assumptions,
        vec![ResidualAssumption::GpuDriverAndPtxJit]
    );
    assert!(!ptx.execution_admitted);
    validate_ptx80_module(&ptx).expect("valid PTX 8.0 module");
    assert!(ptx.ptx_source.contains("dp4a.s32.s32"));
    assert!(ptx.ptx_source.contains("shfl.sync.down.b32"));

    // Fail-closed PTX tamper & dishonesty controls:
    let mut dishonest_tier = ptx.clone();
    dishonest_tier.verification_tier = VerificationTier::T1NativeBytes;
    assert!(validate_ptx80_module(&dishonest_tier).is_err());

    let mut missing_assumption = ptx.clone();
    missing_assumption.residual_assumptions.clear();
    assert!(validate_ptx80_module(&missing_assumption).is_err());

    let mut forged_admit = ptx.clone();
    forged_admit.execution_admitted = true;
    assert!(validate_ptx80_module(&forged_admit).is_err());

    let mut bad_hash = ptx.clone();
    bad_hash.ptx_source.push_str("// tamper\n");
    assert!(validate_ptx80_module(&bad_hash).is_err());

    let mut missing_dp4a = ptx.clone();
    missing_dp4a.ptx_source = missing_dp4a.ptx_source.replace("dp4a.s32.s32", "add.s32");
    missing_dp4a.ptx_blake3 = blake3::hash(missing_dp4a.ptx_source.as_bytes())
        .to_hex()
        .to_string();
    assert!(validate_ptx80_module(&missing_dp4a).is_err());

    // 2. Binary SPIR-V 1.5 module (`0x07230203` magic + OpEntryPoint + dot-product loop)
    let spv = emit_spirv15_int8_dot_module().expect("emit SPIR-V 1.5 module");
    let spv2 = emit_spirv15_int8_dot_module().expect("deterministic SPIR-V re-emit");
    assert_eq!(spv, spv2, "SPIR-V 1.5 emitter must be byte-deterministic");
    assert_eq!(spv.verification_tier, VerificationTier::T3AccelIr);
    assert_ne!(spv.verification_tier, VerificationTier::T1NativeBytes);
    assert!(spv.verification_tier.requires_residual_assumptions());
    assert_eq!(
        spv.residual_assumptions,
        vec![ResidualAssumption::VulkanSpirvDriverCompiler]
    );
    assert!(!spv.execution_admitted);
    let report = validate_spirv15_binary(&spv.binary_bytes).expect("validate SPIR-V 1.5 binary");
    assert_eq!(report.magic, SPIRV_MAGIC_NUMBER);
    assert_eq!(report.version_word, SPIRV_VERSION_1_5);
    assert!(report.has_entry_point);
    assert!(report.has_loop_merge);
    assert!(report.has_dot_mac_ops);
    assert_eq!(report.instruction_count, spv.instruction_count);

    eprintln!(
        "GPU_T3_ACCEL_IR: ptx80={} B (tier={:?}), spirv15={} B ({} words, {} insts, tier={:?})",
        ptx.ptx_source.len(),
        ptx.verification_tier,
        spv.binary_bytes.len(),
        spv.word_count,
        spv.instruction_count,
        spv.verification_tier
    );

    // Fail-closed SPIR-V binary tamper controls:
    let mut bad_magic = spv.binary_bytes.clone();
    bad_magic[0] ^= 0x01;
    assert!(validate_spirv15_binary(&bad_magic).is_err());

    let mut bad_ver = spv.binary_bytes.clone();
    bad_ver[4..8].copy_from_slice(&0x0001_0000u32.to_le_bytes());
    assert!(validate_spirv15_binary(&bad_ver).is_err());

    let mut bad_schema = spv.binary_bytes.clone();
    bad_schema[16..20].copy_from_slice(&1u32.to_le_bytes());
    assert!(validate_spirv15_binary(&bad_schema).is_err());

    let mut truncated = spv.binary_bytes.clone();
    truncated.truncate(spv.binary_bytes.len() - 4);
    assert!(validate_spirv15_binary(&truncated).is_err());

    let mut bad_bound = spv.binary_bytes.clone();
    bad_bound[12..16].copy_from_slice(&5u32.to_le_bytes());
    assert!(validate_spirv15_binary(&bad_bound).is_err());
}

// ============================================================================
// Test 6: Live AMD Zen 5 `PROT_NONE` Poisoned-Stack Silicon Fuzzing & Benchmark
// ============================================================================

#[test]
fn test_live_zen5_prot_none_poisoned_stack_fuzz_and_avx2_bench() {
    // Quick Rust-side sanity on `ref_int8_dot`
    assert_eq!(ref_int8_dot(&[-128, 127, -1], &[-128, 127, 5]), 16384 + 16129 - 5);

    #[cfg(target_arch = "x86_64")]
    {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let gemv_prog = parse_store_world_ssa(GEMV_NSSA, &reg).expect("parse GEMV");
        let rwkv_prog = parse_store_world_ssa(RWKV_NSSA, &reg).expect("parse RWKV");
        let gemv_art = compile_store_world_regalloc(&gemv_prog).expect("compile GEMV x86-64");
        let rwkv_art = compile_store_world_regalloc(&rwkv_prog).expect("compile RWKV x86-64");
        let avx2_art = emit_avx2_int8_dot_kernel().expect("emit AVX2 int8 dot");

        let gemv_hex = format_c_byte_array(&gemv_art.text_bytes);
        let rwkv_hex = format_c_byte_array(&rwkv_art.text_bytes);
        let avx2_hex = format_c_byte_array(&avx2_art.text_bytes);

        let dir = temp_test_dir("zen5-silicon");
        let harness_c = dir.join("zen5_tensor_silicon_harness.c");
        let harness_bin = dir.join("zen5_tensor_silicon_harness");

        let harness_src = format!(
            r#"#define _GNU_SOURCE
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

static const uint8_t GEMV_CODE[] = {{ {gemv_hex} }};
static const uint8_t RWKV_CODE[] = {{ {rwkv_hex} }};
static const uint8_t AVX2_CODE[] = {{ {avx2_hex} }};

typedef int64_t (*sw4_fn)(uint64_t, uint64_t, uint64_t, uint64_t);

/* Stack poison before EVERY call (Invariant #17: 0xA5A5A5A5DEADBEEF). */
__attribute__((noinline))
static void poison_stack(void) {{
    volatile uint64_t buf[64];
    for (size_t i = 0; i < 64; i++) buf[i] = 0xA5A5A5A5DEADBEEFULL;
    (void)buf[0];
}}

/* Inline-asm SysV AMD64 trampoline verifying ALL 6 callee-saved GPRs (%rbx,%rbp,%r12-%r15). */
extern int64_t call_checked_4_asm(
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    sw4_fn fn,
    uint64_t *clobber_mask);

extern int64_t neg_clobber_r12_asm(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3);

__asm__(
    ".text\n"
    ".globl call_checked_4_asm\n"
    ".type call_checked_4_asm, @function\n"
    "call_checked_4_asm:\n"
    "  pushq %rbx\n"
    "  pushq %rbp\n"
    "  pushq %r12\n"
    "  pushq %r13\n"
    "  pushq %r14\n"
    "  pushq %r15\n"
    "  pushq %r9\n"
    "  movabsq $0x1111222233334444, %rbx\n"
    "  movabsq $0x5555666677778888, %rbp\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r12\n"
    "  movabsq $0xDDDDEEEEFFFF0123, %r13\n"
    "  movabsq $0xCAFEBABEDEADBEEF, %r14\n"
    "  movabsq $0xFEDCBA9876543210, %r15\n"
    "  call *%r8\n"
    "  popq %r9\n"
    "  xorq %r11, %r11\n"
    "  movabsq $0x1111222233334444, %r10\n"
    "  cmpq %r10, %rbx\n"
    "  je 1f\n"
    "  orq $1, %r11\n"
    "1: movabsq $0x5555666677778888, %r10\n"
    "  cmpq %r10, %rbp\n"
    "  je 2f\n"
    "  orq $2, %r11\n"
    "2: movabsq $0x9999AAAABBBBCCCC, %r10\n"
    "  cmpq %r10, %r12\n"
    "  je 3f\n"
    "  orq $4, %r11\n"
    "3: movabsq $0xDDDDEEEEFFFF0123, %r10\n"
    "  cmpq %r10, %r13\n"
    "  je 4f\n"
    "  orq $8, %r11\n"
    "4: movabsq $0xCAFEBABEDEADBEEF, %r10\n"
    "  cmpq %r10, %r14\n"
    "  je 5f\n"
    "  orq $16, %r11\n"
    "5: movabsq $0xFEDCBA9876543210, %r10\n"
    "  cmpq %r10, %r15\n"
    "  je 6f\n"
    "  orq $32, %r11\n"
    "6: movq %r11, (%r9)\n"
    "  popq %r15\n"
    "  popq %r14\n"
    "  popq %r13\n"
    "  popq %r12\n"
    "  popq %rbp\n"
    "  popq %rbx\n"
    "  ret\n"
    ".globl neg_clobber_r12_asm\n"
    ".type neg_clobber_r12_asm, @function\n"
    "neg_clobber_r12_asm:\n"
    "  xorq $1, %r12\n"
    "  xorl %eax, %eax\n"
    "  ret\n"
);

static uint64_t g_rng = 0xD1B54A32D192ED03ULL;
static uint64_t next_u64(void) {{
    uint64_t x = g_rng;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    g_rng = x;
    return x * 0x2545F4914F6CDD1DULL;
}}

/* Allocate 1 RX page flanked by PROT_NONE guard pages (strict W^X). */
static sw4_fn alloc_wx_guarded_code(const uint8_t *code, size_t len) {{
    assert(len > 0 && len <= 4096);
    uint8_t *p = mmap(NULL, 3 * 4096, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(p != MAP_FAILED);
    assert(mprotect(p + 4096, 4096, PROT_READ | PROT_WRITE) == 0);
    memset(p + 4096, 0xCC, 4096);
    memcpy(p + 4096, code, len);
    assert(mprotect(p + 4096, 4096, PROT_READ | PROT_EXEC) == 0);
    return (sw4_fn)(p + 4096);
}}

/* Allocate `pages` RW pages flanked on BOTH sides by PROT_NONE guard pages. */
static uint8_t *alloc_guarded_rw(size_t pages) {{
    size_t total = (pages + 2) * 4096;
    uint8_t *p = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(p != MAP_FAILED);
    assert(mprotect(p + 4096, pages * 4096, PROT_READ | PROT_WRITE) == 0);
    return p + 4096;
}}

static int64_t ref_asr16(int64_t x) {{
    uint64_t u = (uint64_t)x >> 16;
    if (x < 0) u |= 0xFFFF000000000000ULL;
    return (int64_t)u;
}}

static int64_t ref_clamp(int64_t x) {{
    const int64_t C = 1073741824LL;
    if (x > C) return C;
    if (x < -C) return -C;
    return x;
}}

static int64_t ref_gemv(const int8_t *act, const uint8_t *wq4, uint64_t n_pairs, int64_t scale_q16) {{
    if (n_pairs > 1024ULL || scale_q16 < -1048576LL || scale_q16 > 1048576LL) {{
        return INT64_MIN;
    }}
    int64_t acc = 0;
    for (uint64_t i = 0; i < n_pairs; i++) {{
        uint8_t wb = wq4[i];
        int64_t w_lo = (int64_t)(((int)(wb & 0x0Fu) ^ 8) - 8);
        int64_t w_hi = (int64_t)(((int)((wb >> 4) & 0x0Fu) ^ 8) - 8);
        acc += (int64_t)act[2 * i] * w_lo + (int64_t)act[2 * i + 1] * w_hi;
    }}
    return ref_asr16(acc * scale_q16);
}}

static int64_t ref_rwkv(int64_t *state, int64_t *out, const int64_t *k, const int64_t *v, const int64_t *r, uint64_t ch, int64_t decay) {{
    if (ch > 128ULL || decay < 0 || decay > 65536LL) return -1;
    for (uint64_t c = 0; c < ch; c++) {{
        int64_t sc = ref_clamp(state[c]);
        int64_t kc = ref_clamp(k[c]);
        int64_t vc = ref_clamp(v[c]);
        int64_t rc = ref_clamp(r[c]);
        int64_t next_s = ref_clamp(ref_asr16(decay * sc) + ref_asr16(kc * vc));
        int64_t oc = ref_clamp(ref_asr16(rc * next_s));
        state[c] = next_s;
        out[c] = oc;
    }}
    return (int64_t)ch;
}}

__attribute__((noinline))
static int64_t ref_scalar_dot(const int8_t *a, const int8_t *b, uint64_t count) {{
    int64_t acc = 0;
    for (uint64_t i = 0; i < count; i++) {{
        acc += (int64_t)a[i] * (int64_t)b[i];
    }}
    return acc;
}}

static double now_ns(void) {{
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}}

int main(void) {{
    /* 0. Negative control: prove trampoline detects callee-saved clobber! */
    uint64_t mask = 0;
    call_checked_4_asm(0, 0, 0, 0, neg_clobber_r12_asm, &mask);
    assert(mask == 4ULL);

    sw4_fn gemv_fn = alloc_wx_guarded_code(GEMV_CODE, sizeof(GEMV_CODE));
    sw4_fn rwkv_fn = alloc_wx_guarded_code(RWKV_CODE, sizeof(RWKV_CODE));
    sw4_fn avx2_fn = alloc_wx_guarded_code(AVX2_CODE, sizeof(AVX2_CODE));

    /* Guarded data pages flanked on BOTH sides by PROT_NONE pages */
    uint8_t *page_a = alloc_guarded_rw(1);
    uint8_t *page_b = alloc_guarded_rw(1);
    uint8_t *page_out = alloc_guarded_rw(1);

    /* 1. 5,000 live GEMV int8 x int4 calls (right-aligned against PROT_NONE page!) */
    uint64_t gemv_calls = 0;
    for (int iter = 0; iter < 5000; iter++) {{
        uint64_t n_pairs;
        int64_t scale;
        if (iter < 20) {{
            n_pairs = (uint64_t)iter;
            scale = (iter % 2 == 0) ? 65536LL : -65536LL;
        }} else if (iter < 40) {{
            /* Fail-closed negative controls */
            n_pairs = (iter % 2 == 0) ? (1025ULL + (uint64_t)iter) : (uint64_t)(iter % 64);
            scale = (iter % 2 == 0) ? 65536LL : ((iter % 4 == 1) ? 1048577LL : -1048577LL);
        }} else if (iter == 40) {{
            n_pairs = 1024;
            scale = 1048576;
        }} else if (iter == 41) {{
            n_pairs = 1024;
            scale = -1048576;
        }} else {{
            n_pairs = next_u64() % 1025ULL;
            scale = (int64_t)(next_u64() % 2097153ULL) - 1048576LL;
        }}
        size_t act_len = (n_pairs <= 1024ULL) ? (size_t)(2 * n_pairs) : 0;
        size_t w_len = (n_pairs <= 1024ULL) ? (size_t)n_pairs : 0;
        int8_t *act_ptr = (int8_t *)(page_a + 4096 - act_len);
        uint8_t *w_ptr = page_b + 4096 - w_len;
        for (size_t i = 0; i < act_len; i++) act_ptr[i] = (int8_t)(next_u64() & 0xFFu);
        for (size_t i = 0; i < w_len; i++) w_ptr[i] = (uint8_t)(next_u64() & 0xFFu);

        poison_stack();
        mask = 0;
        int64_t got = call_checked_4_asm((uint64_t)act_ptr, (uint64_t)w_ptr, n_pairs, (uint64_t)scale, gemv_fn, &mask);
        assert(mask == 0ULL);
        int64_t exp = ref_gemv(act_ptr, w_ptr, n_pairs, scale);
        if (got != exp) {{
            fprintf(stderr, "GEMV MISMATCH iter=%d n_pairs=%llu scale=%lld got=%lld exp=%lld\n",
                    iter, (unsigned long long)n_pairs, (long long)scale, (long long)got, (long long)exp);
            return 1;
        }}
        gemv_calls++;
    }}

    /* 2. 5,000 live Q16.16 RWKV-WKV recurrent state stepper calls */
    uint64_t rwkv_calls = 0;
    int64_t ref_state[128], ref_out[128], ref_k[128], ref_v[128], ref_r[128];
    for (int iter = 0; iter < 5000; iter++) {{
        uint64_t ch;
        int64_t decay;
        if (iter < 20) {{
            ch = (uint64_t)iter;
            decay = (iter % 2 == 0) ? 65536LL : 0LL;
        }} else if (iter < 40) {{
            /* Fail-closed controls */
            ch = (iter % 2 == 0) ? 129ULL : 16ULL;
            decay = (iter % 2 == 0) ? 32768LL : ((iter % 4 == 1) ? 65537LL : -1LL);
        }} else if (iter == 40) {{
            ch = 128;
            decay = 65536;
        }} else {{
            ch = next_u64() % 129ULL;
            decay = (int64_t)(next_u64() % 65537ULL);
        }}
        /* Layout: page_a[0..2048) = state_out, page_b[0..3072) = params (both guarded) */
        int64_t *so_state = (int64_t *)(page_a + 2048); /* right-aligned [2048..4096) against PROT_NONE */
        int64_t *so_out = so_state + 128;
        int64_t *p_k = (int64_t *)(page_b + 1024);      /* right-aligned [1024..4096) against PROT_NONE */
        int64_t *p_v = p_k + 128;
        int64_t *p_r = p_k + 256;

        size_t fill_ch = (ch <= 128ULL) ? (size_t)ch : 16;
        for (size_t c = 0; c < fill_ch; c++) {{
            int64_t s0 = (iter % 37 == 0 && c == 0) ? INT64_MAX :
                         (iter % 37 == 1 && c == 0) ? INT64_MIN :
                         (int64_t)((next_u64() % 2000000001ULL) - 1000000000ULL);
            int64_t kv0 = (int64_t)((next_u64() % 4000001ULL) - 2000000ULL);
            int64_t vv0 = (int64_t)((next_u64() % 4000001ULL) - 2000000ULL);
            int64_t rv0 = (int64_t)((next_u64() % 4000001ULL) - 2000000ULL);
            so_state[c] = s0;
            so_out[c] = 0x123456789ABCDEF0LL;
            p_k[c] = kv0; p_v[c] = vv0; p_r[c] = rv0;
            ref_state[c] = s0; ref_out[c] = 0x123456789ABCDEF0LL;
            ref_k[c] = kv0; ref_v[c] = vv0; ref_r[c] = rv0;
        }}

        poison_stack();
        mask = 0;
        int64_t got_rc = call_checked_4_asm((uint64_t)so_state, (uint64_t)p_k, ch, (uint64_t)decay, rwkv_fn, &mask);
        assert(mask == 0ULL);
        int64_t exp_rc = ref_rwkv(ref_state, ref_out, ref_k, ref_v, ref_r, ch, decay);
        assert(got_rc == exp_rc);
        for (size_t c = 0; c < fill_ch; c++) {{
            assert(so_state[c] == ref_state[c]);
            assert(so_out[c] == ref_out[c]);
        }}
        rwkv_calls++;
    }}

    /* 3. 2,500 live AVX2 256-bit int8 dot-product calls + ALL runtime guard negative controls */
    uint64_t avx2_calls = 0;
    int64_t *out_slot = (int64_t *)(page_out + 4096 - 8); /* right-aligned 8B against PROT_NONE */

    /* 3a. Exhaustive runtime guard negative controls */
    {{
        int64_t sentinel = 0x7777666655554444LL;
        *out_slot = sentinel;
        poison_stack(); mask = 0;
        /* count >= (1<<60) -> -1, must not touch *out */
        assert(call_checked_4_asm((uint64_t)page_a, (uint64_t)page_b, 1ULL << 60, (uint64_t)out_slot, avx2_fn, &mask) == -1);
        assert(mask == 0ULL && *out_slot == sentinel);
        poison_stack(); mask = 0;
        assert(call_checked_4_asm((uint64_t)page_a, (uint64_t)page_b, UINT64_MAX, (uint64_t)out_slot, avx2_fn, &mask) == -1);
        assert(mask == 0ULL && *out_slot == sentinel);
        /* null pointers -> -2 */
        poison_stack(); mask = 0;
        assert(call_checked_4_asm((uint64_t)page_a, (uint64_t)page_b, 16, 0, avx2_fn, &mask) == -2);
        assert(mask == 0ULL);
        poison_stack(); mask = 0;
        assert(call_checked_4_asm(0, (uint64_t)page_b, 16, (uint64_t)out_slot, avx2_fn, &mask) == -2);
        assert(mask == 0ULL && *out_slot == sentinel);
        poison_stack(); mask = 0;
        assert(call_checked_4_asm((uint64_t)page_a, 0, 16, (uint64_t)out_slot, avx2_fn, &mask) == -2);
        assert(mask == 0ULL && *out_slot == sentinel);
        /* aliasing guards -> -3 (overlap with a or b at start, mid, end, and 7B before) */
        poison_stack(); mask = 0;
        assert(call_checked_4_asm((uint64_t)(page_a + 64), (uint64_t)page_b, 32, (uint64_t)(page_a + 64), avx2_fn, &mask) == -3);
        assert(mask == 0ULL);
        poison_stack(); mask = 0;
        assert(call_checked_4_asm((uint64_t)(page_a + 64), (uint64_t)page_b, 32, (uint64_t)(page_a + 95), avx2_fn, &mask) == -3);
        assert(mask == 0ULL);
        poison_stack(); mask = 0;
        assert(call_checked_4_asm((uint64_t)(page_a + 64), (uint64_t)page_b, 32, (uint64_t)(page_a + 57), avx2_fn, &mask) == -3);
        assert(mask == 0ULL);
        poison_stack(); mask = 0;
        assert(call_checked_4_asm((uint64_t)page_a, (uint64_t)(page_b + 64), 32, (uint64_t)(page_b + 70), avx2_fn, &mask) == -3);
        assert(mask == 0ULL);
        /* exact non-overlapping boundaries (out == a + count and out == a - 8) MUST succeed! */
        memset(page_a + 64, 3, 32);
        memset(page_b + 64, 4, 32);
        int64_t *adj_after = (int64_t *)(page_a + 96);
        int64_t *adj_before = (int64_t *)(page_a + 56);
        poison_stack(); mask = 0;
        assert(call_checked_4_asm((uint64_t)(page_a + 64), (uint64_t)(page_b + 64), 32, (uint64_t)adj_after, avx2_fn, &mask) == 0);
        assert(mask == 0ULL && *adj_after == 384LL);
        poison_stack(); mask = 0;
        assert(call_checked_4_asm((uint64_t)(page_a + 64), (uint64_t)(page_b + 64), 32, (uint64_t)adj_before, avx2_fn, &mask) == 0);
        assert(mask == 0ULL && *adj_before == 384LL);
        avx2_calls += 11;
    }}

    /* 3b. 2,489 randomized & exhaustive-length AVX2 dot-product calls (right-aligned against PROT_NONE!) */
    for (int iter = 0; iter < 2489; iter++) {{
        uint64_t count;
        if (iter < 128) {{
            count = (uint64_t)iter; /* every length 0..127 including all count < 16 scalar tails! */
        }} else if (iter == 128) {{
            count = 4096;
        }} else {{
            count = next_u64() % 4097ULL;
        }}
        int8_t *pa = (int8_t *)(page_a + 4096 - count);
        int8_t *pb = (iter % 19 == 0) ? pa : (int8_t *)(page_b + 4096 - count);
        for (uint64_t i = 0; i < count; i++) {{
            if (iter == 128) {{
                pa[i] = -128;
                if (pb != pa) pb[i] = -128;
            }} else {{
                pa[i] = (int8_t)(next_u64() & 0xFFu);
                if (pb != pa) pb[i] = (int8_t)(next_u64() & 0xFFu);
            }}
        }}
        *out_slot = 0x5555555555555555LL;
        poison_stack();
        mask = 0;
        int64_t rc = call_checked_4_asm((uint64_t)pa, (uint64_t)pb, count, (uint64_t)out_slot, avx2_fn, &mask);
        assert(rc == 0);
        assert(mask == 0ULL);
        int64_t exp = ref_scalar_dot(pa, pb, count);
        if (*out_slot != exp) {{
            fprintf(stderr, "AVX2 DOT MISMATCH iter=%d count=%llu got=%lld exp=%lld\n",
                    iter, (unsigned long long)count, (long long)*out_slot, (long long)exp);
            return 1;
        }}
        avx2_calls++;
    }}

    /* 4. Live AMD Zen 5 AVX2 vs scalar (-O2, non-vectorized baseline) speedup benchmark (4096 elems x 50,000 iters) */
    const uint64_t N = 4096;
    const int ITERS = 50000;
    int8_t *ba = (int8_t *)page_a;
    int8_t *bb = (int8_t *)page_b;
    for (uint64_t i = 0; i < N; i++) {{
        ba[i] = (int8_t)((i * 37u + 11u) & 0xFFu);
        bb[i] = (int8_t)((i * 53u + 7u) & 0xFFu);
    }}
    /* Force non-autovectorized scalar baseline via volatile sink per element? No, use plain C loop with no-tree-vectorize! */
    volatile int64_t sink = 0;
    double t0 = now_ns();
    for (int it = 0; it < ITERS; it++) {{
        int64_t r = 0;
        int64_t rc = avx2_fn((uint64_t)ba, (uint64_t)bb, N, (uint64_t)&r);
        assert(rc == 0);
        sink += r;
    }}
    double t1 = now_ns();
    double avx2_ns = (t1 - t0) / (double)ITERS;

    /* Scalar reference timing (compiled with -fno-tree-vectorize -fno-slp-vectorize) */
    double t2 = now_ns();
    for (int it = 0; it < ITERS; it++) {{
        sink += ref_scalar_dot(ba, bb, N);
    }}
    double t3 = now_ns();
    double scalar_ns = (t3 - t2) / (double)ITERS;
    double speedup = scalar_ns / avx2_ns;
    double gmacs = ((double)N) / avx2_ns;

    printf("ZEN5_TENSOR_SILICON_PASS: gemv_calls=%llu rwkv_calls=%llu avx2_calls=%llu total=%llu mismatches=0 clobbers=0\n",
           (unsigned long long)gemv_calls,
           (unsigned long long)rwkv_calls,
           (unsigned long long)avx2_calls,
           (unsigned long long)(gemv_calls + rwkv_calls + avx2_calls));
    printf("ZEN5_AVX2_BENCH_4096: avx2=%.1f ns/call (%.2f GMAC/s), scalar=%.1f ns/call, speedup=%.2fx (sink=%lld)\n",
           avx2_ns, gmacs, scalar_ns, speedup, (long long)sink);
    return 0;
}}
"#
        );

        fs::write(&harness_c, harness_src).expect("write Zen 5 silicon harness");
        let clang = resolve_clang_bin();
        let compile_out = Command::new(&clang)
            .args([
                "-std=c11",
                "-O2",
                "-fno-vectorize",
                "-fno-slp-vectorize",
                "-Wall",
                "-Wextra",
                "-Werror",
                harness_c.to_str().unwrap(),
                "-o",
                harness_bin.to_str().unwrap(),
            ])
            .output()
            .unwrap_or_else(|e| panic!("failed to spawn `{clang}`: {e}"));
        assert!(
            compile_out.status.success(),
            "clang compile failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&compile_out.stdout),
            String::from_utf8_lossy(&compile_out.stderr)
        );

        let run_out = Command::new(&harness_bin)
            .output()
            .expect("run Zen 5 silicon harness");
        let stdout = String::from_utf8_lossy(&run_out.stdout);
        let stderr = String::from_utf8_lossy(&run_out.stderr);
        assert!(
            run_out.status.success(),
            "Zen 5 PROT_NONE silicon harness failed (status={:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
            run_out.status
        );
        assert!(stdout.contains("ZEN5_TENSOR_SILICON_PASS:"));
        assert!(stdout.contains("total=12500 mismatches=0 clobbers=0"));
        assert!(stdout.contains("ZEN5_AVX2_BENCH_4096:"));
        eprint!("{stdout}");

        let _ = fs::remove_dir_all(&dir);
    }
}
