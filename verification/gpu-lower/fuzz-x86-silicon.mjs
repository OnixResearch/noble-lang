#!/usr/bin/env bun
/**
 * GPU-HW-45C-1: Real x86_64 Silicon Differential Fuzzer vs Lean 4.35 `X86_64Sem.execX86Abi`
 *
 * Compiles a live C + inline-asm x86_64 execution harness via pinned Clang 21.1.8 that
 * maps raw machine-code byte sequences into `PROT_READ|PROT_WRITE|PROT_EXEC` memory via
 * `mmap`, initializes ALL 15 non-RSP GPRs (`RDI, RSI, RDX, RCX, RAX, R8..R11, RBX, RBP,
 * R12..R15`) + initial `RFLAGS` (`CF, ZF, SF, OF`), executes the raw bytes natively on
 * this live AMD x86_64 CPU, and captures exact post-execution `RAX, RBX, RBP, R12..R15`
 * and `RFLAGS` (`ZF, SF, OF, CF`).
 *
 * Cross-checks:
 * 1. >= 10,000 live-silicon vs Lean 4.35 `#eval` (`X86_64Sem.execX86Abi`) differential
 *    checks across EVERY major modeled instruction class AND real compiled LLVM 21 `-O3`
 *    functions from `crossover-corpus-100.json` — asserting 0 mismatches!
 * 2. Instruction decode offsets & byte lengths cross-checked against LLVM 21 `llvm-objdump -d`
 *    for EVERY unique snippet — asserting 0 decode-length mismatches!
 * 3. Intel SDM poison-flag verification (`imul` ZF/SF=none, shift/rotate count>1 OF=none,
 *    16-bit shift count>16 CF=none) AND fail-closed negative tests in Lean `#eval`!
 *
 * Writes `verification/gpu-lower/receipts/hw45c-silicon-fuzz-receipt.json`.
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const OBJDUMP_BIN = path.join(LLVM21_BIN, 'llvm-objdump');
const LEAN_BIN =
  process.env.NOBLE_LEAN_BIN ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';

const PROOF_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const CORPUS_PATH = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'crossover-corpus-100.json');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'hw45c-silicon-fuzz-receipt.json'
);

const MASK64 = 0xffffffffffffffffn;

function runCmd(bin, args, opts = {}) {
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 128 * 1024 * 1024,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
  };
}

function sha256File(p) {
  return crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
}

function getCpuModel() {
  try {
    const info = fs.readFileSync('/proc/cpuinfo', 'utf8');
    const m = info.match(/model name\s*:\s*(.+)/);
    return m ? m[1].trim() : os.cpus()?.[0]?.model || 'x86_64';
  } catch {
    return os.cpus()?.[0]?.model || 'x86_64';
  }
}

// Deterministic SplitMix64 PRNG for 100% reproducible fuzzing
class SplitMix64 {
  constructor(seed) {
    this.state = BigInt(seed) & MASK64;
  }
  next() {
    this.state = (this.state + 0x9e3779b97f4a7c15n) & MASK64;
    let z = this.state;
    z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & MASK64;
    z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & MASK64;
    return (z ^ (z >> 31n)) & MASK64;
  }
  pick(arr) {
    return arr[Number(this.next() % BigInt(arr.length))];
  }
}

const EDGE_VALUES_64 = [
  0n,
  1n,
  2n,
  3n,
  7n,
  15n,
  16n,
  17n,
  31n,
  32n,
  63n,
  64n,
  0x7fn,
  0x80n,
  0xffn,
  0x7fffn,
  0x8000n,
  0xffffn,
  0x7fffffffn,
  0x80000000n,
  0xffffffffn,
  0x7fffffffffffffffn, // INT64_MAX
  0x8000000000000000n, // INT64_MIN
  0xfffffffffffffffen, // -2
  0xffffffffffffffffn, // -1
  0x0123456789abcdefn,
  0xfedcba9876543210n,
  0x5555555555555555n,
  0xaaaaaaaaaaaaaaaan,
];

const SHIFT_CL_VALUES = [
  0n,
  1n,
  2n,
  3n,
  7n,
  15n,
  16n,
  17n,
  30n,
  31n,
  32n,
  33n,
  62n,
  63n,
  64n,
  65n,
  127n,
  128n,
  255n,
  0x100n,
  0x101n,
  0xffffffffffffffffn,
];

/**
 * Parse `llvm-objdump -d` output into a map: symbolName -> { hex, bytes, instrs: [{offset, len, asm}] }
 */
function parseObjdumpDisasm(stdout) {
  const funcs = new Map();
  let curName = null;
  let curStartAddr = 0;
  let curBytes = [];
  let curInstrs = [];

  const flush = () => {
    if (curName !== null) {
      funcs.set(curName, {
        bytes: curBytes,
        hex: curBytes.map((b) => b.toString(16).padStart(2, '0')).join(''),
        instrs: curInstrs,
      });
    }
  };

  for (const line of stdout.split('\n')) {
    const symMatch = line.match(/^([0-9a-fA-F]+)\s+<([^>]+)>:\s*$/);
    if (symMatch) {
      flush();
      curStartAddr = parseInt(symMatch[1], 16);
      curName = symMatch[2];
      curBytes = [];
      curInstrs = [];
      continue;
    }
    if (curName === null) continue;
    // Example: "      10: 48 89 f8                     \tmovq\t%rdi, %rax"
    const insMatch = line.match(/^\s*([0-9a-fA-F]+):\s+((?:[0-9a-fA-F]{2}\s)+)\s*(.*)$/);
    if (insMatch) {
      const addr = parseInt(insMatch[1], 16);
      const byteStrs = insMatch[2].trim().split(/\s+/);
      const bs = byteStrs.map((h) => parseInt(h, 16));
      const asmText = insMatch[3].trim();
      curInstrs.push({
        offset: addr - curStartAddr,
        len: bs.length,
        asm: asmText,
      });
      for (const b of bs) curBytes.push(b);
    }
  }
  flush();
  return funcs;
}

/**
 * Build comprehensive synthetic assembly snippets covering EVERY modeled instruction class
 * in `X86_64Sem.lean`. Each entry is `{ id, cls, asm, rawBytes?, clMode?, expectPoison? }`.
 */
function buildSyntheticSpec() {
  const specs = [];
  const addAsm = (id, cls, asm, extra = {}) => specs.push({ id, cls, asm, ...extra });
  const addRaw = (id, cls, bytes, extra = {}) => specs.push({ id, cls, rawBytes: bytes, ...extra });

  // =========================================================================
  // 1. LEA (64-bit & 32-bit, SIB, disp8, disp32, no-base, R12 index, R13 base)
  // =========================================================================
  addAsm('lea64_base', 'lea_32_64_sib_disp', 'leaq (%rdi), %rax; retq');
  addAsm('lea64_base_disp8_pos', 'lea_32_64_sib_disp', 'leaq 17(%rdi), %rax; retq');
  addAsm('lea64_base_disp8_neg', 'lea_32_64_sib_disp', 'leaq -23(%rdi), %rax; retq');
  addAsm('lea64_base_disp32_pos', 'lea_32_64_sib_disp', 'leaq 0x123456(%rdi), %rax; retq');
  addAsm('lea64_base_disp32_neg', 'lea_32_64_sib_disp', 'leaq -0x12345(%rdi), %rax; retq');
  addAsm('lea64_sib_s1', 'lea_32_64_sib_disp', 'leaq (%rdi,%rsi,1), %rax; retq');
  addAsm('lea64_sib_s2', 'lea_32_64_sib_disp', 'leaq (%rdi,%rsi,2), %rax; retq');
  addAsm('lea64_sib_s4', 'lea_32_64_sib_disp', 'leaq (%rdi,%rsi,4), %rax; retq');
  addAsm('lea64_sib_s8', 'lea_32_64_sib_disp', 'leaq (%rdi,%rsi,8), %rax; retq');
  addAsm('lea64_sib_disp8', 'lea_32_64_sib_disp', 'leaq -11(%rdi,%rsi,4), %rax; retq');
  addAsm('lea64_sib_disp32', 'lea_32_64_sib_disp', 'leaq 0x10203(%rdx,%rcx,8), %rax; retq');
  addAsm('lea64_idx_nobase_disp32', 'lea_32_64_sib_disp', 'leaq 42(,%rsi,8), %rax; retq');
  addAsm('lea64_r12_index', 'lea_32_64_sib_disp', 'leaq 7(%r8,%r12,4), %rax; retq');
  addAsm('lea64_r13_base_disp0', 'lea_32_64_sib_disp', 'leaq 0(%r13), %rax; retq');
  addAsm('lea64_rbp_base_idx', 'lea_32_64_sib_disp', 'leaq 0(%rbp,%r9,2), %rax; retq');
  addAsm('lea32_zero_ext', 'lea_32_64_sib_disp', 'movq %r8, %rax; leal 19(%rdi,%rsi,4), %eax; retq');
  addAsm('lea32_sib_nobase', 'lea_32_64_sib_disp', 'movq %r9, %rax; leal -99(,%rdx,8), %eax; retq');

  // =========================================================================
  // 2. MOV / MOVL / MOV8 / MOVZX / MOVSX / MOVSXD / MOVABS
  // =========================================================================
  addAsm('mov64_rr_89', 'mov_movzx_movsx_movsxd', 'movq %rdi, %rax; retq');
  addRaw('mov64_rr_8b', 'mov_movzx_movsx_movsxd', [0x48, 0x8b, 0xc6, 0xc3]); // movq %rsi, %rax (8B)
  addAsm('mov32_rr_zext', 'mov_movzx_movsx_movsxd', 'movq %r8, %rax; movl %edi, %eax; retq');
  addAsm('movabs_imm64', 'mov_movzx_movsx_movsxd', 'movabsq $0x123456789abcdef0, %rax; addq %rdi, %rax; retq');
  addAsm('mov32_imm_b8', 'mov_movzx_movsx_movsxd', 'movq %rdi, %rax; movl $0x87654321, %eax; retq');
  addRaw('mov64_c7_sext_neg', 'mov_movzx_movsx_movsxd', [0x48, 0xc7, 0xc0, 0xfb, 0xff, 0xff, 0xff, 0xc3]); // movq $-5, %rax
  addRaw('mov32_c7_zext', 'mov_movzx_movsx_movsxd', [0x48, 0x89, 0xf8, 0xc7, 0xc0, 0xfb, 0xff, 0xff, 0xff, 0xc3]); // movl $0xfffffffb, %eax
  addAsm('movzx8_lo', 'mov_movzx_movsx_movsxd', 'movq %r8, %rax; movzbl %dil, %eax; retq');
  addAsm('movzx8_hi_ah', 'mov_movzx_movsx_movsxd', 'movq %rdi, %rax; movzbl %ah, %eax; retq');
  addAsm('movzx8_r9b', 'mov_movzx_movsx_movsxd', 'movzbq %r9b, %rax; retq');
  addAsm('movzx16_32', 'mov_movzx_movsx_movsxd', 'movq %r8, %rax; movzwl %di, %eax; retq');
  addAsm('movzx16_64', 'mov_movzx_movsx_movsxd', 'movzwq %si, %rax; retq');
  addAsm('movsx8_32', 'mov_movzx_movsx_movsxd', 'movq %r8, %rax; movsbl %dil, %eax; retq');
  addAsm('movsx8_64', 'mov_movzx_movsx_movsxd', 'movsbq %sil, %rax; retq');
  addAsm('movsx8_hi_ch', 'mov_movzx_movsx_movsxd', 'movq %r8, %rax; movsbl %ch, %eax; retq');
  addAsm('movsx16_32', 'mov_movzx_movsx_movsxd', 'movq %r8, %rax; movswl %di, %eax; retq');
  addAsm('movsx16_64', 'mov_movzx_movsx_movsxd', 'movswq %dx, %rax; retq');
  addAsm('movsxd_64', 'mov_movzx_movsx_movsxd', 'movslq %edi, %rax; retq');
  addAsm('mov8_imm_lo', 'mov_movzx_movsx_movsxd', 'movq %rdi, %rax; movb $0xab, %al; retq');
  addRaw('mov8_c6_r8b', 'mov_movzx_movsx_movsxd', [0x41, 0xc6, 0xc0, 0x5a, 0x4c, 0x89, 0xc0, 0xc3]); // movb $0x5a, %r8b; movq %r8, %rax

  // =========================================================================
  // 3. ALU (add, sub, xor, and, or, cmp — 64/32/8, RR/RI/imm8/imm32/RAX-short)
  // =========================================================================
  for (const [opName, mnem64, mnem32, mnem8] of [
    ['add', 'addq', 'addl', 'addb'],
    ['sub', 'subq', 'subl', 'subb'],
    ['xor', 'xorq', 'xorl', 'xorb'],
    ['and', 'andq', 'andl', 'andb'],
    ['or', 'orq', 'orl', 'orb'],
    ['cmp', 'cmpq', 'cmpl', 'cmpb'],
  ]) {
    addAsm(`alu64_rr_${opName}`, 'alu_add_sub_xor_and_or_cmp', `movq %rdi, %rax; ${mnem64} %rsi, %rax; retq`);
    addAsm(`alu32_rr_${opName}`, 'alu_add_sub_xor_and_or_cmp', `movq %rdi, %rax; ${mnem32} %esi, %eax; retq`);
    addAsm(`alu8_rr_${opName}`, 'alu_add_sub_xor_and_or_cmp', `movq %rdi, %rax; ${mnem8} %sil, %al; retq`);
    addAsm(`alu64_ri8_${opName}`, 'alu_add_sub_xor_and_or_cmp', `movq %rdi, %rax; ${mnem64} $-17, %rax; retq`);
    addAsm(`alu32_ri8_${opName}`, 'alu_add_sub_xor_and_or_cmp', `movq %rdi, %rax; ${mnem32} $42, %eax; retq`);
    addAsm(`alu64_ri32_${opName}`, 'alu_add_sub_xor_and_or_cmp', `movq %rdi, %r8; ${mnem64} $0x123456, %r8; movq %r8, %rax; retq`);
    addAsm(`alu64_rax32_${opName}`, 'alu_add_sub_xor_and_or_cmp', `movq %rdi, %rax; ${mnem64} $-0x12345, %rax; retq`);
    addAsm(`alu8_ri_${opName}`, 'alu_add_sub_xor_and_or_cmp', `movq %rdi, %rax; ${mnem8} $0x95, %al; retq`);
  }
  // Explicitly test 0x03/0x2B/0x33 direction-bit=1 encodings and 0x02/0x2A 8-bit direction=1
  addRaw('alu64_03_add_dir1', 'alu_add_sub_xor_and_or_cmp', [0x48, 0x89, 0xf8, 0x48, 0x03, 0xc6, 0xc3]);
  addRaw('alu64_2b_sub_dir1', 'alu_add_sub_xor_and_or_cmp', [0x48, 0x89, 0xf8, 0x48, 0x2b, 0xc6, 0xc3]);
  addRaw('alu32_31_xor_self', 'alu_add_sub_xor_and_or_cmp', [0x48, 0x89, 0xf8, 0x31, 0xc0, 0xc3]);
  addRaw('alu8_80_r9b_add', 'alu_add_sub_xor_and_or_cmp', [0x41, 0x80, 0xc1, 0x7f, 0x4c, 0x89, 0xc8, 0xc3]);

  // =========================================================================
  // 4. Unary: NEG, NOT, INC, DEC (64/32/8; inc/dec preserve CF!)
  // =========================================================================
  addAsm('neg64', 'unary_neg_not_inc_dec', 'movq %rdi, %rax; negq %rax; retq');
  addAsm('neg32', 'unary_neg_not_inc_dec', 'movq %rdi, %rax; negl %eax; retq');
  addAsm('neg8_lo', 'unary_neg_not_inc_dec', 'movq %rdi, %rax; negb %al; retq');
  addAsm('neg8_hi', 'unary_neg_not_inc_dec', 'movq %rdi, %rax; negb %ah; retq');
  addAsm('not64', 'unary_neg_not_inc_dec', 'movq %rdi, %rax; notq %rax; retq');
  addAsm('not32', 'unary_neg_not_inc_dec', 'movq %rdi, %rax; notl %eax; retq');
  addAsm('not8_lo', 'unary_neg_not_inc_dec', 'movq %rdi, %rax; notb %al; retq');
  addAsm('not8_hi', 'unary_neg_not_inc_dec', 'movq %rdi, %rax; notb %ah; retq');
  // inc/dec preserve initial CF (tested with both CF=0 and CF=1!)
  addAsm('inc64_preserves_cf', 'unary_neg_not_inc_dec', 'movq %rdi, %rax; incq %rax; retq');
  addAsm('inc32_preserves_cf', 'unary_neg_not_inc_dec', 'movq %rdi, %rax; incl %eax; retq');
  addAsm('dec64_preserves_cf', 'unary_neg_not_inc_dec', 'movq %rdi, %rax; decq %rax; retq');
  addAsm('dec32_preserves_cf', 'unary_neg_not_inc_dec', 'movq %rdi, %rax; decl %eax; retq');

  // =========================================================================
  // 5. IMUL (2-op 0F AF, 3-op imm8 6B, 3-op imm32 69 — 64 & 32; ZF/SF poison!)
  // =========================================================================
  addAsm('imul2_64', 'imul_2op_imm8_imm32', 'movq %rdi, %rax; imulq %rsi, %rax; retq', {
    expectPoison: ['zf', 'sf'],
  });
  addAsm('imul2_32', 'imul_2op_imm8_imm32', 'movq %rdi, %rax; imull %esi, %eax; retq', {
    expectPoison: ['zf', 'sf'],
  });
  addAsm('imul3_64_imm8_pos', 'imul_2op_imm8_imm32', 'imulq $31, %rdi, %rax; retq', {
    expectPoison: ['zf', 'sf'],
  });
  addAsm('imul3_64_imm8_neg', 'imul_2op_imm8_imm32', 'imulq $-13, %rdi, %rax; retq', {
    expectPoison: ['zf', 'sf'],
  });
  addAsm('imul3_32_imm8', 'imul_2op_imm8_imm32', 'movq %r8, %rax; imull $-7, %edi, %eax; retq', {
    expectPoison: ['zf', 'sf'],
  });
  addAsm('imul3_64_imm32', 'imul_2op_imm8_imm32', 'imulq $0x1234567, %rdi, %rax; retq', {
    expectPoison: ['zf', 'sf'],
  });
  addAsm('imul3_32_imm32_neg', 'imul_2op_imm8_imm32', 'movq %r9, %rax; imull $-0x100001, %edi, %eax; retq', {
    expectPoison: ['zf', 'sf'],
  });
  // Verify reading IMUL's defined OF/CF via cmovo/cmovb works cleanly!
  addAsm('imul2_64_cmovo', 'imul_2op_imm8_imm32', 'movq %rdi, %rax; imulq %rsi, %rax; cmovoq %rdx, %rax; retq', {
    expectPoison: ['zf', 'sf'],
  });

  // =========================================================================
  // 6. SHIFTS & ROTATES (shl/shr/sar/rol/ror × 64/32/16 × imm 0/1/2/15/16/17/31/32/63/64 + CL)
  // =========================================================================
  for (const op of ['shl', 'shr', 'sar', 'rol', 'ror']) {
    const isRot = op === 'rol' || op === 'ror';
    // 64-bit immediate counts: 0, 1, 2, 31, 32, 63, 64 (raw C1 for 0 & 64 so assembler doesn't optimize away!)
    const ext = { rol: 0, ror: 1, shl: 4, shr: 5, sar: 7 }[op];
    const modrmRax = 0xc0 | (ext << 3) | 0; // rm = rax
    for (const k of [0, 1, 2, 31, 32, 63, 64]) {
      const m64 = k % 64;
      const poison = m64 > 1 ? ['of'] : [];
      if (k === 1) {
        // Test BOTH D1 (shift by 1) and C1 imm8=1
        addRaw(`s64_d1_${op}_1`, 'shift_rotate_64_32_16_imm_cl', [0x48, 0x89, 0xf8, 0x48, 0xd1, modrmRax, 0xc3], {
          expectPoison: [],
        });
      }
      addRaw(`s64_c1_${op}_${k}`, 'shift_rotate_64_32_16_imm_cl', [0x48, 0x89, 0xf8, 0x48, 0xc1, modrmRax, k, 0xc3], {
        expectPoison: poison,
      });
    }
    // 64-bit CL (D3)
    addRaw(`s64_d3_${op}_cl`, 'shift_rotate_64_32_16_imm_cl', [0x48, 0x89, 0xf8, 0x48, 0xd3, modrmRax, 0xc3], {
      clMode: true,
      width: 64,
      isRot,
    });

    // 32-bit immediate counts: 0, 1, 2, 31, 32
    for (const k of [0, 1, 2, 31, 32]) {
      const m32 = k % 32;
      const poison = m32 > 1 ? ['of'] : [];
      if (k === 1) {
        addRaw(`s32_d1_${op}_1`, 'shift_rotate_64_32_16_imm_cl', [0x48, 0x89, 0xf8, 0xd1, modrmRax, 0xc3], {
          expectPoison: [],
        });
      }
      addRaw(`s32_c1_${op}_${k}`, 'shift_rotate_64_32_16_imm_cl', [0x48, 0x89, 0xf8, 0xc1, modrmRax, k, 0xc3], {
        expectPoison: poison,
      });
    }
    // 32-bit CL (D3)
    addRaw(`s32_d3_${op}_cl`, 'shift_rotate_64_32_16_imm_cl', [0x48, 0x89, 0xf8, 0xd3, modrmRax, 0xc3], {
      clMode: true,
      width: 32,
      isRot,
    });

    // 16-bit (0x66) immediate counts: 0, 1, 2, 15, 16, 17, 31, 32
    for (const k of [0, 1, 2, 15, 16, 17, 31, 32]) {
      const m16 = k % 32;
      const poison = [];
      if (m16 > 1) poison.push('of');
      if (!isRot && m16 > 16) poison.push('cf');
      addRaw(`s16_c1_${op}_${k}`, 'shift_rotate_64_32_16_imm_cl', [0x48, 0x89, 0xf8, 0x66, 0xc1, modrmRax, k, 0xc3], {
        expectPoison: poison,
      });
    }
    // 16-bit CL (66 D3)
    addRaw(`s16_d3_${op}_cl`, 'shift_rotate_64_32_16_imm_cl', [0x48, 0x89, 0xf8, 0x66, 0xd3, modrmRax, 0xc3], {
      clMode: true,
      width: 16,
      isRot,
    });
  }

  // =========================================================================
  // 7. CMP/TEST + ALL 14 CMOVcc (64 & 32), ALL 14 SETcc (lo & hi), ALL 14 Jcc (rel8 & rel32), JMP
  // =========================================================================
  const ALL_CCS = ['o', 'no', 'b', 'ae', 'e', 'ne', 'be', 'a', 's', 'ns', 'l', 'ge', 'le', 'g'];
  for (const cc of ALL_CCS) {
    // 64-bit cmovcc after cmpq
    addAsm(
      `cmov64_${cc}`,
      'cmp_test_cmovcc_setcc_jcc_jmp',
      `movq %rdx, %rax; cmpq %rsi, %rdi; cmov${cc}q %rcx, %rax; retq`
    );
    // 32-bit cmovcc (tests upper-32 zero-extension even when condition is FALSE!)
    addAsm(
      `cmov32_${cc}`,
      'cmp_test_cmovcc_setcc_jcc_jmp',
      `movq %rdx, %rax; cmpq %rsi, %rdi; cmov${cc}l %ecx, %eax; retq`
    );
    // setcc low byte (%al)
    addAsm(
      `setcc_lo_${cc}`,
      'cmp_test_cmovcc_setcc_jcc_jmp',
      `movq %rdx, %rax; cmpq %rsi, %rdi; set${cc} %al; retq`
    );
    // jcc rel8 (70..7F)
    addAsm(
      `jcc8_${cc}`,
      'cmp_test_cmovcc_setcc_jcc_jmp',
      `cmpq %rsi, %rdi; j${cc} 1f; movq %rdx, %rax; retq; 1: movq %rcx, %rax; retq`
    );
  }
  // Test setcc into legacy high byte %ah & REX %r8b
  addAsm('setcc_hi_ah_l', 'cmp_test_cmovcc_setcc_jcc_jmp', 'movq %rdx, %rax; cmpq %rsi, %rdi; setl %ah; retq');
  addAsm('setcc_rex_r8b_ge', 'cmp_test_cmovcc_setcc_jcc_jmp', 'cmpq %rsi, %rdi; setge %r8b; movq %r8, %rax; retq');
  // Test jcc rel32 (0F 80..8F) & jmp rel32 (E9) & jmp rel8 (EB)
  addRaw(
    'jcc32_jl_and_jmp32',
    'cmp_test_cmovcc_setcc_jcc_jmp',
    [
      0x48, 0x39, 0xf7, // cmpq %rsi, %rdi (0..3)
      0x0f, 0x8c, 0x08, 0x00, 0x00, 0x00, // jl +8 -> offset 17 (3..9)
      0x48, 0x89, 0xd0, // movq %rdx, %rax (9..12)
      0xe9, 0x03, 0x00, 0x00, 0x00, // jmp +3 -> offset 20 (12..17)
      0x48, 0x89, 0xc8, // movq %rcx, %rax (17..20)
      0xc3, // retq (20..21)
    ]
  );
  addAsm(
    'test64_32_8_branch',
    'cmp_test_cmovcc_setcc_jcc_jmp',
    'testq %rdi, %rsi; jz 1f; testl $0x1234, %edx; jns 2f; movq %rcx, %rax; jmp 3f; 1: testb $0x81, %al; setne %al; movzbl %al, %eax; jmp 3f; 2: movq %rdi, %rax; 3: retq'
  );
  addRaw('test8_a8_al', 'cmp_test_cmovcc_setcc_jcc_jmp', [0x48, 0x89, 0xf8, 0xa8, 0x55, 0xc3]);
  addRaw('test64_a9_rax', 'cmp_test_cmovcc_setcc_jcc_jmp', [0x48, 0x89, 0xf8, 0x48, 0xa9, 0x0f, 0xf0, 0x00, 0x00, 0xc3]);
  addAsm('test8_rr_hi', 'cmp_test_cmovcc_setcc_jcc_jmp', 'movq %rdi, %rax; testb %ah, %ch; setz %bl; movzbl %bl, %eax; movq %rbx, %r8; retq');
  // Wait: the above clobbers %bl (part of callee-saved %rbx)! Replace with %dh/%ah!
  specs.pop();
  addAsm('test8_rr_hi_safe', 'cmp_test_cmovcc_setcc_jcc_jmp', 'movq %rdi, %rax; testb %ah, %dh; setz %al; retq');

  // =========================================================================
  // 8. REX + Legacy High-Byte Registers (`ah/ch/dh/bh` vs `spl/bpl/sil/dil/r8b..r15b`)
  // =========================================================================
  addAsm('hi_ah_add_dh', 'rex_and_high_byte_regs', 'movq %rdi, %rax; addb %dh, %ah; retq');
  addAsm('hi_ch_xor_bh', 'rex_and_high_byte_regs', 'movq %rdi, %rax; xorb %bh, %ch; movq %rcx, %rax; retq');
  addAsm('hi_mov_dh_to_ah', 'rex_and_high_byte_regs', 'movq %rdi, %rax; movb %dh, %ah; retq');
  addAsm('hi_mov_imm_ah', 'rex_and_high_byte_regs', 'movq %rdi, %rax; movb $0x7e, %ah; retq');
  addAsm('hi_sub_bh_al', 'rex_and_high_byte_regs', 'movq %rdi, %rax; subb %bh, %al; retq');
  addAsm('rex_sil_dil_r8b', 'rex_and_high_byte_regs', 'movq %rdi, %rax; movb %sil, %r8b; addb %dil, %r8b; movzbl %r8b, %eax; retq');
  addAsm('rex_bpl_r15b_read', 'rex_and_high_byte_regs', 'movq %r9, %rax; movb %bpl, %al; xorb %r15b, %al; retq');
  addAsm('rex_spl_read', 'rex_and_high_byte_regs', 'movq %rdi, %rax; xorb %dil, %al; subb %sil, %al; retq');

  // =========================================================================
  // 9. Callee-Saved PUSH/POP + NOPs (`90`, `66 90`, `0F 1F`, `endbr64`)
  // =========================================================================
  addAsm(
    'push_pop_rbx',
    'push_pop_callee_save_nop',
    'pushq %rbx; movq %rdi, %rbx; addq %rsi, %rbx; xorq %rdx, %rbx; movq %rbx, %rax; popq %rbx; retq'
  );
  addAsm(
    'push_pop_nested_6',
    'push_pop_callee_save_nop',
    [
      'pushq %rbx',
      'pushq %rbp',
      'pushq %r12',
      'pushq %r13',
      'pushq %r14',
      'pushq %r15',
      'movq %rdi, %rbx',
      'movq %rsi, %rbp',
      'movq %rdx, %r12',
      'movq %rcx, %r13',
      'leaq (%rbx,%rbp,2), %r14',
      'leaq (%r12,%r13,4), %r15',
      'xorq %r15, %r14',
      'movq %r14, %rax',
      'popq %r15',
      'popq %r14',
      'popq %r13',
      'popq %r12',
      'popq %rbp',
      'popq %rbx',
      'retq',
    ].join('; ')
  );
  addRaw(
    'nops_endbr64_6690_0f1f',
    'push_pop_callee_save_nop',
    [
      0xf3, 0x0f, 0x1e, 0xfa, // endbr64
      0x90, // nop
      0x66, 0x90, // data16 nop
      0x0f, 0x1f, 0x44, 0x00, 0x00, // nopl 0(%rax,%rax,1)
      0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, // nopw 0(%rax,%rax,1)
      0x48, 0x8d, 0x04, 0x37, // leaq (%rdi,%rsi,1), %rax
      0xc3, // retq
    ]
  );

  return specs;
}

/**
 * Translate a `noble-ssa/0` `reference_ssa` function from `crossover-corpus-100.json`
 * into exact wrapping 64-bit C (`uint64_t` arithmetic + signed `int64_t` `<`) so Clang 21
 * `-O3 -fwrapv` produces real production LLVM x86_64 code matching `NobleSsaSem` bit-for-bit!
 */
function ssaToC(task) {
  const lines = task.reference_ssa
    .split('\n')
    .map((l) => l.trim())
    .filter((l) => l.length > 0);

  const header = lines[0];
  const hm = header.match(/^fn\s+([a-zA-Z0-9_]+)\(([^)]*)\)\s*->\s*i64\s*\{$/);
  if (!hm) throw new Error(`Cannot parse SSA header for ${task.id}: ${header}`);
  const fnName = hm[1];
  const rawParams = hm[2]
    .split(',')
    .map((s) => s.trim())
    .filter(Boolean)
    .map((p) => p.split(':')[0].trim());

  const cVar = (v) => {
    if (v.startsWith('%')) return 'v_' + v.slice(1);
    const n = BigInt(v);
    if (n < 0n) return `(uint64_t)(${n.toString()}LL)`;
    return `${n.toString()}ULL`;
  };

  // Always give the C function 4 params (rdi, rsi, rdx, rcx) so System V ABI matches 4-arg harness
  const paddedParams = [];
  for (let i = 0; i < 4; i++) {
    paddedParams.push(i < rawParams.length ? `uint64_t ${cVar(rawParams[i])}` : `uint64_t _unused_${i}`);
  }

  let idx = 1;
  const emitBlock = (yieldTarget) => {
    const out = [];
    while (idx < lines.length) {
      const line = lines[idx++];
      if (line === '}') return out;
      const mYield = line.match(/^yield\s+(\S+)$/);
      if (mYield) {
        out.push(`${yieldTarget} = ${cVar(mYield[1])};`);
        continue;
      }
      const mRet = line.match(/^ret\s+(\S+)$/);
      if (mRet) {
        out.push(`return ${cVar(mRet[1])};`);
        continue;
      }
      const mIf = line.match(/^(%\S+)\s*=\s*if\s+(\S+)\s*\{$/);
      if (mIf) {
        const dst = cVar(mIf[1]);
        const cond = cVar(mIf[2]);
        const thenBody = emitBlock(dst);
        // Next line must be `} else {`? Wait: `emitBlock` already consumed `}` if on its own line,
        // or `} else {` is a single line! Let's handle `} else {` inside emitBlock!
        throw new Error(`Unexpected if parse`);
      }
    }
    return out;
  };

  // Clean recursive parser handling `} else {` on one line
  idx = 1;
  const parseStmts = (yieldTarget) => {
    const out = [];
    while (idx < lines.length) {
      const line = lines[idx++];
      if (line === '}') return { stmts: out, endedWithElse: false };
      if (line === '} else {') return { stmts: out, endedWithElse: true };

      const mYield = line.match(/^yield\s+(\S+)$/);
      if (mYield) {
        out.push(`${yieldTarget} = ${cVar(mYield[1])};`);
        continue;
      }
      const mRet = line.match(/^ret\s+(\S+)$/);
      if (mRet) {
        out.push(`return ${cVar(mRet[1])};`);
        continue;
      }
      const mIf = line.match(/^(%\S+)\s*=\s*if\s+(\S+)\s*\{$/);
      if (mIf) {
        const dst = cVar(mIf[1]);
        const cond = cVar(mIf[2]);
        const thenRes = parseStmts(dst);
        if (!thenRes.endedWithElse) {
          throw new Error(`Expected '} else {' in ${task.id}`);
        }
        const elseRes = parseStmts(dst);
        out.push(`uint64_t ${dst} = 0;`);
        out.push(`if (${cond} != 0ULL) {`);
        for (const s of thenRes.stmts) out.push('  ' + s);
        out.push(`} else {`);
        for (const s of elseRes.stmts) out.push('  ' + s);
        out.push(`}`);
        continue;
      }
      const mUn = line.match(/^(%\S+)\s*=\s*i64\.neg\s+(\S+)$/);
      if (mUn) {
        out.push(`uint64_t ${cVar(mUn[1])} = (0ULL - ${cVar(mUn[2])});`);
        continue;
      }
      const mBin = line.match(/^(%\S+)\s*=\s*i64\.([a-z]+)\s+(\S+),\s*(\S+)$/);
      if (mBin) {
        const dst = cVar(mBin[1]);
        const op = mBin[2];
        const a = cVar(mBin[3]);
        const b = cVar(mBin[4]);
        let expr;
        switch (op) {
          case 'add': expr = `(${a} + ${b})`; break;
          case 'sub': expr = `(${a} - ${b})`; break;
          case 'mul': expr = `(${a} * ${b})`; break;
          case 'xor': expr = `(${a} ^ ${b})`; break;
          case 'and': expr = `(${a} & ${b})`; break;
          case 'or':  expr = `(${a} | ${b})`; break;
          case 'shl': expr = `(${a} << (${b} & 63ULL))`; break;
          case 'shr': expr = `(${a} >> (${b} & 63ULL))`; break;
          case 'lt':  expr = `(((int64_t)${a} < (int64_t)${b}) ? 1ULL : 0ULL)`; break;
          case 'eq':  expr = `((${a} == ${b}) ? 1ULL : 0ULL)`; break;
          default: throw new Error(`Unknown op i64.${op} in ${task.id}`);
        }
        out.push(`uint64_t ${dst} = ${expr};`);
        continue;
      }
      throw new Error(`Unrecognized SSA line in ${task.id}: ${line}`);
    }
    return { stmts: out, endedWithElse: false };
  };

  const body = parseStmts(null);
  return {
    fnName,
    code: `uint64_t ${fnName}(${paddedParams.join(', ')}) {\n  ${body.stmts.join('\n  ')}\n}\n`,
  };
}

/**
 * Compile the live AMD x86_64 silicon execution C harness via Clang 21.
 * Reads tab-separated cases:
 *   id\thex\trdi\trsi\trdx\trcx\trax0\tr8\tr9\tr10\tr11\trbx0\trbp0\tr12\tr13\tr14\tr15\tinit_flags_hex
 * Writes tab-separated outputs:
 *   id\trax\trbx\trbp\tr12\tr13\tr14\tr15\tzf\tsf\tof\tcf
 */
const SILICON_HARNESS_C = String.raw`
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

typedef struct {
    uint64_t rdi;        // 0
    uint64_t rsi;        // 8
    uint64_t rdx;        // 16
    uint64_t rcx;        // 24
    uint64_t rax0;       // 32
    uint64_t r8_0;       // 40
    uint64_t r9_0;       // 48
    uint64_t r10_0;      // 56
    uint64_t r11_0;      // 64
    uint64_t rbx0;       // 72
    uint64_t rbp0;       // 80
    uint64_t r12_0;      // 88
    uint64_t r13_0;      // 96
    uint64_t r14_0;      // 104
    uint64_t r15_0;      // 112
    uint64_t init_flags; // 120 (bits: CF=0x1, ZF=0x40, SF=0x80, OF=0x800)
    uint64_t out_rax;    // 128
    uint64_t out_rbx;    // 136
    uint64_t out_rbp;    // 144
    uint64_t out_r12;    // 152
    uint64_t out_r13;    // 160
    uint64_t out_r14;    // 168
    uint64_t out_r15;    // 176
    uint64_t out_rflags; // 184
} CpuRunCtx;

extern void exec_x86_trampoline(void *code, CpuRunCtx *ctx);

__asm__(
    ".text\n"
    ".globl exec_x86_trampoline\n"
    ".type exec_x86_trampoline, @function\n"
    "exec_x86_trampoline:\n"
    "    pushq %rbx\n"
    "    pushq %rbp\n"
    "    pushq %r12\n"
    "    pushq %r13\n"
    "    pushq %r14\n"
    "    pushq %r15\n"
    "    pushq %rsi\n"
    "    pushq %rdi\n"
    "    pushfq\n"
    "    popq %rax\n"
    "    andq $~0x8c1, %rax\n"
    "    movq 120(%rsi), %rdx\n"
    "    andq $0x8c1, %rdx\n"
    "    orq %rdx, %rax\n"
    "    pushq %rax\n"
    "    movq 0(%rsi), %rdi\n"
    "    movq 16(%rsi), %rdx\n"
    "    movq 24(%rsi), %rcx\n"
    "    movq 32(%rsi), %rax\n"
    "    movq 40(%rsi), %r8\n"
    "    movq 48(%rsi), %r9\n"
    "    movq 56(%rsi), %r10\n"
    "    movq 64(%rsi), %r11\n"
    "    movq 72(%rsi), %rbx\n"
    "    movq 80(%rsi), %rbp\n"
    "    movq 88(%rsi), %r12\n"
    "    movq 96(%rsi), %r13\n"
    "    movq 104(%rsi), %r14\n"
    "    movq 112(%rsi), %r15\n"
    "    movq 8(%rsi), %rsi\n"
    "    popfq\n"
    "    callq *(%rsp)\n"
    "    pushfq\n"
    "    movq 16(%rsp), %rdi\n"
    "    movq %rax, 128(%rdi)\n"
    "    movq %rbx, 136(%rdi)\n"
    "    movq %rbp, 144(%rdi)\n"
    "    movq %r12, 152(%rdi)\n"
    "    movq %r13, 160(%rdi)\n"
    "    movq %r14, 168(%rdi)\n"
    "    movq %r15, 176(%rdi)\n"
    "    popq %rax\n"
    "    movq %rax, 184(%rdi)\n"
    "    addq $16, %rsp\n"
    "    popq %r15\n"
    "    popq %r14\n"
    "    popq %r13\n"
    "    popq %r12\n"
    "    popq %rbp\n"
    "    popq %rbx\n"
    "    retq\n"
    ".size exec_x86_trampoline, .-exec_x86_trampoline\n"
);

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static size_t parse_hex(const char *s, uint8_t *out, size_t max_len) {
    size_t n = 0;
    while (s[0] && s[1] && n < max_len) {
        int hi = hex_val(s[0]);
        int lo = hex_val(s[1]);
        if (hi < 0 || lo < 0) break;
        out[n++] = (uint8_t)((hi << 4) | lo);
        s += 2;
    }
    return n;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: %s <cases.tsv> <out.tsv>\n", argv[0]);
        return 2;
    }
    FILE *fin = fopen(argv[1], "r");
    FILE *fout = fopen(argv[2], "w");
    if (!fin || !fout) {
        perror("fopen");
        return 1;
    }
    void *code_buf = mmap(NULL, 65536, PROT_READ | PROT_WRITE | PROT_EXEC,
                          MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code_buf == MAP_FAILED) {
        perror("mmap");
        return 1;
    }

    char line[4096];
    char hex_buf[2048];
    char prev_hex[2048] = {0};
    while (fgets(line, sizeof(line), fin)) {
        uint64_t cid;
        CpuRunCtx ctx;
        memset(&ctx, 0, sizeof(ctx));
        int parsed = sscanf(
            line,
            "%llu\t%2047s\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx",
            (unsigned long long *)&cid,
            hex_buf,
            (unsigned long long *)&ctx.rdi,
            (unsigned long long *)&ctx.rsi,
            (unsigned long long *)&ctx.rdx,
            (unsigned long long *)&ctx.rcx,
            (unsigned long long *)&ctx.rax0,
            (unsigned long long *)&ctx.r8_0,
            (unsigned long long *)&ctx.r9_0,
            (unsigned long long *)&ctx.r10_0,
            (unsigned long long *)&ctx.r11_0,
            (unsigned long long *)&ctx.rbx0,
            (unsigned long long *)&ctx.rbp0,
            (unsigned long long *)&ctx.r12_0,
            (unsigned long long *)&ctx.r13_0,
            (unsigned long long *)&ctx.r14_0,
            (unsigned long long *)&ctx.r15_0,
            (unsigned long long *)&ctx.init_flags
        );
        if (parsed != 18) {
            fprintf(stderr, "parse error (%d) on line: %s\n", parsed, line);
            return 3;
        }
        if (strcmp(hex_buf, prev_hex) != 0) {
            uint8_t *dst = (uint8_t *)code_buf;
            size_t len = parse_hex(hex_buf, dst, 4096);
            if (len == 0) {
                fprintf(stderr, "empty hex bytes on case %llu\n", (unsigned long long)cid);
                return 4;
            }
            dst[len] = 0xCC; // INT3 guard byte
            strcpy(prev_hex, hex_buf);
        }

        exec_x86_trampoline(code_buf, &ctx);

        int zf = (ctx.out_rflags >> 6) & 1;
        int sf = (ctx.out_rflags >> 7) & 1;
        int of = (ctx.out_rflags >> 11) & 1;
        int cf = (ctx.out_rflags >> 0) & 1;

        fprintf(
            fout,
            "%llu\t%016llx\t%016llx\t%016llx\t%016llx\t%016llx\t%016llx\t%016llx\t%d\t%d\t%d\t%d\n",
            (unsigned long long)cid,
            (unsigned long long)ctx.out_rax,
            (unsigned long long)ctx.out_rbx,
            (unsigned long long)ctx.out_rbp,
            (unsigned long long)ctx.out_r12,
            (unsigned long long)ctx.out_r13,
            (unsigned long long)ctx.out_r14,
            (unsigned long long)ctx.out_r15,
            zf, sf, of, cf
        );
    }

    fclose(fin);
    fclose(fout);
    munmap(code_buf, 65536);
    return 0;
}
`;

/**
 * Generates the Lean 4.35 `#eval` differential oracle script.
 * Executes:
 * 1. `X86_64Sem.decodeProgram` on every unique snippet (writing offset:len pairs for LLVM cross-check).
 * 2. `X86_64Sem.execX86Abi` on EVERY test case in `cases.tsv` (writing exact post-state + flags/poison).
 * 3. Negative fail-closed tests verifying poison reads, unbalanced stack, and unmodeled opcodes return `none`.
 */
function buildLeanOracleScript(snippetsFile, casesFile, decodeOutFile, evalOutFile, negOutFile) {
  return `import NobleSsaSem
import X86_64Sem

open X86_64Sem

def hexNibble (c : Char) : Nat :=
  if '0' <= c && c <= '9' then c.toNat - '0'.toNat
  else if 'a' <= c && c <= 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' <= c && c <= 'F' then c.toNat - 'A'.toNat + 10
  else 0

def parseHexBytes (s : String) : List UInt8 :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => (hexNibble a * 16 + hexNibble b).toUInt8 :: go rest
    | _ => []
  go s.toList

def parseHexU64 (s : String) : BitVec 64 :=
  let rec go (acc : Nat) : List Char → Nat
    | [] => acc
    | c :: rest => go (acc * 16 + hexNibble c) rest
  BitVec.ofNat 64 (go 0 s.toList)

def padHex16 (v : BitVec 64) : String :=
  let digits := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  let n := v.toNat
  let rec go (k : Nat) (x : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (x / 16) (digits[x % 16]! :: acc)
  String.ofList (go 16 n [])

def fmtOptBool : Option Bool → String
  | some true  => "1"
  | some false => "0"
  | none       => "P"

def testBit (x : Nat) (bit : Nat) : Bool :=
  (x / (2 ^ bit)) % 2 == 1

def runOracle : IO Unit := do
  -- 1. Decode every unique snippet and emit "id\\tOK|FAIL\\toff:len,..."
  let snipRaw ← IO.FS.readFile ${JSON.stringify(snippetsFile)}
  let mut decLines : Array String := #[]
  for line in snipRaw.splitOn "\\n" do
    let l := line.trimAscii.toString
    if l.isEmpty then continue
    let parts := l.splitOn "\\t"
    if parts.length < 2 then continue
    let sid := parts[0]!
    let hex := parts[1]!
    let bs := parseHexBytes hex
    match decodeProgram bs with
    | none => decLines := decLines.push s!"{sid}\\tFAIL\\t"
    | some prog =>
        let spans := prog.map (fun di => s!"{di.offset}:{di.nextPc - di.offset}")
        decLines := decLines.push s!"{sid}\\tOK\\t{String.intercalate "," spans}"
  IO.FS.writeFile ${JSON.stringify(decodeOutFile)} (String.intercalate "\\n" decLines.toList ++ "\\n")

  -- 2. Execute X86_64Sem.execX86Abi on EVERY silicon test case
  let casesRaw ← IO.FS.readFile ${JSON.stringify(casesFile)}
  let mut outLines : Array String := #[]
  let mut cachedHex : String := ""
  let mut cachedProg : Option (List DecodedInstr) := none
  for line in casesRaw.splitOn "\\n" do
    let l := line.trimAscii.toString
    if l.isEmpty then continue
    let parts := l.splitOn "\\t"
    if parts.length < 18 then continue
    let cid := parts[0]!
    let hex := parts[1]!
    if hex != cachedHex then
      cachedHex := hex
      cachedProg := decodeProgram (parseHexBytes hex)
    let flNat := (parseHexU64 parts[17]!).toNat
    let init : AbiInitState := {
      rdi     := parseHexU64 parts[2]!
      rsi     := parseHexU64 parts[3]!
      rdx     := parseHexU64 parts[4]!
      rcx     := parseHexU64 parts[5]!
      rax0    := parseHexU64 parts[6]!
      r8_0    := parseHexU64 parts[7]!
      r9_0    := parseHexU64 parts[8]!
      r10_0   := parseHexU64 parts[9]!
      r11_0   := parseHexU64 parts[10]!
      rbx0    := parseHexU64 parts[11]!
      rbp0    := parseHexU64 parts[12]!
      r12_0   := parseHexU64 parts[13]!
      r13_0   := parseHexU64 parts[14]!
      r14_0   := parseHexU64 parts[15]!
      r15_0   := parseHexU64 parts[16]!
      rsp0    := 0x00007fffffffe000#64
      retAddr := 0x0000000000401234#64
      cf0     := some (testBit flNat 0)
      zf0     := some (testBit flNat 6)
      sf0     := some (testBit flNat 7)
      of0     := some (testBit flNat 11)
    }
    match execDecodedAbi cachedProg init with
    | none =>
        outLines := outLines.push s!"{cid}\\tNONE"
    | some post =>
        let rspOk := if post.rsp == init.rsp0 + 8#64 && post.retPc == init.retAddr then "1" else "0"
        outLines := outLines.push (
          s!"{cid}\\tOK\\t{padHex16 post.rax}\\t{padHex16 post.rbx}\\t{padHex16 post.rbp}\\t" ++
          s!"{padHex16 post.r12}\\t{padHex16 post.r13}\\t{padHex16 post.r14}\\t{padHex16 post.r15}\\t" ++
          s!"{fmtOptBool post.flags.zf}\\t{fmtOptBool post.flags.sf}\\t" ++
          s!"{fmtOptBool post.flags.of}\\t{fmtOptBool post.flags.cf}\\t{rspOk}"
        )
  IO.FS.writeFile ${JSON.stringify(evalOutFile)} (String.intercalate "\\n" outLines.toList ++ "\\n")

  -- 3. Negative fail-closed verification inside Lean 4.35 #eval
  let negCases : List (String × String) := [
    ("poison_shl2_cmovo",      "48c1e7024889f8480f40c6c3"),       -- shl $2, %rdi; mov %rdi, %rax; cmovo %rsi, %rax; ret
    ("poison_shr2_cmovl",      "48c1ef024889f8480f4cc6c3"),       -- shr $2, %rdi; mov %rdi, %rax; cmovl %rsi, %rax; ret
    ("poison_sar2_cmovg",      "48c1ff024889f8480f4fc6c3"),       -- sar $2, %rdi; mov %rdi, %rax; cmovg %rsi, %rax; ret
    ("poison_rol2_cmovo",      "48c1c7024889f8480f40c6c3"),       -- rol $2, %rdi; mov %rdi, %rax; cmovo %rsi, %rax; ret
    ("poison_ror2_cmovno",     "48c1cf024889f8480f41c6c3"),       -- ror $2, %rdi; mov %rdi, %rax; cmovno %rsi, %rax; ret
    ("poison_imul_cmove",      "480faffe4889f8480f44c6c3"),       -- imul %rsi, %rdi; mov %rdi, %rax; cmove %rsi, %rax; ret
    ("poison_imul_cmovs",      "480faffe4889f8480f48c6c3"),       -- imul %rsi, %rdi; mov %rdi, %rax; cmovs %rsi, %rax; ret
    ("poison_imul_setne",      "480faffe0f95c0c3"),               -- imul %rsi, %rdi; setne %al; ret
    ("poison_shl16_17_cmovb",  "66c1e7114889f8480f42c6c3"),       -- shlw $17, %di; mov %rdi, %rax; cmovb %rsi, %rax; ret
    ("poison_init_flag_jcc",   "74034889f8c34889f0c3"),           -- je +3 (reading initial poison ZF=none!)
    ("unbalanced_push_ret",    "534889f8c3"),                     -- push %rbx; mov %rdi, %rax; ret
    ("underflow_pop_ret",      "5b4889f8c3"),                     -- pop %rbx; mov %rdi, %rax; ret
    ("corrupted_rsp_add_ret",  "4883c4084889f8c3"),               -- add $8, %rsp; mov %rdi, %rax; ret
    ("unmodeled_66_imul",      "660faffec3"),                     -- 16-bit imul (prefix 0x66 rejected)
    ("unmodeled_ud2",          "0f0bc3")                          -- ud2
  ]
  let poisonInit : AbiInitState := defaultAbiInit 123#64 456#64 789#64 2#64
  let mut negLines : Array String := #[]
  for (name, hex) in negCases do
    let ok := match execX86Abi (parseHexBytes hex) poisonInit with
      | none => "REJECTED_NONE"
      | some _ => "UNEXPECTED_SOME"
    negLines := negLines.push s!"{name}\\t{ok}"
  IO.FS.writeFile ${JSON.stringify(negOutFile)} (String.intercalate "\\n" negLines.toList ++ "\\n")
  IO.println s!"LEAN_ORACLE_DONE decoded={decLines.size} evaluated={outLines.size} neg={negLines.size}"

#eval runOracle
`;
}

async function main() {
  const tStart = Date.now();
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-hw45c-silicon-fuzz-'));

  try {
    console.log('[hw45c-fuzz] Checking pinned toolchains...');
    const leanVer = runCmd(LEAN_BIN, ['--version']).stdout.trim();
    const clangVer = runCmd(CLANG_BIN, ['--version']).stdout.split('\n')[0].trim();
    const objdumpVer = runCmd(OBJDUMP_BIN, ['--version']).stdout.split('\n').slice(0, 2).join(' ').trim();
    const cpuModel = getCpuModel();
    console.log(`  CPU:     ${cpuModel}`);
    console.log(`  Clang:   ${clangVer}`);
    console.log(`  Lean:    ${leanVer}`);

    // -------------------------------------------------------------------------
    // Step 1: Compile NobleSsaSem.lean and X86_64Sem.lean to .olean
    // -------------------------------------------------------------------------
    const tOlean0 = Date.now();
    const oleanDir = path.join(tmpDir, 'oleans');
    fs.mkdirSync(oleanDir, { recursive: true });
    for (const mod of ['NobleSsaSem', 'X86_64Sem']) {
      const res = runCmd(
        LEAN_BIN,
        ['-R', PROOF_DIR, '-o', path.join(oleanDir, `${mod}.olean`), path.join(PROOF_DIR, `${mod}.lean`)],
        { env: { ...process.env, LEAN_PATH: oleanDir } }
      );
      if (res.status !== 0) {
        throw new Error(`Failed compiling ${mod}.lean:\n${res.stdout}\n${res.stderr}`);
      }
    }
    const oleanMs = Date.now() - tOlean0;
    console.log(`[hw45c-fuzz] Compiled NobleSsaSem + X86_64Sem oleans in ${oleanMs}ms`);

    // -------------------------------------------------------------------------
    // Step 2: Assemble synthetic instruction-class snippets via Clang 21
    // -------------------------------------------------------------------------
    const synthSpecs = buildSyntheticSpec();
    const synthAsmLines = [];
    for (const sp of synthSpecs) {
      synthAsmLines.push(`.section .text.${sp.id},"ax",@progbits`);
      synthAsmLines.push(`.globl ${sp.id}`);
      synthAsmLines.push(`${sp.id}:`);
      if (sp.rawBytes) {
        synthAsmLines.push('.byte ' + sp.rawBytes.map((b) => `0x${b.toString(16).padStart(2, '0')}`).join(', '));
      } else {
        synthAsmLines.push(sp.asm);
      }
    }
    const synthSPath = path.join(tmpDir, 'synth.s');
    const synthOPath = path.join(tmpDir, 'synth.o');
    fs.writeFileSync(synthSPath, synthAsmLines.join('\n') + '\n');
    const asmRes = runCmd(CLANG_BIN, ['-c', synthSPath, '-o', synthOPath]);
    if (asmRes.status !== 0) {
      throw new Error(`Failed assembling synthetic snippets:\n${asmRes.stderr}`);
    }
    const synthObjRes = runCmd(OBJDUMP_BIN, ['-d', synthOPath]);
    assert.equal(synthObjRes.status, 0, `objdump synth.o failed: ${synthObjRes.stderr}`);
    const synthDisasm = parseObjdumpDisasm(synthObjRes.stdout);

    const snippets = [];
    for (const sp of synthSpecs) {
      const dis = synthDisasm.get(sp.id);
      assert.ok(dis && dis.bytes.length > 0, `Missing disassembled bytes for ${sp.id}`);
      if (sp.rawBytes) {
        assert.deepEqual(dis.bytes, sp.rawBytes, `Raw bytes mismatch on ${sp.id}`);
      }
      snippets.push({
        id: sp.id,
        cls: sp.cls,
        hex: dis.hex,
        bytes: dis.bytes,
        llvmInstrs: dis.instrs,
        clMode: !!sp.clMode,
        width: sp.width || 64,
        isRot: !!sp.isRot,
        expectPoison: sp.expectPoison || [],
      });
    }
    console.log(`[hw45c-fuzz] Assembled ${snippets.length} synthetic instruction-class snippets`);

    // -------------------------------------------------------------------------
    // Step 3: Compile real LLVM 21 -O3 functions from crossover-corpus-100.json
    // -------------------------------------------------------------------------
    const corpus = JSON.parse(fs.readFileSync(CORPUS_PATH, 'utf8'));
    // Pick 40 real tasks across T1-T4 covering all 12 noble-ssa/0 ops (incl. nested if/cmov/shifts/imul)
    const selectedTasks = corpus.tasks.filter((t) => t.tier <= 3).slice(0, 45);
    const corpusCLines = ['#include <stdint.h>'];
    const taskByFn = new Map();
    for (const t of selectedTasks) {
      const { fnName, code } = ssaToC(t);
      corpusCLines.push(`__attribute__((section(".text.${fnName}")))`);
      corpusCLines.push(code);
      taskByFn.set(fnName, t);
    }
    const corpusCPath = path.join(tmpDir, 'corpus_o3.c');
    const corpusOPath = path.join(tmpDir, 'corpus_o3.o');
    fs.writeFileSync(corpusCPath, corpusCLines.join('\n') + '\n');
    const ccCorpus = runCmd(CLANG_BIN, [
      '-O3',
      '-fwrapv',
      '-fno-asynchronous-unwind-tables',
      '-fomit-frame-pointer',
      '-mno-red-zone',
      '-c',
      corpusCPath,
      '-o',
      corpusOPath,
    ]);
    if (ccCorpus.status !== 0) {
      throw new Error(`Failed compiling crossover corpus C:\n${ccCorpus.stderr}`);
    }
    const corpusObjRes = runCmd(OBJDUMP_BIN, ['-d', corpusOPath]);
    assert.equal(corpusObjRes.status, 0, `objdump corpus_o3.o failed: ${corpusObjRes.stderr}`);
    const corpusDisasm = parseObjdumpDisasm(corpusObjRes.stdout);

    // Pre-probe which compiled LLVM -O3 functions decode cleanly in X86_64Sem.decodeProgram
    // (skipping any that LLVM lowered using unmodeled instructions like bt/bts/bswap/cmov+mem)
    const corpusProbeSnipFile = path.join(tmpDir, 'corpus_probe.tsv');
    const corpusProbeDecOut = path.join(tmpDir, 'corpus_probe_dec.tsv');
    const corpusCandidates = [];
    for (const [fnName, dis] of corpusDisasm.entries()) {
      const task = taskByFn.get(fnName);
      if (!task) continue;
      // Strip trailing alignment NOP padding after last `retq`? No, decodeProgram handles NOPs,
      // and LLVM emits each function in its own section with exact bytes!
      corpusCandidates.push({ id: `llvm_${task.id}_${fnName}`, task, dis });
    }
    fs.writeFileSync(
      corpusProbeSnipFile,
      corpusCandidates.map((c) => `${c.id}\t${c.dis.hex}`).join('\n') + '\n'
    );
    const probeLeanFile = path.join(tmpDir, 'probe_corpus.lean');
    fs.writeFileSync(
      probeLeanFile,
      buildLeanOracleScript(
        corpusProbeSnipFile,
        path.join(tmpDir, 'empty_cases.tsv'),
        corpusProbeDecOut,
        path.join(tmpDir, 'empty_eval.tsv'),
        path.join(tmpDir, 'empty_neg.tsv')
      )
    );
    fs.writeFileSync(path.join(tmpDir, 'empty_cases.tsv'), '');
    const probeRes = runCmd(LEAN_BIN, [probeLeanFile], {
      env: { ...process.env, LEAN_PATH: oleanDir },
    });
    if (probeRes.status !== 0) {
      throw new Error(`Corpus decode probe failed:\n${probeRes.stdout}\n${probeRes.stderr}`);
    }
    const probeMap = new Map();
    for (const line of fs.readFileSync(corpusProbeDecOut, 'utf8').trim().split('\n')) {
      if (!line) continue;
      const [id, status, spans] = line.split('\t');
      probeMap.set(id, { status, spans });
    }

    const decodedCorpusTasks = [];
    const skippedCorpusTasks = [];
    for (const cand of corpusCandidates) {
      const st = probeMap.get(cand.id);
      if (st && st.status === 'OK') {
        decodedCorpusTasks.push(cand.task.id);
        snippets.push({
          id: cand.id,
          cls: 'llvm_o3_crossover_corpus',
          hex: cand.dis.hex,
          bytes: cand.dis.bytes,
          llvmInstrs: cand.dis.instrs,
          clMode: false,
          width: 64,
          isRot: false,
          expectPoison: [],
          corpusTask: cand.task,
        });
      } else {
        skippedCorpusTasks.push(cand.task.id);
      }
    }
    console.log(
      `[hw45c-fuzz] Real LLVM 21 -O3 crossover-corpus tasks: ${decodedCorpusTasks.length}/${corpusCandidates.length} decoded cleanly (skipped unmodeled: ${skippedCorpusTasks.length})`
    );
    assert.ok(
      decodedCorpusTasks.length >= 25,
      `Expected >=25 real LLVM -O3 crossover tasks to decode cleanly, got ${decodedCorpusTasks.length}`
    );

    // -------------------------------------------------------------------------
    // Step 4: Generate >= 10,000 test cases (edge values + PRNG 64-bit + all 16 init flag combos)
    // -------------------------------------------------------------------------
    const rng = new SplitMix64(0x45c1a551c0df00d1n);
    const ALL_FLAG_MASKS = [];
    for (let cf = 0; cf <= 1; cf++) {
      for (let zf = 0; zf <= 1; zf++) {
        for (let sf = 0; sf <= 1; sf++) {
          for (let of = 0; of <= 1; of++) {
            ALL_FLAG_MASKS.push((cf << 0) | (zf << 6) | (sf << 7) | (of << 11));
          }
        }
      }
    }

    const cases = [];
    let cid = 0;
    const fmt64 = (v) => (v & MASK64).toString(16).padStart(16, '0');

    const pushCase = (snip, regs, flagsMask, expectedCorpusOut = null) => {
      cases.push({
        cid: cid++,
        snip,
        regs,
        flagsMask,
        expectedCorpusOut,
      });
    };

    const CASES_PER_SNIP = 45;
    for (const snip of snippets) {
      // If it's a real crossover-corpus task, first run ALL official test_inputs and check expected_outputs!
      if (snip.corpusTask) {
        const t = snip.corpusTask;
        for (let i = 0; i < t.test_inputs.length; i++) {
          const inp = t.test_inputs[i];
          const exp = BigInt(t.expected_outputs[i]) & MASK64;
          const regs = {
            rdi: inp[0] !== undefined ? BigInt(inp[0]) & MASK64 : rng.next(),
            rsi: inp[1] !== undefined ? BigInt(inp[1]) & MASK64 : rng.next(),
            rdx: inp[2] !== undefined ? BigInt(inp[2]) & MASK64 : rng.next(),
            rcx: inp[3] !== undefined ? BigInt(inp[3]) & MASK64 : rng.next(),
            rax0: rng.next(),
            r8_0: rng.next(),
            r9_0: rng.next(),
            r10_0: rng.next(),
            r11_0: rng.next(),
            rbx0: rng.next(),
            rbp0: rng.next(),
            r12_0: rng.next(),
            r13_0: rng.next(),
            r14_0: rng.next(),
            r15_0: rng.next(),
          };
          pushCase(snip, regs, ALL_FLAG_MASKS[i % 16], exp);
        }
      }

      const nExtra = snip.corpusTask ? 36 : CASES_PER_SNIP;
      for (let i = 0; i < nExtra; i++) {
        const useEdge = i < 25;
        const pickVal = () => (useEdge ? rng.pick(EDGE_VALUES_64) : rng.next());
        let rdi = pickVal();
        let rsi = pickVal();
        let rdx = pickVal();
        let rcx = snip.clMode
          ? SHIFT_CL_VALUES[i % SHIFT_CL_VALUES.length]
          : pickVal();
        // Force equal pairs, sign-boundary pairs, and edge-case hits explicitly on early iterations
        if (i === 0) {
          rdi = 0n;
          rsi = 0n;
        } else if (i === 1) {
          rdi = 0x8000000000000000n;
          rsi = 0x7fffffffffffffffn;
        } else if (i === 2) {
          rdi = 0xffffffffffffffffn;
          rsi = 1n;
        } else if (i === 3) {
          rdi = 0x7fffffffn;
          rsi = 0x80000000n;
        } else if (i === 4) {
          rdi = rsi;
        }
        const regs = {
          rdi,
          rsi,
          rdx,
          rcx,
          rax0: useEdge ? rng.pick(EDGE_VALUES_64) : rng.next(),
          r8_0: rng.next(),
          r9_0: rng.next(),
          r10_0: rng.next(),
          r11_0: rng.next(),
          rbx0: rng.next(),
          rbp0: rng.next(),
          r12_0: rng.next(),
          r13_0: rng.next(),
          r14_0: rng.next(),
          r15_0: rng.next(),
        };
        const flagsMask = ALL_FLAG_MASKS[i % 16];
        pushCase(snip, regs, flagsMask, null);
      }
    }

    console.log(
      `[hw45c-fuzz] Generated ${cases.length} differential test cases across ${snippets.length} unique x86_64 snippets`
    );
    assert.ok(cases.length >= 10000, `Expected >= 10000 differential checks, got ${cases.length}`);

    // Write snippets.tsv and cases.tsv
    const snippetsTsv = path.join(tmpDir, 'snippets.tsv');
    const casesTsv = path.join(tmpDir, 'cases.tsv');
    fs.writeFileSync(snippetsTsv, snippets.map((s) => `${s.id}\t${s.hex}`).join('\n') + '\n');
    const caseLines = cases.map(
      (c) =>
        `${c.cid}\t${c.snip.hex}\t` +
        `${fmt64(c.regs.rdi)}\t${fmt64(c.regs.rsi)}\t${fmt64(c.regs.rdx)}\t${fmt64(c.regs.rcx)}\t` +
        `${fmt64(c.regs.rax0)}\t${fmt64(c.regs.r8_0)}\t${fmt64(c.regs.r9_0)}\t${fmt64(c.regs.r10_0)}\t${fmt64(c.regs.r11_0)}\t` +
        `${fmt64(c.regs.rbx0)}\t${fmt64(c.regs.rbp0)}\t${fmt64(c.regs.r12_0)}\t${fmt64(c.regs.r13_0)}\t${fmt64(c.regs.r14_0)}\t${fmt64(c.regs.r15_0)}\t` +
        `${c.flagsMask.toString(16)}`
    );
    fs.writeFileSync(casesTsv, caseLines.join('\n') + '\n');

    // -------------------------------------------------------------------------
    // Step 5: Compile & run live AMD x86_64 silicon C harness
    // -------------------------------------------------------------------------
    const tCpu0 = Date.now();
    const harnessCPath = path.join(tmpDir, 'silicon_harness.c');
    const harnessBinPath = path.join(tmpDir, 'silicon_harness');
    const cpuOutTsv = path.join(tmpDir, 'cpu_out.tsv');
    fs.writeFileSync(harnessCPath, SILICON_HARNESS_C);
    const ccHarness = runCmd(CLANG_BIN, ['-O2', '-Wall', '-Wextra', harnessCPath, '-o', harnessBinPath]);
    if (ccHarness.status !== 0) {
      throw new Error(`Failed compiling silicon_harness.c:\n${ccHarness.stderr}`);
    }
    const cpuRun = runCmd(harnessBinPath, [casesTsv, cpuOutTsv]);
    if (cpuRun.status !== 0) {
      throw new Error(`Silicon harness failed (rc=${cpuRun.status}):\n${cpuRun.stderr}`);
    }
    const cpuMs = Date.now() - tCpu0;
    console.log(`[hw45c-fuzz] Executed ${cases.length} live AMD x86_64 silicon runs in ${cpuMs}ms`);

    // -------------------------------------------------------------------------
    // Step 6: Run Lean 4.35 `#eval` of `X86_64Sem.execX86Abi` on EXACT same cases
    // -------------------------------------------------------------------------
    const tLean0 = Date.now();
    const leanDecodeOut = path.join(tmpDir, 'lean_decode.tsv');
    const leanEvalOut = path.join(tmpDir, 'lean_eval.tsv');
    const leanNegOut = path.join(tmpDir, 'lean_neg.tsv');
    const leanOraclePath = path.join(tmpDir, 'lean_oracle.lean');
    fs.writeFileSync(
      leanOraclePath,
      buildLeanOracleScript(snippetsTsv, casesTsv, leanDecodeOut, leanEvalOut, leanNegOut)
    );
    const leanRun = runCmd(LEAN_BIN, [leanOraclePath], {
      env: { ...process.env, LEAN_PATH: oleanDir },
    });
    if (leanRun.status !== 0) {
      throw new Error(`Lean 4.35 #eval oracle failed:\n${leanRun.stdout}\n${leanRun.stderr}`);
    }
    const leanMs = Date.now() - tLean0;
    console.log(`[hw45c-fuzz] Executed Lean 4.35 #eval on ${cases.length} cases in ${leanMs}ms`);
    console.log(`  ${leanRun.stdout.trim()}`);

    // -------------------------------------------------------------------------
    // Step 7: Cross-check instruction decode offsets & lengths vs LLVM 21 llvm-objdump
    // -------------------------------------------------------------------------
    const leanDecodeMap = new Map();
    for (const line of fs.readFileSync(leanDecodeOut, 'utf8').trim().split('\n')) {
      if (!line) continue;
      const [id, status, spans] = line.split('\t');
      leanDecodeMap.set(id, { status, spans });
    }
    let totalDecodedInstrs = 0;
    const decodeMismatches = [];
    for (const snip of snippets) {
      const ld = leanDecodeMap.get(snip.id);
      const llvmSpans = snip.llvmInstrs.map((i) => `${i.offset}:${i.len}`).join(',');
      totalDecodedInstrs += snip.llvmInstrs.length;
      if (!ld || ld.status !== 'OK' || ld.spans !== llvmSpans) {
        decodeMismatches.push({
          id: snip.id,
          hex: snip.hex,
          llvmSpans,
          leanStatus: ld?.status || 'MISSING',
          leanSpans: ld?.spans || '',
        });
      }
    }
    console.log(
      `[hw45c-fuzz] LLVM 21 llvm-objdump decode-length cross-check: ${snippets.length} snippets, ${totalDecodedInstrs} instructions, ${decodeMismatches.length} mismatches`
    );

    // -------------------------------------------------------------------------
    // Step 8: Field-by-field silicon-vs-Lean differential comparison
    // -------------------------------------------------------------------------
    const cpuLines = fs.readFileSync(cpuOutTsv, 'utf8').trim().split('\n');
    const leanLines = fs.readFileSync(leanEvalOut, 'utf8').trim().split('\n');
    assert.equal(cpuLines.length, cases.length, `CPU output count mismatch: ${cpuLines.length} != ${cases.length}`);
    assert.equal(leanLines.length, cases.length, `Lean output count mismatch: ${leanLines.length} != ${cases.length}`);

    const mismatches = [];
    const perClass = {};
    let definedFlagChecks = 0;
    let poisonFlagsObserved = { zf: 0, sf: 0, of: 0, cf: 0 };
    let corpusOracleChecks = 0;

    for (let i = 0; i < cases.length; i++) {
      const c = cases[i];
      const cls = c.snip.cls;
      if (!perClass[cls]) {
        perClass[cls] = { snippets: new Set(), checks: 0, mismatches: 0, poisonFlags: 0 };
      }
      perClass[cls].snippets.add(c.snip.id);
      perClass[cls].checks++;

      const cp = cpuLines[i].split('\t');
      const lp = leanLines[i].split('\t');
      assert.equal(Number(cp[0]), c.cid);
      assert.equal(Number(lp[0]), c.cid);

      if (lp[1] !== 'OK') {
        perClass[cls].mismatches++;
        mismatches.push({ cid: c.cid, id: c.snip.id, hex: c.snip.hex, reason: 'LEAN_RETURNED_NONE' });
        continue;
      }

      const regNames = ['rax', 'rbx', 'rbp', 'r12', 'r13', 'r14', 'r15'];
      let caseFailed = false;
      for (let r = 0; r < regNames.length; r++) {
        const cpuVal = cp[1 + r];
        const leanVal = lp[2 + r];
        if (cpuVal !== leanVal) {
          caseFailed = true;
          mismatches.push({
            cid: c.cid,
            id: c.snip.id,
            hex: c.snip.hex,
            field: regNames[r],
            cpu: cpuVal,
            lean: leanVal,
            rdi: fmt64(c.regs.rdi),
            rsi: fmt64(c.regs.rsi),
            rdx: fmt64(c.regs.rdx),
            rcx: fmt64(c.regs.rcx),
          });
        }
      }

      // Check RSP & retPc ABI invariant from Lean
      if (lp[13] !== '1') {
        caseFailed = true;
        mismatches.push({ cid: c.cid, id: c.snip.id, field: 'rsp_retPc', lean: lp[13] });
      }

      // Check corpus expected_outputs oracle too!
      if (c.expectedCorpusOut !== null) {
        corpusOracleChecks++;
        const expHex = fmt64(c.expectedCorpusOut);
        if (cp[1] !== expHex || lp[2] !== expHex) {
          caseFailed = true;
          mismatches.push({
            cid: c.cid,
            id: c.snip.id,
            field: 'corpus_expected_output',
            expected: expHex,
            cpu: cp[1],
            lean: lp[2],
          });
        }
      }

      // Check all 4 flags (ZF, SF, OF, CF)
      const flagNames = ['zf', 'sf', 'of', 'cf'];
      for (let f = 0; f < 4; f++) {
        const cpuF = cp[8 + f];
        const leanF = lp[9 + f];
        if (leanF === 'P') {
          poisonFlagsObserved[flagNames[f]]++;
          perClass[cls].poisonFlags++;
        } else {
          definedFlagChecks++;
          if (cpuF !== leanF) {
            caseFailed = true;
            mismatches.push({
              cid: c.cid,
              id: c.snip.id,
              hex: c.snip.hex,
              field: `flag_${flagNames[f]}`,
              cpu: cpuF,
              lean: leanF,
              initFlags: c.flagsMask.toString(16),
              rdi: fmt64(c.regs.rdi),
              rsi: fmt64(c.regs.rsi),
              rcx: fmt64(c.regs.rcx),
            });
          }
        }
      }

      // Verify expected poison flags are actually poisoned in Lean!
      for (const pf of c.snip.expectPoison) {
        const fIdx = flagNames.indexOf(pf);
        if (lp[9 + fIdx] !== 'P') {
          caseFailed = true;
          mismatches.push({
            cid: c.cid,
            id: c.snip.id,
            field: `expected_poison_${pf}`,
            lean: lp[9 + fIdx],
          });
        }
      }

      // For variable-CL shift/rotate snippets, verify exact poison boundary
      if (c.snip.clMode) {
        const mask = c.snip.width === 64 ? 63n : 31n;
        const m = Number(c.regs.rcx & mask);
        const expectOfPoison = m > 1;
        const gotOfPoison = lp[11] === 'P';
        if (expectOfPoison !== gotOfPoison) {
          caseFailed = true;
          mismatches.push({
            cid: c.cid,
            id: c.snip.id,
            field: 'cl_shift_of_poison_boundary',
            clMasked: m,
            expectedPoison: expectOfPoison,
            got: lp[11],
          });
        }
        if (c.snip.width === 16 && !c.snip.isRot) {
          const expectCfPoison = m > 16;
          const gotCfPoison = lp[12] === 'P';
          if (expectCfPoison !== gotCfPoison) {
            caseFailed = true;
            mismatches.push({
              cid: c.cid,
              id: c.snip.id,
              field: 'cl_shift16_cf_poison_boundary',
              clMasked: m,
              expectedPoison: expectCfPoison,
              got: lp[12],
            });
          }
        }
      }

      if (caseFailed) perClass[cls].mismatches++;
    }

    // -------------------------------------------------------------------------
    // Step 9: Check negative fail-closed tests
    // -------------------------------------------------------------------------
    const negResults = [];
    let negFailures = 0;
    for (const line of fs.readFileSync(leanNegOut, 'utf8').trim().split('\n')) {
      if (!line) continue;
      const [name, status] = line.split('\t');
      const rejected = status === 'REJECTED_NONE';
      if (!rejected) negFailures++;
      negResults.push({ name, status, rejected });
    }

    // Format per-class summary
    const perClassSummary = {};
    for (const [k, v] of Object.entries(perClass)) {
      perClassSummary[k] = {
        unique_snippets: v.snippets.size,
        checks: v.checks,
        mismatches: v.mismatches,
        poison_flags_observed: v.poisonFlags,
      };
    }

    const totalMs = Date.now() - tStart;
    const passed =
      mismatches.length === 0 &&
      decodeMismatches.length === 0 &&
      negFailures === 0 &&
      cases.length >= 10000;

    const receipt = {
      schema: 'noble-hw45c-silicon-fuzz-receipt/v1',
      milestone: 'GPU-HW-45C-1',
      generated_at_utc: new Date().toISOString(),
      status: passed ? 'PASS' : 'FAIL',
      host_silicon: {
        arch: os.arch(),
        platform: os.platform(),
        cpu_model: cpuModel,
        execution_mode: 'mmap(PROT_READ|PROT_WRITE|PROT_EXEC) + inline-asm System V trampoline',
      },
      toolchains: {
        clang: clangVer,
        llvm_objdump: objdumpVer,
        lean: leanVer,
        x86_64_sem_sha256: sha256File(path.join(PROOF_DIR, 'X86_64Sem.lean')),
        noble_ssa_sem_sha256: sha256File(path.join(PROOF_DIR, 'NobleSsaSem.lean')),
      },
      summary: {
        total_silicon_vs_lean_checks: cases.length,
        unique_machine_code_snippets: snippets.length,
        mismatches: mismatches.length,
        defined_flag_bit_checks: definedFlagChecks,
        poison_flags_verified: poisonFlagsObserved,
        llvm_objdump_decoded_snippets: snippets.length,
        llvm_objdump_decoded_instructions: totalDecodedInstrs,
        llvm_objdump_decode_length_mismatches: decodeMismatches.length,
        crossover_corpus_o3_functions_tested: decodedCorpusTasks.length,
        crossover_corpus_expected_output_checks: corpusOracleChecks,
        negative_fail_closed_checks: negResults.length,
        negative_fail_closed_rejected: negResults.filter((r) => r.rejected).length,
      },
      instruction_classes: perClassSummary,
      llvm_o3_crossover_tasks_tested: decodedCorpusTasks,
      negative_fail_closed_results: negResults,
      timings_ms: {
        olean_compile_ms: oleanMs,
        silicon_c_compile_and_exec_ms: cpuMs,
        lean_eval_oracle_ms: leanMs,
        total_ms: totalMs,
      },
      sample_mismatches: mismatches.slice(0, 20),
      sample_decode_mismatches: decodeMismatches.slice(0, 20),
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n');

    console.log('\n=== GPU-HW-45C-1 Silicon Differential Fuzzing Summary ===');
    console.log(`  Status:                    ${receipt.status}`);
    console.log(`  Total silicon-vs-Lean:     ${cases.length} checks (${snippets.length} snippets)`);
    console.log(`  Mismatches:                ${mismatches.length}`);
    console.log(`  Defined flag-bit checks:   ${definedFlagChecks}`);
    console.log(`  Poison flags verified:     ${JSON.stringify(poisonFlagsObserved)}`);
    console.log(`  LLVM objdump cross-check:  ${totalDecodedInstrs} instrs, ${decodeMismatches.length} mismatches`);
    console.log(`  Crossover -O3 tasks:       ${decodedCorpusTasks.length} funcs (${corpusOracleChecks} oracle checks)`);
    console.log(`  Negative fail-closed:      ${negResults.length - negFailures}/${negResults.length} rejected`);
    console.log(`  Receipt written to:        ${RECEIPT_PATH}`);
    console.log(`  Total elapsed:             ${totalMs}ms`);

    if (!passed) {
      if (mismatches.length > 0) {
        console.error('First mismatches:', JSON.stringify(mismatches.slice(0, 10), null, 2));
      }
      if (decodeMismatches.length > 0) {
        console.error('First decode mismatches:', JSON.stringify(decodeMismatches.slice(0, 10), null, 2));
      }
      process.exit(1);
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

await main();
