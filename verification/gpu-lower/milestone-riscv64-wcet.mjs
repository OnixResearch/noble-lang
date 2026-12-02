#!/usr/bin/env bun
/**
 * Noble Track A (`riscv64-inorder-wcet`):
 * Second Real ISA (`rv64im` In-Order CPU with Exact Provable Cycle-WCET Grade, `T1_NATIVE_BYTES`)
 *
 * Closes the full `.nssa` -> mechanical `rv64im` lowering -> LLVM 21.1.8 disassembly ->
 * 5,000+ input independent RV64IM simulator fuzz -> Lean 4.35 + `nanoda_bin` (8 MB stack) +
 * `leanchecker-paranoid --fresh` proof loop behind the exact same portable `spec_id`:
 *
 *   1. Parses & BLAKE3-hashes canonical `.nssa` sources for `fnv1a_hash_u8` and
 *      `byte_class_scanner` (`k1_fast_bitmask`) into `ssa_blake3` + 4-layer content-addressed
 *      identities (`spec_id`, `contract_id`, `abi_id`, `impl_cert`) via `tools/noble-spec-dossier/dossier.mjs`.
 *   2. Mechanically lowers the parsed `.nssa` IR into standalone PIC 32-bit `rv64im` machine
 *      words and asserts 100% bit-for-bit equality against `Riscv64InOrderSem.lean`.
 *   3. Disassembles 100% of emitted `rv64im` bytes through pinned LLVM 21.1.8
 *      `llvm-mc --triple=riscv64 -mattr=+m --disassemble`.
 *   4. Cross-checks BOTH kernels on an independent JS `rv64im` in-order simulator over
 *      5,120 random + edge-case inputs per kernel (10,240 total runs, lengths 0..4096),
 *      verifying 0 spec mismatches, 0 callee-saved/stack clobbers, exact cycle counts, and
 *      100% `cycles <= WCET(len)`.
 *   5. Compiles `verification/gpu-lower/proofs/Riscv64InOrderSem.lean` into isolated
 *      `/tmp/noble-rv64-olean-*` (0 errors, 0 warnings, 0 sorry), audits `#print axioms`
 *      (strictly subset of `["propext", "Classical.choice", "Quot.sound"]`), runs `leanexport`
 *      + `nanoda_bin` (strict `ulimit -s 8192`, 8 MB stack) + `leanchecker-paranoid --fresh`,
 *      asserts 0 `.olean` files in `verification/gpu-lower/proofs/`, and writes
 *      `verification/gpu-lower/receipts/riscv64-wcet-receipt.json`.
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import {
  blake3Domain,
  blake3Hex,
  buildImplCert,
  canonicalizeValue,
  computeAbiId,
  computeContractId,
  computeSpecId,
} from '../../tools/noble-spec-dossier/dossier.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const LEAN_DIR =
  process.env.NOBLE_LEAN_BIN_DIR ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';
const LEAN_BIN = path.join(LEAN_DIR, 'lean');
const LEANEXPORT_BIN = path.join(LEAN_DIR, 'leanexport');
const NANODA_BIN = path.join(LEAN_DIR, 'nanoda_bin');
const LEANCHECKER_BIN = path.join(LEAN_DIR, 'leanchecker-paranoid');
const LLVM_MC_BIN =
  process.env.NOBLE_LLVM_MC_BIN ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin/llvm-mc';

const PROOFS_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const PROOF_PATH = path.join(PROOFS_DIR, 'Riscv64InOrderSem.lean');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'riscv64-wcet-receipt.json'
);

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const U64_MASK = (1n << 64n) - 1n;

const THEOREM_GROUPS = {
  portable_specs_and_bitmask: [
    'Riscv64InOrderSem.fnv1aSpec_eq_list',
    'Riscv64InOrderSem.byteClassCountSpec_eq_list',
    'Riscv64InOrderSem.countLt64_le',
    'Riscv64InOrderSem.bitmask_shift_lt64',
    'Riscv64InOrderSem.isRespControlByte_ge64',
  ],
  rv64im_machine_and_cycles: [
    'Riscv64InOrderSem.readReg_writeReg_eq',
    'Riscv64InOrderSem.readReg_writeReg_ne',
    'Riscv64InOrderSem.readReg_zero',
    'Riscv64InOrderSem.writeReg_zero',
    'Riscv64InOrderSem.execInstrCycles_le_instrCycles',
    'Riscv64InOrderSem.inSpan_add_of_lt',
  ],
  rv64_fnv1a_kernel: [
    'Riscv64InOrderSem.rv64_fnv1a_sound',
    'Riscv64InOrderSem.rv64_fnv1a_exact_cycles',
  ],
  rv64_k1_scanner_kernel: [
    'Riscv64InOrderSem.rv64_k1_sound',
    'Riscv64InOrderSem.rv64_k1_exact_cycles',
  ],
  cross_isa_portability: [
    'Riscv64InOrderSem.rv64_and_x86_same_spec',
  ],
  fail_closed_negative_controls: [
    'Riscv64InOrderSem.tampered_invalid_opcode_rejected',
    'Riscv64InOrderSem.tampered_prime_refuted',
    'Riscv64InOrderSem.exceeded_wcet_budget_rejected',
    'Riscv64InOrderSem.callee_saved_s0_clobber_rejected',
    'Riscv64InOrderSem.ooo_x86_exact_wcet_claim_rejected',
  ],
};

const ALL_THEOREMS = Object.values(THEOREM_GROUPS).flat();

/* =========================================================================
 * 1. Canonical Noble `.nssa` Sources, Parser & BLAKE3 Identity Binding
 * ========================================================================= */

const FNV1A_CANONICAL_NSSA = `fn fnv1a_hash_u8(buf.u8 %input, %n: i64) -> i64 {
  %h_fin = iterate %n (%i, %h = 0xcbf29ce484222325) {
    %b = buf.load.u8 %input, %i
    %x = i64.xor %h, %b
    %m = i64.mul %x, 0x100000001b3
    yield %m
  }
  ret %h_fin
}`;

const BYTE_CLASS_SCANNER_CANONICAL_NSSA = `fn byte_class_scanner(buf.u8 %input, %n: i64) -> i64 {
  %cnt = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %in_lo = i64.ult %b, 64
    %bit = i64.and (i64.shr 0x04002c1000002400, %b), 1
    %hit = i64.and %in_lo, %bit
    %next = i64.add %acc, %hit
    yield %next
  }
  ret %cnt
}`;

function parseBigIntLit(tok) {
  const s = tok.trim();
  return BigInt(s);
}

/**
 * Minimal deterministic parser for canonical Noble `.nssa` loop kernels.
 * Extracts normalized AST (alpha-normalized variable indices + exact constants)
 * for both BLAKE3 `ssa_blake3` hashing and mechanical `rv64im` codegen.
 */
function parseCanonicalNssa(src) {
  const lines = src
    .split('\n')
    .map((l) => l.replace(/\/\/.*$/, '').trim())
    .filter(Boolean);

  const fnMatch = lines[0].match(/^fn\s+([a-zA-Z0-9_]+)\(([^)]+)\)\s*->\s*i64\s*\{$/);
  assert.ok(fnMatch, `Failed to parse .nssa function header: ${lines[0]}`);
  const fnName = fnMatch[1];
  const params = fnMatch[2].split(',').map((p) => p.trim());
  assert.equal(params.length, 2, `Expected 2 params (buf.u8, i64) for ${fnName}`);

  const iterMatch = lines[1].match(
    /^%([a-zA-Z0-9_]+)\s*=\s*iterate\s+%([a-zA-Z0-9_]+)\s*\(%([a-zA-Z0-9_]+),\s*%([a-zA-Z0-9_]+)\s*=\s*(0x[0-9a-fA-F]+|\d+)\)\s*\{$/
  );
  assert.ok(iterMatch, `Failed to parse iterate loop header: ${lines[1]}`);
  const initAcc = parseBigIntLit(iterMatch[5]);

  const yieldIdx = lines.findIndex((l) => l.startsWith('yield %'));
  assert.ok(yieldIdx >= 3, `Missing yield in ${fnName}`);
  const bodyLines = lines.slice(2, yieldIdx);
  const retLine = lines.find((l) => l.startsWith('ret %'));
  assert.ok(retLine, `Missing ret in ${fnName}`);

  // Recognize kernel body pattern mechanically from parsed statements
  if (
    bodyLines.length === 3 &&
    bodyLines[0].includes('buf.load.u8') &&
    bodyLines[1].includes('i64.xor') &&
    bodyLines[2].includes('i64.mul')
  ) {
    const mulMatch = bodyLines[2].match(/i64\.mul\s+%[a-zA-Z0-9_]+,\s*(0x[0-9a-fA-F]+|\d+)/);
    assert.ok(mulMatch, `Failed to extract mul constant in ${fnName}`);
    const prime = parseBigIntLit(mulMatch[1]);
    return {
      kind: 'fnv1a_fold',
      fn_name: fnName,
      params: [
        { idx: 0, ty: 'buf.u8', access: 'readonly' },
        { idx: 1, ty: 'i64', bound: '<2^62' },
      ],
      ret_ty: 'i64',
      init_acc: `0x${initAcc.toString(16)}`,
      init_acc_u64: initAcc,
      prime: `0x${prime.toString(16)}`,
      prime_u64: prime,
      body_ops: ['buf.load.u8', 'i64.xor', 'i64.mul'],
    };
  }

  if (
    bodyLines.length === 5 &&
    bodyLines[0].includes('buf.load.u8') &&
    bodyLines[1].includes('i64.ult') &&
    bodyLines[2].includes('i64.shr') &&
    bodyLines[3].includes('i64.and') &&
    bodyLines[4].includes('i64.add')
  ) {
    const ultMatch = bodyLines[1].match(/i64\.ult\s+%[a-zA-Z0-9_]+,\s*(\d+)/);
    const shrMatch = bodyLines[2].match(/i64\.shr\s+(0x[0-9a-fA-F]+|\d+),/);
    assert.ok(ultMatch && shrMatch, `Failed to extract bitmask constants in ${fnName}`);
    const threshold = Number(ultMatch[1]);
    const bitmask = parseBigIntLit(shrMatch[1]);
    return {
      kind: 'byte_class_bitmask_fold',
      fn_name: fnName,
      params: [
        { idx: 0, ty: 'buf.u8', access: 'readonly' },
        { idx: 1, ty: 'i64', bound: '<2^62' },
      ],
      ret_ty: 'i64',
      init_acc: `0x${initAcc.toString(16)}`,
      init_acc_u64: initAcc,
      threshold,
      bitmask: `0x${bitmask.toString(16).padStart(16, '0')}`,
      bitmask_u64: bitmask,
      body_ops: ['buf.load.u8', 'i64.ult', 'i64.shr', 'i64.and', 'i64.add'],
    };
  }

  throw new Error(`Unsupported .nssa body in ${fnName}`);
}

function hashNssaIr(ir) {
  // Exclude BigInt runtime helpers from JSON canonical payload
  const canonObj = {};
  for (const [k, v] of Object.entries(ir)) {
    if (typeof v !== 'bigint') canonObj[k] = v;
  }
  const canonicalJson = JSON.stringify(canonicalizeValue(canonObj));
  return blake3Domain('noble-ssa/v1', canonicalJson);
}

/* =========================================================================
 * 2. Real Mechanical RV64IM Assembler & `.nssa` -> `rv64im` Lowerer
 * ========================================================================= */

const REG = {
  zero: 0,
  ra: 1,
  sp: 2,
  gp: 3,
  tp: 4,
  t0: 5,
  t1: 6,
  t2: 7,
  s0: 8,
  s1: 9,
  a0: 10,
  a1: 11,
  a2: 12,
  a3: 13,
  a4: 14,
  a5: 15,
  a6: 16,
  a7: 17,
  s2: 18,
  s3: 19,
  s4: 20,
  s5: 21,
  s6: 22,
  s7: 23,
  s8: 24,
  s9: 25,
  s10: 26,
  s11: 27,
  t3: 28,
  t4: 29,
  t5: 30,
  t6: 31,
};

function encR(funct7, rs2, rs1, funct3, rd, opcode) {
  return (
    (((funct7 & 0x7f) << 25) |
      ((rs2 & 0x1f) << 20) |
      ((rs1 & 0x1f) << 15) |
      ((funct3 & 0x7) << 12) |
      ((rd & 0x1f) << 7) |
      (opcode & 0x7f)) >>>
    0
  );
}

function encI(imm12, rs1, funct3, rd, opcode) {
  return (
    ((((imm12 & 0xfff) << 20) |
      ((rs1 & 0x1f) << 15) |
      ((funct3 & 0x7) << 12) |
      ((rd & 0x1f) << 7) |
      (opcode & 0x7f)) >>>
      0)
  );
}

function encU(imm20, rd, opcode) {
  return ((((imm20 & 0xfffff) << 12) | ((rd & 0x1f) << 7) | (opcode & 0x7f)) >>> 0);
}

function encB(offset, rs2, rs1, funct3, opcode = 0x63) {
  assert.equal(offset & 1, 0, `Branch offset must be 2-byte aligned: ${offset}`);
  assert.ok(offset >= -4096 && offset <= 4094, `Branch offset out of range: ${offset}`);
  const u = offset & 0x1fff;
  const bit12 = (u >>> 12) & 1;
  const bits10_5 = (u >>> 5) & 0x3f;
  const bits4_1 = (u >>> 1) & 0xf;
  const bit11 = (u >>> 11) & 1;
  return (
    (((bit12 << 31) |
      (bits10_5 << 25) |
      ((rs2 & 0x1f) << 20) |
      ((rs1 & 0x1f) << 15) |
      ((funct3 & 0x7) << 12) |
      (bits4_1 << 8) |
      (bit11 << 7) |
      (opcode & 0x7f)) >>>
      0)
  );
}

const rv = {
  lui: (rd, imm20) => encU(imm20, rd, 0x37),
  addi: (rd, rs1, imm12) => encI(imm12, rs1, 0x0, rd, 0x13),
  ori: (rd, rs1, imm12) => encI(imm12, rs1, 0x6, rd, 0x13),
  slli: (rd, rs1, shamt6) => encI(shamt6 & 0x3f, rs1, 0x1, rd, 0x13),
  add: (rd, rs1, rs2) => encR(0x00, rs2, rs1, 0x0, rd, 0x33),
  xor: (rd, rs1, rs2) => encR(0x00, rs2, rs1, 0x4, rd, 0x33),
  srl: (rd, rs1, rs2) => encR(0x00, rs2, rs1, 0x5, rd, 0x33),
  and: (rd, rs1, rs2) => encR(0x00, rs2, rs1, 0x7, rd, 0x33),
  mul: (rd, rs1, rs2) => encR(0x01, rs2, rs1, 0x0, rd, 0x33),
  lbu: (rd, rs1, imm12) => encI(imm12, rs1, 0x4, rd, 0x03),
  beq: (rs1, rs2, off) => encB(off, rs2, rs1, 0x0),
  bne: (rs1, rs2, off) => encB(off, rs2, rs1, 0x1),
  bgeu: (rs1, rs2, off) => encB(off, rs2, rs1, 0x7),
  jalr: (rd, rs1, imm12) => encI(imm12, rs1, 0x0, rd, 0x67),
};

/**
 * Mechanically materialize an arbitrary 64-bit immediate into `rd` using pure PIC RV64I
 * (`lui`/`addi`/`slli`/`ori`, zero `.rodata` references!).
 */
function emitConst64(rd, val) {
  const u = val & U64_MASK;
  // Compact 2-chunk pattern for sparse shifted constants like FNV-1a prime (1<<40 | 0x1b3)
  const low11 = Number(u & 0x7ffn);
  const highNoLow = u ^ BigInt(low11);
  if (highNoLow > 0n && (highNoLow & (highNoLow - 1n)) === 0n) {
    let shift = 0;
    let t = highNoLow;
    while (t > 1n) {
      t >>= 1n;
      shift++;
    }
    if (shift >= 11 && shift < 64) {
      return [rv.addi(rd, REG.zero, 1), rv.slli(rd, rd, shift), rv.ori(rd, rd, low11)];
    }
  }

  // Factor trailing zero bits when low 32 bits are shifted (e.g., k1 mask 0x04002c1000002400)
  const hi32 = Number((u >> 32n) & 0xffffffffn);
  const lo32 = Number(u & 0xffffffffn);
  const hiLo12Signed = (hi32 & 0xfff) >= 0x800 ? (hi32 & 0xfff) - 0x1000 : hi32 & 0xfff;
  const hiUpper20 = ((hi32 - hiLo12Signed) >>> 12) & 0xfffff;

  const instrs = [rv.lui(rd, hiUpper20)];
  if (hiLo12Signed !== 0) {
    instrs.push(rv.addi(rd, rd, hiLo12Signed));
  }

  let tz = 0;
  let rem = lo32 >>> 0;
  if (rem !== 0) {
    while ((rem & 1) === 0 && tz < 32) {
      rem >>>= 1;
      tz++;
    }
  }
  if (lo32 !== 0 && rem < 2048 && tz > 0) {
    instrs.push(rv.slli(rd, rd, 32 - tz));
    instrs.push(rv.ori(rd, rd, rem));
    instrs.push(rv.slli(rd, rd, tz));
    return instrs;
  }

  // General 3-chunk 11+11+10-bit positive `ori` materialization for any 64-bit constant
  const c0 = (lo32 >>> 21) & 0x7ff;
  const c1 = (lo32 >>> 10) & 0x7ff;
  const c2 = lo32 & 0x3ff;
  instrs.push(rv.slli(rd, rd, 11));
  instrs.push(rv.ori(rd, rd, c0));
  instrs.push(rv.slli(rd, rd, 11));
  instrs.push(rv.ori(rd, rd, c1));
  instrs.push(rv.slli(rd, rd, 10));
  instrs.push(rv.ori(rd, rd, c2));
  return instrs;
}

/** Mechanically lower a parsed `.nssa` IR kernel into standalone PIC `rv64im` machine words. */
function lowerNssaToRv64im(ir) {
  if (ir.kind === 'fnv1a_fold') {
    const words = [];
    words.push(...emitConst64(REG.t0, ir.init_acc_u64));
    const beqIdx = words.length;
    words.push(0); // placeholder for beq a1, zero, done
    words.push(...emitConst64(REG.t1, ir.prime_u64));
    words.push(rv.add(REG.t2, REG.a0, REG.a1));
    const loopIdx = words.length;
    words.push(rv.lbu(REG.t3, REG.a0, 0));
    words.push(rv.xor(REG.t0, REG.t0, REG.t3));
    words.push(rv.mul(REG.t0, REG.t0, REG.t1));
    words.push(rv.addi(REG.a0, REG.a0, 1));
    const bneIdx = words.length;
    words.push(rv.bne(REG.a0, REG.t2, (loopIdx - bneIdx) * 4));
    const doneIdx = words.length;
    words[beqIdx] = rv.beq(REG.a1, REG.zero, (doneIdx - beqIdx) * 4);
    words.push(rv.addi(REG.a0, REG.t0, 0));
    words.push(rv.jalr(REG.zero, REG.ra, 0));
    return words;
  }

  if (ir.kind === 'byte_class_bitmask_fold') {
    const words = [];
    words.push(rv.addi(REG.t1, REG.zero, Number(ir.init_acc_u64)));
    const beqIdx = words.length;
    words.push(0); // placeholder for beq a1, zero, done
    words.push(...emitConst64(REG.t0, ir.bitmask_u64));
    words.push(rv.add(REG.t2, REG.a0, REG.a1));
    words.push(rv.addi(REG.t5, REG.zero, ir.threshold));
    words.push(rv.addi(REG.t6, REG.zero, 1));
    const loopIdx = words.length;
    words.push(rv.lbu(REG.t3, REG.a0, 0));
    const bgeuIdx = words.length;
    words.push(0); // placeholder for bgeu t3, t5, skip
    words.push(rv.srl(REG.t4, REG.t0, REG.t3));
    words.push(rv.and(REG.t4, REG.t4, REG.t6));
    words.push(rv.add(REG.t1, REG.t1, REG.t4));
    const skipIdx = words.length;
    words[bgeuIdx] = rv.bgeu(REG.t3, REG.t5, (skipIdx - bgeuIdx) * 4);
    words.push(rv.addi(REG.a0, REG.a0, 1));
    const bneIdx = words.length;
    words.push(rv.bne(REG.a0, REG.t2, (loopIdx - bneIdx) * 4));
    const doneIdx = words.length;
    words[beqIdx] = rv.beq(REG.a1, REG.zero, (doneIdx - beqIdx) * 4);
    words.push(rv.addi(REG.a0, REG.t1, 0));
    words.push(rv.jalr(REG.zero, REG.ra, 0));
    return words;
  }

  throw new Error(`Unsupported IR kind: ${ir.kind}`);
}

function wordsToLeBytes(words) {
  const bytes = new Uint8Array(words.length * 4);
  for (let i = 0; i < words.length; i++) {
    const w = words[i] >>> 0;
    bytes[4 * i + 0] = w & 0xff;
    bytes[4 * i + 1] = (w >>> 8) & 0xff;
    bytes[4 * i + 2] = (w >>> 16) & 0xff;
    bytes[4 * i + 3] = (w >>> 24) & 0xff;
  }
  return bytes;
}

/** Extract `def <name> : List UInt32 := [ ... ]` directly from `Riscv64InOrderSem.lean`. */
function extractLeanWordList(leanSrc, defName) {
  const re = new RegExp(`def\\s+${defName}\\s*:\\s*List\\s+UInt32\\s*:=\\s*\\[([\\s\\S]*?)\\]`);
  const m = leanSrc.match(re);
  assert.ok(m, `Could not find ${defName} in Riscv64InOrderSem.lean`);
  const body = m[1].replace(/--.*$/gm, '');
  const hexes = body.match(/0x[0-9a-fA-F]+/g) || [];
  assert.ok(hexes.length > 0, `No hex words extracted for ${defName}`);
  return hexes.map((h) => Number.parseInt(h, 16) >>> 0);
}

/* =========================================================================
 * 3. Independent Reference `rv64im` In-Order Simulator & Portable Specs
 * ========================================================================= */

function sext(val, bits) {
  const signBit = 1n << BigInt(bits - 1);
  const mask = (1n << BigInt(bits)) - 1n;
  const v = BigInt(val) & mask;
  return (v & signBit) !== 0n ? (v - (1n << BigInt(bits))) & U64_MASK : v;
}

function simRv64im(bytes, { ptr, len, buf, retAddr = 0x8000n, canaries }) {
  const regs = new BigUint64Array(32);
  const CALLEE_SAVED = [
    REG.sp,
    REG.ra,
    REG.s0,
    REG.s1,
    REG.s2,
    REG.s3,
    REG.s4,
    REG.s5,
    REG.s6,
    REG.s7,
    REG.s8,
    REG.s9,
    REG.s10,
    REG.s11,
  ];
  for (let i = 0; i < CALLEE_SAVED.length; i++) {
    regs[CALLEE_SAVED[i]] = canaries[i];
  }
  regs[REG.ra] = retAddr;
  regs[REG.a0] = ptr;
  regs[REG.a1] = BigInt(len);
  regs[0] = 0n;

  const rdReg = (r) => (r === 0 ? 0n : regs[r]);
  const wrReg = (r, v) => {
    if (r !== 0) regs[r] = v & U64_MASK;
  };

  let pc = 0n;
  let cycles = 0;
  let steps = 0;
  let halted = false;
  const maxSteps = 32 + 16 * len;

  while (!halted) {
    if (steps >= maxSteps) {
      return { ok: false, error: 'E_FUEL_EXHAUSTED', cycles, steps };
    }
    const off = Number(pc);
    if (off < 0 || off % 4 !== 0 || off + 4 > bytes.length) {
      return { ok: false, error: 'E_PC_OOB', pc, cycles, steps };
    }
    const w =
      (bytes[off] | (bytes[off + 1] << 8) | (bytes[off + 2] << 16) | (bytes[off + 3] << 24)) >>> 0;
    const opcode = w & 0x7f;
    const rd = (w >>> 7) & 0x1f;
    const funct3 = (w >>> 12) & 0x7;
    const rs1 = (w >>> 15) & 0x1f;
    const rs2 = (w >>> 20) & 0x1f;
    const funct7 = (w >>> 25) & 0x7f;
    const immI = sext(w >>> 20, 12);
    const shamt6 = (w >>> 20) & 0x3f;
    const top6 = (w >>> 26) & 0x3f;
    const immU = sext((w & 0xfffff000) >>> 0, 32);
    const immB = sext(
      (((w >>> 31) & 1) << 12) |
        (((w >>> 7) & 1) << 11) |
        (((w >>> 25) & 0x3f) << 5) |
        (((w >>> 8) & 0xf) << 1),
      13
    );
    const immJ = sext(
      (((w >>> 31) & 1) << 20) |
        (((w >>> 12) & 0xff) << 12) |
        (((w >>> 20) & 1) << 11) |
        (((w >>> 21) & 0x3ff) << 1),
      21
    );

    steps++;
    if (opcode === 0x13) {
      if (funct3 === 0x0) {
        wrReg(rd, rdReg(rs1) + immI);
      } else if (funct3 === 0x3) {
        wrReg(rd, rdReg(rs1) < immI ? 1n : 0n);
      } else if (funct3 === 0x4) {
        wrReg(rd, rdReg(rs1) ^ immI);
      } else if (funct3 === 0x6) {
        wrReg(rd, rdReg(rs1) | immI);
      } else if (funct3 === 0x7) {
        wrReg(rd, rdReg(rs1) & immI);
      } else if (funct3 === 0x1 && top6 === 0) {
        wrReg(rd, rdReg(rs1) << BigInt(shamt6));
      } else if (funct3 === 0x5 && top6 === 0) {
        wrReg(rd, rdReg(rs1) >> BigInt(shamt6));
      } else {
        return { ok: false, error: 'E_ILLEGAL_OP_IMM', w };
      }
      pc = (pc + 4n) & U64_MASK;
      cycles += 1;
    } else if (opcode === 0x33) {
      if (funct7 === 0x00 && funct3 === 0x0) {
        wrReg(rd, rdReg(rs1) + rdReg(rs2));
        cycles += 1;
      } else if (funct7 === 0x20 && funct3 === 0x0) {
        wrReg(rd, rdReg(rs1) - rdReg(rs2));
        cycles += 1;
      } else if (funct7 === 0x00 && funct3 === 0x4) {
        wrReg(rd, rdReg(rs1) ^ rdReg(rs2));
        cycles += 1;
      } else if (funct7 === 0x00 && funct3 === 0x5) {
        wrReg(rd, rdReg(rs1) >> (rdReg(rs2) & 63n));
        cycles += 1;
      } else if (funct7 === 0x00 && funct3 === 0x6) {
        wrReg(rd, rdReg(rs1) | rdReg(rs2));
        cycles += 1;
      } else if (funct7 === 0x00 && funct3 === 0x7) {
        wrReg(rd, rdReg(rs1) & rdReg(rs2));
        cycles += 1;
      } else if (funct7 === 0x01 && funct3 === 0x0) {
        wrReg(rd, rdReg(rs1) * rdReg(rs2));
        cycles += 3;
      } else {
        return { ok: false, error: 'E_ILLEGAL_OP', w };
      }
      pc = (pc + 4n) & U64_MASK;
    } else if (opcode === 0x03 && funct3 === 0x4) {
      const addr = (rdReg(rs1) + immI) & U64_MASK;
      if (addr < ptr || addr >= ptr + BigInt(len)) {
        return { ok: false, error: 'E_OOB_LOAD', addr, ptr, len };
      }
      wrReg(rd, BigInt(buf[Number(addr - ptr)]));
      pc = (pc + 4n) & U64_MASK;
      cycles += 2;
    } else if (opcode === 0x63) {
      let taken = false;
      if (funct3 === 0x0) taken = rdReg(rs1) === rdReg(rs2);
      else if (funct3 === 0x1) taken = rdReg(rs1) !== rdReg(rs2);
      else if (funct3 === 0x6) taken = rdReg(rs1) < rdReg(rs2);
      else if (funct3 === 0x7) taken = rdReg(rs1) >= rdReg(rs2);
      else return { ok: false, error: 'E_ILLEGAL_BRANCH', w };
      pc = taken ? (pc + immB) & U64_MASK : (pc + 4n) & U64_MASK;
      cycles += taken ? 2 : 1;
    } else if (opcode === 0x6f) {
      wrReg(rd, (pc + 4n) & U64_MASK);
      pc = (pc + immJ) & U64_MASK;
      cycles += 2;
    } else if (opcode === 0x67 && funct3 === 0x0) {
      const target = (rdReg(rs1) + immI) & ~1n & U64_MASK;
      wrReg(rd, (pc + 4n) & U64_MASK);
      pc = target;
      cycles += 2;
      if (target === retAddr) halted = true;
    } else if (opcode === 0x37) {
      wrReg(rd, immU);
      pc = (pc + 4n) & U64_MASK;
      cycles += 1;
    } else if (opcode === 0x17) {
      wrReg(rd, (pc + immU) & U64_MASK);
      pc = (pc + 4n) & U64_MASK;
      cycles += 1;
    } else {
      return { ok: false, error: 'E_ILLEGAL_OPCODE', w };
    }
  }

  let calleeSavedIntact = true;
  for (let i = 0; i < CALLEE_SAVED.length; i++) {
    const expected = CALLEE_SAVED[i] === REG.ra ? retAddr : canaries[i];
    if (regs[CALLEE_SAVED[i]] !== expected) {
      calleeSavedIntact = false;
    }
  }

  return {
    ok: true,
    a0: regs[REG.a0],
    pc,
    cycles,
    steps,
    calleeSavedIntact,
    stackDeltaBytes: Number(regs[REG.sp] - canaries[0]),
  };
}

function portableFnv1aSpec(buf) {
  let h = 0xcbf29ce484222325n;
  const prime = 0x00000100000001b3n;
  for (let i = 0; i < buf.length; i++) {
    h = ((h ^ BigInt(buf[i])) * prime) & U64_MASK;
  }
  return h;
}

const RESP_CTRL_SET = new Set([10, 13, 36, 42, 43, 45, 58]);
function portableByteClassCountSpec(buf) {
  let cnt = 0n;
  for (let i = 0; i < buf.length; i++) {
    if (RESP_CTRL_SET.has(buf[i])) cnt += 1n;
  }
  return cnt;
}

function countBytesLt64(buf) {
  let c = 0;
  for (let i = 0; i < buf.length; i++) {
    if (buf[i] < 64) c++;
  }
  return c;
}

/* =========================================================================
 * 4. Shell, LLVM-MC Disassembly, Axiom & Kernel Helpers
 * ========================================================================= */

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 256 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 600000,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    signal: res.signal || null,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    elapsedMs: performance.now() - t0,
  };
}

function sha256File(filePath) {
  return crypto.createHash('sha256').update(fs.readFileSync(filePath)).digest('hex');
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

function disassembleRv64im(bytes, expectedCount) {
  const hexInput = Array.from(bytes)
    .map((b) => `0x${b.toString(16).padStart(2, '0')}`)
    .join(' ') + '\n';
  const res = runCmd(LLVM_MC_BIN, ['--triple=riscv64', '-mattr=+m', '--disassemble'], {
    input: hexInput,
  });
  assert.equal(res.status, 0, `llvm-mc --disassemble failed:\n${res.stderr}\n${res.stdout}`);
  const lines = res.stdout
    .split('\n')
    .map((l) => l.trim())
    .filter((l) => l.length > 0 && !l.startsWith('.text'));
  assert.equal(
    lines.length,
    expectedCount,
    `Expected ${expectedCount} disassembled rv64im instructions, got ${lines.length}:\n${lines.join('\n')}`
  );
  for (const line of lines) {
    assert.ok(!line.includes('<unknown>'), `Unexpected <unknown> instruction in llvm-mc output: ${line}`);
  }
  return lines;
}

function parseAxioms(stdout) {
  const results = {};
  const depRe = /'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/g;
  let m;
  while ((m = depRe.exec(stdout)) !== null) {
    const name = m[1];
    const axs = m[2]
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean);
    for (const ax of axs) {
      assert.ok(PERMITTED_AXIOMS.has(ax), `UNAUTHORIZED AXIOM '${ax}' in theorem '${name}'!`);
    }
    results[name] = axs;
  }
  const noneRe = /'([^']+)'\s+does not depend on any axioms/g;
  while ((m = noneRe.exec(stdout)) !== null) {
    results[m[1]] = [];
  }
  return results;
}

function parseNanodaDecls(stdout, stderr) {
  const combined = `${stdout}\n${stderr}`;
  const m =
    combined.match(/checked\s+(\d+)\s+declarations/i) ||
    combined.match(/(\d+)\s+declarations/i) ||
    combined.match(/num_decls["']?\s*[:=]\s*(\d+)/i);
  return m ? Number(m[1]) : null;
}

function makePrng(seed) {
  let s = BigInt(seed) & U64_MASK;
  return () => {
    s = (s * 6364136223846793005n + 1442695040888963407n) & U64_MASK;
    return Number((s >> 33n) & 0x7fffffffn);
  };
}

/* =========================================================================
 * 5. Main End-to-End Verification Pipeline
 * ========================================================================= */

function main() {
  console.log('=== Noble Track A: Second Real ISA (`rv64im` In-Order CPU + Exact Cycle-WCET, T1_NATIVE_BYTES) ===');

  assert.ok(fs.existsSync(PROOF_PATH), `Missing proof file: ${PROOF_PATH}`);
  const leanSrc = fs.readFileSync(PROOF_PATH, 'utf8');
  const leanLines = leanSrc.split('\n').length;
  const proofSha256 = sha256File(PROOF_PATH);

  // Guard against sorry/admit/axiom tokens outside comments
  const stripped = leanSrc.replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '');
  const forbidden = stripped.match(/\b(sorry|admit|axiom)\b/g) || [];
  assert.equal(forbidden.length, 0, `Forbidden tokens in ${PROOF_PATH}: ${forbidden.join(', ')}`);

  // Step 1: Parse canonical `.nssa` -> BLAKE3 `ssa_blake3` + 4-layer identities -> mechanical `rv64im` lowering
  console.log('\n[1/6] Parsing canonical `.nssa`, computing 4-layer BLAKE3 identities & mechanically lowering to `rv64im` ...');
  const fnvIr = parseCanonicalNssa(FNV1A_CANONICAL_NSSA);
  const k1Ir = parseCanonicalNssa(BYTE_CLASS_SCANNER_CANONICAL_NSSA);

  const fnvSsaBlake3 = hashNssaIr(fnvIr);
  const k1SsaBlake3 = hashNssaIr(k1Ir);

  const fnvLoweredWords = lowerNssaToRv64im(fnvIr);
  const k1LoweredWords = lowerNssaToRv64im(k1Ir);

  const fnvLeanWords = extractLeanWordList(leanSrc, 'rv64_fnv1a_words');
  const k1LeanWords = extractLeanWordList(leanSrc, 'rv64_k1_words');

  assert.deepEqual(
    fnvLoweredWords,
    fnvLeanWords,
    'Mechanically lowered rv64_fnv1a_hash_u8 words MUST match Riscv64InOrderSem.rv64_fnv1a_words bit-for-bit!'
  );
  assert.deepEqual(
    k1LoweredWords,
    k1LeanWords,
    'Mechanically lowered rv64_byte_class_scanner words MUST match Riscv64InOrderSem.rv64_k1_words bit-for-bit!'
  );

  const fnvBytes = wordsToLeBytes(fnvLoweredWords);
  const k1Bytes = wordsToLeBytes(k1LoweredWords);
  const fnvArtifactBlake3 = blake3Hex(fnvBytes);
  const k1ArtifactBlake3 = blake3Hex(k1Bytes);

  // 4-Layer Content-Addressed Identity (proving same `spec_id` spans `riscv64-inorder` AND `x86_64-ooo`)
  const fnvSpecLayer = computeSpecId({
    pure_spec_ast: {
      fn: 'fnv1a_hash_u8',
      fold: 'fnv1aStep',
      offset_basis: '0xcbf29ce484222325',
      prime: '0x00000100000001b3',
      input: 'List<u8>',
      output: 'u64',
    },
    spec_sem_id: 'noble-spec-sem/fnv1a-64/v1',
  });
  const k1SpecLayer = computeSpecId({
    pure_spec_ast: {
      fn: 'byte_class_scanner',
      predicate: 'isRespControlByte',
      control_bytes: [10, 13, 36, 42, 43, 45, 58],
      bitmask_lo64: '0x04002c1000002400',
      input: 'List<u8>',
      output: 'u64',
    },
    spec_sem_id: 'noble-spec-sem/resp-byte-class-count/v1',
  });

  const fnvContractRv64 = computeContractId({
    spec_id: fnvSpecLayer.spec_id,
    types: { params: ['buf.u8', 'u64(<2^62)'], ret: 'u64' },
    ownership: { input: 'readonly_slice', mem_frame: 'readonly' },
    capabilities: [],
    sparse_grades: { exact_cycles_wcet: '15 + 9 * len', max_stack_bytes: 0 },
  });
  const k1ContractRv64 = computeContractId({
    spec_id: k1SpecLayer.spec_id,
    types: { params: ['buf.u8', 'u64(<2^62)'], ret: 'u64' },
    ownership: { input: 'readonly_slice', mem_frame: 'readonly' },
    capabilities: [],
    sparse_grades: { exact_cycles_wcet: '12 + 9 * len', max_stack_bytes: 0 },
  });

  const RV64_CALLER_SAVED = [
    'a0', 'a1', 'a2', 'a3', 'a4', 'a5', 'a6', 'a7',
    't0', 't1', 't2', 't3', 't4', 't5', 't6',
  ];

  const fnvAbiRv64 = computeAbiId({
    contract_id: fnvContractRv64.contract_id,
    target: 'riscv64-inorder',
    calling_conv: 'riscv64-lp64',
    max_stack_bytes: 0,
    allowed_clobbers: RV64_CALLER_SAVED,
  });
  const k1AbiRv64 = computeAbiId({
    contract_id: k1ContractRv64.contract_id,
    target: 'riscv64-inorder',
    calling_conv: 'riscv64-lp64',
    max_stack_bytes: 0,
    allowed_clobbers: RV64_CALLER_SAVED,
  });

  // Also bind x86_64-ooo behind the EXACT SAME spec_id with honest step-count grade (no exact_cycles_wcet!)
  const fnvContractX86 = computeContractId({
    spec_id: fnvSpecLayer.spec_id,
    types: { params: ['buf.u8', 'u64(<2^62)'], ret: 'u64' },
    ownership: { input: 'readonly_slice', mem_frame: 'readonly' },
    capabilities: [],
    sparse_grades: { max_steps: '8 + 6 * len', max_stack_bytes: 0 },
  });
  const fnvAbiX86 = computeAbiId({
    contract_id: fnvContractX86.contract_id,
    target: 'x86_64-ooo',
    calling_conv: 'sysv-amd64',
    max_stack_bytes: 0,
    allowed_clobbers: ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11'],
  });
  assert.notEqual(fnvAbiRv64.abi_id, fnvAbiX86.abi_id, 'Distinct ISAs must have distinct abi_ids');
  assert.equal(fnvContractRv64.spec_id, fnvContractX86.spec_id, 'Both ISAs must share the exact same spec_id');

  const fnvCertRes = buildImplCert({
    abi_id: fnvAbiRv64.abi_id,
    artifact_blake3: fnvArtifactBlake3,
    core_sem_id: 'noble-ssa-sem/v1',
    target_sem_id: 'Riscv64InOrderSem/rv64im-v1',
    checker_id: 'lean-4.35.0+nanoda_bin-8MB+leanchecker-paranoid',
    verification_tier: 'T1_NATIVE_BYTES',
    residual_assumptions: [
      'Deterministic single-issue in-order rv64im core matching instrCycles (ALU=1, lbu=2, mul=3, branch_taken=2, branch_not_taken=1, jalr=2)',
    ],
    isa_required: ['rv64i', 'rv64m'],
    target: 'riscv64-inorder',
    sparse_grades: { exact_cycles_wcet: '15 + 9 * len', max_stack_bytes: 0 },
  });
  assert.equal(fnvCertRes.ok, true, `fnv1a impl_cert build failed: ${JSON.stringify(fnvCertRes)}`);

  const k1CertRes = buildImplCert({
    abi_id: k1AbiRv64.abi_id,
    artifact_blake3: k1ArtifactBlake3,
    core_sem_id: 'noble-ssa-sem/v1',
    target_sem_id: 'Riscv64InOrderSem/rv64im-v1',
    checker_id: 'lean-4.35.0+nanoda_bin-8MB+leanchecker-paranoid',
    verification_tier: 'T1_NATIVE_BYTES',
    residual_assumptions: [
      'Deterministic single-issue in-order rv64im core matching instrCycles (ALU=1, lbu=2, mul=3, branch_taken=2, branch_not_taken=1, jalr=2)',
    ],
    isa_required: ['rv64i', 'rv64m'],
    target: 'riscv64-inorder',
    sparse_grades: { exact_cycles_wcet: '12 + 9 * len', max_stack_bytes: 0 },
  });
  assert.equal(k1CertRes.ok, true, `k1 impl_cert build failed: ${JSON.stringify(k1CertRes)}`);

  // Negative check: dossier timing honesty guard MUST reject exact_cycles_wcet on x86_64-ooo!
  const fakeOooWcet = buildImplCert({
    abi_id: fnvAbiX86.abi_id,
    artifact_blake3: fnvArtifactBlake3,
    core_sem_id: 'noble-ssa-sem/v1',
    target_sem_id: 'X86_64Fnv1aSem/v1',
    checker_id: 'lean-4.35.0',
    verification_tier: 'T1_NATIVE_BYTES',
    isa_required: ['x86_64'],
    target: 'x86_64-ooo',
    sparse_grades: { exact_cycles_wcet: '15 + 9 * len' },
  });
  assert.equal(fakeOooWcet.ok, false, 'x86_64-ooo MUST reject exact_cycles_wcet!');
  assert.equal(fakeOooWcet.diagnostic.code, 'E_SUBSUMPTION_VIOLATED');

  console.log(`  PASS: fnv1a_hash_u8:      ssa_blake3=${fnvSsaBlake3.slice(0, 16)}..., spec_id=${fnvSpecLayer.spec_id.slice(0, 16)}..., ${fnvLoweredWords.length} words (${fnvBytes.length} B) == Lean`);
  console.log(`  PASS: byte_class_scanner: ssa_blake3=${k1SsaBlake3.slice(0, 16)}..., spec_id=${k1SpecLayer.spec_id.slice(0, 16)}..., ${k1LoweredWords.length} words (${k1Bytes.length} B) == Lean`);

  // Step 2: Disassemble BOTH kernels through pinned LLVM 21.1.8 `llvm-mc --triple=riscv64 -mattr=+m --disassemble`
  console.log('\n[2/6] Disassembling emitted `rv64im` bytes via pinned LLVM 21.1.8 `llvm-mc --triple=riscv64 -mattr=+m` ...');
  const llvmVer = runCmd(LLVM_MC_BIN, ['--version']);
  assert.equal(llvmVer.status, 0, `llvm-mc --version failed: ${llvmVer.stderr}`);
  const fnvDisasm = disassembleRv64im(fnvBytes, fnvLoweredWords.length);
  const k1Disasm = disassembleRv64im(k1Bytes, k1LoweredWords.length);

  // Spot-check critical instructions in LLVM disassembly
  assert.ok(fnvDisasm.some((l) => l.startsWith('mul\t')), 'Expected mul in rv64_fnv1a disassembly');
  assert.ok(fnvDisasm.some((l) => l.startsWith('lbu\t')), 'Expected lbu in rv64_fnv1a disassembly');
  assert.equal(fnvDisasm[fnvDisasm.length - 1], 'ret', 'Expected trailing ret in rv64_fnv1a');
  assert.ok(k1Disasm.some((l) => l.startsWith('bgeu\t')), 'Expected bgeu in rv64_k1 disassembly');
  assert.ok(k1Disasm.some((l) => l.startsWith('srl\t')), 'Expected srl in rv64_k1 disassembly');
  assert.equal(k1Disasm[k1Disasm.length - 1], 'ret', 'Expected trailing ret in rv64_k1');

  // Verify tampered illegal word `0xffffffff` is rejected by llvm-mc too
  const badDisasm = runCmd(LLVM_MC_BIN, ['--triple=riscv64', '-mattr=+m', '--disassemble'], {
    input: '0xff 0xff 0xff 0xff\n',
  });
  assert.ok(
    badDisasm.status !== 0 || badDisasm.stderr.includes('invalid instruction encoding'),
    'Expected llvm-mc to reject invalid word 0xffffffff'
  );
  console.log(`  PASS: 100% of ${fnvDisasm.length + k1Disasm.length} machine words cleanly disassembled by LLVM 21.1.8 (0 invalid, 0 unknown)`);

  // Step 3: Independent JS RV64IM simulator fuzzing over >= 5,000 inputs per kernel (lengths 0..4096)
  console.log('\n[3/6] Running independent JS `rv64im` in-order simulator over 5,120 inputs/kernel (10,240 total, len 0..4096) ...');
  const rng = makePrng(0x20261202n);
  const EDGE_LENGTHS = [0, 1, 2, 3, 4, 5, 7, 8, 15, 16, 31, 32, 63, 64, 127, 128, 255, 256, 512, 1024, 2048, 4096];
  const RUNS_PER_KERNEL = 5120;
  const tFuzz0 = performance.now();

  const fuzzStats = {
    runs_per_kernel: RUNS_PER_KERNEL,
    total_executions: RUNS_PER_KERNEL * 2,
    fnv1a: { mismatches: 0, wcet_violations: 0, abi_clobbers: 0, max_len: 0, max_cycles: 0, max_wcet: 0 },
    k1: {
      mismatches: 0,
      wcet_violations: 0,
      abi_clobbers: 0,
      max_len: 0,
      max_cycles: 0,
      max_wcet: 0,
      tight_wcet_hits: 0,
      strict_sub_wcet_hits: 0,
    },
  };

  for (let i = 0; i < RUNS_PER_KERNEL; i++) {
    const len = i < EDGE_LENGTHS.length ? EDGE_LENGTHS[i] : rng() % 4097;
    const buf = new Uint8Array(len);
    const mode = i % 5;
    for (let j = 0; j < len; j++) {
      if (mode === 0) buf[j] = rng() & 0xff; // uniform random
      else if (mode === 1) buf[j] = rng() & 0x3f; // all < 64 (tight WCET for k1!)
      else if (mode === 2) buf[j] = 64 + (rng() % 192); // all >= 64 (fast skip path for k1!)
      else if (mode === 3) buf[j] = [10, 13, 36, 42, 43, 45, 58][rng() % 7]; // 100% RESP control bytes
      else buf[j] = (rng() % 3 === 0 ? [10, 13, 36, 42, 43, 45, 58][rng() % 7] : rng() & 0xff); // mixed RESP
    }
    const ptr = 0x10000n + BigInt((rng() & 0xfff) << 4);
    const retAddr = 0x400000n + BigInt((rng() & 0xfff) << 2);
    const canaries = Array.from({ length: 14 }, (_, k) => (0xdeadbeef00000000n + BigInt((i + 1) * 31 + k)) & U64_MASK);

    // Kernel 1: rv64_fnv1a_hash_u8
    const rFnv = simRv64im(fnvBytes, { ptr, len, buf, retAddr, canaries });
    if (!rFnv.ok) {
      throw new Error(`fnv1a sim fault on case ${i}: ${rFnv.error}`);
    }
    const expFnv = portableFnv1aSpec(buf);
    const expFnvCycles = len === 0 ? 13 : 15 + 9 * len;
    const wcetFnv = 15 + 9 * len;
    if (rFnv.a0 !== expFnv) fuzzStats.fnv1a.mismatches++;
    if (rFnv.cycles !== expFnvCycles || rFnv.cycles > wcetFnv) fuzzStats.fnv1a.wcet_violations++;
    if (!rFnv.calleeSavedIntact || rFnv.stackDeltaBytes !== 0 || rFnv.pc !== retAddr) fuzzStats.fnv1a.abi_clobbers++;
    if (len > fuzzStats.fnv1a.max_len) fuzzStats.fnv1a.max_len = len;
    if (rFnv.cycles > fuzzStats.fnv1a.max_cycles) fuzzStats.fnv1a.max_cycles = rFnv.cycles;
    if (wcetFnv > fuzzStats.fnv1a.max_wcet) fuzzStats.fnv1a.max_wcet = wcetFnv;

    // Kernel 2: rv64_byte_class_scanner (`k1`)
    const rK1 = simRv64im(k1Bytes, { ptr, len, buf, retAddr, canaries });
    if (!rK1.ok) {
      throw new Error(`k1 sim fault on case ${i}: ${rK1.error}`);
    }
    const expK1 = portableByteClassCountSpec(buf);
    const lt64 = countBytesLt64(buf);
    const expK1Cycles = len === 0 ? 6 : 12 + 7 * len + 2 * lt64;
    const wcetK1 = 12 + 9 * len;
    if (rK1.a0 !== expK1) fuzzStats.k1.mismatches++;
    if (rK1.cycles !== expK1Cycles || rK1.cycles > wcetK1) fuzzStats.k1.wcet_violations++;
    if (!rK1.calleeSavedIntact || rK1.stackDeltaBytes !== 0 || rK1.pc !== retAddr) fuzzStats.k1.abi_clobbers++;
    if (len > 0 && rK1.cycles === wcetK1) fuzzStats.k1.tight_wcet_hits++;
    if (len > 0 && rK1.cycles < wcetK1) fuzzStats.k1.strict_sub_wcet_hits++;
    if (len > fuzzStats.k1.max_len) fuzzStats.k1.max_len = len;
    if (rK1.cycles > fuzzStats.k1.max_cycles) fuzzStats.k1.max_cycles = rK1.cycles;
    if (wcetK1 > fuzzStats.k1.max_wcet) fuzzStats.k1.max_wcet = wcetK1;
  }
  const fuzzMs = performance.now() - tFuzz0;

  assert.equal(fuzzStats.fnv1a.mismatches, 0, 'fnv1a mismatches must be 0');
  assert.equal(fuzzStats.fnv1a.wcet_violations, 0, 'fnv1a WCET violations must be 0');
  assert.equal(fuzzStats.fnv1a.abi_clobbers, 0, 'fnv1a ABI clobbers must be 0');
  assert.equal(fuzzStats.k1.mismatches, 0, 'k1 mismatches must be 0');
  assert.equal(fuzzStats.k1.wcet_violations, 0, 'k1 WCET violations must be 0');
  assert.equal(fuzzStats.k1.abi_clobbers, 0, 'k1 ABI clobbers must be 0');
  assert.ok(fuzzStats.k1.tight_wcet_hits > 500, 'Expected tight WCET equality hits on all-<64 inputs');
  assert.ok(fuzzStats.k1.strict_sub_wcet_hits > 500, 'Expected strict < WCET hits on inputs with >=64 bytes');

  // Simulator negative controls
  const canaries0 = Array.from({ length: 14 }, (_, k) => BigInt(0x1000 + k));
  const simBadOp = simRv64im(wordsToLeBytes([0xffffffff, 0x00008067]), {
    ptr: 0x1000n,
    len: 1,
    buf: new Uint8Array([0x41]),
    canaries: canaries0,
  });
  assert.equal(simBadOp.ok, false, 'Simulator must reject illegal opcode 0xffffffff');

  const simRogueS0 = simRv64im(wordsToLeBytes([0x00140413, 0x00008067]), {
    ptr: 0x1000n,
    len: 1,
    buf: new Uint8Array([0x41]),
    canaries: canaries0,
  });
  assert.equal(simRogueS0.calleeSavedIntact, false, 'Simulator must detect callee-saved s0 clobber');

  console.log(
    `  PASS: ${fuzzStats.total_executions} executions in ${fuzzMs.toFixed(1)} ms (0 mismatches, 0 WCET violations, 0 ABI clobbers; k1 tight_wcet_hits=${fuzzStats.k1.tight_wcet_hits}, sub_wcet_hits=${fuzzStats.k1.strict_sub_wcet_hits})`
  );

  // Step 4..6: Lean 4.35.0 + #print axioms + leanexport + nanoda_bin (8 MB stack) + leanchecker-paranoid --fresh
  const verRes = runCmd(LEAN_BIN, ['--version']);
  assert.equal(verRes.status, 0, `lean --version failed: ${verRes.stderr}`);
  const leanVersion = verRes.stdout.trim();

  const tmpDir = fs.mkdtempSync(path.join('/tmp', 'noble-rv64-olean-'));
  const oleanPath = path.join(tmpDir, 'Riscv64InOrderSem.olean');
  const leanEnv = {
    ...process.env,
    PATH: `${LEAN_DIR}:${process.env.PATH || ''}`,
    LEAN_PATH: tmpDir,
  };

  try {
    console.log(`\n[4/6] Compiling Riscv64InOrderSem.lean into ${tmpDir} & auditing #print axioms ...`);
    const compileRes = runCmd(LEAN_BIN, ['-o', oleanPath, PROOF_PATH], { env: leanEnv });
    assert.equal(
      compileRes.status,
      0,
      `Lean compilation failed:\n${compileRes.stderr}\n${compileRes.stdout}`
    );
    const compileOut = `${compileRes.stdout}\n${compileRes.stderr}`;
    const warningCount = (compileOut.match(/\bwarning:/g) || []).length;
    assert.equal(warningCount, 0, `Expected 0 Lean warnings, found ${warningCount}:\n${compileOut}`);

    const auditLeanPath = path.join(tmpDir, 'AuditAxioms.lean');
    fs.writeFileSync(
      auditLeanPath,
      ['import Riscv64InOrderSem', ...ALL_THEOREMS.map((t) => `#print axioms ${t}`), ''].join('\n')
    );
    const auditRes = runCmd(LEAN_BIN, [auditLeanPath], { env: leanEnv });
    assert.equal(auditRes.status, 0, `Axiom audit failed:\n${auditRes.stderr}\n${auditRes.stdout}`);
    const theoremAxioms = parseAxioms(auditRes.stdout);
    const observedSet = new Set();
    for (const thm of ALL_THEOREMS) {
      assert.ok(
        Object.prototype.hasOwnProperty.call(theoremAxioms, thm),
        `Missing #print axioms output for ${thm}`
      );
      for (const ax of theoremAxioms[thm]) observedSet.add(ax);
    }
    const observedAxioms = [...observedSet].sort();
    console.log(
      `  PASS: compile=${compileRes.elapsedMs.toFixed(1)} ms (0 warnings), ${ALL_THEOREMS.length}/${ALL_THEOREMS.length} theorems audited, observed axioms=${JSON.stringify(observedAxioms)}`
    );

    console.log(`\n[5/6] Running leanexport + nanoda_bin (strict ulimit -s 8192, 8 MB stack) ...`);
    const exportPath = path.join(tmpDir, 'Riscv64InOrderSem.export');
    const expRes = runCmd(LEANEXPORT_BIN, ['Riscv64InOrderSem', '--', ...ALL_THEOREMS], { env: leanEnv });
    assert.equal(expRes.status, 0, `leanexport failed:\n${expRes.stderr}\n${expRes.stdout}`);
    fs.writeFileSync(exportPath, expRes.stdout);
    const exportBytes = Buffer.byteLength(expRes.stdout, 'utf8');
    const exportLines = expRes.stdout.split('\n').filter(Boolean).length;

    const nanodaCfgPath = path.join(tmpDir, 'nanoda.json');
    fs.writeFileSync(
      nanodaCfgPath,
      JSON.stringify(
        {
          export_file_path: exportPath,
          use_stdin: false,
          num_threads: 1,
          permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
          unpermitted_axiom_hard_error: true,
          unsafe_permit_all_axioms: false,
          nat_extension: true,
          string_extension: true,
          print_success_message: true,
          stack_size_bytes: 8388608,
        },
        null,
        2
      )
    );
    const nanodaRes = runCmd(
      'bash',
      ['-c', `ulimit -s 8192 && "${NANODA_BIN}" "${nanodaCfgPath}"`],
      { env: leanEnv, timeoutMs: 240000 }
    );
    assert.equal(
      nanodaRes.status,
      0,
      `nanoda_bin (8 MB stack) FAILED:\n${nanodaRes.stderr}\n${nanodaRes.stdout}`
    );
    const nanodaDecls = parseNanodaDecls(nanodaRes.stdout, nanodaRes.stderr);
    assert.ok(nanodaDecls !== null && nanodaDecls > 0, `Expected positive nanoda decl count: ${nanodaRes.stdout}`);
    console.log(
      `  PASS: leanexport=${expRes.elapsedMs.toFixed(1)} ms (${exportLines} lines), nanoda_bin=${nanodaRes.elapsedMs.toFixed(1)} ms (${nanodaDecls} decls checked on 8 MB stack)`
    );

    console.log('\n[6/6] Running leanchecker-paranoid --fresh Riscv64InOrderSem ...');
    const paranoidRes = runCmd(LEANCHECKER_BIN, ['--fresh', 'Riscv64InOrderSem'], {
      env: leanEnv,
      timeoutMs: 600000,
    });
    assert.equal(
      paranoidRes.status,
      0,
      `leanchecker-paranoid --fresh FAILED:\n${paranoidRes.stderr}\n${paranoidRes.stdout}`
    );
    console.log(`  PASS: leanchecker-paranoid --fresh in ${paranoidRes.elapsedMs.toFixed(1)} ms`);

    // Assert 0 .olean files in verification/gpu-lower/proofs/
    const strayOleans = fs.readdirSync(PROOFS_DIR).filter((f) => f.endsWith('.olean'));
    assert.equal(strayOleans.length, 0, `Stray .olean files in ${PROOFS_DIR}: ${strayOleans.join(', ')}`);

    const receipt = {
      milestone: 'NOBLE-RISCV64-INORDER-WCET',
      title: 'Second Real ISA (`rv64im` In-Order CPU) with Exact Provable Cycle-WCET Grades Behind Shared Portable `spec_id`',
      timestamp_utc: new Date().toISOString(),
      host: os.hostname(),
      cpu_model: getCpuModel(),
      status: 'PASS',
      verification_tier: 'T1_NATIVE_BYTES',
      target_fabric: 'riscv64-inorder',
      calling_convention: 'riscv64-lp64',
      isa_required: ['rv64i', 'rv64m'],
      timing_grade_model: {
        exact_cycle_wcet_provable: true,
        honest_fabric_separation: {
          riscv64_inorder: 'exact_cycles_wcet',
          x86_64_ooo: 'max_steps_only (exact_cycles_wcet rejected with E_SUBSUMPTION_VIOLATED)',
        },
        instr_cycles: {
          alu_and_upper_imm: 1,
          lbu: 2,
          mul: 3,
          branch_taken: 2,
          branch_not_taken: 1,
          jal_jalr_ret: 2,
        },
      },
      kernels: {
        rv64_fnv1a_hash_u8: {
          canonical_nssa: FNV1A_CANONICAL_NSSA,
          ssa_blake3: fnvSsaBlake3,
          spec_id: fnvSpecLayer.spec_id,
          contract_id: fnvContractRv64.contract_id,
          abi_id_riscv64: fnvAbiRv64.abi_id,
          abi_id_x86_64_same_spec: fnvAbiX86.abi_id,
          artifact_blake3: fnvArtifactBlake3,
          impl_cert: fnvCertRes.impl_cert,
          word_count: fnvLoweredWords.length,
          byte_length: fnvBytes.length,
          max_stack_bytes: 0,
          callee_saved_preserved: ['sp', 'ra', 's0', 's1', 's2', 's3', 's4', 's5', 's6', 's7', 's8', 's9', 's10', 's11'],
          exact_cycles_formula: 'len == 0 ? 13 : 15 + 9 * len',
          wcet_cycles_formula: '15 + 9 * len',
          wcet_setup_cycles: 15,
          wcet_per_byte_cycles: 9,
          words_hex: fnvLoweredWords.map((w) => `0x${w.toString(16).padStart(8, '0')}`),
          llvm_mc_disassembly: fnvDisasm,
        },
        rv64_byte_class_scanner: {
          canonical_nssa: BYTE_CLASS_SCANNER_CANONICAL_NSSA,
          ssa_blake3: k1SsaBlake3,
          spec_id: k1SpecLayer.spec_id,
          contract_id: k1ContractRv64.contract_id,
          abi_id_riscv64: k1AbiRv64.abi_id,
          artifact_blake3: k1ArtifactBlake3,
          impl_cert: k1CertRes.impl_cert,
          word_count: k1LoweredWords.length,
          byte_length: k1Bytes.length,
          max_stack_bytes: 0,
          callee_saved_preserved: ['sp', 'ra', 's0', 's1', 's2', 's3', 's4', 's5', 's6', 's7', 's8', 's9', 's10', 's11'],
          exact_cycles_formula: 'len == 0 ? 6 : 12 + 7 * len + 2 * count(byte < 64)',
          wcet_cycles_formula: '12 + 9 * len',
          wcet_setup_cycles: 12,
          wcet_per_byte_cycles: 9,
          words_hex: k1LoweredWords.map((w) => `0x${w.toString(16).padStart(8, '0')}`),
          llvm_mc_disassembly: k1Disasm,
        },
      },
      llvm_mc_cross_check: {
        bin: LLVM_MC_BIN,
        triple: 'riscv64',
        mattr: '+m',
        total_words_verified: fnvDisasm.length + k1Disasm.length,
        invalid_opcode_negative_control: 'PASS (0xffffffff rejected)',
      },
      independent_js_simulator_fuzz: {
        status: 'PASS',
        wall_ms: Number(fuzzMs.toFixed(1)),
        ...fuzzStats,
        negative_controls: {
          illegal_opcode_0xffffffff_faulted: true,
          rogue_s0_clobber_detected: true,
          x86_64_ooo_exact_wcet_rejected: true,
        },
      },
      proof_module: {
        path: 'verification/gpu-lower/proofs/Riscv64InOrderSem.lean',
        sha256: proofSha256,
        line_count: leanLines,
        exported_theorem_count: ALL_THEOREMS.length,
        theorem_groups: THEOREM_GROUPS,
        fail_closed_negative_controls: THEOREM_GROUPS.fail_closed_negative_controls,
      },
      formal_verification: {
        lean_version: leanVersion,
        lean_bin_dir: LEAN_DIR,
        lean_compile_ms: Number(compileRes.elapsedMs.toFixed(1)),
        lean_warnings: warningCount,
        sorry_count: 0,
        native_axioms: 0,
        permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
        observed_axioms: observedAxioms,
        axiom_audit_ms: Number(auditRes.elapsedMs.toFixed(1)),
        theorem_axioms: theoremAxioms,
        leanexport: {
          status: 'PASS',
          wall_ms: Number(expRes.elapsedMs.toFixed(1)),
          export_lines: exportLines,
          export_bytes: exportBytes,
          exported_roots: ALL_THEOREMS.length,
        },
        nanoda_bin: {
          status: 'PASS',
          ulimit_s_kb: 8192,
          stack_size_bytes: 8388608,
          unpermitted_axiom_hard_error: true,
          declarations_checked: nanodaDecls,
          wall_ms: Number(nanodaRes.elapsedMs.toFixed(1)),
          stdout: nanodaRes.stdout.trim(),
        },
        leanchecker_paranoid_fresh: {
          status: 'PASS',
          wall_ms: Number(paranoidRes.elapsedMs.toFixed(1)),
        },
        proofs_dir_olean_count: strayOleans.length,
      },
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n');
    console.log(`\nReceipt written to: ${RECEIPT_PATH}`);
    console.log('=== ALL TRACK A CHECKS PASSED (0 errors, 0 warnings, 0 sorry, 0 mismatches, 0 stray .oleans) ===');
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
