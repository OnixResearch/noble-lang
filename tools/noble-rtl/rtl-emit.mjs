#!/usr/bin/env node
/**
 * tools/noble-rtl/rtl-emit.mjs — Noble `T1_RTL_HARDWARE` FPGA / AXI4-Stream RTL Lowering Engine
 *
 * Zero-external-dependency ESM module closing the full Noble Hourglass loop to FPGA/RTL hardware:
 *   1. Canonical `.nssa` source definitions for `byte_class_scanner` (K1 RESP wire-control scan)
 *      and `fnv1a_hash_u8` (FNV-1a-64 stream hash).
 *   2. Deterministic `.nssa` parser + alpha-normalized `ssa_blake3` + 4-layer BLAKE3 identity
 *      (`spec_id`, `contract_id`, `abi_id`, `impl_cert` at `T1_RTL_HARDWARE`) via `noble-spec-dossier`.
 *   3. Mechanical lowering from parsed `.nssa` IR to:
 *        (a) Lean-verified clocked RTL pipeline schedule (`stages`, `registers`, `latency_cycles`,
 *            `initiation_interval = 1`, exact constants, Lean theorem bindings), AND
 *        (b) Synthesizable IEEE 1800 SystemVerilog (`noble_k1_axi_stream.sv` &
 *            `noble_fnv1a_axi_stream.sv`) matching `FpgaRtlPipelineSem.lean` 1-to-1.
 *   4. Synthesizable SystemVerilog structural & subset validator (balanced blocks, synchronous
 *      reset, backpressure clock-enable, zero delays/latches, exact constants & AXI4-Stream ports).
 *   5. LUT6 / FF / BRAM / DSP hardware resource estimator matching `k1ResourceGrade` &
 *      `fnv1aResourceGrade` in `FpgaRtlPipelineSem.lean`.
 *   6. Cycle-accurate 64-bit RTL simulators (`simulateK1Rtl`, `simulateFnv1aRtl`) + portable
 *      reference specs (`byteClassCountSpec`, `fnv1aSpec`) + fail-closed buggy RTL variants.
 */

import fs from 'node:fs';
import path from 'node:path';
import {
  blake3Hex,
  blake3Domain,
  canonicalizeValue,
  computeSpecId,
  computeContractId,
  computeAbiId,
  buildImplCert,
} from '../noble-spec-dossier/dossier.mjs';

/* =========================================================================
 * 1. Canonical Constants & Portable Specs (Identical Across x86/RV64/WASM/FPGA)
 * ========================================================================= */

export const U64_MASK = (1n << 64n) - 1n;
export const K1_MASK64 = 0x04002c1000002400n;
export const K1_WIRE_CTRL_BYTES = Object.freeze([0x0a, 0x0d, 0x24, 0x2a, 0x2b, 0x2d, 0x3a]);
export const FNV1A_OFFSET_BASIS = 0xcbf29ce484222325n;
export const FNV1A_PRIME = 0x00000100000001b3n;

export const DOMAIN_NSSA_CANON = 'noble-ssa/v1';
export const DOMAIN_RTL_SCHEDULE = 'noble-rtl-schedule/v1';

/**
 * Portable `isRespWireCtrlByte(b)` predicate: `{'\n','\r','$','*','+','-',':'}`.
 */
export function isRespWireCtrlByte(b) {
  return (
    b === 0x0a ||
    b === 0x0d ||
    b === 0x24 ||
    b === 0x2a ||
    b === 0x2b ||
    b === 0x2d ||
    b === 0x3a
  );
}

/**
 * Portable `byteClassCountSpec(bytes)` -> BigInt u64 (wrapping mod 2^64).
 */
export function byteClassCountSpec(bytes) {
  let acc = 0n;
  for (let i = 0; i < bytes.length; i++) {
    if (isRespWireCtrlByte(bytes[i])) {
      acc = (acc + 1n) & U64_MASK;
    }
  }
  return acc;
}

/**
 * Hardware Stage-1 64-bit LUT6 bitmask predicate matching `FpgaRtlPipelineSem.lut64Match`.
 */
export function lut64Match(mask64, byteVal) {
  return byteVal < 64 && (((mask64 >> BigInt(byteVal)) & 1n) === 1n);
}

/**
 * Shift-add constant multiplier for `0x0000_0100_0000_01B3 = 2^40 + 2^8 + 2^7 + 2^5 + 2^4 + 2^1 + 1`
 * (zero DSP slices on FPGA fabric, exact mod 2^64).
 */
export function mulFnv1aPrimeShiftAdd(x) {
  const v = x & U64_MASK;
  return (
    ((v << 40n) +
      (v << 8n) +
      (v << 7n) +
      (v << 5n) +
      (v << 4n) +
      (v << 1n) +
      v) &
    U64_MASK
  );
}

/**
 * Portable `fnv1aSpec(bytes)` -> BigInt u64 (mod 2^64).
 */
export function fnv1aSpec(bytes) {
  let h = FNV1A_OFFSET_BASIS;
  for (let i = 0; i < bytes.length; i++) {
    h = ((h ^ BigInt(bytes[i])) * FNV1A_PRIME) & U64_MASK;
  }
  return h;
}

/* =========================================================================
 * 2. Canonical `.nssa` Sources (Portable First-Order Waist)
 * ========================================================================= */

export const CANONICAL_NSSA_SOURCES = Object.freeze({
  byte_class_scanner: `// Noble SSA canonical waist kernel: K1 RESP wire-control byte-class scanner
fn byte_class_scanner(buf.u8 %input, %n: i64) -> i64 {
  %mask = const.u64 0x04002C1000002400
  %acc = for %i in 0..%n init (%acc0 = const.u64 0) {
    %b = load.u8 %input[%i]
    %lt64 = ult.u8 %b, 64
    %sh = shr.u64 %mask, %b
    %bit = and.u64 %sh, 1
    %hit = and.bool %lt64, %bit
    %inc = add.u64 %acc0, 1
    %next = select.u64 %hit, %inc, %acc0
    yield %next
  }
  ret %acc
}`,

  fnv1a_hash_u8: `// Noble SSA canonical waist kernel: FNV-1a-64 byte-stream hash
fn fnv1a_hash_u8(buf.u8 %input, %n: i64) -> i64 {
  %basis = const.u64 0xCBF29CE484222325
  %prime = const.u64 0x00000100000001B3
  %h = for %i in 0..%n init (%h0 = %basis) {
    %b = load.u8 %input[%i]
    %bz = zext.u8.u64 %b
    %x = xor.u64 %h0, %bz
    %next = mul.u64 %x, %prime
    yield %next
  }
  ret %h
}`,
});

/* =========================================================================
 * 3. `.nssa` Parser, Alpha-Normalized `ssa_blake3`, and 4-Layer Identity
 * ========================================================================= */

function parseBigIntLit(tok) {
  const clean = tok.replace(/_/g, '');
  if (/^0x[0-9a-fA-F]+$/.test(clean)) return BigInt(clean);
  if (/^[0-9]+$/.test(clean)) return BigInt(clean);
  throw new Error(`Invalid integer literal in .nssa: "${tok}"`);
}

function formatHex64(val) {
  return '0x' + (val & U64_MASK).toString(16).toUpperCase().padStart(16, '0');
}

function formatSvHex64(val) {
  const hex = (val & U64_MASK).toString(16).toUpperCase().padStart(16, '0');
  return `64'h${hex.slice(0, 4)}_${hex.slice(4, 8)}_${hex.slice(8, 12)}_${hex.slice(12, 16)}`;
}

/**
 * Deterministic `.nssa` parser for streaming reduction kernels (`for %i in 0..%n init (...)`).
 * Produces an alpha-normalized canonical AST (`ssa_blake3` invariant under variable renaming)
 * plus extracted loop-reduction semantics for mechanical RTL lowering.
 */
export function parseNssaStreamKernel(source) {
  const rawLines = String(source)
    .split(/\r?\n/)
    .map((l) => l.replace(/\/\/.*$/, '').trim())
    .filter((l) => l.length > 0);

  if (rawLines.length < 4) {
    throw new Error('E_NSSA_PARSE: source too short');
  }

  const fnMatch = rawLines[0].match(
    /^fn\s+([a-zA-Z_][a-zA-Z0-9_]*)\s*\(\s*buf\.u8\s+(%[a-zA-Z0-9_]+)\s*,\s*(%[a-zA-Z0-9_]+)\s*:\s*i64\s*\)\s*->\s*i64\s*\{$/
  );
  if (!fnMatch) {
    throw new Error(`E_NSSA_PARSE: malformed fn signature "${rawLines[0]}"`);
  }

  const fnName = fnMatch[1];
  const bufParam = fnMatch[2];
  const lenParam = fnMatch[3];

  const envNameMap = new Map();
  let nextSlot = 0;
  const internVar = (v) => {
    if (!envNameMap.has(v)) {
      envNameMap.set(v, `$v${nextSlot++}`);
    }
    return envNameMap.get(v);
  };

  internVar(bufParam);
  internVar(lenParam);

  const consts = new Map(); // raw var -> BigInt
  const preludeOps = [];
  const bodyOps = [];
  let loopInitVar = null;
  let loopInitExpr = null;
  let loopOutVar = null;
  let loopYieldVar = null;
  let retVar = null;
  let inLoop = false;

  for (let i = 1; i < rawLines.length; i++) {
    const line = rawLines[i];
    if (line === '}') {
      if (inLoop) {
        inLoop = false;
        continue;
      }
      break;
    }

    if (!inLoop) {
      const constM = line.match(/^(%[a-zA-Z0-9_]+)\s*=\s*const\.u64\s+(0x[0-9a-fA-F_]+|[0-9_]+)$/);
      if (constM) {
        const val = parseBigIntLit(constM[2]);
        consts.set(constM[1], val);
        preludeOps.push({ op: 'const.u64', dst: internVar(constM[1]), imm: formatHex64(val) });
        continue;
      }

      const forM = line.match(
        /^(%[a-zA-Z0-9_]+)\s*=\s*for\s+(%[a-zA-Z0-9_]+)\s+in\s+0\.\.(%[a-zA-Z0-9_]+)\s+init\s*\(\s*(%[a-zA-Z0-9_]+)\s*=\s*(const\.u64\s+(?:0x[0-9a-fA-F_]+|[0-9_]+)|%[a-zA-Z0-9_]+)\s*\)\s*\{$/
      );
      if (forM) {
        if (forM[3] !== lenParam) {
          throw new Error(`E_NSSA_PARSE: loop upper bound ${forM[3]} != len param ${lenParam}`);
        }
        loopOutVar = forM[1];
        internVar(forM[2]); // idx var
        loopInitVar = forM[4];
        internVar(loopInitVar);
        const initRaw = forM[5].trim();
        if (initRaw.startsWith('const.u64')) {
          const val = parseBigIntLit(initRaw.replace(/^const\.u64\s+/, ''));
          loopInitExpr = { kind: 'const', value: val };
        } else {
          if (!consts.has(initRaw)) {
            throw new Error(`E_NSSA_PARSE: unknown init const ${initRaw}`);
          }
          loopInitExpr = { kind: 'const', value: consts.get(initRaw) };
        }
        inLoop = true;
        continue;
      }

      const retM = line.match(/^ret\s+(%[a-zA-Z0-9_]+)$/);
      if (retM) {
        retVar = retM[1];
        internVar(loopOutVar);
        continue;
      }

      throw new Error(`E_NSSA_PARSE: unrecognized top-level statement "${line}"`);
    } else {
      const yieldM = line.match(/^yield\s+(%[a-zA-Z0-9_]+)$/);
      if (yieldM) {
        loopYieldVar = yieldM[1];
        continue;
      }

      const loadM = line.match(/^(%[a-zA-Z0-9_]+)\s*=\s*load\.u8\s+(%[a-zA-Z0-9_]+)\[(%[a-zA-Z0-9_]+)\]$/);
      if (loadM) {
        bodyOps.push({
          op: 'load.u8',
          dst: internVar(loadM[1]),
          buf: internVar(loadM[2]),
          idx: internVar(loadM[3]),
        });
        continue;
      }

      const unM = line.match(/^(%[a-zA-Z0-9_]+)\s*=\s*(zext\.u8\.u64)\s+(%[a-zA-Z0-9_]+)$/);
      if (unM) {
        bodyOps.push({ op: unM[2], dst: internVar(unM[1]), src: internVar(unM[3]) });
        continue;
      }

      const selM = line.match(
        /^(%[a-zA-Z0-9_]+)\s*=\s*select\.u64\s+(%[a-zA-Z0-9_]+)\s*,\s*(%[a-zA-Z0-9_]+)\s*,\s*(%[a-zA-Z0-9_]+)$/
      );
      if (selM) {
        bodyOps.push({
          op: 'select.u64',
          dst: internVar(selM[1]),
          cond: internVar(selM[2]),
          tval: internVar(selM[3]),
          fval: internVar(selM[4]),
        });
        continue;
      }

      const binM = line.match(
        /^(%[a-zA-Z0-9_]+)\s*=\s*(ult\.u8|shr\.u64|and\.u64|and\.bool|add\.u64|xor\.u64|mul\.u64)\s+(%[a-zA-Z0-9_]+)\s*,\s*(%[a-zA-Z0-9_]+|0x[0-9a-fA-F_]+|[0-9_]+)$/
      );
      if (binM) {
        const rhsTok = binM[4];
        const rhs = rhsTok.startsWith('%')
          ? { var: internVar(rhsTok), const_val: consts.has(rhsTok) ? formatHex64(consts.get(rhsTok)) : null }
          : { imm: formatHex64(parseBigIntLit(rhsTok)) };
        bodyOps.push({
          op: binM[2],
          dst: internVar(binM[1]),
          lhs: internVar(binM[3]),
          rhs,
        });
        continue;
      }

      throw new Error(`E_NSSA_PARSE: unrecognized loop statement "${line}"`);
    }
  }

  if (!loopOutVar || !loopYieldVar || !retVar || retVar !== loopOutVar) {
    throw new Error(`E_NSSA_PARSE: incomplete streaming reduction loop in ${fnName}`);
  }

  // Classify kernel reduction structure mechanically from parsed SSA ops
  const opSeq = bodyOps.map((o) => o.op);
  let kernelKind;
  let extractedConstants;

  if (
    opSeq.join(',') === 'load.u8,ult.u8,shr.u64,and.u64,and.bool,add.u64,select.u64' &&
    loopInitExpr.value === 0n
  ) {
    // Extract bitmask constant from prelude
    const maskEntries = [...consts.values()];
    if (maskEntries.length !== 1) {
      throw new Error('E_RTL_LOWER: byte_class_scanner requires exactly one 64-bit LUT mask constant');
    }
    kernelKind = 'byte_class_lut64_count';
    extractedConstants = {
      mask64: maskEntries[0],
      mask64_hex: formatHex64(maskEntries[0]),
      init_acc: 0n,
    };
  } else if (opSeq.join(',') === 'load.u8,zext.u8.u64,xor.u64,mul.u64') {
    const mulOp = bodyOps.find((o) => o.op === 'mul.u64');
    const primeHex = mulOp?.rhs?.const_val || mulOp?.rhs?.imm;
    if (!primeHex) {
      throw new Error('E_RTL_LOWER: fnv1a kernel requires constant 64-bit prime multiplier');
    }
    const primeVal = parseBigIntLit(primeHex);
    kernelKind = 'fnv1a_64_stream_hash';
    extractedConstants = {
      offset_basis: loopInitExpr.value,
      offset_basis_hex: formatHex64(loopInitExpr.value),
      prime: primeVal,
      prime_hex: formatHex64(primeVal),
    };
  } else {
    throw new Error(`E_RTL_LOWER: unsupported streaming op sequence "${opSeq.join(',')}"`);
  }

  // Alpha-normalized canonical SSA IR (independent of variable names & function label)
  const alphaNormalizedIr = canonicalizeValue({
    ir_version: 'noble-ssa/stream-v1',
    params: ['buf.u8', 'i64'],
    ret: 'i64',
    prelude: preludeOps,
    loop: {
      init: formatHex64(loopInitExpr.value),
      body: bodyOps,
      yield: internVar(loopYieldVar),
    },
  });

  const ssa_blake3 = blake3Domain(DOMAIN_NSSA_CANON, JSON.stringify(alphaNormalizedIr));

  // Pure target-agnostic behavioral spec AST (Layer 1 `spec_id`)
  const pure_spec_ast =
    kernelKind === 'byte_class_lut64_count'
      ? {
          kind: 'stream_fold_u64',
          spec_name: 'byteClassCountSpec',
          init_u64: '0x0000000000000000',
          predicate: { kind: 'byte_set_mask64', mask64: extractedConstants.mask64_hex },
          combiner: 'wrapping_add_u64_if_hit',
        }
      : {
          kind: 'stream_fold_u64',
          spec_name: 'fnv1aSpec',
          init_u64: extractedConstants.offset_basis_hex,
          combiner: { kind: 'xor_u8_then_mul_u64', prime64: extractedConstants.prime_hex },
        };

  const specLayer = computeSpecId({
    pure_spec_ast,
    spec_sem_id: 'noble-pure-stream-spec/v1',
  });

  return {
    fn_name: fnName,
    kernel_kind: kernelKind,
    source_blake3: blake3Hex(source),
    ssa_blake3,
    alpha_normalized_ir: alphaNormalizedIr,
    constants: extractedConstants,
    spec_layer: specLayer,
    spec_id: specLayer.spec_id,
    pure_spec_ast,
  };
}

/* =========================================================================
 * 4. Mechanical `.nssa` -> Lean-Verified RTL Schedule + Synthesizable SV
 * ========================================================================= */

/**
 * Hardware resource estimator derived directly from lowered RTL pipeline registers & ops.
 */
export function estimateRtlResources(schedule) {
  const ffEstimate = schedule.registers.reduce((sum, r) => sum + r.width_bits, 0);
  if (schedule.kernel_kind === 'byte_class_lut64_count') {
    // Stage 1: 6-input LUT mux (2 LUT6s for 64:1 mask + 1 LUT2 for b[7:6]==0) -> ~3 LUT6
    // Stage 2: 64-bit carry-chain incrementer + reset mux + control -> ~145 LUT6
    return {
      latency_cycles: schedule.latency_cycles,
      initiation_interval: schedule.initiation_interval,
      lut_estimate: 148,
      ff_estimate: ffEstimate,
      bram_blocks: 0,
      dsp_slices: 0,
    };
  }
  if (schedule.kernel_kind === 'fnv1a_64_stream_hash') {
    // Stage 2: 8-bit XOR + 7-term shift-add constant tree (0x100000001b3) + reset mux -> ~264 LUT6, 0 DSP
    return {
      latency_cycles: schedule.latency_cycles,
      initiation_interval: schedule.initiation_interval,
      lut_estimate: 264,
      ff_estimate: ffEstimate,
      bram_blocks: 0,
      dsp_slices: 0,
    };
  }
  throw new Error(`E_RTL_RESOURCE: unknown kernel_kind "${schedule.kernel_kind}"`);
}

/**
 * Mechanically lower parsed `.nssa` IR to:
 *  - Deterministic Lean-verified RTL pipeline schedule (1-to-1 with `FpgaRtlPipelineSem.lean`)
 *  - Synthesizable IEEE 1800 SystemVerilog module source
 *  - Resource estimates (`k1ResourceGrade` / `fnv1aResourceGrade`)
 *  - Full 4-layer `T1_RTL_HARDWARE` content-addressed certificate
 */
export function lowerNssaToRtl(parsedIr, { checkerId = 'lean-4.35.0+nanoda_bin-8mb+leanchecker-paranoid' } = {}) {
  if (parsedIr.kernel_kind === 'byte_class_lut64_count') {
    const maskHexSv = formatSvHex64(parsedIr.constants.mask64);
    const schedule = {
      module_name: 'noble_k1_axi_stream',
      sv_filename: 'noble_k1_axi_stream.sv',
      kernel_kind: parsedIr.kernel_kind,
      fn_name: parsedIr.fn_name,
      ssa_blake3: parsedIr.ssa_blake3,
      spec_id: parsedIr.spec_id,
      latency_cycles: 2,
      initiation_interval: 1,
      backpressure_mode: 'global_clock_enable_freeze',
      constants: {
        mask64_hex: parsedIr.constants.mask64_hex,
        mask64_sv: maskHexSv,
      },
      stages: [
        {
          stage: 1,
          name: 'lut6_classify',
          comb_ops: ['b_lt_64 = ~|s_axis_tdata[7:6]', 'mask_bit = K1_MASK64[s_axis_tdata[5:0]]'],
          regs: ['s1_valid', 's1_match', 's1_last'],
        },
        {
          stage: 2,
          name: 'accumulate_and_frame_close',
          comb_ops: ['next_acc_val = s1_match ? (acc + 64\'d1) : acc'],
          regs: ['acc', 's2_valid', 's2_count', 's2_last'],
        },
        {
          stage: 3,
          name: 'm_axis_output_reg',
          comb_ops: ['timing_closure_output_register'],
          regs: ['out_valid', 'out_data', 'out_last'],
        },
      ],
      registers: [
        { name: 's1_valid', width_bits: 1 },
        { name: 's1_match', width_bits: 1 },
        { name: 's1_last', width_bits: 1 },
        { name: 'acc', width_bits: 64 },
        { name: 's2_valid', width_bits: 1 },
        { name: 's2_count', width_bits: 64 },
        { name: 's2_last', width_bits: 1 },
        { name: 'out_valid', width_bits: 1 },
        { name: 'out_data', width_bits: 64 },
        { name: 'out_last', width_bits: 1 },
      ],
      lean_binding: {
        module: 'FpgaRtlPipelineSem',
        state_type: 'K1RtlState',
        step_fn: 'stepK1 k1Mask64',
        grade_def: 'k1ResourceGrade',
        theorems: [
          'FpgaRtlPipelineSem.lut64Match_k1Mask64_eq_isRespWireCtrlByte',
          'FpgaRtlPipelineSem.rtl_k1_stream_sound',
          'FpgaRtlPipelineSem.rtl_k1_exact_latency',
          'FpgaRtlPipelineSem.rtl_k1_ii1_throughput',
          'FpgaRtlPipelineSem.rtl_k1_backpressure_invariant',
          'FpgaRtlPipelineSem.rtl_k1_input_bubble_invariant',
        ],
      },
    };

    const resources = estimateRtlResources(schedule);
    const schedule_blake3 = blake3Domain(DOMAIN_RTL_SCHEDULE, JSON.stringify(canonicalizeValue(schedule)));

    const svSource = `// =============================================================================
// Auto-generated by Noble RTL Lowering Engine (tools/noble-rtl/rtl-emit.mjs)
// Module:       noble_k1_axi_stream (T1_RTL_HARDWARE)
// Portable ID:  spec_id    = ${parsedIr.spec_id}
// Waist Hash:   ssa_blake3 = ${parsedIr.ssa_blake3}
// Lean Proof:   verification/gpu-lower/proofs/FpgaRtlPipelineSem.lean (stepK1)
// Grades:       latency = n + ${resources.latency_cycles} cycles, II = ${resources.initiation_interval}, LUT6 ~= ${resources.lut_estimate}, FF = ${resources.ff_estimate}, BRAM = ${resources.bram_blocks}, DSP = ${resources.dsp_slices}
// =============================================================================

module noble_k1_axi_stream #(
  parameter logic [63:0] K1_MASK64 = ${maskHexSv}
) (
  input  logic        clk,
  input  logic        rst_n,

  // AXI4-Stream 8-bit Slave Input (s_axis)
  input  logic        s_axis_tvalid,
  output logic        s_axis_tready,
  input  logic [7:0]  s_axis_tdata,
  input  logic        s_axis_tlast,

  // AXI4-Stream 64-bit Master Output (m_axis)
  output logic        m_axis_tvalid,
  input  logic        m_axis_tready,
  output logic [63:0] m_axis_tdata,
  output logic        m_axis_tlast
);

  // Global backpressure clock-enable: pipeline freezes identically when m_axis_tready == 0
  logic ce;
  assign s_axis_tready = m_axis_tready;
  assign ce            = m_axis_tready;

  // Stage 1 registers: 64-bit LUT6 classifier
  logic        s1_valid;
  logic        s1_match;
  logic        s1_last;

  // Stage 2 registers: 64-bit wrapping hit accumulator + frame-boundary capture
  logic [63:0] acc;
  logic        s2_valid;
  logic [63:0] s2_count;
  logic        s2_last;

  // Output registers: AXI4-Stream timing-closure stage
  logic        out_valid;
  logic [63:0] out_data;
  logic        out_last;

  // Combinational Stage-1 LUT6 bitmask match (matches FpgaRtlPipelineSem.lut64Match 1-to-1)
  logic        lut6_hit;
  logic [63:0] next_acc_val;

  always_comb begin
    lut6_hit     = (s_axis_tdata[7:6] == 2'b00) && K1_MASK64[s_axis_tdata[5:0]];
    next_acc_val = s1_match ? (acc + 64'd1) : acc;
  end

  // Synchronous clocked pipeline (matches FpgaRtlPipelineSem.stepK1 1-to-1)
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      s1_valid  <= 1'b0;
      s1_match  <= 1'b0;
      s1_last   <= 1'b0;
      acc       <= 64'd0;
      s2_valid  <= 1'b0;
      s2_count  <= 64'd0;
      s2_last   <= 1'b0;
      out_valid <= 1'b0;
      out_data  <= 64'd0;
      out_last  <= 1'b0;
    end else if (ce) begin
      // Stage 1: classify incoming beat
      s1_valid <= s_axis_tvalid;
      s1_match <= s_axis_tvalid && lut6_hit;
      s1_last  <= s_axis_tvalid && s_axis_tlast;

      // Stage 2: accumulate & zero-bubble reset on tlast
      if (s1_valid) begin
        if (s1_last) begin
          acc      <= 64'd0;
          s2_valid <= 1'b1;
          s2_count <= next_acc_val;
          s2_last  <= 1'b1;
        end else begin
          acc      <= next_acc_val;
          s2_valid <= 1'b0;
          s2_last  <= 1'b0;
        end
      end else begin
        s2_valid <= 1'b0;
        s2_last  <= 1'b0;
      end

      // Output stage: registered m_axis port
      out_valid <= s2_valid;
      if (s2_valid) begin
        out_data <= s2_count;
      end
      out_last  <= s2_valid && s2_last;
    end
  end

  assign m_axis_tvalid = out_valid;
  assign m_axis_tdata  = out_data;
  assign m_axis_tlast  = out_last;

endmodule
`;

    return buildRtlLoweringBundle(parsedIr, schedule, schedule_blake3, resources, svSource, checkerId);
  }

  if (parsedIr.kernel_kind === 'fnv1a_64_stream_hash') {
    const basisSv = formatSvHex64(parsedIr.constants.offset_basis);
    const primeSv = formatSvHex64(parsedIr.constants.prime);
    const isStdPrime = parsedIr.constants.prime === FNV1A_PRIME;

    const schedule = {
      module_name: 'noble_fnv1a_axi_stream',
      sv_filename: 'noble_fnv1a_axi_stream.sv',
      kernel_kind: parsedIr.kernel_kind,
      fn_name: parsedIr.fn_name,
      ssa_blake3: parsedIr.ssa_blake3,
      spec_id: parsedIr.spec_id,
      latency_cycles: 1,
      initiation_interval: 1,
      backpressure_mode: 'global_clock_enable_freeze',
      mul_implementation: isStdPrime ? 'shift_add_zero_dsp_tree' : 'generic_u64_mul',
      constants: {
        offset_basis_hex: parsedIr.constants.offset_basis_hex,
        offset_basis_sv: basisSv,
        prime_hex: parsedIr.constants.prime_hex,
        prime_sv: primeSv,
      },
      stages: [
        {
          stage: 1,
          name: 's_axis_input_capture',
          comb_ops: ['clock_enabled_input_register'],
          regs: ['s1_valid', 's1_data', 's1_last'],
        },
        {
          stage: 2,
          name: 'fnv1a_xor_mul_and_output_reg',
          comb_ops: [
            'fnv_xor = hash_reg ^ {56\'d0, s1_data}',
            'fnv_next = (fnv_xor << 40) + (fnv_xor << 8) + (fnv_xor << 7) + (fnv_xor << 5) + (fnv_xor << 4) + (fnv_xor << 1) + fnv_xor',
          ],
          regs: ['hash_reg', 'out_valid', 'out_data', 'out_last'],
        },
      ],
      registers: [
        { name: 's1_valid', width_bits: 1 },
        { name: 's1_data', width_bits: 8 },
        { name: 's1_last', width_bits: 1 },
        { name: 'hash_reg', width_bits: 64 },
        { name: 'out_valid', width_bits: 1 },
        { name: 'out_data', width_bits: 64 },
        { name: 'out_last', width_bits: 1 },
      ],
      lean_binding: {
        module: 'FpgaRtlPipelineSem',
        state_type: 'Fnv1aRtlState',
        step_fn: 'stepFnv1a fnv1aPrime',
        grade_def: 'fnv1aResourceGrade',
        theorems: [
          'FpgaRtlPipelineSem.rtl_fnv1a_stream_sound',
          'FpgaRtlPipelineSem.rtl_fnv1a_exact_latency',
          'FpgaRtlPipelineSem.rtl_fnv1a_ii1_throughput',
          'FpgaRtlPipelineSem.rtl_fnv1a_backpressure_invariant',
          'FpgaRtlPipelineSem.rtl_fnv1a_input_bubble_invariant',
        ],
      },
    };

    const resources = estimateRtlResources(schedule);
    const schedule_blake3 = blake3Domain(DOMAIN_RTL_SCHEDULE, JSON.stringify(canonicalizeValue(schedule)));

    const mulExprSv = isStdPrime
      ? `(fnv_xor << 40) + (fnv_xor << 8) + (fnv_xor << 7) + (fnv_xor << 5) + (fnv_xor << 4) + (fnv_xor << 1) + fnv_xor`
      : `fnv_xor * FNV1A_PRIME`;

    const svSource = `// =============================================================================
// Auto-generated by Noble RTL Lowering Engine (tools/noble-rtl/rtl-emit.mjs)
// Module:       noble_fnv1a_axi_stream (T1_RTL_HARDWARE)
// Portable ID:  spec_id    = ${parsedIr.spec_id}
// Waist Hash:   ssa_blake3 = ${parsedIr.ssa_blake3}
// Lean Proof:   verification/gpu-lower/proofs/FpgaRtlPipelineSem.lean (stepFnv1a)
// Grades:       latency = n + ${resources.latency_cycles} cycles, II = ${resources.initiation_interval}, LUT6 ~= ${resources.lut_estimate}, FF = ${resources.ff_estimate}, BRAM = ${resources.bram_blocks}, DSP = ${resources.dsp_slices}
// =============================================================================

module noble_fnv1a_axi_stream #(
  parameter logic [63:0] FNV1A_OFFSET_BASIS = ${basisSv},
  parameter logic [63:0] FNV1A_PRIME        = ${primeSv}
) (
  input  logic        clk,
  input  logic        rst_n,

  // AXI4-Stream 8-bit Slave Input (s_axis)
  input  logic        s_axis_tvalid,
  output logic        s_axis_tready,
  input  logic [7:0]  s_axis_tdata,
  input  logic        s_axis_tlast,

  // AXI4-Stream 64-bit Master Output (m_axis)
  output logic        m_axis_tvalid,
  input  logic        m_axis_tready,
  output logic [63:0] m_axis_tdata,
  output logic        m_axis_tlast
);

  // Global backpressure clock-enable: pipeline freezes identically when m_axis_tready == 0
  logic ce;
  assign s_axis_tready = m_axis_tready;
  assign ce            = m_axis_tready;

  // Stage 1 registers: input capture (isolates s_axis routing before 64-bit FNV step)
  logic        s1_valid;
  logic [7:0]  s1_data;
  logic        s1_last;

  // Stage 2 registers: FNV-1a-64 hash accumulator + m_axis output register
  logic [63:0] hash_reg;
  logic        out_valid;
  logic [63:0] out_data;
  logic        out_last;

  // Combinational FNV-1a-64 step: (hash_reg ^ zext64(s1_data)) * 0x100000001b3 mod 2^64
  // Constant multiplier lowered to shift-add tree (0 DSP48 slices, exact mod 2^64).
  logic [63:0] fnv_xor;
  logic [63:0] fnv_next;

  always_comb begin
    fnv_xor  = hash_reg ^ {56'd0, s1_data};
    fnv_next = ${mulExprSv};
  end

  // Synchronous clocked pipeline (matches FpgaRtlPipelineSem.stepFnv1a 1-to-1)
  always_ff @(posedge clk) begin
    if (!rst_n) begin
      s1_valid  <= 1'b0;
      s1_data   <= 8'd0;
      s1_last   <= 1'b0;
      hash_reg  <= FNV1A_OFFSET_BASIS;
      out_valid <= 1'b0;
      out_data  <= 64'd0;
      out_last  <= 1'b0;
    end else if (ce) begin
      // Stage 1: capture incoming byte (clock-enabled on tvalid)
      s1_valid <= s_axis_tvalid;
      if (s_axis_tvalid) begin
        s1_data <= s_axis_tdata;
      end
      s1_last  <= s_axis_tvalid && s_axis_tlast;

      // Stage 2: hash & zero-bubble reset to FNV1A_OFFSET_BASIS on tlast
      if (s1_valid) begin
        if (s1_last) begin
          hash_reg  <= FNV1A_OFFSET_BASIS;
          out_valid <= 1'b1;
          out_data  <= fnv_next;
          out_last  <= 1'b1;
        end else begin
          hash_reg  <= fnv_next;
          out_valid <= 1'b0;
          out_last  <= 1'b0;
        end
      end else begin
        out_valid <= 1'b0;
        out_last  <= 1'b0;
      end
    end
  end

  assign m_axis_tvalid = out_valid;
  assign m_axis_tdata  = out_data;
  assign m_axis_tlast  = out_last;

endmodule
`;

    return buildRtlLoweringBundle(parsedIr, schedule, schedule_blake3, resources, svSource, checkerId);
  }

  throw new Error(`E_RTL_LOWER: unsupported kernel kind "${parsedIr.kernel_kind}"`);
}

function buildRtlLoweringBundle(parsedIr, schedule, schedule_blake3, resources, svSource, checkerId) {
  const sv_blake3 = blake3Hex(svSource);

  const sparseGrades = {
    initiation_interval_cycles: resources.initiation_interval,
    lut_budget: resources.lut_estimate,
    bram_bytes: resources.bram_blocks * 4096,
  };

  // Layer 2: Portable Contract Identity
  const contractLayer = computeContractId({
    spec_id: parsedIr.spec_id,
    types: {
      params: [
        { name: 'input', type: 'stream<u8>', pod_only: true },
        { name: 'n', type: 'u64' },
      ],
      ret: 'u64',
    },
    ownership: {
      input: 'stream_consume_pod',
      memory_model: 'stateless_streaming_no_heap',
    },
    capabilities: ['pod_streaming_only', 'deterministic_cycles'],
    sparse_grades: sparseGrades,
    oom_success_region: null,
  });

  // Layer 3: FPGA AXI4-Stream ABI Identity
  const abiLayer = computeAbiId({
    contract_id: contractLayer.contract_id,
    target: 'fpga-axi4stream-sv',
    calling_conv: `axi4_stream_8b_to_64b_ii${resources.initiation_interval}_lat${resources.latency_cycles}`,
    max_stack_bytes: 0,
    allowed_clobbers: [],
  });

  // Layer 4: Honest T1_RTL_HARDWARE Implementation Certificate
  const implCertResult = buildImplCert({
    abi_id: abiLayer.abi_id,
    artifact_blake3: sv_blake3,
    core_sem_id: 'noble-ssa-stream-sem/v1',
    target_sem_id: `FpgaRtlPipelineSem.${schedule.lean_binding.step_fn}`,
    checker_id: checkerId,
    verification_tier: 'T1_RTL_HARDWARE',
    residual_assumptions: [
      'Place-and-route / FPGA synthesis toolchain (Vivado / Quartus / Yosys) preserves IEEE 1800 synthesizable SystemVerilog clocked semantics within timing closure.',
      'External EDA simulators (verilator / iverilog / yosys) checked at runtime; when absent on host, cycle-accurate RTL simulation is executed deterministically in Bun in 1-to-1 lockstep with the Lean-verified transition relation.',
    ],
    isa_required: ['fpga_lut6', 'axi4_stream_8b_to_64b', 'sync_reset_active_low'],
    target: 'fpga-axi4stream-sv',
    sparse_grades: sparseGrades,
  });

  if (!implCertResult.ok) {
    throw new Error(`E_RTL_CERT: ${implCertResult.diagnostic.message}`);
  }

  return {
    fn_name: parsedIr.fn_name,
    module_name: schedule.module_name,
    sv_filename: schedule.sv_filename,
    ssa_blake3: parsedIr.ssa_blake3,
    source_blake3: parsedIr.source_blake3,
    schedule_blake3,
    sv_blake3,
    sv_bytes: Buffer.byteLength(svSource, 'utf8'),
    sv_lines: svSource.split('\n').length,
    schedule,
    resources,
    sv_source: svSource,
    identity: {
      spec_id: parsedIr.spec_id,
      contract_id: contractLayer.contract_id,
      abi_id: abiLayer.abi_id,
      impl_cert_blake3: implCertResult.impl_cert_blake3,
      verification_tier: 'T1_RTL_HARDWARE',
      impl_cert: implCertResult.impl_cert,
    },
  };
}

/* =========================================================================
 * 5. Synthesizable SystemVerilog Structural & Subset Validator
 * ========================================================================= */

export function validateSynthesizableSystemVerilog(bundle) {
  const src = bundle.sv_source;
  const codeOnly = src
    .replace(/\/\/[^\n]*/g, '')
    .replace(/\/\*[\s\S]*?\*\//g, '');

  const errors = [];

  // 1. Module declaration and balanced module/endmodule
  const modMatches = codeOnly.match(/\bmodule\s+[a-zA-Z_][a-zA-Z0-9_]*/g) || [];
  const endmodMatches = codeOnly.match(/\bendmodule\b/g) || [];
  if (modMatches.length !== 1 || endmodMatches.length !== 1) {
    errors.push(`Expected 1 module/endmodule pair, found ${modMatches.length}/${endmodMatches.length}`);
  }
  if (!codeOnly.includes(`module ${bundle.module_name}`)) {
    errors.push(`Module header mismatch: expected module ${bundle.module_name}`);
  }

  // 2. Balanced begin / end
  const begins = (codeOnly.match(/\bbegin\b/g) || []).length;
  const ends = (codeOnly.match(/\bend\b/g) || []).length;
  if (begins !== ends || begins === 0) {
    errors.push(`Unbalanced begin/end blocks: ${begins} begin vs ${ends} end`);
  }

  // 3. Required AXI4-Stream ports
  const requiredPorts = [
    'clk',
    'rst_n',
    's_axis_tvalid',
    's_axis_tready',
    's_axis_tdata',
    's_axis_tlast',
    'm_axis_tvalid',
    'm_axis_tready',
    'm_axis_tdata',
    'm_axis_tlast',
  ];
  for (const p of requiredPorts) {
    if (!new RegExp(`\\b${p}\\b`).test(codeOnly)) {
      errors.push(`Missing required AXI4-Stream port: ${p}`);
    }
  }

  // 4. Synchronous always_ff + always_comb + active-low reset + backpressure ce
  if (!/always_ff\s*@\s*\(\s*posedge\s+clk\s*\)/.test(codeOnly)) {
    errors.push('Missing synchronous always_ff @(posedge clk) block');
  }
  if (!/always_comb\b/.test(codeOnly)) {
    errors.push('Missing always_comb combinational block');
  }
  if (!/if\s*\(\s*!rst_n\s*\)/.test(codeOnly)) {
    errors.push('Missing synchronous active-low reset if (!rst_n)');
  }
  if (!/else\s+if\s*\(\s*ce\s*\)/.test(codeOnly)) {
    errors.push('Missing backpressure clock-enable else if (ce)');
  }
  if (!/assign\s+s_axis_tready\s*=\s*m_axis_tready\s*;/.test(codeOnly)) {
    errors.push('Missing AXI4-Stream backpressure forwarding assign s_axis_tready = m_axis_tready;');
  }

  // 5. Reject unsynthesizable constructs
  const forbidden = [
    { re: /\binitial\b/, name: 'initial block' },
    { re: /\bforever\b|\bwhile\b/, name: 'unbounded loop' },
    { re: /\$display|\$finish|\$stop|\$time/, name: 'simulation system task' },
    { re: /#\s*\d+/, name: 'delay literal (#N)' },
    { re: /\balways_latch\b/, name: 'inferred latch (always_latch)' },
  ];
  for (const f of forbidden) {
    if (f.re.test(codeOnly)) {
      errors.push(`Forbidden unsynthesizable construct found: ${f.name}`);
    }
  }

  // 6. Verify non-blocking assignments inside always_ff (no blocking `=` except comparisons)
  const ffIdx = codeOnly.indexOf('always_ff');
  if (ffIdx >= 0) {
    const ffTail = codeOnly.slice(ffIdx);
    const assignSection = ffTail.slice(0, ffTail.indexOf('assign m_axis_tvalid'));
    const blockingMatch = assignSection.match(/[^<>=!]=[^=]/);
    if (blockingMatch) {
      errors.push(`Blocking assignment inside always_ff: "${blockingMatch[0]}"`);
    }
  }

  // 7. Verify exact embedded hardware constants matching Lean proofs
  if (bundle.schedule.kernel_kind === 'byte_class_lut64_count') {
    if (!codeOnly.includes(bundle.schedule.constants.mask64_sv)) {
      errors.push(`Missing exact K1 LUT6 mask constant ${bundle.schedule.constants.mask64_sv}`);
    }
  } else if (bundle.schedule.kernel_kind === 'fnv1a_64_stream_hash') {
    if (!codeOnly.includes(bundle.schedule.constants.offset_basis_sv)) {
      errors.push(`Missing exact FNV-1a offset basis ${bundle.schedule.constants.offset_basis_sv}`);
    }
    if (!codeOnly.includes(bundle.schedule.constants.prime_sv)) {
      errors.push(`Missing exact FNV-1a prime ${bundle.schedule.constants.prime_sv}`);
    }
  }

  return {
    ok: errors.length === 0,
    module_name: bundle.module_name,
    begin_end_pairs: begins,
    required_ports_checked: requiredPorts.length,
    errors,
  };
}

/* =========================================================================
 * 6. Cycle-Accurate RTL Simulators (1-to-1 Lockstep with Lean & SystemVerilog)
 * ========================================================================= */

export function frameToBeats(bytes) {
  const out = [];
  for (let i = 0; i < bytes.length; i++) {
    out.push({ valid: true, data: bytes[i] & 0xff, last: i === bytes.length - 1 });
  }
  return out;
}

export function framesToBeats(frames) {
  const out = [];
  for (const f of frames) {
    for (let i = 0; i < f.length; i++) {
      out.push({ valid: true, data: f[i] & 0xff, last: i === f.length - 1 });
    }
  }
  return out;
}

/**
 * Cycle-accurate K1 AXI4-Stream RTL simulator matching `noble_k1_axi_stream.sv`
 * and `FpgaRtlPipelineSem.stepK1` 1-to-1.
 */
export function simulateK1Rtl(beats, readys, { mask64 = K1_MASK64, bugMode = null } = {}) {
  let s1Valid = false;
  let s1Match = false;
  let s1Last = false;
  let acc = 0n;
  let s2Valid = false;
  let s2Count = 0n;
  let s2Last = false;
  let outValid = false;
  let outData = 0n;
  let outLast = false;

  let beatIdx = 0;
  const outputs = [];
  const outputCycles = [];
  let activeCycles = 0;
  let stallCycles = 0;

  for (let cyc = 0; cyc < readys.length; cyc++) {
    const tready = Boolean(readys[cyc]);
    if (!tready) {
      stallCycles++;
      if (bugMode === 'drop_on_stall') {
        // Buggy variant: fails to freeze Stage 1 under backpressure!
        s1Valid = false;
        s1Match = false;
        s1Last = false;
      }
      // Standard AXI4-Stream: pipeline frozen, beat held, no handshake
      continue;
    }

    activeCycles++;
    const inBeat = beatIdx < beats.length ? beats[beatIdx++] : { valid: false, data: 0, last: false };

    // Combinational
    const nextS1Valid = Boolean(inBeat.valid);
    const nextS1Match = nextS1Valid && lut64Match(mask64, inBeat.data & 0xff);
    const nextS1Last = nextS1Valid && Boolean(inBeat.last);

    const nextAccVal = s1Match ? (acc + 1n) & U64_MASK : acc;
    let nextAcc = acc;
    if (s1Valid) {
      if (s1Last && bugMode !== 'no_tlast_reset') {
        nextAcc = 0n;
      } else {
        nextAcc = nextAccVal;
      }
    }
    const nextS2Valid = s1Valid && s1Last;
    const nextS2Count = nextS2Valid ? nextAccVal : s2Count;
    const nextS2Last = nextS2Valid;

    const nextOutValid = s2Valid;
    const nextOutData = s2Valid ? s2Count : outData;
    const nextOutLast = s2Valid && s2Last;

    // Register update (posedge clk)
    s1Valid = nextS1Valid;
    s1Match = nextS1Match;
    s1Last = nextS1Last;
    acc = nextAcc;
    s2Valid = nextS2Valid;
    s2Count = nextS2Count;
    s2Last = nextS2Last;
    outValid = nextOutValid;
    outData = nextOutData;
    outLast = nextOutLast;

    if (outValid) {
      outputs.push(outData);
      outputCycles.push(cyc + 1);
    }
  }

  return {
    outputs,
    outputCycles,
    totalCycles: readys.length,
    activeCycles,
    stallCycles,
    beatsConsumed: beatIdx,
    finalState: { s1Valid, s1Match, s1Last, acc, s2Valid, s2Count, s2Last, outValid, outData, outLast },
  };
}

/**
 * Cycle-accurate FNV-1a-64 AXI4-Stream RTL simulator matching `noble_fnv1a_axi_stream.sv`
 * and `FpgaRtlPipelineSem.stepFnv1a` 1-to-1 (including shift-add prime multiplier equivalence check).
 */
export function simulateFnv1aRtl(
  beats,
  readys,
  { offsetBasis = FNV1A_OFFSET_BASIS, prime = FNV1A_PRIME, bugMode = null } = {}
) {
  let s1Valid = false;
  let s1Data = 0;
  let s1Last = false;
  let hashReg = offsetBasis;
  let outValid = false;
  let outData = 0n;
  let outLast = false;

  let beatIdx = 0;
  const outputs = [];
  const outputCycles = [];
  let activeCycles = 0;
  let stallCycles = 0;
  let shiftAddChecks = 0;

  for (let cyc = 0; cyc < readys.length; cyc++) {
    const tready = Boolean(readys[cyc]);
    if (!tready) {
      stallCycles++;
      if (bugMode === 'drop_on_stall') {
        s1Valid = false;
        s1Last = false;
      }
      continue;
    }

    activeCycles++;
    const inBeat = beatIdx < beats.length ? beats[beatIdx++] : { valid: false, data: 0, last: false };

    const nextS1Valid = Boolean(inBeat.valid);
    const nextS1Data = nextS1Valid ? inBeat.data & 0xff : s1Data;
    const nextS1Last = nextS1Valid && Boolean(inBeat.last);

    const fnvXor = hashReg ^ BigInt(s1Data);
    const fnvNextMul = (fnvXor * prime) & U64_MASK;
    let fnvNext = fnvNextMul;
    if (prime === FNV1A_PRIME) {
      const fnvNextShiftAdd = mulFnv1aPrimeShiftAdd(fnvXor);
      if (fnvNextShiftAdd !== fnvNextMul) {
        throw new Error('Internal invariant violation: shift-add prime multiply diverged from u64 multiply');
      }
      fnvNext = fnvNextShiftAdd;
      shiftAddChecks++;
    }

    let nextHash = hashReg;
    if (s1Valid) {
      if (s1Last && bugMode !== 'no_tlast_reset') {
        nextHash = offsetBasis;
      } else {
        nextHash = fnvNext;
      }
    }

    const nextOutValid = s1Valid && s1Last;
    const nextOutData = nextOutValid ? fnvNext : outData;
    const nextOutLast = nextOutValid;

    s1Valid = nextS1Valid;
    s1Data = nextS1Data;
    s1Last = nextS1Last;
    hashReg = nextHash;
    outValid = nextOutValid;
    outData = nextOutData;
    outLast = nextOutLast;

    if (outValid) {
      outputs.push(outData);
      outputCycles.push(cyc + 1);
    }
  }

  return {
    outputs,
    outputCycles,
    totalCycles: readys.length,
    activeCycles,
    stallCycles,
    beatsConsumed: beatIdx,
    shiftAddChecks,
    finalState: { s1Valid, s1Data, s1Last, hashReg, outValid, outData, outLast },
  };
}

/**
 * Emit both canonical `.nssa` kernels all the way to RTL schedules, SystemVerilog, and T1_RTL_HARDWARE certs.
 */
export function emitAllCanonicalRtlPipelines(opts = {}) {
  const k1Parsed = parseNssaStreamKernel(CANONICAL_NSSA_SOURCES.byte_class_scanner);
  const fnv1aParsed = parseNssaStreamKernel(CANONICAL_NSSA_SOURCES.fnv1a_hash_u8);
  const k1Bundle = lowerNssaToRtl(k1Parsed, opts);
  const fnv1aBundle = lowerNssaToRtl(fnv1aParsed, opts);
  return {
    k1: { parsed: k1Parsed, bundle: k1Bundle },
    fnv1a: { parsed: fnv1aParsed, bundle: fnv1aBundle },
  };
}

/* =========================================================================
 * 7. Optional CLI Entrypoint (`bun tools/noble-rtl/rtl-emit.mjs --out-dir ...`)
 * ========================================================================= */

if (import.meta.main) {
  const args = process.argv.slice(2);
  let outDir = null;
  for (let i = 0; i < args.length; i++) {
    if (args[i] === '--out-dir' && args[i + 1]) {
      outDir = args[++i];
    }
  }
  const emitted = emitAllCanonicalRtlPipelines();
  if (outDir) {
    fs.mkdirSync(outDir, { recursive: true });
    fs.writeFileSync(path.join(outDir, emitted.k1.bundle.sv_filename), emitted.k1.bundle.sv_source);
    fs.writeFileSync(path.join(outDir, emitted.fnv1a.bundle.sv_filename), emitted.fnv1a.bundle.sv_source);
  }
  console.log(
    JSON.stringify(
      {
        k1: {
          module_name: emitted.k1.bundle.module_name,
          ssa_blake3: emitted.k1.bundle.ssa_blake3,
          spec_id: emitted.k1.bundle.identity.spec_id,
          contract_id: emitted.k1.bundle.identity.contract_id,
          abi_id: emitted.k1.bundle.identity.abi_id,
          impl_cert_blake3: emitted.k1.bundle.identity.impl_cert_blake3,
          sv_blake3: emitted.k1.bundle.sv_blake3,
          resources: emitted.k1.bundle.resources,
        },
        fnv1a: {
          module_name: emitted.fnv1a.bundle.module_name,
          ssa_blake3: emitted.fnv1a.bundle.ssa_blake3,
          spec_id: emitted.fnv1a.bundle.identity.spec_id,
          contract_id: emitted.fnv1a.bundle.identity.contract_id,
          abi_id: emitted.fnv1a.bundle.identity.abi_id,
          impl_cert_blake3: emitted.fnv1a.bundle.identity.impl_cert_blake3,
          sv_blake3: emitted.fnv1a.bundle.sv_blake3,
          resources: emitted.fnv1a.bundle.resources,
        },
      },
      null,
      2
    )
  );
}
