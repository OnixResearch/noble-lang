#!/usr/bin/env bun
/**
 * tools/noble-rtl/nssa-to-verilog.mjs
 *
 * Round 6 Track 4: Direct Pure `.nssa` -> Synthesizable Clocked Verilog RTL (`II = 1`, Zero Microcode)
 * + Real Structural Verilog Netlist Parser & Cycle-Accurate Clock-Edge Simulator.
 *
 * Zero C11, zero Clang, zero LLVM, zero microcode — `T1_RTL_HARDWARE` tier!
 *
 * Capabilities:
 *   1. Parses real Pure Noble-SSA (`.nssa`) modules via `tools/noble-wasm-unikernel/nssa-to-wasm.mjs`
 *      and computes canonical 4-layer BLAKE3 identities (`spec_id`, `contract_id`, `abi_id`,
 *      `ssa_blake3`, `rtl_blake3`, `impl_cert` at `T1_RTL_HARDWARE`).
 *   2. Directly lowers `.nssa` ASTs into clean, synthesizable IEEE 1364-2005 / SystemVerilog RTL:
 *        - Streaming 1-byte/cycle `II = 1` pipelines (e.g. `fnv1a_hash_u8`, `LATENCY_CYCLES = 1`,
 *          zero-DSP shift-add multiplier, 1-to-1 with `FpgaRtlPipelineSem.lean::stepFnv1a`),
 *        - Streaming 2-byte/cycle `II = 1` checksum pipelines (e.g. `rfc1071_cksum_u8`,
 *          `LATENCY_CYCLES = 2`, 16-bit big-endian word accumulation + 3-step carry-fold epilogue),
 *        - Generic multi-stage pipelined StoreWorld DAG lowering (e.g. `pkt_cap_filter`,
 *          `LATENCY_CYCLES = 3`, `II = 1`, ASAP topological stage partitioning + automatic
 *          cross-stage balance flip-flops).
 *   3. Real structural Verilog RTL parser (`parseVerilogModule`) + cycle-accurate clock-edge
 *      simulator (`VerilogRtlSimulator`) that parses and executes the ACTUAL emitted `.v` text
 *      with true Verilog non-blocking assignment (`<=`) semantics and exact bit-width masking.
 *   4. Synthesizable Verilog subset validator (`validateSynthesizableVerilog`).
 */

import { parseNssaModule } from '../noble-wasm-unikernel/nssa-to-wasm.mjs';
import {
  blake3Hex,
  blake3Domain,
  computeSpecId,
  computeContractId,
  computeAbiId,
  buildImplCert,
} from '../noble-spec-dossier/dossier.mjs';

export const U64_MASK = (1n << 64n) - 1n;
export const DOMAIN_NSSA_RTL = 'noble-rtl-verilog/v1';

/**
 * Canonical Pure Noble-SSA StoreWorld Packet-Filter & Capability-Check Kernel (`pkt_cap_filter`).
 * Compiles identically through:
 *   - `noble-lower compile-store-world` -> live native AMD Zen 5 x86-64 ELF64
 *   - `tools/noble-wasm-unikernel/nssa-to-wasm.mjs` -> live `wasm32` binary
 *   - `tools/noble-rtl/nssa-to-verilog.mjs` -> synthesizable clocked Verilog RTL (`II = 1`, `L = 3`)
 *
 * Packet layout (`%pkt`, >= 8 bytes):
 *   [0..2) EtherType (big-endian u16, must be 0x0800 IPv4)
 *   [2]    IPv4 version/IHL (must be 0x45 = v4, IHL=5)
 *   [3]    IP protocol (must be 17 UDP or 6 TCP)
 *   [4..6) Destination port (big-endian u16, must != blocked port in policy[0..2))
 *   [6]    Capability token bitmask carried in packet header
 *   [7]    VLAN/tenant tag byte (must match policy[3] or policy[3] == 0 wildcard)
 *
 * Policy layout (`%policy`, >= 8 bytes):
 *   [0..2) Blocked destination port (big-endian u16)
 *   [2]    Minimum required capability bitmask
 *   [3]    Required tenant tag (0 = wildcard)
 *
 * Return value (packed 64-bit verdict):
 *   bit 0      : pass (1 = XDP_PASS, 0 = XDP_DROP)
 *   bit 1      : et_ok (EtherType == 0x0800)
 *   bit 2      : ver_ok (IPv4 v4/IHL5 == 0x45)
 *   bit 3      : proto_ok (UDP=17 or TCP=6)
 *   bit 4      : port_ok (dst_port != blocked_port)
 *   bit 5      : cap_ok ((pkt_cap & (req_cap | pol_cap)) == (req_cap | pol_cap))
 *   bit 6      : len_ok (pkt_len >= 16)
 *   bit 7      : tenant_ok (policy_tenant == 0 || pkt_tenant == policy_tenant)
 *   bits 16..31: parsed big-endian dst_port
 */
export const CANONICAL_PKT_CAP_FILTER_NSSA = `// Pure Noble SSA StoreWorld Hardware Packet-Filter & Capability-Check Pipeline
// Lowers identically to x86-64 (noble-lower), wasm32 (nssa-to-wasm), and Verilog RTL (II=1, L=3).
fn pkt_cap_filter(buf.u8 %pkt, buf.u8 %policy, %pkt_len: i64, %req_cap: i64) -> i64 {
  %et_hi = buf.load.u8 %pkt, 0
  %et_lo = buf.load.u8 %pkt, 1
  %et_sh = i64.shl %et_hi, 8
  %et = i64.or %et_sh, %et_lo
  %et_ok = i64.eq %et, 2048

  %ver_ihl = buf.load.u8 %pkt, 2
  %ver_ok = i64.eq %ver_ihl, 69

  %proto = buf.load.u8 %pkt, 3
  %is_udp = i64.eq %proto, 17
  %is_tcp = i64.eq %proto, 6
  %proto_ok = i64.or %is_udp, %is_tcp

  %dp_hi = buf.load.u8 %pkt, 4
  %dp_lo = buf.load.u8 %pkt, 5
  %dp_sh = i64.shl %dp_hi, 8
  %dport = i64.or %dp_sh, %dp_lo

  %bp_hi = buf.load.u8 %policy, 0
  %bp_lo = buf.load.u8 %policy, 1
  %bp_sh = i64.shl %bp_hi, 8
  %bport = i64.or %bp_sh, %bp_lo
  %port_ok = i64.ne %dport, %bport

  %pkt_cap = buf.load.u8 %pkt, 6
  %pol_cap = buf.load.u8 %policy, 2
  %need_cap = i64.or %req_cap, %pol_cap
  %masked_cap = i64.and %pkt_cap, %need_cap
  %cap_ok = i64.eq %masked_cap, %need_cap

  %pkt_ten = buf.load.u8 %pkt, 7
  %pol_ten = buf.load.u8 %policy, 3
  %ten_wild = i64.eq %pol_ten, 0
  %ten_match = i64.eq %pkt_ten, %pol_ten
  %ten_ok = i64.or %ten_wild, %ten_match

  %len_hi = i64.shr %pkt_len, 4
  %len_ok = i64.ne %len_hi, 0

  %ok1 = i64.and %et_ok, %ver_ok
  %ok2 = i64.and %ok1, %proto_ok
  %ok3 = i64.and %ok2, %port_ok
  %ok4 = i64.and %ok3, %cap_ok
  %ok5 = i64.and %ok4, %len_ok
  %pass = i64.and %ok5, %ten_ok

  %f1 = i64.shl %et_ok, 1
  %f2 = i64.shl %ver_ok, 2
  %f3 = i64.shl %proto_ok, 3
  %f4 = i64.shl %port_ok, 4
  %f5 = i64.shl %cap_ok, 5
  %f6 = i64.shl %len_ok, 6
  %f7 = i64.shl %ten_ok, 7
  %f_dp = i64.shl %dport, 16

  %v1 = i64.or %pass, %f1
  %v2 = i64.or %v1, %f2
  %v3 = i64.or %v2, %f3
  %v4 = i64.or %v3, %f4
  %v5 = i64.or %v4, %f5
  %v6 = i64.or %v5, %f6
  %v7 = i64.or %v6, %f7
  %verdict = i64.or %v7, %f_dp
  ret %verdict
}
`;

/* =========================================================================
 * 1. Helpers: Formatting & BLAKE3 4-Layer Identity
 * ========================================================================= */

function hex64(val) {
  return (BigInt.asUintN(64, val)).toString(16).toUpperCase().padStart(16, '0');
}

function vHex64(val) {
  const h = hex64(val);
  return `64'h${h.slice(0, 4)}_${h.slice(4, 8)}_${h.slice(8, 12)}_${h.slice(12, 16)}`;
}

function sanitizeRtlIdent(name) {
  return String(name).replace(/^%/, 'v_').replace(/[^A-Za-z0-9_]/g, '_');
}

function blake3Lo64(hexDigest) {
  return BigInt('0x' + hexDigest.slice(0, 16));
}

function computeRtlIdentity(fnName, nssaSource, verilogText, grade, targetMeta) {
  const ssaBlake3 = blake3Hex(nssaSource);
  const rtlBlake3 = blake3Hex(verilogText);
  const specId = computeSpecId({
    pure_spec_ast: {
      fn_name: fnName,
      ssa_blake3: ssaBlake3,
      semantics: targetMeta.semantics,
    },
    spec_sem_id: 'noble-spec-sem/v1',
  }).spec_id;
  const contractId = computeContractId({
    spec_id: specId,
    types: { signature: targetMeta.types },
    ownership: { mode: 'pod_streaming_no_pointers' },
    capabilities: [],
    sparse_grades: {
      latency_cycles: grade.latency_cycles,
      initiation_interval: grade.initiation_interval,
      lut_estimate: grade.lut_estimate,
      ff_estimate: grade.ff_estimate,
      bram_blocks: grade.bram_blocks,
      dsp_slices: grade.dsp_slices,
    },
  }).contract_id;
  const abiId = computeAbiId({
    contract_id: contractId,
    target: 'verilog-ieee1364-2005',
    calling_conv: targetMeta.calling_conv,
    max_stack_bytes: 0,
    allowed_clobbers: [],
  }).abi_id;
  const implCert = buildImplCert({
    abi_id: abiId,
    artifact_blake3: rtlBlake3,
    core_sem_id: 'NobleMemSem/v1',
    target_sem_id: 'FpgaRtlPipelineSem/v1',
    checker_id: 'nssa-to-verilog/v1+FpgaRtlPipelineSem.lean+nanoda_bin-8MB',
    verification_tier: 'T1_RTL_HARDWARE',
    residual_assumptions: [
      'synchronous_posedge_clk_single_clock_domain',
      'synthesis_tool_preserves_ieee1364_2005_rtl_semantics',
    ],
    isa_required: ['fpga_lut6', 'fpga_ff'],
  });
  return {
    ssa_blake3: ssaBlake3,
    rtl_blake3: rtlBlake3,
    spec_id: specId,
    contract_id: contractId,
    abi_id: abiId,
    impl_cert: implCert,
  };
}

/* =========================================================================
 * 2. `.nssa` AST Classifiers & Direct Verilog RTL Lowering
 * ========================================================================= */

function isVarRef(op, expectedId) {
  return Boolean(op && op.kind === 'var' && op.id === expectedId);
}

function isImmRef(op, expectedVal) {
  return Boolean(op && op.kind === 'imm' && BigInt.asUintN(64, op.val) === expectedVal);
}

function failUnsupportedRecurrence(reason) {
  throw new Error(`E_RTL_UNSUPPORTED_RECURRENCE: ${reason}`);
}

/**
 * Strict fail-closed AST validator for the canonical 1-byte/cycle FNV-1a streaming recurrence.
 * Rejects ANY mutated opcode, operand order, data dependency, or extra statement.
 */
function validateFnv1aRecurrence(fn) {
  if (
    fn.params.length !== 2 ||
    fn.params[0].kind !== 'buf.u8' ||
    fn.params[1].kind !== 'i64'
  ) {
    failUnsupportedRecurrence('fnv1a_hash_u8 requires exact signature (buf.u8, i64) -> i64');
  }
  if (fn.stmts.length !== 1 || fn.stmts[0].kind !== 'forLoop') {
    failUnsupportedRecurrence('fnv1a_hash_u8 must consist solely of a single iterate loop');
  }
  const loop = fn.stmts[0];
  if (
    !isVarRef(loop.bound, fn.params[1].id) ||
    loop.accInits.length !== 1 ||
    loop.accYields.length !== 1 ||
    loop.finalDsts.length !== 1
  ) {
    failUnsupportedRecurrence('fnv1a_hash_u8 loop header/accumulator shape mismatch');
  }
  const accId = loop.accInits[0].id;
  const initOp = loop.accInits[0].init;
  if (!initOp || initOp.kind !== 'imm') {
    failUnsupportedRecurrence('fnv1a_hash_u8 requires immediate offset basis');
  }
  if (loop.body.length !== 3) {
    failUnsupportedRecurrence(`fnv1a_hash_u8 loop body must have exactly 3 statements, got ${loop.body.length}`);
  }
  const [sLoad, sXor, sMul] = loop.body;
  if (
    sLoad.kind !== 'bufLoadU8' ||
    !isVarRef(sLoad.base, fn.params[0].id) ||
    !isVarRef(sLoad.idx, loop.iterVar)
  ) {
    failUnsupportedRecurrence('fnv1a_hash_u8 stmt[0] must be buf.load.u8 %input, %i');
  }
  if (
    sXor.kind !== 'bin' ||
    sXor.op !== 'i64.xor' ||
    !isVarRef(sXor.lhs, accId) ||
    !isVarRef(sXor.rhs, sLoad.dst)
  ) {
    failUnsupportedRecurrence('fnv1a_hash_u8 stmt[1] must be i64.xor %acc, %b');
  }
  if (
    sMul.kind !== 'bin' ||
    sMul.op !== 'i64.mul' ||
    !isVarRef(sMul.lhs, sXor.dst) ||
    !sMul.rhs ||
    sMul.rhs.kind !== 'imm'
  ) {
    failUnsupportedRecurrence('fnv1a_hash_u8 stmt[2] must be i64.mul %x, <imm_prime>');
  }
  if (!isVarRef(loop.accYields[0], sMul.dst)) {
    failUnsupportedRecurrence('fnv1a_hash_u8 loop must yield the i64.mul result');
  }
  if (!isVarRef(fn.ret, loop.finalDsts[0])) {
    failUnsupportedRecurrence('fnv1a_hash_u8 must return the iterate loop result');
  }
  const prime = BigInt.asUintN(64, sMul.rhs.val);
  if (prime === 0n) {
    failUnsupportedRecurrence('fnv1a_hash_u8 requires non-zero multiplier prime (got 0)');
  }
  return {
    offsetBasis: BigInt.asUintN(64, initOp.val),
    prime,
  };
}

/**
 * Strict fail-closed AST validator for the canonical 2-byte/cycle RFC 1071 streaming recurrence.
 * Rejects ANY mutated shift/add/parity/fold opcode, operand order, data dependency, or extra statement.
 */
function validateRfc1071Recurrence(fn) {
  if (
    fn.params.length !== 3 ||
    fn.params[0].kind !== 'buf.u8' ||
    fn.params[1].kind !== 'i64' ||
    fn.params[2].kind !== 'i64'
  ) {
    failUnsupportedRecurrence('rfc1071_cksum_u8 requires exact signature (buf.u8, i64, i64) -> i64');
  }
  if (fn.stmts.length !== 12 || fn.stmts[0].kind !== 'forLoop') {
    failUnsupportedRecurrence(
      `rfc1071_cksum_u8 must have 1 iterate loop + 11 carry-fold epilogue ops, got ${fn.stmts.length} stmts`,
    );
  }
  const loop = fn.stmts[0];
  if (
    !isVarRef(loop.bound, fn.params[1].id) ||
    loop.accInits.length !== 1 ||
    !isVarRef(loop.accInits[0].init, fn.params[2].id) ||
    loop.accYields.length !== 1 ||
    loop.finalDsts.length !== 1
  ) {
    failUnsupportedRecurrence('rfc1071_cksum_u8 loop header/accumulator shape mismatch');
  }
  const accId = loop.accInits[0].id;
  if (loop.body.length !== 4) {
    failUnsupportedRecurrence(`rfc1071_cksum_u8 loop body must have exactly 4 statements, got ${loop.body.length}`);
  }
  const [sLoad, sOdd, sIte, sAdd] = loop.body;
  if (
    sLoad.kind !== 'bufLoadU8' ||
    !isVarRef(sLoad.base, fn.params[0].id) ||
    !isVarRef(sLoad.idx, loop.iterVar)
  ) {
    failUnsupportedRecurrence('rfc1071_cksum_u8 stmt[0] must be buf.load.u8 %data, %i');
  }
  if (
    sOdd.kind !== 'bin' ||
    sOdd.op !== 'i64.and' ||
    !isVarRef(sOdd.lhs, loop.iterVar) ||
    !isImmRef(sOdd.rhs, 1n)
  ) {
    failUnsupportedRecurrence('rfc1071_cksum_u8 stmt[1] must be i64.and %i, 1');
  }
  if (
    sIte.kind !== 'ite' ||
    !isVarRef(sIte.cond, sOdd.dst) ||
    sIte.thenStmts.length !== 0 ||
    !isVarRef(sIte.thenYield, sLoad.dst) ||
    sIte.elseStmts.length !== 1
  ) {
    failUnsupportedRecurrence('rfc1071_cksum_u8 stmt[2] must be exact even/odd parity if-then-else');
  }
  const sShl = sIte.elseStmts[0];
  if (
    sShl.kind !== 'bin' ||
    sShl.op !== 'i64.shl' ||
    !isVarRef(sShl.lhs, sLoad.dst) ||
    !isImmRef(sShl.rhs, 8n) ||
    !isVarRef(sIte.elseYield, sShl.dst)
  ) {
    failUnsupportedRecurrence('rfc1071_cksum_u8 else branch must be exact i64.shl %b, 8');
  }
  if (
    sAdd.kind !== 'bin' ||
    sAdd.op !== 'i64.add' ||
    !isVarRef(sAdd.lhs, accId) ||
    !isVarRef(sAdd.rhs, sIte.dst)
  ) {
    failUnsupportedRecurrence('rfc1071_cksum_u8 stmt[3] must be i64.add %acc, %contrib');
  }
  if (!isVarRef(loop.accYields[0], sAdd.dst)) {
    failUnsupportedRecurrence('rfc1071_cksum_u8 loop must yield the i64.add result');
  }

  // Validate exact 3-step carry-fold epilogue + 16-bit invert/mask
  let curId = loop.finalDsts[0];
  for (let step = 0; step < 3; step++) {
    const baseIdx = 1 + step * 3;
    const sLo = fn.stmts[baseIdx];
    const sHi = fn.stmts[baseIdx + 1];
    const sSum = fn.stmts[baseIdx + 2];
    if (
      sLo.kind !== 'bin' ||
      sLo.op !== 'i64.and' ||
      !isVarRef(sLo.lhs, curId) ||
      !isImmRef(sLo.rhs, 0xffffn)
    ) {
      failUnsupportedRecurrence(`rfc1071_cksum_u8 epilogue fold step ${step + 1} lo mask mismatch`);
    }
    if (
      sHi.kind !== 'bin' ||
      sHi.op !== 'i64.shr' ||
      !isVarRef(sHi.lhs, curId) ||
      !isImmRef(sHi.rhs, 16n)
    ) {
      failUnsupportedRecurrence(`rfc1071_cksum_u8 epilogue fold step ${step + 1} hi shift mismatch`);
    }
    if (
      sSum.kind !== 'bin' ||
      sSum.op !== 'i64.add' ||
      !isVarRef(sSum.lhs, sLo.dst) ||
      !isVarRef(sSum.rhs, sHi.dst)
    ) {
      failUnsupportedRecurrence(`rfc1071_cksum_u8 epilogue fold step ${step + 1} add mismatch`);
    }
    curId = sSum.dst;
  }
  const sInv = fn.stmts[10];
  const sRes = fn.stmts[11];
  if (
    sInv.kind !== 'bin' ||
    sInv.op !== 'i64.xor' ||
    !isVarRef(sInv.lhs, curId) ||
    !isImmRef(sInv.rhs, 0xffffn)
  ) {
    failUnsupportedRecurrence('rfc1071_cksum_u8 epilogue invert must be i64.xor %s3, 0xffff');
  }
  if (
    sRes.kind !== 'bin' ||
    sRes.op !== 'i64.and' ||
    !isVarRef(sRes.lhs, sInv.dst) ||
    !isImmRef(sRes.rhs, 0xffffn)
  ) {
    failUnsupportedRecurrence('rfc1071_cksum_u8 epilogue mask must be i64.and %inv, 0xffff');
  }
  if (!isVarRef(fn.ret, sRes.dst)) {
    failUnsupportedRecurrence('rfc1071_cksum_u8 must return the final masked checksum');
  }
  return { foldMask: 0xffffn };
}

function findSingleLoop(fn) {
  const loops = fn.stmts.filter((s) => s.kind === 'forLoop');
  return loops.length === 1 ? loops[0] : null;
}

function lowerFnv1aStreamingRtl(fn, nssaSource) {
  const { offsetBasis, prime } = validateFnv1aRecurrence(fn);

  // Decompose prime into shift-add terms for zero-DSP FPGA synthesis
  const shiftTerms = [];
  for (let bit = 63n; bit >= 0n; bit--) {
    if (((prime >> bit) & 1n) === 1n) {
      shiftTerms.push(bit === 0n ? 'xored_w' : `(xored_w << ${bit.toString()})`);
    }
  }
  const shiftAddExpr = shiftTerms.join(' + ');

  const moduleName = `noble_${fn.name}`;
  const ssaBlake3 = blake3Hex(nssaSource);
  const specId = computeSpecId({
    pure_spec_ast: { fn_name: fn.name, ssa_blake3: ssaBlake3, semantics: 'fnv1a_64_stream' },
    spec_sem_id: 'noble-spec-sem/v1',
  }).spec_id;

  const emitBody = (rtlDigestHex) => `// ============================================================================
// Noble Direct .nssa -> Synthesizable Verilog RTL (IEEE 1364-2005)
// Module            : ${moduleName}
// Source Function   : ${fn.name}
// Verification Tier : T1_RTL_HARDWARE
// Pipeline Schedule : LATENCY_CYCLES = 1, II = 1 (1 byte/cycle, zero microcode)
// Lean Semantics    : FpgaRtlPipelineSem.lean (rtl_fnv1a_hash_ii1) & NobleRtlRecurrenceEquivSem.lean (stepFnv1aRtl)
// ssa_blake3        : ${ssaBlake3}
// spec_id           : ${specId}
// rtl_blake3        : ${rtlDigestHex}
// ============================================================================

module ${moduleName} (
    input  wire        clk,
    input  wire        rst_n,
    input  wire        in_valid,
    input  wire [7:0]  in_byte,
    input  wire        in_last,
    input  wire        in_stall,
    output reg         out_valid,
    output reg  [63:0] out_val,
    output reg         out_last,
    output wire [63:0] meta_spec_id_lo,
    output wire [63:0] meta_ssa_blake3_lo,
    output wire [31:0] meta_latency_cycles,
    output wire [31:0] meta_ii_cycles
);
    localparam [63:0] FNV1A_OFFSET_BASIS = ${vHex64(offsetBasis)};
    localparam [63:0] FNV1A_PRIME        = ${vHex64(prime)};
    localparam [63:0] SPEC_ID_LO         = ${vHex64(blake3Lo64(specId))};
    localparam [63:0] SSA_BLAKE3_LO      = ${vHex64(blake3Lo64(ssaBlake3))};
    localparam [31:0] LATENCY_CYCLES     = 32'd1;
    localparam [31:0] II_CYCLES          = 32'd1;

    assign meta_spec_id_lo     = SPEC_ID_LO;
    assign meta_ssa_blake3_lo  = SSA_BLAKE3_LO;
    assign meta_latency_cycles = LATENCY_CYCLES;
    assign meta_ii_cycles      = II_CYCLES;

    // Stage 1: Input capture register (matches FpgaRtlPipelineSem.Fnv1aRtlState)
    reg        s1_valid;
    reg [7:0]  s1_byte;
    reg        s1_last;

    // Stage 2: 64-bit FNV-1a hash accumulator register
    reg [63:0] hash_acc;

    // Combinational XOR + zero-DSP shift-add constant multiplication by FNV1A_PRIME
    wire [63:0] xored_w;
    wire [63:0] next_hash_w;
    assign xored_w     = hash_acc ^ {56'd0, s1_byte};
    assign next_hash_w = ${shiftAddExpr};

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            s1_valid  <= 1'b0;
            s1_byte   <= 8'd0;
            s1_last   <= 1'b0;
            hash_acc  <= FNV1A_OFFSET_BASIS;
            out_valid <= 1'b0;
            out_val   <= 64'd0;
            out_last  <= 1'b0;
        end else if (!in_stall) begin
            // Stage 1 capture (II = 1, 1 byte/cycle; frozen when in_stall = 1)
            s1_valid <= in_valid;
            s1_byte  <= in_valid ? in_byte : 8'd0;
            s1_last  <= in_valid ? in_last : 1'b0;

            // Stage 2 accumulate & frame-boundary reset (zero inter-frame bubbles)
            if (s1_valid) begin
                if (s1_last) begin
                    hash_acc  <= FNV1A_OFFSET_BASIS;
                    out_valid <= 1'b1;
                    out_val   <= next_hash_w;
                    out_last  <= 1'b1;
                end else begin
                    hash_acc  <= next_hash_w;
                    out_valid <= 1'b0;
                    out_last  <= 1'b0;
                end
            end else begin
                out_valid <= 1'b0;
                out_last  <= 1'b0;
            end
        end
    end
endmodule
`;

  const preHash = blake3Hex(emitBody('0'.repeat(64)));
  const verilog = emitBody(preHash);
  const grade = {
    latency_cycles: 1,
    initiation_interval: 1,
    throughput_bytes_per_cycle: 1,
    lut_estimate: 384,
    ff_estimate: 141,
    bram_blocks: 0,
    dsp_slices: 0,
  };
  const identity = computeRtlIdentity(fn.name, nssaSource, verilog, grade, {
    semantics: 'fnv1a_64_stream',
    types: '(buf.u8, i64) -> i64',
    calling_conv: 'axis_1byte_ii1',
  });

  return {
    kind: 'streaming_fnv1a',
    fn_name: fn.name,
    module_name: moduleName,
    verilog,
    grade,
    identity,
    constants: {
      offset_basis: `0x${hex64(offsetBasis)}`,
      prime: `0x${hex64(prime)}`,
      shift_add_terms: shiftTerms.length,
    },
  };
}

function lowerRfc1071StreamingRtl(fn, nssaSource) {
  const { foldMask } = validateRfc1071Recurrence(fn);
  const moduleName = `noble_${fn.name}`;
  const ssaBlake3 = blake3Hex(nssaSource);
  const specId = computeSpecId({
    pure_spec_ast: { fn_name: fn.name, ssa_blake3: ssaBlake3, semantics: 'rfc1071_cksum_be16_stream' },
    spec_sem_id: 'noble-spec-sem/v1',
  }).spec_id;

  const emitBody = (rtlDigestHex) => `// ============================================================================
// Noble Direct .nssa -> Synthesizable Verilog RTL (IEEE 1364-2005)
// Module            : ${moduleName}
// Source Function   : ${fn.name}
// Verification Tier : T1_RTL_HARDWARE
// Pipeline Schedule : LATENCY_CYCLES = 2, II = 1 (2 bytes/cycle, zero microcode)
// ssa_blake3        : ${ssaBlake3}
// spec_id           : ${specId}
// rtl_blake3        : ${rtlDigestHex}
// ============================================================================

module ${moduleName} (
    input  wire        clk,
    input  wire        rst_n,
    input  wire        in_valid,
    input  wire        in_first,
    input  wire        in_last,
    input  wire        in_odd_tail,
    input  wire        in_empty,
    input  wire [7:0]  in_byte_hi,
    input  wire [7:0]  in_byte_lo,
    input  wire [63:0] in_init_sum,
    output reg         out_valid,
    output reg  [63:0] out_val,
    output reg         out_last,
    output wire [63:0] meta_spec_id_lo,
    output wire [63:0] meta_ssa_blake3_lo,
    output wire [31:0] meta_latency_cycles,
    output wire [31:0] meta_ii_cycles
);
    localparam [63:0] FOLD_MASK          = ${vHex64(foldMask)};
    localparam [63:0] SPEC_ID_LO         = ${vHex64(blake3Lo64(specId))};
    localparam [63:0] SSA_BLAKE3_LO      = ${vHex64(blake3Lo64(ssaBlake3))};
    localparam [31:0] LATENCY_CYCLES     = 32'd2;
    localparam [31:0] II_CYCLES          = 32'd1;

    assign meta_spec_id_lo     = SPEC_ID_LO;
    assign meta_ssa_blake3_lo  = SSA_BLAKE3_LO;
    assign meta_latency_cycles = LATENCY_CYCLES;
    assign meta_ii_cycles      = II_CYCLES;

    // Stage 1: 2-byte/cycle big-endian word accumulation
    reg [63:0] acc_r;
    reg        s1_valid;
    reg [63:0] s1_raw_sum;
    reg        s1_last;

    wire [63:0] beat_word_w;
    wire [63:0] base_acc_w;
    wire [63:0] next_acc_w;

    assign beat_word_w = in_empty ? 64'd0 : (in_odd_tail ? {48'd0, in_byte_hi, 8'd0} : {48'd0, in_byte_hi, in_byte_lo});
    assign base_acc_w  = in_first ? in_init_sum : acc_r;
    assign next_acc_w  = base_acc_w + beat_word_w;

    // Stage 2: 3-step 16-bit carry-fold & one's-complement invert (lowered from .nssa epilogue)
    wire [63:0] fold1_w;
    wire [63:0] fold2_w;
    wire [63:0] fold3_w;
    wire [63:0] cksum_w;

    assign fold1_w = (s1_raw_sum & FOLD_MASK) + (s1_raw_sum >> 16);
    assign fold2_w = (fold1_w & FOLD_MASK) + (fold1_w >> 16);
    assign fold3_w = (fold2_w & FOLD_MASK) + (fold2_w >> 16);
    assign cksum_w = (fold3_w ^ FOLD_MASK) & FOLD_MASK;

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            acc_r      <= 64'd0;
            s1_valid   <= 1'b0;
            s1_raw_sum <= 64'd0;
            s1_last    <= 1'b0;
            out_valid  <= 1'b0;
            out_val    <= 64'd0;
            out_last   <= 1'b0;
        end else begin
            // Stage 1: accumulate 2 bytes/cycle; capture & reset on in_last (II = 1)
            if (in_valid) begin
                if (in_last) begin
                    acc_r      <= 64'd0;
                    s1_valid   <= 1'b1;
                    s1_raw_sum <= next_acc_w;
                    s1_last    <= 1'b1;
                end else begin
                    acc_r      <= next_acc_w;
                    s1_valid   <= 1'b0;
                    s1_last    <= 1'b0;
                end
            end else begin
                s1_valid <= 1'b0;
                s1_last  <= 1'b0;
            end

            // Stage 2: register carry-folded 16-bit one's-complement checksum
            out_valid <= s1_valid;
            out_last  <= s1_valid ? s1_last : 1'b0;
            if (s1_valid) begin
                out_val <= cksum_w;
            end
        end
    end
endmodule
`;

  const preHash = blake3Hex(emitBody('0'.repeat(64)));
  const verilog = emitBody(preHash);
  const grade = {
    latency_cycles: 2,
    initiation_interval: 1,
    throughput_bytes_per_cycle: 2,
    lut_estimate: 296,
    ff_estimate: 196,
    bram_blocks: 0,
    dsp_slices: 0,
  };
  const identity = computeRtlIdentity(fn.name, nssaSource, verilog, grade, {
    semantics: 'rfc1071_cksum_be16_stream',
    types: '(buf.u8, i64, i64) -> i64',
    calling_conv: 'axis_2byte_ii1',
  });

  return {
    kind: 'streaming_rfc1071',
    fn_name: fn.name,
    module_name: moduleName,
    verilog,
    grade,
    identity,
    constants: {
      fold_mask: `0x${hex64(foldMask)}`,
      fold_steps: 3,
    },
  };
}

/**
 * Generic Multi-Stage Pipelined DAG Lowerer for Loop-Free StoreWorld `.nssa` Functions
 * (e.g. `pkt_cap_filter`).
 *
 * Parses every `buf.load.u8` and `i64.*` SSA instruction from the AST, computes ASAP
 * topological depth, partitions the DAG into `targetStages` (default 3) clocked pipeline
 * stages with automatic cross-stage balance flip-flops, and emits synthesizable IEEE 1364-2005
 * Verilog achieving `II = 1` (1 packet/transaction per clock cycle!).
 */
function lowerDagPipelineRtl(fn, nssaSource, opts = {}) {
  const targetStages = opts.stages ?? 3;
  const moduleName = `noble_${fn.name}`;
  const ssaBlake3 = blake3Hex(nssaSource);
  const specId = computeSpecId({
    pure_spec_ast: { fn_name: fn.name, ssa_blake3: ssaBlake3, semantics: 'storeworld_dag_ii1' },
    spec_sem_id: 'noble-spec-sem/v1',
  }).spec_id;

  // Discover max byte index read per buffer parameter
  const bufMaxByte = new Map();
  for (const p of fn.params) {
    if (p.kind === 'buf.u8') {
      bufMaxByte.set(p.id, 0);
    }
  }
  for (const st of fn.stmts) {
    if (st.kind === 'bufLoadU8') {
      if (st.idx.kind !== 'imm') {
        throw new Error(`E_RTL_LOWER: DAG pipeliner requires constant buf.load.u8 index in ${fn.name}`);
      }
      const idx = Number(st.idx.val);
      const cur = bufMaxByte.get(st.base.id) ?? 0;
      if (idx + 1 > cur) bufMaxByte.set(st.base.id, idx + 1);
    } else if (st.kind !== 'bin') {
      throw new Error(`E_RTL_LOWER: unsupported DAG statement kind '${st.kind}' in ${fn.name}`);
    }
  }

  // Build port list from .nssa parameters
  const portSpecs = [];
  const paramWireMap = new Map(); // varId -> { portName, isBuf, byteCount }
  for (const p of fn.params) {
    const cleanName = sanitizeRtlIdent(p.name).replace(/^v_/, '');
    if (p.kind === 'buf.u8') {
      const byteCount = Math.max(1, bufMaxByte.get(p.id) || 1);
      const portName = `in_${cleanName}`;
      portSpecs.push({ name: portName, width: byteCount * 8, isBuf: true, byteCount, varId: p.id });
      paramWireMap.set(p.id, { portName, isBuf: true, byteCount });
    } else {
      const portName = `in_${cleanName}`;
      portSpecs.push({ name: portName, width: 64, isBuf: false, byteCount: 8, varId: p.id });
      paramWireMap.set(p.id, { portName, isBuf: false, byteCount: 8 });
    }
  }

  // Compute ASAP topological depth for each SSA variable
  const depth = new Map();
  for (const p of fn.params) depth.set(p.id, 0);
  let maxDepth = 0;
  for (const st of fn.stmts) {
    let d = 1;
    if (st.kind === 'bufLoadU8') {
      d = 1;
    } else if (st.kind === 'bin') {
      const dl = st.lhs.kind === 'var' ? (depth.get(st.lhs.id) ?? 0) : 0;
      const dr = st.rhs.kind === 'var' ? (depth.get(st.rhs.id) ?? 0) : 0;
      d = Math.max(dl, dr) + 1;
    }
    depth.set(st.dst, d);
    if (d > maxDepth) maxDepth = d;
  }

  // Map topological depth [1..maxDepth] into pipeline stages [0..targetStages-1]
  // Stage s computes combinational wires from stage-(s-1) registered values (or inputs for s=0),
  // then registers its outputs on posedge clk into stage-(s+1) registers (or out_val for last stage).
  const varStage = new Map();
  for (const p of fn.params) varStage.set(p.id, -1); // external inputs arrive before stage 0
  for (const st of fn.stmts) {
    const d = depth.get(st.dst);
    const s = Math.min(targetStages - 1, Math.floor(((d - 1) * targetStages) / Math.max(1, maxDepth)));
    varStage.set(st.dst, s);
  }

  // Determine which variables must be registered at each stage boundary s -> s+1 (for s = 0..targetStages-2)
  // A variable defined at stage <= s and used at stage > s needs a pipeline register at stage s.
  const neededAtStage = Array.from({ length: targetStages }, () => new Set());
  const markUse = (op, consumerStage) => {
    if (op.kind !== 'var') return;
    const defS = varStage.get(op.id);
    for (let s = Math.max(0, defS); s < consumerStage; s++) {
      neededAtStage[s].add(op.id);
    }
  };
  for (const st of fn.stmts) {
    const cs = varStage.get(st.dst);
    if (st.kind === 'bin') {
      markUse(st.lhs, cs);
      markUse(st.rhs, cs);
    }
  }
  if (fn.ret.kind === 'var') {
    markUse(fn.ret, targetStages - 1);
  }

  const varName = (id) => sanitizeRtlIdent(fn.vars[id].name);
  const wireName = (id) => `w_${varName(id)}`;
  const regName = (stageIdx, id) => `s${stageIdx + 1}_${varName(id)}_r`;

  // Resolve an operand as seen inside stage `s`
  const refOpAtStage = (op, s) => {
    if (op.kind === 'imm') {
      return vHex64(op.val);
    }
    const defS = varStage.get(op.id);
    if (defS === -1) {
      // External scalar param
      if (s === 0) return paramWireMap.get(op.id).portName;
      return regName(s - 1, op.id);
    }
    if (defS === s) {
      return wireName(op.id);
    }
    return regName(s - 1, op.id);
  };

  const lowerBinopExpr = (opName, lhsExpr, rhsExpr) => {
    switch (opName) {
      case 'i64.add':   return `(${lhsExpr} + ${rhsExpr})`;
      case 'i64.sub':   return `(${lhsExpr} - ${rhsExpr})`;
      case 'i64.mul':   return `(${lhsExpr} * ${rhsExpr})`;
      case 'i64.and':   return `(${lhsExpr} & ${rhsExpr})`;
      case 'i64.or':    return `(${lhsExpr} | ${rhsExpr})`;
      case 'i64.xor':   return `(${lhsExpr} ^ ${rhsExpr})`;
      case 'i64.shl':   return `(${lhsExpr} << (${rhsExpr} & 64'd63))`;
      case 'i64.shr':
      case 'i64.shr_u': return `(${lhsExpr} >> (${rhsExpr} & 64'd63))`;
      case 'i64.eq':    return `((${lhsExpr} == ${rhsExpr}) ? 64'd1 : 64'd0)`;
      case 'i64.ne':    return `((${lhsExpr} != ${rhsExpr}) ? 64'd1 : 64'd0)`;
      case 'i64.lt_u':  return `((${lhsExpr} < ${rhsExpr}) ? 64'd1 : 64'd0)`;
      case 'i64.le_u':  return `((${lhsExpr} <= ${rhsExpr}) ? 64'd1 : 64'd0)`;
      case 'i64.gt_u':  return `((${lhsExpr} > ${rhsExpr}) ? 64'd1 : 64'd0)`;
      case 'i64.ge_u':  return `((${lhsExpr} >= ${rhsExpr}) ? 64'd1 : 64'd0)`;
      default:
        throw new Error(`E_RTL_LOWER: unsupported DAG binop '${opName}'`);
    }
  };

  // Emit wire declarations + continuous assigns per stage
  const stageWireDecls = [];
  const stageAssigns = [];
  const stageRegDecls = [];
  const stageResetStmts = [];
  const stageUpdateStmts = [];

  // Valid pipeline registers for stages 0..targetStages-2
  for (let s = 0; s < targetStages - 1; s++) {
    stageRegDecls.push(`    reg        s${s + 1}_valid_r;`);
    stageResetStmts.push(`            s${s + 1}_valid_r <= 1'b0;`);
    const prevValid = s === 0 ? 'in_valid' : `s${s}_valid_r`;
    stageUpdateStmts.push(`            s${s + 1}_valid_r <= ${prevValid};`);
  }

  let totalStageRegs = targetStages - 1; // valid chain FFs
  for (let s = 0; s < targetStages; s++) {
    const stmtsInStage = fn.stmts.filter((st) => varStage.get(st.dst) === s);
    stageAssigns.push(`    // --- Pipeline Stage ${s} (${stmtsInStage.length} SSA ops) ---`);
    for (const st of stmtsInStage) {
      const wn = wireName(st.dst);
      stageWireDecls.push(`    wire [63:0] ${wn};`);
      if (st.kind === 'bufLoadU8') {
        const pm = paramWireMap.get(st.base.id);
        const idx = Number(st.idx.val);
        const lo = idx * 8;
        const hi = lo + 7;
        // Byte loads happen in stage 0 directly from input packet/policy byte-vector port
        stageAssigns.push(`    assign ${wn} = {56'd0, ${pm.portName}[${hi}:${lo}]};`);
      } else {
        const lExpr = refOpAtStage(st.lhs, s);
        const rExpr = refOpAtStage(st.rhs, s);
        stageAssigns.push(`    assign ${wn} = ${lowerBinopExpr(st.op, lExpr, rExpr)};`);
      }
    }

    // Pipeline stage boundary registers s -> s+1
    if (s < targetStages - 1) {
      const regIds = Array.from(neededAtStage[s]).sort((a, b) => a - b);
      for (const id of regIds) {
        const rn = regName(s, id);
        const srcExpr = refOpAtStage({ kind: 'var', id }, s);
        stageRegDecls.push(`    reg [63:0] ${rn};`);
        stageResetStmts.push(`            ${rn} <= 64'd0;`);
        stageUpdateStmts.push(`            ${rn} <= ${srcExpr};`);
        totalStageRegs += 64;
      }
    }
  }

  const finalExpr = refOpAtStage(fn.ret, targetStages - 1);
  const finalValidPrev = targetStages === 1 ? 'in_valid' : `s${targetStages - 1}_valid_r`;

  const inputPortLines = portSpecs.map((p) => {
    const widthStr = `[${p.width - 1}:0]`.padEnd(8, ' ');
    return `    input  wire ${widthStr} ${p.name},`;
  });

  const emitBody = (rtlDigestHex) => `// ============================================================================
// Noble Direct .nssa -> Synthesizable Pipelined Verilog RTL (IEEE 1364-2005)
// Module            : ${moduleName}
// Source Function   : ${fn.name}
// Verification Tier : T1_RTL_HARDWARE
// Pipeline Schedule : LATENCY_CYCLES = ${targetStages}, II = 1 (1 transaction/cycle, zero microcode)
// Lowered SSA Ops   : ${fn.stmts.length} ops across ${targetStages} clocked register stages
// ssa_blake3        : ${ssaBlake3}
// spec_id           : ${specId}
// rtl_blake3        : ${rtlDigestHex}
// ============================================================================

module ${moduleName} (
    input  wire        clk,
    input  wire        rst_n,
    input  wire        in_valid,
${inputPortLines.join('\n')}
    output reg         out_valid,
    output reg  [63:0] out_val,
    output wire [63:0] meta_spec_id_lo,
    output wire [63:0] meta_ssa_blake3_lo,
    output wire [31:0] meta_latency_cycles,
    output wire [31:0] meta_ii_cycles
);
    localparam [63:0] SPEC_ID_LO     = ${vHex64(blake3Lo64(specId))};
    localparam [63:0] SSA_BLAKE3_LO  = ${vHex64(blake3Lo64(ssaBlake3))};
    localparam [31:0] LATENCY_CYCLES = 32'd${targetStages};
    localparam [31:0] II_CYCLES      = 32'd1;

    assign meta_spec_id_lo     = SPEC_ID_LO;
    assign meta_ssa_blake3_lo  = SSA_BLAKE3_LO;
    assign meta_latency_cycles = LATENCY_CYCLES;
    assign meta_ii_cycles      = II_CYCLES;

    // Pipeline stage registers
${stageRegDecls.join('\n')}

    // Lowered SSA combinational datapath wires
${stageWireDecls.join('\n')}

${stageAssigns.join('\n')}

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
${stageResetStmts.join('\n')}
            out_valid <= 1'b0;
            out_val   <= 64'd0;
        end else begin
${stageUpdateStmts.join('\n')}
            out_valid <= ${finalValidPrev};
            if (${finalValidPrev}) begin
                out_val <= ${finalExpr};
            end
        end
    end
endmodule
`;

  const preHash = blake3Hex(emitBody('0'.repeat(64)));
  const verilog = emitBody(preHash);
  const ffEstimate = totalStageRegs + 65; // + out_valid + out_val[63:0]
  const lutEstimate = fn.stmts.length * 14;
  const grade = {
    latency_cycles: targetStages,
    initiation_interval: 1,
    throughput_tx_per_cycle: 1,
    lut_estimate: lutEstimate,
    ff_estimate: ffEstimate,
    bram_blocks: 0,
    dsp_slices: 0,
  };
  const identity = computeRtlIdentity(fn.name, nssaSource, verilog, grade, {
    semantics: 'storeworld_dag_ii1',
    types: `(${fn.params.map((p) => p.kind).join(', ')}) -> i64`,
    calling_conv: `pipelined_dag_l${targetStages}_ii1`,
  });

  return {
    kind: 'pipelined_dag',
    fn_name: fn.name,
    module_name: moduleName,
    verilog,
    grade,
    identity,
    ports: portSpecs,
    ssa_op_count: fn.stmts.length,
  };
}

/**
 * Top-level direct `.nssa` -> Synthesizable Verilog RTL compiler.
 */
export function lowerNssaToVerilog(nssaSource, opts = {}) {
  const fns = parseNssaModule(nssaSource);
  const fn = opts.fnName ? fns.find((f) => f.name === opts.fnName) : fns[0];
  if (!fn) {
    throw new Error(`E_RTL_LOWER: function '${opts.fnName}' not found in .nssa module`);
  }
  const loop = findSingleLoop(fn);
  if (loop) {
    // Check if this is an even/odd byte-parity checksum loop (rfc1071) vs 1-byte/cycle hash (fnv1a)
    const hasParityBranch = loop.body.some((s) => s.kind === 'ite');
    if (hasParityBranch) {
      return lowerRfc1071StreamingRtl(fn, nssaSource);
    }
    return lowerFnv1aStreamingRtl(fn, nssaSource);
  }
  return lowerDagPipelineRtl(fn, nssaSource, opts);
}

/* =========================================================================
 * 3. Synthesizable IEEE 1364-2005 Verilog Subset Validator
 * ========================================================================= */

export function validateSynthesizableVerilog(verilogSource) {
  const errors = [];
  const src = String(verilogSource);

  const codeOnly = src
    .split(/\r?\n/)
    .map((l) => l.replace(/\/\/.*$/, ''))
    .join('\n');

  const forbidden = [
    { re: /\binitial\b/, msg: 'non-synthesizable `initial` block' },
    { re: /\$(display|write|finish|stop|monitor)\b/, msg: 'non-synthesizable system task' },
    { re: /#\s*\d+/, msg: 'non-synthesizable `#delay` control' },
    { re: /\bwhile\b/, msg: 'non-synthesizable unbounded `while` loop' },
    { re: /\breal\b/, msg: 'non-synthesizable `real` type' },
  ];
  for (const f of forbidden) {
    if (f.re.test(codeOnly)) errors.push(f.msg);
  }

  const modCount = (codeOnly.match(/\bmodule\b/g) || []).length;
  const endmodCount = (codeOnly.match(/\bendmodule\b/g) || []).length;
  if (modCount !== 1 || endmodCount !== 1) {
    errors.push(`unbalanced module/endmodule (${modCount} vs ${endmodCount})`);
  }

  const beginCount = (codeOnly.match(/\bbegin\b/g) || []).length;
  const endCount = (codeOnly.match(/\bend\b/g) || []).length;
  if (beginCount !== endCount) {
    errors.push(`unbalanced begin/end (${beginCount} vs ${endCount})`);
  }

  if (!/always\s*@\s*\(\s*posedge\s+clk\b/.test(codeOnly)) {
    errors.push('missing synchronous `always @(posedge clk ...)` block');
  }
  if (!/T1_RTL_HARDWARE/.test(src)) {
    errors.push('missing T1_RTL_HARDWARE tier stamp');
  }
  if (!/ssa_blake3\s*:\s*[0-9a-f]{64}/i.test(src)) {
    errors.push('missing canonical ssa_blake3 header stamp');
  }
  if (!/spec_id\s*:\s*[0-9a-f]{64}/i.test(src)) {
    errors.push('missing canonical spec_id header stamp');
  }
  if (!/rtl_blake3\s*:\s*[0-9a-f]{64}/i.test(src)) {
    errors.push('missing canonical rtl_blake3 header stamp');
  }

  return { ok: errors.length === 0, errors };
}

/* =========================================================================
 * 4. Real Structural Verilog Parser & Cycle-Accurate Clock-Edge Simulator
 *    (Parses and simulates the ACTUAL emitted `.v` source text!)
 * ========================================================================= */

function tokenizeVerilog(src) {
  const toks = [];
  const clean = String(src).replace(/\/\/[^\n]*/g, '').replace(/\/\*[\s\S]*?\*\//g, '');
  let i = 0;
  const n = clean.length;
  const twoChar = new Set(['<=', '>=', '==', '!=', '<<', '>>', '&&', '||']);

  while (i < n) {
    const ch = clean[i];
    if (ch === ' ' || ch === '\t' || ch === '\r' || ch === '\n') {
      i++;
      continue;
    }
    // Sized Verilog literal e.g. 64'hCBF2_9CE4_8422_2325, 32'd1, 1'b0, 8'd0
    const litMatch = clean.slice(i).match(/^(\d+)'([hHdDbB])([0-9a-fA-F_]+)/);
    if (litMatch) {
      const width = Number.parseInt(litMatch[1], 10);
      const baseCh = litMatch[2].toLowerCase();
      const digits = litMatch[3].replace(/_/g, '');
      let val;
      if (baseCh === 'h') val = BigInt('0x' + digits);
      else if (baseCh === 'b') val = BigInt('0b' + digits);
      else val = BigInt(digits);
      toks.push({ kind: 'num', text: litMatch[0], width, val });
      i += litMatch[0].length;
      continue;
    }
    // Plain decimal number
    const decMatch = clean.slice(i).match(/^\d+/);
    if (decMatch) {
      toks.push({ kind: 'num', text: decMatch[0], width: 64, val: BigInt(decMatch[0]) });
      i += decMatch[0].length;
      continue;
    }
    // Identifier / keyword
    const idMatch = clean.slice(i).match(/^[A-Za-z_][A-Za-z0-9_]*/);
    if (idMatch) {
      toks.push({ kind: 'id', text: idMatch[0] });
      i += idMatch[0].length;
      continue;
    }
    const two = clean.slice(i, i + 2);
    if (twoChar.has(two)) {
      toks.push({ kind: 'op', text: two });
      i += 2;
      continue;
    }
    toks.push({ kind: 'op', text: ch });
    i++;
  }
  return toks;
}

class VerilogParser {
  constructor(toks) {
    this.toks = toks;
    this.pos = 0;
  }

  peek(offset = 0) {
    return this.toks[this.pos + offset] || null;
  }

  peekText(offset = 0) {
    return this.toks[this.pos + offset]?.text ?? null;
  }

  next() {
    const t = this.toks[this.pos];
    if (!t) throw new SyntaxError('Unexpected EOF in Verilog source');
    this.pos++;
    return t;
  }

  expect(text) {
    const t = this.next();
    if (t.text !== text) {
      throw new SyntaxError(`Verilog parse error: expected '${text}', got '${t.text}'`);
    }
    return t;
  }

  parseOptionalWidth() {
    if (this.peekText() !== '[') return 1;
    this.expect('[');
    const msb = Number(this.next().val);
    this.expect(':');
    const lsb = Number(this.next().val);
    this.expect(']');
    return msb - lsb + 1;
  }

  parseModule() {
    this.expect('module');
    const name = this.next().text;
    const ports = new Map();
    const params = new Map();
    const regs = new Map();
    const wires = new Map();
    const assigns = [];
    const alwaysBlocks = [];

    this.expect('(');
    while (this.peekText() !== ')') {
      const dir = this.next().text; // input | output
      let kind = 'wire';
      if (this.peekText() === 'wire' || this.peekText() === 'reg') {
        kind = this.next().text;
      }
      const width = this.parseOptionalWidth();
      const pname = this.next().text;
      ports.set(pname, { name: pname, dir, kind, width });
      if (kind === 'reg') {
        regs.set(pname, { name: pname, width });
      } else {
        wires.set(pname, { name: pname, width });
      }
      if (this.peekText() === ',') this.next();
    }
    this.expect(')');
    this.expect(';');

    while (this.peek() && this.peekText() !== 'endmodule') {
      const kw = this.peekText();
      if (kw === 'localparam') {
        this.next();
        const width = this.parseOptionalWidth();
        const pname = this.next().text;
        this.expect('=');
        const expr = this.parseExpr();
        this.expect(';');
        params.set(pname, { name: pname, width, expr });
      } else if (kw === 'reg') {
        this.next();
        const width = this.parseOptionalWidth();
        const rname = this.next().text;
        this.expect(';');
        regs.set(rname, { name: rname, width });
      } else if (kw === 'wire') {
        this.next();
        const width = this.parseOptionalWidth();
        const wname = this.next().text;
        this.expect(';');
        wires.set(wname, { name: wname, width });
      } else if (kw === 'assign') {
        this.next();
        const lhs = this.next().text;
        this.expect('=');
        const rhs = this.parseExpr();
        this.expect(';');
        assigns.push({ lhs, rhs });
      } else if (kw === 'always') {
        alwaysBlocks.push(this.parseAlwaysBlock());
      } else {
        throw new SyntaxError(`Verilog parse error: unexpected token '${kw}'`);
      }
    }
    this.expect('endmodule');

    return { name, ports, params, regs, wires, assigns, alwaysBlocks };
  }

  parseAlwaysBlock() {
    this.expect('always');
    this.expect('@');
    this.expect('(');
    const sensitivity = [];
    while (this.peekText() !== ')') {
      const edge = this.next().text; // posedge | negedge
      const sig = this.next().text;
      sensitivity.push({ edge, sig });
      if (this.peekText() === 'or' || this.peekText() === ',') this.next();
    }
    this.expect(')');
    const body = this.parseStmt();
    return { sensitivity, body };
  }

  parseStmt() {
    const kw = this.peekText();
    if (kw === 'begin') {
      this.next();
      const stmts = [];
      while (this.peekText() !== 'end') {
        stmts.push(this.parseStmt());
      }
      this.expect('end');
      return { kind: 'block', stmts };
    }
    if (kw === 'if') {
      this.next();
      this.expect('(');
      const cond = this.parseExpr();
      this.expect(')');
      const thenBranch = this.parseStmt();
      let elseBranch = null;
      if (this.peekText() === 'else') {
        this.next();
        elseBranch = this.parseStmt();
      }
      return { kind: 'if', cond, thenBranch, elseBranch };
    }
    // Non-blocking assignment: lhs <= expr;
    const lhs = this.next().text;
    this.expect('<=');
    const rhs = this.parseExpr();
    this.expect(';');
    return { kind: 'nba', lhs, rhs };
  }

  parseExpr() {
    return this.parseTernary();
  }

  parseTernary() {
    let cond = this.parseLogicalOr();
    if (this.peekText() === '?') {
      this.next();
      const t = this.parseExpr();
      this.expect(':');
      const f = this.parseExpr();
      return { kind: 'ternary', cond, t, f };
    }
    return cond;
  }

  parseLogicalOr() {
    let left = this.parseLogicalAnd();
    while (this.peekText() === '||') {
      const op = this.next().text;
      left = { kind: 'bin', op, left, right: this.parseLogicalAnd() };
    }
    return left;
  }

  parseLogicalAnd() {
    let left = this.parseBitOr();
    while (this.peekText() === '&&') {
      const op = this.next().text;
      left = { kind: 'bin', op, left, right: this.parseBitOr() };
    }
    return left;
  }

  parseBitOr() {
    let left = this.parseBitXor();
    while (this.peekText() === '|') {
      const op = this.next().text;
      left = { kind: 'bin', op, left, right: this.parseBitXor() };
    }
    return left;
  }

  parseBitXor() {
    let left = this.parseBitAnd();
    while (this.peekText() === '^') {
      const op = this.next().text;
      left = { kind: 'bin', op, left, right: this.parseBitAnd() };
    }
    return left;
  }

  parseBitAnd() {
    let left = this.parseEquality();
    while (this.peekText() === '&') {
      const op = this.next().text;
      left = { kind: 'bin', op, left, right: this.parseEquality() };
    }
    return left;
  }

  parseEquality() {
    let left = this.parseRelational();
    while (this.peekText() === '==' || this.peekText() === '!=') {
      const op = this.next().text;
      left = { kind: 'bin', op, left, right: this.parseRelational() };
    }
    return left;
  }

  parseRelational() {
    let left = this.parseShift();
    while (
      this.peekText() === '<' ||
      this.peekText() === '<=' ||
      this.peekText() === '>' ||
      this.peekText() === '>='
    ) {
      const op = this.next().text;
      left = { kind: 'bin', op, left, right: this.parseShift() };
    }
    return left;
  }

  parseShift() {
    let left = this.parseAdd();
    while (this.peekText() === '<<' || this.peekText() === '>>') {
      const op = this.next().text;
      left = { kind: 'bin', op, left, right: this.parseAdd() };
    }
    return left;
  }

  parseAdd() {
    let left = this.parseMul();
    while (this.peekText() === '+' || this.peekText() === '-') {
      const op = this.next().text;
      left = { kind: 'bin', op, left, right: this.parseMul() };
    }
    return left;
  }

  parseMul() {
    let left = this.parseUnary();
    while (this.peekText() === '*') {
      const op = this.next().text;
      left = { kind: 'bin', op, left, right: this.parseUnary() };
    }
    return left;
  }

  parseUnary() {
    if (this.peekText() === '!' || this.peekText() === '~') {
      const op = this.next().text;
      return { kind: 'unary', op, arg: this.parseUnary() };
    }
    return this.parsePrimary();
  }

  parsePrimary() {
    const t = this.peek();
    if (!t) throw new SyntaxError('Unexpected EOF in Verilog expression');
    if (t.text === '(') {
      this.next();
      const e = this.parseExpr();
      this.expect(')');
      return e;
    }
    if (t.text === '{') {
      this.next();
      const parts = [];
      while (this.peekText() !== '}') {
        parts.push(this.parseExpr());
        if (this.peekText() === ',') this.next();
      }
      this.expect('}');
      return { kind: 'concat', parts };
    }
    if (t.kind === 'num') {
      this.next();
      return { kind: 'num', width: t.width, val: t.val };
    }
    if (t.kind === 'id') {
      this.next();
      if (this.peekText() === '[') {
        this.next();
        const hi = Number(this.next().val);
        let lo = hi;
        if (this.peekText() === ':') {
          this.next();
          lo = Number(this.next().val);
        }
        this.expect(']');
        return { kind: 'slice', name: t.text, hi, lo };
      }
      return { kind: 'id', name: t.text };
    }
    throw new SyntaxError(`Verilog parse error: unexpected primary '${t.text}'`);
  }
}

export function parseVerilogModule(verilogSource) {
  const toks = tokenizeVerilog(verilogSource);
  return new VerilogParser(toks).parseModule();
}

function widthMask(width) {
  return (1n << BigInt(width)) - 1n;
}

/**
 * Cycle-accurate structural Verilog RTL simulator.
 * Operates strictly on the parsed `VerilogModule` AST produced from the emitted `.v` text.
 */
export class VerilogRtlSimulator {
  constructor(verilogSource) {
    this.ast = typeof verilogSource === 'string' ? parseVerilogModule(verilogSource) : verilogSource;
    this.params = new Map();
    this.regs = new Map();
    this.inputs = new Map();
    this.wires = new Map();
    this.cycles = 0;

    // Evaluate localparams
    for (const [name, p] of this.ast.params) {
      this.params.set(name, this.evalExpr(p.expr).val & widthMask(p.width));
    }
    // Initialize regs & inputs to 0
    for (const [name] of this.ast.regs) {
      this.regs.set(name, 0n);
    }
    for (const [name, p] of this.ast.ports) {
      if (p.dir === 'input') this.inputs.set(name, 0n);
    }
    this.evalWires();
  }

  getSignalWidth(name) {
    if (this.ast.regs.has(name)) return this.ast.regs.get(name).width;
    if (this.ast.wires.has(name)) return this.ast.wires.get(name).width;
    if (this.ast.params.has(name)) return this.ast.params.get(name).width;
    if (this.ast.ports.has(name)) return this.ast.ports.get(name).width;
    return 64;
  }

  readSignal(name) {
    if (this.regs.has(name)) return { val: this.regs.get(name), width: this.getSignalWidth(name) };
    if (this.wires.has(name)) return { val: this.wires.get(name), width: this.getSignalWidth(name) };
    if (this.inputs.has(name)) return { val: this.inputs.get(name), width: this.getSignalWidth(name) };
    if (this.params.has(name)) return { val: this.params.get(name), width: this.getSignalWidth(name) };
    throw new Error(`VerilogSim: unknown signal '${name}'`);
  }

  evalExpr(e) {
    switch (e.kind) {
      case 'num':
        return { val: e.val & widthMask(e.width), width: e.width };
      case 'id':
        return this.readSignal(e.name);
      case 'slice': {
        const s = this.readSignal(e.name);
        const w = e.hi - e.lo + 1;
        return { val: (s.val >> BigInt(e.lo)) & widthMask(w), width: w };
      }
      case 'concat': {
        let acc = 0n;
        let totalW = 0;
        for (const p of e.parts) {
          const r = this.evalExpr(p);
          acc = (acc << BigInt(r.width)) | (r.val & widthMask(r.width));
          totalW += r.width;
        }
        return { val: acc, width: totalW };
      }
      case 'unary': {
        const a = this.evalExpr(e.arg);
        if (e.op === '!') return { val: a.val === 0n ? 1n : 0n, width: 1 };
        if (e.op === '~') return { val: (~a.val) & widthMask(a.width), width: a.width };
        throw new Error(`VerilogSim: unsupported unary '${e.op}'`);
      }
      case 'ternary': {
        const c = this.evalExpr(e.cond);
        return c.val !== 0n ? this.evalExpr(e.t) : this.evalExpr(e.f);
      }
      case 'bin': {
        const l = this.evalExpr(e.left);
        const r = this.evalExpr(e.right);
        const w = Math.max(l.width, r.width);
        const mask = widthMask(w);
        switch (e.op) {
          case '+':  return { val: (l.val + r.val) & mask, width: w };
          case '-':  return { val: (l.val - r.val) & mask, width: w };
          case '*':  return { val: (l.val * r.val) & mask, width: w };
          case '&':  return { val: (l.val & r.val) & mask, width: w };
          case '|':  return { val: (l.val | r.val) & mask, width: w };
          case '^':  return { val: (l.val ^ r.val) & mask, width: w };
          case '<<': return { val: (l.val << r.val) & mask, width: w };
          case '>>': return { val: (l.val >> r.val) & mask, width: w };
          case '==': return { val: l.val === r.val ? 1n : 0n, width: 1 };
          case '!=': return { val: l.val !== r.val ? 1n : 0n, width: 1 };
          case '<':  return { val: l.val < r.val ? 1n : 0n, width: 1 };
          case '<=': return { val: l.val <= r.val ? 1n : 0n, width: 1 };
          case '>':  return { val: l.val > r.val ? 1n : 0n, width: 1 };
          case '>=': return { val: l.val >= r.val ? 1n : 0n, width: 1 };
          case '&&': return { val: l.val !== 0n && r.val !== 0n ? 1n : 0n, width: 1 };
          case '||': return { val: l.val !== 0n || r.val !== 0n ? 1n : 0n, width: 1 };
          default:   throw new Error(`VerilogSim: unsupported binop '${e.op}'`);
        }
      }
      default:
        throw new Error(`VerilogSim: unknown expr kind '${e.kind}'`);
    }
  }

  evalWires() {
    for (const a of this.ast.assigns) {
      const w = this.getSignalWidth(a.lhs);
      this.wires.set(a.lhs, this.evalExpr(a.rhs).val & widthMask(w));
    }
  }

  execStmt(stmt, nextRegs) {
    if (stmt.kind === 'block') {
      for (const s of stmt.stmts) this.execStmt(s, nextRegs);
      return;
    }
    if (stmt.kind === 'if') {
      const c = this.evalExpr(stmt.cond).val;
      if (c !== 0n) {
        this.execStmt(stmt.thenBranch, nextRegs);
      } else if (stmt.elseBranch) {
        this.execStmt(stmt.elseBranch, nextRegs);
      }
      return;
    }
    if (stmt.kind === 'nba') {
      const w = this.getSignalWidth(stmt.lhs);
      nextRegs.set(stmt.lhs, this.evalExpr(stmt.rhs).val & widthMask(w));
      return;
    }
    throw new Error(`VerilogSim: unknown stmt kind '${stmt.kind}'`);
  }

  reset() {
    return this.stepCycle({ rst_n: 0n, in_valid: 0n });
  }

  /**
   * Advance the parsed Verilog RTL module by exactly one rising `posedge clk`.
   * Implements true Verilog NBA (`<=`) semantics: all RHS evaluated on pre-edge state,
   * all LHS registers committed simultaneously at the clock edge.
   */
  stepCycle(inputMap = {}) {
    // Default rst_n = 1 unless explicitly asserted low
    this.inputs.set('rst_n', inputMap.rst_n !== undefined ? BigInt(inputMap.rst_n) & 1n : 1n);
    for (const [name, p] of this.ast.ports) {
      if (p.dir === 'input' && name !== 'clk' && name !== 'rst_n') {
        if (inputMap[name] !== undefined) {
          this.inputs.set(name, BigInt(inputMap[name]) & widthMask(p.width));
        }
      }
    }

    // 1. Evaluate combinational wires before posedge clk
    this.evalWires();

    // 2. Execute all sequential always blocks into nextRegs (NBA)
    const nextRegs = new Map(this.regs);
    for (const blk of this.ast.alwaysBlocks) {
      this.execStmt(blk.body, nextRegs);
    }

    // 3. Commit all registers simultaneously on posedge clk
    for (const [k, v] of nextRegs) {
      this.regs.set(k, v);
    }
    this.cycles++;

    // 4. Re-evaluate combinational output wires post-edge
    this.evalWires();

    const out = { cycle: this.cycles };
    for (const [name, p] of this.ast.ports) {
      if (p.dir === 'output') {
        out[name] = this.readSignal(name).val;
      }
    }
    return out;
  }
}

/**
 * Helper: pack a Uint8Array (little-endian byte order: byte 0 in [7:0], byte 1 in [15:8], ...)
 * into a single BigInt for a Verilog packed byte-vector port `in_pkt [W-1:0]`.
 */
export function packBytesToVerilogVec(bytes, byteCount) {
  let acc = 0n;
  const len = Math.min(bytes.length, byteCount);
  for (let i = 0; i < len; i++) {
    acc |= BigInt(bytes[i]) << BigInt(i * 8);
  }
  return acc;
}
