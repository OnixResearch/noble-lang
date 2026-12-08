#!/usr/bin/env bun
/**
 * Independent Spec-Author Front-Gate v1 for `os_gpu_compositor_exec` (`r5-gpu-compositor.v1`).
 *
 * Aligns 1-for-1 with the exact 64-bit unsigned wrapping semantics and 6 proved cases of
 * `NobleGpuConnectedE2E.lean`:
 *   1. `create_oob`       (`gpu_create_oob_exact`:       op=1 && !(slot < 8 && ValidGpuRect)            -> rc=-90, zero mutation)
 *   2. `create_denied`    (`gpu_create_denied_exact`:    op=1 && slot < 8 && ValidGpuRect && active!=0 && owner!=a1 -> rc=-30, zero mutation)
 *   3. `create_accept`    (`gpu_create_accept_exact`:    op=1 && slot < 8 && ValidGpuRect && (active==0 || owner==a1) -> rc=0, 16x16 hdr + surface_count + 64B slot)
 *   4. `composite_denied` (`gpu_composite_denied_exact`: op=2 && !(slot < 8 && active==1 && owner==arg) -> rc=-30, zero mutation)
 *   5. `composite_accept` (`gpu_composite_accept_exact`: op=2 && slot < 8 && active==1 && owner==arg    -> rc=sw*sh, surface rgba + frame_seq+1 + exact pixel rect fill)
 *   6. `invalid_op`       (`gpu_invalid_op_exact`:       op not in {1,2,3,4}                            -> rc=-2, zero mutation)
 *
 * Explicitly excludes out-of-scope ops (`submit_gpu_job`, `migrate_surface_snapshot`) so the
 * dossier matches the connected Lean theorem's exact scope.
 * Uses exact `BigInt` 64-bit unsigned modular arithmetic everywhere.
 *
 * Usage:
 *   bun tools/noble-spec-dossier/freeze-r5-gpu-dossier.mjs
 *   bun tools/noble-spec-dossier/freeze-r5-gpu-dossier.mjs --check-only
 */

import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {
  buildSpecDossier,
  canonicalJson,
  computeAbiId,
  computeContractId,
  computeSpecId,
  runDualSpecCheck,
  runMutationKillHarness,
} from './dossier.mjs';

const REPO_ROOT = path.resolve(import.meta.dir, '..', '..');
const DOSSIER_PATH = path.join(
  REPO_ROOT,
  'tools',
  'noble-spec-dossier',
  'dossiers',
  'r5-gpu-compositor.v1.json',
);
const CHECK_ONLY = process.argv.includes('--check-only');

const U64_MOD = 1n << 64n;
const U64_MASK = U64_MOD - 1n;
const U32_MASK = 0xffffffffn;
const u64Add = (a, b) => (BigInt(a) + BigInt(b)) & U64_MASK;
const u64Sub = (a, b) => (BigInt(a) - BigInt(b)) & U64_MASK;

// ============================================================================
// Pure Behavioral Spec AST (Layer 1 — Exact 6 Proved Cases, Candidate-Agnostic)
// ============================================================================

export const GPU_V1_BEHAVIORAL_SPEC_INPUT = {
  spec_sem_id: 'noble-gpu-compositor-behavioral-sem/v1',
  pure_spec_ast: {
    entry_symbol: 'os_gpu_compositor_exec',
    arithmetic_width_bits: 64,
    fb_dim: 16,
    max_surfaces: 8,
    surface_entry_bytes: 64,
    fb_tile_offset: 1088,
    fb_tile_bytes: 1024,
    proved_cases: [
      'create_oob',
      'create_denied',
      'create_accept',
      'composite_denied',
      'composite_accept',
      'invalid_op',
    ],
    out_of_scope_unproved_cases: ['submit_gpu_job', 'migrate_surface_snapshot'],
    cases: {
      create_oob: {
        precond: 'op == 1 && !(slot < 8 && valid_rect_16x16(x, y, w, h))',
        return_i64: -90,
        memory_effect: 'unchanged',
      },
      create_denied: {
        precond: 'op == 1 && slot < 8 && valid_rect_16x16(x, y, w, h) && s_active != 0 && s_owner != req_owner',
        return_i64: -30,
        memory_effect: 'unchanged',
      },
      create_accept: {
        precond: 'op == 1 && slot < 8 && valid_rect_16x16(x, y, w, h) && (s_active == 0 || s_owner == req_owner)',
        return_i64: 0,
        header_updates: { fb_width: 16, fb_height: 16, surface_count: 'u64_add(sc0, s_active == 0 ? 1 : 0)' },
        surface_slot_update: 'disp + 64 + 64 * slot <- (1, req_owner, x, y, w, h, rgba & 0xFFFFFFFF, z)',
      },
      composite_denied: {
        precond: 'op == 2 && !(slot < 8 && s_active == 1 && s_owner == caller_sip)',
        return_i64: -30,
        memory_effect: 'unchanged',
      },
      composite_accept: {
        precond: 'op == 2 && slot < 8 && s_active == 1 && s_owner == caller_sip',
        return_i64: 'u64_mul(sw_u8, sh_u8)',
        surface_rgba_update: 'new_rgba = a1 & 0xFFFFFFFF at disp + 64 + 64 * slot + 48',
        frame_seq_update: 'u64_add(frame_seq, 1) at disp + 40',
        fb_pixel_fill: 'for r in 0..sh_u8, c in 0..sw_u8: u32 at disp + 1088 + ((((sy+r)<<4)+(sx+c))<<2) & 0x3FC <- new_rgba',
      },
      invalid_op: {
        precond: 'op != 1 && op != 2 && op != 3 && op != 4',
        return_i64: -2,
        memory_effect: 'unchanged',
      },
    },
  },
};

// Layer 2 — Portable Contract (ZERO target ISA, ZERO stack bytes, ZERO candidate SSA hash!)
export const GPU_V1_PORTABLE_CONTRACT_INPUT = {
  types: {
    entry_symbol: 'os_gpu_compositor_exec',
    params: [
      { index: 0, name: 'disp', kind: 'buf.u8', min_bytes: 4096, access: 'writable_ram' },
      { index: 1, name: 'io', kind: 'buf.u8', min_bytes: 64, access: 'writable_ram' },
      { index: 2, name: 'op', kind: 'i64' },
      { index: 3, name: 'arg', kind: 'i64' },
    ],
    ret: 'i64',
  },
  ownership: {
    disjoint_buffers: [['disp', 'io']],
    frame_preserved_outside: ['disp[0..4096)', 'io[0..64)'],
    memory_effect: 'ram_only',
  },
  capabilities: ['gpu.compositor.disp_state', 'gpu.compositor.io_mailbox'],
  sparse_grades: {
    termination: 'total_bounded_step',
    mmio_direct: 'forbidden',
  },
  oom_success_region: 'no_dynamic_allocation',
};

// Layer 3 — Target ABI & Stack Ceiling (strictly target-bound; candidate proves <= 872 B)
export const GPU_V1_X86_64_SYSV_PVH_ABI_INPUT = {
  target: 'x86_64-sysv-pvh',
  calling_conv: 'sysv_amd64_storeworld_4arg',
  max_stack_bytes: 872,
  allowed_clobbers: ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11', 'rflags'],
};

// ============================================================================
// Independent Dual Specifications over the Exact 6 Proved Cases
// ============================================================================

function parseU64(s) {
  return BigInt(s) & U64_MASK;
}

/** Spec A: Bit-vector procedural transition matching bitwise OR rect test and pixel offsets. */
function gpuV1SpecA(inp) {
  const op = parseU64(inp.op);
  const arg = parseU64(inp.arg);
  const slot = parseU64(inp.a0);
  const a1 = parseU64(inp.a1);
  const a2 = parseU64(inp.a2);
  const a3 = parseU64(inp.a3);
  const a4 = parseU64(inp.a4);
  const a5 = parseU64(inp.a5);
  const a6 = parseU64(inp.a6);
  const a7 = parseU64(inp.a7);

  const fbW = parseU64(inp.fb_width);
  const fbH = parseU64(inp.fb_height);
  const sc0 = parseU64(inp.surface_count);
  const fseq0 = parseU64(inp.frame_seq);
  const sAct = parseU64(inp.s_active);
  const sOwn = parseU64(inp.s_owner);
  const sx = parseU64(inp.s_x);
  const sy = parseU64(inp.s_y);
  const sw = parseU64(inp.s_w) & 0xffn;
  const sh = parseU64(inp.s_h) & 0xffn;
  const sRgba = parseU64(inp.s_rgba);
  const sZ = parseU64(inp.s_z);

  const unchanged = {
    fb_width: fbW.toString(),
    fb_height: fbH.toString(),
    surface_count: sc0.toString(),
    frame_seq: fseq0.toString(),
    surface: {
      active: sAct.toString(),
      owner: sOwn.toString(),
      x: sx.toString(),
      y: sy.toString(),
      w: parseU64(inp.s_w).toString(),
      h: parseU64(inp.s_h).toString(),
      rgba: sRgba.toString(),
      z: sZ.toString(),
    },
    fb_writes: [],
  };

  if (op === 1n) {
    const idOk = slot < 8n;
    const wm1 = u64Sub(a4, 1n);
    const hm1 = u64Sub(a5, 1n);
    const xend = u64Add(a2, wm1);
    const yend = u64Add(a3, hm1);
    const u4 = a2 | a3 | wm1 | hm1 | xend | yend;
    const rectOk = u4 < 16n;
    if (!(idOk && rectOk)) {
      return { outcome: 'create_oob', rc: -90, state: unchanged };
    }
    const wasFree = sAct === 0n ? 1n : 0n;
    const sameOwn = sOwn === a1;
    if (wasFree === 0n && !sameOwn) {
      return { outcome: 'create_denied', rc: -30, state: unchanged };
    }
    return {
      outcome: 'create_accept',
      rc: 0,
      state: {
        fb_width: '16',
        fb_height: '16',
        surface_count: u64Add(sc0, wasFree).toString(),
        frame_seq: fseq0.toString(),
        surface: {
          active: '1',
          owner: a1.toString(),
          x: a2.toString(),
          y: a3.toString(),
          w: a4.toString(),
          h: a5.toString(),
          rgba: (a6 & U32_MASK).toString(),
          z: a7.toString(),
        },
        fb_writes: [],
      },
    };
  }

  if (op === 2n) {
    const capOk = slot < 8n && sAct === 1n && sOwn === arg;
    if (!capOk) {
      return { outcome: 'composite_denied', rc: -30, state: unchanged };
    }
    const newRgba = a1 & U32_MASK;
    const fbWrites = [];
    for (let r = 0n; r < sh; r++) {
      const row = u64Add(sy, r);
      const rowBase = (row << 4n) & U64_MASK;
      for (let c = 0n; c < sw; c++) {
        const col = u64Add(sx, c);
        const pixIdx = u64Add(rowBase, col);
        const pixOff = ((pixIdx << 2n) & U64_MASK) & 0x3fcn;
        fbWrites.push({ off: Number(pixOff), rgba: newRgba.toString() });
      }
    }
    return {
      outcome: 'composite_accept',
      rc: Number((sw * sh) & U64_MASK),
      state: {
        fb_width: fbW.toString(),
        fb_height: fbH.toString(),
        surface_count: sc0.toString(),
        frame_seq: u64Add(fseq0, 1n).toString(),
        surface: {
          active: sAct.toString(),
          owner: sOwn.toString(),
          x: sx.toString(),
          y: sy.toString(),
          w: parseU64(inp.s_w).toString(),
          h: parseU64(inp.s_h).toString(),
          rgba: newRgba.toString(),
          z: sZ.toString(),
        },
        fb_writes: fbWrites,
      },
    };
  }

  if (op !== 3n && op !== 4n) {
    return { outcome: 'invalid_op', rc: -2, state: unchanged };
  }

  throw new Error(`Input outside 6-case proved domain: op=${op}`);
}

/** Spec B: Independent mathematical-interval declarative evaluator (no bitwise-OR rect trick). */
function gpuV1SpecB(inp) {
  const mod64 = (n) => ((n % U64_MOD) + U64_MOD) % U64_MOD;
  const op = mod64(BigInt(inp.op));
  const arg = mod64(BigInt(inp.arg));
  const slot = mod64(BigInt(inp.a0));
  const a1 = mod64(BigInt(inp.a1));
  const x = mod64(BigInt(inp.a2));
  const y = mod64(BigInt(inp.a3));
  const w = mod64(BigInt(inp.a4));
  const h = mod64(BigInt(inp.a5));
  const rgbaIn = mod64(BigInt(inp.a6));
  const zIn = mod64(BigInt(inp.a7));

  const fbW = mod64(BigInt(inp.fb_width));
  const fbH = mod64(BigInt(inp.fb_height));
  const sc0 = mod64(BigInt(inp.surface_count));
  const fseq0 = mod64(BigInt(inp.frame_seq));
  const sAct = mod64(BigInt(inp.s_active));
  const sOwn = mod64(BigInt(inp.s_owner));
  const sx = mod64(BigInt(inp.s_x));
  const sy = mod64(BigInt(inp.s_y));
  const swFull = mod64(BigInt(inp.s_w));
  const shFull = mod64(BigInt(inp.s_h));
  const sw = swFull % 256n;
  const sh = shFull % 256n;
  const sRgba = mod64(BigInt(inp.s_rgba));
  const sZ = mod64(BigInt(inp.s_z));

  const unchanged = {
    fb_width: fbW.toString(),
    fb_height: fbH.toString(),
    surface_count: sc0.toString(),
    frame_seq: fseq0.toString(),
    surface: {
      active: sAct.toString(),
      owner: sOwn.toString(),
      x: sx.toString(),
      y: sy.toString(),
      w: swFull.toString(),
      h: shFull.toString(),
      rgba: sRgba.toString(),
      z: sZ.toString(),
    },
    fb_writes: [],
  };

  // Pure mathematical 16x16 rectangle validity (completely independent of bitwise-OR trick!)
  const rectValidMath =
    x < 16n && y < 16n && w >= 1n && w <= 16n && h >= 1n && h <= 16n && x + w <= 16n && y + h <= 16n;

  const table = [
    {
      cond: () => op === 1n && !(slot < 8n && rectValidMath),
      run: () => ({ outcome: 'create_oob', rc: -90, state: unchanged }),
    },
    {
      cond: () => op === 1n && slot < 8n && rectValidMath && sAct !== 0n && sOwn !== a1,
      run: () => ({ outcome: 'create_denied', rc: -30, state: unchanged }),
    },
    {
      cond: () => op === 1n && slot < 8n && rectValidMath && (sAct === 0n || sOwn === a1),
      run: () => ({
        outcome: 'create_accept',
        rc: 0,
        state: {
          fb_width: '16',
          fb_height: '16',
          surface_count: mod64(sc0 + (sAct === 0n ? 1n : 0n)).toString(),
          frame_seq: fseq0.toString(),
          surface: {
            active: '1',
            owner: a1.toString(),
            x: x.toString(),
            y: y.toString(),
            w: w.toString(),
            h: h.toString(),
            rgba: (rgbaIn % (1n << 32n)).toString(),
            z: zIn.toString(),
          },
          fb_writes: [],
        },
      }),
    },
    {
      cond: () => op === 2n && !(slot < 8n && sAct === 1n && sOwn === arg),
      run: () => ({ outcome: 'composite_denied', rc: -30, state: unchanged }),
    },
    {
      cond: () => op === 2n && slot < 8n && sAct === 1n && sOwn === arg,
      run: () => {
        const color = a1 % (1n << 32n);
        const writes = [];
        for (let r = 0n; r < sh; r++) {
          for (let c = 0n; c < sw; c++) {
            const idx = mod64(mod64(sy + r) * 16n + mod64(sx + c));
            const off = Number((idx % 256n) * 4n);
            writes.push({ off, rgba: color.toString() });
          }
        }
        return {
          outcome: 'composite_accept',
          rc: Number(sw * sh),
          state: {
            ...unchanged,
            frame_seq: mod64(fseq0 + 1n).toString(),
            surface: { ...unchanged.surface, rgba: color.toString() },
            fb_writes: writes,
          },
        };
      },
    },
    {
      cond: () => op !== 1n && op !== 2n && op !== 3n && op !== 4n,
      run: () => ({ outcome: 'invalid_op', rc: -2, state: unchanged }),
    },
  ];

  for (const row of table) {
    if (row.cond()) return row.run();
  }
  throw new Error('Input did not match any of the 6 proved clauses');
}

function buildExhaustiveCorpus() {
  const U64_MAX = (U64_MOD - 1n).toString();
  const base = {
    fb_width: '16',
    fb_height: '16',
    surface_count: '2',
    frame_seq: '10',
    s_active: '0',
    s_owner: '0',
    s_x: '0',
    s_y: '0',
    s_w: '0',
    s_h: '0',
    s_rgba: '0',
    s_z: '0',
    a0: '0',
    a1: '100',
    a2: '0',
    a3: '0',
    a4: '1',
    a5: '1',
    a6: '0',
    a7: '0',
    arg: '100',
  };
  return [
    {
      name: 'lean_witness_1_create_oob_rect_overflow',
      input: { ...base, op: '1', a0: '3', a2: '14', a3: '2', a4: '3', a5: '2' }, // 14+3=17 > 16
    },
    {
      name: 'create_oob_zero_width',
      input: { ...base, op: '1', a0: '1', a2: '0', a3: '0', a4: '0', a5: '4' },
    },
    {
      name: 'create_oob_slot_eq_8',
      input: { ...base, op: '1', a0: '8', a2: '0', a3: '0', a4: '4', a5: '4' },
    },
    {
      name: 'lean_witness_2_create_denied_cross_sip',
      input: {
        ...base,
        op: '1',
        a0: '2',
        a1: '202',
        a2: '4',
        a3: '4',
        a4: '4',
        a5: '4',
        s_active: '1',
        s_owner: '101',
      },
    },
    {
      name: 'lean_witness_3_create_accept_fresh_slot_u64_count_wrap',
      input: {
        ...base,
        op: '1',
        surface_count: U64_MAX,
        a0: '5',
        a1: '77',
        a2: '12',
        a3: '13',
        a4: '4',
        a5: '3',
        a6: '0x123456789ABCDEF0', // tests 32-bit RGBA masking!
        a7: '9',
        s_active: '0',
      },
    },
    {
      name: 'create_accept_same_owner_reconfigure_no_count_inc',
      input: {
        ...base,
        op: '1',
        surface_count: '3',
        a0: '5',
        a1: '77',
        a2: '0',
        a3: '0',
        a4: '16',
        a5: '16',
        a6: '0xFF00AA55',
        a7: '4',
        s_active: '1',
        s_owner: '77',
      },
    },
    {
      name: 'lean_witness_4_composite_denied_wrong_caller_sip',
      input: {
        ...base,
        op: '2',
        arg: '999',
        a0: '1',
        a1: '0xAABBCCDD',
        s_active: '1',
        s_owner: '77',
        s_x: '2',
        s_y: '3',
        s_w: '2',
        s_h: '2',
      },
    },
    {
      name: 'composite_denied_inactive_surface',
      input: {
        ...base,
        op: '2',
        arg: '77',
        a0: '1',
        a1: '0xAABBCCDD',
        s_active: '0',
        s_owner: '77',
      },
    },
    {
      name: 'lean_witness_5_composite_accept_2x3_rect_frame_seq_wrap',
      input: {
        ...base,
        op: '2',
        arg: '77',
        frame_seq: U64_MAX,
        a0: '4',
        a1: '0xDEAD000011223344', // tests 32-bit RGBA masking
        s_active: '1',
        s_owner: '77',
        s_x: '10',
        s_y: '5',
        s_w: '2',
        s_h: '3',
        s_rgba: '0x00000001',
        s_z: '3',
      },
    },
    {
      name: 'lean_witness_6_invalid_op_99',
      input: { ...base, op: '99', a0: '0', a1: '77' },
    },
  ];
}

function buildMutants() {
  return [
    {
      id: 'M1_allow_rect_x_plus_w_eq_17',
      description: 'Off-by-one rect check allowing x+w == 17 instead of rejecting with -90',
      fn: (inp) => {
        if (BigInt(inp.op) === 1n && BigInt(inp.a2) + BigInt(inp.a4) === 17n) {
          return gpuV1SpecA({ ...inp, a4: (BigInt(inp.a4) - 1n).toString() });
        }
        return gpuV1SpecA(inp);
      },
    },
    {
      id: 'M2_allow_slot_eq_8',
      description: 'Fails to reject slot == 8 with -90',
      fn: (inp) => {
        if (BigInt(inp.op) === 1n && BigInt(inp.a0) === 8n) {
          return gpuV1SpecA({ ...inp, a0: '0' });
        }
        return gpuV1SpecA(inp);
      },
    },
    {
      id: 'M3_allow_cross_sip_overwrite',
      description: 'Allows a different owner to overwrite an active surface instead of returning -30',
      fn: (inp) => {
        if (BigInt(inp.op) === 1n && BigInt(inp.s_active) === 1n && BigInt(inp.s_owner) !== BigInt(inp.a1)) {
          return gpuV1SpecA({ ...inp, s_owner: inp.a1 });
        }
        return gpuV1SpecA(inp);
      },
    },
    {
      id: 'M4_no_rgba_u32_mask_on_create',
      description: 'Writes unmasked 64-bit rgba instead of rgba & 0xFFFFFFFF on create_accept',
      fn: (inp) => {
        const r = gpuV1SpecA(inp);
        if (r.outcome === 'create_accept') {
          r.state.surface.rgba = parseU64(inp.a6).toString();
        }
        return r;
      },
    },
    {
      id: 'M5_inc_surface_count_on_same_owner_recreate',
      description: 'Increments surface_count even when reconfiguring an already-active surface',
      fn: (inp) => {
        const r = gpuV1SpecA(inp);
        if (r.outcome === 'create_accept' && BigInt(inp.s_active) === 1n) {
          r.state.surface_count = u64Add(inp.surface_count, 1n).toString();
        }
        return r;
      },
    },
    {
      id: 'M6_ignore_caller_sip_on_composite',
      description: 'Allows composite even when caller_sip != s_owner',
      fn: (inp) => {
        if (BigInt(inp.op) === 2n && BigInt(inp.s_active) === 1n && BigInt(inp.s_owner) !== BigInt(inp.arg)) {
          return gpuV1SpecA({ ...inp, arg: inp.s_owner });
        }
        return gpuV1SpecA(inp);
      },
    },
    {
      id: 'M7_skip_frame_seq_inc_on_composite',
      description: 'Forgets to increment frame_seq on composite_accept',
      fn: (inp) => {
        const r = gpuV1SpecA(inp);
        if (r.outcome === 'composite_accept') {
          r.state.frame_seq = parseU64(inp.frame_seq).toString();
        }
        return r;
      },
    },
    {
      id: 'M8_wrong_pixel_offset_stride',
      description: 'Drops last pixel write on composite_accept',
      fn: (inp) => {
        const r = gpuV1SpecA(inp);
        if (r.outcome === 'composite_accept' && r.state.fb_writes.length > 0) {
          r.state.fb_writes = r.state.fb_writes.slice(0, -1);
        }
        return r;
      },
    },
    {
      id: 'M9_wrong_invalid_op_rc',
      description: 'Returns -90 instead of -2 on invalid_op',
      fn: (inp) => {
        const r = gpuV1SpecA(inp);
        if (r.outcome === 'invalid_op') {
          r.rc = -90;
        }
        return r;
      },
    },
  ];
}

export function generateFrozenGpuV1Dossier() {
  const specLayer = computeSpecId(GPU_V1_BEHAVIORAL_SPEC_INPUT);
  const contractLayer = computeContractId({
    spec_id: specLayer.spec_id,
    ...GPU_V1_PORTABLE_CONTRACT_INPUT,
  });
  const abiLayer = computeAbiId({
    contract_id: contractLayer.contract_id,
    ...GPU_V1_X86_64_SYSV_PVH_ABI_INPUT,
  });

  const corpus = buildExhaustiveCorpus();
  const dualResult = runDualSpecCheck({
    specA: gpuV1SpecA,
    specB: gpuV1SpecB,
    exhaustiveInputs: corpus.map((c) => c.input),
    randomCount: 2000,
    randomInputGenerator: (rng) => {
      const pick = (n) => rng.nextInt(n);
      const opChoices = [1, 2, 0, 5, 99];
      const op = opChoices[pick(opChoices.length)];
      const slot = pick(10); // 0..9 exercises valid <8 and OOB >=8
      const sAct = pick(2);
      const sOwn = pick(4) + 1;
      const reqOwn = pick(2) === 0 ? sOwn : sOwn + 1;
      const callerSip = pick(2) === 0 ? sOwn : sOwn + 2;
      const x = pick(18);
      const y = pick(18);
      const w = pick(18);
      const h = pick(18);
      const sw = pick(6) + 1;
      const sh = pick(6) + 1;
      const sx = pick(16 - sw + 1);
      const sy = pick(16 - sh + 1);
      const sc0 = pick(2) === 0 ? (U64_MOD - 1n).toString() : String(pick(100));
      const fseq0 = pick(2) === 0 ? (U64_MOD - 1n).toString() : String(pick(1000));
      return {
        op: String(op),
        arg: String(callerSip),
        fb_width: '16',
        fb_height: '16',
        surface_count: sc0,
        frame_seq: fseq0,
        s_active: String(sAct),
        s_owner: String(sOwn),
        s_x: String(sx),
        s_y: String(sy),
        s_w: String(sw),
        s_h: String(sh),
        s_rgba: String(pick(0x100000)),
        s_z: String(pick(16)),
        a0: String(slot),
        a1: String(op === 2 ? (BigInt(pick(0x100000)) | (1n << 40n)) : reqOwn),
        a2: String(x),
        a3: String(y),
        a4: String(w),
        a5: String(h),
        a6: String(BigInt(pick(0x100000)) | (1n << 36n)),
        a7: String(pick(16)),
      };
    },
  });
  assert.equal(dualResult.ok, true, 'Dual-spec GPU v1 check must pass 100%');

  const mutationResult = runMutationKillHarness({
    referenceSpec: gpuV1SpecA,
    specCheck: (_inp, actual, expected) => {
      const ok = canonicalJson(actual) === canonicalJson(expected);
      return ok ? { ok: true } : { ok: false, violated_clause: 'exact_6case_gpu_compositor_transition_equality' };
    },
    mutants: buildMutants(),
    testCorpus: corpus,
  });
  assert.equal(mutationResult.ok, true, 'Mutation kill harness GPU v1 must achieve 100% kill rate');
  assert.equal(mutationResult.kill_rate, 1.0, 'Mutation kill rate GPU v1 must be exactly 1.0');

  const dossier = buildSpecDossier({
    title: 'R5-HW GPU 2D Framebuffer Compositor 6-Case Behavioral Contract v1 (os_gpu_compositor_exec)',
    requirement_id: 'NOBLE-R5-GPU-COMPOSITOR-BEHAVIORAL-V1',
    requirement_text:
      'Exact 64-bit unsigned wrapping behavioral specification matching the 6 proved GpuFrozenCase theorems of NobleGpuConnectedE2E (create_oob -> -90 zero mutation; create_denied -> -30 zero mutation; create_accept -> 0 header 16x16 + surface_count + 64B slot; composite_denied -> -30 zero mutation; composite_accept -> sw*sh exact surface rgba + frame_seq+1 + nested 16x16 RGBA32 framebuffer tile pixel writes; invalid_op -> -2 zero mutation). Target-, ISA-, and candidate-SSA-agnostic at Layers 1-2; x86_64-sysv-pvh stack ceiling <= 872 B bound strictly at Layer 3.',
    spec_layer: specLayer,
    contract_layer: contractLayer,
    abi_layers: [
      {
        abi_id: abiLayer.abi_id,
        ...GPU_V1_X86_64_SYSV_PVH_ABI_INPUT,
      },
    ],
    decision_table: [
      { case: 'create_oob (op=1 && !(slot<8 && ValidGpuRect))', rc: -90, mutation: 'none' },
      { case: 'create_denied (op=1 && slot<8 && ValidGpuRect && s_active!=0 && s_owner!=a1)', rc: -30, mutation: 'none' },
      { case: 'create_accept (op=1 && slot<8 && ValidGpuRect && (s_active==0 || s_owner==a1))', rc: 0, mutation: '16x16 hdr + surface_count + 64B surface slot' },
      { case: 'composite_denied (op=2 && !(slot<8 && s_active==1 && s_owner==arg))', rc: -30, mutation: 'none' },
      { case: 'composite_accept (op=2 && slot<8 && s_active==1 && s_owner==arg)', rc: 'sw*sh', mutation: 'surface rgba + frame_seq+1 + exact pixel rect fill in disp[1088..2112)' },
      { case: 'invalid_op (op not in {1,2,3,4})', rc: -2, mutation: 'none' },
    ],
    satisfiability_witnesses: corpus.map((c) => ({
      name: c.name,
      outcome: gpuV1SpecA(c.input).outcome,
      rc: gpuV1SpecA(c.input).rc,
    })),
    dual_spec_result: dualResult,
    mutation_result: mutationResult,
    oracle_vectors: corpus.map((c) => ({
      name: c.name,
      input: c.input,
      expected: gpuV1SpecA(c.input),
    })),
    capability_manifest: GPU_V1_PORTABLE_CONTRACT_INPUT.capabilities,
    oom_success_region: GPU_V1_PORTABLE_CONTRACT_INPUT.oom_success_region,
    pod_store_invariant: 'ram_only_fixed_4096B_disp_and_64B_io_zero_pointers',
    frozen: true,
    reviewer_signoff: {
      status: 'front_gate_checked_pending_external_cryptographic_signature',
      self_generated_not_cryptographic_signature: true,
      spec_impl_separation_enforced: true,
      note: 'Generated & checked independently prior to Wave 2 consumer wiring; does not claim an external cryptographic signature.',
    },
  });

  return {
    spec_layer: specLayer,
    contract_layer: contractLayer,
    abi_layer: abiLayer,
    dossier,
  };
}

if (import.meta.main) {
  const { spec_layer, contract_layer, abi_layer, dossier } = generateFrozenGpuV1Dossier();
  const payload = {
    schema: 'noble-frozen-spec-dossier-artifact/v1',
    spec_canonical_json: spec_layer.canonical_json,
    contract_canonical_json: contract_layer.canonical_json,
    abi_canonical_json: abi_layer.canonical_json,
    dossier,
  };
  const rendered = JSON.stringify(payload, null, 2) + '\n';

  if (CHECK_ONLY) {
    const existing = fs.readFileSync(DOSSIER_PATH, 'utf8');
    assert.equal(
      existing,
      rendered,
      `Frozen GPU v1 dossier drift detected at ${DOSSIER_PATH} (spec/impl separation violation!)`,
    );
    console.log(
      JSON.stringify({
        status: 'ok',
        mode: 'check-only',
        version: 'v1',
        dossier_blake3: dossier.dossier_blake3,
        spec_id: spec_layer.spec_id,
        contract_id: contract_layer.contract_id,
        abi_id: abi_layer.abi_id,
        dual_spec_cases: dossier.dual_spec_agreement.cases_checked,
        mutation_kill_rate: dossier.mutation_kill_summary.kill_rate,
      }),
    );
  } else {
    fs.mkdirSync(path.dirname(DOSSIER_PATH), { recursive: true });
    fs.writeFileSync(DOSSIER_PATH, rendered, 'utf8');
    console.log(
      JSON.stringify(
        {
          status: 'frozen',
          version: 'v1',
          path: 'tools/noble-spec-dossier/dossiers/r5-gpu-compositor.v1.json',
          dossier_blake3: dossier.dossier_blake3,
          spec_id: spec_layer.spec_id,
          contract_id: contract_layer.contract_id,
          abi_id: abi_layer.abi_id,
          dual_spec_cases: dossier.dual_spec_agreement.cases_checked,
          mutation_kill_rate: dossier.mutation_kill_summary.kill_rate,
          killed_mutants: `${dossier.mutation_kill_summary.killed_count}/${dossier.mutation_kill_summary.total_mutants}`,
        },
        null,
        2,
      ),
    );
  }
}
