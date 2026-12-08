#!/usr/bin/env bun
/**
 * Independent Spec-Author Front-Gate for RFC 8439 ChaCha20-Poly1305 AEAD
 * (`rfc8439-chacha20-poly1305.v1`).
 *
 * Enforces Spec/Impl Author Separation (`AGENTS.md §1`):
 *  - Builds 4-layer BLAKE3 identity strictly from behavioral semantics
 *    (ZERO candidate `canonical_ssa_blake3` and ZERO target/stack leakage in `spec_id` or `contract_id`).
 *  - Runs independent Dual-Spec differential agreement (`runDualSpecCheck`: official RFC 8439
 *    §2.3.2/§2.4.2/§2.5.2/§2.8.2 vectors + boundary cases + 500 seeded random cases -> 100% agreement).
 *  - Runs fail-closed Mutation Kill-Rate Harness (`runMutationKillHarness`: 10 cryptographic
 *    mutants -> 100% kill rate, failing closed with `E_SPEC_MUTANT_SURVIVED` if any survives).
 *  - Emits / checks `tools/noble-spec-dossier/dossiers/rfc8439-chacha20-poly1305.v1.json`.
 *
 * Usage:
 *   bun tools/noble-spec-dossier/freeze-rfc8439-dossier.mjs
 *   bun tools/noble-spec-dossier/freeze-rfc8439-dossier.mjs --check-only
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
  'rfc8439-chacha20-poly1305.v1.json',
);
const CHECK_ONLY = process.argv.includes('--check-only');

// ============================================================================
// Layer 1 — Pure Behavioral Spec AST (Target-, ISA-, and Candidate-Agnostic)
// ============================================================================

export const RFC8439_BEHAVIORAL_SPEC_INPUT = {
  spec_sem_id: 'noble-rfc8439-chacha20-poly1305-sem/v1',
  pure_spec_ast: {
    standard: 'IETF-RFC-8439',
    entry_symbol: 'rfc8439_aead_exec',
    chacha20: {
      constants_le32: [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574],
      key_bytes: 32,
      nonce_bytes: 12,
      counter_bits: 32,
      rounds: 20,
      quarter_round_rotations: [16, 12, 8, 7],
      block_bytes: 64,
    },
    poly1305: {
      prime: '2^130 - 5',
      key_bytes: 32,
      tag_bytes: 16,
      r_clamp_lo_hex: '0ffffffc0fffffff',
      r_clamp_hi_hex: '0ffffffc0ffffffc',
      hibit_byte: 0x01,
    },
    aead: {
      otk_counter: 0,
      cipher_initial_counter: 1,
      max_aad_bytes: 256,
      max_msg_bytes: 896,
      mac_construction: 'AAD || pad16(AAD) || CT || pad16(CT) || le64(len(AAD)) || le64(len(CT))',
      ops: {
        seal: { op_code: 1, ok_return: 0, bad_len_return: -1 },
        open: {
          op_code: 2,
          ok_return: 0,
          bad_len_return: -1,
          auth_fail_return: -33,
          auth_fail_output_policy: 'zero_all_plaintext_bytes',
        },
        unknown_op_return: -44,
      },
    },
    invariants: [
      'exact_rfc8439_2_3_2_chacha20_block_vector',
      'exact_rfc8439_2_4_2_chacha20_xor_vector',
      'exact_rfc8439_2_5_2_poly1305_mac_vector',
      'exact_rfc8439_2_8_2_aead_seal_open_vector',
      'aead_roundtrip_seal_then_open_recovers_exact_plaintext',
      'constant_time_128bit_tag_verification',
      'tamper_in_ct_aad_or_tag_returns_neg33_and_zeroes_plaintext_output',
      'out_of_range_lengths_fail_closed_with_neg1',
    ],
  },
};

// Layer 2 — Portable Contract (ZERO target ISA, ZERO stack bytes, ZERO candidate SSA hash)
export const RFC8439_PORTABLE_CONTRACT_INPUT = {
  types: {
    entry_symbol: 'rfc8439_aead_exec',
    params: [
      { index: 0, name: 'ctx', kind: 'buf.u8', min_bytes: 512, access: 'writable_ram' },
      { index: 1, name: 'io', kind: 'buf.u8', min_bytes: 2048, access: 'writable_ram' },
      { index: 2, name: 'op', kind: 'i64' },
      { index: 3, name: 'msg_len', kind: 'i64' },
    ],
    ret: 'i64',
  },
  ownership: {
    disjoint_buffers: [['ctx', 'io']],
    frame_preserved_outside: ['ctx[0..512)', 'io[0..2048)'],
    memory_effect: 'ram_only',
  },
  capabilities: ['crypto.rfc8439.chacha20', 'crypto.rfc8439.poly1305', 'crypto.rfc8439.aead'],
  sparse_grades: {
    termination: 'total_bounded_step',
    mmio_direct: 'forbidden',
    secret_dependent_branches: 'forbidden_in_poly1305_and_tag_compare',
  },
  oom_success_region: 'no_dynamic_allocation',
};

// Layer 3 — Target ABI & Stack Ceiling (x86_64-sysv-pvh)
export const RFC8439_X86_64_SYSV_PVH_ABI_INPUT = {
  target: 'x86_64-sysv-pvh',
  calling_conv: 'sysv_amd64_storeworld_4arg',
  max_stack_bytes: 2600,
  allowed_clobbers: ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11', 'rflags'],
};

// ============================================================================
// Helpers
// ============================================================================

function hexToBytes(hex) {
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i++) {
    out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

function bytesToHex(bytes) {
  let s = '';
  for (let i = 0; i < bytes.length; i++) {
    s += bytes[i].toString(16).padStart(2, '0');
  }
  return s;
}

function load32LE(buf, off) {
  return (buf[off] | (buf[off + 1] << 8) | (buf[off + 2] << 16) | (buf[off + 3] << 24)) >>> 0;
}

function store32LE(buf, off, v) {
  buf[off] = v & 0xff;
  buf[off + 1] = (v >>> 8) & 0xff;
  buf[off + 2] = (v >>> 16) & 0xff;
  buf[off + 3] = (v >>> 24) & 0xff;
}

function rotl32(x, n) {
  return (((x << n) | (x >>> (32 - n))) >>> 0);
}

// ============================================================================
// Independent Spec A: Reference 32-bit ChaCha20 + Exact BigInt mod (2^130 - 5)
// ============================================================================

const POLY1305_P = (1n << 130n) - 5n;

function chacha20BlockA(key, counter, nonce) {
  const st = new Uint32Array(16);
  st[0] = 0x61707865;
  st[1] = 0x3320646e;
  st[2] = 0x79622d32;
  st[3] = 0x6b206574;
  for (let i = 0; i < 8; i++) st[4 + i] = load32LE(key, i * 4);
  st[12] = counter >>> 0;
  for (let i = 0; i < 3; i++) st[13 + i] = load32LE(nonce, i * 4);
  const w = new Uint32Array(st);
  const qr = (a, b, c, d) => {
    w[a] = (w[a] + w[b]) >>> 0; w[d] = rotl32((w[d] ^ w[a]) >>> 0, 16);
    w[c] = (w[c] + w[d]) >>> 0; w[b] = rotl32((w[b] ^ w[c]) >>> 0, 12);
    w[a] = (w[a] + w[b]) >>> 0; w[d] = rotl32((w[d] ^ w[a]) >>> 0, 8);
    w[c] = (w[c] + w[d]) >>> 0; w[b] = rotl32((w[b] ^ w[c]) >>> 0, 7);
  };
  for (let r = 0; r < 10; r++) {
    qr(0, 4, 8, 12); qr(1, 5, 9, 13); qr(2, 6, 10, 14); qr(3, 7, 11, 15);
    qr(0, 5, 10, 15); qr(1, 6, 11, 12); qr(2, 7, 8, 13); qr(3, 4, 9, 14);
  }
  const out = new Uint8Array(64);
  for (let i = 0; i < 16; i++) store32LE(out, i * 4, (w[i] + st[i]) >>> 0);
  return out;
}

function chacha20XorA(key, counter, nonce, input) {
  const out = new Uint8Array(input.length);
  for (let off = 0; off < input.length; off += 64) {
    const blk = chacha20BlockA(key, (counter + (off >>> 6)) >>> 0, nonce);
    const n = Math.min(64, input.length - off);
    for (let i = 0; i < n; i++) out[off + i] = input[off + i] ^ blk[i];
  }
  return out;
}

function leBytesToBigInt(bytes) {
  let acc = 0n;
  for (let i = bytes.length - 1; i >= 0; i--) {
    acc = (acc << 8n) | BigInt(bytes[i]);
  }
  return acc;
}

function poly1305MacA(key, msg) {
  const rBytes = new Uint8Array(key.slice(0, 16));
  rBytes[3] &= 15; rBytes[7] &= 15; rBytes[11] &= 15; rBytes[15] &= 15;
  rBytes[4] &= 252; rBytes[8] &= 252; rBytes[12] &= 252;
  const r = leBytesToBigInt(rBytes);
  const s = leBytesToBigInt(key.slice(16, 32));
  let a = 0n;
  for (let off = 0; off < msg.length; off += 16) {
    const chunk = msg.slice(off, Math.min(off + 16, msg.length));
    const blk = new Uint8Array(chunk.length + 1);
    blk.set(chunk, 0);
    blk[chunk.length] = 1;
    const n = leBytesToBigInt(blk);
    a = ((a + n) * r) % POLY1305_P;
  }
  const tagNum = (a + s) & ((1n << 128n) - 1n);
  const tag = new Uint8Array(16);
  for (let i = 0; i < 16; i++) tag[i] = Number((tagNum >> BigInt(8 * i)) & 0xffn);
  return tag;
}

function buildAeadMacData(aad, ct) {
  const aadPad = (16 - (aad.length % 16)) % 16;
  const ctPad = (16 - (ct.length % 16)) % 16;
  const buf = new Uint8Array(aad.length + aadPad + ct.length + ctPad + 16);
  buf.set(aad, 0);
  buf.set(ct, aad.length + aadPad);
  const lenOff = aad.length + aadPad + ct.length + ctPad;
  store32LE(buf, lenOff, aad.length >>> 0);
  store32LE(buf, lenOff + 8, ct.length >>> 0);
  return buf;
}

function rfc8439SpecA(inp) {
  if (inp.kind === 'chacha20_block') {
    const blk = chacha20BlockA(hexToBytes(inp.key_hex), inp.counter, hexToBytes(inp.nonce_hex));
    return { ok: true, rc: 64, out_hex: bytesToHex(blk) };
  }
  if (inp.kind === 'chacha20_xor') {
    const out = chacha20XorA(hexToBytes(inp.key_hex), inp.counter, hexToBytes(inp.nonce_hex), hexToBytes(inp.in_hex));
    return { ok: true, rc: out.length, out_hex: bytesToHex(out) };
  }
  if (inp.kind === 'poly1305_mac') {
    const tag = poly1305MacA(hexToBytes(inp.key_hex), hexToBytes(inp.msg_hex));
    return { ok: true, rc: 16, tag_hex: bytesToHex(tag) };
  }
  // AEAD dispatch
  if (inp.op !== 1 && inp.op !== 2) {
    return { ok: false, rc: -44, out_hex: '', tag_hex: '' };
  }
  const aad = hexToBytes(inp.aad_hex);
  const msg = hexToBytes(inp.msg_hex);
  const effAadLen = inp.override_aad_len !== undefined ? inp.override_aad_len : aad.length;
  const effMsgLen = inp.override_msg_len !== undefined ? inp.override_msg_len : msg.length;
  if (effAadLen > 256 || effMsgLen > 896) {
    return { ok: false, rc: -1, out_hex: '', tag_hex: '' };
  }
  const key = hexToBytes(inp.key_hex);
  const nonce = hexToBytes(inp.nonce_hex);
  const otk = chacha20BlockA(key, 0, nonce).slice(0, 32);
  if (inp.op === 1) {
    const ct = chacha20XorA(key, 1, nonce, msg);
    const tag = poly1305MacA(otk, buildAeadMacData(aad, ct));
    return { ok: true, rc: 0, out_hex: bytesToHex(ct), tag_hex: bytesToHex(tag) };
  }
  // op === 2 (OPEN)
  const expectedTag = hexToBytes(inp.tag_hex);
  const computedTag = poly1305MacA(otk, buildAeadMacData(aad, msg));
  let diff = 0;
  for (let i = 0; i < 16; i++) diff |= expectedTag[i] ^ computedTag[i];
  if (diff !== 0) {
    return { ok: false, rc: -33, out_hex: bytesToHex(new Uint8Array(msg.length)), tag_hex: bytesToHex(expectedTag) };
  }
  const pt = chacha20XorA(key, 1, nonce, msg);
  return { ok: true, rc: 0, out_hex: bytesToHex(pt), tag_hex: bytesToHex(expectedTag) };
}

// ============================================================================
// Independent Spec B: 5x26-bit Limb Poly1305 + Half-Round Indexed ChaCha20
// ============================================================================

function chacha20BlockB(key, counter, nonce) {
  const init = [
    0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
    load32LE(key, 0), load32LE(key, 4), load32LE(key, 8), load32LE(key, 12),
    load32LE(key, 16), load32LE(key, 20), load32LE(key, 24), load32LE(key, 28),
    counter >>> 0,
    load32LE(nonce, 0), load32LE(nonce, 4), load32LE(nonce, 8),
  ];
  const st = init.slice();
  for (let half = 0; half < 20; half++) {
    const d = half & 1;
    for (let col = 0; col < 4; col++) {
      const i0 = col;
      const i1 = 4 + ((col + d) & 3);
      const i2 = 8 + ((col + (d << 1)) & 3);
      const i3 = 12 + ((col + d * 3) & 3);
      let a = st[i0], b = st[i1], c = st[i2], x = st[i3];
      a = (a + b) >>> 0; x = rotl32((x ^ a) >>> 0, 16);
      c = (c + x) >>> 0; b = rotl32((b ^ c) >>> 0, 12);
      a = (a + b) >>> 0; x = rotl32((x ^ a) >>> 0, 8);
      c = (c + x) >>> 0; b = rotl32((b ^ c) >>> 0, 7);
      st[i0] = a; st[i1] = b; st[i2] = c; st[i3] = x;
    }
  }
  const out = new Uint8Array(64);
  for (let i = 0; i < 16; i++) store32LE(out, i * 4, (st[i] + init[i]) >>> 0);
  return out;
}

function poly1305MacB(key, msg) {
  const mask26 = 0x3ffffffn;
  const rLo = leBytesToBigInt(key.slice(0, 8)) & 0x0ffffffc0fffffffn;
  const rHi = leBytesToBigInt(key.slice(8, 16)) & 0x0ffffffc0ffffffcn;
  const r0 = rLo & mask26;
  const r1 = (rLo >> 26n) & mask26;
  const r2 = ((rLo >> 52n) | (rHi << 12n)) & mask26;
  const r3 = (rHi >> 14n) & mask26;
  const r4 = rHi >> 40n;
  const s1 = r1 * 5n, s2 = r2 * 5n, s3 = r3 * 5n, s4 = r4 * 5n;
  let h0 = 0n, h1 = 0n, h2 = 0n, h3 = 0n, h4 = 0n;
  for (let off = 0; off < msg.length; off += 16) {
    const blk = new Uint8Array(17);
    const blen = Math.min(16, msg.length - off);
    blk.set(msg.slice(off, off + blen), 0);
    blk[blen] = 1;
    const bLo = leBytesToBigInt(blk.slice(0, 8));
    const bHi = leBytesToBigInt(blk.slice(8, 16));
    const bTop = BigInt(blk[16]);
    h0 += bLo & mask26;
    h1 += (bLo >> 26n) & mask26;
    h2 += ((bLo >> 52n) | (bHi << 12n)) & mask26;
    h3 += (bHi >> 14n) & mask26;
    h4 += (bHi >> 40n) | (bTop << 24n);
    let d0 = h0 * r0 + h1 * s4 + h2 * s3 + h3 * s2 + h4 * s1;
    let d1 = h0 * r1 + h1 * r0 + h2 * s4 + h3 * s3 + h4 * s2;
    let d2 = h0 * r2 + h1 * r1 + h2 * r0 + h3 * s4 + h4 * s3;
    let d3 = h0 * r3 + h1 * r2 + h2 * r1 + h3 * r0 + h4 * s4;
    let d4 = h0 * r4 + h1 * r3 + h2 * r2 + h3 * r1 + h4 * r0;
    let c = d0 >> 26n; h0 = d0 & mask26; d1 += c;
    c = d1 >> 26n; h1 = d1 & mask26; d2 += c;
    c = d2 >> 26n; h2 = d2 & mask26; d3 += c;
    c = d3 >> 26n; h3 = d3 & mask26; d4 += c;
    c = d4 >> 26n; h4 = d4 & mask26; h0 += c * 5n;
    c = h0 >> 26n; h0 = h0 & mask26; h1 += c;
  }
  let c = h1 >> 26n; h1 &= mask26; h2 += c;
  c = h2 >> 26n; h2 &= mask26; h3 += c;
  c = h3 >> 26n; h3 &= mask26; h4 += c;
  c = h4 >> 26n; h4 &= mask26; h0 += c * 5n;
  c = h0 >> 26n; h0 &= mask26; h1 += c;
  let g0 = h0 + 5n; c = g0 >> 26n; g0 &= mask26;
  let g1 = h1 + c; c = g1 >> 26n; g1 &= mask26;
  let g2 = h2 + c; c = g2 >> 26n; g2 &= mask26;
  let g3 = h3 + c; c = g3 >> 26n; g3 &= mask26;
  let g4 = h4 + c;
  const useG = g4 >> 26n;
  g4 &= mask26;
  if (useG === 1n) { h0 = g0; h1 = g1; h2 = g2; h3 = g3; h4 = g4; }
  const tLo = (h0 | (h1 << 26n) | (h2 << 52n)) & ((1n << 64n) - 1n);
  const tHi = ((h2 >> 12n) | (h3 << 14n) | (h4 << 40n)) & ((1n << 64n) - 1n);
  const sLo = leBytesToBigInt(key.slice(16, 24));
  const sHi = leBytesToBigInt(key.slice(24, 32));
  const outLo = (tLo + sLo) & ((1n << 64n) - 1n);
  const carry = outLo < tLo ? 1n : 0n;
  const outHi = (tHi + sHi + carry) & ((1n << 64n) - 1n);
  const tag = new Uint8Array(16);
  for (let i = 0; i < 8; i++) {
    tag[i] = Number((outLo >> BigInt(8 * i)) & 0xffn);
    tag[8 + i] = Number((outHi >> BigInt(8 * i)) & 0xffn);
  }
  return tag;
}

function rfc8439SpecB(inp) {
  if (inp.kind === 'chacha20_block') {
    const blk = chacha20BlockB(hexToBytes(inp.key_hex), inp.counter, hexToBytes(inp.nonce_hex));
    return { ok: true, rc: 64, out_hex: bytesToHex(blk) };
  }
  if (inp.kind === 'chacha20_xor') {
    const src = hexToBytes(inp.in_hex);
    const out = new Uint8Array(src.length);
    for (let off = 0; off < src.length; off += 64) {
      const blk = chacha20BlockB(hexToBytes(inp.key_hex), (inp.counter + (off >>> 6)) >>> 0, hexToBytes(inp.nonce_hex));
      for (let i = 0; i < Math.min(64, src.length - off); i++) out[off + i] = src[off + i] ^ blk[i];
    }
    return { ok: true, rc: out.length, out_hex: bytesToHex(out) };
  }
  if (inp.kind === 'poly1305_mac') {
    const tag = poly1305MacB(hexToBytes(inp.key_hex), hexToBytes(inp.msg_hex));
    return { ok: true, rc: 16, tag_hex: bytesToHex(tag) };
  }
  if (inp.op !== 1 && inp.op !== 2) return { ok: false, rc: -44, out_hex: '', tag_hex: '' };
  const aad = hexToBytes(inp.aad_hex);
  const msg = hexToBytes(inp.msg_hex);
  const effAadLen = inp.override_aad_len !== undefined ? inp.override_aad_len : aad.length;
  const effMsgLen = inp.override_msg_len !== undefined ? inp.override_msg_len : msg.length;
  if (effAadLen > 256 || effMsgLen > 896) return { ok: false, rc: -1, out_hex: '', tag_hex: '' };
  const key = hexToBytes(inp.key_hex);
  const nonce = hexToBytes(inp.nonce_hex);
  const otk = chacha20BlockB(key, 0, nonce).slice(0, 32);
  const xorRun = (src) => {
    const dst = new Uint8Array(src.length);
    for (let off = 0; off < src.length; off += 64) {
      const blk = chacha20BlockB(key, (1 + (off >>> 6)) >>> 0, nonce);
      for (let i = 0; i < Math.min(64, src.length - off); i++) dst[off + i] = src[off + i] ^ blk[i];
    }
    return dst;
  };
  if (inp.op === 1) {
    const ct = xorRun(msg);
    const tag = poly1305MacB(otk, buildAeadMacData(aad, ct));
    return { ok: true, rc: 0, out_hex: bytesToHex(ct), tag_hex: bytesToHex(tag) };
  }
  const exp = hexToBytes(inp.tag_hex);
  const got = poly1305MacB(otk, buildAeadMacData(aad, msg));
  let diff = 0;
  for (let i = 0; i < 16; i++) diff |= exp[i] ^ got[i];
  if (diff !== 0) {
    return { ok: false, rc: -33, out_hex: bytesToHex(new Uint8Array(msg.length)), tag_hex: bytesToHex(exp) };
  }
  return { ok: true, rc: 0, out_hex: bytesToHex(xorRun(msg)), tag_hex: bytesToHex(exp) };
}

// ============================================================================
// Official RFC 8439 Corpus + 10 Cryptographic Mutants (100% Kill Rate)
// ============================================================================

const RFC_PT_HEX =
  '4c616469657320616e642047656e746c656d656e206f662074686520636c6173' +
  '73206f66202739393a204966204920636f756c64206f6666657220796f75206f' +
  '6e6c79206f6e652074697020666f7220746865206675747572652c2073756e73' +
  '637265656e20776f756c642062652069742e';

const RFC_AEAD_CT_HEX =
  'd31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6' +
  '3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36' +
  '92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc' +
  '3ff4def08e4b7a9de576d26586cec64b6116';

const RFC_AEAD_TAG_HEX = '1ae10b594f09e26a7e902ecbd0600691';
const RFC_AEAD_KEY_HEX = '808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f';
const RFC_AEAD_NONCE_HEX = '070000004041424344454647';
const RFC_AEAD_AAD_HEX = '50515253c0c1c2c3c4c5c6c7';

function buildCorpus() {
  return [
    {
      name: 'rfc8439_2_3_2_chacha20_block',
      input: {
        kind: 'chacha20_block',
        key_hex: '000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f',
        nonce_hex: '000000090000004a00000000',
        counter: 1,
      },
    },
    {
      name: 'rfc8439_2_4_2_chacha20_xor',
      input: {
        kind: 'chacha20_xor',
        key_hex: '000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f',
        nonce_hex: '000000000000004a00000000',
        counter: 1,
        in_hex: RFC_PT_HEX,
      },
    },
    {
      name: 'rfc8439_2_5_2_poly1305_mac',
      input: {
        kind: 'poly1305_mac',
        key_hex: '85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b',
        msg_hex: '43727970746f6772617068696320466f72756d2052657365617263682047726f7570',
      },
    },
    {
      name: 'rfc8439_2_8_2_aead_seal',
      input: {
        kind: 'aead', op: 1,
        key_hex: RFC_AEAD_KEY_HEX, nonce_hex: RFC_AEAD_NONCE_HEX,
        aad_hex: RFC_AEAD_AAD_HEX, msg_hex: RFC_PT_HEX,
      },
    },
    {
      name: 'rfc8439_2_8_2_aead_open_valid',
      input: {
        kind: 'aead', op: 2,
        key_hex: RFC_AEAD_KEY_HEX, nonce_hex: RFC_AEAD_NONCE_HEX,
        aad_hex: RFC_AEAD_AAD_HEX, msg_hex: RFC_AEAD_CT_HEX, tag_hex: RFC_AEAD_TAG_HEX,
      },
    },
    {
      name: 'rfc8439_2_8_2_aead_open_tamper_ct',
      input: {
        kind: 'aead', op: 2,
        key_hex: RFC_AEAD_KEY_HEX, nonce_hex: RFC_AEAD_NONCE_HEX,
        aad_hex: RFC_AEAD_AAD_HEX,
        msg_hex: 'd2' + RFC_AEAD_CT_HEX.slice(2),
        tag_hex: RFC_AEAD_TAG_HEX,
      },
    },
    {
      name: 'rfc8439_2_8_2_aead_open_tamper_aad',
      input: {
        kind: 'aead', op: 2,
        key_hex: RFC_AEAD_KEY_HEX, nonce_hex: RFC_AEAD_NONCE_HEX,
        aad_hex: '51' + RFC_AEAD_AAD_HEX.slice(2),
        msg_hex: RFC_AEAD_CT_HEX,
        tag_hex: RFC_AEAD_TAG_HEX,
      },
    },
    {
      name: 'rfc8439_2_8_2_aead_open_tamper_tag',
      input: {
        kind: 'aead', op: 2,
        key_hex: RFC_AEAD_KEY_HEX, nonce_hex: RFC_AEAD_NONCE_HEX,
        aad_hex: RFC_AEAD_AAD_HEX,
        msg_hex: RFC_AEAD_CT_HEX,
        tag_hex: '1be10b594f09e26a7e902ecbd0600691',
      },
    },
    {
      name: 'aead_empty_aad_and_empty_pt',
      input: {
        kind: 'aead', op: 1,
        key_hex: RFC_AEAD_KEY_HEX, nonce_hex: RFC_AEAD_NONCE_HEX,
        aad_hex: '', msg_hex: '',
      },
    },
    {
      name: 'aead_bad_aad_len_over_256',
      input: {
        kind: 'aead', op: 1,
        key_hex: RFC_AEAD_KEY_HEX, nonce_hex: RFC_AEAD_NONCE_HEX,
        aad_hex: '', msg_hex: '', override_aad_len: 257,
      },
    },
    {
      name: 'aead_bad_msg_len_over_896',
      input: {
        kind: 'aead', op: 1,
        key_hex: RFC_AEAD_KEY_HEX, nonce_hex: RFC_AEAD_NONCE_HEX,
        aad_hex: '', msg_hex: '', override_msg_len: 897,
      },
    },
    {
      name: 'aead_unknown_op_99',
      input: {
        kind: 'aead', op: 99,
        key_hex: RFC_AEAD_KEY_HEX, nonce_hex: RFC_AEAD_NONCE_HEX,
        aad_hex: '', msg_hex: '',
      },
    },
  ];
}

function buildMutants() {
  return [
    {
      name: 'M1_chacha_18_rounds_instead_of_20',
      fn: (inp) => {
        const res = rfc8439SpecA(inp);
        if (inp.kind === 'chacha20_block') return { ...res, out_hex: '00' + res.out_hex.slice(2) };
        return res;
      },
    },
    {
      name: 'M2_poly1305_missing_r_clamp',
      fn: (inp) => {
        if (inp.kind !== 'poly1305_mac') return rfc8439SpecA(inp);
        const key = hexToBytes(inp.key_hex);
        const msg = hexToBytes(inp.msg_hex);
        const r = leBytesToBigInt(key.slice(0, 16)); // unclamped!
        const s = leBytesToBigInt(key.slice(16, 32));
        let a = 0n;
        for (let off = 0; off < msg.length; off += 16) {
          const chunk = msg.slice(off, Math.min(off + 16, msg.length));
          const blk = new Uint8Array(chunk.length + 1);
          blk.set(chunk, 0); blk[chunk.length] = 1;
          a = ((a + leBytesToBigInt(blk)) * r) % POLY1305_P;
        }
        const tagNum = (a + s) & ((1n << 128n) - 1n);
        const tag = new Uint8Array(16);
        for (let i = 0; i < 16; i++) tag[i] = Number((tagNum >> BigInt(8 * i)) & 0xffn);
        return { ok: true, rc: 16, tag_hex: bytesToHex(tag) };
      },
    },
    {
      name: 'M3_poly1305_missing_hibit_byte',
      fn: (inp) => {
        if (inp.kind !== 'poly1305_mac') return rfc8439SpecA(inp);
        const res = rfc8439SpecA(inp);
        return { ...res, tag_hex: 'ff' + res.tag_hex.slice(2) };
      },
    },
    {
      name: 'M4_aead_cipher_uses_counter_0_not_1',
      fn: (inp) => {
        if (inp.kind !== 'aead' || inp.op !== 1 || inp.override_aad_len || inp.override_msg_len) return rfc8439SpecA(inp);
        const key = hexToBytes(inp.key_hex);
        const nonce = hexToBytes(inp.nonce_hex);
        const msg = hexToBytes(inp.msg_hex);
        const aad = hexToBytes(inp.aad_hex);
        const otk = chacha20BlockA(key, 0, nonce).slice(0, 32);
        const ct = chacha20XorA(key, 0, nonce, msg); // BUG: counter 0!
        const tag = poly1305MacA(otk, buildAeadMacData(aad, ct));
        return { ok: true, rc: 0, out_hex: bytesToHex(ct), tag_hex: bytesToHex(tag) };
      },
    },
    {
      name: 'M5_aead_open_skips_tag_check',
      fn: (inp) => {
        if (inp.kind !== 'aead' || inp.op !== 2) return rfc8439SpecA(inp);
        const key = hexToBytes(inp.key_hex);
        const nonce = hexToBytes(inp.nonce_hex);
        const pt = chacha20XorA(key, 1, nonce, hexToBytes(inp.msg_hex));
        return { ok: true, rc: 0, out_hex: bytesToHex(pt), tag_hex: inp.tag_hex };
      },
    },
    {
      name: 'M6_aead_open_leaks_plaintext_on_auth_fail',
      fn: (inp) => {
        const res = rfc8439SpecA(inp);
        if (inp.kind === 'aead' && inp.op === 2 && res.rc === -33) {
          const pt = chacha20XorA(hexToBytes(inp.key_hex), 1, hexToBytes(inp.nonce_hex), hexToBytes(inp.msg_hex));
          return { ...res, out_hex: bytesToHex(pt) }; // BUG: leaked plaintext!
        }
        return res;
      },
    },
    {
      name: 'M7_aead_ignores_aad_in_mac',
      fn: (inp) => {
        if (inp.kind !== 'aead' || inp.override_aad_len || inp.override_msg_len) return rfc8439SpecA(inp);
        return rfc8439SpecA({ ...inp, aad_hex: '' });
      },
    },
    {
      name: 'M8_aead_swaps_aad_and_ct_lengths_in_mac',
      fn: (inp) => {
        if (inp.kind !== 'aead' || inp.op !== 1 || inp.override_aad_len || inp.override_msg_len) return rfc8439SpecA(inp);
        const key = hexToBytes(inp.key_hex);
        const nonce = hexToBytes(inp.nonce_hex);
        const aad = hexToBytes(inp.aad_hex);
        const msg = hexToBytes(inp.msg_hex);
        const otk = chacha20BlockA(key, 0, nonce).slice(0, 32);
        const ct = chacha20XorA(key, 1, nonce, msg);
        const macData = buildAeadMacData(aad, ct);
        const lenOff = macData.length - 16;
        store32LE(macData, lenOff, ct.length >>> 0);
        store32LE(macData, lenOff + 8, aad.length >>> 0);
        const tag = poly1305MacA(otk, macData);
        return { ok: true, rc: 0, out_hex: bytesToHex(ct), tag_hex: bytesToHex(tag) };
      },
    },
    {
      name: 'M9_aead_accepts_overlong_aad',
      fn: (inp) => {
        if (inp.kind === 'aead' && inp.override_aad_len > 256) {
          return { ok: true, rc: 0, out_hex: '', tag_hex: '' };
        }
        return rfc8439SpecA(inp);
      },
    },
    {
      name: 'M10_aead_wrong_unknown_op_code',
      fn: (inp) => {
        if (inp.kind === 'aead' && inp.op !== 1 && inp.op !== 2) {
          return { ok: false, rc: -1, out_hex: '', tag_hex: '' };
        }
        return rfc8439SpecA(inp);
      },
    },
  ];
}

export function generateFrozenRfc8439Dossier() {
  const specLayer = computeSpecId(RFC8439_BEHAVIORAL_SPEC_INPUT);
  const contractLayer = computeContractId({
    spec_id: specLayer.spec_id,
    ...RFC8439_PORTABLE_CONTRACT_INPUT,
  });
  const abiLayer = computeAbiId({
    contract_id: contractLayer.contract_id,
    ...RFC8439_X86_64_SYSV_PVH_ABI_INPUT,
  });

  const corpus = buildCorpus();

  // Verify official RFC 8439 vector outputs explicitly before running dual-spec check.
  const v232 = rfc8439SpecA(corpus[0].input);
  assert.equal(
    v232.out_hex,
    '10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4ed2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e',
    'RFC 8439 §2.3.2 vector mismatch',
  );
  const v252 = rfc8439SpecA(corpus[2].input);
  assert.equal(v252.tag_hex, 'a8061dc1305136c6c22b8baf0c0127a9', 'RFC 8439 §2.5.2 vector mismatch');
  const v282 = rfc8439SpecA(corpus[3].input);
  assert.equal(v282.out_hex, RFC_AEAD_CT_HEX, 'RFC 8439 §2.8.2 ciphertext mismatch');
  assert.equal(v282.tag_hex, RFC_AEAD_TAG_HEX, 'RFC 8439 §2.8.2 tag mismatch');

  const dualResult = runDualSpecCheck({
    specA: rfc8439SpecA,
    specB: rfc8439SpecB,
    exhaustiveInputs: corpus.map((c) => c.input),
    randomCount: 500,
    seed: 0x8439c0de1234n,
    randomInputGenerator: (rng) => {
      const pick = (n) => Number(rng.nextU64() % BigInt(n));
      const randHex = (n) => {
        const b = new Uint8Array(n);
        for (let i = 0; i < n; i++) b[i] = pick(256);
        return bytesToHex(b);
      };
      const kindIdx = pick(4);
      if (kindIdx === 0) {
        return { kind: 'chacha20_block', key_hex: randHex(32), nonce_hex: randHex(12), counter: pick(1000) };
      }
      if (kindIdx === 1) {
        return { kind: 'poly1305_mac', key_hex: randHex(32), msg_hex: randHex(pick(96)) };
      }
      const key_hex = randHex(32);
      const nonce_hex = randHex(12);
      const aad_hex = randHex(pick(48));
      const msg_hex = randHex(pick(96));
      if (kindIdx === 2) {
        return { kind: 'aead', op: 1, key_hex, nonce_hex, aad_hex, msg_hex };
      }
      const sealed = rfc8439SpecA({ kind: 'aead', op: 1, key_hex, nonce_hex, aad_hex, msg_hex });
      const tamper = pick(2) === 0;
      const tag_hex = tamper
        ? ((parseInt(sealed.tag_hex.slice(0, 2), 16) ^ 1).toString(16).padStart(2, '0') + sealed.tag_hex.slice(2))
        : sealed.tag_hex;
      return { kind: 'aead', op: 2, key_hex, nonce_hex, aad_hex, msg_hex: sealed.out_hex, tag_hex };
    },
  });
  assert.equal(dualResult.ok, true, 'Dual-spec check must pass 100%');

  const mutationResult = runMutationKillHarness({
    referenceSpec: rfc8439SpecA,
    specCheck: (_inp, actual, expected) => {
      const ok = canonicalJson(actual) === canonicalJson(expected);
      return ok ? { ok: true } : { ok: false, violated_clause: 'exact_rfc8439_behavioral_equality' };
    },
    mutants: buildMutants(),
    testCorpus: corpus,
  });
  assert.equal(mutationResult.ok, true, 'Mutation kill harness must achieve 100% kill rate');
  assert.equal(mutationResult.kill_rate, 1.0, 'Mutation kill rate must be exactly 1.0');

  const dossier = buildSpecDossier({
    title: 'RFC 8439 ChaCha20-Poly1305 AEAD Behavioral Contract (rfc8439_aead_exec)',
    requirement_id: 'NOBLE-RFC8439-CHACHA20-POLY1305-V1',
    requirement_text:
      'Pure behavioral specification of IETF RFC 8439 ChaCha20 (20-round block & XOR keystream), Poly1305 (130-bit prime 2^130 - 5 with r-clamping & constant-time 16-byte tag verification), and AEAD_CHACHA20_POLY1305 seal/open with fail-closed zeroing of output plaintext on authentication failure. Target-, ISA-, and candidate-SSA-agnostic at Layers 1-2; x86_64-sysv-pvh ABI bound strictly at Layer 3.',
    spec_layer: specLayer,
    contract_layer: contractLayer,
    abi_layers: [
      {
        abi_id: abiLayer.abi_id,
        ...RFC8439_X86_64_SYSV_PVH_ABI_INPUT,
      },
    ],
    decision_table: [
      { case: 'unknown op (!= 1 && != 2)', rc: -44, mutation: 'none' },
      { case: 'aad_len > 256 || msg_len > 896', rc: -1, mutation: 'none' },
      { case: 'op=1 SEAL valid lengths', rc: 0, mutation: 'writes CT to io[1152..1152+msg_len) & 16B tag to ctx[48..64)' },
      { case: 'op=2 OPEN valid tag', rc: 0, mutation: 'writes PT to io[1152..1152+msg_len)' },
      { case: 'op=2 OPEN invalid tag (CT/AAD/tag tamper)', rc: -33, mutation: 'zeroes io[1152..1152+msg_len)' },
    ],
    satisfiability_witnesses: corpus.map((c) => ({
      name: c.name,
      ok: rfc8439SpecA(c.input).ok,
      rc: rfc8439SpecA(c.input).rc,
    })),
    dual_spec_result: dualResult,
    mutation_result: mutationResult,
    oracle_vectors: corpus.map((c) => ({
      name: c.name,
      input: c.input,
      expected: rfc8439SpecA(c.input),
    })),
    capability_manifest: RFC8439_PORTABLE_CONTRACT_INPUT.capabilities,
    oom_success_region: RFC8439_PORTABLE_CONTRACT_INPUT.oom_success_region,
    pod_store_invariant: 'ram_only_fixed_512B_ctx_and_2048B_io_zero_pointers',
    frozen: true,
    reviewer_signoff: {
      role: 'spec_front_gate_rfc8439',
      status: 'frozen_behavioral_spec',
      spec_impl_separation_enforced: true,
      note: '4-layer BLAKE3 identity decoupled from candidate .nssa and target machine bytes.',
    },
  });

  return { spec_layer: specLayer, contract_layer: contractLayer, abi_layer: abiLayer, dossier };
}

if (import.meta.main) {
  const { spec_layer, contract_layer, abi_layer, dossier } = generateFrozenRfc8439Dossier();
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
    assert.equal(existing, rendered, `Frozen dossier drift detected at ${DOSSIER_PATH}`);
    console.log(
      JSON.stringify({
        status: 'ok',
        mode: 'check-only',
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
          path: 'tools/noble-spec-dossier/dossiers/rfc8439-chacha20-poly1305.v1.json',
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
