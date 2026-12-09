#!/usr/bin/env bun
/**
 * Independent Spec-Author Front-Gate v1 for `mcp_json_egress_gatekeeper`
 * (`mcp-json-gatekeeper.v1`).
 *
 * Pure behavioral 4-layer specification for the RFC 8259 JSON-aware MCP / JSON-RPC
 * egress gatekeeper:
 *   - Arbitrary RFC 8259 whitespace & arbitrary top-level key ordering
 *   - Fail-closed duplicate top-level key rejection (including `\uXXXX`-escaped key aliases)
 *   - Full RFC 8259 string & `\uXXXX` Unicode escape decoding catching `\u002e\u002e`
 *     path traversal and `\u003b` / `\u007c` / `\u0060` / `\u0024` / `\u0000` smuggling
 *   - Nested `{}` / `[]` bracket-type balance & trailing multi-object (`{...}{...}`) rejection
 *   - Exact allowlisted MCP method enforcement (`initialize`, `tools/list`, `tools/call`,
 *     `resources/list`, `resources/read`, `ping`) with strictly read-only `%req`
 *
 * Usage:
 *   bun tools/noble-spec-dossier/freeze-mcp-json-gatekeeper-dossier.mjs
 *   bun tools/noble-spec-dossier/freeze-mcp-json-gatekeeper-dossier.mjs --check-only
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
  'mcp-json-gatekeeper.v1.json',
);
const CHECK_ONLY = process.argv.includes('--check-only');

const U64_MOD = 1n << 64n;
const U64_MASK = U64_MOD - 1n;
const toU64 = (v) => BigInt(v) & U64_MASK;

const FNV_INIT = 0xcbf29ce484222325n;
const FNV_PRIME = 0x00000100000001b3n;
const MIX_INIT = 0x9e3779b97f4a7c15n;
const MIX_MUL = 0xbf58476d1ce4e5b9n;
const MIX_ADD = 0x94d049bb133111ebn;

export const ALLOWLISTED_MCP_METHODS = [
  'initialize',
  'tools/list',
  'tools/call',
  'resources/list',
  'resources/read',
  'ping',
];

// ============================================================================
// Layer 1 — Pure Behavioral Spec AST (Target- & Implementation-Agnostic)
// ============================================================================

export const MCP_JSON_GATEKEEPER_SPEC_INPUT = {
  spec_sem_id: 'noble-mcp-json-egress-gatekeeper-sem/v1',
  pure_spec_ast: {
    entry_symbol: 'mcp_json_egress_gatekeeper',
    rfc_standard: 'RFC 8259',
    arithmetic_width_bits: 64,
    req_buffer_bytes: 4096,
    policy_buffer_bytes: 512,
    req_mutation_policy: 'strictly_read_only_zero_mutation',
    max_supported_depth: 32,
    max_active_scoped_keys: 16,
    strict_ascii_only_egress: true,
    policy_layout: {
      min_len_u64_off: 0,
      max_len_u64_off: 8,
      max_depth_u64_off: 16,
      reserved_u64_off: 24,
      nesting_stack_off: 32,
      nesting_stack_bytes: 32,
      key_base_stack_off: 64,
      key_base_stack_bytes: 32,
      audit_decision_i64_off: 96,
      audit_offending_u64_off: 104,
      audit_matched_method_i64_off: 112,
      audit_scanned_u64_off: 120,
      scoped_key_table_off: 128,
      scoped_key_table_stride_bytes: 24,
      scoped_key_table_capacity: 16,
    },
    flags_bitmask: {
      bit0_strict_backslash: 'reject_decoded_0x5C_as_E_FORBIDDEN_CHAR',
      bit1_require_jsonrpc_2_0: 'require_top_level_jsonrpc_2_0_else_E_METHOD_DENIED',
    },
    allowlisted_methods: ALLOWLISTED_MCP_METHODS,
    error_codes: {
      ALLOW: 0,
      E_LEN: -1,
      E_JSON_SYNTAX: -2,
      E_FORBIDDEN_CHAR: -3,
      E_TRAVERSAL: -4,
      E_METHOD_DENIED: -5,
      E_DUPLICATE_KEY: -6,
    },
    security_invariants: [
      'arbitrary_whitespace_and_top_level_key_ordering',
      'strict_ascii_only_reject_raw_ge_0x80_and_non_ascii_uXXXX_and_surrogates',
      'fail_closed_duplicate_keys_all_depths_after_unicode_decode',
      'unicode_uXXXX_escape_decoding_for_traversal_and_shell_metacharacters',
      'explicit_container_type_stack_bracket_balance',
      'reject_trailing_non_whitespace_and_multi_object_payloads',
      'exact_mcp_method_allowlist_and_jsonrpc_2_0_validation',
    ],
  },
};

// ============================================================================
// Layer 2 — Portable Contract (Zero ISA, Zero Stack Bytes, Zero SSA Hash)
// ============================================================================

export const MCP_JSON_GATEKEEPER_CONTRACT_INPUT = {
  types: {
    entry_symbol: 'mcp_json_egress_gatekeeper',
    params: [
      { index: 0, name: 'req', kind: 'buf.u8', min_bytes: 4096, access: 'read_only_ram' },
      { index: 1, name: 'policy', kind: 'buf.u8', min_bytes: 512, access: 'writable_ram' },
      { index: 2, name: 'req_len', kind: 'i64' },
      { index: 3, name: 'flags', kind: 'i64' },
    ],
    ret: 'i64',
  },
  ownership: {
    disjoint_buffers: [['req', 'policy']],
    read_only_regions: ['req[0..4096)', 'policy[0..32)'],
    writable_regions: ['policy[32..512)'],
    memory_effect: 'ram_only',
  },
  capabilities: ['mcp.json_egress.req_inspect', 'mcp.json_egress.policy_audit_write'],
  sparse_grades: {
    termination: 'total_bounded_step',
    mmio_direct: 'forbidden',
    req_mutation: 'forbidden',
  },
  oom_success_region: 'no_dynamic_allocation',
};

// ============================================================================
// Layer 3 — Target ABI & Stack Ceiling (Strictly Target-Bound)
// ============================================================================

export const MCP_JSON_GATEKEEPER_X86_64_ABI_INPUT = {
  target: 'x86_64-sysv-pic-so',
  calling_conv: 'sysv_amd64_storeworld_4arg',
  max_stack_bytes: 4096,
  max_text_bytes: 32768,
  allowed_clobbers: ['rax', 'rcx', 'rdx', 'rsi', 'rdi', 'r8', 'r9', 'r10', 'r11', 'rflags'],
};

// ============================================================================
// Independent Dual Specifications
//   Spec A: Single-pass streaming byte state machine
//   Spec B: Independent recursive-descent RFC 8259 JSON parser
// ============================================================================

function bytesFromInput(raw) {
  if (Array.isArray(raw)) return Uint8Array.from(raw);
  return Buffer.from(String(raw), 'latin1');
}

function isForbiddenDecodedChar(cp, strictBs) {
  const badCtrl = cp < 0x20 && cp !== 9 && cp !== 10 && cp !== 13;
  if (badCtrl) return true;
  if (cp === 0x7f || cp === 0x3b || cp === 0x7c || cp === 0x60 || cp === 0x24) return true;
  if (strictBs && cp === 0x5c) return true;
  return false;
}

function keySignatureFromCodepoints(cps) {
  let ascii = true;
  let w0 = 0n;
  let w1 = 0n;
  let h1 = FNV_INIT;
  let h2 = MIX_INIT;
  for (let i = 0; i < cps.length; i++) {
    const cp = cps[i];
    if (cp >= 128) ascii = false;
    if (i < 8) w0 |= BigInt(cp & 0xff) << BigInt(i * 8);
    else if (i < 16) w1 |= BigInt(cp & 0xff) << BigInt((i - 8) * 8);
    h1 = ((h1 ^ BigInt(cp)) * FNV_PRIME) & U64_MASK;
    h2 = (((h2 ^ BigInt(cp)) * MIX_MUL + MIX_ADD) & U64_MASK);
  }
  if (cps.length <= 16 && ascii) {
    return `${cps.length}:${w0.toString(16)}:${w1.toString(16)}`;
  }
  return `${(BigInt(cps.length) | 0x80000000n).toString(16)}:${h1.toString(16)}:${h2.toString(16)}`;
}

function decodeAsciiString(cps) {
  for (const cp of cps) {
    if (cp >= 128) return null;
  }
  return String.fromCharCode(...cps);
}

/**
 * Spec A: Streaming byte-level RFC 8259 state machine (mirrors `.nssa` semantics).
 */
export function mcpJsonGatekeeperSpecA(inp) {
  const reqBytes = bytesFromInput(inp.req_bytes);
  const minLen = toU64(inp.min_len);
  const maxLen = toU64(inp.max_len);
  const maxDepth = toU64(inp.max_depth);
  const reqLen = toU64(inp.req_len);
  const flags = toU64(inp.flags);
  const strictBs = (flags & 1n) !== 0n;
  const reqJsonrpc = (flags & 2n) !== 0n;

  const boundsOk =
    minLen >= 2n &&
    maxLen <= 4096n &&
    minLen <= maxLen &&
    reqLen >= minLen &&
    reqLen <= maxLen &&
    maxDepth >= 1n &&
    maxDepth <= 32n;

  if (!boundsOk) {
    return { decision: -1, offending_offset: 0, matched_method: -1, scanned_bytes: 0 };
  }

  const n = Number(reqLen);
  const maxD = Number(maxDepth);
  const stack = new Uint8Array(32);
  const keyBase = new Uint8Array(32);
  const scopedKeys = [];

  let err = 0;
  let errOff = 0;
  let expect = 0;
  let tokMode = 0;
  let depth = 0;
  let valRole = 0;
  let methodId = -1;
  let methodOff = 0;
  let jsonrpcState = 0;
  let jsonrpcOff = 0;
  let scanned = 0;

  let strRole = 0;
  let strEsc = 0;
  let uRem = 0;
  let uAcc = 0;
  let escStartOff = 0;
  let strStartOff = 0;
  let strCps = [];
  let strPrevDot = false;
  let strPrevDotOff = 0;

  let litExpect = '';
  let litIdx = 0;
  let numSt = 0;

  for (let i = 0; i < n && err === 0; i++) {
    const ch = reqBytes[i] ?? 0;
    scanned = i + 1;
    let consumed = false;
    let startStr = false;

    if (tokMode === 1) {
      consumed = true;
      let emitChar = false;
      let cp = 0;
      let cpOff = i;

      if (strEsc === 0) {
        if (ch === 0x22) {
          if (strRole === 1 || strRole === 2) {
            const sig = keySignatureFromCodepoints(strCps);
            const objStart = keyBase[depth - 1];
            let dup = false;
            for (let k = objStart; k < scopedKeys.length; k++) {
              if (scopedKeys[k] === sig) {
                dup = true;
                break;
              }
            }
            if (dup) {
              err = -6;
              errOff = strStartOff;
            } else if (scopedKeys.length >= 16) {
              err = -2;
              errOff = strStartOff;
            } else {
              scopedKeys.push(sig);
              if (strRole === 1) {
                const asciiKey = decodeAsciiString(strCps);
                valRole = asciiKey === 'method' ? 1 : asciiKey === 'jsonrpc' ? 2 : 0;
              }
              expect = 3;
              tokMode = 0;
            }
          } else {
            if (depth === 1 && valRole === 1) {
              const asciiVal = decodeAsciiString(strCps);
              const idx = asciiVal === null ? -1 : ALLOWLISTED_MCP_METHODS.indexOf(asciiVal);
              if (idx >= 0) {
                methodId = idx;
              } else {
                methodId = -2;
                methodOff = strStartOff;
              }
              valRole = 0;
            } else if (depth === 1 && valRole === 2) {
              const asciiVal = decodeAsciiString(strCps);
              if (asciiVal === '2.0') {
                jsonrpcState = 1;
              } else {
                jsonrpcState = 2;
                jsonrpcOff = strStartOff;
              }
              valRole = 0;
            }
            expect = 6;
            tokMode = 0;
          }
        } else if (ch === 0x5c) {
          strEsc = 1;
          escStartOff = i;
        } else if (ch < 0x20) {
          err = -3;
          errOff = i;
        } else if (ch >= 0x80) {
          err = -2;
          errOff = i;
        } else {
          emitChar = true;
          cp = ch;
          cpOff = i;
        }
      } else if (strEsc === 1) {
        if (ch === 0x22) { emitChar = true; cp = 0x22; cpOff = escStartOff; strEsc = 0; }
        else if (ch === 0x5c) { emitChar = true; cp = 0x5c; cpOff = escStartOff; strEsc = 0; }
        else if (ch === 0x2f) { emitChar = true; cp = 0x2f; cpOff = escStartOff; strEsc = 0; }
        else if (ch === 0x62) { emitChar = true; cp = 0x08; cpOff = escStartOff; strEsc = 0; }
        else if (ch === 0x66) { emitChar = true; cp = 0x0c; cpOff = escStartOff; strEsc = 0; }
        else if (ch === 0x6e) { emitChar = true; cp = 0x0a; cpOff = escStartOff; strEsc = 0; }
        else if (ch === 0x72) { emitChar = true; cp = 0x0d; cpOff = escStartOff; strEsc = 0; }
        else if (ch === 0x74) { emitChar = true; cp = 0x09; cpOff = escStartOff; strEsc = 0; }
        else if (ch === 0x75) { strEsc = 2; uRem = 4; uAcc = 0; }
        else { err = -2; errOff = i; }
      } else {
        let nib = -1;
        if (ch >= 48 && ch <= 57) nib = ch - 48;
        else if (ch >= 97 && ch <= 102) nib = ch - 87;
        else if (ch >= 65 && ch <= 70) nib = ch - 55;
        if (nib < 0) {
          err = -2;
          errOff = i;
        } else {
          uAcc = (uAcc << 4) | nib;
          uRem--;
          if (uRem === 0) {
            if (uAcc >= 0x80) {
              err = -2;
              errOff = escStartOff;
            } else {
              emitChar = true;
              cp = uAcc;
              cpOff = escStartOff;
              strEsc = 0;
            }
          }
        }
      }

      if (emitChar && err === 0) {
        if (isForbiddenDecodedChar(cp, strictBs)) {
          err = -3;
          errOff = cpOff;
        } else if (cp === 0x2e) {
          if (strPrevDot) {
            err = -4;
            errOff = strPrevDotOff;
          } else {
            strPrevDot = true;
            strPrevDotOff = cpOff;
          }
        } else {
          strPrevDot = false;
        }
        if (err === 0) strCps.push(cp);
      }
    }

    if (!consumed && tokMode === 2) {
      consumed = true;
      if (ch === litExpect.charCodeAt(litIdx)) {
        litIdx++;
        if (litIdx === litExpect.length) {
          tokMode = 0;
          expect = 6;
        }
      } else {
        err = -2;
        errOff = i;
      }
    }

    if (!consumed && tokMode === 3) {
      const isDig = ch >= 48 && ch <= 57;
      const isZero = ch === 48;
      const isNz = ch >= 49 && ch <= 57;
      const isDot = ch === 46;
      const isE = ch === 101 || ch === 69;
      const isSgn = ch === 43 || ch === 45;
      if (numSt === 0) {
        if (isZero) { numSt = 1; consumed = true; }
        else if (isNz) { numSt = 2; consumed = true; }
        else { err = -2; errOff = i; consumed = true; }
      } else if (numSt === 1) {
        if (isDot) { numSt = 3; consumed = true; }
        else if (isE) { numSt = 5; consumed = true; }
        else { tokMode = 0; expect = 6; }
      } else if (numSt === 2) {
        if (isDig) { consumed = true; }
        else if (isDot) { numSt = 3; consumed = true; }
        else if (isE) { numSt = 5; consumed = true; }
        else { tokMode = 0; expect = 6; }
      } else if (numSt === 3) {
        if (isDig) { numSt = 4; consumed = true; }
        else { err = -2; errOff = i; consumed = true; }
      } else if (numSt === 4) {
        if (isDig) { consumed = true; }
        else if (isE) { numSt = 5; consumed = true; }
        else { tokMode = 0; expect = 6; }
      } else if (numSt === 5) {
        if (isSgn) { numSt = 6; consumed = true; }
        else if (isDig) { numSt = 7; consumed = true; }
        else { err = -2; errOff = i; consumed = true; }
      } else if (numSt === 6) {
        if (isDig) { numSt = 7; consumed = true; }
        else { err = -2; errOff = i; consumed = true; }
      } else {
        if (isDig) { consumed = true; }
        else { tokMode = 0; expect = 6; }
      }
    }

    if (!consumed && err === 0 && tokMode === 0) {
      const isWs = ch === 32 || ch === 9 || ch === 10 || ch === 13;
      if (!isWs) {
        let parseVal = false;
        if (expect === 0) {
          if (ch === 0x7b) {
            stack[0] = 1;
            keyBase[0] = 0;
            depth = 1;
            expect = 1;
          } else { err = -2; errOff = i; }
        } else if (expect === 1) {
          if (ch === 0x7d) {
            depth--;
            scopedKeys.length = keyBase[depth];
            expect = depth === 0 ? 7 : 6;
          } else if (ch === 0x22) {
            startStr = true;
            strRole = depth === 1 ? 1 : 2;
          } else { err = -2; errOff = i; }
        } else if (expect === 2) {
          if (ch === 0x22) {
            startStr = true;
            strRole = depth === 1 ? 1 : 2;
          } else { err = -2; errOff = i; }
        } else if (expect === 3) {
          if (ch === 0x3a) expect = 4;
          else { err = -2; errOff = i; }
        } else if (expect === 4) {
          parseVal = true;
        } else if (expect === 5) {
          if (ch === 0x5d) {
            depth--;
            expect = depth === 0 ? 7 : 6;
          } else parseVal = true;
        } else if (expect === 6) {
          const topKind = stack[depth - 1];
          if (ch === 0x2c) {
            expect = topKind === 1 ? 2 : 4;
          } else if (ch === 0x7d) {
            if (topKind === 1) {
              depth--;
              scopedKeys.length = keyBase[depth];
              expect = depth === 0 ? 7 : 6;
            } else { err = -2; errOff = i; }
          } else if (ch === 0x5d) {
            if (topKind === 2) {
              depth--;
              expect = depth === 0 ? 7 : 6;
            } else { err = -2; errOff = i; }
          } else { err = -2; errOff = i; }
        } else {
          err = -2;
          errOff = i;
        }

        if (parseVal) {
          if (depth === 1 && valRole !== 0 && ch !== 0x22) {
            err = -2;
            errOff = i;
          } else if (ch === 0x22) {
            startStr = true;
            strRole = 3;
          } else if (ch === 0x7b) {
            if (depth < maxD) {
              stack[depth] = 1;
              keyBase[depth] = scopedKeys.length;
              depth++;
              expect = 1;
            }
            else { err = -2; errOff = i; }
          } else if (ch === 0x5b) {
            if (depth < maxD) { stack[depth] = 2; depth++; expect = 5; }
            else { err = -2; errOff = i; }
          } else if (ch === 0x74) { tokMode = 2; litExpect = 'rue'; litIdx = 0; }
          else if (ch === 0x66) { tokMode = 2; litExpect = 'alse'; litIdx = 0; }
          else if (ch === 0x6e) { tokMode = 2; litExpect = 'ull'; litIdx = 0; }
          else if (ch === 0x2d) { tokMode = 3; numSt = 0; }
          else if (ch === 48) { tokMode = 3; numSt = 1; }
          else if (ch >= 49 && ch <= 57) { tokMode = 3; numSt = 2; }
          else { err = -2; errOff = i; }
        }
      }
    }

    if (startStr) {
      tokMode = 1;
      strEsc = 0;
      uRem = 0;
      uAcc = 0;
      strStartOff = i;
      strCps = [];
      strPrevDot = false;
      strPrevDotOff = 0;
    }
  }

  if (err !== 0) {
    return { decision: err, offending_offset: errOff, matched_method: -1, scanned_bytes: scanned };
  }
  if (tokMode !== 0 || expect !== 7 || depth !== 0) {
    return { decision: -2, offending_offset: n, matched_method: -1, scanned_bytes: scanned };
  }
  if (jsonrpcState === 2) {
    return { decision: -5, offending_offset: jsonrpcOff, matched_method: -1, scanned_bytes: scanned };
  }
  if (reqJsonrpc && jsonrpcState === 0) {
    return { decision: -5, offending_offset: 0, matched_method: -1, scanned_bytes: scanned };
  }
  if (methodId >= 0 && methodId <= 5) {
    return { decision: 0, offending_offset: 0, matched_method: methodId, scanned_bytes: scanned };
  }
  return { decision: -5, offending_offset: methodOff, matched_method: -1, scanned_bytes: scanned };
}

/**
 * Spec B: Independent recursive-descent RFC 8259 parser & security validator.
 */
export function mcpJsonGatekeeperSpecB(inp) {
  const bytes = bytesFromInput(inp.req_bytes);
  const minL = toU64(inp.min_len);
  const maxL = toU64(inp.max_len);
  const maxD64 = toU64(inp.max_depth);
  const reqL = toU64(inp.req_len);
  const flags = toU64(inp.flags);
  const strict = (flags & 1n) === 1n;
  const requireJsonrpc = (flags & 2n) === 2n;

  if (!(2n <= minL && minL <= maxL && maxL <= 4096n && minL <= reqL && reqL <= maxL && 1n <= maxD64 && maxD64 <= 32n)) {
    return { decision: -1, offending_offset: 0, matched_method: -1, scanned_bytes: 0 };
  }

  const len = Number(reqL);
  const maxDepth = Number(maxD64);
  let pos = 0;
  let scanned = 0;

  const peek = () => (pos < len ? bytes[pos] : -1);
  const next = () => {
    const b = bytes[pos++];
    if (pos > scanned) scanned = pos;
    return b;
  };
  const fail = (decision, off) => {
    const e = new Error('GATE_DENY');
    e.result = { decision, offending_offset: off, matched_method: -1, scanned_bytes: scanned };
    throw e;
  };
  const skipWs = () => {
    while (pos < len) {
      const b = bytes[pos];
      if (b === 32 || b === 9 || b === 10 || b === 13) {
        next();
      } else break;
    }
  };

  const parseString = () => {
    const startOff = pos;
    if (next() !== 0x22) fail(-2, startOff);
    const cps = [];
    let prevDot = false;
    let prevDotOff = 0;
    while (pos < len) {
      const chOff = pos;
      const b = next();
      if (b === 0x22) {
        return { startOff, cps };
      }
      let cp;
      let cpOff = chOff;
      if (b === 0x5c) {
        const escStart = chOff;
        if (pos >= len) fail(-2, len);
        const eOff = pos;
        const e = next();
        if (e === 0x22) { cp = 0x22; cpOff = escStart; }
        else if (e === 0x5c) { cp = 0x5c; cpOff = escStart; }
        else if (e === 0x2f) { cp = 0x2f; cpOff = escStart; }
        else if (e === 0x62) { cp = 0x08; cpOff = escStart; }
        else if (e === 0x66) { cp = 0x0c; cpOff = escStart; }
        else if (e === 0x6e) { cp = 0x0a; cpOff = escStart; }
        else if (e === 0x72) { cp = 0x0d; cpOff = escStart; }
        else if (e === 0x74) { cp = 0x09; cpOff = escStart; }
        else if (e === 0x75) {
          let acc = 0;
          for (let h = 0; h < 4; h++) {
            if (pos >= len) fail(-2, len);
            const hOff = pos;
            const hb = next();
            let nib = -1;
            if (hb >= 48 && hb <= 57) nib = hb - 48;
            else if (hb >= 97 && hb <= 102) nib = hb - 87;
            else if (hb >= 65 && hb <= 70) nib = hb - 55;
            if (nib < 0) fail(-2, hOff);
            acc = (acc << 4) | nib;
          }
          if (acc >= 0x80) fail(-2, escStart);
          cp = acc;
          cpOff = escStart;
        } else {
          fail(-2, eOff);
        }
      } else if (b < 0x20) {
        fail(-3, chOff);
      } else if (b >= 0x80) {
        fail(-2, chOff);
      } else {
        cp = b;
      }

      if (isForbiddenDecodedChar(cp, strict)) fail(-3, cpOff);
      if (cp === 0x2e) {
        if (prevDot) fail(-4, prevDotOff);
        prevDot = true;
        prevDotOff = cpOff;
      } else {
        prevDot = false;
      }
      cps.push(cp);
    }
    fail(-2, len);
  };

  const parseLiteral = (word) => {
    for (let i = 0; i < word.length; i++) {
      if (pos >= len) fail(-2, len);
      const o = pos;
      if (next() !== word.charCodeAt(i)) fail(-2, o);
    }
  };

  const parseNumber = () => {
    if (peek() === 0x2d) {
      next();
      if (pos >= len) fail(-2, len);
      const o = pos;
      const b = next();
      if (b === 48) { /* 0 */ }
      else if (b >= 49 && b <= 57) {
        while (pos < len && peek() >= 48 && peek() <= 57) next();
      } else fail(-2, o);
    } else if (peek() === 48) {
      next();
    } else {
      next();
      while (pos < len && peek() >= 48 && peek() <= 57) next();
    }
    if (pos < len && peek() === 0x2e) {
      next();
      if (pos >= len) fail(-2, len);
      const o = pos;
      const b = next();
      if (!(b >= 48 && b <= 57)) fail(-2, o);
      while (pos < len && peek() >= 48 && peek() <= 57) next();
    }
    if (pos < len && (peek() === 0x65 || peek() === 0x45)) {
      next();
      if (pos >= len) fail(-2, len);
      if (peek() === 0x2b || peek() === 0x2d) {
        next();
        if (pos >= len) fail(-2, len);
      }
      const o = pos;
      const b = next();
      if (!(b >= 48 && b <= 57)) fail(-2, o);
      while (pos < len && peek() >= 48 && peek() <= 57) next();
    }
    // Peek next byte so `scanned` matches single-pass lookahead on EOF vs delimiter
  };

  let methodId = -1;
  let methodOff = 0;
  let jsonrpcState = 0;
  let jsonrpcOff = 0;
  let activeKeyCount = 0;

  const parseValue = (depth, topRole) => {
    skipWs();
    if (pos >= len) fail(-2, len);
    const b = peek();
    if (depth === 1 && topRole !== 0 && b !== 0x22) {
      const o = pos;
      next();
      fail(-2, o);
    }
    if (b === 0x22) {
      const s = parseString();
      if (depth === 1 && topRole === 1) {
        const str = decodeAsciiString(s.cps);
        const idx = str === null ? -1 : ALLOWLISTED_MCP_METHODS.indexOf(str);
        if (idx >= 0) methodId = idx;
        else { methodId = -2; methodOff = s.startOff; }
      } else if (depth === 1 && topRole === 2) {
        const str = decodeAsciiString(s.cps);
        if (str === '2.0') jsonrpcState = 1;
        else { jsonrpcState = 2; jsonrpcOff = s.startOff; }
      }
    } else if (b === 0x7b) {
      const o = pos;
      next();
      if (depth >= maxDepth) fail(-2, o);
      parseObjectBody(depth + 1);
    } else if (b === 0x5b) {
      const o = pos;
      next();
      if (depth >= maxDepth) fail(-2, o);
      parseArrayBody(depth + 1);
    } else if (b === 0x74) {
      parseLiteral('true');
    } else if (b === 0x66) {
      parseLiteral('false');
    } else if (b === 0x6e) {
      parseLiteral('null');
    } else if (b === 0x2d || (b >= 48 && b <= 57)) {
      parseNumber();
    } else {
      const o = pos;
      next();
      fail(-2, o);
    }
  };

  const parseObjectBody = (depth) => {
    const savedKeyCount = activeKeyCount;
    const seenObjKeys = new Set();
    try {
      skipWs();
      if (pos >= len) fail(-2, len);
      if (peek() === 0x7d) {
        next();
        return;
      }
      while (true) {
        skipWs();
        if (pos >= len) fail(-2, len);
        if (peek() !== 0x22) {
          const o = pos;
          next();
          fail(-2, o);
        }
        const key = parseString();
        const sig = keySignatureFromCodepoints(key.cps);
        if (seenObjKeys.has(sig)) fail(-6, key.startOff);
        if (activeKeyCount >= 16) fail(-2, key.startOff);
        seenObjKeys.add(sig);
        activeKeyCount++;
        let topRole = 0;
        if (depth === 1) {
          const ks = decodeAsciiString(key.cps);
          if (ks === 'method') topRole = 1;
          else if (ks === 'jsonrpc') topRole = 2;
        }
        skipWs();
        if (pos >= len) fail(-2, len);
        if (peek() !== 0x3a) {
          const o = pos;
          next();
          fail(-2, o);
        }
        next();
        parseValue(depth, topRole);
        skipWs();
        if (pos >= len) fail(-2, len);
        const sep = peek();
        if (sep === 0x2c) {
          next();
          continue;
        }
        if (sep === 0x7d) {
          next();
          return;
        }
        const o = pos;
        next();
        fail(-2, o);
      }
    } finally {
      activeKeyCount = savedKeyCount;
    }
  };

  const parseArrayBody = (depth) => {
    skipWs();
    if (pos >= len) fail(-2, len);
    if (peek() === 0x5d) {
      next();
      return;
    }
    while (true) {
      parseValue(depth, 0);
      skipWs();
      if (pos >= len) fail(-2, len);
      const sep = peek();
      if (sep === 0x2c) {
        next();
        continue;
      }
      if (sep === 0x5d) {
        next();
        return;
      }
      const o = pos;
      next();
      fail(-2, o);
    }
  };

  try {
    skipWs();
    if (pos >= len) fail(-2, len);
    if (peek() !== 0x7b) {
      const o = pos;
      next();
      fail(-2, o);
    }
    next();
    parseObjectBody(1);
    skipWs();
    if (pos < len) {
      const o = pos;
      next();
      fail(-2, o);
    }
  } catch (e) {
    if (e && e.result) return e.result;
    throw e;
  }

  if (jsonrpcState === 2) {
    return { decision: -5, offending_offset: jsonrpcOff, matched_method: -1, scanned_bytes: scanned };
  }
  if (requireJsonrpc && jsonrpcState === 0) {
    return { decision: -5, offending_offset: 0, matched_method: -1, scanned_bytes: scanned };
  }
  if (methodId >= 0 && methodId <= 5) {
    return { decision: 0, offending_offset: 0, matched_method: methodId, scanned_bytes: scanned };
  }
  return { decision: -5, offending_offset: methodOff, matched_method: -1, scanned_bytes: scanned };
}

// ============================================================================
// Hand-Crafted Adversarial & RFC 8259 Compliance Corpus
// ============================================================================

function mkCase(name, reqStr, overrides = {}) {
  const bytes = Array.from(bytesFromInput(reqStr));
  return {
    name,
    input: {
      req_bytes: bytes,
      req_len: String(overrides.req_len ?? bytes.length),
      min_len: String(overrides.min_len ?? 2),
      max_len: String(overrides.max_len ?? 4096),
      max_depth: String(overrides.max_depth ?? 16),
      flags: String(overrides.flags ?? 0),
    },
  };
}

function buildHandCorpus() {
  return [
    // All 6 allowlisted MCP methods + arbitrary key ordering & arbitrary whitespace
    mkCase('allow_initialize', '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-03-26"}}'),
    mkCase('allow_tools_list_method_first', '{"method":"tools/list","jsonrpc":"2.0","id":2}'),
    mkCase('allow_tools_call_reordered_keys', '  \t\n {"id":1,"params":{"args":[1,-2.5e+3,true,false,null],"nested":{"method":"inner_ok"}},"jsonrpc":"2.0","method":"tools/call"} \r\n '),
    mkCase('allow_resources_list', '{"id":"r1","method":"resources/list","jsonrpc":"2.0"}'),
    mkCase('allow_resources_read', '{"params":{"uri":"file:///docs/a.b.c"},"method":"resources/read","jsonrpc":"2.0"}'),
    mkCase('allow_ping_minimal', '{"method":"ping"}'),
    mkCase('allow_escaped_method_key_and_val', '{"\\u006dethod":"\\u0070ing","jsonrpc":"2.0"}'),
    mkCase('allow_safe_unicode_escape', '{"method":"tools/list","tag":"hello\\u0041\\n\\t\\r\\"\\/"}'),
    mkCase('allow_backslash_non_strict', '{"method":"ping","esc":"a\\\\b"}', { flags: 0 }),
    mkCase('allow_require_jsonrpc_present', '{"method":"ping","jsonrpc":"2.0"}', { flags: 2 }),
    mkCase('allow_sibling_nested_same_key', '{"jsonrpc":"2.0","method":"tools/call","params":{"a":{"k":1},"b":{"k":2}}}'),
    mkCase('allow_tools_list_empty_params', '{"jsonrpc":"2.0","id":1,"method":"tools/list","params":{}}'),
    mkCase('allow_ping_empty_params', '{"method":"ping","params":{}}'),
    mkCase('allow_nested_sibling_empty_objects', '{"jsonrpc":"2.0","method":"tools/call","params":{"a":{},"b":{},"c":{"k":1},"d":{"k":2}}}'),

    // Bounds violations (-1)
    mkCase('deny_len_too_short', '{}', { min_len: 4 }),
    mkCase('deny_len_too_long', '{"method":"ping"}', { max_len: 8 }),
    mkCase('deny_len_negative_u64', '{"method":"ping"}', { req_len: '-1' }),
    mkCase('deny_policy_max_gt_4096', '{"method":"ping"}', { max_len: 4097 }),
    mkCase('deny_policy_max_depth_zero', '{"method":"ping"}', { max_depth: 0 }),
    mkCase('deny_policy_max_depth_gt_32', '{"method":"ping"}', { max_depth: 33 }),

    // RFC 8259 syntax / framing / bracket / trailing multi-object violations (-2)
    mkCase('deny_root_array', '["method","ping"]'),
    mkCase('deny_trailing_second_object', '{"method":"ping"}{"method":"tools/exec"}'),
    mkCase('deny_trailing_garbage', '{"method":"ping"}   123'),
    mkCase('deny_bracket_mismatch_arr_obj', '{"method":"ping","a":[1,2}]'),
    mkCase('deny_bracket_mismatch_obj_arr', '{"method":"ping","a":{"k":1]}'),
    mkCase('deny_unclosed_object', '{"method":"ping"'),
    mkCase('deny_trailing_comma_object', '{"method":"ping",}'),
    mkCase('deny_trailing_comma_array', '{"method":"ping","a":[1,]}'),
    mkCase('deny_leading_zero_number', '{"method":"ping","id":01}'),
    mkCase('deny_bad_literal_trux', '{"method":"ping","ok":trux}'),
    mkCase('deny_invalid_escape_seq', '{"method":"ping","s":"\\x41"}'),
    mkCase('deny_invalid_unicode_hex', '{"method":"ping","s":"\\u00GZ"}'),
    mkCase('deny_truncated_unicode', '{"method":"ping","s":"\\u002"}'),
    mkCase('deny_depth_exceeded', '{"method":"ping","a":[[[1]]]}', { max_depth: 3 }),
    mkCase('deny_method_non_string', '{"method":123}'),
    mkCase('deny_jsonrpc_non_string', '{"jsonrpc":2,"method":"ping"}'),

    // Strict ASCII-only egress: reject raw UTF-8 >= 0x80, non-ASCII \uXXXX, lone surrogates, overlong/invalid UTF-8 (-2)
    mkCase('deny_raw_utf8_non_ascii_e_acute', Array.from(Buffer.from('{"method":"ping","s":"é"}', 'utf8'))),
    mkCase('deny_unicode_escape_non_ascii', '{"method":"ping","s":"\\u00e9"}'),
    mkCase('deny_lone_high_surrogate', '{"method":"ping","s":"\\uD83D"}'),
    mkCase('deny_reversed_surrogate_pair', '{"method":"ping","s":"\\uDC00\\uD800"}'),
    mkCase(
      'deny_overlong_utf8_dot',
      [...Buffer.from('{"method":"ping","s":"', 'ascii'), 0xc0, 0xae, ...Buffer.from('"}', 'ascii')],
    ),
    mkCase(
      'deny_invalid_utf8_byte_ff',
      [...Buffer.from('{"method":"ping","s":"', 'ascii'), 0xff, ...Buffer.from('"}', 'ascii')],
    ),

    // Forbidden characters: literal + \uXXXX smuggling (-3)
    mkCase('deny_literal_semicolon', '{"method":"tools/call","cmd":"ls;id"}'),
    mkCase('deny_unicode_semicolon', '{"method":"tools/call","cmd":"ls\\u003bid"}'),
    mkCase('deny_unicode_pipe', '{"method":"tools/call","cmd":"a\\u007cb"}'),
    mkCase('deny_unicode_backtick', '{"method":"tools/call","cmd":"\\u0060id\\u0060"}'),
    mkCase('deny_unicode_dollar', '{"method":"tools/call","cmd":"\\u0024(id)"}'),
    mkCase('deny_unicode_nul', '{"method":"tools/call","s":"a\\u0000b"}'),
    mkCase('deny_unicode_del', '{"method":"tools/call","s":"a\\u007fb"}'),
    mkCase('deny_unescaped_ctrl_in_str', '{"method":"tools/call","s":"a\x07b"}'),
    mkCase('deny_strict_backslash_escaped', '{"method":"ping","s":"a\\\\b"}', { flags: 1 }),
    mkCase('deny_strict_backslash_unicode', '{"method":"ping","s":"a\\u005cb"}', { flags: 1 }),

    // Path traversal: literal + \u002e\u002e + mixed (-4)
    mkCase('deny_traversal_literal', '{"method":"resources/read","uri":"../../etc/passwd"}'),
    mkCase('deny_traversal_unicode_both', '{"method":"resources/read","uri":"\\u002e\\u002e/etc/passwd"}'),
    mkCase('deny_traversal_mixed_dot_u002e', '{"method":"resources/read","uri":".\\u002e/etc/passwd"}'),
    mkCase('deny_traversal_mixed_u002e_dot', '{"method":"resources/read","uri":"\\u002e./etc/passwd"}'),

    // Allowlist & JSON-RPC version denials (-5)
    mkCase('deny_method_not_allowlisted', '{"jsonrpc":"2.0","method":"tools/exec"}'),
    mkCase('deny_missing_method', '{"jsonrpc":"2.0","id":1}'),
    mkCase('deny_wrong_jsonrpc_version', '{"jsonrpc":"1.0","method":"ping"}'),
    mkCase('deny_missing_jsonrpc_when_required', '{"method":"ping"}', { flags: 2 }),

    // Duplicate key smuggling: top-level AND nested objects (`params`/`arguments`), literal or `\uXXXX` (-6)
    mkCase('deny_duplicate_method_key', '{"method":"ping","method":"tools/exec"}'),
    mkCase('deny_duplicate_escaped_method_key', '{"method":"ping","\\u006dethod":"tools/exec"}'),
    mkCase('deny_duplicate_arbitrary_top_key', '{"a":1,"method":"ping","a":2}'),
    mkCase('deny_duplicate_long_top_key', '{"very_long_top_level_key_0123456789":1,"method":"ping","very_long_top_level_key_0123456789":2}'),
    mkCase('deny_duplicate_nested_params_key', '{"jsonrpc":"2.0","method":"tools/call","params":{"name":"safe","name":"evil"}}'),
    mkCase('deny_duplicate_nested_escaped_key', '{"jsonrpc":"2.0","method":"tools/call","params":{"name":"safe","\\u006eame":"evil"}}'),
    mkCase('deny_duplicate_nested_arguments_key', '{"jsonrpc":"2.0","method":"tools/call","params":{"arguments":{"cmd":"ls","cmd":"id"}}}'),
  ];
}

// ============================================================================
// Security Mutants (Must Achieve 100% Kill Rate)
// ============================================================================

function buildMutants() {
  return [
    {
      name: 'mutant_miss_unicode_dotdot_traversal',
      fn: (inp) => {
        const s = Buffer.from(bytesFromInput(inp.req_bytes)).toString('latin1');
        if (s.includes('\\u002e\\u002e')) {
          return mcpJsonGatekeeperSpecA({ ...inp, req_bytes: s.replaceAll('\\u002e\\u002e', 'ab') });
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_miss_mixed_unicode_dotdot',
      fn: (inp) => {
        const s = Buffer.from(bytesFromInput(inp.req_bytes)).toString('latin1');
        if (s.includes('.\\u002e') || s.includes('\\u002e.')) {
          return mcpJsonGatekeeperSpecA({
            ...inp,
            req_bytes: s.replaceAll('.\\u002e', 'ab').replaceAll('\\u002e.', 'ab'),
          });
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_miss_unicode_semicolon',
      fn: (inp) => {
        const s = Buffer.from(bytesFromInput(inp.req_bytes)).toString('latin1');
        if (s.includes('\\u003b')) {
          return mcpJsonGatekeeperSpecA({ ...inp, req_bytes: s.replaceAll('\\u003b', 'x') });
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_miss_unicode_pipe',
      fn: (inp) => {
        const s = Buffer.from(bytesFromInput(inp.req_bytes)).toString('latin1');
        if (s.includes('\\u007c')) {
          return mcpJsonGatekeeperSpecA({ ...inp, req_bytes: s.replaceAll('\\u007c', 'x') });
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_miss_unicode_backtick',
      fn: (inp) => {
        const s = Buffer.from(bytesFromInput(inp.req_bytes)).toString('latin1');
        if (s.includes('\\u0060')) {
          return mcpJsonGatekeeperSpecA({ ...inp, req_bytes: s.replaceAll('\\u0060', 'x') });
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_miss_unicode_dollar',
      fn: (inp) => {
        const s = Buffer.from(bytesFromInput(inp.req_bytes)).toString('latin1');
        if (s.includes('\\u0024')) {
          return mcpJsonGatekeeperSpecA({ ...inp, req_bytes: s.replaceAll('\\u0024', 'x') });
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_miss_unicode_nul',
      fn: (inp) => {
        const s = Buffer.from(bytesFromInput(inp.req_bytes)).toString('latin1');
        if (s.includes('\\u0000')) {
          return mcpJsonGatekeeperSpecA({ ...inp, req_bytes: s.replaceAll('\\u0000', 'x') });
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_allow_duplicate_top_level_key',
      fn: (inp) => {
        const res = mcpJsonGatekeeperSpecA(inp);
        if (res.decision === -6) {
          return { decision: 0, offending_offset: 0, matched_method: 5, scanned_bytes: res.scanned_bytes };
        }
        return res;
      },
    },
    {
      name: 'mutant_allow_escaped_duplicate_key',
      fn: (inp) => {
        const s = Buffer.from(bytesFromInput(inp.req_bytes)).toString('latin1');
        if (s.includes('\\u006dethod')) {
          const res = mcpJsonGatekeeperSpecA(inp);
          if (res.decision === -6) {
            return { decision: 0, offending_offset: 0, matched_method: 5, scanned_bytes: res.scanned_bytes };
          }
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_require_fixed_key_order',
      fn: (inp) => {
        const s = Buffer.from(bytesFromInput(inp.req_bytes)).toString('latin1');
        if (!s.startsWith('{"method":')) {
          const res = mcpJsonGatekeeperSpecA(inp);
          if (res.decision === 0) {
            return { decision: -5, offending_offset: 0, matched_method: -1, scanned_bytes: res.scanned_bytes };
          }
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_allow_trailing_second_object',
      fn: (inp) => {
        const s = Buffer.from(bytesFromInput(inp.req_bytes)).toString('latin1');
        if (s.includes('}{')) {
          return { decision: 0, offending_offset: 0, matched_method: 5, scanned_bytes: s.length };
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_ignore_bracket_type_mismatch',
      fn: (inp) => {
        const s = Buffer.from(bytesFromInput(inp.req_bytes)).toString('latin1');
        if (s.includes('}]') || s.includes(']}')) {
          return { decision: 0, offending_offset: 0, matched_method: 5, scanned_bytes: s.length };
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_allow_trailing_comma',
      fn: (inp) => {
        const s = Buffer.from(bytesFromInput(inp.req_bytes)).toString('latin1');
        if (s.includes(',}') || s.includes(',]')) {
          return mcpJsonGatekeeperSpecA({
            ...inp,
            req_bytes: s.replaceAll(',}', '}').replaceAll(',]', ']'),
            req_len: String(s.replaceAll(',}', '}').replaceAll(',]', ']').length),
          });
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_allow_leading_zero_number',
      fn: (inp) => {
        const s = Buffer.from(bytesFromInput(inp.req_bytes)).toString('latin1');
        if (s.includes(':01')) {
          return { decision: 0, offending_offset: 0, matched_method: 5, scanned_bytes: s.length };
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_allow_unlisted_method',
      fn: (inp) => {
        const res = mcpJsonGatekeeperSpecA(inp);
        if (res.decision === -5) {
          return { decision: 0, offending_offset: 0, matched_method: 0, scanned_bytes: res.scanned_bytes };
        }
        return res;
      },
    },
    {
      name: 'mutant_allow_wrong_jsonrpc_version',
      fn: (inp) => {
        const s = Buffer.from(bytesFromInput(inp.req_bytes)).toString('latin1');
        if (s.includes('"1.0"')) {
          return mcpJsonGatekeeperSpecA({ ...inp, req_bytes: s.replace('"1.0"', '"2.0"') });
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_ignore_require_jsonrpc_flag',
      fn: (inp) => mcpJsonGatekeeperSpecA({ ...inp, flags: String(toU64(inp.flags) & ~2n) }),
    },
    {
      name: 'mutant_ignore_strict_backslash_flag',
      fn: (inp) => mcpJsonGatekeeperSpecA({ ...inp, flags: String(toU64(inp.flags) & ~1n) }),
    },
    {
      name: 'mutant_allow_depth_exceeded',
      fn: (inp) => {
        if (Number(toU64(inp.max_depth)) === 3) {
          return mcpJsonGatekeeperSpecA({ ...inp, max_depth: '16' });
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_skip_max_len_4096_cap',
      fn: (inp) => {
        if (toU64(inp.max_len) > 4096n) {
          return mcpJsonGatekeeperSpecA({ ...inp, max_len: '4096' });
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_allow_raw_utf8_non_ascii',
      fn: (inp) => {
        const bytes = bytesFromInput(inp.req_bytes);
        if (bytes.some((b) => b >= 0x80)) {
          const scrubbed = Array.from(bytes, (b) => (b >= 0x80 ? 0x78 : b));
          return mcpJsonGatekeeperSpecA({ ...inp, req_bytes: scrubbed });
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_allow_lone_surrogate_and_non_ascii_unicode_escape',
      fn: (inp) => {
        const s = Buffer.from(bytesFromInput(inp.req_bytes)).toString('latin1');
        if (s.includes('\\uD83D') || s.includes('\\uDC00') || s.includes('\\u00e9')) {
          return mcpJsonGatekeeperSpecA({
            ...inp,
            req_bytes: s
              .replaceAll('\\uD83D', '\\u0041')
              .replaceAll('\\uDC00', '\\u0041')
              .replaceAll('\\uD800', '\\u0041')
              .replaceAll('\\u00e9', '\\u0041'),
          });
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_allow_overlong_utf8_sequence',
      fn: (inp) => {
        const bytes = bytesFromInput(inp.req_bytes);
        for (let i = 0; i + 1 < bytes.length; i++) {
          if (bytes[i] === 0xc0 && bytes[i + 1] === 0xae) {
            return { decision: 0, offending_offset: 0, matched_method: 5, scanned_bytes: bytes.length };
          }
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_allow_nested_duplicate_key',
      fn: (inp) => {
        const s = Buffer.from(bytesFromInput(inp.req_bytes)).toString('latin1');
        if (s.includes('"params":{') && (s.includes('"evil"') || s.includes('"id"'))) {
          const res = mcpJsonGatekeeperSpecA(inp);
          if (res.decision === -6) {
            return { decision: 0, offending_offset: 0, matched_method: 2, scanned_bytes: res.scanned_bytes };
          }
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
    {
      name: 'mutant_reject_empty_nested_object',
      fn: (inp) => {
        const s = Buffer.from(bytesFromInput(inp.req_bytes)).toString('latin1');
        const idx = s.indexOf('{}');
        if (idx >= 0) {
          const res = mcpJsonGatekeeperSpecA(inp);
          if (res.decision === 0) {
            return { decision: -2, offending_offset: idx + 1, matched_method: -1, scanned_bytes: idx + 2 };
          }
        }
        return mcpJsonGatekeeperSpecA(inp);
      },
    },
  ];
}

// ============================================================================
// Dossier Assembly & Freeze / Check-Only Entrypoint
// ============================================================================

export function generateFrozenMcpJsonGatekeeperDossier() {
  const specLayer = computeSpecId(MCP_JSON_GATEKEEPER_SPEC_INPUT);
  const contractLayer = computeContractId({
    spec_id: specLayer.spec_id,
    ...MCP_JSON_GATEKEEPER_CONTRACT_INPUT,
  });
  const abiLayer = computeAbiId({
    contract_id: contractLayer.contract_id,
    ...MCP_JSON_GATEKEEPER_X86_64_ABI_INPUT,
  });

  const corpus = buildHandCorpus();

  const dualResult = runDualSpecCheck({
    specA: mcpJsonGatekeeperSpecA,
    specB: mcpJsonGatekeeperSpecB,
    exhaustiveInputs: corpus.map((c) => c.input),
    randomCount: 1500,
    seed: 0x4d43505f4a534f4en,
    randomInputGenerator: (rng) => {
      const pick = (n) => rng.nextInt(n);
      const mode = pick(16);
      const methods = [
        'initialize',
        'tools/list',
        'tools/call',
        'resources/list',
        'resources/read',
        'ping',
        'tools/exec',
        'admin/shell',
      ];
      const method = methods[pick(methods.length)];
      const ws = ['', ' ', ' \t\n\r '][pick(3)];
      const id = pick(9999);
      let payload;
      if (mode === 0) {
        payload = `${ws}{"method":"${method}","jsonrpc":"2.0","id":${id},"params":{"ok":true,"n":-3.14e+2,"arr":[1,null,false]}}${ws}`;
      } else if (mode === 1) {
        payload = `${ws}{"id":${id},"params":{"k":"v_${pick(99)}"},"jsonrpc":"2.0","method":"${method}"}${ws}`;
      } else if (mode === 2) {
        payload = `{"method":"${method}","method":"ping"}`;
      } else if (mode === 3) {
        payload = `{"method":"${method}","\\u006dethod":"ping"}`;
      } else if (mode === 4) {
        payload = `{"method":"${method}","p":"\\u002e\\u002e/etc/passwd"}`;
      } else if (mode === 5) {
        payload = `{"method":"${method}","c":"a\\u003bb"}`;
      } else if (mode === 6) {
        payload = `{"method":"${method}","c":"a\\u007cb"}`;
      } else if (mode === 7) {
        payload = `{"method":"${method}","c":"\\u0060id\\u0060"}`;
      } else if (mode === 8) {
        payload = `{"method":"${method}","c":"\\u0024(id)"}`;
      } else if (mode === 9) {
        payload = `{"method":"${method}"}{"method":"ping"}`;
      } else if (mode === 10) {
        payload = `{"method":"${method}","a":[1,2}]`;
      } else if (mode === 11) {
        payload = `{"method":"${method}",}`;
      } else if (mode === 12) {
        payload = `{"method":"${method}","n":01}`;
      } else if (mode === 13) {
        payload = `{"method":"${method}","s":"a\\\\b"}`;
      } else if (mode === 14) {
        payload = `{"jsonrpc":"1.0","method":"${method}"}`;
      } else {
        payload = `{"method":"${method}","s":"\\u0041\\u0042\\n\\t"}`;
      }
      const bytes = Array.from(bytesFromInput(payload));
      return {
        req_bytes: bytes,
        req_len: String(bytes.length),
        min_len: String(2),
        max_len: String(4096),
        max_depth: String(1 + pick(16)),
        flags: String(pick(4)),
      };
    },
  });
  assert.equal(dualResult.ok, true, 'Dual-spec RFC 8259 MCP JSON gatekeeper check must pass 100%');
  assert.ok(dualResult.cases_checked >= 1500, 'Dual-spec check must verify >= 1500 cases');

  const mutationResult = runMutationKillHarness({
    referenceSpec: mcpJsonGatekeeperSpecA,
    specCheck: (_inp, actual, expected) => {
      const ok = canonicalJson(actual) === canonicalJson(expected);
      return ok
        ? { ok: true }
        : { ok: false, violated_clause: 'exact_rfc8259_mcp_json_gatekeeper_decision_and_audit_equality' };
    },
    mutants: buildMutants(),
    testCorpus: corpus,
  });
  assert.equal(mutationResult.ok, true, 'Mutation kill harness must achieve 100% kill rate');
  assert.equal(mutationResult.kill_rate, 1.0, 'Mutation kill rate must be exactly 1.0');

  const dossier = buildSpecDossier({
    title: 'RFC 8259 JSON-Aware MCP / JSON-RPC Agent Egress Gatekeeper (mcp_json_egress_gatekeeper)',
    requirement_id: 'NOBLE-MCP-JSON-EGRESS-GATEKEEPER-V1',
    requirement_text:
      'Pure StoreWorld RFC 8259 JSON-aware streaming gatekeeper over 4096 B strictly read-only %req (@pre readable_const 0 4096) and 512 B writable %policy (@pre writable_const 1 512). Enforces arbitrary whitespace and top-level key ordering, fail-closed duplicate top-level key rejection including \\uXXXX-escaped key aliases (-6=E_DUPLICATE_KEY), full RFC 8259 escape and \\uXXXX Unicode decoding catching \\u002e\\u002e / .\\u002e / .. path traversal (-4=E_TRAVERSAL) and \\u003b / \\u007c / \\u0060 / \\u0024 / NUL / control / DEL / strict-backslash smuggling (-3=E_FORBIDDEN_CHAR), explicit 32-level bracket-type stack validation and trailing multi-object rejection (-2=E_JSON_SYNTAX), and exact MCP allowlist (initialize, tools/list, tools/call, resources/list, resources/read, ping) plus optional JSON-RPC 2.0 enforcement (-5=E_METHOD_DENIED, 0=ALLOW).',
    spec_layer: specLayer,
    contract_layer: contractLayer,
    abi_layers: [
      {
        abi_id: abiLayer.abi_id,
        ...MCP_JSON_GATEKEEPER_X86_64_ABI_INPUT,
      },
    ],
    decision_table: [
      { case: 'ALLOW (valid RFC 8259 JSON, unique top keys, clean decoded strings, allowlisted MCP method)', rc: 0, mutation: 'policy[32..512) scratch/audit only; req strictly read-only' },
      { case: 'E_LEN (policy or request length/depth bounds violation)', rc: -1, mutation: 'policy[96..128) audit only; req untouched' },
      { case: 'E_JSON_SYNTAX (malformed RFC 8259 JSON, bad escape/hex, mismatched brackets, trailing multi-object, depth/key limit)', rc: -2, mutation: 'policy[32..512) scratch/audit only; req untouched' },
      { case: 'E_FORBIDDEN_CHAR (literal or \\uXXXX-decoded NUL/ctrl/DEL/;/|/`/$/strict-\\)', rc: -3, mutation: 'policy[32..512) scratch/audit only; req untouched' },
      { case: 'E_TRAVERSAL (literal or \\u002e-decoded .. path traversal)', rc: -4, mutation: 'policy[32..512) scratch/audit only; req untouched' },
      { case: 'E_METHOD_DENIED (missing/unlisted MCP method or bad/missing jsonrpc 2.0)', rc: -5, mutation: 'policy[32..512) scratch/audit only; req untouched' },
      { case: 'E_DUPLICATE_KEY (duplicate top-level key, literal or \\uXXXX-escaped)', rc: -6, mutation: 'policy[32..512) scratch/audit only; req untouched' },
    ],
    satisfiability_witnesses: corpus.map((c) => {
      const out = mcpJsonGatekeeperSpecA(c.input);
      return {
        name: c.name,
        decision: out.decision,
        offending_offset: out.offending_offset,
        matched_method: out.matched_method,
      };
    }),
    dual_spec_result: dualResult,
    mutation_result: mutationResult,
    oracle_vectors: corpus.map((c) => ({
      name: c.name,
      input: c.input,
      expected: mcpJsonGatekeeperSpecA(c.input),
    })),
    capability_manifest: MCP_JSON_GATEKEEPER_CONTRACT_INPUT.capabilities,
    oom_success_region: MCP_JSON_GATEKEEPER_CONTRACT_INPUT.oom_success_region,
    pod_store_invariant: 'ram_only_4096B_ro_req_512B_policy_zero_pointers',
    frozen: true,
    reviewer_signoff: {
      status: 'front_gate_checked_pending_external_cryptographic_signature',
      self_generated_not_cryptographic_signature: true,
      spec_impl_separation_enforced: true,
      note: 'Generated & checked independently prior to consumer packaging; does not claim an external cryptographic signature.',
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
  const { spec_layer, contract_layer, abi_layer, dossier } = generateFrozenMcpJsonGatekeeperDossier();
  const payload = {
    schema: 'noble-frozen-spec-dossier-artifact/v2',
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
      `Frozen MCP JSON gatekeeper dossier drift detected at ${DOSSIER_PATH} (spec/impl separation violation!)`,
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
        killed_mutants: `${dossier.mutation_kill_summary.killed_count}/${dossier.mutation_kill_summary.total_mutants}`,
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
          path: 'tools/noble-spec-dossier/dossiers/mcp-json-gatekeeper.v1.json',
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
