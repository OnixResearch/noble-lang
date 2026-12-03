#!/usr/bin/env bun
/**
 * tools/noble-ebpf/ebpf-lower.mjs — Untrusted Noble-SSA -> `EM_BPF` ELF64 Compiler
 *
 * Parses canonical `.nssa` XDP packet filter source, lowers it to Linux-verifier-friendly
 * 8-byte little-endian eBPF (`bpfel`, RFC 9669) bytecode, packages a real relocatable
 * `EM_BPF` (`e_machine = 247`) ELF64 object (`.o` with `xdp` + `license` `"GPL\0"` +
 * `.symtab`/`.strtab`/`.shstrtab`), computes Noble's unverified 3-layer candidate identity
 * (`spec_id`, `contract_id`, `abi_id`, `artifact_blake3`, `verified: false`,
 * `trust_role: "untrusted_compiler_candidate"` — NEVER issuing a verified `impl_cert`),
 * and exports a faithful `bpfel` VM + ELF64 section extractor for differential testing.
 */

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  blake3Hex,
  computeSpecId,
  computeContractId,
  computeAbiId,
} from '../noble-spec-dossier/dossier.mjs';

export const MAX_STACK_BYTES = 512;
export const NUM_REGS = 11;
export const EM_BPF = 247;
export const ET_REL = 1;

export const XDP_VERDICTS = Object.freeze({
  aborted: 0,
  drop: 1,
  pass: 2,
  tx: 3,
});

export const VERDICT_NAMES = Object.freeze(['aborted', 'drop', 'pass', 'tx']);

export const LOAD_WIDTH_BYTES = Object.freeze({
  u8: 1,
  u16: 2,
  u32: 4,
  u64: 8,
});

const MASK64 = (1n << 64n) - 1n;

/* =========================================================================
 * 1. Noble-SSA XDP Parser (`*.nssa` -> `XdpProg` AST)
 * ========================================================================= */

function parseIntLiteral(tok) {
  const s = tok.trim();
  if (/^0x[0-9a-fA-F]+$/.test(s)) return Number.parseInt(s.slice(2), 16);
  if (/^[0-9]+$/.test(s)) return Number.parseInt(s, 10);
  throw new Error(`Invalid integer literal: "${tok}"`);
}

function parseSignedOrUnsignedIntLiteral(tok) {
  const s = tok.trim();
  if (/^-0x[0-9a-fA-F]+$/.test(s)) return -Number.parseInt(s.slice(3), 16);
  if (/^-[0-9]+$/.test(s)) return Number.parseInt(s, 10);
  return parseIntLiteral(s);
}

function parseVerdict(tok) {
  const s = tok.trim();
  if (s === 'xdp_aborted') return 'aborted';
  if (s === 'xdp_drop') return 'drop';
  if (s === 'xdp_pass') return 'pass';
  if (s === 'xdp_tx') return 'tx';
  throw new Error(`Unknown XDP verdict: "${tok}"`);
}

function parseCmpOp(op) {
  switch (op) {
    case '==': return 'eq';
    case '!=': return 'ne';
    case '>':  return 'gt';
    case '>=': return 'ge';
    case '<':  return 'lt';
    case '<=': return 'le';
    case '&':  return 'jset';
    default: throw new Error(`Unsupported comparison operator: "${op}"`);
  }
}

/**
 * Parse a canonical `.nssa` XDP packet filter source file into `{ funcName, prog }`.
 */
export function parseNssaXdpSource(source) {
  const rawLines = source
    .split(/\r?\n/)
    .map((line) => line.replace(/\/\/.*$/, '').trim())
    .filter((line) => line.length > 0);

  if (rawLines.length < 2) {
    throw new Error('Empty or truncated .nssa XDP source');
  }

  const headerMatch = rawLines[0].match(
    /^fn\s+([a-zA-Z_][a-zA-Z0-9_]*)\s*\(\s*pkt\s*:\s*xdp_md\s*\)\s*->\s*xdp_verdict\s*\{$/
  );
  if (!headerMatch) {
    throw new Error(`Invalid .nssa XDP function header: "${rawLines[0]}"`);
  }
  const funcName = headerMatch[1];
  if (rawLines[rawLines.length - 1] !== '}') {
    throw new Error('Missing closing "}" for .nssa XDP function');
  }

  const bodyLines = rawLines.slice(1, -1);
  const textualLoads = [];

  function parseBlock(lines, startIdx, env, provenLen) {
    const localEnv = new Map(env);
    let idx = startIdx;

    while (idx < lines.length) {
      const line = lines[idx];

      // 1. ret <verdict>
      const retMatch = line.match(/^ret\s+(xdp_(?:aborted|drop|pass|tx))$/);
      if (retMatch) {
        if (idx + 1 < lines.length) {
          throw new Error(
            `E_EBPF_UNREACHABLE_AFTER_RET: unreachable statement after ret: "${lines[idx + 1]}"`
          );
        }
        return { prog: { tag: 'ret', verdict: parseVerdict(retMatch[1]) }, nextIdx: idx + 1 };
      }

      // 2. pkt.guard_len <N>, on_short <verdict>
      const guardMatch = line.match(/^pkt\.guard_len\s+([^,]+),\s*on_short\s+(xdp_(?:aborted|drop|pass|tx))$/);
      if (guardMatch) {
        const minLen = parseIntLiteral(guardMatch[1]);
        if (!Number.isInteger(minLen) || minLen < 0 || minLen > 65535) {
          throw new Error(`Invalid pkt.guard_len bound (must be 0..65535): ${minLen}`);
        }
        const onShort = parseVerdict(guardMatch[2]);
        const rest = parseBlock(lines, idx + 1, localEnv, Math.max(provenLen, minLen));
        return {
          prog: { tag: 'guardLen', minLen, onShort, next: rest.prog },
          nextIdx: rest.nextIdx,
        };
      }

      // 3. %v = pkt.load_be.<w> <off>
      // Check dominating packet bounds guard immediately at textual load position
      // so unused or pre-guard textual loads cannot bypass guard-dominance checking.
      const loadMatch = line.match(/^%(?<dst>[a-zA-Z0-9_]+)\s*=\s*pkt\.load_be\.(?<w>u8|u16|u32|u64)\s+(?<off>.+)$/);
      if (loadMatch) {
        const { dst, w, off } = loadMatch.groups;
        const offVal = parseIntLiteral(off);
        const widthBytes = LOAD_WIDTH_BYTES[w];
        if (
          widthBytes === undefined ||
          !Number.isInteger(offVal) ||
          offVal < 0 ||
          offVal >= 32768 ||
          offVal + widthBytes > provenLen
        ) {
          throw new Error(
            `E_EBPF_UNGUARDED_LOAD: textual load %${dst} = pkt.load_be.${w} ${offVal} requires ${offVal + (widthBytes ?? 0)} bytes, but only ${provenLen} bytes are proven by dominating pkt.guard_len`
          );
        }
        textualLoads.push({ dst, width: w, off: offVal, provenLen });
        localEnv.set(dst, { tag: 'loadBe', width: w, off: offVal });
        idx += 1;
        continue;
      }

      // 4. %v = u64.rsh %src, <shift>
      // Validate 64-bit shift bounds [0, 63] immediately at textual definition position
      // so dead/unused out-of-range shifts fail closed at parse time.
      const rshMatch = line.match(/^%(?<dst>[a-zA-Z0-9_]+)\s*=\s*u64\.rsh\s+%(?<src>[a-zA-Z0-9_]+)\s*,\s*(?<imm>.+)$/);
      if (rshMatch) {
        const { dst, src, imm } = rshMatch.groups;
        if (!localEnv.has(src)) throw new Error(`Undefined SSA value %${src}`);
        const shiftVal = parseSignedOrUnsignedIntLiteral(imm);
        if (!Number.isSafeInteger(shiftVal) || shiftVal < 0 || shiftVal >= 64) {
          throw new Error(
            `E_EBPF_INVALID_SHIFT_OR_MASK: u64.rsh shift amount ${shiftVal} for %${dst} is outside valid 64-bit bounds [0, 63]`
          );
        }
        localEnv.set(dst, { tag: 'rshImm', expr: localEnv.get(src), shift: shiftVal });
        idx += 1;
        continue;
      }

      // 5. %v = u64.and %src, <mask>
      // Validate non-negative signed-32-bit mask bounds [0, 2147483647] immediately at
      // textual definition position so dead/unused out-of-range masks fail closed at parse time.
      const andMatch = line.match(/^%(?<dst>[a-zA-Z0-9_]+)\s*=\s*u64\.and\s+%(?<src>[a-zA-Z0-9_]+)\s*,\s*(?<imm>.+)$/);
      if (andMatch) {
        const { dst, src, imm } = andMatch.groups;
        if (!localEnv.has(src)) throw new Error(`Undefined SSA value %${src}`);
        const maskVal = parseSignedOrUnsignedIntLiteral(imm);
        if (!Number.isSafeInteger(maskVal) || maskVal < 0 || maskVal >= 2147483648) {
          throw new Error(
            `E_EBPF_INVALID_SHIFT_OR_MASK: u64.and mask literal ${maskVal} for %${dst} is outside valid non-negative int32 bounds [0, 2147483647]`
          );
        }
        localEnv.set(dst, { tag: 'andImm', expr: localEnv.get(src), mask: maskVal });
        idx += 1;
        continue;
      }

      // 6. if %lhs <op> <imm> { <thenBody> } [else { <elseBody> }]
      const ifMatch = line.match(
        /^if\s+%(?<lhs>[a-zA-Z0-9_]+)\s*(?<op>==|!=|>=|<=|>|<|&)\s*(?<imm>[^\s{]+)\s*\{$/
      );
      if (ifMatch) {
        const { lhs, op, imm } = ifMatch.groups;
        if (!localEnv.has(lhs)) throw new Error(`Undefined SSA value %${lhs}`);
        const expr = localEnv.get(lhs);
        const cmp = parseCmpOp(op);
        const immVal = parseIntLiteral(imm);

        // Find matching closing brace for the `then` block.
        // MUST recognize leading `}` (including `} else {`) BEFORE checking `endsWith('{')`.
        let depth = 1;
        let closeIdx = idx + 1;
        while (closeIdx < lines.length && depth > 0) {
          const cur = lines[closeIdx];
          if (cur.startsWith('}')) {
            depth--;
            if (depth === 0) break;
            if (cur.endsWith('{')) depth++;
          } else if (cur.endsWith('{')) {
            depth++;
          }
          closeIdx++;
        }
        if (depth !== 0 || closeIdx >= lines.length) {
          throw new Error(`Unclosed if block at line: "${line}"`);
        }

        const closeLine = lines[closeIdx];
        const isElseLine = /^\}\s*else\s*\{$/.test(closeLine);
        if (closeLine !== '}' && !isElseLine) {
          throw new Error(`Invalid closing brace line for if block: "${closeLine}"`);
        }

        const thenLines = lines.slice(idx + 1, closeIdx);
        const thenParsed = parseBlock(thenLines, 0, localEnv, provenLen);
        if (thenParsed.nextIdx !== thenLines.length) {
          throw new Error(
            `E_EBPF_UNREACHABLE_AFTER_RET: unreachable statement in then block: "${thenLines[thenParsed.nextIdx]}"`
          );
        }

        let falseParsed;
        if (isElseLine) {
          let eDepth = 1;
          let eClose = closeIdx + 1;
          while (eClose < lines.length && eDepth > 0) {
            const cur = lines[eClose];
            if (cur.startsWith('}')) {
              eDepth--;
              if (eDepth === 0) break;
              if (cur.endsWith('{')) eDepth++;
            } else if (cur.endsWith('{')) {
              eDepth++;
            }
            eClose++;
          }
          if (eDepth !== 0 || eClose >= lines.length) {
            throw new Error('Unclosed else block');
          }
          if (lines[eClose] !== '}') {
            throw new Error(`Invalid closing brace line for else block: "${lines[eClose]}"`);
          }
          if (eClose + 1 < lines.length) {
            throw new Error(
              `E_EBPF_UNREACHABLE_AFTER_RET: unreachable statement after if/else block: "${lines[eClose + 1]}"`
            );
          }
          const elseLines = lines.slice(closeIdx + 1, eClose);
          falseParsed = parseBlock(elseLines, 0, localEnv, provenLen);
          if (falseParsed.nextIdx !== elseLines.length) {
            throw new Error(
              `E_EBPF_UNREACHABLE_AFTER_RET: unreachable statement in else block: "${elseLines[falseParsed.nextIdx]}"`
            );
          }
          return {
            prog: {
              tag: 'branchCmp',
              expr,
              cmp,
              imm: immVal,
              onTrue: thenParsed.prog,
              onFalse: falseParsed.prog,
            },
            nextIdx: eClose + 1,
          };
        } else {
          // Remainder of surrounding block is the fallthrough (`onFalse`) branch
          falseParsed = parseBlock(lines, closeIdx + 1, localEnv, provenLen);
          if (falseParsed.nextIdx !== lines.length) {
            throw new Error(
              `E_EBPF_UNREACHABLE_AFTER_RET: unreachable statement after if fallthrough: "${lines[falseParsed.nextIdx]}"`
            );
          }
          return {
            prog: {
              tag: 'branchCmp',
              expr,
              cmp,
              imm: immVal,
              onTrue: thenParsed.prog,
              onFalse: falseParsed.prog,
            },
            nextIdx: falseParsed.nextIdx,
          };
        }
      }

      throw new Error(`Unrecognized .nssa XDP statement: "${line}"`);
    }

    throw new Error('XDP block terminated without `ret <verdict>`');
  }

  const parsed = parseBlock(bodyLines, 0, new Map(), 0);
  if (parsed.nextIdx !== bodyLines.length) {
    throw new Error(
      `E_EBPF_UNREACHABLE_AFTER_RET: unconsumed trailing statement: "${bodyLines[parsed.nextIdx]}"`
    );
  }
  return { funcName, prog: parsed.prog, textualLoads };
}

/* =========================================================================
 * 2. Reference Semantics & Static Bounds Well-Formedness (`XdpProg`)
 * ========================================================================= */

export function wfXdpExpr(provenLen, expr) {
  if (expr.tag === 'loadBe') {
    const w = LOAD_WIDTH_BYTES[expr.width];
    return w !== undefined && expr.off >= 0 && expr.off + w <= provenLen && expr.off < 32768;
  }
  if (expr.tag === 'andImm') {
    return wfXdpExpr(provenLen, expr.expr) && expr.mask >= 0 && expr.mask < 2147483648;
  }
  if (expr.tag === 'rshImm') {
    return wfXdpExpr(provenLen, expr.expr) && expr.shift >= 0 && expr.shift < 64;
  }
  return false;
}

export function wfXdpProg(provenLen, prog) {
  if (prog.tag === 'ret') return XDP_VERDICTS[prog.verdict] !== undefined;
  if (prog.tag === 'guardLen') {
    return (
      prog.minLen >= 0 &&
      prog.minLen <= 65535 &&
      XDP_VERDICTS[prog.onShort] !== undefined &&
      wfXdpProg(Math.max(provenLen, prog.minLen), prog.next)
    );
  }
  if (prog.tag === 'branchCmp') {
    return (
      wfXdpExpr(provenLen, prog.expr) &&
      prog.imm >= 0 &&
      prog.imm < 2147483648 &&
      wfXdpProg(provenLen, prog.onTrue) &&
      wfXdpProg(provenLen, prog.onFalse)
    );
  }
  return false;
}

export function loadBePkt(width, pkt, off) {
  const b = (i) => BigInt(i < pkt.length ? pkt[i] : 0);
  switch (width) {
    case 'u8': return b(off);
    case 'u16': return (b(off) << 8n) | b(off + 1);
    case 'u32': return (b(off) << 24n) | (b(off + 1) << 16n) | (b(off + 2) << 8n) | b(off + 3);
    case 'u64':
      return (
        (b(off) << 56n) |
        (b(off + 1) << 48n) |
        (b(off + 2) << 40n) |
        (b(off + 3) << 32n) |
        (b(off + 4) << 24n) |
        (b(off + 5) << 16n) |
        (b(off + 6) << 8n) |
        b(off + 7)
      );
    default: throw new Error(`Invalid width: ${width}`);
  }
}

export function loadLePkt(width, pkt, off) {
  const b = (i) => BigInt(i < pkt.length ? pkt[i] : 0);
  switch (width) {
    case 'u8': return b(off);
    case 'u16': return b(off) | (b(off + 1) << 8n);
    case 'u32': return b(off) | (b(off + 1) << 8n) | (b(off + 2) << 16n) | (b(off + 3) << 24n);
    case 'u64':
      return (
        b(off) |
        (b(off + 1) << 8n) |
        (b(off + 2) << 16n) |
        (b(off + 3) << 24n) |
        (b(off + 4) << 32n) |
        (b(off + 5) << 40n) |
        (b(off + 6) << 48n) |
        (b(off + 7) << 56n)
      );
    default: throw new Error(`Invalid width: ${width}`);
  }
}

export function evalXdpExpr(pkt, expr) {
  if (expr.tag === 'loadBe') return loadBePkt(expr.width, pkt, expr.off);
  if (expr.tag === 'andImm') return (evalXdpExpr(pkt, expr.expr) & BigInt(expr.mask)) & MASK64;
  if (expr.tag === 'rshImm') return (evalXdpExpr(pkt, expr.expr) >> BigInt(expr.shift % 64)) & MASK64;
  throw new Error(`Unknown XdpExpr tag: ${expr.tag}`);
}

export function evalJmpCmp(cmp, lhs, rhs) {
  switch (cmp) {
    case 'eq':   return lhs === rhs;
    case 'ne':   return lhs !== rhs;
    case 'gt':   return lhs > rhs;
    case 'ge':   return lhs >= rhs;
    case 'lt':   return lhs < rhs;
    case 'le':   return lhs <= rhs;
    case 'jset': return (lhs & rhs) !== 0n;
    default: throw new Error(`Unknown cmp: ${cmp}`);
  }
}

export function evalXdpProg(prog, pkt) {
  if (prog.tag === 'ret') return XDP_VERDICTS[prog.verdict];
  if (prog.tag === 'guardLen') {
    return pkt.length < prog.minLen ? XDP_VERDICTS[prog.onShort] : evalXdpProg(prog.next, pkt);
  }
  if (prog.tag === 'branchCmp') {
    const val = evalXdpExpr(pkt, prog.expr);
    return evalJmpCmp(prog.cmp, val, BigInt(prog.imm))
      ? evalXdpProg(prog.onTrue, pkt)
      : evalXdpProg(prog.onFalse, pkt);
  }
  throw new Error(`Unknown XdpProg tag: ${prog.tag}`);
}

export function exprFuel(expr) {
  if (expr.tag === 'loadBe') return expr.width === 'u8' ? 1 : 2;
  return exprFuel(expr.expr) + 1;
}

export function bodyFuel(prog) {
  if (prog.tag === 'ret') return 2;
  if (prog.tag === 'guardLen') return 3 + Math.max(bodyFuel(prog.next), 2);
  if (prog.tag === 'branchCmp') {
    return exprFuel(prog.expr) + 1 + Math.max(bodyFuel(prog.onTrue), bodyFuel(prog.onFalse));
  }
  throw new Error(`Unknown XdpProg tag: ${prog.tag}`);
}

export function fuelFor(prog) {
  return 2 + bodyFuel(prog);
}

/* =========================================================================
 * 3. Canonical Lowering & Exact 8-Byte `bpfel` Codec (RFC 9669)
 * ========================================================================= */

export function compileXdpExprToEbpf(expr) {
  if (expr.tag === 'loadBe') {
    if (expr.width === 'u8') {
      return [{ op: 'ldxMem', w: 'u8', dst: 5, src: 2, off: expr.off }];
    }
    const swapW = expr.width === 'u16' ? 'be16' : expr.width === 'u32' ? 'be32' : 'be64';
    return [
      { op: 'ldxMem', w: expr.width, dst: 5, src: 2, off: expr.off },
      { op: 'beSwap', w: swapW, dst: 5 },
    ];
  }
  if (expr.tag === 'andImm') {
    return [...compileXdpExprToEbpf(expr.expr), { op: 'alu64Imm', alu: 'and', dst: 5, imm: expr.mask }];
  }
  if (expr.tag === 'rshImm') {
    return [...compileXdpExprToEbpf(expr.expr), { op: 'alu64Imm', alu: 'rsh', dst: 5, imm: expr.shift }];
  }
  throw new Error(`Unknown XdpExpr tag: ${expr.tag}`);
}

function assertSignedInt16Offset(off, context = 'eBPF offset') {
  if (!Number.isInteger(off) || off < -32768 || off > 32767) {
    throw new Error(
      `E_EBPF_BRANCH_OFFSET_OVERFLOW: ${context} ${off} is outside signed 16-bit range [-32768, 32767]`
    );
  }
}

export function compileXdpBodyToEbpf(prog) {
  if (prog.tag === 'ret') {
    return [
      { op: 'alu64Imm', alu: 'mov', dst: 0, imm: XDP_VERDICTS[prog.verdict] },
      { op: 'exit' },
    ];
  }
  if (prog.tag === 'guardLen') {
    const nextInsns = compileXdpBodyToEbpf(prog.next);
    assertSignedInt16Offset(nextInsns.length, 'guardLen jump offset');
    return [
      { op: 'alu64Reg', alu: 'mov', dst: 4, src: 2 },
      { op: 'alu64Imm', alu: 'add', dst: 4, imm: prog.minLen },
      { op: 'jmpReg', cmp: 'gt', dst: 4, src: 3, off: nextInsns.length },
      ...nextInsns,
      { op: 'alu64Imm', alu: 'mov', dst: 0, imm: XDP_VERDICTS[prog.onShort] },
      { op: 'exit' },
    ];
  }
  if (prog.tag === 'branchCmp') {
    const eInsns = compileXdpExprToEbpf(prog.expr);
    const fInsns = compileXdpBodyToEbpf(prog.onFalse);
    const tInsns = compileXdpBodyToEbpf(prog.onTrue);
    assertSignedInt16Offset(fInsns.length, 'branchCmp jump offset');
    return [
      ...eInsns,
      { op: 'jmpImm', cmp: prog.cmp, dst: 5, off: fInsns.length, imm: prog.imm },
      ...fInsns,
      ...tInsns,
    ];
  }
  throw new Error(`Unknown XdpProg tag: ${prog.tag}`);
}

export function compileXdpProgToEbpf(prog) {
  return [
    { op: 'ldxMem', w: 'u32', dst: 2, src: 1, off: 0 },
    { op: 'ldxMem', w: 'u32', dst: 3, src: 1, off: 4 },
    ...compileXdpBodyToEbpf(prog),
  ];
}

function packEbpf8(opcode, dst, src, off, imm) {
  assertSignedInt16Offset(off, 'packEbpf8 off');
  if (!Number.isInteger(imm) || imm < -2147483648 || imm > 2147483647) {
    throw new Error(
      `E_EBPF_IMM32_OVERFLOW: packEbpf8 imm ${imm} is outside signed 32-bit range [-2147483648, 2147483647]`
    );
  }
  const buf = new Uint8Array(8);
  const dv = new DataView(buf.buffer);
  buf[0] = opcode & 0xff;
  buf[1] = ((src & 0x0f) << 4) | (dst & 0x0f);
  dv.setInt16(2, off, true);
  dv.setInt32(4, imm, true);
  return buf;
}

const LDX_OPC = { u8: 0x71, u16: 0x69, u32: 0x61, u64: 0x79 };
const STX_OPC = { u8: 0x73, u16: 0x6b, u32: 0x63, u64: 0x7b };
const ALU_IMM_OPC = { mov: 0xb7, add: 0x07, sub: 0x17, and: 0x57, or: 0x47, xor: 0xa7, lsh: 0x67, rsh: 0x77 };
const ALU_REG_OPC = { mov: 0xbf, add: 0x0f, sub: 0x1f, and: 0x5f, or: 0x4f, xor: 0xaf, lsh: 0x6f, rsh: 0x7f };
const JMP_IMM_OPC = { eq: 0x15, gt: 0x25, ge: 0x35, jset: 0x45, ne: 0x55, lt: 0xa5, le: 0xb5 };
const JMP_REG_OPC = { eq: 0x1d, gt: 0x2d, ge: 0x3d, jset: 0x4d, ne: 0x5d, lt: 0xad, le: 0xbd };

export function encodeEbpfInstr(ins) {
  switch (ins.op) {
    case 'ldxMem': return packEbpf8(LDX_OPC[ins.w], ins.dst, ins.src, ins.off, 0);
    case 'stxMem': return packEbpf8(STX_OPC[ins.w], ins.dst, ins.src, ins.off, 0);
    case 'alu64Imm': return packEbpf8(ALU_IMM_OPC[ins.alu], ins.dst, 0, 0, ins.imm);
    case 'alu64Reg': return packEbpf8(ALU_REG_OPC[ins.alu], ins.dst, ins.src, 0, 0);
    case 'beSwap': {
      const bits = ins.w === 'be16' ? 16 : ins.w === 'be32' ? 32 : 64;
      return packEbpf8(0xdc, ins.dst, 0, 0, bits);
    }
    case 'jmpImm': return packEbpf8(JMP_IMM_OPC[ins.cmp], ins.dst, 0, ins.off, ins.imm);
    case 'jmpReg': return packEbpf8(JMP_REG_OPC[ins.cmp], ins.dst, ins.src, ins.off, 0);
    case 'ja': return packEbpf8(0x05, 0, 0, ins.off, 0);
    case 'exit': return packEbpf8(0x95, 0, 0, 0, 0);
    default: throw new Error(`Unknown EbpfInstr op: ${ins.op}`);
  }
}

export function encodeEbpfProgram(insns) {
  const out = new Uint8Array(insns.length * 8);
  for (let i = 0; i < insns.length; i++) {
    out.set(encodeEbpfInstr(insns[i]), i * 8);
  }
  return out;
}

export function decodeEbpfInstr(bytes, offset = 0) {
  if (offset + 8 > bytes.length) return null;
  const dv = new DataView(bytes.buffer, bytes.byteOffset + offset, 8);
  const op = bytes[offset];
  const regs = bytes[offset + 1];
  const dst = regs & 0x0f;
  const src = (regs >> 4) & 0x0f;
  const off = dv.getInt16(2, true);
  const imm = dv.getInt32(4, true);
  if (dst >= NUM_REGS || src >= NUM_REGS) return null;

  switch (op) {
    case 0x71: return imm === 0 ? { op: 'ldxMem', w: 'u8', dst, src, off } : null;
    case 0x69: return imm === 0 ? { op: 'ldxMem', w: 'u16', dst, src, off } : null;
    case 0x61: return imm === 0 ? { op: 'ldxMem', w: 'u32', dst, src, off } : null;
    case 0x79: return imm === 0 ? { op: 'ldxMem', w: 'u64', dst, src, off } : null;
    case 0x73: return imm === 0 ? { op: 'stxMem', w: 'u8', dst, src, off } : null;
    case 0x6b: return imm === 0 ? { op: 'stxMem', w: 'u16', dst, src, off } : null;
    case 0x63: return imm === 0 ? { op: 'stxMem', w: 'u32', dst, src, off } : null;
    case 0x7b: return imm === 0 ? { op: 'stxMem', w: 'u64', dst, src, off } : null;
    case 0xb7: return src === 0 && off === 0 ? { op: 'alu64Imm', alu: 'mov', dst, imm } : null;
    case 0x07: return src === 0 && off === 0 ? { op: 'alu64Imm', alu: 'add', dst, imm } : null;
    case 0x17: return src === 0 && off === 0 ? { op: 'alu64Imm', alu: 'sub', dst, imm } : null;
    case 0x57: return src === 0 && off === 0 ? { op: 'alu64Imm', alu: 'and', dst, imm } : null;
    case 0x47: return src === 0 && off === 0 ? { op: 'alu64Imm', alu: 'or', dst, imm } : null;
    case 0xa7: return src === 0 && off === 0 ? { op: 'alu64Imm', alu: 'xor', dst, imm } : null;
    case 0x67: return src === 0 && off === 0 ? { op: 'alu64Imm', alu: 'lsh', dst, imm } : null;
    case 0x77: return src === 0 && off === 0 ? { op: 'alu64Imm', alu: 'rsh', dst, imm } : null;
    case 0xbf: return off === 0 && imm === 0 ? { op: 'alu64Reg', alu: 'mov', dst, src } : null;
    case 0x0f: return off === 0 && imm === 0 ? { op: 'alu64Reg', alu: 'add', dst, src } : null;
    case 0x1f: return off === 0 && imm === 0 ? { op: 'alu64Reg', alu: 'sub', dst, src } : null;
    case 0x5f: return off === 0 && imm === 0 ? { op: 'alu64Reg', alu: 'and', dst, src } : null;
    case 0x4f: return off === 0 && imm === 0 ? { op: 'alu64Reg', alu: 'or', dst, src } : null;
    case 0xaf: return off === 0 && imm === 0 ? { op: 'alu64Reg', alu: 'xor', dst, src } : null;
    case 0x6f: return off === 0 && imm === 0 ? { op: 'alu64Reg', alu: 'lsh', dst, src } : null;
    case 0x7f: return off === 0 && imm === 0 ? { op: 'alu64Reg', alu: 'rsh', dst, src } : null;
    case 0xdc:
      if (src !== 0 || off !== 0) return null;
      if (imm === 16) return { op: 'beSwap', w: 'be16', dst };
      if (imm === 32) return { op: 'beSwap', w: 'be32', dst };
      if (imm === 64) return { op: 'beSwap', w: 'be64', dst };
      return null;
    case 0x15: return src === 0 ? { op: 'jmpImm', cmp: 'eq', dst, off, imm } : null;
    case 0x25: return src === 0 ? { op: 'jmpImm', cmp: 'gt', dst, off, imm } : null;
    case 0x35: return src === 0 ? { op: 'jmpImm', cmp: 'ge', dst, off, imm } : null;
    case 0x45: return src === 0 ? { op: 'jmpImm', cmp: 'jset', dst, off, imm } : null;
    case 0x55: return src === 0 ? { op: 'jmpImm', cmp: 'ne', dst, off, imm } : null;
    case 0xa5: return src === 0 ? { op: 'jmpImm', cmp: 'lt', dst, off, imm } : null;
    case 0xb5: return src === 0 ? { op: 'jmpImm', cmp: 'le', dst, off, imm } : null;
    case 0x1d: return imm === 0 ? { op: 'jmpReg', cmp: 'eq', dst, src, off } : null;
    case 0x2d: return imm === 0 ? { op: 'jmpReg', cmp: 'gt', dst, src, off } : null;
    case 0x3d: return imm === 0 ? { op: 'jmpReg', cmp: 'ge', dst, src, off } : null;
    case 0x4d: return imm === 0 ? { op: 'jmpReg', cmp: 'jset', dst, src, off } : null;
    case 0x5d: return imm === 0 ? { op: 'jmpReg', cmp: 'ne', dst, src, off } : null;
    case 0xad: return imm === 0 ? { op: 'jmpReg', cmp: 'lt', dst, src, off } : null;
    case 0xbd: return imm === 0 ? { op: 'jmpReg', cmp: 'le', dst, src, off } : null;
    case 0x05: return dst === 0 && src === 0 && imm === 0 ? { op: 'ja', off } : null;
    case 0x95: return dst === 0 && src === 0 && off === 0 && imm === 0 ? { op: 'exit' } : null;
    default: return null;
  }
}

export function decodeEbpfProgram(bytes) {
  if (bytes.length % 8 !== 0) return null;
  const insns = [];
  for (let off = 0; off < bytes.length; off += 8) {
    const ins = decodeEbpfInstr(bytes, off);
    if (!ins) return null;
    insns.push(ins);
  }
  return insns;
}

export function checkStackBound512(insns) {
  for (const ins of insns) {
    if (ins.op === 'ldxMem') {
      if (ins.dst === 10) return false;
      if (ins.src === 10) {
        const w = LOAD_WIDTH_BYTES[ins.w];
        if (!(ins.off < 0 && -ins.off <= MAX_STACK_BYTES && w <= -ins.off)) return false;
      }
    } else if (ins.op === 'stxMem') {
      if (ins.dst !== 10) return false;
      const w = LOAD_WIDTH_BYTES[ins.w];
      if (!(ins.off < 0 && -ins.off <= MAX_STACK_BYTES && w <= -ins.off)) return false;
    } else if (ins.op === 'alu64Imm' || ins.op === 'alu64Reg' || ins.op === 'beSwap') {
      if (ins.dst === 10) return false;
    }
  }
  return true;
}

export function validateEbpfXdp(prog, bytes) {
  if (!wfXdpProg(0, prog)) return { ok: false, reason: 'wf_xdp_prog_failed' };
  const insns = decodeEbpfProgram(bytes);
  if (!insns) return { ok: false, reason: 'decode_ebpf_failed' };
  if (!checkStackBound512(insns)) return { ok: false, reason: 'stack_bound_exceeded' };
  const expected = compileXdpProgToEbpf(prog);
  if (JSON.stringify(insns) !== JSON.stringify(expected)) {
    return { ok: false, reason: 'structural_mismatch' };
  }
  return { ok: true, instrCount: insns.length };
}

/* =========================================================================
 * 4. Faithful 64-bit `bpfel` VM Execution (for Differential Fuzzing)
 * ========================================================================= */

function evalBeSwap(w, v) {
  if (w === 'be16') {
    return (((v & 0xffn) << 8n) | ((v >> 8n) & 0xffn)) & MASK64;
  }
  if (w === 'be32') {
    return (
      (((v & 0xffn) << 24n) |
        (((v >> 8n) & 0xffn) << 16n) |
        (((v >> 16n) & 0xffn) << 8n) |
        ((v >> 24n) & 0xffn)) &
      MASK64
    );
  }
  if (w === 'be64') {
    return (
      (((v & 0xffn) << 56n) |
        (((v >> 8n) & 0xffn) << 48n) |
        (((v >> 16n) & 0xffn) << 40n) |
        (((v >> 24n) & 0xffn) << 32n) |
        (((v >> 32n) & 0xffn) << 24n) |
        (((v >> 40n) & 0xffn) << 16n) |
        (((v >> 48n) & 0xffn) << 8n) |
        ((v >> 56n) & 0xffn)) &
      MASK64
    );
  }
  throw new Error(`Invalid swap width: ${w}`);
}

function sext32ToU64(imm) {
  return BigInt.asUintN(64, BigInt(imm));
}

export function execEbpfBytes(bytes, pkt, fuel = 512, pktBase = 0x10000n) {
  const insns = decodeEbpfProgram(bytes);
  if (!insns) return { ok: false, fault: 'decode_error', steps: 0 };
  if (!checkStackBound512(insns)) return { ok: false, fault: 'stack_bound_exceeded', steps: 0 };

  const regs = new BigUint64Array(NUM_REGS);
  const stack = new Uint8Array(MAX_STACK_BYTES);
  const dataEnd = (pktBase + BigInt(pkt.length)) & MASK64;
  let pc = 0;
  let steps = 0;
  let maxPacketReadEnd = 0;
  let maxStackDepth = 0;

  while (steps < fuel) {
    if (pc < 0 || pc >= insns.length) return { ok: false, fault: 'pc_oob', steps };
    const ins = insns[pc];
    steps++;

    switch (ins.op) {
      case 'ldxMem': {
        if (ins.dst === 10) return { ok: false, fault: 'write_r10', steps };
        if (ins.src === 1) {
          if (ins.w === 'u32' && ins.off === 0) {
            regs[ins.dst] = pktBase;
            pc++;
          } else if (ins.w === 'u32' && ins.off === 4) {
            regs[ins.dst] = dataEnd;
            pc++;
          } else {
            return { ok: false, fault: 'ctx_oob', steps };
          }
        } else if (ins.src === 2) {
          const w = LOAD_WIDTH_BYTES[ins.w];
          if (ins.off < 0) return { ok: false, fault: 'pkt_oob_neg', steps };
          if (ins.off + w > pkt.length) return { ok: false, fault: 'pkt_oob', steps };
          maxPacketReadEnd = Math.max(maxPacketReadEnd, ins.off + w);
          regs[ins.dst] = loadLePkt(ins.w, pkt, ins.off);
          pc++;
        } else if (ins.src === 10) {
          const w = LOAD_WIDTH_BYTES[ins.w];
          if (!(ins.off < 0 && -ins.off <= MAX_STACK_BYTES && w <= -ins.off)) {
            return { ok: false, fault: 'stack_oob', steps };
          }
          maxStackDepth = Math.max(maxStackDepth, -ins.off);
          regs[ins.dst] = loadLePkt(ins.w, stack, MAX_STACK_BYTES + ins.off);
          pc++;
        } else {
          return { ok: false, fault: 'invalid_ptr_load', steps };
        }
        break;
      }
      case 'stxMem': {
        const w = LOAD_WIDTH_BYTES[ins.w];
        if (!(ins.dst === 10 && ins.off < 0 && -ins.off <= MAX_STACK_BYTES && w <= -ins.off)) {
          return { ok: false, fault: 'stack_oob', steps };
        }
        maxStackDepth = Math.max(maxStackDepth, -ins.off);
        const base = MAX_STACK_BYTES + ins.off;
        const val = regs[ins.src];
        for (let i = 0; i < w; i++) {
          stack[base + i] = Number((val >> BigInt(i * 8)) & 0xffn);
        }
        pc++;
        break;
      }
      case 'alu64Imm': {
        if (ins.dst === 10) return { ok: false, fault: 'write_r10', steps };
        const lhs = regs[ins.dst];
        const rhs = sext32ToU64(ins.imm);
        switch (ins.alu) {
          case 'mov': regs[ins.dst] = rhs; break;
          case 'add': regs[ins.dst] = (lhs + rhs) & MASK64; break;
          case 'sub': regs[ins.dst] = (lhs - rhs) & MASK64; break;
          case 'and': regs[ins.dst] = lhs & rhs; break;
          case 'or':  regs[ins.dst] = lhs | rhs; break;
          case 'xor': regs[ins.dst] = lhs ^ rhs; break;
          case 'lsh': regs[ins.dst] = (lhs << (rhs & 63n)) & MASK64; break;
          case 'rsh': regs[ins.dst] = lhs >> (rhs & 63n); break;
        }
        pc++;
        break;
      }
      case 'alu64Reg': {
        if (ins.dst === 10) return { ok: false, fault: 'write_r10', steps };
        const lhs = regs[ins.dst];
        const rhs = regs[ins.src];
        switch (ins.alu) {
          case 'mov': regs[ins.dst] = rhs; break;
          case 'add': regs[ins.dst] = (lhs + rhs) & MASK64; break;
          case 'sub': regs[ins.dst] = (lhs - rhs) & MASK64; break;
          case 'and': regs[ins.dst] = lhs & rhs; break;
          case 'or':  regs[ins.dst] = lhs | rhs; break;
          case 'xor': regs[ins.dst] = lhs ^ rhs; break;
          case 'lsh': regs[ins.dst] = (lhs << (rhs & 63n)) & MASK64; break;
          case 'rsh': regs[ins.dst] = lhs >> (rhs & 63n); break;
        }
        pc++;
        break;
      }
      case 'beSwap': {
        if (ins.dst === 10) return { ok: false, fault: 'write_r10', steps };
        regs[ins.dst] = evalBeSwap(ins.w, regs[ins.dst]);
        pc++;
        break;
      }
      case 'jmpImm': {
        const cond = evalJmpCmp(ins.cmp, regs[ins.dst], sext32ToU64(ins.imm));
        pc = cond ? pc + 1 + ins.off : pc + 1;
        break;
      }
      case 'jmpReg': {
        const cond = evalJmpCmp(ins.cmp, regs[ins.dst], regs[ins.src]);
        pc = cond ? pc + 1 + ins.off : pc + 1;
        break;
      }
      case 'ja': {
        pc = pc + 1 + ins.off;
        break;
      }
      case 'exit': {
        return {
          ok: true,
          verdict: Number(regs[0]),
          steps,
          maxPacketReadEnd,
          maxStackDepth,
        };
      }
    }
  }
  return { ok: false, fault: 'out_of_fuel', steps };
}

/* =========================================================================
 * 5. Real Relocatable `EM_BPF` (`e_machine = 247`) ELF64 Object Builder
 * ========================================================================= */

function alignUp(n, align) {
  return (n + align - 1) & ~(align - 1);
}

/**
 * Package eBPF bytecode into a valid minimal relocation-free `EM_BPF` ELF64 object (`.o`):
 *   - Section 0: NULL
 *   - Section 1: `xdp` (`SHT_PROGBITS`, `SHF_ALLOC | SHF_EXECINSTR`, align 8)
 *   - Section 2: `license` (`SHT_PROGBITS`, `SHF_ALLOC`, align 1, `"GPL\0"`)
 *   - Section 3: `.symtab` (`SHT_SYMTAB`, NULL + sole global `STT_FUNC` `<funcName>`)
 *   - Section 4: `.strtab` (`SHT_STRTAB`)
 *   - Section 5: `.shstrtab` (`SHT_STRTAB`)
 */
export function buildEbpfElf64({ funcName, bytecode, license = 'GPL' }) {
  const enc = new TextEncoder();
  const xdpBytes = bytecode instanceof Uint8Array ? bytecode : new Uint8Array(bytecode);
  const licenseBytes = enc.encode(`${license}\0`);

  // .shstrtab
  const shNames = ['', 'xdp', 'license', '.symtab', '.strtab', '.shstrtab'];
  const shNameOffsets = {};
  const shstrParts = [];
  let shOff = 0;
  for (const name of shNames) {
    shNameOffsets[name] = shOff;
    const b = enc.encode(`${name}\0`);
    shstrParts.push(b);
    shOff += b.length;
  }
  const shstrtab = new Uint8Array(shOff);
  {
    let pos = 0;
    for (const part of shstrParts) {
      shstrtab.set(part, pos);
      pos += part.length;
    }
  }

  // .strtab
  const symNames = ['', funcName];
  const symNameOffsets = {};
  const strParts = [];
  let sOff = 0;
  for (const name of symNames) {
    symNameOffsets[name] = sOff;
    const b = enc.encode(`${name}\0`);
    strParts.push(b);
    sOff += b.length;
  }
  const strtab = new Uint8Array(sOff);
  {
    let pos = 0;
    for (const part of strParts) {
      strtab.set(part, pos);
      pos += part.length;
    }
  }

  // .symtab (2 entries x 24 bytes: NULL + sole global STT_FUNC <funcName>)
  const symtab = new Uint8Array(2 * 24);
  const symDv = new DataView(symtab.buffer);
  // Entry 1: global STT_FUNC in section 1 (`xdp`), STB_GLOBAL=1, STT_FUNC=2 -> info=(1<<4)|2 = 0x12
  symDv.setUint32(24 + 0, symNameOffsets[funcName], true); // st_name
  symtab[24 + 4] = (1 << 4) | 2;                           // st_info
  symtab[24 + 5] = 0;                                      // st_other
  symDv.setUint16(24 + 6, 1, true);                        // st_shndx = 1 (xdp)
  symDv.setBigUint64(24 + 8, 0n, true);                    // st_value = 0
  symDv.setBigUint64(24 + 16, BigInt(xdpBytes.length), true); // st_size

  // Layout file offsets
  const ehdrSize = 64;
  const xdpOffset = alignUp(ehdrSize, 8);
  const licenseOffset = xdpOffset + xdpBytes.length;
  const symtabOffset = alignUp(licenseOffset + licenseBytes.length, 8);
  const strtabOffset = symtabOffset + symtab.length;
  const shstrtabOffset = strtabOffset + strtab.length;
  const shdrOffset = alignUp(shstrtabOffset + shstrtab.length, 8);
  const numSections = 6;
  const shdrSize = 64;
  const totalSize = shdrOffset + numSections * shdrSize;

  const elf = new Uint8Array(totalSize);
  const dv = new DataView(elf.buffer);

  // ELF64 Header
  elf.set([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0], 0); // \x7fELF, 64-bit, LE, EV_CURRENT, SYSV
  dv.setUint16(16, ET_REL, true);       // e_type = ET_REL
  dv.setUint16(18, EM_BPF, true);       // e_machine = 247 (EM_BPF)
  dv.setUint32(20, 1, true);            // e_version = 1
  dv.setBigUint64(24, 0n, true);        // e_entry = 0
  dv.setBigUint64(32, 0n, true);        // e_phoff = 0
  dv.setBigUint64(40, BigInt(shdrOffset), true); // e_shoff
  dv.setUint32(48, 0, true);            // e_flags
  dv.setUint16(52, ehdrSize, true);     // e_ehsize = 64
  dv.setUint16(54, 0, true);            // e_phentsize = 0
  dv.setUint16(56, 0, true);            // e_phnum = 0
  dv.setUint16(58, shdrSize, true);     // e_shentsize = 64
  dv.setUint16(60, numSections, true);  // e_shnum = 6
  dv.setUint16(62, 5, true);            // e_shstrndx = 5 (.shstrtab)

  // Copy section payloads
  elf.set(xdpBytes, xdpOffset);
  elf.set(licenseBytes, licenseOffset);
  elf.set(symtab, symtabOffset);
  elf.set(strtab, strtabOffset);
  elf.set(shstrtab, shstrtabOffset);

  // Helper to write a 64-byte Elf64_Shdr
  function writeShdr(idx, { nameOff, type, flags, addr, offset, size, link, info, addralign, entsize }) {
    const base = shdrOffset + idx * shdrSize;
    dv.setUint32(base + 0, nameOff, true);
    dv.setUint32(base + 4, type, true);
    dv.setBigUint64(base + 8, BigInt(flags), true);
    dv.setBigUint64(base + 16, BigInt(addr), true);
    dv.setBigUint64(base + 24, BigInt(offset), true);
    dv.setBigUint64(base + 32, BigInt(size), true);
    dv.setUint32(base + 40, link, true);
    dv.setUint32(base + 44, info, true);
    dv.setBigUint64(base + 48, BigInt(addralign), true);
    dv.setBigUint64(base + 56, BigInt(entsize), true);
  }

  // 0: NULL
  writeShdr(0, { nameOff: 0, type: 0, flags: 0, addr: 0, offset: 0, size: 0, link: 0, info: 0, addralign: 0, entsize: 0 });
  // 1: xdp (SHT_PROGBITS=1, SHF_ALLOC|SHF_EXECINSTR=6)
  writeShdr(1, {
    nameOff: shNameOffsets.xdp,
    type: 1,
    flags: 0x6,
    addr: 0,
    offset: xdpOffset,
    size: xdpBytes.length,
    link: 0,
    info: 0,
    addralign: 8,
    entsize: 0,
  });
  // 2: license (SHT_PROGBITS=1, SHF_ALLOC=2)
  writeShdr(2, {
    nameOff: shNameOffsets.license,
    type: 1,
    flags: 0x2,
    addr: 0,
    offset: licenseOffset,
    size: licenseBytes.length,
    link: 0,
    info: 0,
    addralign: 1,
    entsize: 0,
  });
  // 3: .symtab (SHT_SYMTAB=2, sh_link=4 (.strtab), sh_info=1 (first global symbol))
  writeShdr(3, {
    nameOff: shNameOffsets['.symtab'],
    type: 2,
    flags: 0,
    addr: 0,
    offset: symtabOffset,
    size: symtab.length,
    link: 4,
    info: 1,
    addralign: 8,
    entsize: 24,
  });
  // 4: .strtab (SHT_STRTAB=3)
  writeShdr(4, {
    nameOff: shNameOffsets['.strtab'],
    type: 3,
    flags: 0,
    addr: 0,
    offset: strtabOffset,
    size: strtab.length,
    link: 0,
    info: 0,
    addralign: 1,
    entsize: 0,
  });
  // 5: .shstrtab (SHT_STRTAB=3)
  writeShdr(5, {
    nameOff: shNameOffsets['.shstrtab'],
    type: 3,
    flags: 0,
    addr: 0,
    offset: shstrtabOffset,
    size: shstrtab.length,
    link: 0,
    info: 0,
    addralign: 1,
    entsize: 0,
  });

  return elf;
}

const SHT_NULL = 0;
const SHT_PROGBITS = 1;
const SHT_SYMTAB = 2;
const SHT_STRTAB = 3;
const SHT_RELA = 4;
const SHT_REL = 9;
const SHT_RELR = 19;
const SHN_UNDEF = 0;
const SHN_LORESERVE = 0xff00;
const SHF_ALLOC = 0x2n;
const SHF_EXECINSTR = 0x4n;
const SHF_ALLOC_EXEC = SHF_ALLOC | SHF_EXECINSTR;
const ELF64_EHDR_SIZE = 64;
const ELF64_SHDR_SIZE = 64;
const ELF64_SYM_SIZE = 24;
const STB_GLOBAL = 1;
const STT_FUNC = 2;
const ALLOWED_NONNULL_EBPF_SECTIONS = new Set(['xdp', 'license', '.symtab', '.strtab', '.shstrtab']);

function parseElf64HeaderAndSections(elfBytes) {
  const buf = elfBytes instanceof Uint8Array ? elfBytes : new Uint8Array(elfBytes);
  if (buf.length < ELF64_EHDR_SIZE) {
    throw new Error('E_EBPF_INVALID_ELF: Truncated ELF64 header');
  }
  if (buf[0] !== 0x7f || buf[1] !== 0x45 || buf[2] !== 0x4c || buf[3] !== 0x46) {
    throw new Error('E_EBPF_INVALID_ELF: Invalid ELF magic');
  }
  if (buf[4] !== 2 || buf[5] !== 1 || buf[6] !== 1) {
    throw new Error('E_EBPF_INVALID_ELF: Expected ELF64 little-endian EV_CURRENT');
  }
  const dv = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  const eType = dv.getUint16(16, true);
  const eMachine = dv.getUint16(18, true);
  const eVersion = dv.getUint32(20, true);
  if (eType !== ET_REL) throw new Error(`E_EBPF_INVALID_ELF: Expected ET_REL (1), got ${eType}`);
  if (eMachine !== EM_BPF) throw new Error(`E_EBPF_INVALID_ELF: Expected EM_BPF (247), got ${eMachine}`);
  if (eVersion !== 1) throw new Error(`E_EBPF_INVALID_ELF: Expected e_version=1, got ${eVersion}`);

  const bufLenBig = BigInt(buf.length);
  const eEntry = dv.getBigUint64(24, true);
  const ePhoff = dv.getBigUint64(32, true);
  const eShoffBig = dv.getBigUint64(40, true);
  const eFlags = dv.getUint32(48, true);
  const eEhsize = dv.getUint16(52, true);
  const ePhentsize = dv.getUint16(54, true);
  const ePhnum = dv.getUint16(56, true);
  const eShentsize = dv.getUint16(58, true);
  const eShnum = dv.getUint16(60, true);
  const eShstrndx = dv.getUint16(62, true);

  if (eShentsize !== ELF64_SHDR_SIZE) {
    throw new Error(`E_EBPF_INVALID_ELF: Expected e_shentsize=${ELF64_SHDR_SIZE}, got ${eShentsize}`);
  }
  if (eShnum < 2 || eShnum >= 0xff00) {
    throw new Error(`E_EBPF_INVALID_ELF: Unsupported or empty e_shnum=${eShnum}`);
  }
  if (eShstrndx < 1 || eShstrndx >= eShnum || eShstrndx >= 0xff00) {
    throw new Error(`E_EBPF_INVALID_ELF: Invalid e_shstrndx=${eShstrndx} for e_shnum=${eShnum}`);
  }
  const shTableBytesBig = BigInt(eShnum) * BigInt(eShentsize);
  if (eShoffBig < BigInt(ELF64_EHDR_SIZE) || eShoffBig + shTableBytesBig > bufLenBig) {
    throw new Error('E_EBPF_INVALID_ELF: Section header table out of file bounds');
  }
  const eShoff = Number(eShoffBig);

  const rawSections = [];
  for (let i = 0; i < eShnum; i++) {
    const hdrOff = eShoff + i * eShentsize;
    rawSections.push({
      index: i,
      sh_name: dv.getUint32(hdrOff + 0, true),
      sh_type: dv.getUint32(hdrOff + 4, true),
      sh_flags: dv.getBigUint64(hdrOff + 8, true),
      sh_addr: dv.getBigUint64(hdrOff + 16, true),
      sh_offset_big: dv.getBigUint64(hdrOff + 24, true),
      sh_size_big: dv.getBigUint64(hdrOff + 32, true),
      sh_link: dv.getUint32(hdrOff + 40, true),
      sh_info: dv.getUint32(hdrOff + 44, true),
      sh_addralign: dv.getBigUint64(hdrOff + 48, true),
      sh_entsize_big: dv.getBigUint64(hdrOff + 56, true),
    });
  }

  const shstr = rawSections[eShstrndx];
  if (shstr.sh_type !== SHT_STRTAB) {
    throw new Error(`E_EBPF_INVALID_ELF: .shstrtab section ${eShstrndx} is not SHT_STRTAB (got ${shstr.sh_type})`);
  }
  if (
    shstr.sh_offset_big < BigInt(ELF64_EHDR_SIZE) ||
    shstr.sh_size_big === 0n ||
    shstr.sh_offset_big + shstr.sh_size_big > bufLenBig
  ) {
    throw new Error('E_EBPF_INVALID_ELF: .shstrtab out of file bounds');
  }
  const shstrOff = Number(shstr.sh_offset_big);
  const shstrSize = Number(shstr.sh_size_big);
  const dec = new TextDecoder();

  function readCString(tableOff, tableSize, nameOff) {
    if (!Number.isInteger(nameOff) || nameOff < 0 || nameOff >= tableSize) {
      throw new Error(`E_EBPF_INVALID_ELF: String table offset ${nameOff} out of bounds [0, ${tableSize})`);
    }
    const start = tableOff + nameOff;
    const limit = tableOff + tableSize;
    let end = start;
    while (end < limit && buf[end] !== 0) end++;
    if (end >= limit) {
      throw new Error(`E_EBPF_INVALID_ELF: Unterminated string at table offset ${nameOff}`);
    }
    return dec.decode(buf.subarray(start, end));
  }

  const sections = rawSections.map((s) => ({
    ...s,
    name: readCString(shstrOff, shstrSize, s.sh_name),
  }));

  const header = {
    e_type: eType,
    e_machine: eMachine,
    e_version: eVersion,
    e_entry: eEntry,
    e_phoff: ePhoff,
    e_shoff: eShoffBig,
    e_flags: eFlags,
    e_ehsize: eEhsize,
    e_phentsize: ePhentsize,
    e_phnum: ePhnum,
    e_shentsize: eShentsize,
    e_shnum: eShnum,
    e_shstrndx: eShstrndx,
  };

  return { buf, dv, bufLenBig, header, sections, readCString };
}

/**
 * Independently parse an ELF64 little-endian `EM_BPF` object and extract a UNIQUE named section.
 * Scans ALL section headers and fails closed (`E_EBPF_AMBIGUOUS_SECTION`) if more than one
 * section shares `targetSectionName`. Enforces strict type/flags/bounds for `xdp` and `license`.
 */
export function extractUniqueElf64Section(elfBytes, targetSectionName) {
  const { buf, bufLenBig, sections } = parseElf64HeaderAndSections(elfBytes);

  const matches = [];
  for (const sec of sections) {
    if (sec.name === targetSectionName) {
      matches.push(sec);
    }
  }
  if (matches.length === 0) {
    throw new Error(`E_EBPF_MISSING_SECTION: ELF64 section "${targetSectionName}" not found`);
  }
  if (matches.length > 1) {
    throw new Error(
      `E_EBPF_AMBIGUOUS_SECTION: ELF64 contains ${matches.length} sections named "${targetSectionName}" ` +
        `(indices [${matches.map((m) => m.index).join(', ')}]); unique section required`
    );
  }

  const sec = matches[0];
  if (sec.index < 1) {
    throw new Error(`E_EBPF_INVALID_ELF: Section "${targetSectionName}" cannot occupy reserved index 0`);
  }
  if (targetSectionName === 'xdp') {
    if (sec.sh_type !== SHT_PROGBITS) {
      throw new Error(
        `E_EBPF_INVALID_SECTION_ATTRS: ELF64 section "xdp" must have sh_type=SHT_PROGBITS (1), got ${sec.sh_type}`
      );
    }
    if ((sec.sh_flags & SHF_ALLOC_EXEC) !== SHF_ALLOC_EXEC) {
      throw new Error(
        `E_EBPF_INVALID_SECTION_ATTRS: ELF64 section "xdp" must have SHF_ALLOC|SHF_EXECINSTR (0x6), got 0x${sec.sh_flags.toString(16)}`
      );
    }
  } else if (targetSectionName === 'license') {
    if (sec.sh_type !== SHT_PROGBITS) {
      throw new Error(
        `E_EBPF_INVALID_SECTION_ATTRS: ELF64 section "license" must have sh_type=SHT_PROGBITS (1), got ${sec.sh_type}`
      );
    }
    if ((sec.sh_flags & SHF_ALLOC) !== SHF_ALLOC) {
      throw new Error(
        `E_EBPF_INVALID_SECTION_ATTRS: ELF64 section "license" must have SHF_ALLOC (0x2), got 0x${sec.sh_flags.toString(16)}`
      );
    }
  }

  if (
    sec.sh_offset_big < BigInt(ELF64_EHDR_SIZE) ||
    sec.sh_offset_big + sec.sh_size_big > bufLenBig
  ) {
    throw new Error(
      `E_EBPF_INVALID_SECTION_BOUNDS: ELF64 section "${targetSectionName}" ` +
        `[${sec.sh_offset_big}, ${sec.sh_offset_big + sec.sh_size_big}) exceeds valid file bounds [64, ${bufLenBig}]`
    );
  }

  const sh_offset = Number(sec.sh_offset_big);
  const sh_size = Number(sec.sh_size_big);
  return {
    index: sec.index,
    name: sec.name,
    sh_type: sec.sh_type,
    sh_flags: sec.sh_flags,
    sh_offset,
    sh_size,
    type: sec.sh_type,
    flags: sec.sh_flags,
    offset: sh_offset,
    size: sh_size,
    bytes: buf.slice(sh_offset, sh_offset + sh_size),
  };
}

/**
 * Hardened alias of `extractUniqueElf64Section` so all callers inherit uniqueness + attribute/bounds checks.
 */
export function extractElf64Section(elfBytes, targetSectionName) {
  return extractUniqueElf64Section(elfBytes, targetSectionName);
}

/**
 * Independently parse `.symtab` (`SHT_SYMTAB = 2`) and its linked `.strtab` (`sh_link`)
 * directly from an ELF64 `EM_BPF` object and extract a UNIQUE symbol entry.
 */
export function extractElf64Symbol(elfBytes, targetSymbolName) {
  const { buf, dv, bufLenBig, sections, readCString } = parseElf64HeaderAndSections(elfBytes);

  const symtabs = sections.filter((s) => s.sh_type === SHT_SYMTAB);
  if (symtabs.length !== 1) {
    throw new Error(
      `E_EBPF_SYMBOL_SECTION_MISMATCH: expected exactly 1 SHT_SYMTAB section, found ${symtabs.length}`
    );
  }
  const symtab = symtabs[0];
  if (symtab.sh_entsize_big !== BigInt(ELF64_SYM_SIZE)) {
    throw new Error(
      `E_EBPF_SYMBOL_SECTION_MISMATCH: .symtab sh_entsize must be ${ELF64_SYM_SIZE}, got ${symtab.sh_entsize_big}`
    );
  }
  if (
    symtab.sh_offset_big < BigInt(ELF64_EHDR_SIZE) ||
    symtab.sh_size_big < BigInt(ELF64_SYM_SIZE) ||
    symtab.sh_size_big % BigInt(ELF64_SYM_SIZE) !== 0n ||
    symtab.sh_offset_big + symtab.sh_size_big > bufLenBig
  ) {
    throw new Error('E_EBPF_SYMBOL_SECTION_MISMATCH: .symtab bounds or alignment invalid');
  }

  if (symtab.sh_link < 1 || symtab.sh_link >= sections.length) {
    throw new Error(
      `E_EBPF_SYMBOL_SECTION_MISMATCH: .symtab sh_link=${symtab.sh_link} out of section range`
    );
  }
  const strtab = sections[symtab.sh_link];
  if (strtab.sh_type !== SHT_STRTAB) {
    throw new Error(
      `E_EBPF_SYMBOL_SECTION_MISMATCH: .symtab linked section ${symtab.sh_link} is not SHT_STRTAB (got ${strtab.sh_type})`
    );
  }
  if (
    strtab.sh_offset_big < BigInt(ELF64_EHDR_SIZE) ||
    strtab.sh_size_big === 0n ||
    strtab.sh_offset_big + strtab.sh_size_big > bufLenBig
  ) {
    throw new Error('E_EBPF_SYMBOL_SECTION_MISMATCH: .symtab linked .strtab out of file bounds');
  }

  const symtabOff = Number(symtab.sh_offset_big);
  const symCount = Number(symtab.sh_size_big / BigInt(ELF64_SYM_SIZE));
  const strtabOff = Number(strtab.sh_offset_big);
  const strtabSize = Number(strtab.sh_size_big);

  const matches = [];
  for (let i = 0; i < symCount; i++) {
    const off = symtabOff + i * ELF64_SYM_SIZE;
    const st_name = dv.getUint32(off + 0, true);
    const st_info = buf[off + 4];
    const st_other = buf[off + 5];
    const st_shndx = dv.getUint16(off + 6, true);
    const st_value_bigint = dv.getBigUint64(off + 8, true);
    const st_size_bigint = dv.getBigUint64(off + 16, true);
    const name = readCString(strtabOff, strtabSize, st_name);
    if (name === targetSymbolName) {
      matches.push({
        sym_index: i,
        name,
        st_info,
        st_bind: st_info >> 4,
        st_type: st_info & 0x0f,
        st_other,
        st_shndx,
        st_value: Number(st_value_bigint),
        st_size: Number(st_size_bigint),
        st_value_bigint,
        st_size_bigint,
        symtab_section_index: symtab.index,
        strtab_section_index: strtab.index,
      });
    }
  }

  if (matches.length !== 1) {
    throw new Error(
      `E_EBPF_SYMBOL_SECTION_MISMATCH: expected unique symbol "${targetSymbolName}" in .symtab, found ${matches.length}`
    );
  }
  return matches[0];
}

/**
 * Verify that an ELF64 `EM_BPF` object has a unique `xdp` section (`SHT_PROGBITS`,
 * `SHF_ALLOC|SHF_EXECINSTR`, valid bounds) AND a unique `.symtab` function symbol
 * `expectedFuncName` bound to that exact section index with `st_value === 0` and
 * `st_size === xdpSection.bytes.length`.
 */
export function verifyElf64XdpSectionAndSymbol(elfBytes, expectedFuncName) {
  const xdpSection = extractUniqueElf64Section(elfBytes, 'xdp');
  const symbol = extractElf64Symbol(elfBytes, expectedFuncName);
  if (symbol.st_shndx !== xdpSection.index) {
    throw new Error(
      `E_EBPF_SYMBOL_SECTION_MISMATCH: symbol "${expectedFuncName}" has st_shndx=${symbol.st_shndx}, ` +
        `expected xdp section index ${xdpSection.index}`
    );
  }
  if (symbol.st_value_bigint !== 0n) {
    throw new Error(
      `E_EBPF_SYMBOL_SECTION_MISMATCH: symbol "${expectedFuncName}" has st_value=${symbol.st_value_bigint}, expected 0`
    );
  }
  if (symbol.st_size_bigint !== BigInt(xdpSection.bytes.length)) {
    throw new Error(
      `E_EBPF_SYMBOL_SECTION_MISMATCH: symbol "${expectedFuncName}" has st_size=${symbol.st_size_bigint}, ` +
        `expected xdp section byte length ${xdpSection.bytes.length}`
    );
  }
  if (symbol.st_type !== STT_FUNC || symbol.st_bind !== STB_GLOBAL) {
    throw new Error(
      `E_EBPF_SYMBOL_SECTION_MISMATCH: symbol "${expectedFuncName}" must be STB_GLOBAL/STT_FUNC (1/2), ` +
        `got bind=${symbol.st_bind}/type=${symbol.st_type}`
    );
  }
  return { xdpSection, symbol };
}

/**
 * Enforce the strict relocation-free & CO-RE-free `EM_BPF` ELF64 object profile:
 *   1. `e_type === ET_REL (1)`, `e_machine === EM_BPF (247)`, `e_phnum === 0` (zero program headers),
 *      `e_shnum === 6` (exact minimal 6-section table).
 *   2. Exact 6-section set:
 *      - index 0: `""` (`SHT_NULL = 0`, all-zero header)
 *      - unique `"xdp"`: `SHT_PROGBITS = 1`, exact `sh_flags === 0x6n` (`SHF_ALLOC | SHF_EXECINSTR`), valid bounds
 *      - unique `"license"`: `SHT_PROGBITS = 1`, exact `sh_flags === 0x2n` (`SHF_ALLOC`), exact `"GPL\0"`
 *      - unique `".symtab"`: `SHT_SYMTAB = 2`, `sh_flags === 0n`, `sh_entsize === 24`, `sh_link === .strtab.index`, `sh_info === 1`
 *      - unique `".strtab"`: `SHT_STRTAB = 3`, `sh_flags === 0n`
 *      - unique `".shstrtab"`: `SHT_STRTAB = 3`, `sh_flags === 0n`, `index === e_shstrndx`
 *      Rejects ANY `SHT_REL` (`9`), `SHT_RELA` (`4`), or `SHT_RELR` (`19`) section with
 *      `E_EBPF_RELOCATION_SECTION_FORBIDDEN`, and ANY unexpected/extra section (`.BTF`, `.BTF.ext`,
 *      `.maps`, `.rodata`, `.data`, `.bss`, etc.) with `E_EBPF_FORBIDDEN_ELF_SECTION`.
 *   3. Exhaustively validates ALL `.symtab` entries: MUST contain ONLY the all-zero null symbol
 *      (index 0) + the single defined global `STT_FUNC` symbol `<funcName>` bound to `xdp`
 *      (`st_shndx === xdpSection.index`, `st_value === 0`, `st_size === xdpSection.bytes.length`;
 *      NO `SHN_UNDEF` / external / map / helper relocation symbols -> `E_EBPF_FORBIDDEN_SYMBOL`).
 */
export function verifyStrictRelocationFreeEbpfObject(elfBuf, funcName) {
  if (typeof funcName !== 'string' || funcName.length === 0) {
    throw new Error('E_EBPF_INVALID_ELF: expected non-empty funcName');
  }
  const { buf, dv, bufLenBig, header, sections, readCString } = parseElf64HeaderAndSections(elfBuf);

  // 1. Strict ELF64 header checks (ET_REL, EM_BPF, zero program headers)
  if (header.e_type !== ET_REL) {
    throw new Error(`E_EBPF_INVALID_ELF: Expected e_type=ET_REL (1), got ${header.e_type}`);
  }
  if (header.e_machine !== EM_BPF) {
    throw new Error(`E_EBPF_INVALID_ELF: Expected e_machine=EM_BPF (247), got ${header.e_machine}`);
  }
  if (header.e_ehsize !== ELF64_EHDR_SIZE) {
    throw new Error(`E_EBPF_INVALID_ELF: Expected e_ehsize=${ELF64_EHDR_SIZE}, got ${header.e_ehsize}`);
  }
  if (header.e_entry !== 0n) {
    throw new Error(`E_EBPF_INVALID_ELF: Expected e_entry=0 for ET_REL, got 0x${header.e_entry.toString(16)}`);
  }
  if (header.e_flags !== 0) {
    throw new Error(`E_EBPF_INVALID_ELF: Expected e_flags=0 for EM_BPF ET_REL, got 0x${header.e_flags.toString(16)}`);
  }
  if (header.e_phnum !== 0 || header.e_phoff !== 0n || header.e_phentsize !== 0) {
    throw new Error(
      `E_EBPF_INVALID_ELF: Expected zero program headers (e_phnum=0, e_phoff=0, e_phentsize=0), ` +
        `got e_phnum=${header.e_phnum}, e_phoff=${header.e_phoff}, e_phentsize=${header.e_phentsize}`
    );
  }

  // 2a. Scan ALL section headers first for ANY relocation section (`SHT_REL` / `SHT_RELA` / `SHT_RELR`)
  for (const sec of sections) {
    if (sec.sh_type === SHT_REL || sec.sh_type === SHT_RELA || sec.sh_type === SHT_RELR) {
      throw new Error(
        `E_EBPF_RELOCATION_SECTION_FORBIDDEN: ELF64 contains forbidden relocation section "${sec.name}" ` +
          `(index=${sec.index}, sh_type=${sec.sh_type})`
      );
    }
  }

  // 2b. Scan ALL section headers against the exact minimal 6-section allowlist
  const nullSec = sections[0];
  if (
    !nullSec ||
    nullSec.name !== '' ||
    nullSec.sh_name !== 0 ||
    nullSec.sh_type !== SHT_NULL ||
    nullSec.sh_flags !== 0n ||
    nullSec.sh_addr !== 0n ||
    nullSec.sh_offset_big !== 0n ||
    nullSec.sh_size_big !== 0n ||
    nullSec.sh_link !== 0 ||
    nullSec.sh_info !== 0 ||
    nullSec.sh_addralign !== 0n ||
    nullSec.sh_entsize_big !== 0n
  ) {
    throw new Error(
      'E_EBPF_FORBIDDEN_ELF_SECTION: ELF64 section index 0 must be all-zero SHT_NULL ("")'
    );
  }

  const byName = new Map();
  for (let i = 1; i < sections.length; i++) {
    const sec = sections[i];
    if (!ALLOWED_NONNULL_EBPF_SECTIONS.has(sec.name)) {
      throw new Error(
        `E_EBPF_FORBIDDEN_ELF_SECTION: ELF64 contains forbidden section "${sec.name}" ` +
          `(index=${sec.index}, sh_type=${sec.sh_type})`
      );
    }
    if (byName.has(sec.name)) {
      throw new Error(
        `E_EBPF_AMBIGUOUS_SECTION: ELF64 contains duplicate section "${sec.name}" ` +
          `(indices [${byName.get(sec.name).index}, ${sec.index}])`
      );
    }
    byName.set(sec.name, sec);
  }

  for (const reqName of ALLOWED_NONNULL_EBPF_SECTIONS) {
    if (!byName.has(reqName)) {
      throw new Error(`E_EBPF_MISSING_SECTION: ELF64 missing required section "${reqName}"`);
    }
  }
  if (header.e_shnum !== 6 || sections.length !== 6) {
    throw new Error(
      `E_EBPF_FORBIDDEN_ELF_SECTION: Expected exact minimal 6-section table (e_shnum=6), got ${header.e_shnum}`
    );
  }

  // Validate bounds & non-overlap with ELF header, section header table, and sibling sections
  const shTableStart = header.e_shoff;
  const shTableEnd = header.e_shoff + BigInt(header.e_shnum) * BigInt(header.e_shentsize);
  function assertValidSectionBounds(sec) {
    const start = sec.sh_offset_big;
    const end = sec.sh_offset_big + sec.sh_size_big;
    if (start < BigInt(ELF64_EHDR_SIZE) || end > bufLenBig) {
      throw new Error(
        `E_EBPF_INVALID_SECTION_BOUNDS: ELF64 section "${sec.name}" ` +
          `[${start}, ${end}) exceeds valid file bounds [64, ${bufLenBig}]`
      );
    }
    if (start < shTableEnd && end > shTableStart) {
      throw new Error(
        `E_EBPF_INVALID_SECTION_BOUNDS: ELF64 section "${sec.name}" ` +
          `[${start}, ${end}) overlaps section header table [${shTableStart}, ${shTableEnd})`
      );
    }
  }

  const xdpSec = byName.get('xdp');
  const licenseSec = byName.get('license');
  const symtabSec = byName.get('.symtab');
  const strtabSec = byName.get('.strtab');
  const shstrtabSec = byName.get('.shstrtab');

  // xdp
  if (
    xdpSec.sh_type !== SHT_PROGBITS ||
    xdpSec.sh_flags !== SHF_ALLOC_EXEC ||
    xdpSec.sh_addr !== 0n ||
    xdpSec.sh_link !== 0 ||
    xdpSec.sh_info !== 0 ||
    xdpSec.sh_entsize_big !== 0n
  ) {
    throw new Error(
      `E_EBPF_INVALID_SECTION_ATTRS: section "xdp" must have SHT_PROGBITS (1) and exact sh_flags=0x6, ` +
        `got sh_type=${xdpSec.sh_type}, sh_flags=0x${xdpSec.sh_flags.toString(16)}`
    );
  }
  assertValidSectionBounds(xdpSec);
  if (xdpSec.sh_size_big === 0n || xdpSec.sh_size_big % 8n !== 0n) {
    throw new Error(
      `E_EBPF_INVALID_SECTION_ATTRS: section "xdp" size (${xdpSec.sh_size_big}) must be non-empty and 8-byte aligned`
    );
  }

  // license
  if (
    licenseSec.sh_type !== SHT_PROGBITS ||
    licenseSec.sh_flags !== SHF_ALLOC ||
    licenseSec.sh_addr !== 0n ||
    licenseSec.sh_link !== 0 ||
    licenseSec.sh_info !== 0 ||
    licenseSec.sh_entsize_big !== 0n
  ) {
    throw new Error(
      `E_EBPF_INVALID_SECTION_ATTRS: section "license" must have SHT_PROGBITS (1) and exact sh_flags=0x2, ` +
        `got sh_type=${licenseSec.sh_type}, sh_flags=0x${licenseSec.sh_flags.toString(16)}`
    );
  }
  assertValidSectionBounds(licenseSec);
  const licenseOff = Number(licenseSec.sh_offset_big);
  const licenseSize = Number(licenseSec.sh_size_big);
  const licenseBytes = buf.slice(licenseOff, licenseOff + licenseSize);
  if (
    licenseBytes.length !== 4 ||
    licenseBytes[0] !== 0x47 ||
    licenseBytes[1] !== 0x50 ||
    licenseBytes[2] !== 0x4c ||
    licenseBytes[3] !== 0x00
  ) {
    throw new Error(
      `E_EBPF_INVALID_SECTION_ATTRS: section "license" must contain exact "GPL\\0", got ${licenseBytes.length} bytes`
    );
  }

  // .strtab
  if (
    strtabSec.sh_type !== SHT_STRTAB ||
    strtabSec.sh_flags !== 0n ||
    strtabSec.sh_addr !== 0n ||
    strtabSec.sh_link !== 0 ||
    strtabSec.sh_info !== 0 ||
    strtabSec.sh_entsize_big !== 0n
  ) {
    throw new Error(
      `E_EBPF_INVALID_SECTION_ATTRS: section ".strtab" must have SHT_STRTAB (3) and sh_flags=0, ` +
        `got sh_type=${strtabSec.sh_type}, sh_flags=0x${strtabSec.sh_flags.toString(16)}`
    );
  }
  assertValidSectionBounds(strtabSec);
  const strtabOff = Number(strtabSec.sh_offset_big);
  const strtabSize = Number(strtabSec.sh_size_big);
  if (strtabSize === 0 || buf[strtabOff] !== 0 || buf[strtabOff + strtabSize - 1] !== 0) {
    throw new Error('E_EBPF_INVALID_SECTION_ATTRS: section ".strtab" must be non-empty and NUL-delimited');
  }

  // .shstrtab
  if (
    shstrtabSec.index !== header.e_shstrndx ||
    shstrtabSec.sh_type !== SHT_STRTAB ||
    shstrtabSec.sh_flags !== 0n ||
    shstrtabSec.sh_addr !== 0n ||
    shstrtabSec.sh_link !== 0 ||
    shstrtabSec.sh_info !== 0 ||
    shstrtabSec.sh_entsize_big !== 0n
  ) {
    throw new Error(
      `E_EBPF_INVALID_SECTION_ATTRS: section ".shstrtab" must match e_shstrndx (${header.e_shstrndx}), ` +
        'SHT_STRTAB (3), and sh_flags=0'
    );
  }
  assertValidSectionBounds(shstrtabSec);
  const shstrtabOff = Number(shstrtabSec.sh_offset_big);
  const shstrtabSize = Number(shstrtabSec.sh_size_big);
  if (shstrtabSize === 0 || buf[shstrtabOff] !== 0 || buf[shstrtabOff + shstrtabSize - 1] !== 0) {
    throw new Error('E_EBPF_INVALID_SECTION_ATTRS: section ".shstrtab" must be non-empty and NUL-delimited');
  }

  // .symtab
  if (
    symtabSec.sh_type !== SHT_SYMTAB ||
    symtabSec.sh_flags !== 0n ||
    symtabSec.sh_addr !== 0n ||
    symtabSec.sh_entsize_big !== BigInt(ELF64_SYM_SIZE) ||
    symtabSec.sh_link !== strtabSec.index ||
    symtabSec.sh_info !== 1
  ) {
    throw new Error(
      `E_EBPF_INVALID_SECTION_ATTRS: section ".symtab" must have SHT_SYMTAB (2), sh_flags=0, ` +
        `sh_entsize=24, sh_link=${strtabSec.index}, sh_info=1 (got sh_type=${symtabSec.sh_type}, ` +
        `sh_flags=0x${symtabSec.sh_flags.toString(16)}, sh_entsize=${symtabSec.sh_entsize_big}, ` +
        `sh_link=${symtabSec.sh_link}, sh_info=${symtabSec.sh_info})`
    );
  }
  assertValidSectionBounds(symtabSec);
  if (symtabSec.sh_size_big < BigInt(ELF64_SYM_SIZE) || symtabSec.sh_size_big % BigInt(ELF64_SYM_SIZE) !== 0n) {
    throw new Error('E_EBPF_INVALID_SECTION_BOUNDS: section ".symtab" size must be a positive multiple of 24');
  }

  // Pairwise non-overlap across all 5 non-null sections
  const nonNullRanges = [xdpSec, licenseSec, symtabSec, strtabSec, shstrtabSec]
    .map((s) => ({ name: s.name, start: s.sh_offset_big, end: s.sh_offset_big + s.sh_size_big }))
    .sort((a, b) => (a.start < b.start ? -1 : a.start > b.start ? 1 : 0));
  for (let i = 1; i < nonNullRanges.length; i++) {
    if (nonNullRanges[i].start < nonNullRanges[i - 1].end) {
      throw new Error(
        `E_EBPF_INVALID_SECTION_BOUNDS: ELF64 sections "${nonNullRanges[i - 1].name}" and "${nonNullRanges[i].name}" overlap`
      );
    }
  }

  // 3. Exhaustively validate ALL `.symtab` entries: ONLY null symbol (index 0) + sole global STT_FUNC `<funcName>`
  const symtabOff = Number(symtabSec.sh_offset_big);
  const symCount = Number(symtabSec.sh_size_big / BigInt(ELF64_SYM_SIZE));
  const funcMatches = [];

  for (let i = 0; i < symCount; i++) {
    const off = symtabOff + i * ELF64_SYM_SIZE;
    const st_name = dv.getUint32(off + 0, true);
    const st_info = buf[off + 4];
    const st_other = buf[off + 5];
    const st_shndx = dv.getUint16(off + 6, true);
    const st_value_bigint = dv.getBigUint64(off + 8, true);
    const st_size_bigint = dv.getBigUint64(off + 16, true);

    if (i === 0) {
      if (
        st_name !== 0 ||
        st_info !== 0 ||
        st_other !== 0 ||
        st_shndx !== SHN_UNDEF ||
        st_value_bigint !== 0n ||
        st_size_bigint !== 0n
      ) {
        throw new Error('E_EBPF_FORBIDDEN_SYMBOL: .symtab entry 0 must be the all-zero null symbol');
      }
      continue;
    }

    const name = readCString(strtabOff, strtabSize, st_name);
    const st_bind = st_info >> 4;
    const st_type = st_info & 0x0f;

    if (st_shndx === SHN_UNDEF || st_shndx >= SHN_LORESERVE) {
      throw new Error(
        `E_EBPF_FORBIDDEN_SYMBOL: .symtab entry ${i} ("${name}") has forbidden undefined/special ` +
          `st_shndx=0x${st_shndx.toString(16)} (external/map/helper relocation symbols forbidden)`
      );
    }
    if (name !== funcName) {
      throw new Error(
        `E_EBPF_FORBIDDEN_SYMBOL: .symtab entry ${i} ("${name}") is forbidden; ` +
          `only NULL + sole global STT_FUNC "${funcName}" allowed`
      );
    }
    if (st_bind !== STB_GLOBAL || st_type !== STT_FUNC || st_other !== 0) {
      throw new Error(
        `E_EBPF_FORBIDDEN_SYMBOL: .symtab entry ${i} ("${name}") must be STB_GLOBAL/STT_FUNC/STV_DEFAULT, ` +
          `got bind=${st_bind}/type=${st_type}/other=${st_other}`
      );
    }
    if (
      st_shndx !== xdpSec.index ||
      st_value_bigint !== 0n ||
      st_size_bigint !== xdpSec.sh_size_big
    ) {
      throw new Error(
        `E_EBPF_SYMBOL_SECTION_MISMATCH: symbol "${name}" must bind to xdp section ${xdpSec.index} ` +
          `at st_value=0, st_size=${xdpSec.sh_size_big} (got st_shndx=${st_shndx}, ` +
          `st_value=${st_value_bigint}, st_size=${st_size_bigint})`
      );
    }

    funcMatches.push({
      sym_index: i,
      name,
      st_info,
      st_bind,
      st_type,
      st_other,
      st_shndx,
      st_value: Number(st_value_bigint),
      st_size: Number(st_size_bigint),
      st_value_bigint,
      st_size_bigint,
      symtab_section_index: symtabSec.index,
      strtab_section_index: strtabSec.index,
    });
  }

  if (symCount !== 2 || funcMatches.length !== 1) {
    throw new Error(
      `E_EBPF_FORBIDDEN_SYMBOL: .symtab must contain exactly 2 entries (NULL + "${funcName}"), ` +
        `found symCount=${symCount}, matches=${funcMatches.length}`
    );
  }

  const xdpOff = Number(xdpSec.sh_offset_big);
  const xdpSize = Number(xdpSec.sh_size_big);
  const xdpSection = {
    index: xdpSec.index,
    name: xdpSec.name,
    sh_type: xdpSec.sh_type,
    sh_flags: xdpSec.sh_flags,
    sh_offset: xdpOff,
    sh_size: xdpSize,
    type: xdpSec.sh_type,
    flags: xdpSec.sh_flags,
    offset: xdpOff,
    size: xdpSize,
    bytes: buf.slice(xdpOff, xdpOff + xdpSize),
  };
  const licenseSection = {
    index: licenseSec.index,
    name: licenseSec.name,
    sh_type: licenseSec.sh_type,
    sh_flags: licenseSec.sh_flags,
    sh_offset: licenseOff,
    sh_size: licenseSize,
    type: licenseSec.sh_type,
    flags: licenseSec.sh_flags,
    offset: licenseOff,
    size: licenseSize,
    bytes: licenseBytes,
  };

  return {
    header,
    sectionCount: sections.length,
    sectionNames: sections.map((s) => s.name),
    xdpSection,
    licenseSection,
    license: 'GPL',
    symbol: funcMatches[0],
    symtabCount: symCount,
    relocationFreeObjectProfileVerified: true,
  };
}

/* =========================================================================
 * 6. Unverified Candidate Identity (Producer-Side ONLY — NEVER issues impl_cert)
 * ========================================================================= */

export function computeXdpCandidateIdentity({ funcName, prog, bytecode, elfBytes }) {
  const maxSteps = fuelFor(prog);
  const specLayer = computeSpecId({
    pure_spec_ast: { kind: 'xdp_packet_filter', name: funcName, body: prog },
    spec_sem_id: 'noble-xdp-spec/v1',
  });

  const contractLayer = computeContractId({
    spec_id: specLayer.spec_id,
    types: {
      params: [{ name: 'pkt', type: 'xdp_md_readonly_slice_u8' }],
      ret: 'xdp_verdict_u64',
    },
    ownership: {
      pkt: 'borrow_immutable_bounded',
      stack: 'local_private_le_512b',
    },
    capabilities: ['pkt_read_bounded'],
    sparse_grades: {
      max_stack_bytes: MAX_STACK_BYTES,
      max_steps: maxSteps,
    },
  });

  const abiLayer = computeAbiId({
    contract_id: contractLayer.contract_id,
    target: 'ebpf-xdp-bpfel',
    // Explicitly binds the `EbpfXdpSem.XdpCtx.noWrap` 64-bit address-domain precondition
    // (`data <= data_end && data + pkt_len < 2^64 && data + 65536 < 2^64`, 65,536 B headroom).
    calling_conv: 'linux-ebpf-xdp-r1-ctx+nowrap64k',
    max_stack_bytes: MAX_STACK_BYTES,
    allowed_clobbers: ['r0', 'r1', 'r2', 'r3', 'r4', 'r5'],
  });

  const artifactBlake3 = blake3Hex(bytecode);
  const elfBlake3 = blake3Hex(elfBytes);

  return {
    spec_id: specLayer.spec_id,
    contract_id: contractLayer.contract_id,
    abi_id: abiLayer.abi_id,
    artifact_blake3: artifactBlake3,
    bytecode_blake3: artifactBlake3,
    elf_blake3: elfBlake3,
    verified: false,
    trust_role: 'untrusted_compiler_candidate',
  };
}

/**
 * Compile a `.nssa` XDP source file end-to-end into an `EM_BPF` ELF64 object +
 * unverified candidate identity. Verified `impl_cert`s are minted EXCLUSIVELY by
 * the consumer verifier (`verify-ebpf-xdp.mjs`) after kernel proof replay.
 */
export function compileNssaXdpSource(source, { outElfPath = null } = {}) {
  const { funcName, prog, textualLoads } = parseNssaXdpSource(source);
  if (!wfXdpProg(0, prog)) {
    throw new Error(`XDP program "${funcName}" failed static packet-bounds well-formedness check`);
  }
  const insns = compileXdpProgToEbpf(prog);
  if (!checkStackBound512(insns)) {
    throw new Error(`XDP program "${funcName}" violated static <= 512 B stack bound`);
  }
  const bytecode = encodeEbpfProgram(insns);
  const elfBytes = buildEbpfElf64({ funcName, bytecode, license: 'GPL' });
  if (outElfPath) {
    fs.mkdirSync(path.dirname(outElfPath), { recursive: true });
    fs.writeFileSync(outElfPath, elfBytes);
  }
  const candidate_identity = computeXdpCandidateIdentity({ funcName, prog, bytecode, elfBytes });
  return {
    funcName,
    prog,
    textualLoads,
    insns,
    instrCount: insns.length,
    bytecode,
    byteLength: bytecode.length,
    elfBytes,
    elfLength: elfBytes.length,
    fuelBound: fuelFor(prog),
    candidate_identity,
  };
}

/* =========================================================================
 * 7. CLI Entrypoint
 * ========================================================================= */

const isMain = process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url);
if (isMain) {
  const args = process.argv.slice(2);
  const inputPath = args[0];
  const outIdx = args.indexOf('--out');
  const outPath = outIdx >= 0 ? args[outIdx + 1] : null;
  if (!inputPath) {
    console.error('Usage: ebpf-lower.mjs <input.nssa> [--out <output.o>]');
    process.exit(2);
  }
  const src = fs.readFileSync(inputPath, 'utf8');
  const res = compileNssaXdpSource(src, { outElfPath: outPath });
  console.log(
    JSON.stringify(
      {
        funcName: res.funcName,
        instrCount: res.instrCount,
        byteLength: res.byteLength,
        elfLength: res.elfLength,
        fuelBound: res.fuelBound,
        outElfPath: outPath,
        candidate_identity: res.candidate_identity,
      },
      null,
      2
    )
  );
}
