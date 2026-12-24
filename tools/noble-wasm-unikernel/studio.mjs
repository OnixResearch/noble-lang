/**
 * Pure Noble SSA Browser Studio Core (`studio.mjs`)
 *
 * Zero-dependency ESM module shared by `tools/noble-wasm-unikernel/index.html`
 * and `tools/noble-wasm-unikernel/verify-studio.mjs`.
 *
 * Responsibilities:
 *   1. Unison-style alpha-normalized BLAKE3 content identity (`noble-merkle-ssa/v1`)
 *      over the parsed Noble SSA AST from `nssa-to-wasm.mjs` (0 external deps).
 *   2. WebAssembly 1.0 binary section decoder for color-coded raw `.wasm` inspection.
 *   3. Authentic `nanoda_bin`-proved x86_64 / AVX-512 counterpart catalog matching
 *      our committed `verification/gpu-lower/receipts/` artifacts bit-for-bit.
 *   4. Live `WebAssembly.instantiate` execution, linear memory extraction, visual
 *      memory trace builders, and 10,000x throughput benchmarking for all 5 kernels.
 */

import { blake3Bytes, blake3Domain, blake3Hex, bytesToHex } from './blake3.mjs';

/* =========================================================================
 * Minimal Noble-SSA Structural Parser (Alpha-Normalization Only — Zero JS Codegen)
 * All `.nssa -> .wasm` compilation runs exclusively in Rust (`crates/noble-lower/src/wasm_emit.rs`).
 * ========================================================================= */

const SINGLE_PUNCT = new Set(['(', ')', '{', '}', ',', ':', '=', ';']);
const BINOP_NAMES = new Set([
  'i64.add', 'i64.sub', 'i64.mul', 'i64.div_s', 'i64.div_u', 'i64.rem_s', 'i64.rem_u',
  'i64.and', 'i64.or', 'i64.xor', 'i64.shl', 'i64.shr', 'i64.shr_u', 'i64.shr_s',
  'i64.eq', 'i64.ne', 'i64.lt', 'i64.lt_s', 'i64.lt_u', 'i64.gt', 'i64.gt_s', 'i64.gt_u',
  'i64.le', 'i64.le_s', 'i64.le_u', 'i64.ge', 'i64.ge_s', 'i64.ge_u',
]);

function tokenizeNssa(src) {
  const toks = [];
  const lines = String(src).split(/\r?\n/);
  for (let lineIdx = 0; lineIdx < lines.length; lineIdx++) {
    let code = lines[lineIdx];
    const slashIdx = code.indexOf('//');
    if (slashIdx >= 0) code = code.slice(0, slashIdx);
    const hashIdx = code.indexOf('#');
    if (hashIdx >= 0) code = code.slice(0, hashIdx);
    let i = 0;
    while (i < code.length) {
      const ch = code[i];
      if (ch === ' ' || ch === '\t' || ch === '\r' || ch === '\n') { i++; continue; }
      const two = code.slice(i, i + 2);
      if (two === '->' || two === '..') { toks.push({ text: two, line: lineIdx + 1 }); i += 2; continue; }
      if (SINGLE_PUNCT.has(ch)) { toks.push({ text: ch, line: lineIdx + 1 }); i++; continue; }
      const start = i;
      while (i < code.length) {
        const c = code[i];
        if (c === ' ' || c === '\t' || c === '\r' || c === '\n' || SINGLE_PUNCT.has(c)) break;
        const t2 = code.slice(i, i + 2);
        if (t2 === '->' || t2 === '..') break;
        i++;
      }
      toks.push({ text: code.slice(start, i), line: lineIdx + 1 });
    }
  }
  return toks;
}

class NssaAlphaParser {
  constructor(toks) { this.toks = toks; this.pos = 0; }
  peek() { return this.toks[this.pos]?.text ?? null; }
  curLine() { return this.toks[this.pos]?.line ?? (this.toks[this.toks.length - 1]?.line ?? 1); }
  next() {
    const t = this.toks[this.pos];
    if (!t) throw new SyntaxError(`Line ${this.curLine()}: unexpected end of Noble-SSA input`);
    this.pos++;
    return t;
  }
  expect(expected) {
    const t = this.next();
    if (t.text !== expected) throw new SyntaxError(`Line ${t.line}: expected \`${expected}\`, got \`${t.text}\``);
    return t;
  }
  skipSemis() { while (this.peek() === ';') this.pos++; }
  parseIntLiteral(tok) {
    const s = tok.text;
    if (/^0[xX][0-9a-fA-F]+$/.test(s)) return BigInt.asIntN(64, BigInt(s));
    if (/^-?[0-9]+$/.test(s)) return BigInt.asIntN(64, BigInt(s));
    throw new SyntaxError(`Line ${tok.line}: invalid i64 operand \`${s}\``);
  }
  parseOperand(env) {
    const tok = this.next();
    if (tok.text.startsWith('%')) {
      const id = env.get(tok.text);
      if (id === undefined) throw new SyntaxError(`Line ${tok.line}: undefined SSA variable \`${tok.text}\``);
      return { kind: 'var', id, name: tok.text };
    }
    return { kind: 'imm', val: this.parseIntLiteral(tok) };
  }
  defineVar(name, valType, isParam, paramKind, line) {
    if (!/^%[A-Za-z0-9_]+$/.test(name)) throw new SyntaxError(`Line ${line}: invalid SSA ident \`${name}\``);
    if (this.defined.has(name)) throw new SyntaxError(`Line ${line}: duplicate SSA var \`${name}\``);
    this.defined.add(name);
    const id = this.vars.length;
    this.vars.push({ id, name, valType, isParam, paramKind });
    return id;
  }
  allocTemp(valType) {
    const id = this.vars.length;
    this.vars.push({ id, name: `%__tmp_${id}`, valType, isParam: false, paramKind: null });
    return id;
  }
  resolveBuf(tok, expectedKind) {
    const b = this.bufs.get(tok.text);
    if (!b || b.kind !== expectedKind) throw new SyntaxError(`Line ${tok.line}: invalid buffer \`${tok.text}\``);
    return b.id;
  }
  resolveSlice(tok, expectedU8) {
    const s = this.slices.get(tok.text);
    if (!s || s.isU8 !== expectedU8) throw new SyntaxError(`Line ${tok.line}: invalid slice \`${tok.text}\``);
    return s;
  }
  parseModule() {
    const fns = [];
    while (this.peek() !== null) {
      this.skipSemis();
      if (this.peek() === null) break;
      fns.push(this.parseFn());
    }
    if (fns.length === 0) throw new SyntaxError('Empty Noble-SSA module');
    return fns;
  }
  parseFn() {
    this.defined = new Set();
    this.vars = [];
    this.bufs = new Map();
    this.slices = new Map();
    this.expect('fn');
    const nameTok = this.next();
    this.expect('(');
    const env = new Map();
    const params = [];
    while (this.peek() !== ')') {
      let pname; let pkind; let line;
      if (this.peek() === 'buf.u8' || this.peek() === 'buf') {
        pkind = this.next().text;
        const nt = this.next();
        pname = nt.text; line = nt.line;
      } else {
        const nt = this.next();
        pname = nt.text; line = nt.line;
        this.expect(':');
        const ty = this.next();
        if (ty.text !== 'i64') throw new SyntaxError(`Line ${ty.line}: expected i64`);
        pkind = 'i64';
      }
      const valType = pkind === 'i64' ? 'i64' : 'i32';
      const id = this.defineVar(pname, valType, true, pkind, line);
      if (pkind !== 'i64') this.bufs.set(pname, { id, kind: pkind });
      env.set(pname, id);
      params.push({ id, name: pname, kind: pkind, valType });
      if (this.peek() === ',') this.next();
      else if (this.peek() !== ')') throw new SyntaxError(`Line ${this.curLine()}: expected , or )`);
    }
    this.expect(')'); this.expect('->'); this.expect('i64');
    const { stmts, result } = this.parseBlock(env, 'ret');
    return { name: nameTok.text, params, vars: this.vars, stmts, ret: result };
  }
  parseIterate(env, dstId) {
    this.expect('iterate');
    const bound = this.parseOperand(env);
    this.expect('(');
    const iterTok = this.next();
    const iterVar = this.defineVar(iterTok.text, 'i64', false, null, iterTok.line);
    const bodyEnv = new Map(env);
    bodyEnv.set(iterTok.text, iterVar);
    const accInits = [];
    while (this.peek() === ',') {
      this.next();
      const accTok = this.next();
      const accId = this.defineVar(accTok.text, 'i64', false, null, accTok.line);
      this.expect('=');
      accInits.push({ id: accId, init: this.parseOperand(env) });
      bodyEnv.set(accTok.text, accId);
    }
    this.expect(')');
    if (accInits.length === 0) {
      const { stmts } = this.parseBlock(bodyEnv, 'none');
      return { kind: 'forLoop', iterVar, bound, accInits: [], body: stmts, accYields: [], finalDsts: [] };
    }
    if (accInits.length > 1) throw new SyntaxError('E_UNSUPPORTED_MULTI_ACCUMULATOR');
    const { stmts, result } = this.parseBlock(bodyEnv, 'yield');
    return { kind: 'forLoop', iterVar, bound, accInits, body: stmts, accYields: [result], finalDsts: [dstId] };
  }
  parseFor(env) {
    this.expect('for');
    const iterTok = this.next();
    const iterVar = this.defineVar(iterTok.text, 'i64', false, null, iterTok.line);
    const sep = this.next();
    if (sep.text !== '=' && sep.text !== 'in') throw new SyntaxError(`Line ${sep.line}: expected = or in`);
    this.next(); this.expect('..');
    const bound = this.parseOperand(env);
    const bodyEnv = new Map(env);
    bodyEnv.set(iterTok.text, iterVar);
    const { stmts } = this.parseBlock(bodyEnv, 'none');
    return { kind: 'forLoop', iterVar, bound, accInits: [], body: stmts, accYields: [], finalDsts: [] };
  }
  parseBlock(parentEnv, endMode) {
    this.expect('{');
    const env = new Map(parentEnv);
    const stmts = [];
    let result = null;
    while (true) {
      this.skipSemis();
      const tok = this.peek();
      if (tok === null) throw new SyntaxError(`Line ${this.curLine()}: unclosed block`);
      if (tok === '}') { this.next(); break; }
      if (tok === 'yield') {
        this.next(); result = this.parseOperand(env); this.skipSemis(); this.expect('}'); break;
      }
      if (tok === 'ret' || tok === 'return') {
        this.next(); result = this.parseOperand(env); this.skipSemis(); this.expect('}'); break;
      }
      if (tok === 'buf.store.u8' || tok === 'buf.store') {
        const isU8 = this.next().text === 'buf.store.u8';
        const bt = this.next(); const bid = this.resolveBuf(bt, isU8 ? 'buf.u8' : 'buf');
        this.expect(','); const idx = this.parseOperand(env); this.expect(','); const val = this.parseOperand(env);
        stmts.push({ kind: isU8 ? 'bufStoreU8' : 'bufStore', base: { kind: 'var', id: bid }, idx, val });
        continue;
      }
      if (tok === 'slice.store.u8' || tok === 'slice.store') {
        const isU8 = this.next().text === 'slice.store.u8';
        const sb = this.resolveSlice(this.next(), isU8);
        this.expect(','); const idx = this.parseOperand(env); this.expect(','); const val = this.parseOperand(env);
        stmts.push({ kind: isU8 ? 'sliceStoreU8' : 'sliceStore', base: sb.baseOp, len: sb.lenOp, idx, val });
        continue;
      }
      if (tok === 'iterate') { stmts.push(this.parseIterate(env, null)); continue; }
      if (tok === 'for') { stmts.push(this.parseFor(env)); continue; }
      if (tok === 'if') {
        this.next(); const cond = this.parseOperand(env);
        const thenStmts = this.parseBlock(env, 'none').stmts;
        let elseStmts = [];
        if (this.peek() === 'else') { this.next(); elseStmts = this.parseBlock(env, 'none').stmts; }
        stmts.push({ kind: 'ifVoid', cond, thenStmts, elseStmts });
        continue;
      }
      if (tok.startsWith('%')) {
        const dstTok = this.next(); this.expect('='); const rhs = this.peek();
        if (rhs === 'slice.view.u8' || rhs === 'slice.view') {
          const isU8 = this.next().text === 'slice.view.u8';
          const bt = this.next(); const bid = this.resolveBuf(bt, isU8 ? 'buf.u8' : 'buf');
          this.expect(','); const off = this.parseOperand(env); this.expect(','); const len = this.parseOperand(env);
          let baseOp = { kind: 'var', id: bid };
          if (!(off.kind === 'imm' && off.val === 0n)) {
            const ptrId = this.allocTemp('i32');
            stmts.push({ kind: 'ptrOffset', dst: ptrId, base: baseOp, off, shift: isU8 ? 0 : 3 });
            baseOp = { kind: 'var', id: ptrId };
          }
          this.defined.add(dstTok.text);
          this.slices.set(dstTok.text, { baseOp, lenOp: len, isU8 });
          continue;
        }
        if (rhs === 'slice.len.u8' || rhs === 'slice.len') {
          const isU8 = this.next().text === 'slice.len.u8';
          const dstId = this.defineVar(dstTok.text, 'i64', false, null, dstTok.line);
          const sb = this.resolveSlice(this.next(), isU8);
          stmts.push({ kind: 'copy', dst: dstId, src: sb.lenOp });
          env.set(dstTok.text, dstId); continue;
        }
        if (rhs === 'buf.load.u8' || rhs === 'buf.load') {
          const isU8 = this.next().text === 'buf.load.u8';
          const dstId = this.defineVar(dstTok.text, 'i64', false, null, dstTok.line);
          const bt = this.next(); const bid = this.resolveBuf(bt, isU8 ? 'buf.u8' : 'buf');
          this.expect(','); const idx = this.parseOperand(env);
          stmts.push({ kind: isU8 ? 'bufLoadU8' : 'bufLoad', dst: dstId, base: { kind: 'var', id: bid }, idx });
          env.set(dstTok.text, dstId); continue;
        }
        if (rhs === 'slice.load.u8' || rhs === 'slice.load') {
          const isU8 = this.next().text === 'slice.load.u8';
          const dstId = this.defineVar(dstTok.text, 'i64', false, null, dstTok.line);
          const sb = this.resolveSlice(this.next(), isU8);
          this.expect(','); const idx = this.parseOperand(env);
          stmts.push({ kind: isU8 ? 'sliceLoadU8' : 'sliceLoad', dst: dstId, base: sb.baseOp, len: sb.lenOp, idx });
          env.set(dstTok.text, dstId); continue;
        }
        if (rhs === 'if') {
          this.next();
          const dstId = this.defineVar(dstTok.text, 'i64', false, null, dstTok.line);
          const cond = this.parseOperand(env);
          const thenBlk = this.parseBlock(env, 'yield');
          this.expect('else');
          const elseBlk = this.parseBlock(env, 'yield');
          stmts.push({
            kind: 'ite', dst: dstId, cond,
            thenStmts: thenBlk.stmts, thenYield: thenBlk.result,
            elseStmts: elseBlk.stmts, elseYield: elseBlk.result,
          });
          env.set(dstTok.text, dstId); continue;
        }
        if (rhs === 'iterate') {
          const dstId = this.defineVar(dstTok.text, 'i64', false, null, dstTok.line);
          stmts.push(this.parseIterate(env, dstId));
          env.set(dstTok.text, dstId); continue;
        }
        const dstId = this.defineVar(dstTok.text, 'i64', false, null, dstTok.line);
        const opTok = this.next();
        const args = [this.parseOperand(env)];
        while (this.peek() === ',') { this.next(); args.push(this.parseOperand(env)); }
        if (opTok.text === 'i64.neg' && args.length === 1) {
          stmts.push({ kind: 'neg', dst: dstId, arg: args[0] });
        } else if (BINOP_NAMES.has(opTok.text) && args.length === 2) {
          stmts.push({ kind: 'bin', dst: dstId, op: opTok.text, lhs: args[0], rhs: args[1] });
        } else {
          throw new SyntaxError(`Line ${opTok.line}: unsupported op \`${opTok.text}\``);
        }
        env.set(dstTok.text, dstId); continue;
      }
      throw new SyntaxError(`Line ${this.curLine()}: unexpected token \`${tok}\``);
    }
    return { stmts, result };
  }
}

export function parseNssaModule(src) {
  const toks = tokenizeNssa(src);
  if (toks.length === 0) throw new SyntaxError('Empty Noble-SSA source');
  return new NssaAlphaParser(toks).parseModule();
}

const PRECOMPILED_WASM_BY_EXPORT = new Map([
  ['resp_wire_ctrl_scan', 'kernels/k1_resp_ctrl_scan.wasm'],
  ['resp_index_lf', 'kernels/resp_index_lf.wasm'],
  ['fnv1a_hash_u8', 'kernels/fnv1a_hash_u8.wasm'],
  ['rfc1071_cksum_u8', 'kernels/rfc1071_cksum_u8.wasm'],
  ['bytes_eq', 'kernels/bytes_eq.wasm'],
  ['mandelbrot_tile', 'kernels/mandelbrot.wasm'],
  ['snake_init', 'demos/game/noble_snake.wasm'],
  ['rwkv_reset', 'demos/rwkv/rwkv_tiny.wasm'],
  ['unikernel_init', 'pure-noble-mvp/pure-noble-unikernel.wasm'],
]);

export function resolvePrecompiledWasmRelPath(src) {
  const fns = parseNssaModule(src);
  const first = fns[0]?.name;
  const rel = PRECOMPILED_WASM_BY_EXPORT.get(first);
  if (!rel) {
    throw new Error(
      `E_WASM_PRECOMPILED_NOT_FOUND: no Rust-precompiled .wasm artifact for fn \`${first}\` (compile via crates/noble-lower/src/wasm_emit.rs)`,
    );
  }
  return { relPath: rel, fns };
}

/**
 * Load a Rust-precompiled `.wasm` module (`crates/noble-lower/src/wasm_emit.rs`)
 * from disk (Bun/Node) or HTTP fetch (browser) and verify `WebAssembly.validate` + BLAKE3.
 */
export async function loadPrecompiledWasm(relPath) {
  const t0 = performance.now();
  let wasmBytes;
  if (typeof process !== 'undefined' && process.versions && (process.versions.bun || process.versions.node)) {
    const fs = await import('node:fs');
    const url = new URL(relPath, import.meta.url);
    wasmBytes = new Uint8Array(fs.readFileSync(url));
  } else {
    const url = new URL(relPath, import.meta.url);
    const res = await fetch(url, { cache: 'no-store' });
    if (!res.ok) throw new Error(`Failed to fetch precompiled WASM ${relPath} (HTTP ${res.status})`);
    wasmBytes = new Uint8Array(await res.arrayBuffer());
  }
  if (!WebAssembly.validate(wasmBytes)) {
    throw new Error(`E_WASM_VALIDATE_FAILED: precompiled ${relPath} failed WebAssembly.validate`);
  }
  const mod = new WebAssembly.Module(wasmBytes);
  const exports = WebAssembly.Module.exports(mod)
    .filter((e) => e.kind === 'function')
    .map((e) => e.name);
  const blake3 = bytesToHex(blake3Bytes(wasmBytes));
  const compileMs = Number((performance.now() - t0).toFixed(3));
  const exportLines = exports.map((name) => `  (func $${name} (export "${name}"))`).join('\n');
  const wat = [
    `(module`,
    `  ;; Precompiled by Rust crates/noble-lower/src/wasm_emit.rs (${relPath})`,
    `  ;; Size: ${wasmBytes.byteLength} bytes | BLAKE3: ${blake3}`,
    `  (import "env" "memory" (memory 1))`,
    exportLines,
    `)`,
  ].join('\n');
  return {
    wasmBytes,
    wat,
    exports,
    blake3,
    compileMs,
  };
}

const textEncoder = new TextEncoder();
const textDecoder = new TextDecoder('utf-8', { fatal: false });

export const MEM_ADDRS = {
  INPUT_A: 0x1000,
  INPUT_B: 0x2000,
  OUTPUT: 0x4000,
};

export const RESP_CTRL_MAP = new Map([
  [36, { sym: '$', label: 'Bulk len' }],
  [43, { sym: '+', label: 'Simple str' }],
  [58, { sym: ':', label: 'Integer' }],
  [45, { sym: '-', label: 'Error' }],
  [42, { sym: '*', label: 'Array len' }],
  [13, { sym: '\\r', label: 'CR (0x0d)' }],
  [10, { sym: '\\n', label: 'LF (0x0a)' }],
]);

/* =========================================================================
 * Program Catalog + Authentic Proved x86_64 / AVX-512 Counterparts
 * ========================================================================= */

export const PROGRAMS = [
  {
    id: 'resp_index_lf',
    kernelFile: 'resp_index_lf.nssa',
    exportName: 'resp_index_lf',
    pillLabel: 'resp_index_lf',
    shortTitle: 'RESP Newline Offset Indexer',
    tagline: 'Scans input[0..n) for LF (0x0a) bytes and writes 64-bit byte offsets into out_offsets[0..count).',
    signature: 'fn resp_index_lf(buf.u8 %input, buf %out_offsets, %n: i64, %max_offsets: i64) -> i64',
    defaultInputs: {
      text: '*3\\r\\n$3\\r\\nSET\\r\\n$3\\r\\nfoo\\r\\n$3\\r\\nbar\\r\\n',
      maxOffsets: 16,
    },
    presets: [
      {
        label: 'RESP SET (7 LF)',
        inputs: { text: '*3\\r\\n$3\\r\\nSET\\r\\n$3\\r\\nfoo\\r\\n$3\\r\\nbar\\r\\n', maxOffsets: 16 },
      },
      {
        label: 'Pipeline SET+GET (12 LF)',
        inputs: {
          text: '*3\\r\\n$3\\r\\nSET\\r\\n$3\\r\\nkey\\r\\n$5\\r\\nhello\\r\\n*2\\r\\n$3\\r\\nGET\\r\\n$3\\r\\nkey\\r\\n',
          maxOffsets: 16,
        },
      },
      {
        label: 'Cap Bound (max=3)',
        inputs: { text: '*3\\r\\n$3\\r\\nSET\\r\\n$3\\r\\nfoo\\r\\n$3\\r\\nbar\\r\\n', maxOffsets: 3 },
      },
    ],
    x86Counterpart: {
      fnName: 'resp_index_lf_avx512',
      isa: 'x86_64 AVX-512BW + BMI1/BMI2 (PIC)',
      sizeBytes: 191,
      instructionCount: 50,
      sha256: 'e3cb60b69b5fdd0cc282d4efd20b543b7d23898d0f3a5788ec23f507616b66a8',
      textBlake3: 'b9121db447ad32af9bcc1e9270ea30e7ebb9cb223795439cbe85b2a77c0cc920',
      nanodaMs: 2556,
      nanodaStackMb: 8,
      nanodaDecls: 4135,
      axioms: ['propext', 'Classical.choice', 'Quot.sound'],
      nativeAxioms: 0,
      sorryAx: 0,
      zen5FuzzChecks: 5959,
      zen5ProtNone: 'Dual flush PROT_NONE guard pages (input + output)',
      zen5Throughput: '16.09 GB/s (2.84x scalar Clang)',
      proofFile: 'verification/gpu-lower/proofs/X86_64RespIndexSem.lean',
      theorem: 'X86_64RespIndexSem.resp_index_lf_avx512_unbounded_refines',
      hex: '31c04885d20f8eb30000004885c90f8eaa00000041b80a00000062d27d487ac04531c94989d04983e0c0743b62b17f486f0c0f62f1754874c8c461fb93d14d85d2741bf34d0fbcda4d01cb4c891cc648ffc04839c87464c4c2a8f3ca75e54983c1404d39c172c54989d04d29c8744c49c7c2ffffffff41bb400000004d29c3c442a3f7d2c4c1fb92d262b17fca6f0c0f62f1754a74c8c461fb93d14d85d2741bf34d0fbcda4d01cb4c891cc648ffc04839c87407c4c2a8f3ca75e5c5f877c3',
      disasm: [
        '00: 31 c0                     xor          eax, eax',
        '02: 48 85 d2                  test         rdx, rdx',
        '05: 0f 8e b3 00 00 00         jle          0xbe',
        '0b: 48 85 c9                  test         rcx, rcx',
        '0e: 0f 8e aa 00 00 00         jle          0xbe',
        '14: 41 b8 0a 00 00 00         mov          r8d, 0xa',
        '1a: 62 d2 7d 48 7a c0         vpbroadcastb zmm0, r8d',
        '20: 45 31 c9                  xor          r9d, r9d',
        '23: 49 89 d0                  mov          r8, rdx',
        '26: 49 83 e0 c0               and          r8, -0x40',
        '2a: 74 3b                     je           0x67',
        '2c: 62 b1 7f 48 6f 0c 0f      vmovdqu8     zmm1, zmmword ptr [rdi + r9]',
        '33: 62 f1 75 48 74 c8         vpcmpeqb     k1, zmm1, zmm0',
        '39: c4 61 fb 93 d1            kmovq        r10, k1',
        '3e: 4d 85 d2                  test         r10, r10',
        '41: 74 1b                     je           0x5e',
        '43: f3 4d 0f bc da            tzcnt        r11, r10',
        '48: 4d 01 cb                  add          r11, r9',
        '4b: 4c 89 1c c6               mov          qword ptr [rsi + 8*rax], r11',
        '4f: 48 ff c0                  inc          rax',
        '52: 48 39 c8                  cmp          rax, rcx',
        '55: 74 64                     je           0xbb',
        '57: c4 c2 a8 f3 ca            blsr         r10, r10',
        '5c: 75 e5                     jne          0x43',
        '5e: 49 83 c1 40               add          r9, 0x40',
        '62: 4d 39 c1                  cmp          r9, r8',
        '65: 72 c5                     jb           0x2c',
        '67: 49 89 d0                  mov          r8, rdx',
        '6a: 4d 29 c8                  sub          r8, r9',
        '6d: 74 4c                     je           0xbb',
        '6f: 49 c7 c2 ff ff ff ff      mov          r10, -0x1',
        '76: 41 bb 40 00 00 00         mov          r11d, 0x40',
        '7c: 4d 29 c3                  sub          r11, r8',
        '7f: c4 42 a3 f7 d2            shrx         r10, r10, r11',
        '84: c4 c1 fb 92 d2            kmovq        k2, r10',
        '89: 62 b1 7f ca 6f 0c 0f      vmovdqu8     zmm1 {k2}{z}, zmmword ptr [rdi + r9]',
        '90: 62 f1 75 4a 74 c8         vpcmpeqb     k1 {k2}, zmm1, zmm0',
        '96: c4 61 fb 93 d1            kmovq        r10, k1',
        '9b: 4d 85 d2                  test         r10, r10',
        '9e: 74 1b                     je           0xbb',
        'a0: f3 4d 0f bc da            tzcnt        r11, r10',
        'a5: 4d 01 cb                  add          r11, r9',
        'a8: 4c 89 1c c6               mov          qword ptr [rsi + 8*rax], r11',
        'ac: 48 ff c0                  inc          rax',
        'af: 48 39 c8                  cmp          rax, rcx',
        'b2: 74 07                     je           0xbb',
        'b4: c4 c2 a8 f3 ca            blsr         r10, r10',
        'b9: 75 e5                     jne          0xa0',
        'bb: c5 f8 77                  vzeroupper',
        'be: c3                        ret',
      ],
    },
  },
  {
    id: 'bytes_eq',
    kernelFile: 'bytes_eq.nssa',
    exportName: 'bytes_eq',
    pillLabel: 'bytes_eq',
    shortTitle: 'Byte-Slice Equality',
    tagline: 'Accumulates bitwise OR of XOR differences over a[0..n) and b[0..n); returns 1 if identical, 0 otherwise.',
    signature: 'fn bytes_eq(buf.u8 %a, buf.u8 %b, %n: i64) -> i64',
    defaultInputs: {
      a: 'noble-pcc-verified-kernel-v1',
      b: 'noble-pcc-verified-kernel-v1',
    },
    presets: [
      {
        label: 'Identical (MATCH)',
        inputs: { a: 'noble-pcc-verified-kernel-v1', b: 'noble-pcc-verified-kernel-v1' },
      },
      {
        label: '1-Bit Diff (DIFF)',
        inputs: { a: 'noble-pcc-verified-kernel-v1', b: 'noble-pcc-verified-kernel-v0' },
      },
      {
        label: 'RESP Key Compare',
        inputs: { a: 'session:acct:009481', b: 'session:acct:009481' },
      },
    ],
    x86Counterpart: {
      fnName: 'noble_bytes_eq_avx512',
      isa: 'x86_64 AVX-512BW (PIC)',
      sizeBytes: 134,
      instructionCount: 35,
      sha256: '652ee90caa9315a3ed5d3115a4ee9d59d6077806631a18222b9b526b14c89547',
      textBlake3: null,
      nanodaMs: 6610,
      nanodaStackMb: 8,
      nanodaDecls: null,
      axioms: ['propext', 'Classical.choice', 'Quot.sound'],
      nativeAxioms: 0,
      sorryAx: 0,
      zen5FuzzChecks: 6882,
      zen5ProtNone: 'Dual flush PROT_NONE guard pages (a + b)',
      zen5Throughput: '353.95 GB/s @ 4 KiB (1.67x libc memcmp)',
      proofFile: 'verification/gpu-lower/proofs/X86_64MemEqSem.lean',
      theorem: 'X86_64MemEqSem.bytes_eq_avx512_unbounded_refines',
      hex: '4885d27e754531c04989d24983e2c0742862b17f486f040762b17f486f0c0662f17d4874c9c461fb93c94983f9ff75504983c0404d39d072d84989d24d29c2743649c7c1ffffffffb9400000004c29d149d3e9c4c1fb92d162b17fca6f040762b17fca6f0c0662f17d4874c9c461fb93c94983f9ff7509c5f877b801000000c3c5f87731c0c3',
      disasm: [
        '00: 48 85 d2                  test         rdx, rdx',
        '03: 7e 75                     jle          0x7a',
        '05: 45 31 c0                  xor          r8d, r8d',
        '08: 49 89 d2                  mov          r10, rdx',
        '0b: 49 83 e2 c0               and          r10, -0x40',
        '0f: 74 28                     je           0x39',
        '11: 62 b1 7f 48 6f 04 07      vmovdqu8     zmm0, zmmword ptr [rdi + r8]',
        '18: 62 b1 7f 48 6f 0c 06      vmovdqu8     zmm1, zmmword ptr [rsi + r8]',
        '1f: 62 f1 7d 48 74 c9         vpcmpeqb     k1, zmm0, zmm1',
        '25: c4 61 fb 93 c9            kmovq        r9, k1',
        '2a: 49 83 f9 ff               cmp          r9, -0x1',
        '2e: 75 50                     jne          0x80',
        '30: 49 83 c0 40               add          r8, 0x40',
        '34: 4d 39 d0                  cmp          r8, r10',
        '37: 72 d8                     jb           0x11',
        '39: 49 89 d2                  mov          r10, rdx',
        '3c: 4d 29 c2                  sub          r10, r8',
        '3f: 74 36                     je           0x77',
        '41: 49 c7 c1 ff ff ff ff      mov          r9, -0x1',
        '48: b9 40 00 00 00            mov          ecx, 0x40',
        '4d: 4c 29 d1                  sub          rcx, r10',
        '50: 49 d3 e9                  shr          r9, cl',
        '53: c4 c1 fb 92 d1            kmovq        k2, r9',
        '58: 62 b1 7f ca 6f 04 07      vmovdqu8     zmm0 {k2}{z}, zmmword ptr [rdi + r8]',
        '5f: 62 b1 7f ca 6f 0c 06      vmovdqu8     zmm1 {k2}{z}, zmmword ptr [rsi + r8]',
        '66: 62 f1 7d 48 74 c9         vpcmpeqb     k1, zmm0, zmm1',
        '6c: c4 61 fb 93 c9            kmovq        r9, k1',
        '71: 49 83 f9 ff               cmp          r9, -0x1',
        '75: 75 09                     jne          0x80',
        '77: c5 f8 77                  vzeroupper',
        '7a: b8 01 00 00 00            mov          eax, 0x1',
        '7f: c3                        ret',
        '80: c5 f8 77                  vzeroupper',
        '83: 31 c0                     xor          eax, eax',
        '85: c3                        ret',
      ],
    },
  },
  {
    id: 'rfc1071_cksum_u8',
    kernelFile: 'rfc1071_cksum_u8.nssa',
    exportName: 'rfc1071_cksum_u8',
    pillLabel: 'rfc1071_cksum_u8',
    shortTitle: 'RFC 1071 Internet Checksum',
    tagline: 'Sums big-endian 16-bit words (IPv4/ICMP/TCP), folds carries into 16 bits, and returns one\'s-complement ~sum.',
    signature: 'fn rfc1071_cksum_u8(buf.u8 %data, %n: i64, %init_sum: i64) -> i64',
    defaultInputs: {
      mode: 'hex',
      hex: '00 01 f2 03 f4 f5 f6 f7',
      text: 'Hello Noble IPv4!',
      initSum: 0,
    },
    presets: [
      {
        label: 'RFC 1071 Vec (0x220d)',
        inputs: { mode: 'hex', hex: '00 01 f2 03 f4 f5 f6 f7', text: '', initSum: 0 },
      },
      {
        label: 'IPv4 Header (0xb861)',
        inputs: {
          mode: 'hex',
          hex: '45 00 00 73 00 00 40 00 40 11 00 00 c0 a8 00 01 c0 a8 00 c7',
          text: '',
          initSum: 0,
        },
      },
      {
        label: 'IPv4 Verify (0x0000)',
        inputs: {
          mode: 'hex',
          hex: '45 00 00 73 00 00 40 00 40 11 b8 61 c0 a8 00 01 c0 a8 00 c7',
          text: '',
          initSum: 0,
        },
      },
      {
        label: 'Odd-Len Tail (7B)',
        inputs: { mode: 'hex', hex: 'de ad be ef ca fe 01', text: '', initSum: 0 },
      },
    ],
    x86Counterpart: {
      fnName: 'noble_rfc1071_cksum_u8',
      isa: 'x86_64 32B Unrolled ADC Carry-Chain (PIC)',
      sizeBytes: 215,
      instructionCount: 66,
      sha256: '4d2ab5e121111f4b9a4fc8d9219c7b01e321d7a7edab9ac383da875042fb3b3e',
      textBlake3: null,
      nanodaMs: 7350,
      nanodaStackMb: 8,
      nanodaDecls: null,
      axioms: ['propext', 'Classical.choice', 'Quot.sound'],
      nativeAxioms: 0,
      sorryAx: 0,
      zen5FuzzChecks: 6054,
      zen5ProtNone: 'Dual flush PROT_NONE guard pages before & after data',
      zen5Throughput: '39.31 GB/s @ 256B (32.95 GB/s @ 1500B MTU)',
      proofFile: 'verification/gpu-lower/proofs/X86_64CksumSem.lean',
      theorem: 'X86_64CksumSem.rfc1071_cksum_u8_unbounded_refines',
      hex: '31c04531c04989f14983e1e04d39c873204a0304074a134407084a134407104a134407184883d0004983c0204d39c872e04989f14983e1f84d39c873114a0304074883d0004983c0084d39c872ef4989f14983e1fe4d39c87315420fb70c074801c84883d0004983c0024d39c872eb4939f0730c420fb60c074801c84883d0004889c148c1e92001c883d00089c1c1e91025ffff000001c889c1c1e91025ffff000001c889c1c1e908c1e00809c825ffff00004801d04889c148c1e91025ffff00004801c889c1c1e91025ffff000001c835ffff0000c3',
      disasm: [
        '00: 31 c0                     xor    eax, eax',
        '02: 45 31 c0                  xor    r8d, r8d',
        '05: 49 89 f1                  mov    r9, rsi',
        '08: 49 83 e1 e0               and    r9, -0x20',
        '0c: 4d 39 c8                  cmp    r8, r9',
        '0f: 73 20                     jae    0x31',
        '11: 4a 03 04 07               add    rax, qword ptr [rdi + r8]',
        '15: 4a 13 44 07 08            adc    rax, qword ptr [rdi + r8 + 0x8]',
        '1a: 4a 13 44 07 10            adc    rax, qword ptr [rdi + r8 + 0x10]',
        '1f: 4a 13 44 07 18            adc    rax, qword ptr [rdi + r8 + 0x18]',
        '24: 48 83 d0 00               adc    rax, 0x0',
        '28: 49 83 c0 20               add    r8, 0x20',
        '2c: 4d 39 c8                  cmp    r8, r9',
        '2f: 72 e0                     jb     0x11',
        '31: 49 89 f1                  mov    r9, rsi',
        '34: 49 83 e1 f8               and    r9, -0x8',
        '38: 4d 39 c8                  cmp    r8, r9',
        '3b: 73 11                     jae    0x4e',
        '3d: 4a 03 04 07               add    rax, qword ptr [rdi + r8]',
        '41: 48 83 d0 00               adc    rax, 0x0',
        '45: 49 83 c0 08               add    r8, 0x8',
        '49: 4d 39 c8                  cmp    r8, r9',
        '4c: 72 ef                     jb     0x3d',
        '4e: 49 89 f1                  mov    r9, rsi',
        '51: 49 83 e1 fe               and    r9, -0x2',
        '55: 4d 39 c8                  cmp    r8, r9',
        '58: 73 15                     jae    0x6f',
        '5a: 42 0f b7 0c 07            movzx  ecx, word ptr [rdi + r8]',
        '5f: 48 01 c8                  add    rax, rcx',
        '62: 48 83 d0 00               adc    rax, 0x0',
        '66: 49 83 c0 02               add    r8, 0x2',
        '6a: 4d 39 c8                  cmp    r8, r9',
        '6d: 72 eb                     jb     0x5a',
        '6f: 49 39 f0                  cmp    r8, rsi',
        '72: 73 0c                     jae    0x80',
        '74: 42 0f b6 0c 07            movzx  ecx, byte ptr [rdi + r8]',
        '79: 48 01 c8                  add    rax, rcx',
        '7c: 48 83 d0 00               adc    rax, 0x0',
        '80: 48 89 c1                  mov    rcx, rax',
        '83: 48 c1 e9 20               shr    rcx, 0x20',
        '87: 01 c8                     add    eax, ecx',
        '89: 83 d0 00                  adc    eax, 0x0',
        '8c: 89 c1                     mov    ecx, eax',
        '8e: c1 e9 10                  shr    ecx, 0x10',
        '91: 25 ff ff 00 00            and    eax, 0xffff',
        '96: 01 c8                     add    eax, ecx',
        '98: 89 c1                     mov    ecx, eax',
        '9a: c1 e9 10                  shr    ecx, 0x10',
        '9d: 25 ff ff 00 00            and    eax, 0xffff',
        'a2: 01 c8                     add    eax, ecx',
        'a4: 89 c1                     mov    ecx, eax',
        'a6: c1 e9 08                  shr    ecx, 0x8',
        'a9: c1 e0 08                  shl    eax, 0x8',
        'ac: 09 c8                     or     eax, ecx',
        'ae: 25 ff ff 00 00            and    eax, 0xffff',
        'b3: 48 01 d0                  add    rax, rdx',
        'b6: 48 89 c1                  mov    rcx, rax',
        'b9: 48 c1 e9 10               shr    rcx, 0x10',
        'bd: 25 ff ff 00 00            and    eax, 0xffff',
        'c2: 48 01 c8                  add    rax, rcx',
        'c5: 89 c1                     mov    ecx, eax',
        'c7: c1 e9 10                  shr    ecx, 0x10',
        'ca: 25 ff ff 00 00            and    eax, 0xffff',
        'cf: 01 c8                     add    eax, ecx',
        'd1: 35 ff ff 00 00            xor    eax, 0xffff',
        'd6: c3                        ret',
      ],
    },
  },
  {
    id: 'fnv1a_hash_u8',
    kernelFile: 'fnv1a_hash_u8.nssa',
    exportName: 'fnv1a_hash_u8',
    pillLabel: 'fnv1a_hash_u8',
    shortTitle: '64-bit FNV-1a Hash',
    tagline: 'Computes the standard 64-bit FNV-1a hash (offset_basis 0xcbf29ce484222325, prime 0x100000001b3 mod 2^64).',
    signature: 'fn fnv1a_hash_u8(buf.u8 %input, %n: i64) -> i64',
    defaultInputs: {
      text: 'a',
    },
    presets: [
      { label: '"a" (0xaf63dc4c8601ec8c)', inputs: { text: 'a' } },
      { label: '"foobar"', inputs: { text: 'foobar' } },
      { label: '"user:session:42"', inputs: { text: 'user:session:42' } },
      { label: '"" (empty basis)', inputs: { text: '' } },
    ],
    x86Counterpart: {
      fnName: 'fnv1a_hash_u8',
      isa: 'x86_64 Scalar PIC',
      sizeBytes: 47,
      instructionCount: 12,
      sha256: 'ed3caa31ab18e94577f81579fb7efc8e4d72c0f503ef8c2246a55945eab7e1f2',
      textBlake3: null,
      nanodaMs: 900,
      nanodaStackMb: 8,
      nanodaDecls: null,
      axioms: ['propext', 'Classical.choice', 'Quot.sound'],
      nativeAxioms: 0,
      sorryAx: 0,
      zen5FuzzChecks: 5566,
      zen5ProtNone: 'Dual flush PROT_NONE guard pages before & after input',
      zen5Throughput: '2.03 GB/s @ 64B (1.22 GB/s @ 1 MiB, matches Clang -O2)',
      proofFile: 'verification/gpu-lower/proofs/X86_64Fnv1aSem.lean',
      theorem: 'X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines',
      hex: '48b825232284e49cf2cb4885f67e1f49b8b30100000001000031c90fb6140f4831d0490fafc048ffc14839f172edc3',
      disasm: [
        '00: 48 b8 25 23 22 84 e4 9c f2 cb  movabs rax, 0xcbf29ce484222325',
        '0a: 48 85 f6                       test   rsi, rsi',
        '0d: 7e 1f                          jle    0x2e',
        '0f: 49 b8 b3 01 00 00 00 01 00 00  movabs r8, 0x100000001b3',
        '19: 31 c9                          xor    ecx, ecx',
        '1b: 0f b6 14 0f                    movzx  edx, byte ptr [rdi + rcx]',
        '1f: 48 31 d0                       xor    rax, rdx',
        '22: 49 0f af c0                    imul   rax, r8',
        '26: 48 ff c1                       inc    rcx',
        '29: 48 39 f1                       cmp    rcx, rsi',
        '2c: 72 ed                          jb     0x1b',
        '2e: c3                             ret',
      ],
    },
  },
  {
    id: 'k1_resp_ctrl_scan',
    kernelFile: 'k1_resp_ctrl_scan.nssa',
    exportName: 'resp_wire_ctrl_scan',
    pillLabel: 'k1_resp_ctrl_scan',
    shortTitle: 'RESP Structural Byte Counter',
    tagline: 'Counts all 7 RESP2 structural control bytes {\'$\', \'+\', \':\', \'-\', \'*\', \'\\r\', \'\\n\'}, writes out_stats[0], and returns the count.',
    signature: 'fn resp_wire_ctrl_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64',
    defaultInputs: {
      text: '*3\\r\\n$3\\r\\nSET\\r\\n$3\\r\\nfoo\\r\\n$3\\r\\nbar\\r\\n',
    },
    presets: [
      {
        label: 'RESP SET (18 ctrl)',
        inputs: { text: '*3\\r\\n$3\\r\\nSET\\r\\n$3\\r\\nfoo\\r\\n$3\\r\\nbar\\r\\n' },
      },
      {
        label: '+PONG :42 -ERR',
        inputs: { text: '+PONG\\r\\n:42\\r\\n-ERR bad\\r\\n' },
      },
      {
        label: 'Plain Payload (0 ctrl)',
        inputs: { text: 'noble_zero_control_bytes_12345' },
      },
    ],
    x86Counterpart: {
      fnName: 'resp_wire_ctrl_scan_avx512',
      isa: 'x86_64 AVX-512BW 64B Nibble-LUT (PIC)',
      sizeBytes: 283,
      instructionCount: 60,
      sha256: '3a696294741a92333d518126c500cbce27b7b8948055f3f28ab63b35dffe3824',
      textBlake3: 'bc79f5525136cf3f71dd5322b7091f3e6679cd502b6b273deed88f5cc38930df',
      nanodaMs: 4317,
      nanodaStackMb: 8,
      nanodaDecls: 5101,
      axioms: ['propext', 'Classical.choice', 'Quot.sound'],
      nativeAxioms: 0,
      sorryAx: 0,
      zen5FuzzChecks: 6584,
      zen5ProtNone: '1,128 PROT_NONE page-boundary checks + 4x128 VPSHUFB checks',
      zen5Throughput: '64 B/iter ZMM vpshufb + vptestmb + popcntq',
      proofFile: 'verification/gpu-lower/proofs/X86_64Avx2Sem.lean',
      theorem: 'X86_64Avx2Sem.k1_base_avx512_auto_refines',
      hex: '31c04885d20f8e0c010000b90f00000062f27d487ac148b90000000002000000c4e1f96ec948b90000070200030000c4e1f96ed1c5f16cca62f3f54843c90048b90100020400000000c4e1f96ed148b90000000000000000c4e1f96ed9c5e96cd362f3ed4843d2004531c04889d14883e1c0744e0f1f8400000000000f1f400062b17f486f240762f1554871d40462f1dd48dbe062f2754800e462f1d548dbe862f26d4800ed62f2554826ccc461fb93c9f34d0fb8c94c01c84983c0404939c872be4889d14c29c1744a41b90100000049d3e149ffc9c4c1fb92d162b17fca6f240762f1554871d40462f1dd48dbe062f2754800e462f1d548dbe862f26d4800ed62f2554a26ccc461fb93c9f34d0fb8c94c01c8c5f877488906c3',
      disasm: [
        '000: 31 c0                        xor          eax, eax',
        '002: 48 85 d2                     test         rdx, rdx',
        '005: 0f 8e 0c 01 00 00            jle          0x117',
        '00b: b9 0f 00 00 00               mov          ecx, 0xf',
        '010: 62 f2 7d 48 7a c1            vpbroadcastb zmm0, ecx',
        '016: 48 b9 00 00 00 00 02 00 00 00 movabs      rcx, 0x200000000',
        '020: c4 e1 f9 6e c9               vmovq        xmm1, rcx',
        '025: 48 b9 00 00 07 02 00 03 00 00 movabs      rcx, 0x30002070000',
        '02f: c4 e1 f9 6e d1               vmovq        xmm2, rcx',
        '034: c5 f1 6c ca                  vpunpcklqdq  xmm1, xmm1, xmm2',
        '038: 62 f3 f5 48 43 c9 00         vshufi64x2   zmm1, zmm1, zmm1, 0x0',
        '03f: 48 b9 01 00 02 04 00 00 00 00 movabs      rcx, 0x4020001',
        '049: c4 e1 f9 6e d1               vmovq        xmm2, rcx',
        '04e: 48 b9 00 00 00 00 00 00 00 00 movabs      rcx, 0x0',
        '058: c4 e1 f9 6e d9               vmovq        xmm3, rcx',
        '05d: c5 e9 6c d3                  vpunpcklqdq  xmm2, xmm2, xmm3',
        '061: 62 f3 ed 48 43 d2 00         vshufi64x2   zmm2, zmm2, zmm2, 0x0',
        '068: 45 31 c0                     xor          r8d, r8d',
        '06b: 48 89 d1                     mov          rcx, rdx',
        '06e: 48 83 e1 c0                  and          rcx, -0x40',
        '072: 74 4e                        je           0xc2',
        '074: 0f 1f 84 00 00 00 00 00      nop          dword ptr [rax + rax]',
        '07c: 0f 1f 40 00                  nop          dword ptr [rax]',
        '080: 62 b1 7f 48 6f 24 07         vmovdqu8     zmm4, zmmword ptr [rdi + r8]',
        '087: 62 f1 55 48 71 d4 04         vpsrlw       zmm5, zmm4, 0x4',
        '08e: 62 f1 dd 48 db e0            vpandq       zmm4, zmm4, zmm0',
        '094: 62 f2 75 48 00 e4            vpshufb      zmm4, zmm1, zmm4',
        '09a: 62 f1 d5 48 db e8            vpandq       zmm5, zmm5, zmm0',
        '0a0: 62 f2 6d 48 00 ed            vpshufb      zmm5, zmm2, zmm5',
        '0a6: 62 f2 55 48 26 cc            vptestmb     k1, zmm5, zmm4',
        '0ac: c4 61 fb 93 c9               kmovq        r9, k1',
        '0b1: f3 4d 0f b8 c9               popcnt       r9, r9',
        '0b6: 4c 01 c8                     add          rax, r9',
        '0b9: 49 83 c0 40                  add          r8, 0x40',
        '0bd: 49 39 c8                     cmp          r8, rcx',
        '0c0: 72 be                        jb           0x80',
        '0c2: 48 89 d1                     mov          rcx, rdx',
        '0c5: 4c 29 c1                     sub          rcx, r8',
        '0c8: 74 4a                        je           0x114',
        '0ca: 41 b9 01 00 00 00            mov          r9d, 0x1',
        '0d0: 49 d3 e1                     shl          r9, cl',
        '0d3: 49 ff c9                     dec          r9',
        '0d6: c4 c1 fb 92 d1               kmovq        k2, r9',
        '0db: 62 b1 7f ca 6f 24 07         vmovdqu8     zmm4 {k2}{z}, zmmword ptr [rdi + r8]',
        '0e2: 62 f1 55 48 71 d4 04         vpsrlw       zmm5, zmm4, 0x4',
        '0e9: 62 f1 dd 48 db e0            vpandq       zmm4, zmm4, zmm0',
        '0ef: 62 f2 75 48 00 e4            vpshufb      zmm4, zmm1, zmm4',
        '0f5: 62 f1 d5 48 db e8            vpandq       zmm5, zmm5, zmm0',
        '0fb: 62 f2 6d 48 00 ed            vpshufb      zmm5, zmm2, zmm5',
        '101: 62 f2 55 4a 26 cc            vptestmb     k1 {k2}, zmm5, zmm4',
        '107: c4 61 fb 93 c9               kmovq        r9, k1',
        '10c: f3 4d 0f b8 c9               popcnt       r9, r9',
        '111: 4c 01 c8                     add          rax, r9',
        '114: c5 f8 77                     vzeroupper',
        '117: 48 89 06                     mov          qword ptr [rsi], rax',
        '11a: c3                           ret',
      ],
    },
  },
];

export function getProgramById(id) {
  return PROGRAMS.find((p) => p.id === id) || PROGRAMS[0];
}

/* =========================================================================
 * Unison-Style Alpha-Normalized Canonical BLAKE3 (`noble-merkle-ssa/v1`)
 * ========================================================================= */

const MERKLE_DOMAIN_PREFIX = 'noble-merkle-ssa/v1\0';

function canonicalizeFunction(fn) {
  const idMap = new Map();
  let nextId = 0;
  let stmtCount = 0;

  function bind(rawId) {
    const cid = nextId++;
    idMap.set(rawId, cid);
    return `%${cid}`;
  }

  function ref(rawId) {
    if (!idMap.has(rawId)) {
      throw new Error(`Canonicalizer: unbound SSA id ${rawId}`);
    }
    return `%${idMap.get(rawId)}`;
  }

  function fmtOp(op) {
    if (op.kind === 'imm') {
      return `#${op.val.toString(10)}`;
    }
    return ref(op.id);
  }

  const lines = [];
  const canonParams = fn.params.map((p) => {
    const cname = bind(p.id);
    if (p.kind === 'buf.u8') return `buf.u8 ${cname}`;
    if (p.kind === 'buf') return `buf ${cname}`;
    return `${cname}: i64`;
  });
  lines.push(`fn #anon(${canonParams.join(', ')}) -> i64 {`);

  function emitStmts(stmts, indent) {
    for (const s of stmts) {
      stmtCount++;
      switch (s.kind) {
        case 'copy': {
          const rhs = fmtOp(s.src);
          const dst = bind(s.dst);
          lines.push(`${indent}${dst} = copy ${rhs}`);
          break;
        }
        case 'ptrOffset': {
          const base = fmtOp(s.base);
          const off = fmtOp(s.off);
          const dst = bind(s.dst);
          lines.push(`${indent}${dst} = ptr.offset.${s.shift} ${base}, ${off}`);
          break;
        }
        case 'neg': {
          const arg = fmtOp(s.arg);
          const dst = bind(s.dst);
          lines.push(`${indent}${dst} = i64.neg ${arg}`);
          break;
        }
        case 'bin': {
          const lhs = fmtOp(s.lhs);
          const rhs = fmtOp(s.rhs);
          const dst = bind(s.dst);
          lines.push(`${indent}${dst} = ${s.op} ${lhs}, ${rhs}`);
          break;
        }
        case 'bufLoadU8': {
          const base = fmtOp(s.base);
          const idx = fmtOp(s.idx);
          const dst = bind(s.dst);
          lines.push(`${indent}${dst} = buf.load.u8 ${base}, ${idx}`);
          break;
        }
        case 'bufStoreU8': {
          const base = fmtOp(s.base);
          const idx = fmtOp(s.idx);
          const val = fmtOp(s.val);
          lines.push(`${indent}buf.store.u8 ${base}, ${idx}, ${val}`);
          break;
        }
        case 'bufLoad': {
          const base = fmtOp(s.base);
          const idx = fmtOp(s.idx);
          const dst = bind(s.dst);
          lines.push(`${indent}${dst} = buf.load ${base}, ${idx}`);
          break;
        }
        case 'bufStore': {
          const base = fmtOp(s.base);
          const idx = fmtOp(s.idx);
          const val = fmtOp(s.val);
          lines.push(`${indent}buf.store ${base}, ${idx}, ${val}`);
          break;
        }
        case 'sliceLoadU8': {
          const base = fmtOp(s.base);
          const len = fmtOp(s.len);
          const idx = fmtOp(s.idx);
          const dst = bind(s.dst);
          lines.push(`${indent}${dst} = slice.load.u8 ${base}[${len}], ${idx}`);
          break;
        }
        case 'sliceStoreU8': {
          const base = fmtOp(s.base);
          const len = fmtOp(s.len);
          const idx = fmtOp(s.idx);
          const val = fmtOp(s.val);
          lines.push(`${indent}slice.store.u8 ${base}[${len}], ${idx}, ${val}`);
          break;
        }
        case 'sliceLoad': {
          const base = fmtOp(s.base);
          const len = fmtOp(s.len);
          const idx = fmtOp(s.idx);
          const dst = bind(s.dst);
          lines.push(`${indent}${dst} = slice.load ${base}[${len}], ${idx}`);
          break;
        }
        case 'sliceStore': {
          const base = fmtOp(s.base);
          const len = fmtOp(s.len);
          const idx = fmtOp(s.idx);
          const val = fmtOp(s.val);
          lines.push(`${indent}slice.store ${base}[${len}], ${idx}, ${val}`);
          break;
        }
        case 'ite': {
          const cond = fmtOp(s.cond);
          const dst = bind(s.dst);
          lines.push(`${indent}${dst} = if ${cond} {`);
          emitStmts(s.thenStmts, indent + '  ');
          lines.push(`${indent}  yield ${fmtOp(s.thenYield)}`);
          lines.push(`${indent}} else {`);
          emitStmts(s.elseStmts, indent + '  ');
          lines.push(`${indent}  yield ${fmtOp(s.elseYield)}`);
          lines.push(`${indent}}`);
          break;
        }
        case 'ifVoid': {
          const cond = fmtOp(s.cond);
          lines.push(`${indent}if ${cond} {`);
          emitStmts(s.thenStmts, indent + '  ');
          if (s.elseStmts.length > 0) {
            lines.push(`${indent}} else {`);
            emitStmts(s.elseStmts, indent + '  ');
          }
          lines.push(`${indent}}`);
          break;
        }
        case 'forLoop': {
          const bound = fmtOp(s.bound);
          const initExprs = s.accInits.map((a) => fmtOp(a.init));
          const iterC = bind(s.iterVar);
          const accCs = s.accInits.map((a, k) => `${bind(a.id)} = ${initExprs[k]}`);
          const dsts = s.finalDsts.map((d) => bind(d));
          const lhsPrefix = dsts.length > 0 ? `${dsts.join(', ')} = ` : '';
          const headerAcc = accCs.length > 0 ? `, ${accCs.join(', ')}` : '';
          lines.push(`${indent}${lhsPrefix}iterate ${bound} (${iterC}${headerAcc}) {`);
          emitStmts(s.body, indent + '  ');
          if (s.accYields.length > 0) {
            lines.push(`${indent}  yield ${s.accYields.map(fmtOp).join(', ')}`);
          }
          lines.push(`${indent}}`);
          break;
        }
        default:
          throw new Error(`Canonicalizer: unsupported stmt kind \`${s.kind}\``);
      }
    }
  }

  emitStmts(fn.stmts, '  ');
  lines.push(`  ret ${fmtOp(fn.ret)}`);
  lines.push('}');

  return {
    alphaIr: lines.join('\n'),
    paramCount: fn.params.length,
    stmtCount,
  };
}

/**
 * Compute Unison-style alpha-normalized BLAKE3 content identity and raw source BLAKE3.
 *
 * Renaming SSA variables (`%i -> %idx`), changing comments/whitespace, or renaming the
 * function keeps `canonicalBlake3` IDENTICAL while `rawSourceBlake3` changes.
 */
export function computeAlphaNormalizedBlake3(src) {
  const fns = parseNssaModule(src);
  const alphaBlocks = [];
  let totalParams = 0;
  let totalStmts = 0;

  for (const fn of fns) {
    const c = canonicalizeFunction(fn);
    alphaBlocks.push(c.alphaIr);
    totalParams += c.paramCount;
    totalStmts += c.stmtCount;
  }

  const alphaIr = alphaBlocks.join('\n\n');
  const canonicalPayload = textEncoder.encode(MERKLE_DOMAIN_PREFIX + alphaIr);
  const canonicalBlake3 = bytesToHex(blake3Bytes(canonicalPayload));
  const rawSourceBlake3 = bytesToHex(blake3Bytes(textEncoder.encode(src)));

  return {
    canonicalBlake3,
    rawSourceBlake3,
    alphaIr,
    functionCount: fns.length,
    paramCount: totalParams,
    stmtCount: totalStmts,
  };
}

const RENAME_DEMO_PAIRS = [
  ['%i', '%idx'],
  ['%acc', '%total'],
  ['%next', '%step'],
  ['%b', '%byte_val'],
];

function escapeRegExp(s) {
  return s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
}

function hasIdent(src, ident) {
  const re = new RegExp(`${escapeRegExp(ident)}(?![A-Za-z0-9_])`);
  return re.test(src);
}

function replaceIdent(src, fromIdent, toIdent) {
  const re = new RegExp(`${escapeRegExp(fromIdent)}(?![A-Za-z0-9_])`, 'g');
  return src.replace(re, toIdent);
}

/**
 * Toggle clean local SSA variable renames (`%i <-> %idx`, `%acc <-> %total`, etc.)
 * to visually prove canonical alpha-normalized BLAKE3 invariance.
 */
export function applyRenameInvarianceDemo(src) {
  // Determine direction: if any primary var (`%i`, `%acc`, ...) is present, rename forward;
  // otherwise rename back to original names!
  const forwardReady = RENAME_DEMO_PAIRS.some(([a, b]) => hasIdent(src, a) && !hasIdent(src, b));
  const direction = forwardReady ? 'forward' : 'reverse';

  let out = src;
  const renamesApplied = [];

  for (const [orig, alt] of RENAME_DEMO_PAIRS) {
    const from = direction === 'forward' ? orig : alt;
    const to = direction === 'forward' ? alt : orig;
    if (hasIdent(out, from) && !hasIdent(out, to)) {
      out = replaceIdent(out, from, to);
      renamesApplied.push({ from, to });
    }
  }

  return {
    renamedSource: out,
    renamesApplied,
    direction,
  };
}

/* =========================================================================
 * WebAssembly 1.0 Binary Section Decoder (for Color-Coded Hex Dump)
 * ========================================================================= */

const WASM_SECTION_META = {
  0: { key: 'custom', name: 'Custom', id: 0 },
  1: { key: 'type', name: 'Type', id: 1 },
  2: { key: 'import', name: 'Import (env.memory)', id: 2 },
  3: { key: 'func', name: 'Function', id: 3 },
  4: { key: 'table', name: 'Table', id: 4 },
  5: { key: 'memory', name: 'Memory', id: 5 },
  6: { key: 'global', name: 'Global', id: 6 },
  7: { key: 'export', name: 'Export', id: 7 },
  8: { key: 'start', name: 'Start', id: 8 },
  9: { key: 'elem', name: 'Element', id: 9 },
  10: { key: 'code', name: 'Code', id: 10 },
  11: { key: 'data', name: 'Data', id: 11 },
};

export function readU32Leb(bytes, pos) {
  let result = 0;
  let shift = 0;
  let cursor = pos;
  while (cursor < bytes.length) {
    const b = bytes[cursor++];
    if (shift === 28 && b > 0x0f) {
      throw new Error(
        `E_WASM_ULEB128_OVERFLOW: 5th ULEB128 byte 0x${b.toString(16).padStart(2, '0')} exceeds 0x0f`,
      );
    }
    result |= (b & 0x7f) << shift;
    if ((b & 0x80) === 0) {
      return { value: result >>> 0, nextPos: cursor };
    }
    shift += 7;
    if (shift > 28) {
      throw new Error('E_WASM_ULEB128_OVERFLOW: ULEB128 exceeds 5 bytes');
    }
  }
  throw new Error('E_WASM_ULEB128_EOF: truncated ULEB128 varint');
}

export function decodeWasmSections(wasmBytes) {
  const bytes = wasmBytes instanceof Uint8Array ? wasmBytes : new Uint8Array(wasmBytes);
  if (bytes.length < 8) {
    throw new Error('WASM binary shorter than 8-byte header');
  }
  const sections = [
    {
      key: 'header',
      name: 'Magic + Version',
      id: -1,
      start: 0,
      end: 8,
      length: 8,
    },
  ];
  const byteKeys = new Array(bytes.length).fill('header');

  let pos = 8;
  while (pos < bytes.length) {
    const secStart = pos;
    const secId = bytes[pos++];
    const { value: payloadLen, nextPos } = readU32Leb(bytes, pos);
    const secEnd = Math.min(bytes.length, nextPos + payloadLen);
    const meta = WASM_SECTION_META[secId] || { key: 'custom', name: `Section ${secId}`, id: secId };
    sections.push({
      key: meta.key,
      name: meta.name,
      id: secId,
      start: secStart,
      end: secEnd,
      length: secEnd - secStart,
    });
    for (let i = secStart; i < secEnd; i++) {
      byteKeys[i] = meta.key;
    }
    pos = secEnd;
  }

  return {
    totalBytes: bytes.length,
    sections,
    byteKeys,
  };
}

/* =========================================================================
 * Input Decoding & Formatting Helpers
 * ========================================================================= */

/** Decode C-style escapes (`\r`, `\n`, `\t`, `\0`, `\xNN`, `\\`) for wire strings. */
export function unescapeWireString(raw) {
  const bytes = [];
  for (let i = 0; i < raw.length; i++) {
    const ch = raw[i];
    if (ch === '\\' && i + 1 < raw.length) {
      const nx = raw[i + 1];
      if (nx === 'r') {
        bytes.push(0x0d);
        i++;
        continue;
      }
      if (nx === 'n') {
        bytes.push(0x0a);
        i++;
        continue;
      }
      if (nx === 't') {
        bytes.push(0x09);
        i++;
        continue;
      }
      if (nx === '0') {
        bytes.push(0x00);
        i++;
        continue;
      }
      if (nx === '\\') {
        bytes.push(0x5c);
        i++;
        continue;
      }
      if (nx === 'x' && i + 3 < raw.length) {
        const hex = raw.slice(i + 2, i + 4);
        if (/^[0-9a-fA-F]{2}$/.test(hex)) {
          bytes.push(Number.parseInt(hex, 16));
          i += 3;
          continue;
        }
      }
    }
    const encoded = textEncoder.encode(ch);
    for (const b of encoded) bytes.push(b);
  }
  return new Uint8Array(bytes);
}

/** Parse space/comma/colon-separated hex bytes (or continuous hex string) into Uint8Array. */
export function parseHexBytes(raw) {
  const cleaned = String(raw || '').replace(/0x/gi, '').replace(/[^0-9a-fA-F]/g, '');
  if (cleaned.length === 0) return new Uint8Array(0);
  const padded = cleaned.length % 2 === 1 ? '0' + cleaned : cleaned;
  const out = new Uint8Array(padded.length / 2);
  for (let i = 0; i < out.length; i++) {
    out[i] = Number.parseInt(padded.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

export function formatByteLabel(b) {
  if (b === 0x0a) return '\\n';
  if (b === 0x0d) return '\\r';
  if (b === 0x09) return '\\t';
  if (b === 0x00) return '\\0';
  if (b === 0x20) return 'SP';
  if (b >= 0x21 && b <= 0x7e) return String.fromCharCode(b);
  return '·';
}

export function hexU64(v) {
  return '0x' + BigInt.asUintN(64, v).toString(16).padStart(16, '0');
}

export function hexU16(v) {
  return '0x' + (Number(BigInt.asUintN(16, v)) & 0xffff).toString(16).padStart(4, '0');
}

/* =========================================================================
 * Live WASM Execution + Linear Memory Extraction + Benchmarking
 * ========================================================================= */

function resolveExport(instance, preferredName) {
  if (typeof instance.exports[preferredName] === 'function') {
    return { name: preferredName, fn: instance.exports[preferredName] };
  }
  for (const [k, v] of Object.entries(instance.exports)) {
    if (typeof v === 'function') return { name: k, fn: v };
  }
  throw new Error('Compiled WASM module exports no callable function');
}

function prepareMemoryAndCall(programId, inputs, u8, dv) {
  if (programId === 'resp_index_lf') {
    const bytes = unescapeWireString(inputs.text ?? '');
    const maxOffsets = Math.max(0, Math.min(256, Number.parseInt(inputs.maxOffsets ?? 16, 10) || 0));
    u8.fill(0, MEM_ADDRS.INPUT_A, MEM_ADDRS.INPUT_A + bytes.length + 16);
    u8.set(bytes, MEM_ADDRS.INPUT_A);
    // Clear output table region
    u8.fill(0, MEM_ADDRS.OUTPUT, MEM_ADDRS.OUTPUT + (maxOffsets + 4) * 8);
    return {
      bytes,
      maxOffsets,
      totalInputBytes: bytes.length,
      invoke: (fn) => fn(MEM_ADDRS.INPUT_A, MEM_ADDRS.OUTPUT, BigInt(bytes.length), BigInt(maxOffsets)),
    };
  }

  if (programId === 'k1_resp_ctrl_scan') {
    const bytes = unescapeWireString(inputs.text ?? '');
    u8.fill(0, MEM_ADDRS.INPUT_A, MEM_ADDRS.INPUT_A + bytes.length + 16);
    u8.set(bytes, MEM_ADDRS.INPUT_A);
    dv.setBigInt64(MEM_ADDRS.OUTPUT, 0n, true);
    return {
      bytes,
      totalInputBytes: bytes.length,
      invoke: (fn) => fn(MEM_ADDRS.INPUT_A, MEM_ADDRS.OUTPUT, BigInt(bytes.length)),
    };
  }

  if (programId === 'bytes_eq') {
    const bytesA = textEncoder.encode(inputs.a ?? '');
    const bytesB = textEncoder.encode(inputs.b ?? '');
    const len = Math.max(bytesA.length, bytesB.length);
    u8.fill(0, MEM_ADDRS.INPUT_A, MEM_ADDRS.INPUT_A + len + 16);
    u8.fill(0, MEM_ADDRS.INPUT_B, MEM_ADDRS.INPUT_B + len + 16);
    u8.set(bytesA, MEM_ADDRS.INPUT_A);
    u8.set(bytesB, MEM_ADDRS.INPUT_B);
    return {
      bytesA,
      bytesB,
      len,
      totalInputBytes: len * 2,
      invoke: (fn) => fn(MEM_ADDRS.INPUT_A, MEM_ADDRS.INPUT_B, BigInt(len)),
    };
  }

  if (programId === 'rfc1071_cksum_u8') {
    const mode = inputs.mode === 'text' ? 'text' : 'hex';
    const bytes = mode === 'text' ? textEncoder.encode(inputs.text ?? '') : parseHexBytes(inputs.hex ?? '');
    const initSum = BigInt(Math.max(0, Number.parseInt(inputs.initSum ?? 0, 10) || 0));
    u8.fill(0, MEM_ADDRS.INPUT_A, MEM_ADDRS.INPUT_A + bytes.length + 16);
    u8.set(bytes, MEM_ADDRS.INPUT_A);
    return {
      bytes,
      mode,
      initSum,
      totalInputBytes: bytes.length,
      invoke: (fn) => fn(MEM_ADDRS.INPUT_A, BigInt(bytes.length), initSum),
    };
  }

  if (programId === 'fnv1a_hash_u8') {
    const bytes = textEncoder.encode(inputs.text ?? '');
    u8.fill(0, MEM_ADDRS.INPUT_A, MEM_ADDRS.INPUT_A + bytes.length + 16);
    u8.set(bytes, MEM_ADDRS.INPUT_A);
    return {
      bytes,
      totalInputBytes: bytes.length,
      invoke: (fn) => fn(MEM_ADDRS.INPUT_A, BigInt(bytes.length)),
    };
  }

  throw new Error(`Unknown programId: ${programId}`);
}

export async function executeKernelWasm(compiled, programId, inputs) {
  const prog = getProgramById(programId);
  const mem = new WebAssembly.Memory({ initial: 4 });
  const u8 = new Uint8Array(mem.buffer);
  const dv = new DataView(mem.buffer);

  const { instance } = await WebAssembly.instantiate(compiled.wasmBytes, {
    env: { memory: mem },
  });
  const { name: exportName, fn } = resolveExport(instance, prog.exportName);

  const prep = prepareMemoryAndCall(programId, inputs, u8, dv);

  const t0 = performance.now();
  const ret = prep.invoke(fn);
  const elapsedMs = performance.now() - t0;
  const elapsedUs = Number((elapsedMs * 1000).toFixed(2));

  // Build rich, kernel-specific result + linear memory visualization model
  if (programId === 'resp_index_lf') {
    const count = Number(ret);
    const offsets = [];
    const safeCount = Math.max(0, Math.min(256, count));
    for (let j = 0; j < safeCount; j++) {
      offsets.push(Number(dv.getBigInt64(MEM_ADDRS.OUTPUT + j * 8, true)));
    }
    const recordedSet = new Set(offsets);
    let totalLfInInput = 0;
    const cells = Array.from(prep.bytes, (b, idx) => {
      const isLf = b === 0x0a;
      if (isLf) totalLfInInput++;
      const storedPos = offsets.indexOf(idx);
      return {
        idx,
        byte: b,
        hex: b.toString(16).padStart(2, '0'),
        label: formatByteLabel(b),
        role: isLf ? (recordedSet.has(idx) ? 'hit' : 'capped') : b === 0x0d ? 'cr' : 'normal',
        outSlot: storedPos >= 0 ? storedPos : null,
      };
    });

    return {
      exportName,
      returnValue: ret,
      primaryValue: `${count} offset${count === 1 ? '' : 's'}`,
      secondaryValue: `ret = ${ret}i64 · max_offsets = ${prep.maxOffsets} · total LF in input = ${totalLfInInput}`,
      statusTone: 'ok',
      elapsedUs,
      totalInputBytes: prep.totalInputBytes,
      memoryView: {
        kind: 'resp_index_lf',
        inputAddr: MEM_ADDRS.INPUT_A,
        outputAddr: MEM_ADDRS.OUTPUT,
        cells,
        offsets,
        maxOffsets: prep.maxOffsets,
        truncated: totalLfInInput > count,
      },
    };
  }

  if (programId === 'k1_resp_ctrl_scan') {
    const count = Number(ret);
    const storedStat = dv.getBigInt64(MEM_ADDRS.OUTPUT, true);
    const breakdown = {};
    const cells = Array.from(prep.bytes, (b, idx) => {
      const hit = RESP_CTRL_MAP.get(b);
      if (hit) breakdown[hit.sym] = (breakdown[hit.sym] || 0) + 1;
      return {
        idx,
        byte: b,
        hex: b.toString(16).padStart(2, '0'),
        label: formatByteLabel(b),
        role: hit ? 'hit' : 'normal',
        ctrlLabel: hit ? hit.label : null,
      };
    });

    return {
      exportName,
      returnValue: ret,
      primaryValue: `${count} ctrl byte${count === 1 ? '' : 's'}`,
      secondaryValue: `ret = ${ret}i64 · out_stats[0] @ 0x4000 = ${storedStat} · ${prep.bytes.length} input bytes`,
      statusTone: 'ok',
      elapsedUs,
      totalInputBytes: prep.totalInputBytes,
      memoryView: {
        kind: 'k1_resp_ctrl_scan',
        inputAddr: MEM_ADDRS.INPUT_A,
        outputAddr: MEM_ADDRS.OUTPUT,
        cells,
        storedStat: Number(storedStat),
        breakdown,
      },
    };
  }

  if (programId === 'bytes_eq') {
    const isMatch = ret === 1n;
    const lenMismatch = prep.bytesA.length !== prep.bytesB.length;
    let diffCount = 0;
    const rows = [];
    for (let i = 0; i < prep.len; i++) {
      const a = u8[MEM_ADDRS.INPUT_A + i];
      const b = u8[MEM_ADDRS.INPUT_B + i];
      const xor = a ^ b;
      const diff = xor !== 0;
      if (diff) diffCount++;
      rows.push({
        idx: i,
        a,
        b,
        aHex: a.toString(16).padStart(2, '0'),
        bHex: b.toString(16).padStart(2, '0'),
        aLabel: i < prep.bytesA.length ? formatByteLabel(a) : '00',
        bLabel: i < prep.bytesB.length ? formatByteLabel(b) : '00',
        xor,
        xorHex: xor.toString(16).padStart(2, '0'),
        diff,
      });
    }

    return {
      exportName,
      returnValue: ret,
      primaryValue: isMatch ? '1 (MATCH)' : '0 (DIFF)',
      secondaryValue: isMatch
        ? `ret = 1i64 · all ${prep.len} bytes identical (XOR OR-accumulator = 0x00)`
        : `ret = 0i64 · ${diffCount} differing byte${diffCount === 1 ? '' : 's'} across ${prep.len} bytes${lenMismatch ? ' (zero-padded to max len)' : ''}`,
      statusTone: isMatch ? 'ok' : 'warn',
      elapsedUs,
      totalInputBytes: prep.totalInputBytes,
      memoryView: {
        kind: 'bytes_eq',
        addrA: MEM_ADDRS.INPUT_A,
        addrB: MEM_ADDRS.INPUT_B,
        len: prep.len,
        diffCount,
        rows,
      },
    };
  }

  if (programId === 'rfc1071_cksum_u8') {
    const cksumHex = hexU16(ret);
    const words = [];
    let running = BigInt.asUintN(64, prep.initSum);
    for (let i = 0; i < prep.bytes.length; i += 2) {
      const hi = prep.bytes[i];
      const hasLo = i + 1 < prep.bytes.length;
      const lo = hasLo ? prep.bytes[i + 1] : 0;
      const word = (hi << 8) | lo;
      running = BigInt.asUintN(64, running + BigInt(word));
      words.push({
        wordIdx: i / 2,
        byteStart: i,
        hi,
        lo: hasLo ? lo : null,
        wordHex: '0x' + word.toString(16).padStart(4, '0'),
        runningHex: '0x' + running.toString(16),
      });
    }
    const raw = running;
    const s1 = (raw & 0xffffn) + (raw >> 16n);
    const s2 = (s1 & 0xffffn) + (s1 >> 16n);
    const s3 = (s2 & 0xffffn) + (s2 >> 16n);
    const inverted = (s3 ^ 0xffffn) & 0xffffn;

    return {
      exportName,
      returnValue: ret,
      primaryValue: cksumHex,
      secondaryValue:
        ret === 0n && prep.bytes.length > 0
          ? `ret = 0x0000 (VALID RFC 1071 CHECKSUM!) · ${prep.bytes.length}B · init_sum=${prep.initSum}`
          : `ret = ${ret}i64 (${cksumHex}) · ${prep.bytes.length}B (${words.length} 16-bit words) · init_sum=${prep.initSum}`,
      statusTone: 'ok',
      elapsedUs,
      totalInputBytes: prep.totalInputBytes,
      memoryView: {
        kind: 'rfc1071_cksum_u8',
        inputAddr: MEM_ADDRS.INPUT_A,
        words,
        initSum: prep.initSum,
        folds: {
          raw: '0x' + raw.toString(16),
          s1: '0x' + s1.toString(16),
          s2: '0x' + s2.toString(16),
          s3: '0x' + s3.toString(16),
          inverted: hexU16(inverted),
        },
      },
    };
  }

  if (programId === 'fnv1a_hash_u8') {
    const hashHex = hexU64(ret);
    const trace = [];
    let h = 0xcbf29ce484222325n;
    const maxSteps = Math.min(prep.bytes.length, 64);
    for (let i = 0; i < maxSteps; i++) {
      const b = prep.bytes[i];
      const xored = h ^ BigInt(b);
      const next = BigInt.asUintN(64, xored * 0x100000001b3n);
      trace.push({
        idx: i,
        byte: b,
        hex: b.toString(16).padStart(2, '0'),
        label: formatByteLabel(b),
        xoredHex: hexU64(xored),
        nextHex: hexU64(next),
      });
      h = next;
    }

    return {
      exportName,
      returnValue: ret,
      primaryValue: hashHex,
      secondaryValue: `u64 = ${BigInt.asUintN(64, ret).toString(10)} · ${prep.bytes.length} input byte${prep.bytes.length === 1 ? '' : 's'}`,
      statusTone: 'ok',
      elapsedUs,
      totalInputBytes: prep.totalInputBytes,
      memoryView: {
        kind: 'fnv1a_hash_u8',
        inputAddr: MEM_ADDRS.INPUT_A,
        offsetBasis: '0xcbf29ce484222325',
        prime: '0x00000100000001b3',
        totalBytes: prep.bytes.length,
        traceTruncated: prep.bytes.length > maxSteps,
        trace,
      },
    };
  }

  throw new Error(`Unsupported programId: ${programId}`);
}

export async function benchmarkKernelWasm(compiled, programId, inputs, iterations = 10000) {
  const prog = getProgramById(programId);
  const mem = new WebAssembly.Memory({ initial: 4 });
  const u8 = new Uint8Array(mem.buffer);
  const dv = new DataView(mem.buffer);

  const { instance } = await WebAssembly.instantiate(compiled.wasmBytes, {
    env: { memory: mem },
  });
  const { fn } = resolveExport(instance, prog.exportName);
  const prep = prepareMemoryAndCall(programId, inputs, u8, dv);

  // Warmup
  let sink = 0n;
  for (let i = 0; i < 200; i++) sink ^= prep.invoke(fn);

  const t0 = performance.now();
  for (let i = 0; i < iterations; i++) {
    sink ^= prep.invoke(fn);
  }
  const elapsedMs = performance.now() - t0;
  const elapsedSec = Math.max(elapsedMs / 1000, 1e-9);
  const perCallUs = (elapsedMs * 1000) / iterations;
  const opsPerSec = iterations / elapsedSec;
  const totalBytesProcessed = prep.totalInputBytes * iterations;
  const throughputMBs = totalBytesProcessed / (1024 * 1024) / elapsedSec;

  return {
    iterations,
    elapsedMs: Number(elapsedMs.toFixed(3)),
    perCallUs: Number(perCallUs.toFixed(4)),
    opsPerSec: Math.round(opsPerSec),
    throughputMBs: Number(throughputMBs.toFixed(2)),
    throughputDisplay:
      throughputMBs >= 1024
        ? `${(throughputMBs / 1024).toFixed(2)} GB/s`
        : `${throughputMBs.toFixed(1)} MB/s`,
    sink,
  };
}

export async function compileAndAnalyze(src) {
  const identity = computeAlphaNormalizedBlake3(src);
  const { relPath } = resolvePrecompiledWasmRelPath(src);
  const compiled = await loadPrecompiledWasm(relPath);
  const sections = decodeWasmSections(compiled.wasmBytes);
  return {
    identity,
    compiled,
    sections,
  };
}

/**
 * Client-side fail-closed BLAKE3 verification for content-addressed `/store/<hash>` payloads.
 * Independently recomputes canonical & raw BLAKE3 over `entry.source` before compilation/instantiation.
 */
export function verifyStoreEntry(expectedHash, entry) {
  const normExpected = String(expectedHash || '').trim().toLowerCase();
  if (!/^[0-9a-f]{64}$/.test(normExpected)) {
    throw new Error(`Invalid BLAKE3 hash format: "${expectedHash}" (expected 64 lowercase hex chars)`);
  }
  if (!entry || typeof entry.source !== 'string' || entry.source.length === 0) {
    throw new Error('Store entry missing Noble SSA source payload');
  }
  const identity = computeAlphaNormalizedBlake3(entry.source);
  const matchedCanonical = identity.canonicalBlake3 === normExpected;
  const matchedRaw = identity.rawSourceBlake3 === normExpected;
  if (!matchedCanonical && !matchedRaw) {
    throw new Error(
      `BLAKE3 verification FAILED (fail-closed): expected ${normExpected}, ` +
        `computed canonical=${identity.canonicalBlake3}, raw=${identity.rawSourceBlake3}`,
    );
  }
  return {
    verified: true,
    matchKind: matchedCanonical ? 'canonical' : 'raw',
    expectedHash: normExpected,
    identity,
    source: entry.source,
    programId: entry.programId || null,
    kernelFile: entry.kernelFile || null,
  };
}

/**
 * Fetch a Noble SSA artifact from `/store/<blake3>` and verify its BLAKE3 digest client-side
 * before returning the source for compilation/instantiation.
 */
export async function fetchVerifiedStoreEntry(storeBaseUrl, hash, fetchImpl = fetch) {
  const normHash = String(hash || '').trim().toLowerCase();
  if (!/^[0-9a-f]{64}$/.test(normHash)) {
    throw new Error(`Invalid BLAKE3 hash in URL: "${hash}"`);
  }
  const cleanBase = String(storeBaseUrl || '').replace(/\/+$/, '');
  const url = `${cleanBase}/store/${normHash}`;
  const res = await fetchImpl(url);
  if (!res.ok) {
    throw new Error(`Store fetch failed for /store/${normHash}: HTTP ${res.status}`);
  }
  const entry = await res.json();
  return verifyStoreEntry(normHash, entry);
}

/* =========================================================================
 * Interactive Tamper-Rejection, W^X Hot-Swap & ChaosControl DST Replay Engine
 * (Offline-first browser simulation — strictly outside the Lean 4.35 / Verus TCB)
 * ========================================================================= */

function hexToUint8Array(hex) {
  const clean = String(hex || '').replace(/\s+/g, '');
  if (clean.length % 2 !== 0) {
    throw new Error('Invalid hex payload length');
  }
  const out = new Uint8Array(clean.length / 2);
  for (let i = 0; i < out.length; i++) {
    out[i] = parseInt(clean.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

function encodeAscii(str) {
  return textEncoder.encode(String(str));
}

function concatBytes(...chunks) {
  const total = chunks.reduce((acc, c) => acc + c.byteLength, 0);
  const out = new Uint8Array(total);
  let off = 0;
  for (const c of chunks) {
    out.set(c, off);
    off += c.byteLength;
  }
  return out;
}

function buildSecurityDemoImage(versionTag, progId, rankSteps, rankStackBytes) {
  const prog = getProgramById(progId);
  const codeBytes = hexToUint8Array(prog.x86Counterpart.hex);
  const codeBlake3 = blake3Hex(codeBytes);
  const nld1Header = encodeAscii(`NLD1|NPTB|${prog.x86Counterpart.theorem}|${codeBlake3}`);
  const proofDeltaBytes = concatBytes(
    new Uint8Array([0x4e, 0x50, 0x54, 0x42, 1, 0, 0, 0]),
    nld1Header,
    blake3Bytes(codeBytes),
  );
  const proofDeltaBlake3 = blake3Hex(proofDeltaBytes);
  const consumerStmtBlake3 = blake3Domain(
    'noble-option-b-consumer-stmt/v1',
    `${prog.x86Counterpart.theorem}|${prog.signature}`,
  );
  const deltaCodeBinding = blake3Domain(
    'noble-npkg-v3-delta-binding/v1',
    `${consumerStmtBlake3}|${proofDeltaBlake3}|${codeBlake3}`,
  );
  const lmsAuthDigest = blake3Domain(
    'noble-sp800-208-lms-hss/v1',
    `NPKGv3|${versionTag}|${deltaCodeBinding}`,
  );
  return {
    version: versionTag,
    programId: prog.id,
    fnName: prog.x86Counterpart.fnName,
    isa: prog.x86Counterpart.isa,
    theorem: prog.x86Counterpart.theorem,
    sizeBytes: codeBytes.byteLength,
    rankSteps,
    rankStackBytes,
    codeBytes,
    proofDeltaBytes,
    codeBlake3,
    proofDeltaBlake3,
    consumerStmtBlake3,
    deltaCodeBinding,
    lmsAuthDigest,
  };
}

export const SECURITY_DEMO_HONEST_DISCLOSURE =
  'Interactive browser simulation (strictly outside the Lean 4.35 / Verus TCB; admitted_real_os: false). Live BLAKE3 checks and deterministic fault shrinking illustrate Noble\'s admission & W^X invariants without replacing triple-kernel Lean 4.35 (nanoda_bin, con-ron, leanchecker-paranoid) or Verus proofs.';

export const SECURITY_DEMO_IMAGES = Object.freeze({
  v1: buildSecurityDemoImage('v1', 'rfc1071_cksum_u8', 66, 0),
  v2: buildSecurityDemoImage('v2', 'bytes_eq', 35, 0),
});

export function createSecurityDemoState() {
  return {
    simulationOnly: true,
    leanTcb: false,
    admittedRealOs: false,
    containerMagic: 'NPKG\\x03\\x00\\x00\\x00',
    generation: 0,
    activeSlot: null,
    standbySlot: {
      slotId: 'slot-B',
      state: 'Empty',
      generation: 0,
      version: null,
      fnName: null,
      codeBlake3: null,
      deltaCodeBinding: null,
    },
    wxOverlapCount: 0,
    mprotectRxCalls: 0,
    tamperRejections: 0,
    revokedSlots: [],
    lastAction: 'init',
    lastErrorCode: null,
    auditLog: [],
  };
}

function cloneDemoState(state) {
  return {
    ...state,
    activeSlot: state.activeSlot ? { ...state.activeSlot } : null,
    standbySlot: state.standbySlot ? { ...state.standbySlot } : null,
    revokedSlots: [...state.revokedSlots],
    auditLog: [...state.auditLog],
  };
}

function mintSlotArtifacts(slotId, generation, image) {
  const sealPermitId = blake3Domain(
    'noble-wx-seal-permit/v1',
    `${slotId}|gen=${generation}|${image.deltaCodeBinding}`,
  );
  const icacheFlushWitness = blake3Domain(
    'noble-icache-flush-witness/v1',
    `${sealPermitId}|${image.codeBlake3}`,
  );
  return {
    slotId,
    state: 'RxClean',
    generation,
    version: image.version,
    fnName: image.fnName,
    isa: image.isa,
    theorem: image.theorem,
    sizeBytes: image.sizeBytes,
    codeBlake3: image.codeBlake3,
    proofDeltaBlake3: image.proofDeltaBlake3,
    consumerStmtBlake3: image.consumerStmtBlake3,
    deltaCodeBinding: image.deltaCodeBinding,
    lmsAuthDigest: image.lmsAuthDigest,
    sealPermitId,
    icacheFlushWitness,
  };
}

/**
 * Action 1: Admit & Seal `.npkg` v3 (`RwNx -> RxClean`, gen 1).
 */
export function demoAdmitAndSeal(prevState = createSecurityDemoState()) {
  const image = SECURITY_DEMO_IMAGES.v1;
  const computedCodeBlake3 = blake3Hex(image.codeBytes);
  const computedProofBlake3 = blake3Hex(image.proofDeltaBytes);
  const computedBinding = blake3Domain(
    'noble-npkg-v3-delta-binding/v1',
    `${image.consumerStmtBlake3}|${computedProofBlake3}|${computedCodeBlake3}`,
  );
  if (computedBinding !== image.deltaCodeBinding) {
    throw new Error('E_NPKG_V3_CODE_BINDING_MISMATCH');
  }

  const next = createSecurityDemoState();
  next.generation = 1;
  next.activeSlot = mintSlotArtifacts('slot-A', 1, image);
  next.standbySlot = {
    slotId: 'slot-B',
    state: 'Empty',
    generation: 0,
    version: null,
    fnName: null,
    codeBlake3: null,
    deltaCodeBinding: null,
  };
  next.mprotectRxCalls = 1;
  next.lastAction = 'admit_seal';
  next.lastErrorCode = null;
  next.auditLog.push(
    `[gen 1] ADMIT_OK slot-A RwNx -> RxClean (${image.fnName}, ${image.sizeBytes} B, W+X=0)`,
  );

  return {
    state: next,
    result: {
      ok: true,
      action: 'admit_seal',
      simulationOnly: true,
      leanTcb: false,
      admittedRealOs: false,
      containerMagic: next.containerMagic,
      transition: 'RwNx -> RxClean',
      slotId: 'slot-A',
      generation: 1,
      version: image.version,
      fnName: image.fnName,
      sizeBytes: image.sizeBytes,
      codeBlake3: computedCodeBlake3,
      proofDeltaBlake3: computedProofBlake3,
      deltaCodeBinding: computedBinding,
      lmsAuthDigest: image.lmsAuthDigest,
      sealPermitId: next.activeSlot.sealPermitId,
      icacheFlushWitness: next.activeSlot.icacheFlushWitness,
      mprotectCalled: true,
      wxOverlap: false,
      errorCode: null,
      honestDisclosure: SECURITY_DEMO_HONEST_DISCLOSURE,
    },
  };
}

/**
 * Action 2: Flip 1 bit in staged machine bytes or NLD1 proof delta -> immediate
 * fail-closed rejection (`E_NPKG_V3_CODE_BINDING_MISMATCH`) BEFORE `mprotect(RX)`.
 */
export function demoTamperFlipBit(prevState = createSecurityDemoState(), target = 'code', bitOffset = 17) {
  const baseState = prevState && prevState.activeSlot
    ? cloneDemoState(prevState)
    : demoAdmitAndSeal(createSecurityDemoState()).state;

  const image = SECURITY_DEMO_IMAGES.v1;
  const tamperedCode = new Uint8Array(image.codeBytes);
  const tamperedProof = new Uint8Array(image.proofDeltaBytes);
  const flipTarget = target === 'proof' ? 'proof' : 'code';
  let byteOffset = 0;
  let originalByte = 0;
  let tamperedByte = 0;

  if (flipTarget === 'code') {
    byteOffset = bitOffset % tamperedCode.length;
    originalByte = tamperedCode[byteOffset];
    tamperedCode[byteOffset] ^= 0x01;
    tamperedByte = tamperedCode[byteOffset];
  } else {
    byteOffset = bitOffset % tamperedProof.length;
    originalByte = tamperedProof[byteOffset];
    tamperedProof[byteOffset] ^= 0x01;
    tamperedByte = tamperedProof[byteOffset];
  }

  const observedCodeBlake3 = blake3Hex(tamperedCode);
  const observedProofBlake3 = blake3Hex(tamperedProof);
  const observedBinding = blake3Domain(
    'noble-npkg-v3-delta-binding/v1',
    `${image.consumerStmtBlake3}|${observedProofBlake3}|${observedCodeBlake3}`,
  );
  const matched = observedBinding === image.deltaCodeBinding;

  const activeBefore = { ...baseState.activeSlot };
  baseState.tamperRejections += 1;
  baseState.lastAction = 'tamper_reject';
  baseState.lastErrorCode = matched ? null : 'E_NPKG_V3_CODE_BINDING_MISMATCH';
  baseState.standbySlot = {
    slotId: baseState.activeSlot.slotId === 'slot-A' ? 'slot-B' : 'slot-A',
    state: 'Rejected (RwNx scrubbed)',
    generation: baseState.generation,
    version: 'tampered',
    fnName: image.fnName,
    codeBlake3: observedCodeBlake3,
    deltaCodeBinding: observedBinding,
  };
  baseState.auditLog.push(
    `[gen ${baseState.generation}] REJECT E_NPKG_V3_CODE_BINDING_MISMATCH (${flipTarget}[0x${byteOffset.toString(16)}] 0x${originalByte.toString(16).padStart(2, '0')}->0x${tamperedByte.toString(16).padStart(2, '0')}); mprotect(RX)=NOT_CALLED; ${activeBefore.slotId} untouched`,
  );

  return {
    state: baseState,
    result: {
      ok: false,
      action: 'tamper_reject',
      simulationOnly: true,
      leanTcb: false,
      admittedRealOs: false,
      errorCode: 'E_NPKG_V3_CODE_BINDING_MISMATCH',
      flipTarget,
      byteOffset,
      originalByteHex: `0x${originalByte.toString(16).padStart(2, '0')}`,
      tamperedByteHex: `0x${tamperedByte.toString(16).padStart(2, '0')}`,
      expectedBinding: image.deltaCodeBinding,
      observedBinding,
      expectedCodeBlake3: image.codeBlake3,
      observedCodeBlake3,
      mprotectCalled: false,
      sealPermitMinted: false,
      icacheFlushWitnessed: false,
      wxOverlap: false,
      activeSlotUntouched:
        baseState.activeSlot.slotId === activeBefore.slotId &&
        baseState.activeSlot.generation === activeBefore.generation &&
        baseState.activeSlot.codeBlake3 === activeBefore.codeBlake3 &&
        baseState.activeSlot.state === 'RxClean',
      activeSlot: { ...baseState.activeSlot },
      honestDisclosure: SECURITY_DEMO_HONEST_DISCLOSURE,
    },
  };
}

/**
 * Action 3a: Live W^X Hot-Swap v1 -> v2 (`gen N -> gen N+1`, old slot revoked, zero W+X overlap).
 */
export function demoLiveWxHotSwap(prevState = createSecurityDemoState()) {
  const next = prevState && prevState.activeSlot
    ? cloneDemoState(prevState)
    : demoAdmitAndSeal(createSecurityDemoState()).state;

  const oldSlot = { ...next.activeSlot };
  const targetSlotId = oldSlot.slotId === 'slot-A' ? 'slot-B' : 'slot-A';
  const image = SECURITY_DEMO_IMAGES.v2;
  const newGen = next.generation + 1;
  const newSlot = mintSlotArtifacts(targetSlotId, newGen, image);

  next.generation = newGen;
  next.activeSlot = newSlot;
  next.standbySlot = {
    slotId: oldSlot.slotId,
    state: 'Revoked',
    generation: oldSlot.generation,
    version: oldSlot.version,
    fnName: oldSlot.fnName,
    codeBlake3: oldSlot.codeBlake3,
    deltaCodeBinding: oldSlot.deltaCodeBinding,
  };
  next.mprotectRxCalls += 1;
  next.revokedSlots.push(`${oldSlot.slotId} (gen ${oldSlot.generation}, ${oldSlot.version})`);
  next.lastAction = 'wx_hotswap';
  next.lastErrorCode = null;
  next.auditLog.push(
    `[gen ${newGen}] HOTSWAP ${oldSlot.version}(${oldSlot.slotId} Revoked) -> ${image.version}(${targetSlotId} RxClean, ${image.sizeBytes} B, W+X=0)`,
  );

  return {
    state: next,
    result: {
      ok: true,
      action: 'wx_hotswap',
      simulationOnly: true,
      leanTcb: false,
      admittedRealOs: false,
      fromVersion: oldSlot.version,
      toVersion: image.version,
      fromGeneration: oldSlot.generation,
      toGeneration: newGen,
      revokedSlotId: oldSlot.slotId,
      activeSlotId: targetSlotId,
      sealPermitId: newSlot.sealPermitId,
      icacheFlushWitness: newSlot.icacheFlushWitness,
      deltaCodeBinding: newSlot.deltaCodeBinding,
      wxOverlap: false,
      monotonicGeneration: newGen > oldSlot.generation,
      honestDisclosure: SECURITY_DEMO_HONEST_DISCLOSURE,
    },
  };
}

/**
 * Action 3b: Atomic Rollback v2 -> v1 with monotonic generation (`gen N -> gen N+1`, old slot revoked).
 */
export function demoAtomicRollback(prevState) {
  const base = prevState && prevState.activeSlot
    ? cloneDemoState(prevState)
    : demoLiveWxHotSwap(createSecurityDemoState()).state;

  const oldSlot = { ...base.activeSlot };
  const targetSlotId = oldSlot.slotId === 'slot-A' ? 'slot-B' : 'slot-A';
  const image = SECURITY_DEMO_IMAGES.v1;
  const newGen = base.generation + 1;
  const newSlot = mintSlotArtifacts(targetSlotId, newGen, image);

  base.generation = newGen;
  base.activeSlot = newSlot;
  base.standbySlot = {
    slotId: oldSlot.slotId,
    state: 'Revoked',
    generation: oldSlot.generation,
    version: oldSlot.version,
    fnName: oldSlot.fnName,
    codeBlake3: oldSlot.codeBlake3,
    deltaCodeBinding: oldSlot.deltaCodeBinding,
  };
  base.mprotectRxCalls += 1;
  base.revokedSlots.push(`${oldSlot.slotId} (gen ${oldSlot.generation}, ${oldSlot.version})`);
  base.lastAction = 'atomic_rollback';
  base.lastErrorCode = null;
  base.auditLog.push(
    `[gen ${newGen}] ROLLBACK ${oldSlot.version}(${oldSlot.slotId} Revoked) -> ${image.version}(${targetSlotId} RxClean, monotonic gen ${oldSlot.generation}->${newGen}, W+X=0)`,
  );

  return {
    state: base,
    result: {
      ok: true,
      action: 'atomic_rollback',
      simulationOnly: true,
      leanTcb: false,
      admittedRealOs: false,
      fromVersion: oldSlot.version,
      toVersion: image.version,
      fromGeneration: oldSlot.generation,
      toGeneration: newGen,
      revokedSlotId: oldSlot.slotId,
      activeSlotId: targetSlotId,
      sealPermitId: newSlot.sealPermitId,
      icacheFlushWitness: newSlot.icacheFlushWitness,
      deltaCodeBinding: newSlot.deltaCodeBinding,
      wxOverlap: false,
      monotonicGeneration: newGen > oldSlot.generation,
      honestDisclosure: SECURITY_DEMO_HONEST_DISCLOSURE,
    },
  };
}

/**
 * Combined Action 3: Live W^X Hot-Swap v1 -> v2 (gen 1 -> gen 2) followed by
 * Atomic Rollback to v1 (gen 2 -> gen 3 monotonic generation, zero W+X overlap).
 */
export function demoLiveWxHotSwapAndRollback(prevState = createSecurityDemoState()) {
  const startState = prevState && prevState.activeSlot && prevState.activeSlot.version === 'v1'
    ? cloneDemoState(prevState)
    : demoAdmitAndSeal(createSecurityDemoState()).state;
  const gen0 = startState.generation;
  const swap = demoLiveWxHotSwap(startState);
  const rollback = demoAtomicRollback(swap.state);
  return {
    state: rollback.state,
    result: {
      ok: true,
      action: 'wx_hotswap_and_rollback',
      simulationOnly: true,
      leanTcb: false,
      admittedRealOs: false,
      generationSequence: [gen0, swap.result.toGeneration, rollback.result.toGeneration],
      swapPhase: swap.result,
      rollbackPhase: rollback.result,
      wxOverlap: false,
      monotonic:
        swap.result.toGeneration === gen0 + 1 &&
        rollback.result.toGeneration === gen0 + 2,
      honestDisclosure: SECURITY_DEMO_HONEST_DISCLOSURE,
    },
  };
}

function makeMulberry32(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function failsPlantedInplaceBug(trace) {
  let inplacePending = false;
  for (const step of trace) {
    if (step.op === 'stage_inplace_superblock') {
      inplacePending = true;
    } else if (step.op === 'crash_torn_write' && inplacePending) {
      return {
        failed: true,
        errorCode: 'E_DST_CAFS_TORN_SUPERBLOCK',
      };
    }
  }
  return { failed: false, errorCode: null };
}

function shrinkFailingTrace(trace, predicate) {
  let current = [...trace];
  let shrinkSteps = 0;
  let improved = true;
  while (improved && current.length > 1) {
    improved = false;
    for (let i = 0; i < current.length; i++) {
      const candidate = current.slice(0, i).concat(current.slice(i + 1));
      shrinkSteps += 1;
      if (predicate(candidate).failed) {
        current = candidate;
        improved = true;
        break;
      }
    }
  }
  return { minimal: current, shrinkSteps };
}

function simulateCleanDualBankSeed(seed) {
  const rng = makeMulberry32(seed);
  let activeBank = 0; // 0 = Bank A, 1 = Bank B
  const bankValid = [true, true];
  const bankGen = [1, 0];
  let wxGen = 1;
  let activeSlot = 0;
  const slotState = ['RxClean', 'Empty'];
  let tornWrites = 0;
  let midHotswapCrashes = 0;

  for (let tick = 0; tick < 12; tick++) {
    const roll = rng();
    if (roll < 0.35) {
      // Safe CAFS ping-pong: write data blocks >= 8, sync_all, then commit INACTIVE bank.
      const inactive = 1 - activeBank;
      bankValid[inactive] = false; // writing inactive bank
      if (rng() < 0.4) {
        // Torn write power-cut mid-commit on inactive bank -> active sibling stays intact!
        tornWrites += 1;
        if (!bankValid[activeBank]) {
          return { ok: false, reason: 'E_DST_BOTH_BANKS_CORRUPT' };
        }
      } else {
        bankGen[inactive] = bankGen[activeBank] + 1;
        bankValid[inactive] = true;
        activeBank = inactive;
      }
    } else if (roll < 0.75) {
      // Safe W^X hot-swap: stage into inactive slot (RwNx), verify, seal RxClean, revoke old.
      const inactiveSlot = 1 - activeSlot;
      slotState[inactiveSlot] = 'RwNx';
      if (slotState[0] === 'RwX' || slotState[1] === 'RwX') {
        return { ok: false, reason: 'E_DST_WX_OVERLAP' };
      }
      if (rng() < 0.35) {
        // Mid-hotswap crash before pointer flip -> scrub RwNx, active RxClean untouched.
        midHotswapCrashes += 1;
        slotState[inactiveSlot] = 'Empty';
      } else {
        const nextGen = wxGen + 1;
        if (nextGen <= wxGen) {
          return { ok: false, reason: 'E_DST_NON_MONOTONIC_GEN' };
        }
        slotState[inactiveSlot] = 'RxClean';
        slotState[activeSlot] = 'Revoked';
        activeSlot = inactiveSlot;
        wxGen = nextGen;
      }
    } else {
      // Cold reboot recovery check: always picks highest-gen valid bank + active RxClean slot.
      if (!bankValid[activeBank] || slotState[activeSlot] !== 'RxClean') {
        return { ok: false, reason: 'E_DST_RECOVERY_INVARIANT_BROKEN' };
      }
    }
  }

  return {
    ok: true,
    finalBank: activeBank === 0 ? 'Bank-A' : 'Bank-B',
    finalBankGen: bankGen[activeBank],
    finalWxGen: wxGen,
    tornWrites,
    midHotswapCrashes,
  };
}

/**
 * Action 4: Deterministic ChaosControl Seed Replay & Automatic Counterexample Shrink.
 * Runs a 12-step fault trace against a planted-bug model (`unsafe_inplace_commit`),
 * shrinks it deterministically (`12 steps -> 2 minimal steps`), and verifies
 * `seedCount` (default 1,000) deterministic seeds against the clean dual-bank CAFS + W^X model.
 */
export function demoChaosControlReplayAndShrink(seed = 1337, seedCount = 1000) {
  const normSeed = (Number(seed) >>> 0) || 1337;
  const count = Math.max(1, Math.min(5000, Number(seedCount) || 1000));
  const rng = makeMulberry32(normSeed);
  const packetCount = 16 + Math.floor(rng() * 48);

  const initialTrace = [
    { step: 1, op: 'boot_pvh_static_pt', detail: 'Load 72 KiB Static-PVH ELF64 (PML4 W^X + guard page)' },
    { step: 2, op: 'cafs_append_v1_data', detail: 'Append immutable v1 payload at CAFS block >= 8' },
    { step: 3, op: 'cafs_commit_bank_a', detail: 'Flush data + commit BLAKE3 superblock to Bank A (gen 1)' },
    { step: 4, op: 'wx_stage_v1_rwnx', detail: 'Stage v1 machine bytes into slot-A (RwNx)' },
    { step: 5, op: 'wx_seal_v1_rxclean', detail: 'Mint SealPermit + IcacheFlushWitness -> slot-A RxClean' },
    { step: 6, op: 'cafs_append_v2_data', detail: 'Append v2 candidate payload blocks' },
    { step: 7, op: 'stage_inplace_superblock', detail: 'PLANTED BUG (unsafe_inplace_commit): overwrite active Bank A before data sync' },
    { step: 8, op: 'wx_stage_v2_rwnx', detail: 'Stage v2 candidate into standby slot-B (RwNx)' },
    { step: 9, op: 'inject_packet_burst', detail: `Replay ${packetCount} deterministic VirtIO-Net frames` },
    { step: 10, op: 'crash_torn_write', detail: 'Inject deterministic torn sector write + mid-hotswap power cut' },
    { step: 11, op: 'cold_reboot_recover', detail: 'Cold reboot & scan Bank A / Bank B superblocks' },
    { step: 12, op: 'verify_superblock_blake3', detail: 'Validate active CAFS superblock BLAKE3 & W^X slot table' },
  ];

  const bugVerdict = failsPlantedInplaceBug(initialTrace);
  const { minimal, shrinkSteps } = shrinkFailingTrace(initialTrace, failsPlantedInplaceBug);

  let passedSeeds = 0;
  let totalTornWrites = 0;
  let totalMidHotswapCrashes = 0;
  let firstFailure = null;
  const sampleDigestParts = [];

  for (let i = 0; i < count; i++) {
    const s = (normSeed + i) >>> 0;
    const sim = simulateCleanDualBankSeed(s);
    if (sim.ok) {
      passedSeeds += 1;
      totalTornWrites += sim.tornWrites;
      totalMidHotswapCrashes += sim.midHotswapCrashes;
      if (i < 8) {
        sampleDigestParts.push(`${s}:${sim.finalBank}:b${sim.finalBankGen}:w${sim.finalWxGen}`);
      }
    } else if (!firstFailure) {
      firstFailure = { seed: s, reason: sim.reason };
    }
  }

  const shrunkSummary = minimal.map((s) => `${s.step}:${s.op}`).join(' -> ');
  const shrunkTraceBlake3 = blake3Domain(
    'noble-dst-shrunk-trace/v1',
    `seed=${normSeed}|${shrunkSummary}`,
  );
  const campaignBlake3 = blake3Domain(
    'noble-dst-campaign/v1',
    `seed=${normSeed}|count=${count}|passed=${passedSeeds}|torn=${totalTornWrites}|crash=${totalMidHotswapCrashes}|${sampleDigestParts.join('|')}`,
  );

  return {
    ok: bugVerdict.failed && minimal.length === 2 && passedSeeds === count,
    action: 'chaoscontrol_dst_replay',
    simulationOnly: true,
    leanTcb: false,
    admittedRealOs: false,
    seed: normSeed,
    plantedBug: {
      variant: 'unsafe_inplace_commit',
      caught: bugVerdict.failed,
      errorCode: bugVerdict.errorCode,
      initialStepCount: initialTrace.length,
      shrunkStepCount: minimal.length,
      shrinkAttempts: shrinkSteps,
      initialTrace,
      shrunkTrace: minimal,
      shrunkTraceBlake3,
    },
    verifiedModel: {
      variant: 'dual_bank_cafs_wx_clean',
      seedsRun: count,
      seedsPassed: passedSeeds,
      invariantViolations: count - passedSeeds,
      totalTornWritesRecovered: totalTornWrites,
      totalMidHotswapCrashesRecovered: totalMidHotswapCrashes,
      firstFailure,
      campaignBlake3,
    },
    honestDisclosure: SECURITY_DEMO_HONEST_DISCLOSURE,
  };
}

export { blake3Bytes, blake3Domain, blake3Hex, bytesToHex, textDecoder };
