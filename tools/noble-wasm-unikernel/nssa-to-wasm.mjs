/**
 * Clean-Slate Direct Noble-SSA -> WebAssembly 1.0 (`wasm32`) Binary Compiler (`GPU-HW-55E`)
 *
 * Pure zero-dependency ESM module — runs identically in Bun AND directly inside
 * any modern web browser (`< 1 ms` live in-browser compilation!).
 *
 * Pipeline:
 *   Noble-SSA `.nssa` source (matching `tools/noble-gpu-lower/src/pcc_mem.rs` grammar
 *   and `verification/gpu-lower/proofs/NobleMemSem.lean` semantics)
 *     -> Tokenizer -> Typed SSA IR -> Direct WebAssembly 1.0 Binary (`\0asm\x01\x00\x00\x00`)
 *     -> Spec-valid WAT Disassembly + Standard BLAKE3 Digest
 *
 * ABI (wasm32):
 *   - `buf.u8 %p` / `buf %p` -> `i32` linear-memory byte pointer (shared `env.memory`)
 *   - `%x: i64`              -> `i64` signed/wrapping 64-bit integer
 *   - `-> i64`               -> `i64` return value
 *
 * Because buffer parameters compile directly to `wasm32` `i32` pointers over shared
 * `env.memory`, compiled Noble-SSA exports bind DIRECTLY into C-compiled WASM modules
 * (e.g. `noble-resp.wasm` importing `env.noble_k1_scan`) with ZERO JS trampoline!
 */

import { blake3Bytes, bytesToHex } from './blake3.mjs';

export { blake3Bytes, bytesToHex };

/* =========================================================================
 * Stage 1: Noble-SSA Lexer (exact match with `pcc_mem.rs::tokenize_pcc_mem_ssa`)
 * ========================================================================= */

const SINGLE_PUNCT = new Set(['(', ')', '{', '}', ',', ':', '=', ';']);

export function tokenizeNssa(src) {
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
      if (ch === ' ' || ch === '\t' || ch === '\r' || ch === '\n') {
        i++;
        continue;
      }
      const two = code.slice(i, i + 2);
      if (two === '->' || two === '..') {
        toks.push({ text: two, line: lineIdx + 1 });
        i += 2;
        continue;
      }
      if (SINGLE_PUNCT.has(ch)) {
        toks.push({ text: ch, line: lineIdx + 1 });
        i++;
        continue;
      }
      const start = i;
      while (i < code.length) {
        const c = code[i];
        if (c === ' ' || c === '\t' || c === '\r' || c === '\n' || SINGLE_PUNCT.has(c)) {
          break;
        }
        const t2 = code.slice(i, i + 2);
        if (t2 === '->' || t2 === '..') break;
        i++;
      }
      toks.push({ text: code.slice(start, i), line: lineIdx + 1 });
    }
  }
  return toks;
}

/* =========================================================================
 * Stage 2: Noble-SSA Parser -> Typed SSA IR
 * ========================================================================= */

const BINOP_TABLE = {
  'i64.add':   { wasmOp: 0x7c, wat: 'i64.add',   isCmp: false },
  'i64.sub':   { wasmOp: 0x7d, wat: 'i64.sub',   isCmp: false },
  'i64.mul':   { wasmOp: 0x7e, wat: 'i64.mul',   isCmp: false },
  'i64.div_s': { wasmOp: 0x7f, wat: 'i64.div_s', isCmp: false },
  'i64.div_u': { wasmOp: 0x80, wat: 'i64.div_u', isCmp: false },
  'i64.rem_s': { wasmOp: 0x81, wat: 'i64.rem_s', isCmp: false },
  'i64.rem_u': { wasmOp: 0x82, wat: 'i64.rem_u', isCmp: false },
  'i64.and':   { wasmOp: 0x83, wat: 'i64.and',   isCmp: false },
  'i64.or':    { wasmOp: 0x84, wat: 'i64.or',    isCmp: false },
  'i64.xor':   { wasmOp: 0x85, wat: 'i64.xor',   isCmp: false },
  'i64.shl':   { wasmOp: 0x86, wat: 'i64.shl',   isCmp: false },
  'i64.shr':   { wasmOp: 0x88, wat: 'i64.shr_u', isCmp: false },
  'i64.shr_u': { wasmOp: 0x88, wat: 'i64.shr_u', isCmp: false },
  'i64.shr_s': { wasmOp: 0x87, wat: 'i64.shr_s', isCmp: false },
  'i64.eq':    { wasmOp: 0x51, wat: 'i64.eq',    isCmp: true },
  'i64.ne':    { wasmOp: 0x52, wat: 'i64.ne',    isCmp: true },
  'i64.lt':    { wasmOp: 0x53, wat: 'i64.lt_s',  isCmp: true },
  'i64.lt_s':  { wasmOp: 0x53, wat: 'i64.lt_s',  isCmp: true },
  'i64.lt_u':  { wasmOp: 0x54, wat: 'i64.lt_u',  isCmp: true },
  'i64.gt':    { wasmOp: 0x55, wat: 'i64.gt_s',  isCmp: true },
  'i64.gt_s':  { wasmOp: 0x55, wat: 'i64.gt_s',  isCmp: true },
  'i64.gt_u':  { wasmOp: 0x56, wat: 'i64.gt_u',  isCmp: true },
  'i64.le':    { wasmOp: 0x57, wat: 'i64.le_s',  isCmp: true },
  'i64.le_s':  { wasmOp: 0x57, wat: 'i64.le_s',  isCmp: true },
  'i64.le_u':  { wasmOp: 0x58, wat: 'i64.le_u',  isCmp: true },
  'i64.ge':    { wasmOp: 0x59, wat: 'i64.ge_s',  isCmp: true },
  'i64.ge_s':  { wasmOp: 0x59, wat: 'i64.ge_s',  isCmp: true },
  'i64.ge_u':  { wasmOp: 0x5a, wat: 'i64.ge_u',  isCmp: true },
};

function validateFnName(name, line) {
  if (!/^[A-Za-z_][A-Za-z0-9_]*$/.test(name)) {
    throw new SyntaxError(`Line ${line}: invalid Noble-SSA function name \`${name}\``);
  }
}

function validateSsaIdent(name, line) {
  if (!/^%[A-Za-z0-9_]+$/.test(name)) {
    throw new SyntaxError(`Line ${line}: invalid Noble-SSA identifier \`${name}\` (expected %name)`);
  }
}

class NssaParser {
  constructor(toks) {
    this.toks = toks;
    this.pos = 0;
  }

  peekTok() {
    return this.toks[this.pos] || null;
  }

  peek() {
    return this.toks[this.pos]?.text ?? null;
  }

  curLine() {
    return this.toks[this.pos]?.line ?? (this.toks[this.toks.length - 1]?.line ?? 1);
  }

  next() {
    const t = this.toks[this.pos];
    if (!t) {
      throw new SyntaxError(`Line ${this.curLine()}: unexpected end of Noble-SSA input`);
    }
    this.pos++;
    return t;
  }

  expect(expected) {
    const t = this.next();
    if (t.text !== expected) {
      throw new SyntaxError(`Line ${t.line}: expected \`${expected}\`, got \`${t.text}\``);
    }
    return t;
  }

  skipSemis() {
    while (this.peek() === ';') this.pos++;
  }

  parseIntLiteral(tok) {
    const s = tok.text;
    if (/^0[xX][0-9a-fA-F]+$/.test(s)) {
      const u = BigInt(s);
      if (u < 0n || u > 0xffffffffffffffffn) {
        throw new SyntaxError(`Line ${tok.line}: hex literal out of 64-bit range \`${s}\``);
      }
      return BigInt.asIntN(64, u);
    }
    if (/^-?[0-9]+$/.test(s)) {
      const v = BigInt(s);
      if (v < -(1n << 63n) || v >= (1n << 63n)) {
        throw new SyntaxError(`Line ${tok.line}: integer literal out of i64 range \`${s}\``);
      }
      return BigInt.asIntN(64, v);
    }
    throw new SyntaxError(`Line ${tok.line}: invalid i64 operand \`${s}\``);
  }

  parseOperand(env) {
    const tok = this.next();
    if (tok.text.startsWith('%')) {
      const id = env.get(tok.text);
      if (id === undefined) {
        throw new SyntaxError(`Line ${tok.line}: undefined SSA variable \`${tok.text}\``);
      }
      return { kind: 'var', id, name: tok.text };
    }
    return { kind: 'imm', val: this.parseIntLiteral(tok) };
  }

  parseModule() {
    const fns = [];
    const seenNames = new Set();
    while (this.peek() !== null) {
      this.skipSemis();
      if (this.peek() === null) break;
      const fn = this.parseFn();
      if (seenNames.has(fn.name)) {
        throw new SyntaxError(`Duplicate function definition \`${fn.name}\``);
      }
      seenNames.add(fn.name);
      fns.push(fn);
    }
    if (fns.length === 0) {
      throw new SyntaxError('Empty Noble-SSA module (expected at least one `fn ...`)');
    }
    return fns;
  }

  parseFn() {
    this.defined = new Set();
    this.vars = []; // index == varId, { id, name, valType: 'i32' | 'i64', isParam, paramKind }
    this.bufs = new Map(); // name -> { id, kind: 'buf.u8' | 'buf' }
    this.slices = new Map(); // name -> { baseOp, lenOp, isU8 }

    this.expect('fn');
    const nameTok = this.next();
    validateFnName(nameTok.text, nameTok.line);
    const fnName = nameTok.text;

    this.expect('(');
    const env = new Map();
    const params = [];

    while (this.peek() !== ')') {
      let pname;
      let pkind;
      let line;
      if (this.peek() === 'buf.u8') {
        this.next();
        const nt = this.next();
        pname = nt.text;
        line = nt.line;
        pkind = 'buf.u8';
      } else if (this.peek() === 'buf') {
        this.next();
        const nt = this.next();
        pname = nt.text;
        line = nt.line;
        pkind = 'buf';
      } else {
        const nt = this.next();
        pname = nt.text;
        line = nt.line;
        this.expect(':');
        const tyTok = this.next();
        if (tyTok.text !== 'i64') {
          throw new SyntaxError(
            `Line ${tyTok.line}: unsupported parameter type \`${tyTok.text}\` (expected i64, buf, or buf.u8)`,
          );
        }
        pkind = 'i64';
      }

      const valType = pkind === 'i64' ? 'i64' : 'i32';
      const id = this.defineVar(pname, valType, true, pkind, line);
      if (pkind !== 'i64') {
        this.bufs.set(pname, { id, kind: pkind });
      }
      env.set(pname, id);
      params.push({ id, name: pname, kind: pkind, valType });

      if (this.peek() === ',') {
        this.next();
      } else if (this.peek() !== ')') {
        const got = this.peek();
        throw new SyntaxError(`Line ${this.curLine()}: expected \`,\` or \`)\`, got \`${got}\``);
      }
    }
    this.expect(')');
    this.expect('->');
    const retTyTok = this.next();
    if (retTyTok.text !== 'i64') {
      throw new SyntaxError(
        `Line ${retTyTok.line}: unsupported return type \`${retTyTok.text}\` (expected i64)`,
      );
    }

    const { stmts, result } = this.parseBlock(env, 'ret');
    if (!result) {
      throw new SyntaxError(`Function \`${fnName}\` missing \`ret\` terminator`);
    }

    return {
      name: fnName,
      params,
      vars: this.vars,
      stmts,
      ret: result,
    };
  }

  defineVar(name, valType, isParam, paramKind, line) {
    validateSsaIdent(name, line);
    if (this.defined.has(name)) {
      throw new SyntaxError(`Line ${line}: SSA variable \`${name}\` defined more than once`);
    }
    this.defined.add(name);
    const id = this.vars.length;
    this.vars.push({ id, name, valType, isParam, paramKind });
    return id;
  }

  allocTemp(valType, hint = 'tmp') {
    const id = this.vars.length;
    this.vars.push({ id, name: `%__${hint}_${id}`, valType, isParam: false, paramKind: null });
    return id;
  }

  resolveBuf(nameTok, expectedKind) {
    const b = this.bufs.get(nameTok.text);
    if (!b) {
      throw new SyntaxError(`Line ${nameTok.line}: unknown buffer parameter \`${nameTok.text}\``);
    }
    if (b.kind !== expectedKind) {
      throw new SyntaxError(
        `Line ${nameTok.line}: buffer \`${nameTok.text}\` has kind \`${b.kind}\`, expected \`${expectedKind}\``,
      );
    }
    return b.id;
  }

  resolveSlice(nameTok, expectedU8) {
    const s = this.slices.get(nameTok.text);
    if (!s) {
      throw new SyntaxError(`Line ${nameTok.line}: unknown slice binding \`${nameTok.text}\``);
    }
    if (s.isU8 !== expectedU8) {
      throw new SyntaxError(
        `Line ${nameTok.line}: slice \`${nameTok.text}\` width mismatch (expected ${expectedU8 ? 'u8' : 'i64'})`,
      );
    }
    return s;
  }

  parseIterateStmt(env, dstId) {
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
      const initOp = this.parseOperand(env);
      bodyEnv.set(accTok.text, accId);
      accInits.push({ id: accId, init: initOp });
    }
    this.expect(')');

    if (accInits.length === 0) {
      if (dstId !== null) {
        throw new SyntaxError(`Line ${iterTok.line}: \`iterate\` result binding requires an accumulator`);
      }
      const { stmts } = this.parseBlock(bodyEnv, 'none');
      return {
        kind: 'forLoop',
        iterVar,
        bound,
        accInits: [],
        body: stmts,
        accYields: [],
        finalDsts: [],
      };
    }

    if (accInits.length > 1) {
      throw new SyntaxError(
        `Line ${iterTok.line}: E_UNSUPPORTED_MULTI_ACCUMULATOR: \`iterate\` supports at most 1 accumulator in nssa-to-wasm (got ${accInits.length})`,
      );
    }

    if (dstId === null) {
      throw new SyntaxError(
        `Line ${iterTok.line}: \`iterate\` with accumulator must bind its result to \`%dst = iterate ...\``,
      );
    }
    const { stmts, result } = this.parseBlock(bodyEnv, 'yield');
    if (!result) {
      throw new SyntaxError(`Line ${iterTok.line}: missing \`yield\` in \`iterate\` body`);
    }
    return {
      kind: 'forLoop',
      iterVar,
      bound,
      accInits,
      body: stmts,
      accYields: [result],
      finalDsts: [dstId],
    };
  }

  parseForStmt(env) {
    this.expect('for');
    const iterTok = this.next();
    const iterVar = this.defineVar(iterTok.text, 'i64', false, null, iterTok.line);
    this.expect('=');
    const startTok = this.next();
    const startVal = this.parseIntLiteral(startTok);
    if (startVal !== 0n) {
      throw new SyntaxError(`Line ${startTok.line}: \`for\` loop must start at 0`);
    }
    this.expect('..');
    const bound = this.parseOperand(env);
    const bodyEnv = new Map(env);
    bodyEnv.set(iterTok.text, iterVar);
    const { stmts } = this.parseBlock(bodyEnv, 'none');
    return {
      kind: 'forLoop',
      iterVar,
      bound,
      accInits: [],
      body: stmts,
      accYields: [],
      finalDsts: [],
    };
  }

  parseBlock(parentEnv, endMode) {
    this.expect('{');
    const env = new Map(parentEnv);
    const stmts = [];
    let result = null;

    while (true) {
      this.skipSemis();
      const tok = this.peek();
      if (tok === null) {
        throw new SyntaxError(`Line ${this.curLine()}: unclosed \`{\` block`);
      }
      if (tok === '}') {
        this.next();
        break;
      }
      if (tok === 'yield') {
        const yt = this.next();
        if (endMode !== 'yield') {
          throw new SyntaxError(`Line ${yt.line}: unexpected \`yield\` in this block`);
        }
        result = this.parseOperand(env);
        this.skipSemis();
        this.expect('}');
        break;
      }
      if (tok === 'ret' || tok === 'return') {
        const rt = this.next();
        if (endMode !== 'ret') {
          throw new SyntaxError(`Line ${rt.line}: unexpected \`${rt.text}\` inside nested block`);
        }
        result = this.parseOperand(env);
        this.skipSemis();
        this.expect('}');
        break;
      }
      if (tok === 'buf.store.u8' || tok === 'buf.store') {
        const opTok = this.next();
        const isU8 = opTok.text === 'buf.store.u8';
        const bufTok = this.next();
        const bufId = this.resolveBuf(bufTok, isU8 ? 'buf.u8' : 'buf');
        this.expect(',');
        const idx = this.parseOperand(env);
        this.expect(',');
        const val = this.parseOperand(env);
        stmts.push({
          kind: isU8 ? 'bufStoreU8' : 'bufStore',
          base: { kind: 'var', id: bufId, name: bufTok.text },
          idx,
          val,
        });
        continue;
      }
      if (tok === 'slice.store.u8' || tok === 'slice.store') {
        const opTok = this.next();
        const isU8 = opTok.text === 'slice.store.u8';
        const slTok = this.next();
        const sb = this.resolveSlice(slTok, isU8);
        this.expect(',');
        const idx = this.parseOperand(env);
        this.expect(',');
        const val = this.parseOperand(env);
        stmts.push({
          kind: isU8 ? 'sliceStoreU8' : 'sliceStore',
          base: sb.baseOp,
          len: sb.lenOp,
          idx,
          val,
        });
        continue;
      }
      if (tok === 'iterate') {
        stmts.push(this.parseIterateStmt(env, null));
        continue;
      }
      if (tok === 'for') {
        stmts.push(this.parseForStmt(env));
        continue;
      }
      if (tok === 'if') {
        // Statement-form void `if <cond> { ... } [else { ... }]`
        this.next();
        const cond = this.parseOperand(env);
        const thenBlk = this.parseBlock(env, 'none');
        let elseStmts = [];
        if (this.peek() === 'else') {
          this.next();
          elseStmts = this.parseBlock(env, 'none').stmts;
        }
        stmts.push({
          kind: 'ifVoid',
          cond,
          thenStmts: thenBlk.stmts,
          elseStmts,
        });
        continue;
      }
      if (tok.startsWith('%')) {
        const dstTok = this.next();
        this.expect('=');
        const rhs = this.peek();
        if (rhs === null) {
          throw new SyntaxError(`Line ${dstTok.line}: unexpected EOF after \`=\``);
        }

        if (rhs === 'slice.view.u8' || rhs === 'slice.view') {
          const opTok = this.next();
          const isU8 = opTok.text === 'slice.view.u8';
          const bufTok = this.next();
          const bufId = this.resolveBuf(bufTok, isU8 ? 'buf.u8' : 'buf');
          this.expect(',');
          const off = this.parseOperand(env);
          this.expect(',');
          const len = this.parseOperand(env);

          // Match canonical nssa_module slice.view semantics: if either offset or length
          // is negative, clamp the whole view to safe {offset=0, length=0} instead of
          // trapping at view creation or returning a negative slice.len.
          const zeroImm = { kind: 'imm', val: 0n };
          const offKnownNonNeg = off.kind === 'imm' && off.val >= 0n;
          const lenKnownNonNeg = len.kind === 'imm' && len.val >= 0n;
          let safeOff = off;
          let safeLen = len;
          if (!offKnownNonNeg || !lenKnownNonNeg) {
            const offNegId = this.allocTemp('i64', 'slice_off_neg');
            const lenNegId = this.allocTemp('i64', 'slice_len_neg');
            const badId = this.allocTemp('i64', 'slice_bad_view');
            const safeOffId = this.allocTemp('i64', 'slice_safe_off');
            const safeLenId = this.allocTemp('i64', 'slice_safe_len');
            stmts.push({
              kind: 'bin',
              dst: offNegId,
              op: 'i64.lt',
              lhs: off,
              rhs: zeroImm,
            });
            stmts.push({
              kind: 'bin',
              dst: lenNegId,
              op: 'i64.lt',
              lhs: len,
              rhs: zeroImm,
            });
            stmts.push({
              kind: 'bin',
              dst: badId,
              op: 'i64.or',
              lhs: { kind: 'var', id: offNegId },
              rhs: { kind: 'var', id: lenNegId },
            });
            stmts.push({
              kind: 'ite',
              dst: safeOffId,
              cond: { kind: 'var', id: badId },
              thenStmts: [],
              thenYield: zeroImm,
              elseStmts: [],
              elseYield: off,
            });
            stmts.push({
              kind: 'ite',
              dst: safeLenId,
              cond: { kind: 'var', id: badId },
              thenStmts: [],
              thenYield: zeroImm,
              elseStmts: [],
              elseYield: len,
            });
            safeOff = { kind: 'var', id: safeOffId };
            safeLen = { kind: 'var', id: safeLenId };
          }

          let baseOp = { kind: 'var', id: bufId, name: bufTok.text };
          if (!(safeOff.kind === 'imm' && safeOff.val === 0n)) {
            const ptrId = this.allocTemp('i32', 'slice_ptr');
            stmts.push({
              kind: 'ptrOffset',
              dst: ptrId,
              base: baseOp,
              off: safeOff,
              shift: isU8 ? 0 : 3,
            });
            baseOp = { kind: 'var', id: ptrId, name: this.vars[ptrId].name };
          }
          validateSsaIdent(dstTok.text, dstTok.line);
          if (this.defined.has(dstTok.text)) {
            throw new SyntaxError(`Line ${dstTok.line}: slice binding \`${dstTok.text}\` defined more than once`);
          }
          this.defined.add(dstTok.text);
          this.slices.set(dstTok.text, { baseOp, lenOp: safeLen, isU8 });
          continue;
        }

        if (rhs === 'slice.len.u8' || rhs === 'slice.len') {
          const opTok = this.next();
          const isU8 = opTok.text === 'slice.len.u8';
          const dstId = this.defineVar(dstTok.text, 'i64', false, null, dstTok.line);
          const slTok = this.next();
          const sb = this.resolveSlice(slTok, isU8);
          stmts.push({ kind: 'copy', dst: dstId, src: sb.lenOp });
          env.set(dstTok.text, dstId);
          continue;
        }

        if (rhs === 'buf.load.u8' || rhs === 'buf.load') {
          const opTok = this.next();
          const isU8 = opTok.text === 'buf.load.u8';
          const dstId = this.defineVar(dstTok.text, 'i64', false, null, dstTok.line);
          const bufTok = this.next();
          const bufId = this.resolveBuf(bufTok, isU8 ? 'buf.u8' : 'buf');
          this.expect(',');
          const idx = this.parseOperand(env);
          stmts.push({
            kind: isU8 ? 'bufLoadU8' : 'bufLoad',
            dst: dstId,
            base: { kind: 'var', id: bufId, name: bufTok.text },
            idx,
          });
          env.set(dstTok.text, dstId);
          continue;
        }

        if (rhs === 'slice.load.u8' || rhs === 'slice.load') {
          const opTok = this.next();
          const isU8 = opTok.text === 'slice.load.u8';
          const dstId = this.defineVar(dstTok.text, 'i64', false, null, dstTok.line);
          const slTok = this.next();
          const sb = this.resolveSlice(slTok, isU8);
          this.expect(',');
          const idx = this.parseOperand(env);
          stmts.push({
            kind: isU8 ? 'sliceLoadU8' : 'sliceLoad',
            dst: dstId,
            base: sb.baseOp,
            len: sb.lenOp,
            idx,
          });
          env.set(dstTok.text, dstId);
          continue;
        }

        if (rhs === 'if') {
          this.next();
          const dstId = this.defineVar(dstTok.text, 'i64', false, null, dstTok.line);
          const cond = this.parseOperand(env);
          const thenBlk = this.parseBlock(env, 'yield');
          this.expect('else');
          const elseBlk = this.parseBlock(env, 'yield');
          stmts.push({
            kind: 'ite',
            dst: dstId,
            cond,
            thenStmts: thenBlk.stmts,
            thenYield: thenBlk.result,
            elseStmts: elseBlk.stmts,
            elseYield: elseBlk.result,
          });
          env.set(dstTok.text, dstId);
          continue;
        }

        if (rhs === 'iterate') {
          const dstId = this.defineVar(dstTok.text, 'i64', false, null, dstTok.line);
          stmts.push(this.parseIterateStmt(env, dstId));
          env.set(dstTok.text, dstId);
          continue;
        }

        // Scalar ops: `i64.neg %a` or `<binop> %a, %b`
        const dstId = this.defineVar(dstTok.text, 'i64', false, null, dstTok.line);
        const opTok = this.next();
        const args = [this.parseOperand(env)];
        while (this.peek() === ',') {
          this.next();
          args.push(this.parseOperand(env));
        }

        if (opTok.text === 'i64.neg' && args.length === 1) {
          stmts.push({ kind: 'neg', dst: dstId, arg: args[0] });
        } else if (BINOP_TABLE[opTok.text] && args.length === 2) {
          stmts.push({ kind: 'bin', dst: dstId, op: opTok.text, lhs: args[0], rhs: args[1] });
        } else {
          throw new SyntaxError(
            `Line ${opTok.line}: unsupported Noble-SSA op \`${opTok.text}\` with ${args.length} arg(s)`,
          );
        }
        env.set(dstTok.text, dstId);
        continue;
      }

      const bad = this.next();
      throw new SyntaxError(`Line ${bad.line}: unexpected token \`${bad.text}\` in Noble-SSA block`);
    }

    if (endMode === 'ret' && !result) {
      throw new SyntaxError('Missing `ret` at end of function body');
    }
    if (endMode === 'yield' && !result) {
      throw new SyntaxError('Missing `yield` at end of block');
    }
    return { stmts, result };
  }
}

export function parseNssaModule(src) {
  const toks = tokenizeNssa(src);
  if (toks.length === 0) {
    throw new SyntaxError('Empty Noble-SSA source');
  }
  const parser = new NssaParser(toks);
  return parser.parseModule();
}

/* =========================================================================
 * Stage 3: WebAssembly 1.0 Binary Encoder (LEB128 + Sections) & WAT Emitter
 * ========================================================================= */

const WASM_VALTYPE_I32 = 0x7f;
const WASM_VALTYPE_I64 = 0x7e;
const WASM_BLOCKTYPE_VOID = 0x40;

const OP_BLOCK = 0x02;
const OP_LOOP = 0x03;
const OP_IF = 0x04;
const OP_ELSE = 0x05;
const OP_END = 0x0b;
const OP_BR = 0x0c;
const OP_BR_IF = 0x0d;
const OP_LOCAL_GET = 0x20;
const OP_LOCAL_SET = 0x21;
const OP_I64_LOAD = 0x29;
const OP_I64_LOAD8_U = 0x31;
const OP_I64_STORE = 0x37;
const OP_I64_STORE8 = 0x3c;
const OP_UNREACHABLE = 0x00;
const OP_MEMORY_SIZE = 0x3f;
const OP_I32_CONST = 0x41;
const OP_I64_CONST = 0x42;
const OP_I32_EQZ = 0x45;
const OP_I64_NE = 0x52;
const OP_I64_LT_S = 0x53;
const OP_I64_LT_U = 0x54;
const OP_I64_LE_U = 0x58;
const OP_I64_GE_S = 0x59;
const OP_I32_ADD = 0x6a;
const OP_I32_AND = 0x71;
const OP_I32_SHL = 0x74;
const OP_I64_ADD = 0x7c;
const OP_I64_SUB = 0x7d;
const OP_I64_SHL = 0x86;
const OP_I32_WRAP_I64 = 0xa7;
const OP_I64_EXTEND_I32_U = 0xad;

const textEncoder = new TextEncoder();

function pushU32Leb(out, value) {
  let v = value >>> 0;
  do {
    let byte = v & 0x7f;
    v >>>= 7;
    if (v !== 0) byte |= 0x80;
    out.push(byte);
  } while (v !== 0);
}

function pushS32Leb(out, value) {
  let v = value | 0;
  while (true) {
    const byte = v & 0x7f;
    v >>= 7;
    const signBit = (byte & 0x40) !== 0;
    if ((v === 0 && !signBit) || (v === -1 && signBit)) {
      out.push(byte);
      break;
    }
    out.push(byte | 0x80);
  }
}

function pushS64Leb(out, value) {
  let v = BigInt.asIntN(64, BigInt(value));
  while (true) {
    const byte = Number(v & 0x7fn);
    v >>= 7n;
    const signBit = (byte & 0x40) !== 0;
    if ((v === 0n && !signBit) || (v === -1n && signBit)) {
      out.push(byte);
      break;
    }
    out.push(byte | 0x80);
  }
}

function pushStr(out, str) {
  const bytes = textEncoder.encode(str);
  pushU32Leb(out, bytes.length);
  for (let i = 0; i < bytes.length; i++) out.push(bytes[i]);
}

function encodeSection(sectionId, payload) {
  const sec = [sectionId];
  pushU32Leb(sec, payload.length);
  for (let i = 0; i < payload.length; i++) sec.push(payload[i]);
  return sec;
}

function watIdent(name) {
  return '$' + name.replace(/^%/, '');
}

class FuncCodegen {
  constructor(fn) {
    this.fn = fn;
    this.code = [];
    this.watLines = [];
    this.indent = 2;

    // Map IR varId -> WASM local index (params first in exact signature order, then non-param locals)
    this.localIdx = new Map();
    let idx = 0;
    for (const p of fn.params) {
      this.localIdx.set(p.id, idx++);
    }
    this.nonParamLocals = [];
    for (const v of fn.vars) {
      if (!v.isParam) {
        this.localIdx.set(v.id, idx++);
        this.nonParamLocals.push(v);
      }
    }
  }

  localOf(varId) {
    const idx = this.localIdx.get(varId);
    if (idx === undefined) throw new Error(`Internal codegen error: unknown varId ${varId}`);
    return idx;
  }

  varInfo(varId) {
    return this.fn.vars[varId];
  }

  w(line) {
    this.watLines.push('  '.repeat(this.indent) + line);
  }

  emitI64Operand(op) {
    if (op.kind === 'imm') {
      this.code.push(OP_I64_CONST);
      pushS64Leb(this.code, op.val);
      this.w(`i64.const ${op.val.toString()}`);
      return;
    }
    const info = this.varInfo(op.id);
    const lidx = this.localOf(op.id);
    this.code.push(OP_LOCAL_GET);
    pushU32Leb(this.code, lidx);
    this.w(`local.get ${watIdent(info.name)}`);
    if (info.valType === 'i32') {
      this.code.push(OP_I64_EXTEND_I32_U);
      this.w('i64.extend_i32_u');
    }
  }

  emitPtrOperand(op) {
    if (op.kind === 'imm') {
      const v32 = Number(BigInt.asUintN(32, op.val)) | 0;
      this.code.push(OP_I32_CONST);
      pushS32Leb(this.code, v32);
      this.w(`i32.const ${v32}`);
      return;
    }
    const info = this.varInfo(op.id);
    const lidx = this.localOf(op.id);
    this.code.push(OP_LOCAL_GET);
    pushU32Leb(this.code, lidx);
    this.w(`local.get ${watIdent(info.name)}`);
    if (info.valType === 'i64') {
      this.code.push(OP_I32_WRAP_I64);
      this.w('i32.wrap_i64');
    }
  }

  emitCheckedMemFitCond(baseOp, idxOp, shift, elemSize, requireU32Ptr = false) {
    // Enforce 64-bit unsigned index + checked byte address fit strictly inside WASM linear memory
    // BEFORE any `i32.wrap_i64` / `i32.shl` / `i32.add` so 64->32 truncation can NEVER wrap to 0.
    //   1. idx <=_u maxIdx (0x1FFFFFFF for 8-byte elements, 0xFFFFFFFF for 1-byte elements)
    //   2. i64.extend_i32_u(base) + (idx << shift) + elemSize <=_u (i64.extend_i32_u(memory.size 0) << 16)
    //   3. (when requireU32Ptr) i64.extend_i32_u(base) + (idx << shift) <=_u 0xFFFFFFFF
    const maxIdx = shift === 3 ? 0x1fffffffn : 0xffffffffn;

    this.emitI64Operand(idxOp);
    this.code.push(OP_I64_CONST);
    pushS64Leb(this.code, maxIdx);
    this.w(`i64.const ${maxIdx.toString()}`);
    this.code.push(OP_I64_LE_U);
    this.w('i64.le_u');

    this.emitPtrOperand(baseOp);
    this.code.push(OP_I64_EXTEND_I32_U);
    this.w('i64.extend_i32_u');

    this.emitI64Operand(idxOp);
    if (shift > 0) {
      this.code.push(OP_I64_CONST);
      pushS64Leb(this.code, BigInt(shift));
      this.w(`i64.const ${shift}`);
      this.code.push(OP_I64_SHL);
      this.w('i64.shl');
    }
    this.code.push(OP_I64_ADD);
    this.w('i64.add');

    if (elemSize > 0n) {
      this.code.push(OP_I64_CONST);
      pushS64Leb(this.code, elemSize);
      this.w(`i64.const ${elemSize.toString()}`);
      this.code.push(OP_I64_ADD);
      this.w('i64.add');
    }

    this.code.push(OP_MEMORY_SIZE, 0x00);
    this.w('memory.size');
    this.code.push(OP_I64_EXTEND_I32_U);
    this.w('i64.extend_i32_u');
    this.code.push(OP_I64_CONST);
    pushS64Leb(this.code, 16n);
    this.w('i64.const 16');
    this.code.push(OP_I64_SHL);
    this.w('i64.shl');

    this.code.push(OP_I64_LE_U);
    this.w('i64.le_u');

    this.code.push(OP_I32_AND);
    this.w('i32.and');

    if (requireU32Ptr) {
      this.emitPtrOperand(baseOp);
      this.code.push(OP_I64_EXTEND_I32_U);
      this.w('i64.extend_i32_u');
      this.emitI64Operand(idxOp);
      if (shift > 0) {
        this.code.push(OP_I64_CONST);
        pushS64Leb(this.code, BigInt(shift));
        this.w(`i64.const ${shift}`);
        this.code.push(OP_I64_SHL);
        this.w('i64.shl');
      }
      this.code.push(OP_I64_ADD);
      this.w('i64.add');
      this.code.push(OP_I64_CONST);
      pushS64Leb(this.code, 0xffffffffn);
      this.w('i64.const 4294967295');
      this.code.push(OP_I64_LE_U);
      this.w('i64.le_u');
      this.code.push(OP_I32_AND);
      this.w('i32.and');
    }
  }

  emitTrapUnlessMemFits(baseOp, idxOp, shift, elemSize, requireU32Ptr = false) {
    this.emitCheckedMemFitCond(baseOp, idxOp, shift, elemSize, requireU32Ptr);
    this.code.push(OP_I32_EQZ);
    this.w('i32.eqz');
    this.code.push(OP_IF, WASM_BLOCKTYPE_VOID);
    this.w('if');
    this.indent++;
    this.code.push(OP_UNREACHABLE);
    this.w('unreachable');
    this.indent--;
    this.code.push(OP_END);
    this.w('end');
  }

  emitEffectiveAddr(baseOp, idxOp, shift) {
    const maxIdx = shift === 3 ? 0x1fffffffn : 0xffffffffn;
    const elemSize = 1n << BigInt(shift);
    // Fast constant offset folding into WASM memarg.offset (exact u33 math in WASM 1.0)
    // when 0 <= idx <= maxIdx; fail closed with `unreachable` on out-of-range immediates.
    if (idxOp.kind === 'imm') {
      if (idxOp.val < 0n || idxOp.val > maxIdx) {
        this.code.push(OP_UNREACHABLE);
        this.w('unreachable');
        this.code.push(OP_I32_CONST);
        pushS32Leb(this.code, 0);
        this.w('i32.const 0');
        return 0;
      }
      const byteOff = idxOp.val << BigInt(shift);
      this.emitPtrOperand(baseOp);
      return Number(byteOff);
    }
    this.emitTrapUnlessMemFits(baseOp, idxOp, shift, elemSize, false);
    this.emitPtrOperand(baseOp);
    this.emitI64Operand(idxOp);
    this.code.push(OP_I32_WRAP_I64);
    this.w('i32.wrap_i64');
    if (shift > 0) {
      this.code.push(OP_I32_CONST);
      pushS32Leb(this.code, shift);
      this.w(`i32.const ${shift}`);
      this.code.push(OP_I32_SHL);
      this.w('i32.shl');
    }
    this.code.push(OP_I32_ADD);
    this.w('i32.add');
    return 0;
  }

  emitSliceInBoundsCond(baseOp, idxOp, lenOp, shift) {
    // Enforce BOTH:
    //   1. (len >=_s 0) & (idx <_u len)  [unsigned 64-bit bounds check, rejecting negative len/idx]
    //   2. idx <=_u maxIdx & (base + (idx << shift) + elemSize <=_u mem_bytes)
    // BEFORE any `i32.wrap_i64` can execute.
    const elemSize = 1n << BigInt(shift);

    this.emitI64Operand(lenOp);
    this.code.push(OP_I64_CONST);
    pushS64Leb(this.code, 0n);
    this.w('i64.const 0');
    this.code.push(OP_I64_GE_S);
    this.w('i64.ge_s');

    this.emitI64Operand(idxOp);
    this.emitI64Operand(lenOp);
    this.code.push(OP_I64_LT_U);
    this.w('i64.lt_u');

    this.code.push(OP_I32_AND);
    this.w('i32.and');

    this.emitCheckedMemFitCond(baseOp, idxOp, shift, elemSize, false);
    this.code.push(OP_I32_AND);
    this.w('i32.and');
  }

  emitLocalSet(varId) {
    const info = this.varInfo(varId);
    const lidx = this.localOf(varId);
    this.code.push(OP_LOCAL_SET);
    pushU32Leb(this.code, lidx);
    this.w(`local.set ${watIdent(info.name)}`);
  }

  emitStmts(stmts) {
    for (const s of stmts) {
      this.emitStmt(s);
    }
  }

  emitStmt(s) {
    switch (s.kind) {
      case 'copy': {
        this.emitI64Operand(s.src);
        this.emitLocalSet(s.dst);
        return;
      }

      case 'ptrOffset': {
        this.emitTrapUnlessMemFits(s.base, s.off, s.shift, 0n, true);
        this.emitPtrOperand(s.base);
        this.emitI64Operand(s.off);
        this.code.push(OP_I32_WRAP_I64);
        this.w('i32.wrap_i64');
        if (s.shift > 0) {
          this.code.push(OP_I32_CONST);
          pushS32Leb(this.code, s.shift);
          this.w(`i32.const ${s.shift}`);
          this.code.push(OP_I32_SHL);
          this.w('i32.shl');
        }
        this.code.push(OP_I32_ADD);
        this.w('i32.add');
        this.emitLocalSet(s.dst);
        return;
      }

      case 'neg': {
        this.code.push(OP_I64_CONST);
        pushS64Leb(this.code, 0n);
        this.w('i64.const 0');
        this.emitI64Operand(s.arg);
        this.code.push(OP_I64_SUB);
        this.w('i64.sub');
        this.emitLocalSet(s.dst);
        return;
      }

      case 'bin': {
        const meta = BINOP_TABLE[s.op];
        this.emitI64Operand(s.lhs);
        this.emitI64Operand(s.rhs);
        this.code.push(meta.wasmOp);
        this.w(meta.wat);
        if (meta.isCmp) {
          this.code.push(OP_I64_EXTEND_I32_U);
          this.w('i64.extend_i32_u');
        }
        this.emitLocalSet(s.dst);
        return;
      }

      case 'bufLoadU8': {
        const offset = this.emitEffectiveAddr(s.base, s.idx, 0);
        this.code.push(OP_I64_LOAD8_U);
        pushU32Leb(this.code, 0); // align=0 (1-byte)
        pushU32Leb(this.code, offset);
        this.w(offset ? `i64.load8_u offset=${offset}` : 'i64.load8_u');
        this.emitLocalSet(s.dst);
        return;
      }

      case 'bufStoreU8': {
        const offset = this.emitEffectiveAddr(s.base, s.idx, 0);
        this.emitI64Operand(s.val);
        this.code.push(OP_I64_STORE8);
        pushU32Leb(this.code, 0);
        pushU32Leb(this.code, offset);
        this.w(offset ? `i64.store8 offset=${offset}` : 'i64.store8');
        return;
      }

      case 'bufLoad': {
        const offset = this.emitEffectiveAddr(s.base, s.idx, 3);
        this.code.push(OP_I64_LOAD);
        pushU32Leb(this.code, 3); // align=3 (8-byte natural alignment hint)
        pushU32Leb(this.code, offset);
        this.w(offset ? `i64.load offset=${offset} align=8` : 'i64.load align=8');
        this.emitLocalSet(s.dst);
        return;
      }

      case 'bufStore': {
        const offset = this.emitEffectiveAddr(s.base, s.idx, 3);
        this.emitI64Operand(s.val);
        this.code.push(OP_I64_STORE);
        pushU32Leb(this.code, 3);
        pushU32Leb(this.code, offset);
        this.w(offset ? `i64.store offset=${offset} align=8` : 'i64.store align=8');
        return;
      }

      case 'sliceLoadU8': {
        this.emitSliceInBoundsCond(s.base, s.idx, s.len, 0);
        this.code.push(OP_IF, WASM_VALTYPE_I64);
        this.w('if (result i64)');
        this.indent++;
        const offset = this.emitEffectiveAddr(s.base, s.idx, 0);
        this.code.push(OP_I64_LOAD8_U);
        pushU32Leb(this.code, 0);
        pushU32Leb(this.code, offset);
        this.w(offset ? `i64.load8_u offset=${offset}` : 'i64.load8_u');
        this.indent--;
        this.code.push(OP_ELSE);
        this.w('else');
        this.indent++;
        this.code.push(OP_I64_CONST);
        pushS64Leb(this.code, 0n);
        this.w('i64.const 0');
        this.indent--;
        this.code.push(OP_END);
        this.w('end');
        this.emitLocalSet(s.dst);
        return;
      }

      case 'sliceStoreU8': {
        this.emitSliceInBoundsCond(s.base, s.idx, s.len, 0);
        this.code.push(OP_IF, WASM_BLOCKTYPE_VOID);
        this.w('if');
        this.indent++;
        const offset = this.emitEffectiveAddr(s.base, s.idx, 0);
        this.emitI64Operand(s.val);
        this.code.push(OP_I64_STORE8);
        pushU32Leb(this.code, 0);
        pushU32Leb(this.code, offset);
        this.w(offset ? `i64.store8 offset=${offset}` : 'i64.store8');
        this.indent--;
        this.code.push(OP_END);
        this.w('end');
        return;
      }

      case 'sliceLoad': {
        this.emitSliceInBoundsCond(s.base, s.idx, s.len, 3);
        this.code.push(OP_IF, WASM_VALTYPE_I64);
        this.w('if (result i64)');
        this.indent++;
        const offset = this.emitEffectiveAddr(s.base, s.idx, 3);
        this.code.push(OP_I64_LOAD);
        pushU32Leb(this.code, 3);
        pushU32Leb(this.code, offset);
        this.w(offset ? `i64.load offset=${offset} align=8` : 'i64.load align=8');
        this.indent--;
        this.code.push(OP_ELSE);
        this.w('else');
        this.indent++;
        this.code.push(OP_I64_CONST);
        pushS64Leb(this.code, 0n);
        this.w('i64.const 0');
        this.indent--;
        this.code.push(OP_END);
        this.w('end');
        this.emitLocalSet(s.dst);
        return;
      }

      case 'sliceStore': {
        this.emitSliceInBoundsCond(s.base, s.idx, s.len, 3);
        this.code.push(OP_IF, WASM_BLOCKTYPE_VOID);
        this.w('if');
        this.indent++;
        const offset = this.emitEffectiveAddr(s.base, s.idx, 3);
        this.emitI64Operand(s.val);
        this.code.push(OP_I64_STORE);
        pushU32Leb(this.code, 3);
        pushU32Leb(this.code, offset);
        this.w(offset ? `i64.store offset=${offset} align=8` : 'i64.store align=8');
        this.indent--;
        this.code.push(OP_END);
        this.w('end');
        return;
      }

      case 'ite': {
        this.emitI64Operand(s.cond);
        this.code.push(OP_I64_CONST);
        pushS64Leb(this.code, 0n);
        this.w('i64.const 0');
        this.code.push(OP_I64_NE);
        this.w('i64.ne');
        this.code.push(OP_IF, WASM_VALTYPE_I64);
        this.w('if (result i64)');
        this.indent++;
        this.emitStmts(s.thenStmts);
        this.emitI64Operand(s.thenYield);
        this.indent--;
        this.code.push(OP_ELSE);
        this.w('else');
        this.indent++;
        this.emitStmts(s.elseStmts);
        this.emitI64Operand(s.elseYield);
        this.indent--;
        this.code.push(OP_END);
        this.w('end');
        this.emitLocalSet(s.dst);
        return;
      }

      case 'ifVoid': {
        this.emitI64Operand(s.cond);
        this.code.push(OP_I64_CONST);
        pushS64Leb(this.code, 0n);
        this.w('i64.const 0');
        this.code.push(OP_I64_NE);
        this.w('i64.ne');
        this.code.push(OP_IF, WASM_BLOCKTYPE_VOID);
        this.w('if');
        this.indent++;
        this.emitStmts(s.thenStmts);
        this.indent--;
        if (s.elseStmts.length > 0) {
          this.code.push(OP_ELSE);
          this.w('else');
          this.indent++;
          this.emitStmts(s.elseStmts);
          this.indent--;
        }
        this.code.push(OP_END);
        this.w('end');
        return;
      }

      case 'forLoop': {
        // Initialize iterVar = 0 and all loop-carried accumulators
        this.code.push(OP_I64_CONST);
        pushS64Leb(this.code, 0n);
        this.w('i64.const 0');
        this.emitLocalSet(s.iterVar);

        for (const acc of s.accInits) {
          this.emitI64Operand(acc.init);
          this.emitLocalSet(acc.id);
        }

        // block $break (depth 1) { loop $cont (depth 0) { if i >=_s bound break; body; update; i++; br $cont } }
        this.code.push(OP_BLOCK, WASM_BLOCKTYPE_VOID);
        this.w('block');
        this.indent++;
        this.code.push(OP_LOOP, WASM_BLOCKTYPE_VOID);
        this.w('loop');
        this.indent++;

        // Exit condition: i >=_s bound -> br_if 1
        this.emitI64Operand({ kind: 'var', id: s.iterVar });
        this.emitI64Operand(s.bound);
        this.code.push(OP_I64_GE_S);
        this.w('i64.ge_s');
        this.code.push(OP_BR_IF);
        pushU32Leb(this.code, 1);
        this.w('br_if 1');

        // Loop body
        this.emitStmts(s.body);

        // Update accumulators (evaluate all yields first, then store in reverse order)
        for (let k = 0; k < s.accYields.length; k++) {
          this.emitI64Operand(s.accYields[k]);
        }
        for (let k = s.accYields.length - 1; k >= 0; k--) {
          this.emitLocalSet(s.accInits[k].id);
        }

        // iterVar = iterVar + 1
        this.emitI64Operand({ kind: 'var', id: s.iterVar });
        this.code.push(OP_I64_CONST);
        pushS64Leb(this.code, 1n);
        this.w('i64.const 1');
        this.code.push(OP_I64_ADD);
        this.w('i64.add');
        this.emitLocalSet(s.iterVar);

        // Continue loop
        this.code.push(OP_BR);
        pushU32Leb(this.code, 0);
        this.w('br 0');

        this.indent--;
        this.code.push(OP_END);
        this.w('end');
        this.indent--;
        this.code.push(OP_END);
        this.w('end');

        // Bind final accumulator outputs
        for (let k = 0; k < s.finalDsts.length; k++) {
          this.emitI64Operand({ kind: 'var', id: s.accInits[k].id });
          this.emitLocalSet(s.finalDsts[k]);
        }
        return;
      }

      default:
        throw new Error(`Internal codegen error: unhandled stmt kind \`${s.kind}\``);
    }
  }

  compile() {
    this.emitStmts(this.fn.stmts);
    this.emitI64Operand(this.fn.ret);
    this.code.push(OP_END);

    // Encode compressed local declaration runs
    const runs = [];
    for (const v of this.nonParamLocals) {
      const vt = v.valType === 'i32' ? WASM_VALTYPE_I32 : WASM_VALTYPE_I64;
      if (runs.length > 0 && runs[runs.length - 1].vt === vt) {
        runs[runs.length - 1].count++;
      } else {
        runs.push({ count: 1, vt });
      }
    }

    const body = [];
    pushU32Leb(body, runs.length);
    for (const r of runs) {
      pushU32Leb(body, r.count);
      body.push(r.vt);
    }
    for (let i = 0; i < this.code.length; i++) body.push(this.code[i]);

    const paramSig = this.fn.params
      .map((p) => `(param ${watIdent(p.name)} ${p.valType})`)
      .join(' ');
    const localDecls = this.nonParamLocals
      .map((v) => `    (local ${watIdent(v.name)} ${v.valType})`)
      .join('\n');

    const watHeader = `  (func $${this.fn.name} (export "${this.fn.name}")${paramSig ? ' ' + paramSig : ''} (result i64)`;
    const wat = [watHeader, ...(localDecls ? [localDecls] : []), ...this.watLines, '  )'].join('\n');

    return { body, wat };
  }
}

/**
 * Compile Noble-SSA `.nssa` source directly into a spec-compliant WebAssembly 1.0 binary!
 *
 * @param {string} src - Noble-SSA source containing one or more `fn ... -> i64 { ... }` definitions.
 * @param {{ memoryMinPages?: number }} [opts]
 * @returns {{
 *   wasmBytes: Uint8Array,
 *   wat: string,
 *   exports: string[],
 *   functions: Array<{ name: string, params: Array<{ name: string, kind: string, valType: string }> }>,
 *   blake3: string,
 *   compileMs: number
 * }}
 */
export function compileNssaToWasm(src, opts = {}) {
  const t0 = performance.now();
  const memoryMinPages = opts.memoryMinPages ?? 1;
  const fns = parseNssaModule(src);

  // Deduplicate function types for Section 1 (Type)
  const types = [];
  const typeKeyToIdx = new Map();
  const fnTypeIndices = [];

  for (const fn of fns) {
    const paramBytes = fn.params.map((p) =>
      p.valType === 'i32' ? WASM_VALTYPE_I32 : WASM_VALTYPE_I64,
    );
    const key = paramBytes.join(',') + '->i64';
    let tidx = typeKeyToIdx.get(key);
    if (tidx === undefined) {
      tidx = types.length;
      typeKeyToIdx.set(key, tidx);
      types.push(paramBytes);
    }
    fnTypeIndices.push(tidx);
  }

  // Section 1: Type section
  const typePayload = [];
  pushU32Leb(typePayload, types.length);
  for (const paramBytes of types) {
    typePayload.push(0x60); // functype
    pushU32Leb(typePayload, paramBytes.length);
    for (const pb of paramBytes) typePayload.push(pb);
    typePayload.push(1, WASM_VALTYPE_I64); // (result i64)
  }

  // Section 2: Import section (`env.memory`, unbounded max so it attaches to any shared WebAssembly.Memory)
  const importPayload = [];
  pushU32Leb(importPayload, 1);
  pushStr(importPayload, 'env');
  pushStr(importPayload, 'memory');
  importPayload.push(0x02); // import kind: memory
  importPayload.push(0x00); // limits: min only (no max)
  pushU32Leb(importPayload, memoryMinPages);

  // Section 3: Function section
  const funcPayload = [];
  pushU32Leb(funcPayload, fnTypeIndices.length);
  for (const tidx of fnTypeIndices) pushU32Leb(funcPayload, tidx);

  // Section 7: Export section (export every Noble function by name)
  const exportPayload = [];
  pushU32Leb(exportPayload, fns.length);
  for (let i = 0; i < fns.length; i++) {
    pushStr(exportPayload, fns[i].name);
    exportPayload.push(0x00); // export kind: func
    pushU32Leb(exportPayload, i);
  }

  // Section 10: Code section + WAT disassembly
  const codePayload = [];
  pushU32Leb(codePayload, fns.length);
  const watFuncs = [];

  for (const fn of fns) {
    const cg = new FuncCodegen(fn);
    const { body, wat } = cg.compile();
    pushU32Leb(codePayload, body.length);
    for (let i = 0; i < body.length; i++) codePayload.push(body[i]);
    watFuncs.push(wat);
  }

  // Assemble full WebAssembly 1.0 binary (`\0asm\x01\x00\x00\x00`)
  const out = [
    0x00, 0x61, 0x73, 0x6d, // magic "\0asm"
    0x01, 0x00, 0x00, 0x00, // version 1
    ...encodeSection(1, typePayload),
    ...encodeSection(2, importPayload),
    ...encodeSection(3, funcPayload),
    ...encodeSection(7, exportPayload),
    ...encodeSection(10, codePayload),
  ];

  const wasmBytes = new Uint8Array(out);
  const blake3 = bytesToHex(blake3Bytes(wasmBytes));
  const wat = [
    '(module',
    `  (import "env" "memory" (memory ${memoryMinPages}))`,
    ...watFuncs,
    ')',
  ].join('\n');

  const compileMs = Number((performance.now() - t0).toFixed(3));
  return {
    wasmBytes,
    wat,
    exports: fns.map((f) => f.name),
    functions: fns.map((f) => ({
      name: f.name,
      params: f.params.map((p) => ({ name: p.name, kind: p.kind, valType: p.valType })),
    })),
    blake3,
    compileMs,
  };
}
