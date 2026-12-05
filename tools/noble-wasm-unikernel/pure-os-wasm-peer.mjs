/**
 * Pure Noble OS Direct StoreWorld `.nssa` -> WebAssembly 1.0 (`wasm32`) Compiler & Mesh Peer
 * (`tools/noble-wasm-unikernel/pure-os-wasm-peer.mjs`)
 *
 * Zero C11, zero Clang, zero `wasm-ld`, zero external dependencies.
 * Runs identically in Bun AND directly inside any modern web browser.
 *
 * Compiles ALL 8 actual `kernels/os/*.nssa` Pure Noble OS kernels:
 *   - `os_cap_arena.nssa`    (`os_cap_arena_exec`)
 *   - `os_linear_ring.nssa`  (`os_linear_ring_exec`)
 *   - `os_cafs_engine.nssa`  (`os_cafs_engine_exec`)
 *   - `os_kv_engine.nssa`    (`os_kv_engine_exec`)
 *   - `os_sip_exec.nssa`     (`os_sip_exec_step`)
 *   - `os_mesh_proto.nssa`   (`os_mesh_proto_exec`)
 *   - `os_shell_parse.nssa`  (`os_shell_parse_exec`)
 *   - `os_pure_kernel.nssa`  (`os_pure_kernel_step`, calling all 7 callees via `call_sw`)
 * directly into ONE spec-valid WebAssembly 1.0 binary exporting `memory` + all 8 OS functions.
 */

import { blake3Bytes, blake3Hex, bytesToHex } from '../noble-spec-dossier/blake3.mjs';

export { blake3Bytes, blake3Hex, bytesToHex };

/* =========================================================================
 * Constants & Shared Pure Noble OS Memory / Wire Layout
 * ========================================================================= */

export const PURE_OS_KERNEL_ORDER = [
  'os_cap_arena',
  'os_linear_ring',
  'os_cafs_engine',
  'os_kv_engine',
  'os_sip_exec',
  'os_mesh_proto',
  'os_shell_parse',
  'os_pure_kernel',
];

export const WORLD_OFFSET = 0;
export const WORLD_SIZE = 16384;
export const IO_OFFSET = 16384;
export const IO_SIZE = 1024;
export const MESH_PKT_OFFSET = 17408; // 24 B header + up to 1024 B payload
export const MESH_PKT_CAP = 1088;
export const MESH_IO_OFFSET = 18560; // 64 B mailbox

export const SUB_ARENA_OFFSETS = Object.freeze({
  cap_arena: 0,      // [    0.. 2048)
  linear_ring: 2048, // [ 2048.. 4096)
  cafs_fs: 4096,     // [ 4096.. 8192)
  kv_table: 8192,    // [ 8192..12288)
  sip_table: 12288,  // [12288..14336)
  mesh_pkt: 14336,   // [14336..14592)
  cmd_line: 14592,   // [14592..14848)
  sub_io: 14848,     // [14848..14912)
  os_globals: 14912, // [14912..16384)
});

export const NMSH_OPCODES = Object.freeze({
  PING: 1,
  KV_GET: 2,
  KV_SET: 3,
  FS_READ: 4,
  FS_WRITE: 5,
  DELEGATE: 6,
  MIGRATE: 7,
  REPLY_BIT: 0x80,
});

export const NMSH_OPCODE_NAMES = Object.freeze({
  1: 'PING',
  2: 'KV_GET',
  3: 'KV_SET',
  4: 'FS_READ',
  5: 'FS_WRITE',
  6: 'DELEGATE',
  7: 'MIGRATE',
  0x81: 'PING_REPLY',
  0x82: 'KV_GET_REPLY',
  0x83: 'KV_SET_REPLY',
  0x84: 'FS_READ_REPLY',
  0x85: 'FS_WRITE_REPLY',
  0x86: 'DELEGATE_REPLY',
  0x87: 'MIGRATE_REPLY',
});

export const NMSH_CAPS = Object.freeze({
  READ: 0x01,
  WRITE: 0x02,
  RESERVED_4: 0x04,
  EXEC: 0x08,
  DELEGATE: 0x10,
  ALL: 0x1f,
  MIGRATE: 0x0a, // EXEC | WRITE
});

export const SIP_RUN_STATES = Object.freeze({
  0: 'EMPTY',
  1: 'RUNNING',
  2: 'FROZEN',
  3: 'TRANSFERRED',
  4: 'ACTIVE_REMOTE',
});

export const SIP_MIGRATION_PAYLOAD_BYTES = 72; // 9 x u64 LE

const TEXT_ENCODER = new TextEncoder();
const TEXT_DECODER = new TextDecoder();

/* =========================================================================
 * Stage 1: StoreWorld Noble-SSA Tokenizer (preserves `#` for `@callee#hash`)
 * ========================================================================= */

const SINGLE_PUNCT = new Set(['(', ')', '{', '}', ',', ':', '=', ';']);

export function tokenizeStoreWorldNssa(src) {
  const toks = [];
  const lines = String(src).split(/\r?\n/);
  for (let lineIdx = 0; lineIdx < lines.length; lineIdx++) {
    let code = lines[lineIdx];
    const slashIdx = code.indexOf('//');
    if (slashIdx >= 0) code = code.slice(0, slashIdx);
    const trimmed = code.trim();
    if (!trimmed) continue;
    // Entry precondition directives (`@pre ...`) live on their own header lines
    if (trimmed.startsWith('@pre')) continue;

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
 * Stage 2: StoreWorld Noble-SSA Parser -> Uniform 64-bit Slot IR
 * ========================================================================= */

const SW_BINOPS = Object.freeze({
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
  'i64.slt':   { wasmOp: 0x53, wat: 'i64.lt_s',  isCmp: true },
  'i64.lt_s':  { wasmOp: 0x53, wat: 'i64.lt_s',  isCmp: true },
  'i64.ult':   { wasmOp: 0x54, wat: 'i64.lt_u',  isCmp: true },
  'i64.lt_u':  { wasmOp: 0x54, wat: 'i64.lt_u',  isCmp: true },
  'i64.sgt':   { wasmOp: 0x55, wat: 'i64.gt_s',  isCmp: true },
  'i64.gt_s':  { wasmOp: 0x55, wat: 'i64.gt_s',  isCmp: true },
  'i64.ugt':   { wasmOp: 0x56, wat: 'i64.gt_u',  isCmp: true },
  'i64.gt_u':  { wasmOp: 0x56, wat: 'i64.gt_u',  isCmp: true },
  'i64.sle':   { wasmOp: 0x57, wat: 'i64.le_s',  isCmp: true },
  'i64.le_s':  { wasmOp: 0x57, wat: 'i64.le_s',  isCmp: true },
  'i64.ule':   { wasmOp: 0x58, wat: 'i64.le_u',  isCmp: true },
  'i64.le_u':  { wasmOp: 0x58, wat: 'i64.le_u',  isCmp: true },
  'i64.sge':   { wasmOp: 0x59, wat: 'i64.ge_s',  isCmp: true },
  'i64.ge_s':  { wasmOp: 0x59, wat: 'i64.ge_s',  isCmp: true },
  'i64.uge':   { wasmOp: 0x5a, wat: 'i64.ge_u',  isCmp: true },
  'i64.ge_u':  { wasmOp: 0x5a, wat: 'i64.ge_u',  isCmp: true },
});

const LOAD_OPS = Object.freeze({
  'buf.load.u8':     { width: 1, be: false },
  'buf.load.u16':    { width: 2, be: false },
  'buf.load.u32':    { width: 4, be: false },
  'buf.load.u64':    { width: 8, be: false },
  'buf.load_be.u16': { width: 2, be: true },
  'buf.load_be.u32': { width: 4, be: true },
  'buf.load_be.u64': { width: 8, be: true },
});

const STORE_OPS = Object.freeze({
  'buf.store.u8':     { width: 1, be: false },
  'buf.store.u16':    { width: 2, be: false },
  'buf.store.u32':    { width: 4, be: false },
  'buf.store.u64':    { width: 8, be: false },
  'buf.store_be.u16': { width: 2, be: true },
  'buf.store_be.u32': { width: 4, be: true },
  'buf.store_be.u64': { width: 8, be: true },
});

function isIntLiteralText(s) {
  return /^0[xX][0-9a-fA-F]+$/.test(s) || /^-?[0-9]+$/.test(s);
}

function parseInt64Literal(tok) {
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
    if (v < -(1n << 63n) || v > 0xffffffffffffffffn) {
      throw new SyntaxError(`Line ${tok.line}: integer literal out of 64-bit range \`${s}\``);
    }
    return BigInt.asIntN(64, v);
  }
  throw new SyntaxError(`Line ${tok.line}: invalid i64 literal \`${s}\``);
}

function validateSsaVar(name, line) {
  if (!/^%[A-Za-z0-9_]+$/.test(name)) {
    throw new SyntaxError(`Line ${line}: invalid SSA identifier \`${name}\``);
  }
}

class StoreWorldParser {
  constructor(toks) {
    this.toks = toks;
    this.pos = 0;
  }

  peek(offset = 0) {
    return this.toks[this.pos + offset]?.text ?? null;
  }

  curLine() {
    return this.toks[this.pos]?.line ?? (this.toks[this.toks.length - 1]?.line ?? 1);
  }

  next() {
    const t = this.toks[this.pos];
    if (!t) {
      throw new SyntaxError(`Line ${this.curLine()}: unexpected end of StoreWorld `.concat('SSA input'));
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

  allocLocal(name, valType = 'i64', isParam = false) {
    const id = this.locals.length;
    this.locals.push({ id, name, valType, isParam });
    return id;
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
    return { kind: 'imm', val: parseInt64Literal(tok) };
  }

  parseModule() {
    const fns = [];
    while (this.peek() !== null) {
      this.skipSemis();
      if (this.peek() === null) break;
      fns.push(this.parseFn());
    }
    if (fns.length === 0) {
      throw new SyntaxError('Empty StoreWorld Noble-SSA source');
    }
    return fns;
  }

  parseFn() {
    this.locals = [];
    this.callRefs = [];
    this.expect('fn');
    const nameTok = this.next();
    if (!/^[A-Za-z_][A-Za-z0-9_]*$/.test(nameTok.text)) {
      throw new SyntaxError(`Line ${nameTok.line}: invalid function name \`${nameTok.text}\``);
    }
    const fnName = nameTok.text;

    this.expect('(');
    const env = new Map();
    const params = [];
    while (this.peek() !== ')') {
      let pname;
      let pkind;
      let line;
      if (this.peek() === 'buf.u8' || this.peek() === 'buf') {
        pkind = this.next().text;
        const nt = this.next();
        pname = nt.text;
        line = nt.line;
      } else {
        const nt = this.next();
        pname = nt.text;
        line = nt.line;
        this.expect(':');
        const ty = this.next();
        if (ty.text !== 'i64' && ty.text !== 'buf.u8' && ty.text !== 'buf') {
          throw new SyntaxError(`Line ${ty.line}: unsupported parameter type \`${ty.text}\``);
        }
        pkind = ty.text;
      }
      validateSsaVar(pname, line);
      if (env.has(pname)) {
        throw new SyntaxError(`Line ${line}: duplicate parameter \`${pname}\``);
      }
      // Uniform 64-bit slots matching `X86_64StoreWorldSem` / `nssa_store_world_ir.rs`
      const id = this.allocLocal(pname, 'i64', true);
      env.set(pname, id);
      params.push({ id, name: pname, kind: pkind, valType: 'i64' });

      if (this.peek() === ',') {
        this.next();
      } else if (this.peek() !== ')') {
        throw new SyntaxError(`Line ${this.curLine()}: expected \`,\` or \`)\`, got \`${this.peek()}\``);
      }
    }
    this.expect(')');
    this.expect('->');
    const retTy = this.next();
    if (retTy.text !== 'i64') {
      throw new SyntaxError(`Line ${retTy.line}: unsupported return type \`${retTy.text}\``);
    }

    const { stmts, ret } = this.parseBlock(env, true);
    if (!ret) {
      throw new SyntaxError(`Function \`${fnName}\` missing \`ret\` terminator`);
    }

    return {
      name: fnName,
      params,
      locals: this.locals,
      stmts,
      ret,
      callRefs: this.callRefs,
    };
  }

  parseRhs(dstId, env) {
    const rhs = this.peek();
    if (rhs === null) {
      throw new SyntaxError(`Line ${this.curLine()}: unexpected EOF in assignment RHS`);
    }

    if (rhs === 'const') {
      this.next();
      const val = parseInt64Literal(this.next());
      return { kind: 'setConst', dst: dstId, val };
    }

    if (rhs === 'copy') {
      this.next();
      const src = this.parseOperand(env);
      return { kind: 'copy', dst: dstId, src };
    }

    if (LOAD_OPS[rhs]) {
      const opTok = this.next();
      const meta = LOAD_OPS[opTok.text];
      const base = this.parseOperand(env);
      this.expect(',');
      const idx = this.parseOperand(env);
      return { kind: 'load', dst: dstId, base, idx, width: meta.width, be: meta.be };
    }

    if (rhs === 'call_sw' || rhs === 'call') {
      const callKind = this.next().text;
      const targetTok = this.next();
      if (!targetTok.text.startsWith('@')) {
        throw new SyntaxError(`Line ${targetTok.line}: expected \`@callee[#hash]\`, got \`${targetTok.text}\``);
      }
      const rawTarget = targetTok.text.slice(1);
      const hashIdx = rawTarget.indexOf('#');
      const calleeName = hashIdx >= 0 ? rawTarget.slice(0, hashIdx) : rawTarget;
      const calleeHash = hashIdx >= 0 ? rawTarget.slice(hashIdx + 1) : null;
      this.expect('(');
      const args = [];
      while (this.peek() !== ')') {
        args.push(this.parseOperand(env));
        if (this.peek() === ',') {
          this.next();
        } else if (this.peek() !== ')') {
          throw new SyntaxError(`Line ${this.curLine()}: expected \`,\` or \`)\` in call args`);
        }
      }
      this.expect(')');
      this.callRefs.push({ calleeName, calleeHash, arity: args.length, callKind });
      return { kind: 'callSw', dst: dstId, calleeName, calleeHash, args };
    }

    if (SW_BINOPS[rhs]) {
      const opTok = this.next();
      const lhs = this.parseOperand(env);
      this.expect(',');
      const rhsOp = this.parseOperand(env);
      return { kind: 'bin', dst: dstId, op: opTok.text, lhs, rhs: rhsOp };
    }

    if (rhs === 'i64.neg') {
      this.next();
      const arg = this.parseOperand(env);
      return { kind: 'neg', dst: dstId, arg };
    }

    // Bare integer literal (`let mut %ret = -2`) or bare variable copy (`let mut %x = %y`)
    if (isIntLiteralText(rhs)) {
      const val = parseInt64Literal(this.next());
      return { kind: 'setConst', dst: dstId, val };
    }
    if (rhs.startsWith('%')) {
      const src = this.parseOperand(env);
      return { kind: 'copy', dst: dstId, src };
    }

    throw new SyntaxError(`Line ${this.curLine()}: unsupported StoreWorld RHS \`${rhs}\``);
  }

  parseIfStmt(env) {
    this.expect('if');
    const cond = this.parseOperand(env);
    const thenBlk = this.parseBlock(env, false);
    let elseStmts = [];
    if (this.peek() === 'else') {
      this.next();
      if (this.peek() === 'if') {
        elseStmts = [this.parseIfStmt(env)];
      } else {
        elseStmts = this.parseBlock(env, false).stmts;
      }
    }
    return { kind: 'ifNz', cond, thenStmts: thenBlk.stmts, elseStmts };
  }

  parseForStmt(env) {
    this.expect('for');
    const iterTok = this.next();
    validateSsaVar(iterTok.text, iterTok.line);
    const sep = this.next();
    if (sep.text !== 'in' && sep.text !== '=') {
      throw new SyntaxError(`Line ${sep.line}: expected \`in\` or \`=\` in for loop, got \`${sep.text}\``);
    }
    const startTok = this.next();
    if (parseInt64Literal(startTok) !== 0n) {
      throw new SyntaxError(`Line ${startTok.line}: StoreWorld \`for\` loop must start at 0`);
    }
    this.expect('..');
    const bound = this.parseOperand(env);

    const iterId = this.allocLocal(iterTok.text, 'i64', false);
    const boundId = this.allocLocal(`%__bound_${iterId}`, 'i64', false);
    const bodyEnv = new Map(env);
    bodyEnv.set(iterTok.text, iterId);
    const bodyBlk = this.parseBlock(bodyEnv, false);

    return {
      kind: 'forLoop',
      iterId,
      boundId,
      bound,
      body: bodyBlk.stmts,
    };
  }

  parseBlock(parentEnv, allowTopRet) {
    this.expect('{');
    const env = new Map(parentEnv);
    const stmts = [];
    let ret = null;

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

      if (tok === 'ret' || tok === 'return') {
        this.next();
        const val = this.parseOperand(env);
        this.skipSemis();
        if (allowTopRet && this.peek() === '}') {
          this.next();
          ret = val;
          break;
        }
        stmts.push({ kind: 'earlyRet', val });
        continue;
      }

      if (tok === 'let') {
        this.next();
        if (this.peek() === 'mut') this.next();
        const dstTok = this.next();
        validateSsaVar(dstTok.text, dstTok.line);
        this.expect('=');
        const dstId = this.allocLocal(dstTok.text, 'i64', false);
        const stmt = this.parseRhs(dstId, env);
        env.set(dstTok.text, dstId);
        stmts.push(stmt);
        continue;
      }

      if (STORE_OPS[tok]) {
        const opTok = this.next();
        const meta = STORE_OPS[opTok.text];
        const base = this.parseOperand(env);
        this.expect(',');
        const idx = this.parseOperand(env);
        this.expect(',');
        const val = this.parseOperand(env);
        stmts.push({ kind: 'store', base, idx, val, width: meta.width, be: meta.be });
        continue;
      }

      if (tok === 'if') {
        stmts.push(this.parseIfStmt(env));
        continue;
      }

      if (tok === 'for') {
        stmts.push(this.parseForStmt(env));
        continue;
      }

      if (tok.startsWith('%')) {
        const dstTok = this.next();
        validateSsaVar(dstTok.text, dstTok.line);
        this.expect('=');
        let dstId = env.get(dstTok.text);
        const isExisting = dstId !== undefined;
        if (!isExisting) {
          dstId = this.allocLocal(dstTok.text, 'i64', false);
        }
        const stmt = this.parseRhs(dstId, env);
        if (!isExisting) {
          env.set(dstTok.text, dstId);
        }
        stmts.push(stmt);
        continue;
      }

      const bad = this.next();
      throw new SyntaxError(`Line ${bad.line}: unexpected token \`${bad.text}\` in StoreWorld block`);
    }

    return { stmts, ret };
  }
}

export function parseStoreWorldNssa(src) {
  const toks = tokenizeStoreWorldNssa(src);
  if (toks.length === 0) {
    throw new SyntaxError('Empty StoreWorld Noble-SSA source');
  }
  const parser = new StoreWorldParser(toks);
  return parser.parseModule();
}

/* =========================================================================
 * Stage 3: WebAssembly 1.0 Binary Encoder (LEB128 + Unified Multi-Fn Module)
 * ========================================================================= */

const WASM_I32 = 0x7f;
const WASM_I64 = 0x7e;
const WASM_VOID = 0x40;

const OP_BLOCK = 0x02;
const OP_LOOP = 0x03;
const OP_IF = 0x04;
const OP_ELSE = 0x05;
const OP_END = 0x0b;
const OP_BR = 0x0c;
const OP_BR_IF = 0x0d;
const OP_RETURN = 0x0f;
const OP_CALL = 0x10;
const OP_LOCAL_GET = 0x20;
const OP_LOCAL_SET = 0x21;
const OP_I64_LOAD = 0x29;
const OP_I64_LOAD8_U = 0x31;
const OP_I64_LOAD16_U = 0x33;
const OP_I64_LOAD32_U = 0x35;
const OP_I64_STORE = 0x37;
const OP_I64_STORE8 = 0x3c;
const OP_I64_STORE16 = 0x3d;
const OP_I64_STORE32 = 0x3e;
const OP_I64_CONST = 0x42;
const OP_I64_NE = 0x52;
const OP_I64_GE_U = 0x5a;
const OP_I64_ADD = 0x7c;
const OP_I64_SUB = 0x7d;
const OP_I64_OR = 0x84;
const OP_I64_SHL = 0x86;
const OP_I64_SHR_U = 0x88;
const OP_I32_WRAP_I64 = 0xa7;
const OP_I64_EXTEND_I32_U = 0xad;

function pushU32Leb(out, value) {
  let v = value >>> 0;
  do {
    let byte = v & 0x7f;
    v >>>= 7;
    if (v !== 0) byte |= 0x80;
    out.push(byte);
  } while (v !== 0);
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
  const bytes = TEXT_ENCODER.encode(str);
  pushU32Leb(out, bytes.length);
  for (let i = 0; i < bytes.length; i++) out.push(bytes[i]);
}

function encodeSection(sectionId, payload) {
  const sec = [sectionId];
  pushU32Leb(sec, payload.length);
  for (let i = 0; i < payload.length; i++) sec.push(payload[i]);
  return sec;
}

class StoreWorldFuncCodegen {
  constructor(fn, fnIndexByName, fnByName) {
    this.fn = fn;
    this.fnIndexByName = fnIndexByName;
    this.fnByName = fnByName;
    this.code = [];

    // Params occupy local indices 0..params.length-1; non-param locals follow
    this.nonParamLocals = [];
    for (const l of fn.locals) {
      if (!l.isParam) this.nonParamLocals.push(l);
    }

    // Reserve two scratch locals for big-endian load/store helpers (i32 addr, i64 val)
    this.beAddrLocal = fn.locals.length;
    this.nonParamLocals.push({ id: this.beAddrLocal, name: '%__be_addr', valType: 'i32', isParam: false });
    this.beValLocal = fn.locals.length + 1;
    this.nonParamLocals.push({ id: this.beValLocal, name: '%__be_val', valType: 'i64', isParam: false });
  }

  emitI64Const(val) {
    this.code.push(OP_I64_CONST);
    pushS64Leb(this.code, val);
  }

  emitLocalGet(idx) {
    this.code.push(OP_LOCAL_GET);
    pushU32Leb(this.code, idx);
  }

  emitLocalSet(idx) {
    this.code.push(OP_LOCAL_SET);
    pushU32Leb(this.code, idx);
  }

  emitOp(op) {
    if (op.kind === 'imm') {
      this.emitI64Const(op.val);
    } else {
      this.emitLocalGet(op.id);
    }
  }

  emitEffAddrI32(base, idx) {
    // Exact StoreWorld semantics: addr = base.wrapping_add(idx), then wrap to wasm32 linear offset
    if (idx.kind === 'imm' && idx.val === 0n) {
      this.emitOp(base);
      this.code.push(OP_I32_WRAP_I64);
      return;
    }
    this.emitOp(base);
    this.emitOp(idx);
    this.code.push(OP_I64_ADD);
    this.code.push(OP_I32_WRAP_I64);
  }

  emitLoadByteAt(addrLocal, offset) {
    this.emitLocalGet(addrLocal);
    this.code.push(OP_I64_LOAD8_U);
    pushU32Leb(this.code, 0); // align=0
    pushU32Leb(this.code, offset);
  }

  emitStoreByteAt(addrLocal, offset, valLocal, shiftBits) {
    this.emitLocalGet(addrLocal);
    this.emitLocalGet(valLocal);
    if (shiftBits > 0) {
      this.emitI64Const(BigInt(shiftBits));
      this.code.push(OP_I64_SHR_U);
    }
    this.code.push(OP_I64_STORE8);
    pushU32Leb(this.code, 0); // align=0
    pushU32Leb(this.code, offset);
  }

  emitStmts(stmts) {
    for (let i = 0; i < stmts.length; i++) {
      this.emitStmt(stmts[i]);
    }
  }

  emitStmt(s) {
    switch (s.kind) {
      case 'setConst':
        this.emitI64Const(s.val);
        this.emitLocalSet(s.dst);
        return;

      case 'copy':
        this.emitOp(s.src);
        this.emitLocalSet(s.dst);
        return;

      case 'neg':
        this.emitI64Const(0n);
        this.emitOp(s.arg);
        this.code.push(OP_I64_SUB);
        this.emitLocalSet(s.dst);
        return;

      case 'bin': {
        const meta = SW_BINOPS[s.op];
        this.emitOp(s.lhs);
        this.emitOp(s.rhs);
        this.code.push(meta.wasmOp);
        if (meta.isCmp) {
          this.code.push(OP_I64_EXTEND_I32_U);
        }
        this.emitLocalSet(s.dst);
        return;
      }

      case 'load': {
        if (!s.be) {
          this.emitEffAddrI32(s.base, s.idx);
          const opcode =
            s.width === 1
              ? OP_I64_LOAD8_U
              : s.width === 2
                ? OP_I64_LOAD16_U
                : s.width === 4
                  ? OP_I64_LOAD32_U
                  : OP_I64_LOAD;
          this.code.push(opcode);
          pushU32Leb(this.code, 0); // align=0 (unaligned-safe, matches x86-64)
          pushU32Leb(this.code, 0); // offset=0
          this.emitLocalSet(s.dst);
          return;
        }
        // Big-endian load (`u16` / `u32` / `u64`): byte-by-byte MSB-first shift-or
        this.emitEffAddrI32(s.base, s.idx);
        this.emitLocalSet(this.beAddrLocal);
        for (let b = 0; b < s.width; b++) {
          this.emitLoadByteAt(this.beAddrLocal, b);
          const shift = (s.width - 1 - b) * 8;
          if (shift > 0) {
            this.emitI64Const(BigInt(shift));
            this.code.push(OP_I64_SHL);
          }
          if (b > 0) {
            this.code.push(OP_I64_OR);
          }
        }
        this.emitLocalSet(s.dst);
        return;
      }

      case 'store': {
        if (!s.be) {
          this.emitEffAddrI32(s.base, s.idx);
          this.emitOp(s.val);
          const opcode =
            s.width === 1
              ? OP_I64_STORE8
              : s.width === 2
                ? OP_I64_STORE16
                : s.width === 4
                  ? OP_I64_STORE32
                  : OP_I64_STORE;
          this.code.push(opcode);
          pushU32Leb(this.code, 0); // align=0
          pushU32Leb(this.code, 0); // offset=0
          return;
        }
        // Big-endian store (`u16` / `u32` / `u64`): MSB-first byte stores
        this.emitEffAddrI32(s.base, s.idx);
        this.emitLocalSet(this.beAddrLocal);
        this.emitOp(s.val);
        this.emitLocalSet(this.beValLocal);
        for (let b = 0; b < s.width; b++) {
          const shift = (s.width - 1 - b) * 8;
          this.emitStoreByteAt(this.beAddrLocal, b, this.beValLocal, shift);
        }
        return;
      }

      case 'callSw': {
        const targetIdx = this.fnIndexByName.get(s.calleeName);
        if (targetIdx === undefined) {
          throw new Error(
            `Unresolved \`call_sw @${s.calleeName}${s.calleeHash ? '#' + s.calleeHash : ''}\` in \`${this.fn.name}\``,
          );
        }
        const targetFn = this.fnByName.get(s.calleeName);
        if (targetFn.params.length !== s.args.length) {
          throw new Error(
            `Arity mismatch calling \`@${s.calleeName}\`: expected ${targetFn.params.length}, got ${s.args.length}`,
          );
        }
        for (const a of s.args) this.emitOp(a);
        this.code.push(OP_CALL);
        pushU32Leb(this.code, targetIdx);
        this.emitLocalSet(s.dst);
        return;
      }

      case 'ifNz': {
        this.emitOp(s.cond);
        this.emitI64Const(0n);
        this.code.push(OP_I64_NE);
        this.code.push(OP_IF, WASM_VOID);
        this.emitStmts(s.thenStmts);
        if (s.elseStmts.length > 0) {
          this.code.push(OP_ELSE);
          this.emitStmts(s.elseStmts);
        }
        this.code.push(OP_END);
        return;
      }

      case 'forLoop': {
        // Snapshot trip count once, then iterate 0..cnt with unsigned comparison (`i64.ge_u`)
        this.emitOp(s.bound);
        this.emitLocalSet(s.boundId);
        this.emitI64Const(0n);
        this.emitLocalSet(s.iterId);

        this.code.push(OP_BLOCK, WASM_VOID);
        this.code.push(OP_LOOP, WASM_VOID);

        this.emitLocalGet(s.iterId);
        this.emitLocalGet(s.boundId);
        this.code.push(OP_I64_GE_U);
        this.code.push(OP_BR_IF);
        pushU32Leb(this.code, 1);

        this.emitStmts(s.body);

        this.emitLocalGet(s.iterId);
        this.emitI64Const(1n);
        this.code.push(OP_I64_ADD);
        this.emitLocalSet(s.iterId);
        this.code.push(OP_BR);
        pushU32Leb(this.code, 0);

        this.code.push(OP_END);
        this.code.push(OP_END);
        return;
      }

      case 'earlyRet': {
        this.emitOp(s.val);
        this.code.push(OP_RETURN);
        return;
      }

      default:
        throw new Error(`Unhandled StoreWorld IR statement kind \`${s.kind}\``);
    }
  }

  compile() {
    this.emitStmts(this.fn.stmts);
    this.emitOp(this.fn.ret);
    this.code.push(OP_END);

    // Run-length encode non-param local declarations
    const runs = [];
    for (const l of this.nonParamLocals) {
      const vt = l.valType === 'i32' ? WASM_I32 : WASM_I64;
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
    return body;
  }
}

/**
 * Compile a map/array of Pure Noble OS `StoreWorld` `.nssa` sources directly into
 * ONE unified, spec-valid WebAssembly 1.0 (`wasm32`) binary module exporting `memory`
 * plus every compiled function (`os_pure_kernel_step` + all 7 OS subsystems).
 *
 * @param {Record<string, string> | Map<string, string> | string[]} nssaMap
 * @param {{ memoryMinPages?: number }} [opts]
 */
export function compileStoreWorldBundleToWasm(nssaMap, opts = {}) {
  const t0 = performance.now();
  const memoryMinPages = opts.memoryMinPages ?? 2; // 2 pages = 128 KiB (16 KiB world + 1 KiB io + mesh)

  let entries;
  if (Array.isArray(nssaMap)) {
    entries = nssaMap.map((src, idx) => [`mod_${idx}`, src]);
  } else if (nssaMap instanceof Map) {
    entries = Array.from(nssaMap.entries());
  } else if (nssaMap && typeof nssaMap === 'object') {
    entries = Object.entries(nssaMap);
  } else {
    throw new TypeError('compileStoreWorldBundleToWasm expects an Object, Map, or Array of .nssa sources');
  }

  const fns = [];
  const fnIndexByName = new Map();
  const fnByName = new Map();
  const sourceDigests = {};

  for (const [label, src] of entries) {
    sourceDigests[label] = blake3Hex(TEXT_ENCODER.encode(String(src)));
    const parsedFns = parseStoreWorldNssa(src);
    for (const fn of parsedFns) {
      if (fnIndexByName.has(fn.name)) {
        throw new SyntaxError(`Duplicate function definition \`${fn.name}\` in StoreWorld bundle`);
      }
      fnIndexByName.set(fn.name, fns.length);
      fnByName.set(fn.name, fn);
      fns.push(fn);
    }
  }

  if (fns.length === 0) {
    throw new SyntaxError('No functions found in StoreWorld `.nssa` bundle');
  }

  // Section 1: Type section (deduplicated `(param i64...) -> i64`)
  const types = [];
  const typeKeyToIdx = new Map();
  const fnTypeIndices = [];
  for (const fn of fns) {
    const arity = fn.params.length;
    const key = `${arity}->i64`;
    let tidx = typeKeyToIdx.get(key);
    if (tidx === undefined) {
      tidx = types.length;
      typeKeyToIdx.set(key, tidx);
      types.push(arity);
    }
    fnTypeIndices.push(tidx);
  }

  const typePayload = [];
  pushU32Leb(typePayload, types.length);
  for (const arity of types) {
    typePayload.push(0x60);
    pushU32Leb(typePayload, arity);
    for (let i = 0; i < arity; i++) typePayload.push(WASM_I64);
    typePayload.push(1, WASM_I64);
  }

  // Section 3: Function section
  const funcPayload = [];
  pushU32Leb(funcPayload, fnTypeIndices.length);
  for (const tidx of fnTypeIndices) pushU32Leb(funcPayload, tidx);

  // Section 5: Memory section (internal linear memory exported as "memory")
  const memPayload = [];
  pushU32Leb(memPayload, 1);
  memPayload.push(0x00); // limits: min only
  pushU32Leb(memPayload, memoryMinPages);

  // Section 7: Export section (`memory` + every compiled OS function)
  const exportPayload = [];
  pushU32Leb(exportPayload, fns.length + 1);
  pushStr(exportPayload, 'memory');
  exportPayload.push(0x02); // memory export
  pushU32Leb(exportPayload, 0);
  for (let i = 0; i < fns.length; i++) {
    pushStr(exportPayload, fns[i].name);
    exportPayload.push(0x00); // func export
    pushU32Leb(exportPayload, i);
  }

  // Section 10: Code section
  const codePayload = [];
  pushU32Leb(codePayload, fns.length);
  const callGraph = {};
  const fnMeta = [];

  for (let i = 0; i < fns.length; i++) {
    const fn = fns[i];
    const cg = new StoreWorldFuncCodegen(fn, fnIndexByName, fnByName);
    const body = cg.compile();
    pushU32Leb(codePayload, body.length);
    for (let k = 0; k < body.length; k++) codePayload.push(body[k]);
    callGraph[fn.name] = fn.callRefs.map((c) => ({
      callee: c.calleeName,
      calleeFuncIdx: fnIndexByName.get(c.calleeName),
      calleeHash: c.calleeHash,
    }));
    fnMeta.push({
      name: fn.name,
      funcIdx: i,
      arity: fn.params.length,
      localCount: fn.locals.length,
      bodyBytes: body.length,
      callCount: fn.callRefs.length,
    });
  }

  const out = [
    0x00, 0x61, 0x73, 0x6d, // "\0asm"
    0x01, 0x00, 0x00, 0x00, // version 1
    ...encodeSection(1, typePayload),
    ...encodeSection(3, funcPayload),
    ...encodeSection(5, memPayload),
    ...encodeSection(7, exportPayload),
    ...encodeSection(10, codePayload),
  ];

  const wasmBytes = new Uint8Array(out);
  const wasmBlake3 = blake3Hex(wasmBytes);
  const compileMs = Number((performance.now() - t0).toFixed(3));

  return {
    wasmBytes,
    byteLength: wasmBytes.length,
    wasmBlake3,
    exports: ['memory', ...fns.map((f) => f.name)],
    functions: fnMeta,
    callGraph,
    sourceDigests,
    memoryPages: memoryMinPages,
    compileMs,
  };
}

/* =========================================================================
 * Wire Codec Helpers (shared between x86-64 native peer & wasm32 peer)
 * ========================================================================= */

export function packAscii16(str) {
  const bytes = TEXT_ENCODER.encode(String(str));
  const len = Math.min(bytes.length, 16);
  let w0 = 0n;
  let w1 = 0n;
  for (let i = 0; i < len; i++) {
    const b = BigInt(bytes[i]);
    if (i < 8) {
      w0 |= b << BigInt(i * 8);
    } else {
      w1 |= b << BigInt((i - 8) * 8);
    }
  }
  const fnvPri = 0x100000001b3n;
  const hash = BigInt.asUintN(64, (w0 ^ w1 ^ BigInt(len)) * fnvPri);
  return { hash, len: BigInt(len), w0, w1 };
}

export function unpackAscii16(len, w0, w1) {
  const n = Math.min(Number(len), 16);
  const out = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    out[i] = i < 8 ? Number((w0 >> BigInt(i * 8)) & 0xffn) : Number((w1 >> BigInt((i - 8) * 8)) & 0xffn);
  }
  return TEXT_DECODER.decode(out);
}

export function encodeSipMigrationPayload(snap) {
  const buf = new Uint8Array(SIP_MIGRATION_PAYLOAD_BYTES);
  const dv = new DataView(buf.buffer);
  const dstSlot = snap.dstSlot === undefined || snap.dstSlot === null ? 0xffffffffffffffffn : BigInt(snap.dstSlot);
  dv.setBigUint64(0, BigInt.asUintN(64, dstSlot), true);
  dv.setBigUint64(8, BigInt.asUintN(64, BigInt(snap.kernelSlotId)), true);
  dv.setBigUint64(16, BigInt.asUintN(64, BigInt(snap.codeHashLo)), true);
  dv.setBigUint64(24, BigInt.asUintN(64, BigInt(snap.codeHashHi)), true);
  dv.setBigUint64(32, BigInt.asUintN(64, BigInt(snap.requiredCaps)), true);
  dv.setBigUint64(40, BigInt.asUintN(64, BigInt(snap.maxStackBytes)), true);
  dv.setBigUint64(48, BigInt.asUintN(64, BigInt(snap.stepBudget)), true);
  dv.setBigUint64(56, BigInt.asUintN(64, BigInt(snap.worldState0)), true);
  dv.setBigUint64(64, BigInt.asUintN(64, BigInt(snap.worldSteps)), true);
  return buf;
}

export function decodeSipMigrationPayload(bytes) {
  if (bytes.length < SIP_MIGRATION_PAYLOAD_BYTES) {
    throw new Error(`SIP migration payload truncated: ${bytes.length} < ${SIP_MIGRATION_PAYLOAD_BYTES}`);
  }
  const dv = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const rawDst = dv.getBigUint64(0, true);
  return {
    dstSlot: rawDst === 0xffffffffffffffffn ? null : Number(rawDst),
    kernelSlotId: dv.getBigUint64(8, true),
    codeHashLo: dv.getBigUint64(16, true),
    codeHashHi: dv.getBigUint64(24, true),
    requiredCaps: dv.getBigUint64(32, true),
    maxStackBytes: dv.getBigUint64(40, true),
    stepBudget: dv.getBigUint64(48, true),
    worldState0: dv.getBigUint64(56, true),
    worldSteps: dv.getBigUint64(64, true),
  };
}

export function parseNmshHeader(pktBytes) {
  if (pktBytes.length < 24) return null;
  const dv = new DataView(pktBytes.buffer, pktBytes.byteOffset, pktBytes.byteLength);
  const magic = dv.getUint32(0, true);
  const version = dv.getUint8(4);
  const opcode = dv.getUint8(5);
  const capMask = dv.getUint16(6, true);
  const hopCount = dv.getUint16(8, true);
  const reserved = dv.getUint16(10, true);
  const seq = dv.getUint32(12, true);
  const payloadLen = dv.getUint32(16, true);
  const srcNodeId = dv.getUint32(20, true);
  return {
    magic,
    magicAscii: magic === 0x48534d4e ? 'NMSH' : `0x${magic.toString(16)}`,
    version,
    opcode,
    opcodeName: NMSH_OPCODE_NAMES[opcode] || `OP_${opcode}`,
    capMask,
    hopCount,
    reserved,
    seq,
    payloadLen,
    srcNodeId,
  };
}

export function encodeKvGetPayload(keyStr) {
  const k = packAscii16(keyStr);
  const buf = new Uint8Array(32);
  const dv = new DataView(buf.buffer);
  dv.setBigUint64(0, k.hash, true);
  dv.setBigUint64(8, k.len, true);
  dv.setBigUint64(16, k.w0, true);
  dv.setBigUint64(24, k.w1, true);
  return buf;
}

export function encodeKvSetPayload(keyStr, valStr) {
  const k = packAscii16(keyStr);
  const v = packAscii16(valStr);
  const buf = new Uint8Array(56);
  const dv = new DataView(buf.buffer);
  dv.setBigUint64(0, k.hash, true);
  dv.setBigUint64(8, k.len, true);
  dv.setBigUint64(16, k.w0, true);
  dv.setBigUint64(24, k.w1, true);
  dv.setBigUint64(32, v.len, true);
  dv.setBigUint64(40, v.w0, true);
  dv.setBigUint64(48, v.w1, true);
  return buf;
}

/* =========================================================================
 * Stage 4: PureNobleWasmPeer — Live WebAssembly Noble OS Node + Mesh Peer
 * ========================================================================= */

export class PureNobleWasmPeer {
  constructor(compiledBundle, opts = {}) {
    if (!compiledBundle || !(compiledBundle.wasmBytes instanceof Uint8Array)) {
      throw new TypeError('PureNobleWasmPeer requires a compiled bundle from compileStoreWorldBundleToWasm()');
    }
    this.bundle = compiledBundle;
    this.nodeId = opts.nodeId ?? 2;
    this.label = opts.label ?? `wasm32-node-${this.nodeId}`;
    this.module = new WebAssembly.Module(compiledBundle.wasmBytes);
    this.instance = new WebAssembly.Instance(this.module);
    this.exports = this.instance.exports;
    this.memory = this.exports.memory;
    this.u8 = new Uint8Array(this.memory.buffer);
    this.dv = new DataView(this.memory.buffer);
    this.booted = false;
    this.nextSeq = 1;
    this.packetLog = [];
  }

  static fromSources(nssaMap, opts = {}) {
    const bundle = compileStoreWorldBundleToWasm(nssaMap, opts);
    return new PureNobleWasmPeer(bundle, opts);
  }

  reset() {
    this.u8.fill(0, WORLD_OFFSET, MESH_IO_OFFSET + 64);
    this.booted = false;
    this.packetLog = [];
  }

  boot() {
    this.u8.fill(0, WORLD_OFFSET, IO_OFFSET + IO_SIZE);
    const status = this.exports.os_pure_kernel_step(
      BigInt(WORLD_OFFSET),
      BigInt(IO_OFFSET),
      0n,
      0n,
    );
    const txLen = Number(this.dv.getBigUint64(IO_OFFSET, true));
    const rawBytes = this.u8.slice(IO_OFFSET + 8, IO_OFFSET + 8 + txLen);
    const rawOutput = TEXT_DECODER.decode(rawBytes);
    const promptSuffix = '\nnoble> ';
    const banner = rawOutput.endsWith(promptSuffix)
      ? rawOutput.slice(0, -promptSuffix.length)
      : rawOutput;
    this.booted = true;
    return {
      status,
      txLen,
      rawBytes,
      rawOutput,
      banner,
      prompt: 'noble> ',
    };
  }

  execCommand(line) {
    const encoded = TEXT_ENCODER.encode(String(line));
    const rxLen = Math.min(encoded.length, 255);
    this.u8.fill(0, IO_OFFSET, IO_OFFSET + IO_SIZE);
    this.dv.setBigUint64(IO_OFFSET, BigInt(rxLen), true);
    this.u8.set(encoded.subarray(0, rxLen), IO_OFFSET + 8);

    const status = this.exports.os_pure_kernel_step(
      BigInt(WORLD_OFFSET),
      BigInt(IO_OFFSET),
      1n,
      BigInt(rxLen),
    );
    const txLen = Number(this.dv.getBigUint64(IO_OFFSET, true));
    const rawBytes = this.u8.slice(IO_OFFSET + 8, IO_OFFSET + 8 + txLen);
    const rawOutput = TEXT_DECODER.decode(rawBytes);
    const promptSuffix = '\nnoble> ';
    const output = rawOutput.endsWith(promptSuffix)
      ? rawOutput.slice(0, -promptSuffix.length)
      : rawOutput;

    return {
      status,
      shutdown: status === 1n,
      txLen,
      rawBytes,
      rawOutput,
      output,
    };
  }

  /** Execute raw 4-arg `os_pure_kernel_step` (used by bit-exact cross-ISA differential tests). */
  rawStep(op, arg, rxBytes = null) {
    if (rxBytes !== null) {
      this.u8.fill(0, IO_OFFSET, IO_OFFSET + IO_SIZE);
      const n = Math.min(rxBytes.length, 512);
      this.dv.setBigUint64(IO_OFFSET, BigInt(n), true);
      this.u8.set(rxBytes.subarray(0, n), IO_OFFSET + 8);
    }
    const status = this.exports.os_pure_kernel_step(
      BigInt(WORLD_OFFSET),
      BigInt(IO_OFFSET),
      BigInt(op),
      BigInt(arg),
    );
    const txLen = Number(this.dv.getBigUint64(IO_OFFSET, true));
    const txBytes = this.u8.slice(IO_OFFSET + 8, IO_OFFSET + 8 + Math.min(txLen, IO_SIZE - 8));
    return { status, txLen, txBytes };
  }

  snapshotWorld() {
    return this.u8.slice(WORLD_OFFSET, WORLD_OFFSET + WORLD_SIZE);
  }

  snapshotIo() {
    return this.u8.slice(IO_OFFSET, IO_OFFSET + IO_SIZE);
  }

  /* ---- Direct WASM SIP Table Operations (via compiled `os_sip_exec_step`) ---- */

  _writeMeshIo(words) {
    this.u8.fill(0, MESH_IO_OFFSET, MESH_IO_OFFSET + 64);
    for (let i = 0; i < Math.min(words.length, 8); i++) {
      this.dv.setBigUint64(MESH_IO_OFFSET + i * 8, BigInt.asUintN(64, BigInt(words[i])), true);
    }
  }

  _readMeshIo() {
    const out = [];
    for (let i = 0; i < 8; i++) {
      out.push(this.dv.getBigUint64(MESH_IO_OFFSET + i * 8, true));
    }
    return out;
  }

  spawnSip(slot, {
    kernelSlotId = 1n,
    codeHashLo = 0x4e4f424c45534950n,
    codeHashHi = 0n,
    requiredCaps = 0x1fn,
    maxStackBytes = 4096n,
    stepBudget = 1000n,
    initWorld0 = 1n,
  } = {}) {
    this._writeMeshIo([
      BigInt(slot),
      BigInt(kernelSlotId),
      BigInt(codeHashLo),
      BigInt(codeHashHi),
      BigInt(requiredCaps),
      BigInt(maxStackBytes),
      BigInt(stepBudget),
      BigInt(initWorld0),
    ]);
    const rc = this.exports.os_sip_exec_step(
      BigInt(WORLD_OFFSET + SUB_ARENA_OFFSETS.sip_table),
      BigInt(MESH_IO_OFFSET),
      1n,
      0n,
    );
    return { rc: Number(rc), ok: rc === 0n };
  }

  stepSip(slot, newWorld0) {
    this._writeMeshIo([BigInt(slot), BigInt(newWorld0)]);
    const rc = this.exports.os_sip_exec_step(
      BigInt(WORLD_OFFSET + SUB_ARENA_OFFSETS.sip_table),
      BigInt(MESH_IO_OFFSET),
      2n,
      0n,
    );
    const io = this._readMeshIo();
    return { rc: Number(rc), ok: rc === 0n, worldSteps: io[4] };
  }

  hotswapSip(slot, {
    kernelSlotId = 2n,
    codeHashLo = 0x4e4f424c45535750n,
    codeHashHi = 1n,
    requiredCaps = 0x0fn,
    maxStackBytes = 2048n,
    stepBudget = 500n,
  } = {}) {
    this._writeMeshIo([
      BigInt(slot),
      BigInt(kernelSlotId),
      BigInt(codeHashLo),
      BigInt(codeHashHi),
      BigInt(requiredCaps),
      BigInt(maxStackBytes),
      BigInt(stepBudget),
    ]);
    const rc = this.exports.os_sip_exec_step(
      BigInt(WORLD_OFFSET + SUB_ARENA_OFFSETS.sip_table),
      BigInt(MESH_IO_OFFSET),
      3n,
      0n,
    );
    return { rc: Number(rc), ok: rc === 0n };
  }

  transitionSip(slot, targetState) {
    this._writeMeshIo([BigInt(slot), BigInt(targetState)]);
    const rc = this.exports.os_sip_exec_step(
      BigInt(WORLD_OFFSET + SUB_ARENA_OFFSETS.sip_table),
      BigInt(MESH_IO_OFFSET),
      4n,
      0n,
    );
    return { rc: Number(rc), ok: rc === 0n };
  }

  /* ---- Direct WASM NMSH v1 Codec & Mesh Packet Handler ---- */

  encodeMeshPacket({
    opcode,
    capMask = 0,
    hopCount = 0,
    seq = this.nextSeq++,
    srcNodeId = this.nodeId,
    payload = new Uint8Array(0),
  }) {
    const payBytes = payload instanceof Uint8Array ? payload : new Uint8Array(payload);
    this.u8.fill(0, MESH_PKT_OFFSET, MESH_PKT_OFFSET + 256);
    this._writeMeshIo([
      BigInt(opcode),
      BigInt(capMask),
      BigInt(hopCount),
      BigInt(seq),
      BigInt(payBytes.length),
      BigInt(srcNodeId),
    ]);
    const rc = this.exports.os_mesh_proto_exec(
      BigInt(MESH_PKT_OFFSET),
      BigInt(MESH_IO_OFFSET),
      1n, // ENCODE_HEADER
      0n,
    );
    if (rc !== 24n) {
      return { ok: false, rc: Number(rc), packet: null };
    }
    const packet = new Uint8Array(24 + payBytes.length);
    packet.set(this.u8.subarray(MESH_PKT_OFFSET, MESH_PKT_OFFSET + 24), 0);
    packet.set(payBytes, 24);
    return { ok: true, rc: 24, packet, header: parseNmshHeader(packet) };
  }

  decodeAndAuthMeshPacket(pktBytes) {
    const bytes = pktBytes instanceof Uint8Array ? pktBytes : new Uint8Array(pktBytes);
    const hdrLen = Math.min(bytes.length, 256);
    this.u8.fill(0, MESH_PKT_OFFSET, MESH_PKT_OFFSET + 256);
    this.u8.set(bytes.subarray(0, hdrLen), MESH_PKT_OFFSET);
    this._writeMeshIo([]);
    const rc = this.exports.os_mesh_proto_exec(
      BigInt(MESH_PKT_OFFSET),
      BigInt(MESH_IO_OFFSET),
      2n, // DECODE_AND_AUTH
      BigInt(bytes.length),
    );
    if (rc !== 0n) {
      return { ok: false, rc: Number(rc), header: null };
    }
    const io = this._readMeshIo();
    return {
      ok: true,
      rc: 0,
      header: {
        opcode: Number(io[0]),
        opcodeName: NMSH_OPCODE_NAMES[Number(io[0])] || `OP_${Number(io[0])}`,
        capMask: Number(io[1]),
        hopCount: Number(io[2]),
        seq: Number(io[3]),
        payloadLen: Number(io[4]),
        srcNodeId: Number(io[5]),
      },
      payload: bytes.slice(24, 24 + Number(io[4])),
    };
  }

  delegateCap(parentCaps, reqCaps, curHops) {
    this._writeMeshIo([BigInt(parentCaps), BigInt(reqCaps), BigInt(curHops)]);
    const rc = this.exports.os_mesh_proto_exec(
      BigInt(MESH_PKT_OFFSET),
      BigInt(MESH_IO_OFFSET),
      3n, // DELEGATE_CAP
      0n,
    );
    const io = this._readMeshIo();
    return {
      ok: rc === 0n,
      rc: Number(rc),
      childCaps: Number(io[4]),
      nextHops: Number(io[5]),
    };
  }

  /**
   * Freeze & transfer a live SIP on this WASM peer (`RUNNING -> FROZEN -> TRANSFERRED`)
   * and emit a canonical `NMSH v1` `MIGRATE` packet carrying its full POD `World` snapshot.
   */
  migrateOutSip(slot, { dstSlot = null, seq = this.nextSeq++, hopCount = 0, capMask = NMSH_CAPS.MIGRATE } = {}) {
    const state = this.inspectWorld();
    const sip = state.sips.slots[slot];
    if (!sip || !sip.inUse) {
      return { ok: false, rc: -15, error: 'ERR_SIP_NOT_FOUND' };
    }
    const freeze = this.transitionSip(slot, 2);
    if (!freeze.ok) {
      return { ok: false, rc: freeze.rc, error: `FREEZE_FAILED(${freeze.rc})` };
    }
    const xfer = this.transitionSip(slot, 3);
    if (!xfer.ok) {
      return { ok: false, rc: xfer.rc, error: `TRANSFER_FAILED(${xfer.rc})` };
    }

    const sipSnapshot = {
      dstSlot,
      kernelSlotId: sip.kernelSlotId,
      codeHashLo: sip.codeHashLo,
      codeHashHi: sip.codeHashHi,
      requiredCaps: sip.requiredCaps,
      maxStackBytes: sip.maxStackBytes,
      stepBudget: sip.stepBudget,
      worldState0: sip.worldState0,
      worldSteps: sip.worldSteps,
    };
    const payload = encodeSipMigrationPayload(sipSnapshot);
    const enc = this.encodeMeshPacket({
      opcode: NMSH_OPCODES.MIGRATE,
      capMask,
      hopCount,
      seq,
      srcNodeId: this.nodeId,
      payload,
    });
    if (!enc.ok) {
      return { ok: false, rc: enc.rc, error: `ENCODE_FAILED(${enc.rc})` };
    }
    this._recordPacket('TX', enc.header, enc.packet, 'MIGRATE_OUT', 0);
    return {
      ok: true,
      rc: 0,
      packet: enc.packet,
      header: enc.header,
      sipSnapshot,
    };
  }

  /**
   * Receive & handle a live `NMSH v1` 24-byte LE mesh packet directly inside WASM linear memory:
   *  1. Validates framing & capability auth via WASM `os_mesh_proto_exec(DECODE_AND_AUTH)`.
   *  2. Dispatches PING, KV_GET, KV_SET, DELEGATE, and MIGRATE directly to WASM
   *     `os_kv_engine_exec` / `os_sip_exec_step` / `os_mesh_proto_exec`.
   */
  handleMeshPacket(pktBytes) {
    const auth = this.decodeAndAuthMeshPacket(pktBytes);
    if (!auth.ok) {
      const rawHdr = parseNmshHeader(pktBytes instanceof Uint8Array ? pktBytes : new Uint8Array(pktBytes));
      this._recordPacket('RX_DENIED', rawHdr, pktBytes, `AUTH_RC=${auth.rc}`, auth.rc);
      return {
        ok: false,
        rc: auth.rc,
        header: rawHdr,
        replyPacket: null,
      };
    }

    const { header, payload } = auth;
    const replyOpcode = header.opcode | NMSH_OPCODES.REPLY_BIT;

    if (header.opcode === NMSH_OPCODES.PING) {
      const rep = this.encodeMeshPacket({
        opcode: replyOpcode,
        capMask: header.capMask,
        hopCount: Math.min(header.hopCount + 1, 8),
        seq: header.seq,
        srcNodeId: this.nodeId,
        payload,
      });
      this._recordPacket('RX', header, pktBytes, 'PING_OK', 0);
      return { ok: true, rc: 0, header, replyPacket: rep.packet, replyHeader: rep.header };
    }

    if (header.opcode === NMSH_OPCODES.KV_GET) {
      if (payload.length < 32) {
        return { ok: false, rc: -31, header, replyPacket: null };
      }
      const pdv = new DataView(payload.buffer, payload.byteOffset, payload.byteLength);
      this._writeMeshIo([
        pdv.getBigUint64(0, true),
        pdv.getBigUint64(8, true),
        pdv.getBigUint64(16, true),
        pdv.getBigUint64(24, true),
      ]);
      const kvRc = this.exports.os_kv_engine_exec(
        BigInt(WORLD_OFFSET + SUB_ARENA_OFFSETS.kv_table),
        BigInt(MESH_IO_OFFSET),
        1n, // GET
        0n,
      );
      const io = this._readMeshIo();
      const repPayload = new Uint8Array(40);
      const rdv = new DataView(repPayload.buffer);
      rdv.setBigInt64(0, kvRc, true);
      rdv.setBigUint64(8, io[4], true);
      rdv.setBigUint64(16, io[5], true);
      rdv.setBigUint64(24, io[6], true);
      rdv.setBigUint64(32, io[7], true);
      const rep = this.encodeMeshPacket({
        opcode: replyOpcode,
        capMask: header.capMask,
        hopCount: Math.min(header.hopCount + 1, 8),
        seq: header.seq,
        srcNodeId: this.nodeId,
        payload: repPayload,
      });
      const value = kvRc === 0n ? unpackAscii16(io[4], io[5], io[6]) : null;
      this._recordPacket('RX', header, pktBytes, kvRc === 0n ? `KV_GET_HIT(${value})` : 'KV_GET_MISS', Number(kvRc));
      return {
        ok: kvRc === 0n,
        rc: Number(kvRc),
        header,
        value,
        slot: Number(io[7]),
        replyPacket: rep.packet,
        replyHeader: rep.header,
      };
    }

    if (header.opcode === NMSH_OPCODES.KV_SET) {
      if (payload.length < 56) {
        return { ok: false, rc: -31, header, replyPacket: null };
      }
      const pdv = new DataView(payload.buffer, payload.byteOffset, payload.byteLength);
      this._writeMeshIo([
        pdv.getBigUint64(0, true),
        pdv.getBigUint64(8, true),
        pdv.getBigUint64(16, true),
        pdv.getBigUint64(24, true),
        pdv.getBigUint64(32, true),
        pdv.getBigUint64(40, true),
        pdv.getBigUint64(48, true),
      ]);
      const kvRc = this.exports.os_kv_engine_exec(
        BigInt(WORLD_OFFSET + SUB_ARENA_OFFSETS.kv_table),
        BigInt(MESH_IO_OFFSET),
        2n, // SET
        0n,
      );
      const io = this._readMeshIo();
      const repPayload = new Uint8Array(16);
      const rdv = new DataView(repPayload.buffer);
      rdv.setBigInt64(0, kvRc, true);
      rdv.setBigUint64(8, io[7], true);
      const rep = this.encodeMeshPacket({
        opcode: replyOpcode,
        capMask: header.capMask,
        hopCount: Math.min(header.hopCount + 1, 8),
        seq: header.seq,
        srcNodeId: this.nodeId,
        payload: repPayload,
      });
      this._recordPacket('RX', header, pktBytes, kvRc === 0n ? `KV_SET_OK(slot=${io[7]})` : `KV_SET_ERR(${kvRc})`, Number(kvRc));
      return {
        ok: kvRc === 0n,
        rc: Number(kvRc),
        header,
        slot: Number(io[7]),
        replyPacket: rep.packet,
        replyHeader: rep.header,
      };
    }

    if (header.opcode === NMSH_OPCODES.DELEGATE) {
      if (payload.length < 24) {
        return { ok: false, rc: -31, header, replyPacket: null };
      }
      const pdv = new DataView(payload.buffer, payload.byteOffset, payload.byteLength);
      const res = this.delegateCap(
        pdv.getBigUint64(0, true),
        pdv.getBigUint64(8, true),
        pdv.getBigUint64(16, true),
      );
      const repPayload = new Uint8Array(24);
      const rdv = new DataView(repPayload.buffer);
      rdv.setBigInt64(0, BigInt(res.rc), true);
      rdv.setBigUint64(8, BigInt(res.childCaps), true);
      rdv.setBigUint64(16, BigInt(res.nextHops), true);
      const rep = this.encodeMeshPacket({
        opcode: replyOpcode,
        capMask: res.ok ? res.childCaps : 0,
        hopCount: Math.min(header.hopCount + 1, 8),
        seq: header.seq,
        srcNodeId: this.nodeId,
        payload: repPayload,
      });
      this._recordPacket('RX', header, pktBytes, res.ok ? `DELEGATE_OK(caps=0x${res.childCaps.toString(16)})` : `DELEGATE_ERR(${res.rc})`, res.rc);
      return {
        ok: res.ok,
        rc: res.rc,
        header,
        childCaps: res.childCaps,
        nextHops: res.nextHops,
        replyPacket: rep.packet,
        replyHeader: rep.header,
      };
    }

    if (header.opcode === NMSH_OPCODES.MIGRATE) {
      if (payload.length < SIP_MIGRATION_PAYLOAD_BYTES) {
        return { ok: false, rc: -31, header, replyPacket: null };
      }
      const snap = decodeSipMigrationPayload(payload);
      // Pick requested slot or lowest free slot in [0..4)
      let targetSlot = snap.dstSlot;
      if (targetSlot === null) {
        const sips = this.inspectWorld().sips.slots;
        targetSlot = sips.findIndex((s) => !s.inUse);
        if (targetSlot < 0) targetSlot = 4; // force ERR_SIP_NOT_FOUND / pool full fail-closed
      }

      // Admit via verified WASM `os_sip_exec_step(ADMIT_SPAWN)`
      const adm = this.spawnSip(targetSlot, {
        kernelSlotId: snap.kernelSlotId,
        codeHashLo: snap.codeHashLo,
        codeHashHi: snap.codeHashHi,
        requiredCaps: snap.requiredCaps,
        maxStackBytes: snap.maxStackBytes,
        stepBudget: snap.stepBudget,
        initWorld0: snap.worldState0,
      });
      if (!adm.ok) {
        this._recordPacket('RX_DENIED', header, pktBytes, `MIGRATE_ADMIT_ERR(${adm.rc})`, adm.rc);
        return { ok: false, rc: adm.rc, header, admittedSlot: null, replyPacket: null };
      }

      // Replay exact preserved `world_steps` through verified WASM `os_sip_exec_step(CHECK_STEP_AND_CHARGE)`
      // so the admitted SIP slot reaches exact `(world_state0, world_steps)` without bypassing the kernel!
      const priorSteps = Number(snap.worldSteps);
      for (let i = 0; i < priorSteps; i++) {
        const st = this.stepSip(targetSlot, snap.worldState0);
        if (!st.ok) {
          this._recordPacket('RX_DENIED', header, pktBytes, `MIGRATE_STEP_CHARGE_ERR(${st.rc})`, st.rc);
          return { ok: false, rc: st.rc, header, admittedSlot: targetSlot, replyPacket: null };
        }
      }

      const repPayload = new Uint8Array(32);
      const rdv = new DataView(repPayload.buffer);
      rdv.setBigInt64(0, 0n, true);
      rdv.setBigUint64(8, BigInt(targetSlot), true);
      rdv.setBigUint64(16, snap.worldState0, true);
      rdv.setBigUint64(24, snap.worldSteps, true);
      const rep = this.encodeMeshPacket({
        opcode: replyOpcode,
        capMask: header.capMask,
        hopCount: Math.min(header.hopCount + 1, 8),
        seq: header.seq,
        srcNodeId: this.nodeId,
        payload: repPayload,
      });
      this._recordPacket(
        'RX',
        header,
        pktBytes,
        `MIGRATE_ADMIT(slot=${targetSlot},w0=${snap.worldState0},steps=${snap.worldSteps})`,
        0,
      );
      return {
        ok: true,
        rc: 0,
        header,
        admittedSlot: targetSlot,
        sipSnapshot: snap,
        replyPacket: rep.packet,
        replyHeader: rep.header,
      };
    }

    return { ok: false, rc: -35, header, replyPacket: null };
  }

  _recordPacket(dir, header, pktBytes, summary, rc) {
    const hex = bytesToHex((pktBytes instanceof Uint8Array ? pktBytes : new Uint8Array(pktBytes)).subarray(0, 24));
    this.packetLog.push({
      dir,
      summary,
      rc,
      header,
      headerHex: hex,
      totalBytes: pktBytes.length,
    });
    if (this.packetLog.length > 64) this.packetLog.shift();
  }

  /** Parse the live 16 KiB `os_world` linear memory into structured state for inspection & UI. */
  inspectWorld() {
    const u64 = (off) => this.dv.getBigUint64(WORLD_OFFSET + off, true);
    const i64 = (off) => this.dv.getBigInt64(WORLD_OFFSET + off, true);

    // Globals
    const gBase = SUB_ARENA_OFFSETS.os_globals;
    const globals = {
      booted: u64(gBase) !== 0n,
      cmdCount: u64(gBase + 8),
      lastStatus: i64(gBase + 16),
    };

    // Capability arena
    const capBase = SUB_ARENA_OFFSETS.cap_arena;
    const capSlots = [];
    for (let i = 0; i < 32; i++) {
      const sOff = capBase + 64 + i * 32;
      const inUse = u64(sOff) !== 0n;
      if (inUse) {
        capSlots.push({
          slot: i,
          schemeId: Number(u64(sOff + 8)),
          rights: Number(u64(sOff + 16)),
          epoch: u64(sOff + 24),
        });
      }
    }
    const caps = {
      nextEpoch: u64(capBase),
      activeCount: Number(u64(capBase + 8)),
      slots: capSlots,
    };

    // Linear ring
    const rBase = SUB_ARENA_OFFSETS.linear_ring;
    const ring = {
      head: Number(u64(rBase)),
      tail: Number(u64(rBase + 8)),
      countReady: Number(u64(rBase + 16)),
      totalPublished: Number(u64(rBase + 24)),
      totalConsumed: Number(u64(rBase + 32)),
    };

    // CAFS
    const fBase = SUB_ARENA_OFFSETS.cafs_fs;
    const cafs = {
      magic: u64(fBase),
      version: Number(u64(fBase + 8)),
      totalSectors: Number(u64(fBase + 16)),
      nextFreeSector: Number(u64(fBase + 32)),
      entryCount: Number(u64(fBase + 40)),
      seqNo: Number(u64(fBase + 48)),
    };

    // KV store
    const kBase = SUB_ARENA_OFFSETS.kv_table;
    const kvEntries = [];
    for (let i = 0; i < 32; i++) {
      const sOff = kBase + 64 + i * 64;
      const st = Number(u64(sOff));
      if (st === 1) {
        const keyLen = u64(sOff + 16);
        const valLen = u64(sOff + 24);
        kvEntries.push({
          slot: i,
          key: unpackAscii16(keyLen, u64(sOff + 32), u64(sOff + 40)),
          value: unpackAscii16(valLen, u64(sOff + 48), u64(sOff + 56)),
        });
      }
    }
    const kv = {
      count: Number(u64(kBase)),
      totalGets: Number(u64(kBase + 8)),
      totalSets: Number(u64(kBase + 16)),
      totalDels: Number(u64(kBase + 24)),
      entries: kvEntries,
    };

    // SIP table
    const sBase = SUB_ARENA_OFFSETS.sip_table;
    const sipSlots = [];
    for (let s = 0; s < 4; s++) {
      const off = sBase + 64 + s * 128;
      const inUse = u64(off) !== 0n;
      const runState = Number(u64(off + 8));
      sipSlots.push({
        slot: s,
        inUse,
        runState,
        runStateName: SIP_RUN_STATES[runState] || `STATE_${runState}`,
        kernelSlotId: u64(off + 16),
        codeHashLo: u64(off + 24),
        codeHashHi: u64(off + 32),
        requiredCaps: u64(off + 40),
        maxStackBytes: u64(off + 48),
        stepBudget: u64(off + 56),
        worldState0: u64(off + 64),
        worldSteps: u64(off + 72),
      });
    }
    const sips = {
      verifiedSlotCount: Number(u64(sBase)),
      activeDynamicSips: Number(u64(sBase + 8)),
      totalHotswaps: Number(u64(sBase + 16)),
      totalMigrationsOut: Number(u64(sBase + 24)),
      slots: sipSlots,
    };

    return { globals, caps, ring, cafs, kv, sips };
  }
}
