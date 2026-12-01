#!/usr/bin/env bun
/**
 * GPU-HW-47A: Live x86_64 Silicon Memory & Loop Differential Fuzzer vs Lean 4.35
 * `X86_64MemSem.execX86MemAbi` (+ `NobleMemSem.evalMemProgram` Oracle).
 *
 * Compiles a live C + inline-asm x86_64 execution harness via pinned Clang 21.1.8 that:
 * - Maps raw x86_64 `.text` bytes using strict W^X (`mmap(RW)` -> copy -> `mprotect(RX)`).
 * - Allocates guarded caller buffers (`in_buf`, `out_buf`, `aux_buf`), EACH flanked by
 *   64 deterministic non-zero guard bytes BEFORE and AFTER the buffer to enforce live
 *   hardware caller-memory frame preservation!
 * - Initializes ALL 15 non-RSP GPRs (`RDI, RSI, RDX, RCX, RAX, R8..R11, RBX, RBP,
 *   R12..R15`) + initial `RFLAGS` (`CF, ZF, SF, OF`), executes the raw bytes natively on
 *   this live AMD Ryzen AI MAX+ 395 CPU, and captures exact post-execution `RAX`,
 *   callee-saved `RBX, RBP, R12..R15`, `RFLAGS`, writable output buffer bytes, AND
 *   hardware guard-byte integrity!
 *
 * Cross-checks:
 * 1. >= 10,000 live-silicon vs Lean 4.35 `#eval` (`X86_64MemSem.execX86MemAbi`) checks
 *    across EVERY modeled memory & loop instruction class AND real compiled LLVM 21 `-O3`
 *    + `llc -O2` Noble kernels from `noble-gpu-lower` (including Noble's REAL 316-byte
 *    `lex_resp_wire` from `milestone-35.mjs`, `resp_classify_step`, `fnv1a_u8`,
 *    `scan_i64_buf`, `cbc_xor_u8`, `direct_buf_ops`) — asserting 0 mismatches & 0 guard
 *    violations!
 * 2. Real RESP wire protocol differential checks (`$bulk\r\n`, `+OK\r\n`, `:42\r\n`,
 *    `-ERR\r\n`, mixed CRLF/LF/CR) verified across 3-way agreement:
 *    Live AMD x86_64 Silicon == `X86_64MemSem.execX86MemAbi` == `NobleMemSem.evalMemProgram`!
 * 3. `llvm-objdump -d` decode offset & instruction byte-length cross-check on EVERY
 *    unique snippet — asserting 0 mismatches!
 * 4. Fail-closed negative checks in Lean `#eval` (OOB reads, caller-memory writes outside
 *    writable frame, writes into read-only buffers, poison-flag reads, unbalanced stack,
 *    unmodeled opcodes) — asserting 100% rejected (`none`)!
 *
 * Writes `verification/gpu-lower/receipts/hw47a-mem-silicon-fuzz-receipt.json`.
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const OPT_BIN = path.join(LLVM21_BIN, 'opt');
const LLC_BIN = path.join(LLVM21_BIN, 'llc');
const OBJDUMP_BIN = path.join(LLVM21_BIN, 'llvm-objdump');
const LEAN_BIN =
  process.env.NOBLE_LEAN_BIN ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';
const GPU_LOWER_BIN =
  process.env.NOBLE_GPU_LOWER_BIN ||
  '/home/brittonr/.cargo-target/release/noble-gpu-lower';

const PROOF_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'hw47a-mem-silicon-fuzz-receipt.json'
);

const MASK64 = 0xffffffffffffffffn;
const GUARD_LEN = 64;
const MAX_BUF_LEN = 64;
const AUX_LEN = 8;

function runCmd(bin, args, opts = {}) {
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 128 * 1024 * 1024,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
  };
}

function sha256File(p) {
  return crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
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

// Deterministic SplitMix64 PRNG for 100% reproducible fuzzing
class SplitMix64 {
  constructor(seed) {
    this.state = BigInt(seed) & MASK64;
  }
  next() {
    this.state = (this.state + 0x9e3779b97f4a7c15n) & MASK64;
    let z = this.state;
    z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & MASK64;
    z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & MASK64;
    return (z ^ (z >> 31n)) & MASK64;
  }
  nextByte() {
    return Number(this.next() & 0xffn);
  }
  pick(arr) {
    return arr[Number(this.next() % BigInt(arr.length))];
  }
}

function bytesToHex(bytes) {
  return Array.from(bytes, (b) => (b & 0xff).toString(16).padStart(2, '0')).join('');
}

function parseObjdumpDisasm(stdout) {
  const funcs = new Map();
  let curName = null;
  let curStartAddr = 0;
  let curBytes = [];
  let curInstrs = [];

  const flush = () => {
    if (curName !== null) {
      funcs.set(curName, {
        bytes: curBytes,
        hex: bytesToHex(curBytes),
        instrs: curInstrs,
      });
    }
  };

  for (const line of stdout.split('\n')) {
    const symMatch = line.match(/^([0-9a-fA-F]+)\s+<([^>]+)>:\s*$/);
    if (symMatch) {
      flush();
      curStartAddr = parseInt(symMatch[1], 16);
      curName = symMatch[2];
      curBytes = [];
      curInstrs = [];
      continue;
    }
    if (curName === null) continue;
    const insMatch = line.match(/^\s*([0-9a-fA-F]+):\s+((?:[0-9a-fA-F]{2}\s)+)\s*(.*)$/);
    if (insMatch) {
      const addr = parseInt(insMatch[1], 16);
      const byteStrs = insMatch[2].trim().split(/\s+/);
      const bs = byteStrs.map((h) => parseInt(h, 16));
      const asmText = insMatch[3].trim();
      curInstrs.push({
        offset: addr - curStartAddr,
        len: bs.length,
        asm: asmText,
      });
      for (const b of bs) curBytes.push(b);
    }
  }
  flush();
  return funcs;
}

/**
 * Compile a real `noble-ssa` module via `noble-gpu-lower` -> LLVM 21 `opt -O3` -> `llc -O2` -> `llvm-objdump -d`.
 */
function compileNobleKernel(tmpDir, name, nssaSource, entryName) {
  const req = JSON.stringify({
    mode: 'lower-nssa-module',
    nssa_source: nssaSource,
    entry_name: entryName,
  });
  const lowerRes = runCmd(GPU_LOWER_BIN, [], { input: req });
  if (lowerRes.status !== 0) {
    throw new Error(`noble-gpu-lower failed on ${name}:\n${lowerRes.stderr}\n${lowerRes.stdout}`);
  }
  const parsed = JSON.parse(lowerRes.stdout);
  if (!parsed.llvm_x86_64_ir) {
    throw new Error(`noble-gpu-lower returned no llvm_x86_64_ir for ${name}: ${lowerRes.stdout}`);
  }
  const llPath = path.join(tmpDir, `${name}.ll`);
  const optPath = path.join(tmpDir, `${name}.opt.ll`);
  const objPath = path.join(tmpDir, `${name}.o`);
  fs.writeFileSync(llPath, parsed.llvm_x86_64_ir);
  const optRes = runCmd(OPT_BIN, ['-passes=default<O3>', '-S', llPath, '-o', optPath]);
  if (optRes.status !== 0) {
    throw new Error(`opt -O3 failed on ${name}:\n${optRes.stderr}`);
  }
  const llcRes = runCmd(LLC_BIN, ['-O2', '-relocation-model=pic', '-filetype=obj', optPath, '-o', objPath]);
  if (llcRes.status !== 0) {
    throw new Error(`llc -O2 failed on ${name}:\n${llcRes.stderr}`);
  }
  const dumpRes = runCmd(OBJDUMP_BIN, ['-d', objPath]);
  assert.equal(dumpRes.status, 0, `llvm-objdump failed on ${name}: ${dumpRes.stderr}`);
  const disMap = parseObjdumpDisasm(dumpRes.stdout);
  const dis = disMap.get(entryName);
  assert.ok(dis && dis.bytes.length > 0, `Missing disassembled symbol ${entryName} in ${name}.o`);
  return dis;
}

/**
 * Real Noble kernels (exact `lex_resp_wire` from `verification/gpu-lower/milestone-35.mjs` +
 * real byte/word buffer & loop kernels).
 */
const REAL_NOBLE_KERNELS = [
  {
    id: 'llvm_o3_lex_resp_wire',
    entryName: 'lex_resp_wire',
    cls: 'llvm_o3_noble_resp_lexer',
    mode: 'resp_lexer',
    inLenMax: 32,
    outLen: 32,
    auxLen: 0,
    fuel: 1200,
    nobleSpec: 'lexRespWire',
    source: `
enum WireTok {
  Bulk(i64),
  Simple(i64),
  Integer(i64),
  Err(i64),
}

struct LexStats {
  bulk: i64,
  simple: i64,
  ints: i64,
  errs: i64,
}

struct LexState {
  stats: LexStats,
  checksum: i64,
  at_start: i64,
  prev_cr: i64,
  in_bulk_body: i64,
}

fn classify_wire_byte(%b: i64) -> WireTok {
  %is_bulk = i64.eq %b, 36
  %t0 = if %is_bulk {
    %v = enum.new WireTok::Bulk(%b)
    yield %v
  } else {
    %is_simple = i64.eq %b, 43
    %t1 = if %is_simple {
      %v = enum.new WireTok::Simple(%b)
      yield %v
    } else {
      %is_int = i64.eq %b, 58
      %t2 = if %is_int {
        %v = enum.new WireTok::Integer(%b)
        yield %v
      } else {
        %v = enum.new WireTok::Err(%b)
        yield %v
      }
      yield %t2
    }
    yield %t1
  }
  ret %t0
}

fn mix_byte(%h: i64, %b: i64) -> i64 {
  %x = i64.xor %h, %b
  %m = i64.mul %x, 1099511628211
  ret %m
}

fn lex_resp_wire(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %in_s = slice.view.u8 %input, 0, %n
  %out_s = slice.view %out_stats, 0, 4
  %len = slice.len.u8 %in_s
  %s0 = struct.new LexStats { bulk: 0, simple: 0, ints: 0, errs: 0 }
  %st0 = struct.new LexState {
    stats: %s0,
    checksum: 1469598103934665603,
    at_start: 1,
    prev_cr: 0,
    in_bulk_body: 0,
  }
  %final = iterate %len (%i, %st = %st0) {
    %b = slice.load.u8 %in_s, %i
    %cur_stats = struct.get %st, stats
    %cur_h = struct.get %st, checksum
    %at_start = struct.get %st, at_start
    %prev_cr = struct.get %st, prev_cr
    %in_bulk = struct.get %st, in_bulk_body

    %h1 = call mix_byte(%cur_h, %b)
    %is_cr = i64.eq %b, 13
    %is_lf = i64.eq %b, 10
    %next_at_start = i64.and %prev_cr, %is_lf

    %next_st = if %at_start {
      %res_st = if %in_bulk {
        %ns = struct.new LexState {
          stats: %cur_stats,
          checksum: %h1,
          at_start: %next_at_start,
          prev_cr: %is_cr,
          in_bulk_body: 0,
        }
        yield %ns
      } else {
        %tok = call classify_wire_byte(%b)
        %bulk = struct.get %cur_stats, bulk
        %simple = struct.get %cur_stats, simple
        %ints = struct.get %cur_stats, ints
        %errs = struct.get %cur_stats, errs
        %ms = match %tok {
          WireTok::Bulk(%v) => {
            %nb = i64.add %bulk, 1
            %h2 = i64.xor %h1, %v
            %s_new = struct.new LexStats { bulk: %nb, simple: %simple, ints: %ints, errs: %errs }
            %st_new = struct.new LexState {
              stats: %s_new,
              checksum: %h2,
              at_start: %next_at_start,
              prev_cr: %is_cr,
              in_bulk_body: 1,
            }
            yield %st_new
          }
          WireTok::Simple(%v) => {
            %np = i64.add %simple, 1
            %h2 = i64.add %h1, %v
            %s_new = struct.new LexStats { bulk: %bulk, simple: %np, ints: %ints, errs: %errs }
            %st_new = struct.new LexState {
              stats: %s_new,
              checksum: %h2,
              at_start: %next_at_start,
              prev_cr: %is_cr,
              in_bulk_body: 0,
            }
            yield %st_new
          }
          WireTok::Integer(%v) => {
            %ni = i64.add %ints, 1
            %h2 = i64.xor %h1, %v
            %s_new = struct.new LexStats { bulk: %bulk, simple: %simple, ints: %ni, errs: %errs }
            %st_new = struct.new LexState {
              stats: %s_new,
              checksum: %h2,
              at_start: %next_at_start,
              prev_cr: %is_cr,
              in_bulk_body: 0,
            }
            yield %st_new
          }
          WireTok::Err(%v) => {
            %ne = i64.add %errs, 1
            %h2 = i64.sub %h1, %v
            %s_new = struct.new LexStats { bulk: %bulk, simple: %simple, ints: %ints, errs: %ne }
            %st_new = struct.new LexState {
              stats: %s_new,
              checksum: %h2,
              at_start: %next_at_start,
              prev_cr: %is_cr,
              in_bulk_body: 0,
            }
            yield %st_new
          }
        }
        yield %ms
      }
      yield %res_st
    } else {
      %ns = struct.new LexState {
        stats: %cur_stats,
        checksum: %h1,
        at_start: %next_at_start,
        prev_cr: %is_cr,
        in_bulk_body: %in_bulk,
      }
      yield %ns
    }
    yield %next_st
  }

  %fstats = struct.get %final, stats
  %fb = struct.get %fstats, bulk
  %fs = struct.get %fstats, simple
  %fi = struct.get %fstats, ints
  %fe = struct.get %fstats, errs
  %fsum = struct.get %final, checksum

  slice.store %out_s, 0, %fb
  slice.store %out_s, 1, %fs
  slice.store %out_s, 2, %fi
  slice.store %out_s, 3, %fe
  ret %fsum
}
`,
  },
  {
    id: 'llvm_o3_resp_classify_step',
    entryName: 'resp_classify_step',
    cls: 'llvm_o3_noble_mem_kernels',
    mode: 'resp_step',
    inLenMax: 16,
    outLen: 32,
    auxLen: 0,
    fuel: 128,
    nobleSpec: 'respClassifyStep',
    source: `
fn resp_classify_step(buf.u8 %input, buf %out_stats, %idx: i64, %h: i64) -> i64 {
  %in_s = slice.view.u8 %input, 0, 16
  %out_s = slice.view %out_stats, 0, 4
  %b = slice.load.u8 %in_s, %idx
  %is_dollar = i64.eq %b, 36
  %is_plus = i64.eq %b, 43
  %is_colon = i64.eq %b, 58
  %any1 = i64.or %is_dollar, %is_plus
  %any2 = i64.or %any1, %is_colon
  %is_other = i64.xor %any2, 1
  %c0 = slice.load %out_s, 0
  %c1 = slice.load %out_s, 1
  %c2 = slice.load %out_s, 2
  %c3 = slice.load %out_s, 3
  %n0 = i64.add %c0, %is_dollar
  %n1 = i64.add %c1, %is_plus
  %n2 = i64.add %c2, %is_colon
  %n3 = i64.add %c3, %is_other
  slice.store %out_s, 0, %n0
  slice.store %out_s, 1, %n1
  slice.store %out_s, 2, %n2
  slice.store %out_s, 3, %n3
  %x = i64.xor %h, %b
  %m = i64.mul %x, 1099511628211
  ret %m
}
`,
  },
  {
    id: 'llvm_o3_fnv1a_u8',
    entryName: 'fnv1a_u8',
    cls: 'llvm_o3_noble_mem_kernels',
    mode: 'fnv_loop',
    inLenMax: 24,
    outLen: 0,
    auxLen: 0,
    fuel: 400,
    nobleSpec: 'fnv1aU8',
    source: `
fn fnv1a_u8(buf.u8 %input, %n: i64) -> i64 {
  %in_s = slice.view.u8 %input, 0, %n
  %h_fin = iterate %n (%i, %h = 1469598103934665603) {
    %b = slice.load.u8 %in_s, %i
    %x = i64.xor %h, %b
    %m = i64.mul %x, 1099511628211
    yield %m
  }
  ret %h_fin
}
`,
  },
  {
    id: 'llvm_o3_scan_i64_buf',
    entryName: 'scan_i64_buf',
    cls: 'llvm_o3_noble_mem_kernels',
    mode: 'scan_i64',
    inLenMax: 64,
    outLen: 64,
    auxLen: 0,
    fuel: 256,
    nobleSpec: 'scanI64Buf',
    source: `
fn scan_i64_buf(buf %src, buf %dst, %n: i64) -> i64 {
  %s_in = slice.view %src, 0, %n
  %s_out = slice.view %dst, 0, %n
  %acc_fin = iterate %n (%i, %acc = 0) {
    %v = slice.load %s_in, %i
    %next = i64.add %acc, %v
    slice.store %s_out, %i, %next
    yield %next
  }
  ret %acc_fin
}
`,
  },
  {
    id: 'llvm_o3_cbc_xor_u8',
    entryName: 'cbc_xor_u8',
    cls: 'llvm_o3_noble_mem_kernels',
    mode: 'cbc_u8',
    inLenMax: 24,
    outLen: 24,
    auxLen: 0,
    fuel: 400,
    nobleSpec: 'cbcXorU8',
    source: `
fn cbc_xor_u8(buf.u8 %src, buf.u8 %dst, %n: i64, %seed: i64) -> i64 {
  %s_in = slice.view.u8 %src, 0, %n
  %s_out = slice.view.u8 %dst, 0, %n
  %prev_fin = iterate %n (%i, %prev = %seed) {
    %b = slice.load.u8 %s_in, %i
    %x = i64.xor %prev, %b
    slice.store.u8 %s_out, %i, %x
    %y = i64.and %x, 255
    yield %y
  }
  ret %prev_fin
}
`,
  },
  {
    id: 'llvm_o3_direct_buf_ops',
    entryName: 'direct_buf_ops',
    cls: 'llvm_o3_noble_mem_kernels',
    mode: 'direct_3buf',
    inLenMax: 16,
    outLen: 16,
    auxLen: 8,
    fuel: 64,
    nobleSpec: 'directBufOps',
    source: `
fn direct_buf_ops(buf.u8 %src, buf.u8 %dst, buf %state, %idx: i64) -> i64 {
  %b = buf.load.u8 %src, %idx
  %x = i64.xor %b, 90
  buf.store.u8 %dst, %idx, %x
  %s = buf.load %state, 0
  %ns = i64.add %s, %b
  buf.store %state, 0, %ns
  ret %ns
}
`,
  },
];

/**
 * Synthetic assembly snippets covering EVERY new memory, byte-compare, stack-spill,
 * multi-byte-NOP, and counted-loop encoding in `X86_64MemSem.lean`.
 * Convention:
 * - `%rdi` = readable `in_buf` (`inLen` bytes, default 32)
 * - `%rsi` = writable `out_buf` (`outLen` bytes, default 32)
 * - `%rdx`, `%rcx` = bounded index/length or arbitrary 64-bit scalar depending on `mode`.
 */
function buildSyntheticMemorySpecs() {
  const specs = [];
  const add = (id, cls, asm, opts = {}) =>
    specs.push({
      id,
      cls,
      asm,
      inLen: opts.inLen ?? 32,
      outLen: opts.outLen ?? 32,
      auxLen: opts.auxLen ?? 0,
      mode: opts.mode ?? 'synth_mem',
      fuel: opts.fuel ?? 128,
      expectPoison: opts.expectPoison ?? [],
      rawBytes: opts.rawBytes ?? null,
    });

  // 1. Byte, Word, Dword, Qword Loads (MOVZX / MOVSX / MOVSXD / MOV8 / MOV16 / MOV32 / MOV64 + SIB + disp8/disp32)
  add('load_movzbl_base', 'mem_loads_sib_disp', 'movq %r8, %rax; movzbl (%rdi), %eax; retq');
  add('load_movzbl_disp8', 'mem_loads_sib_disp', 'movzbl 7(%rdi), %eax; retq');
  add('load_movzbl_sib_idx', 'mem_loads_sib_disp', 'andl $15, %edx; movzbl (%rdi,%rdx,1), %eax; retq');
  add('load_movzbl_neg_disp', 'mem_loads_sib_disp', 'leaq 16(%rdi), %r10; movzbl -5(%r10), %eax; retq');
  add('load_movzwl_base', 'mem_loads_sib_disp', 'movq %r8, %rax; movzwl 2(%rdi), %eax; retq');
  add('load_movzwl_sib2', 'mem_loads_sib_disp', 'andl $7, %edx; movzwl (%rdi,%rdx,2), %eax; retq');
  add('load_movsbl_32', 'mem_loads_sib_disp', 'movq %r8, %rax; movsbl 3(%rdi), %eax; retq');
  add('load_movsbq_64', 'mem_loads_sib_disp', 'movsbq 5(%rdi), %rax; retq');
  add('load_movswl_32', 'mem_loads_sib_disp', 'movq %r8, %rax; movswl 4(%rdi), %eax; retq');
  add('load_movswq_64', 'mem_loads_sib_disp', 'movswq 6(%rdi), %rax; retq');
  add('load_movslq_64', 'mem_loads_sib_disp', 'movslq 8(%rdi), %rax; retq');
  add('load_mov8_al', 'mem_loads_sib_disp', 'movq %r9, %rax; movb 9(%rdi), %al; retq');
  add('load_mov8_ah', 'mem_loads_sib_disp', 'movq %r9, %rax; movb 10(%rdi), %ah; retq');
  add('load_mov16_ax', 'mem_loads_sib_disp', 'movq %r9, %rax; movw 12(%rdi), %ax; retq');
  add('load_mov32_eax', 'mem_loads_sib_disp', 'movq %r9, %rax; movl 16(%rdi), %eax; retq');
  add('load_mov64_rax', 'mem_loads_sib_disp', 'movq 24(%rdi), %rax; retq');
  add('load_mov64_sib8', 'mem_loads_sib_disp', 'andl $3, %edx; movq (%rdi,%rdx,8), %rax; retq');
  add('load_mov64_disp32', 'mem_loads_sib_disp', 'leaq -256(%rdi), %r10; movq 264(%r10), %rax; retq');
  add('load_mov64_r12_r13', 'mem_loads_sib_disp',
    'pushq %r12; pushq %r13; movq %rdi, %r13; movq %rdx, %r12; andl $3, %r12d; movq 0(%r13,%r12,8), %rax; popq %r13; popq %r12; retq');

  // 2. Byte, Word, Dword, Qword Stores + Immediate Stores (C6/C7) + SETCC to memory
  add('store_movb_reg', 'mem_stores_imm_setcc', 'movzbl (%rdi), %eax; movb %al, 3(%rsi); retq');
  add('store_movb_sib', 'mem_stores_imm_setcc', 'andl $15, %edx; movzbl (%rdi,%rdx), %eax; movb %al, (%rsi,%rdx); retq');
  add('store_movw_reg', 'mem_stores_imm_setcc', 'movzwl 4(%rdi), %eax; movw %ax, 6(%rsi); retq');
  add('store_movl_reg', 'mem_stores_imm_setcc', 'movl 8(%rdi), %eax; movl %eax, 12(%rsi); retq');
  add('store_movq_reg', 'mem_stores_imm_setcc', 'movq 16(%rdi), %rax; movq %rax, 16(%rsi); retq');
  add('store_movq_sib8', 'mem_stores_imm_setcc', 'andl $3, %edx; movq (%rdi,%rdx,8), %rax; movq %rax, (%rsi,%rdx,8); retq');
  add('store_imm8_c6', 'mem_stores_imm_setcc', 'movb $0x5a, 0(%rsi); movb $0xa5, 31(%rsi); movzbl 0(%rsi), %eax; retq');
  add('store_imm16_66c7', 'mem_stores_imm_setcc', 'movw $0xbeef, 2(%rsi); movzwl 2(%rsi), %eax; retq');
  add('store_imm32_c7', 'mem_stores_imm_setcc', 'movl $0xdeadbeef, 8(%rsi); movl 8(%rsi), %eax; retq');
  add('store_imm64_sext_c7', 'mem_stores_imm_setcc', 'movq $-12345, 16(%rsi); movq 16(%rsi), %rax; retq');
  add('store_setcc_mem_e', 'mem_stores_imm_setcc', 'movzbl (%rdi), %eax; cmpq $36, %rax; sete 5(%rsi); setne 6(%rsi); retq');
  add('store_setcc_mem_l_b', 'mem_stores_imm_setcc', 'movq (%rdi), %rax; cmpq 8(%rdi), %rax; setl 0(%rsi); setb 1(%rsi); setg 2(%rsi); seta 3(%rsi); retq');

  // 3. Memory-Operand ALU (64/32/8 × RM/MR/MI) + CMP/TEST mem + INC/DEC/NEG/NOT mem + IMUL/CMOV mem
  for (const [nm, m64, m32, m8] of [
    ['add', 'addq', 'addl', 'addb'],
    ['sub', 'subq', 'subl', 'subb'],
    ['xor', 'xorq', 'xorl', 'xorb'],
    ['and', 'andq', 'andl', 'andb'],
    ['or',  'orq',  'orl',  'orb'],
    ['cmp', 'cmpq', 'cmpl', 'cmpb'],
  ]) {
    add(`alu64_rm_${nm}`, 'mem_alu_rm_mr_mi', `movq %rdx, %rax; ${m64} 8(%rdi), %rax; retq`);
    add(`alu32_rm_${nm}`, 'mem_alu_rm_mr_mi', `movq %rdx, %rax; ${m32} 4(%rdi), %eax; retq`);
    add(`alu8_rm_${nm}`,  'mem_alu_rm_mr_mi', `movq %rdx, %rax; ${m8} 3(%rdi), %al; retq`);
    add(`alu64_mr_${nm}`, 'mem_alu_rm_mr_mi', `movq (%rdi), %rax; ${m64} %rax, 8(%rsi); retq`);
    add(`alu32_mr_${nm}`, 'mem_alu_rm_mr_mi', `movl (%rdi), %eax; ${m32} %eax, 4(%rsi); retq`);
    add(`alu8_mr_${nm}`,  'mem_alu_rm_mr_mi', `movzbl (%rdi), %eax; ${m8} %al, 2(%rsi); retq`);
    add(`alu64_mi8_${nm}`, 'mem_alu_rm_mr_mi', `${m64} $-19, 16(%rsi); movq 16(%rsi), %rax; retq`);
    add(`alu64_mi32_${nm}`, 'mem_alu_rm_mr_mi', `${m64} $0x12345, 8(%rsi); movq 8(%rsi), %rax; retq`);
    add(`alu32_mi8_${nm}`, 'mem_alu_rm_mr_mi', `${m32} $42, 4(%rsi); movl 4(%rsi), %eax; retq`);
    add(`alu8_mi_${nm}`,  'mem_alu_rm_mr_mi', `${m8} $0x3a, 1(%rsi); movzbl 1(%rsi), %eax; retq`);
  }
  add('test64_mr', 'mem_test_unary_imul_cmov', 'movq (%rdi), %rax; testq %rax, 8(%rdi); setne %al; movzbl %al, %eax; retq');
  add('test32_mr', 'mem_test_unary_imul_cmov', 'movl (%rdi), %eax; testl %eax, 4(%rdi); sete %al; movzbl %al, %eax; retq');
  add('test8_mr',  'mem_test_unary_imul_cmov', 'movzbl (%rdi), %eax; testb %al, 1(%rdi); setne %al; movzbl %al, %eax; retq');
  add('test64_mi', 'mem_test_unary_imul_cmov', 'testq $0x12345, 8(%rdi); setne %al; movzbl %al, %eax; retq');
  add('test32_mi', 'mem_test_unary_imul_cmov', 'testl $0x55aa, 4(%rdi); sete %al; movzbl %al, %eax; retq');
  add('test8_mi',  'mem_test_unary_imul_cmov', 'testb $0x80, 0(%rdi); sets %al; movzbl %al, %eax; retq');
  add('inc64_mem', 'mem_test_unary_imul_cmov', 'incq 8(%rsi); movq 8(%rsi), %rax; retq');
  add('dec64_mem', 'mem_test_unary_imul_cmov', 'decq 8(%rsi); movq 8(%rsi), %rax; retq');
  add('inc32_mem', 'mem_test_unary_imul_cmov', 'incl 4(%rsi); movl 4(%rsi), %eax; retq');
  add('dec32_mem', 'mem_test_unary_imul_cmov', 'decl 4(%rsi); movl 4(%rsi), %eax; retq');
  add('inc8_mem',  'mem_test_unary_imul_cmov', 'incb 1(%rsi); movzbl 1(%rsi), %eax; retq');
  add('dec8_mem',  'mem_test_unary_imul_cmov', 'decb 1(%rsi); movzbl 1(%rsi), %eax; retq');
  add('neg64_mem', 'mem_test_unary_imul_cmov', 'negq 16(%rsi); movq 16(%rsi), %rax; retq');
  add('neg32_mem', 'mem_test_unary_imul_cmov', 'negl 12(%rsi); movl 12(%rsi), %eax; retq');
  add('neg8_mem',  'mem_test_unary_imul_cmov', 'negb 3(%rsi); movzbl 3(%rsi), %eax; retq');
  add('not64_mem', 'mem_test_unary_imul_cmov', 'notq 16(%rsi); movq 16(%rsi), %rax; retq');
  add('not32_mem', 'mem_test_unary_imul_cmov', 'notl 12(%rsi); movl 12(%rsi), %eax; retq');
  add('not8_mem',  'mem_test_unary_imul_cmov', 'notb 3(%rsi); movzbl 3(%rsi), %eax; retq');
  add('imul2_64_mem', 'mem_test_unary_imul_cmov', 'movq %rdx, %rax; imulq 8(%rdi), %rax; retq', {
    expectPoison: ['zf', 'sf'],
  });
  add('imul2_32_mem', 'mem_test_unary_imul_cmov', 'movq %rdx, %rax; imull 4(%rdi), %eax; retq', {
    expectPoison: ['zf', 'sf'],
  });
  add('imul3_64_mem_imm8', 'mem_test_unary_imul_cmov', 'imulq $-13, 8(%rdi), %rax; retq', {
    expectPoison: ['zf', 'sf'],
  });
  add('imul3_64_mem_imm32', 'mem_test_unary_imul_cmov', 'imulq $0x10003, 16(%rdi), %rax; retq', {
    expectPoison: ['zf', 'sf'],
  });
  add('cmov64_mem_e_g', 'mem_test_unary_imul_cmov',
    'movq (%rdi), %rax; cmpq 8(%rdi), %rax; cmovlq 16(%rdi), %rax; cmovbq 24(%rdi), %rax; retq');
  add('cmov32_mem_ne', 'mem_test_unary_imul_cmov',
    'movq %r8, %rax; movl (%rdi), %eax; cmpl 4(%rdi), %eax; cmovnel 8(%rdi), %eax; retq');

  // 4. Local Stack Frame Spills, Callee-Saved Push/Pop & Multi-Byte NOPs (incl. 10-byte CS-prefixed NOP)
  add('stack_frame_spills_qword_byte', 'stack_frame_and_nops',
    'subq $48, %rsp; movq (%rdi), %rax; movq %rax, 0(%rsp); movq 8(%rdi), %r10; xorq %r10, 0(%rsp); ' +
    'movb 16(%rdi), %r11b; movb %r11b, 32(%rsp); movzbl 32(%rsp), %r10d; addq 0(%rsp), %r10; ' +
    'movq %r10, 0(%rsi); movq %r10, %rax; addq $48, %rsp; retq');
  add('stack_push_pop_all_callee_saved', 'stack_frame_and_nops',
    'pushq %rbp; pushq %r15; pushq %r14; pushq %r13; pushq %r12; pushq %rbx; ' +
    'movq (%rdi), %rbx; movq 8(%rdi), %rbp; movq 16(%rdi), %r12; movq 24(%rdi), %r13; ' +
    'leaq (%rbx,%rbp,1), %r14; xorq %r12, %r14; addq %r13, %r14; movq %r14, 0(%rsi); movq %r14, %rax; ' +
    'popq %rbx; popq %r12; popq %r13; popq %r14; popq %r15; popq %rbp; retq');
  // 10-byte CS-prefixed NOP (`66 2E 0F 1F 84 00 00 00 00 00`) + 6-byte `66 0F 1F 44 00 00` + `endbr64`
  add('nops_endbr64_cs10_66', 'stack_frame_and_nops', '', {
    rawBytes: [
      0xf3, 0x0f, 0x1e, 0xfa,                               // endbr64
      0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, // nopw %cs:(%rax,%rax)
      0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,                   // nopw (%rax,%rax)
      0x48, 0x8b, 0x07,                                     // movq (%rdi), %rax
      0x48, 0x89, 0x06,                                     // movq %rax, (%rsi)
      0xc3,                                                 // retq
    ],
  });

  // 5. Counted Loops & Unsigned/Signed Jcc Encodings (jb/jae/jbe/ja + jl/jge/jle/jg + backward rel8/rel32)
  add('loop_byte_sum_rel8', 'counted_loops_and_jcc',
    'xorl %eax, %eax; andl $31, %edx; testq %rdx, %rdx; jle 2f; xorl %ecx, %ecx; ' +
    '1: movzbl (%rdi,%rcx), %r10d; addq %r10, %rax; movb %r10b, (%rsi,%rcx); incq %rcx; cmpq %rdx, %rcx; jb 1b; ' +
    '2: retq', { fuel: 400 });
  add('loop_byte_count_crlf_rel8', 'counted_loops_and_jcc',
    'xorl %eax, %eax; andl $31, %edx; testq %rdx, %rdx; jbe 3f; xorl %ecx, %ecx; ' +
    '1: cmpb $10, (%rdi,%rcx); je 2f; cmpb $13, (%rdi,%rcx); jne 4f; ' +
    '2: incq %rax; 4: incq %rcx; cmpq %rdx, %rcx; jb 1b; ' +
    '3: movq %rax, 0(%rsi); retq', { fuel: 400 });
  add('loop_word_xor_downcount', 'counted_loops_and_jcc',
    'movq $0x12345678, %rax; movl $4, %ecx; xorl %r10d, %r10d; ' +
    '1: xorq (%rdi,%r10,8), %rax; movq %rax, (%rsi,%r10,8); incq %r10; decq %rcx; jne 1b; retq', { fuel: 200 });
  add('jcc_unsigned_jb_jae_jbe_ja', 'counted_loops_and_jcc',
    'xorl %eax, %eax; movzbl 0(%rdi), %r10d; movzbl 1(%rdi), %r11d; ' +
    'cmpq %r11, %r10; jb 1f; orq $1, %rax; 1: cmpq %r11, %r10; jae 2f; orq $2, %rax; ' +
    '2: cmpq %r11, %r10; jbe 3f; orq $4, %rax; 3: cmpq %r11, %r10; ja 4f; orq $8, %rax; ' +
    '4: movq %rax, 0(%rsi); retq');
  add('jcc_signed_jl_jge_jle_jg', 'counted_loops_and_jcc',
    'xorl %eax, %eax; movsbq 0(%rdi), %r10; movsbq 1(%rdi), %r11; ' +
    'cmpq %r11, %r10; jl 1f; orq $1, %rax; 1: cmpq %r11, %r10; jge 2f; orq $2, %rax; ' +
    '2: cmpq %r11, %r10; jle 3f; orq $4, %rax; 3: cmpq %r11, %r10; jg 4f; orq $8, %rax; ' +
    '4: movq %rax, 0(%rsi); retq');

  return specs;
}

/**
 * Live AMD x86_64 C + inline-asm execution harness with strict W^X and hardware guard bytes
 * flanking EVERY caller buffer (`in_buf`, `out_buf`, `aux_buf`).
 */
const SILICON_MEM_HARNESS_C = String.raw`
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#define GUARD_LEN 64
#define MAX_BUF   64
#define AUX_LEN    8
#define CODE_SZ 65536

typedef struct __attribute__((packed)) {
    uint64_t rdi;        // 0
    uint64_t rsi;        // 8
    uint64_t rdx;        // 16
    uint64_t rcx;        // 24
    uint64_t rax0;       // 32
    uint64_t r8_0;       // 40
    uint64_t r9_0;       // 48
    uint64_t r10_0;      // 56
    uint64_t r11_0;      // 64
    uint64_t rbx0;       // 72
    uint64_t rbp0;       // 80
    uint64_t r12_0;      // 88
    uint64_t r13_0;      // 96
    uint64_t r14_0;      // 104
    uint64_t r15_0;      // 112
    uint64_t init_flags; // 120
    uint64_t out_rax;    // 128
    uint64_t out_rbx;    // 136
    uint64_t out_rbp;    // 144
    uint64_t out_r12;    // 152
    uint64_t out_r13;    // 160
    uint64_t out_r14;    // 168
    uint64_t out_r15;    // 176
    uint64_t out_rflags; // 184
} CpuRunCtx;

extern void exec_x86_trampoline(void *code, CpuRunCtx *ctx);

__asm__(
    ".text\n"
    ".globl exec_x86_trampoline\n"
    ".type exec_x86_trampoline, @function\n"
    "exec_x86_trampoline:\n"
    "    pushq %rbx\n"
    "    pushq %rbp\n"
    "    pushq %r12\n"
    "    pushq %r13\n"
    "    pushq %r14\n"
    "    pushq %r15\n"
    "    pushq %rsi\n"
    "    pushq %rdi\n"
    "    pushfq\n"
    "    popq %rax\n"
    "    andq $~0x8c1, %rax\n"
    "    movq 120(%rsi), %rdx\n"
    "    andq $0x8c1, %rdx\n"
    "    orq %rdx, %rax\n"
    "    pushq %rax\n"
    "    movq 0(%rsi), %rdi\n"
    "    movq 16(%rsi), %rdx\n"
    "    movq 24(%rsi), %rcx\n"
    "    movq 32(%rsi), %rax\n"
    "    movq 40(%rsi), %r8\n"
    "    movq 48(%rsi), %r9\n"
    "    movq 56(%rsi), %r10\n"
    "    movq 64(%rsi), %r11\n"
    "    movq 72(%rsi), %rbx\n"
    "    movq 80(%rsi), %rbp\n"
    "    movq 88(%rsi), %r12\n"
    "    movq 96(%rsi), %r13\n"
    "    movq 104(%rsi), %r14\n"
    "    movq 112(%rsi), %r15\n"
    "    movq 8(%rsi), %rsi\n"
    "    popfq\n"
    "    callq *(%rsp)\n"
    "    pushfq\n"
    "    movq 16(%rsp), %rdi\n"
    "    movq %rax, 128(%rdi)\n"
    "    movq %rbx, 136(%rdi)\n"
    "    movq %rbp, 144(%rdi)\n"
    "    movq %r12, 152(%rdi)\n"
    "    movq %r13, 160(%rdi)\n"
    "    movq %r14, 168(%rdi)\n"
    "    movq %r15, 176(%rdi)\n"
    "    popq %rax\n"
    "    movq %rax, 184(%rdi)\n"
    "    addq $16, %rsp\n"
    "    popq %r15\n"
    "    popq %r14\n"
    "    popq %r13\n"
    "    popq %r12\n"
    "    popq %rbp\n"
    "    popq %rbx\n"
    "    retq\n"
    ".size exec_x86_trampoline, .-exec_x86_trampoline\n"
);

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static size_t parse_hex(const char *s, uint8_t *out, size_t max_len) {
    if (strcmp(s, "-") == 0) return 0;
    size_t n = 0;
    while (s[0] && s[1] && n < max_len) {
        int hi = hex_val(s[0]);
        int lo = hex_val(s[1]);
        if (hi < 0 || lo < 0) break;
        out[n++] = (uint8_t)((hi << 4) | lo);
        s += 2;
    }
    return n;
}

static void write_hex(FILE *f, const uint8_t *buf, size_t len) {
    if (len == 0) {
        fputc('-', f);
        return;
    }
    static const char H[] = "0123456789abcdef";
    for (size_t i = 0; i < len; i++) {
        fputc(H[buf[i] >> 4], f);
        fputc(H[buf[i] & 0xf], f);
    }
}

static uint8_t guard_byte(size_t idx, uint8_t salt) {
    return (uint8_t)(((idx * 37u + salt * 13u + 0xA5u) & 0xFFu) | 1u);
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: %s <cases.tsv> <out.tsv>\n", argv[0]);
        return 2;
    }
    FILE *fin = fopen(argv[1], "r");
    FILE *fout = fopen(argv[2], "w");
    if (!fin || !fout) {
        perror("fopen");
        return 1;
    }

    // Strict W^X code buffer: starts RW, flips to RX before execution!
    void *code_buf = mmap(NULL, CODE_SZ, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    // 3 separate page-aligned guarded arenas so in/out/aux are physically & virtually disjoint!
    uint8_t *in_arena  = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *out_arena = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *aux_arena = mmap(NULL, 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code_buf == MAP_FAILED || in_arena == MAP_FAILED ||
        out_arena == MAP_FAILED || aux_arena == MAP_FAILED) {
        perror("mmap");
        return 1;
    }

    uint8_t *in_buf  = in_arena  + GUARD_LEN;
    uint8_t *out_buf = out_arena + GUARD_LEN;
    uint8_t *aux_buf = aux_arena + GUARD_LEN;

    // Emit arena base pointers on header line so Lean uses the EXACT live virtual addresses!
    fprintf(fout, "ADDRS\t%016llx\t%016llx\t%016llx\n",
            (unsigned long long)(uintptr_t)in_buf,
            (unsigned long long)(uintptr_t)out_buf,
            (unsigned long long)(uintptr_t)aux_buf);

    char line[8192];
    char hex_code[2048];
    char prev_hex[2048] = {0};
    char hex_in[256], hex_out[256], hex_aux[64];
    int code_is_rx = 0;

    while (fgets(line, sizeof(line), fin)) {
        uint64_t cid;
        unsigned int ptr_mask, in_len, out_len, aux_len, fuel;
        CpuRunCtx ctx;
        memset(&ctx, 0, sizeof(ctx));

        int parsed = sscanf(
            line,
            "%llu\t%2047s\t%u\t%u\t%u\t%u\t%u\t%255s\t%255s\t%63s\t"
            "%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx\t%llx",
            (unsigned long long *)&cid,
            hex_code,
            &ptr_mask, &in_len, &out_len, &aux_len, &fuel,
            hex_in, hex_out, hex_aux,
            (unsigned long long *)&ctx.rdi,
            (unsigned long long *)&ctx.rsi,
            (unsigned long long *)&ctx.rdx,
            (unsigned long long *)&ctx.rcx,
            (unsigned long long *)&ctx.rax0,
            (unsigned long long *)&ctx.r8_0,
            (unsigned long long *)&ctx.r9_0,
            (unsigned long long *)&ctx.r10_0,
            (unsigned long long *)&ctx.r11_0,
            (unsigned long long *)&ctx.rbx0,
            (unsigned long long *)&ctx.rbp0,
            (unsigned long long *)&ctx.r12_0,
            (unsigned long long *)&ctx.r13_0,
            (unsigned long long *)&ctx.r14_0,
            (unsigned long long *)&ctx.r15_0,
            (unsigned long long *)&ctx.init_flags
        );
        if (parsed != 26) {
            fprintf(stderr, "parse error (%d) on line: %s\n", parsed, line);
            return 3;
        }
        (void)fuel;
        if (in_len > MAX_BUF || out_len > MAX_BUF || aux_len > AUX_LEN) {
            fprintf(stderr, "buffer length overflow on case %llu\n", (unsigned long long)cid);
            return 4;
        }

        // Strict W^X code update when snippet changes
        if (strcmp(hex_code, prev_hex) != 0) {
            if (code_is_rx) {
                if (mprotect(code_buf, CODE_SZ, PROT_READ | PROT_WRITE) != 0) {
                    perror("mprotect RW");
                    return 5;
                }
                code_is_rx = 0;
            }
            uint8_t *dst = (uint8_t *)code_buf;
            size_t len = parse_hex(hex_code, dst, 4096);
            if (len == 0) {
                fprintf(stderr, "empty hex bytes on case %llu\n", (unsigned long long)cid);
                return 6;
            }
            dst[len] = 0xCC; // INT3 guard byte
            if (mprotect(code_buf, CODE_SZ, PROT_READ | PROT_EXEC) != 0) {
                perror("mprotect RX");
                return 7;
            }
            code_is_rx = 1;
            strcpy(prev_hex, hex_code);
        }

        // Fill deterministic non-zero guard bytes before & after EVERY buffer!
        uint8_t salt = (uint8_t)(cid & 0xFFu);
        for (size_t i = 0; i < GUARD_LEN; i++) {
            in_arena[i]                     = guard_byte(i, salt ^ 0x11);
            in_buf[in_len + i]              = guard_byte(i, salt ^ 0x22);
            out_arena[i]                    = guard_byte(i, salt ^ 0x33);
            out_buf[out_len + i]            = guard_byte(i, salt ^ 0x44);
            aux_arena[i]                    = guard_byte(i, salt ^ 0x55);
            aux_buf[aux_len + i]            = guard_byte(i, salt ^ 0x66);
        }

        uint8_t orig_in[MAX_BUF];
        memset(orig_in, 0, sizeof(orig_in));
        parse_hex(hex_in, in_buf, in_len);
        memcpy(orig_in, in_buf, in_len);
        parse_hex(hex_out, out_buf, out_len);
        parse_hex(hex_aux, aux_buf, aux_len);

        // Bind live buffer pointers according to ptr_mask:
        // bit 0 -> RDI = in_buf; bit 1 -> RSI = out_buf; bit 2 -> RDX = aux_buf
        if (ptr_mask & 1u) ctx.rdi = (uint64_t)(uintptr_t)in_buf;
        if (ptr_mask & 2u) ctx.rsi = (uint64_t)(uintptr_t)out_buf;
        if (ptr_mask & 4u) ctx.rdx = (uint64_t)(uintptr_t)aux_buf;

        exec_x86_trampoline(code_buf, &ctx);

        // Verify ALL guard bytes + read-only in_buf are 100% untouched on live hardware!
        int guard_ok = 1;
        for (size_t i = 0; i < GUARD_LEN; i++) {
            if (in_arena[i]          != guard_byte(i, salt ^ 0x11)) guard_ok = 0;
            if (in_buf[in_len + i]   != guard_byte(i, salt ^ 0x22)) guard_ok = 0;
            if (out_arena[i]         != guard_byte(i, salt ^ 0x33)) guard_ok = 0;
            if (out_buf[out_len + i] != guard_byte(i, salt ^ 0x44)) guard_ok = 0;
            if (aux_arena[i]         != guard_byte(i, salt ^ 0x55)) guard_ok = 0;
            if (aux_buf[aux_len + i] != guard_byte(i, salt ^ 0x66)) guard_ok = 0;
        }
        // Read-only input buffer must NEVER be modified!
        for (size_t i = 0; i < in_len; i++) {
            if (in_buf[i] != orig_in[i]) guard_ok = 0;
        }

        int zf = (ctx.out_rflags >> 6) & 1;
        int sf = (ctx.out_rflags >> 7) & 1;
        int of = (ctx.out_rflags >> 11) & 1;
        int cf = (ctx.out_rflags >> 0) & 1;

        fprintf(
            fout,
            "%llu\t%016llx\t%016llx\t%016llx\t%016llx\t%016llx\t%016llx\t%016llx\t%d\t%d\t%d\t%d\t%d\t",
            (unsigned long long)cid,
            (unsigned long long)ctx.out_rax,
            (unsigned long long)ctx.out_rbx,
            (unsigned long long)ctx.out_rbp,
            (unsigned long long)ctx.out_r12,
            (unsigned long long)ctx.out_r13,
            (unsigned long long)ctx.out_r14,
            (unsigned long long)ctx.out_r15,
            zf, sf, of, cf, guard_ok
        );
        write_hex(fout, out_buf, out_len);
        fputc('\t', fout);
        write_hex(fout, aux_buf, aux_len);
        fputc('\n', fout);
    }

    fclose(fin);
    fclose(fout);
    munmap(code_buf, CODE_SZ);
    munmap(in_arena, 4096);
    munmap(out_arena, 4096);
    munmap(aux_arena, 4096);
    return 0;
}
`;

/**
 * Generates the Lean 4.35 `#eval` differential oracle script against
 * `X86_64MemSem.execX86MemAbi` AND `NobleMemSem.evalMemProgram`.
 */
function buildLeanMemOracleScript({
  snippetsFile,
  casesFile,
  inBaseHex,
  outBaseHex,
  auxBaseHex,
  decodeOutFile,
  evalOutFile,
  nobleOutFile,
  negOutFile,
}) {
  return `import NobleMemSem
import X86_64MemSem

open NobleMemSem X86_64MemSem

def hexNibble (c : Char) : Nat :=
  if '0' <= c && c <= '9' then c.toNat - '0'.toNat
  else if 'a' <= c && c <= 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' <= c && c <= 'F' then c.toNat - 'A'.toNat + 10
  else 0

def parseHexBytes (s : String) : List UInt8 :=
  if s == "-" then []
  else
    let rec go : List Char → List UInt8
      | a :: b :: rest => (hexNibble a * 16 + hexNibble b).toUInt8 :: go rest
      | _ => []
    go s.toList

def parseHexArr (s : String) : Array UInt8 :=
  (parseHexBytes s).toArray

def parseHexU64 (s : String) : BitVec 64 :=
  let rec go (acc : Nat) : List Char → Nat
    | [] => acc
    | c :: rest => go (acc * 16 + hexNibble c) rest
  BitVec.ofNat 64 (go 0 s.toList)

def padHex16 (v : BitVec 64) : String :=
  let digits := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  let n := v.toNat
  let rec go (k : Nat) (x : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (x / 16) (digits[x % 16]! :: acc)
  String.ofList (go 16 n [])

def bytesToHexStr (bs : List UInt8) : String :=
  if bs.isEmpty then "-"
  else
    let digits := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
    let rec go : List UInt8 → List Char
      | [] => []
      | b :: rest =>
          let n := b.toNat
          digits[n / 16]! :: digits[n % 16]! :: go rest
    String.ofList (go bs)

def readMemSlice (m : Mem) (base : BitVec 64) (len : Nat) : List UInt8 :=
  let rec go (i : Nat) (acc : List UInt8) : List UInt8 :=
    match i with
    | 0 => acc
    | k + 1 => go k (m (base + BitVec.ofNat 64 k) :: acc)
  go len []

def fmtOptBool : Option Bool → String
  | some true  => "1"
  | some false => "0"
  | none       => "P"

def testBit (x : Nat) (bit : Nat) : Bool :=
  (x / (2 ^ bit)) % 2 == 1

def guardByteAt (idx : Nat) (salt : Nat) : UInt8 :=
  (((idx * 37 + salt * 13 + 0xA5) % 256) ||| 1).toUInt8

/-- Fast O(1)-backed initial Mem closure matching the C harness's 3 guarded arenas! -/
def mkInitialMem (inBase outBase auxBase : BitVec 64)
    (inArr outArr auxArr : Array UInt8) (salt : Nat) : Mem :=
  let inLen := inArr.size
  let outLen := outArr.size
  let auxLen := auxArr.size
  fun addr =>
    let dIn := (addr - inBase).toNat
    if dIn < inLen then inArr[dIn]!
    else
      let dOut := (addr - outBase).toNat
      if dOut < outLen then outArr[dOut]!
      else
        let dAux := (addr - auxBase).toNat
        if dAux < auxLen then auxArr[dAux]!
        else
          -- Guard byte sentinel outside the 3 active buffers
          guardByteAt (addr.toNat % 64) salt

def checkGuardsLean (m0 m1 : Mem) (inBase outBase auxBase : BitVec 64)
    (inLen outLen auxLen : Nat) : Bool :=
  let checkSpan (base : BitVec 64) (len : Nat) : Bool :=
    -- Check 8 bytes immediately before and 8 bytes immediately after each buffer
    let rec goSpan (i : Nat) : Bool :=
      match i with
      | 0 => true
      | k + 1 =>
          let preAddr := base - BitVec.ofNat 64 (k + 1)
          let postAddr := base + BitVec.ofNat 64 (len + k)
          if m1 preAddr == m0 preAddr && m1 postAddr == m0 postAddr then goSpan k else false
    goSpan 8
  let checkReadOnly (base : BitVec 64) (len : Nat) : Bool :=
    let rec goRo (i : Nat) : Bool :=
      match i with
      | 0 => true
      | k + 1 =>
          let a := base + BitVec.ofNat 64 k
          if m1 a == m0 a then goRo k else false
    goRo len
  checkSpan inBase inLen && checkSpan outBase outLen && checkSpan auxBase auxLen &&
    checkReadOnly inBase inLen

def runOracle : IO Unit := do
  let inBase  := parseHexU64 ${JSON.stringify(inBaseHex)}
  let outBase := parseHexU64 ${JSON.stringify(outBaseHex)}
  let auxBase := parseHexU64 ${JSON.stringify(auxBaseHex)}

  -- 1. Decode every unique snippet and emit "id\\tOK|FAIL\\toff:len,..."
  let snipRaw ← IO.FS.readFile ${JSON.stringify(snippetsFile)}
  let mut decLines : Array String := #[]
  for line in snipRaw.splitOn "\\n" do
    let l := line.trimAscii.toString
    if l.isEmpty then continue
    let parts := l.splitOn "\\t"
    if parts.length < 2 then continue
    let sid := parts[0]!
    let hex := parts[1]!
    let bs := parseHexBytes hex
    match decodeProgram bs with
    | none => decLines := decLines.push s!"{sid}\\tFAIL\\t"
    | some prog =>
        let spans := prog.map (fun di => s!"{di.offset}:{di.nextPc - di.offset}")
        decLines := decLines.push s!"{sid}\\tOK\\t{String.intercalate "," spans}"
  IO.FS.writeFile ${JSON.stringify(decodeOutFile)} (String.intercalate "\\n" decLines.toList ++ "\\n")

  -- 2. Execute X86_64MemSem.execX86MemAbi on EVERY live-silicon case (+ NobleMemSem oracle!)
  let casesRaw ← IO.FS.readFile ${JSON.stringify(casesFile)}
  let mut outLines : Array String := #[]
  let mut nobleLines : Array String := #[]
  let mut cachedHex : String := ""
  let mut cachedProg : Option (List DecodedMemInstr) := none
  for line in casesRaw.splitOn "\\n" do
    let l := line.trimAscii.toString
    if l.isEmpty then continue
    let parts := l.splitOn "\\t"
    if parts.length < 27 then continue
    let cid := parts[0]!
    let cidNat := cid.toNat!
    let hex := parts[1]!
    if hex != cachedHex then
      cachedHex := hex
      cachedProg := decodeProgram (parseHexBytes hex)
    let ptrMask := parts[2]!.toNat!
    let inLen   := parts[3]!.toNat!
    let outLen  := parts[4]!.toNat!
    let auxLen  := parts[5]!.toNat!
    let fuel    := parts[6]!.toNat!
    let inArr   := parseHexArr parts[7]!
    let outArr  := parseHexArr parts[8]!
    let auxArr  := parseHexArr parts[9]!
    let rdiVal  := if (ptrMask &&& 1) != 0 then inBase  else parseHexU64 parts[10]!
    let rsiVal  := if (ptrMask &&& 2) != 0 then outBase else parseHexU64 parts[11]!
    let rdxVal  := if (ptrMask &&& 4) != 0 then auxBase else parseHexU64 parts[12]!
    let rcxVal  := parseHexU64 parts[13]!
    let flNat   := (parseHexU64 parts[25]!).toNat
    let nobleKind := parts[26]!

    let mem0 := mkInitialMem inBase outBase auxBase inArr outArr auxArr (cidNat % 256)
    let readable : List MemRange :=
      if inLen > 0 then [(inBase, BitVec.ofNat 64 inLen)] else []
    let writable : List MemRange :=
      (if outLen > 0 then [(outBase, BitVec.ofNat 64 outLen)] else []) ++
      (if auxLen > 0 then [(auxBase, BitVec.ofNat 64 auxLen)] else [])

    let init : MemAbiInitState := {
      rdi      := rdiVal
      rsi      := rsiVal
      rdx      := rdxVal
      rcx      := rcxVal
      rax0     := parseHexU64 parts[14]!
      r8_0     := parseHexU64 parts[15]!
      r9_0     := parseHexU64 parts[16]!
      r10_0    := parseHexU64 parts[17]!
      r11_0    := parseHexU64 parts[18]!
      rbx0     := parseHexU64 parts[19]!
      rbp0     := parseHexU64 parts[20]!
      r12_0    := parseHexU64 parts[21]!
      r13_0    := parseHexU64 parts[22]!
      r14_0    := parseHexU64 parts[23]!
      r15_0    := parseHexU64 parts[24]!
      rsp0     := 0x00007fffffffe000#64
      retAddr  := 0x0000000000401234#64
      cf0      := some (testBit flNat 0)
      zf0      := some (testBit flNat 6)
      sf0      := some (testBit flNat 7)
      of0      := some (testBit flNat 11)
      mem0     := mem0
      readable := readable
    }

    match execDecodedMemAbi cachedProg writable fuel init with
    | none =>
        outLines := outLines.push s!"{cid}\\tNONE"
    | some post =>
        let rspOk := if post.rsp == init.rsp0 + 8#64 && post.retPc == init.retAddr then "1" else "0"
        let guardOk := if checkGuardsLean mem0 post.mem inBase outBase auxBase inLen outLen auxLen then "1" else "0"
        let outHex := bytesToHexStr (readMemSlice post.mem outBase outLen)
        let auxHex := bytesToHexStr (readMemSlice post.mem auxBase auxLen)
        outLines := outLines.push (
          s!"{cid}\\tOK\\t{padHex16 post.rax}\\t{padHex16 post.rbx}\\t{padHex16 post.rbp}\\t" ++
          s!"{padHex16 post.r12}\\t{padHex16 post.r13}\\t{padHex16 post.r14}\\t{padHex16 post.r15}\\t" ++
          s!"{fmtOptBool post.flags.zf}\\t{fmtOptBool post.flags.sf}\\t" ++
          s!"{fmtOptBool post.flags.of}\\t{fmtOptBool post.flags.cf}\\t{rspOk}\\t{guardOk}\\t{outHex}\\t{auxHex}"
        )

    -- 3-way check against NobleMemSem.evalMemProgram for real Noble kernels!
    if nobleKind != "-" then
      let progOpt : Option MemProgram :=
        if nobleKind == "lexRespWire" then some (lexRespWireProg 32)
        else if nobleKind == "respClassifyStep" then some respClassifyStepProg
        else if nobleKind == "fnv1aU8" then some (fnv1aU8Prog 24)
        else if nobleKind == "scanI64Buf" then some (scanI64BufProg 8)
        else if nobleKind == "cbcXorU8" then some (cbcXorU8Prog 24)
        else if nobleKind == "directBufOps" then some directBufOpsProg
        else none
      if let some nprog := progOpt then
        let nres := evalMemProgram nprog [init.rdi, init.rsi, init.rdx, init.rcx, init.r8_0, init.r9_0] mem0
        let nOutHex := bytesToHexStr (readMemSlice nres.mem outBase outLen)
        let nAuxHex := bytesToHexStr (readMemSlice nres.mem auxBase auxLen)
        nobleLines := nobleLines.push s!"{cid}\\t{padHex16 nres.retVal}\\t{nOutHex}\\t{nAuxHex}"

  IO.FS.writeFile ${JSON.stringify(evalOutFile)} (String.intercalate "\\n" outLines.toList ++ "\\n")
  IO.FS.writeFile ${JSON.stringify(nobleOutFile)} (String.intercalate "\\n" nobleLines.toList ++ "\\n")

  -- 3. Fail-closed negative checks inside Lean 4.35 #eval
  let negInit := defaultMemAbiInit 0x10000#64 0x20000#64 0#64 0#64 emptyMem [(0x10000#64, 16#64)]
  let negWritable : List MemRange := [(0x20000#64, 32#64)]
  let negCases : List (String × String × List MemRange × MemAbiInitState) := [
    ("oob_byte_read_past_len",      "0fb64710c3",                     negWritable, negInit), -- movzbl 16(%rdi), %eax
    ("oob_byte_read_before_base",   "0fb647ffc3",                     negWritable, negInit), -- movzbl -1(%rdi), %eax
    ("oob_qword_read_straddle",     "488b470cc3",                     negWritable, negInit), -- movq 12(%rdi), %rax (reads 12..19 past 16!)
    ("write_outside_writable_end",  "48c746200700000031c0c3",         negWritable, negInit), -- movq $7, 32(%rsi)
    ("write_outside_writable_pre",  "c646ff5a31c0c3",                 negWritable, negInit), -- movb $0x5a, -1(%rsi)
    ("write_into_readonly_input",   "c6075a31c0c3",                   negWritable, negInit), -- movb $0x5a, (%rdi)
    ("write_straddle_writable_end", "4889461cc3",                     negWritable, negInit), -- movq %rax, 28(%rsi) (28..35 past 32!)
    ("oob_local_stack_above_rsp0",  "4883ec10488b4424104883c410c3",   negWritable, negInit), -- sub $16,%rsp; mov 16(%rsp),%rax (touches return addr!)
    ("oob_local_stack_below_rsp",   "4883ec10488b4424f84883c410c3",   negWritable, negInit), -- sub $16,%rsp; mov -8(%rsp),%rax (red-zone forbidden!)
    ("unbalanced_sub_rsp_ret",      "4883ec1031c0c3",                 negWritable, negInit), -- sub $16,%rsp; xor %eax,%eax; ret
    ("unbalanced_push_ret",         "5331c0c3",                       negWritable, negInit), -- push %rbx; xor %eax,%eax; ret
    ("poison_imul_mem_cmove",       "480faf4700480f44c6c3",           negWritable, negInit), -- imul (%rdi), %rax; cmove %rsi, %rax; ret
    ("poison_init_zf_jcc",          "740331c0c3b801000000c3",         negWritable, negInit), -- je +3 (init zf0 = none!)
    ("fuel_exhaustion_infinite",    "ebfe",                           negWritable, negInit), -- jmp . (fuel runs out -> none!)
    ("unmodeled_ud2",               "0f0bc3",                         negWritable, negInit)  -- ud2
  ]
  let mut negLines : Array String := #[]
  for (name, hex, wr, st0) in negCases do
    let ok := match execX86MemAbi (parseHexBytes hex) wr 32 st0 with
      | none => "REJECTED_NONE"
      | some _ => "UNEXPECTED_SOME"
    negLines := negLines.push s!"{name}\\t{ok}"
  IO.FS.writeFile ${JSON.stringify(negOutFile)} (String.intercalate "\\n" negLines.toList ++ "\\n")
  IO.println s!"LEAN_MEM_ORACLE_DONE decoded={decLines.size} evaluated={outLines.size} noble3way={nobleLines.size} neg={negLines.size}"

#eval runOracle
`;
}

// Representative real RESP wire frames for 3-way silicon == X86_64MemSem == NobleMemSem verification
const REAL_RESP_FRAMES = [
  '',
  '$',
  '+',
  ':',
  '-',
  '\r\n',
  '$5\r\nhello\r\n',
  '+OK\r\n',
  ':42\r\n',
  '-ERR bad\r\n',
  '$3\r\nfoo\r\n+PONG\r\n:7\r\n',
  '+A\r\n-B\r\n:9\r\n$1\r\nx\r\n',
  '$0\r\n\r\n+OK\r\n',
  '\r\r\n$2\r\nhi\r\n-E\r\n',
  ':123456\r\n:789\r\n+YES\r\n',
  '$4\r\n$+:-\r\n+OK\r\n',
];

async function main() {
  const tStart = Date.now();
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-hw47a-mem-silicon-fuzz-'));

  try {
    console.log('[hw47a-fuzz] Checking pinned toolchains...');
    const leanVer = runCmd(LEAN_BIN, ['--version']).stdout.trim();
    const clangVer = runCmd(CLANG_BIN, ['--version']).stdout.split('\n')[0].trim();
    const objdumpVer = runCmd(OBJDUMP_BIN, ['--version']).stdout.split('\n').slice(0, 2).join(' ').trim();
    const cpuModel = getCpuModel();
    console.log(`  CPU:     ${cpuModel}`);
    console.log(`  Clang:   ${clangVer}`);
    console.log(`  Lean:    ${leanVer}`);

    // -------------------------------------------------------------------------
    // Step 1: Compile NobleMemSem.lean and X86_64MemSem.lean to temp oleans
    // -------------------------------------------------------------------------
    const tOlean0 = Date.now();
    const oleanDir = path.join(tmpDir, 'oleans');
    fs.mkdirSync(oleanDir, { recursive: true });
    for (const mod of ['NobleMemSem', 'X86_64MemSem']) {
      const res = runCmd(
        LEAN_BIN,
        ['-R', PROOF_DIR, '-o', path.join(oleanDir, `${mod}.olean`), path.join(PROOF_DIR, `${mod}.lean`)],
        { env: { ...process.env, LEAN_PATH: `${oleanDir}:${PROOF_DIR}` } }
      );
      if (res.status !== 0) {
        throw new Error(`Failed compiling ${mod}.lean:\n${res.stdout}\n${res.stderr}`);
      }
    }
    const oleanMs = Date.now() - tOlean0;
    console.log(`[hw47a-fuzz] Compiled NobleMemSem + X86_64MemSem oleans in ${oleanMs}ms`);

    // -------------------------------------------------------------------------
    // Step 2: Assemble synthetic memory & loop snippets via pinned Clang 21
    // -------------------------------------------------------------------------
    const synthSpecs = buildSyntheticMemorySpecs();
    const synthAsmLines = [];
    for (const sp of synthSpecs) {
      synthAsmLines.push(`.section .text.${sp.id},"ax",@progbits`);
      synthAsmLines.push(`.globl ${sp.id}`);
      synthAsmLines.push(`${sp.id}:`);
      if (sp.rawBytes) {
        synthAsmLines.push('.byte ' + sp.rawBytes.map((b) => `0x${b.toString(16).padStart(2, '0')}`).join(', '));
      } else {
        synthAsmLines.push(sp.asm);
      }
    }
    const synthSPath = path.join(tmpDir, 'synth_mem.s');
    const synthOPath = path.join(tmpDir, 'synth_mem.o');
    fs.writeFileSync(synthSPath, synthAsmLines.join('\n') + '\n');
    const asmRes = runCmd(CLANG_BIN, ['-c', synthSPath, '-o', synthOPath]);
    if (asmRes.status !== 0) {
      throw new Error(`Failed assembling synthetic memory snippets:\n${asmRes.stderr}`);
    }
    const synthObjRes = runCmd(OBJDUMP_BIN, ['-d', synthOPath]);
    assert.equal(synthObjRes.status, 0, `objdump synth_mem.o failed: ${synthObjRes.stderr}`);
    const synthDisasm = parseObjdumpDisasm(synthObjRes.stdout);

    const snippets = [];
    for (const sp of synthSpecs) {
      const dis = synthDisasm.get(sp.id);
      assert.ok(dis && dis.bytes.length > 0, `Missing disassembled bytes for ${sp.id}`);
      if (sp.rawBytes) {
        assert.deepEqual(dis.bytes, sp.rawBytes, `Raw bytes mismatch on ${sp.id}`);
      }
      snippets.push({
        ...sp,
        hex: dis.hex,
        bytes: dis.bytes,
        llvmInstrs: dis.instrs,
        nobleSpec: '-',
      });
    }
    console.log(`[hw47a-fuzz] Assembled ${snippets.length} synthetic memory & loop snippets`);

    // -------------------------------------------------------------------------
    // Step 3: Compile REAL Noble kernels via noble-gpu-lower -> opt -O3 -> llc -O2
    // -------------------------------------------------------------------------
    const compiledNobleKernels = [];
    for (const k of REAL_NOBLE_KERNELS) {
      const dis = compileNobleKernel(tmpDir, k.id, k.source, k.entryName);
      compiledNobleKernels.push({
        id: k.id,
        entryName: k.entryName,
        byteLen: dis.bytes.length,
        instrCount: dis.instrs.length,
      });
      snippets.push({
        id: k.id,
        cls: k.cls,
        hex: dis.hex,
        bytes: dis.bytes,
        llvmInstrs: dis.instrs,
        inLen: k.inLenMax,
        outLen: k.outLen,
        auxLen: k.auxLen,
        mode: k.mode,
        fuel: k.fuel,
        expectPoison: [],
        nobleSpec: k.nobleSpec,
      });
    }
    console.log(
      `[hw47a-fuzz] Compiled ${compiledNobleKernels.length} real LLVM 21 -O3 Noble memory/loop kernels: ` +
        compiledNobleKernels.map((k) => `${k.entryName}(${k.byteLen}B)`).join(', ')
    );

    // -------------------------------------------------------------------------
    // Step 4: Generate >= 10,000 live memory + loop + frame test cases
    // -------------------------------------------------------------------------
    const rng = new SplitMix64(0x47a0cafe12345678n);
    const ALL_FLAG_MASKS = [];
    for (let cf = 0; cf <= 1; cf++) {
      for (let zf = 0; zf <= 1; zf++) {
        for (let sf = 0; sf <= 1; sf++) {
          for (let of = 0; of <= 1; of++) {
            ALL_FLAG_MASKS.push((cf << 0) | (zf << 6) | (sf << 7) | (of << 11));
          }
        }
      }
    }
    const EDGE_BYTES = [0x00, 0x01, 0x0a, 0x0d, 0x24, 0x2b, 0x2d, 0x3a, 0x7f, 0x80, 0xfe, 0xff];

    const randBytes = (len, edgeBias = false) => {
      const arr = new Uint8Array(len);
      for (let i = 0; i < len; i++) {
        arr[i] = edgeBias && (i % 2 === 0) ? rng.pick(EDGE_BYTES) : rng.nextByte();
      }
      return arr;
    };

    const cases = [];
    let cid = 0;
    const fmt64 = (v) => (v & MASK64).toString(16).padStart(16, '0');

    const pushCase = ({ snip, ptrMask, inBytes, outBytes, auxBytes, rdi, rsi, rdx, rcx, flagsMask, fuel }) => {
      cases.push({
        cid: cid++,
        snip,
        ptrMask,
        inBytes,
        outBytes,
        auxBytes,
        regs: {
          rdi: rdi ?? 0n,
          rsi: rsi ?? 0n,
          rdx: rdx ?? rng.next(),
          rcx: rcx ?? rng.next(),
          rax0: rng.next(),
          r8_0: rng.next(),
          r9_0: rng.next(),
          r10_0: rng.next(),
          r11_0: rng.next(),
          rbx0: rng.next(),
          rbp0: rng.next(),
          r12_0: rng.next(),
          r13_0: rng.next(),
          r14_0: rng.next(),
          r15_0: rng.next(),
        },
        flagsMask,
        fuel: fuel ?? snip.fuel,
      });
    };

    for (const snip of snippets) {
      if (snip.mode === 'resp_lexer') {
        // Real RESP wire frames FIRST (all 16 curated protocol frames × 8 flag/state variants = 128)
        for (let fi = 0; fi < REAL_RESP_FRAMES.length; fi++) {
          const frameBytes = Buffer.from(REAL_RESP_FRAMES[fi], 'utf8');
          for (let v = 0; v < 8; v++) {
            pushCase({
              snip,
              ptrMask: 0b011, // rdi=in_buf, rsi=out_buf
              inBytes: frameBytes,
              outBytes: randBytes(32, v % 2 === 0),
              auxBytes: new Uint8Array(0),
              rdx: BigInt(frameBytes.length),
              rcx: rng.next(),
              flagsMask: ALL_FLAG_MASKS[(fi * 8 + v) % 16],
            });
          }
        }
        // Plus 472 randomized RESP-biased + arbitrary byte-buffer frames of lengths 0..32 (600 total!)
        for (let i = 0; i < 472; i++) {
          const len = i % 33;
          const inBytes = randBytes(len, i < 300);
          pushCase({
            snip,
            ptrMask: 0b011,
            inBytes,
            outBytes: randBytes(32, false),
            auxBytes: new Uint8Array(0),
            rdx: BigInt(len),
            rcx: rng.next(),
            flagsMask: ALL_FLAG_MASKS[i % 16],
          });
        }
      } else if (snip.mode === 'resp_step') {
        // 300 cases covering all in-bounds idx 0..15 AND OOB idx (-1, 16, 17, INT64_MAX, INT64_MIN)
        const idxs = [
          0n, 1n, 2n, 3n, 4n, 5n, 6n, 7n, 8n, 9n, 10n, 11n, 12n, 13n, 14n, 15n,
          16n, 17n, 100n, 0xffffffffffffffffn, 0x8000000000000000n, 0x7fffffffffffffffn,
        ];
        for (let i = 0; i < 300; i++) {
          const idx = idxs[i % idxs.length];
          pushCase({
            snip,
            ptrMask: 0b011,
            inBytes: randBytes(16, i % 2 === 0),
            outBytes: randBytes(32, false),
            auxBytes: new Uint8Array(0),
            rdx: idx,
            rcx: rng.next(),
            flagsMask: ALL_FLAG_MASKS[i % 16],
          });
        }
      } else if (snip.mode === 'fnv_loop') {
        // 250 cases across lengths 0..24
        for (let i = 0; i < 250; i++) {
          const len = i % 25;
          pushCase({
            snip,
            ptrMask: 0b001, // rdi=in_buf, rsi=n!
            inBytes: randBytes(len, i % 3 === 0),
            outBytes: new Uint8Array(0),
            auxBytes: new Uint8Array(0),
            rsi: BigInt(len),
            rdx: rng.next(),
            rcx: rng.next(),
            flagsMask: ALL_FLAG_MASKS[i % 16],
          });
        }
      } else if (snip.mode === 'scan_i64') {
        // 250 cases across word counts 0..8 (0..64 bytes)
        for (let i = 0; i < 250; i++) {
          const nWords = i % 9;
          const byteLen = nWords * 8;
          pushCase({
            snip,
            ptrMask: 0b011, // rdi=src, rsi=dst, rdx=nWords
            inBytes: randBytes(byteLen, i % 3 === 0),
            outBytes: randBytes(byteLen, false),
            auxBytes: new Uint8Array(0),
            rdx: BigInt(nWords),
            rcx: rng.next(),
            flagsMask: ALL_FLAG_MASKS[i % 16],
          });
        }
      } else if (snip.mode === 'cbc_u8') {
        // 250 cases across lengths 0..24
        for (let i = 0; i < 250; i++) {
          const len = i % 25;
          pushCase({
            snip,
            ptrMask: 0b011, // rdi=src, rsi=dst, rdx=len, rcx=seed
            inBytes: randBytes(len, i % 2 === 0),
            outBytes: randBytes(len, false),
            auxBytes: new Uint8Array(0),
            rdx: BigInt(len),
            rcx: rng.next(),
            flagsMask: ALL_FLAG_MASKS[i % 16],
          });
        }
      } else if (snip.mode === 'direct_3buf') {
        // 250 cases across all idx 0..15 with 3 disjoint buffers (rdi=src, rsi=dst, rdx=state, rcx=idx)
        for (let i = 0; i < 250; i++) {
          pushCase({
            snip,
            ptrMask: 0b111, // rdi=in_buf, rsi=out_buf, rdx=aux_buf
            inBytes: randBytes(16, i % 2 === 0),
            outBytes: randBytes(16, false),
            auxBytes: randBytes(8, false),
            rcx: BigInt(i % 16),
            flagsMask: ALL_FLAG_MASKS[i % 16],
          });
        }
      } else {
        // Synthetic memory/loop snippet: 85 cases per snippet (edge-biased + full PRNG + all 16 flag combos)
        const CASES_PER_SYNTH = 85;
        for (let i = 0; i < CASES_PER_SYNTH; i++) {
          const edgeBias = i < 32;
          pushCase({
            snip,
            ptrMask: 0b011, // rdi=in_buf, rsi=out_buf
            inBytes: randBytes(snip.inLen, edgeBias),
            outBytes: randBytes(snip.outLen, edgeBias),
            auxBytes: new Uint8Array(0),
            rdx: i === 0 ? 0n : i === 1 ? 1n : i === 2 ? 31n : rng.next(),
            rcx: rng.next(),
            flagsMask: ALL_FLAG_MASKS[i % 16],
          });
        }
      }
    }

    console.log(
      `[hw47a-fuzz] Generated ${cases.length} live memory & loop differential cases across ${snippets.length} unique x86_64 snippets`
    );
    assert.ok(cases.length >= 10000, `Expected >= 10000 differential checks, got ${cases.length}`);

    // Write snippets.tsv and cases.tsv
    const snippetsTsv = path.join(tmpDir, 'snippets.tsv');
    const casesTsv = path.join(tmpDir, 'cases.tsv');
    fs.writeFileSync(snippetsTsv, snippets.map((s) => `${s.id}\t${s.hex}`).join('\n') + '\n');
    const caseLines = cases.map((c) => {
      const inHex = c.inBytes.length > 0 ? bytesToHex(c.inBytes) : '-';
      const outHex = c.outBytes.length > 0 ? bytesToHex(c.outBytes) : '-';
      const auxHex = c.auxBytes.length > 0 ? bytesToHex(c.auxBytes) : '-';
      return (
        `${c.cid}\t${c.snip.hex}\t${c.ptrMask}\t${c.inBytes.length}\t${c.outBytes.length}\t${c.auxBytes.length}\t${c.fuel}\t` +
        `${inHex}\t${outHex}\t${auxHex}\t` +
        `${fmt64(c.regs.rdi)}\t${fmt64(c.regs.rsi)}\t${fmt64(c.regs.rdx)}\t${fmt64(c.regs.rcx)}\t` +
        `${fmt64(c.regs.rax0)}\t${fmt64(c.regs.r8_0)}\t${fmt64(c.regs.r9_0)}\t${fmt64(c.regs.r10_0)}\t${fmt64(c.regs.r11_0)}\t` +
        `${fmt64(c.regs.rbx0)}\t${fmt64(c.regs.rbp0)}\t${fmt64(c.regs.r12_0)}\t${fmt64(c.regs.r13_0)}\t${fmt64(c.regs.r14_0)}\t${fmt64(c.regs.r15_0)}\t` +
        `${c.flagsMask.toString(16)}\t${c.snip.nobleSpec}`
      );
    });
    fs.writeFileSync(casesTsv, caseLines.join('\n') + '\n');

    // -------------------------------------------------------------------------
    // Step 5: Compile & run live AMD x86_64 silicon C harness (strict W^X + guard bytes)
    // -------------------------------------------------------------------------
    const tCpu0 = Date.now();
    const harnessCPath = path.join(tmpDir, 'silicon_mem_harness.c');
    const harnessBinPath = path.join(tmpDir, 'silicon_mem_harness');
    const cpuOutTsv = path.join(tmpDir, 'cpu_mem_out.tsv');
    fs.writeFileSync(harnessCPath, SILICON_MEM_HARNESS_C);
    const ccHarness = runCmd(CLANG_BIN, ['-O2', '-Wall', '-Wextra', harnessCPath, '-o', harnessBinPath]);
    if (ccHarness.status !== 0) {
      throw new Error(`Failed compiling silicon_mem_harness.c:\n${ccHarness.stderr}`);
    }
    const cpuRun = runCmd(harnessBinPath, [casesTsv, cpuOutTsv]);
    if (cpuRun.status !== 0) {
      throw new Error(`Silicon memory harness failed (rc=${cpuRun.status}):\n${cpuRun.stderr}`);
    }
    const cpuMs = Date.now() - tCpu0;
    console.log(`[hw47a-fuzz] Executed ${cases.length} live AMD x86_64 silicon memory runs in ${cpuMs}ms`);

    const cpuRawLines = fs.readFileSync(cpuOutTsv, 'utf8').trim().split('\n');
    const addrParts = cpuRawLines[0].split('\t');
    assert.equal(addrParts[0], 'ADDRS', `Missing ADDRS header from silicon harness`);
    const [, inBaseHex, outBaseHex, auxBaseHex] = addrParts;
    const cpuLines = cpuRawLines.slice(1);
    assert.equal(cpuLines.length, cases.length, `CPU output count mismatch: ${cpuLines.length} != ${cases.length}`);

    // -------------------------------------------------------------------------
    // Step 6: Run Lean 4.35 `#eval` of `X86_64MemSem.execX86MemAbi` (+ `NobleMemSem`)
    // -------------------------------------------------------------------------
    const tLean0 = Date.now();
    const leanDecodeOut = path.join(tmpDir, 'lean_decode.tsv');
    const leanEvalOut = path.join(tmpDir, 'lean_eval.tsv');
    const leanNobleOut = path.join(tmpDir, 'lean_noble.tsv');
    const leanNegOut = path.join(tmpDir, 'lean_neg.tsv');
    const leanOraclePath = path.join(tmpDir, 'lean_mem_oracle.lean');
    fs.writeFileSync(
      leanOraclePath,
      buildLeanMemOracleScript({
        snippetsFile: snippetsTsv,
        casesFile: casesTsv,
        inBaseHex,
        outBaseHex,
        auxBaseHex,
        decodeOutFile: leanDecodeOut,
        evalOutFile: leanEvalOut,
        nobleOutFile: leanNobleOut,
        negOutFile: leanNegOut,
      })
    );
    const leanRun = runCmd(LEAN_BIN, [leanOraclePath], {
      env: { ...process.env, LEAN_PATH: `${oleanDir}:${PROOF_DIR}` },
    });
    if (leanRun.status !== 0) {
      throw new Error(`Lean 4.35 #eval memory oracle failed:\n${leanRun.stdout}\n${leanRun.stderr}`);
    }
    const leanMs = Date.now() - tLean0;
    console.log(`[hw47a-fuzz] Executed Lean 4.35 #eval on ${cases.length} memory cases in ${leanMs}ms`);
    console.log(`  ${leanRun.stdout.trim()}`);

    // -------------------------------------------------------------------------
    // Step 7: Cross-check instruction decode offsets & lengths vs LLVM 21 llvm-objdump
    // -------------------------------------------------------------------------
    const leanDecodeMap = new Map();
    for (const line of fs.readFileSync(leanDecodeOut, 'utf8').trim().split('\n')) {
      if (!line) continue;
      const [id, status, spans] = line.split('\t');
      leanDecodeMap.set(id, { status, spans });
    }
    let totalDecodedInstrs = 0;
    const decodeMismatches = [];
    for (const snip of snippets) {
      const ld = leanDecodeMap.get(snip.id);
      const llvmSpans = snip.llvmInstrs.map((i) => `${i.offset}:${i.len}`).join(',');
      totalDecodedInstrs += snip.llvmInstrs.length;
      if (!ld || ld.status !== 'OK' || ld.spans !== llvmSpans) {
        decodeMismatches.push({
          id: snip.id,
          hex: snip.hex,
          llvmSpans,
          leanStatus: ld?.status || 'MISSING',
          leanSpans: ld?.spans || '',
        });
      }
    }
    console.log(
      `[hw47a-fuzz] LLVM 21 llvm-objdump decode cross-check: ${snippets.length} snippets, ${totalDecodedInstrs} instrs, ${decodeMismatches.length} mismatches`
    );

    // -------------------------------------------------------------------------
    // Step 8: Field-by-field silicon vs Lean X86_64MemSem + NobleMemSem 3-way comparison
    // -------------------------------------------------------------------------
    const leanLines = fs.readFileSync(leanEvalOut, 'utf8').trim().split('\n');
    assert.equal(leanLines.length, cases.length, `Lean output count mismatch: ${leanLines.length} != ${cases.length}`);

    const nobleMap = new Map();
    for (const line of fs.readFileSync(leanNobleOut, 'utf8').trim().split('\n')) {
      if (!line) continue;
      const [cidStr, retHex, outHex, auxHex] = line.split('\t');
      nobleMap.set(Number(cidStr), { retHex, outHex, auxHex });
    }

    const mismatches = [];
    const perClass = {};
    let definedFlagChecks = 0;
    let poisonFlagsObserved = { zf: 0, sf: 0, of: 0, cf: 0 };
    let hwGuardViolations = 0;
    let leanGuardViolations = 0;
    let outputByteComparisons = 0;
    let noble3WayChecks = 0;
    let noble3WayMismatches = 0;

    for (let i = 0; i < cases.length; i++) {
      const c = cases[i];
      const cls = c.snip.cls;
      if (!perClass[cls]) {
        perClass[cls] = { snippets: new Set(), checks: 0, mismatches: 0, outByteChecks: 0, poisonFlags: 0 };
      }
      perClass[cls].snippets.add(c.snip.id);
      perClass[cls].checks++;

      const cp = cpuLines[i].split('\t');
      const lp = leanLines[i].split('\t');
      assert.equal(Number(cp[0]), c.cid);
      assert.equal(Number(lp[0]), c.cid);

      if (cp[12] !== '1') {
        hwGuardViolations++;
        mismatches.push({ cid: c.cid, id: c.snip.id, field: 'hw_guard_bytes_corrupted' });
      }

      if (lp[1] !== 'OK') {
        perClass[cls].mismatches++;
        mismatches.push({ cid: c.cid, id: c.snip.id, hex: c.snip.hex, reason: 'LEAN_RETURNED_NONE' });
        continue;
      }

      let caseFailed = false;
      const regNames = ['rax', 'rbx', 'rbp', 'r12', 'r13', 'r14', 'r15'];
      for (let r = 0; r < regNames.length; r++) {
        if (cp[1 + r] !== lp[2 + r]) {
          caseFailed = true;
          mismatches.push({
            cid: c.cid,
            id: c.snip.id,
            field: regNames[r],
            cpu: cp[1 + r],
            lean: lp[2 + r],
          });
        }
      }

      // Check RSP & retPc ABI invariant + Lean frame guard check
      if (lp[13] !== '1') {
        caseFailed = true;
        mismatches.push({ cid: c.cid, id: c.snip.id, field: 'rsp_retPc_abi', lean: lp[13] });
      }
      if (lp[14] !== '1') {
        leanGuardViolations++;
        caseFailed = true;
        mismatches.push({ cid: c.cid, id: c.snip.id, field: 'lean_frame_guard', lean: lp[14] });
      }

      // Compare exact writable output buffer bytes (out_buf and aux_buf)!
      if (cp[13] !== lp[15]) {
        caseFailed = true;
        mismatches.push({
          cid: c.cid,
          id: c.snip.id,
          field: 'out_buf_bytes',
          cpu: cp[13],
          lean: lp[15],
        });
      }
      if (cp[14] !== lp[16]) {
        caseFailed = true;
        mismatches.push({
          cid: c.cid,
          id: c.snip.id,
          field: 'aux_buf_bytes',
          cpu: cp[14],
          lean: lp[16],
        });
      }
      const checkedBytes = c.outBytes.length + c.auxBytes.length;
      outputByteComparisons += checkedBytes;
      perClass[cls].outByteChecks += checkedBytes;

      // Check all 4 flags (ZF, SF, OF, CF) respecting Intel SDM poison flags
      const flagNames = ['zf', 'sf', 'of', 'cf'];
      for (let f = 0; f < 4; f++) {
        const cpuF = cp[8 + f];
        const leanF = lp[9 + f];
        if (leanF === 'P') {
          poisonFlagsObserved[flagNames[f]]++;
          perClass[cls].poisonFlags++;
        } else {
          definedFlagChecks++;
          if (cpuF !== leanF) {
            caseFailed = true;
            mismatches.push({
              cid: c.cid,
              id: c.snip.id,
              field: `flag_${flagNames[f]}`,
              cpu: cpuF,
              lean: leanF,
            });
          }
        }
      }

      for (const pf of c.snip.expectPoison) {
        const fIdx = flagNames.indexOf(pf);
        if (lp[9 + fIdx] !== 'P') {
          caseFailed = true;
          mismatches.push({ cid: c.cid, id: c.snip.id, field: `expected_poison_${pf}`, lean: lp[9 + fIdx] });
        }
      }

      // 3-way check: Silicon == X86_64MemSem == NobleMemSem.evalMemProgram!
      const nOracle = nobleMap.get(c.cid);
      if (nOracle) {
        noble3WayChecks++;
        if (cp[1] !== nOracle.retHex || cp[13] !== nOracle.outHex || cp[14] !== nOracle.auxHex) {
          noble3WayMismatches++;
          caseFailed = true;
          mismatches.push({
            cid: c.cid,
            id: c.snip.id,
            field: 'noble_3way_oracle',
            cpu: { rax: cp[1], out: cp[13], aux: cp[14] },
            noble: nOracle,
          });
        }
      }

      if (caseFailed) perClass[cls].mismatches++;
    }

    // -------------------------------------------------------------------------
    // Step 9: Check negative fail-closed results
    // -------------------------------------------------------------------------
    const negResults = [];
    let negFailures = 0;
    for (const line of fs.readFileSync(leanNegOut, 'utf8').trim().split('\n')) {
      if (!line) continue;
      const [name, status] = line.split('\t');
      const rejected = status === 'REJECTED_NONE';
      if (!rejected) negFailures++;
      negResults.push({ name, status, rejected });
    }

    const perClassSummary = {};
    for (const [k, v] of Object.entries(perClass)) {
      perClassSummary[k] = {
        unique_snippets: v.snippets.size,
        checks: v.checks,
        output_byte_comparisons: v.outByteChecks,
        mismatches: v.mismatches,
        poison_flags_observed: v.poisonFlags,
      };
    }

    const totalMs = Date.now() - tStart;
    const passed =
      mismatches.length === 0 &&
      hwGuardViolations === 0 &&
      leanGuardViolations === 0 &&
      noble3WayMismatches === 0 &&
      decodeMismatches.length === 0 &&
      negFailures === 0 &&
      cases.length >= 10000;

    const receipt = {
      schema: 'noble-hw47a-mem-silicon-fuzz-receipt/v1',
      milestone: 'GPU-HW-47A',
      generated_at_utc: new Date().toISOString(),
      status: passed ? 'PASS' : 'FAIL',
      host_silicon: {
        arch: os.arch(),
        platform: os.platform(),
        cpu_model: cpuModel,
        execution_mode:
          'strict W^X mmap(RW)->mprotect(RX) + inline-asm System V trampoline + 64B pre/post hardware guard bytes on all 3 disjoint arenas',
      },
      toolchains: {
        clang: clangVer,
        llvm_objdump: objdumpVer,
        lean: leanVer,
        noble_mem_sem_sha256: sha256File(path.join(PROOF_DIR, 'NobleMemSem.lean')),
        x86_64_mem_sem_sha256: sha256File(path.join(PROOF_DIR, 'X86_64MemSem.lean')),
      },
      summary: {
        total_silicon_vs_lean_checks: cases.length,
        unique_machine_code_snippets: snippets.length,
        mismatches: mismatches.length,
        output_buffer_byte_comparisons: outputByteComparisons,
        hardware_guard_byte_violations: hwGuardViolations,
        lean_frame_guard_violations: leanGuardViolations,
        defined_flag_bit_checks: definedFlagChecks,
        poison_flags_verified: poisonFlagsObserved,
        noble_3way_oracle_checks: noble3WayChecks,
        noble_3way_oracle_mismatches: noble3WayMismatches,
        llvm_objdump_decoded_snippets: snippets.length,
        llvm_objdump_decoded_instructions: totalDecodedInstrs,
        llvm_objdump_decode_length_mismatches: decodeMismatches.length,
        negative_fail_closed_checks: negResults.length,
        negative_fail_closed_rejected: negResults.filter((r) => r.rejected).length,
      },
      real_llvm_o3_noble_kernels_verified: compiledNobleKernels,
      instruction_classes: perClassSummary,
      negative_fail_closed_results: negResults,
      timings_ms: {
        olean_compile_ms: oleanMs,
        silicon_c_compile_and_exec_ms: cpuMs,
        lean_eval_oracle_ms: leanMs,
        total_ms: totalMs,
      },
      sample_mismatches: mismatches.slice(0, 20),
      sample_decode_mismatches: decodeMismatches.slice(0, 20),
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n');

    console.log('\n=== GPU-HW-47A Memory & Loop Silicon Differential Fuzzing Summary ===');
    console.log(`  Status:                    ${receipt.status}`);
    console.log(`  Total silicon-vs-Lean:     ${cases.length} checks (${snippets.length} snippets)`);
    console.log(`  Mismatches:                ${mismatches.length}`);
    console.log(`  Output buffer bytes:       ${outputByteComparisons} exact byte comparisons`);
    console.log(`  Hardware guard violations: ${hwGuardViolations} (Lean frame guard: ${leanGuardViolations})`);
    console.log(`  3-way Noble oracle checks: ${noble3WayChecks} (${noble3WayMismatches} mismatches)`);
    console.log(`  Defined flag-bit checks:   ${definedFlagChecks}`);
    console.log(`  Poison flags verified:     ${JSON.stringify(poisonFlagsObserved)}`);
    console.log(`  LLVM objdump cross-check:  ${totalDecodedInstrs} instrs, ${decodeMismatches.length} mismatches`);
    console.log(`  Negative fail-closed:      ${negResults.length - negFailures}/${negResults.length} rejected`);
    console.log(`  Receipt written to:        ${RECEIPT_PATH}`);
    console.log(`  Total elapsed:             ${totalMs}ms`);

    if (!passed) {
      if (mismatches.length > 0) {
        console.error('First mismatches:', JSON.stringify(mismatches.slice(0, 10), null, 2));
      }
      if (decodeMismatches.length > 0) {
        console.error('First decode mismatches:', JSON.stringify(decodeMismatches.slice(0, 10), null, 2));
      }
      process.exit(1);
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

await main();
