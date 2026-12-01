#!/usr/bin/env bun
/**
 * GPU-HW-48B: Unbounded-n Loop-Invariant Tier-A PCC Verification + Verifier TCB Hardening
 *             + ProofScope Enforcement + 15-Attack Hostile Red-Team Suite
 *
 * Closes ALL remaining CRITICAL & HIGH security/soundness findings from Astra 6.2 & Fable 5.2:
 *   1. Unbounded `∀n` Tier-A BTV (`--proof-mode unbounded`, `noble-pcc-mem-btv/v3`) for ALL 3
 *      real Noble RESP kernels (both baseline AND AI-optimized bitmask-shift from HW-47B = 6
 *      total kernels), 0 `sorryAx`, exact enumerated library axioms, per-run 128-bit cryptographic
 *      nonce + statement BLAKE3 audit sentinel, private `0700` BLAKE3-authenticated `.olean` cache,
 *      PLUS full `--cold-verify` run with zero pre-built `.olean` reuse!
 *   2. Zero-`dlopen` strict W^X `mmap(RW)->INT3->memcpy->mprotect(RX)` execution differentially
 *      verifying FULL output equivalence + intact 64B guard bytes at
 *      `n ∈ {0, 1, 2, 3, 4, 5, 17, 64, 4096, 1_048_576}` (bit-for-bit 1 MB oracle parity!).
 *   3. BLAKE3 Merkle refinement store first-class `ProofScope` enforcement:
 *      - `Unbounded` resolves cleanly at `n ∈ {0, 3, 5, 1_048_576}`
 *      - `Bounded [0,1,2,4]` resolves at `n ∈ {0, 1, 2, 4}` and FAILS CLOSED
 *        (`E_REFINEMENT_SCOPE_EXCEEDED`) at `n = 3` and `n = 1_048_576`!
 *   4. Expanded 15-Attack Hostile Red-Team Suite (100% REJECTED fail-closed):
 *      All 10 HW-47B attacks PLUS:
 *        - attack_11_n_ge_5_backdoor (`cmp rdx, 5; jae <corrupt>` -> `E_PCC_LEAN_FAILED`)
 *        - attack_12_n_eq_3_gap_backdoor (wrong ONLY at `n = 3` -> `E_PCC_LEAN_FAILED`)
 *        - attack_13_tampered_olean_cache (1-byte flip in `0700` cached `.olean` -> `E_PCC_OLEAN_CACHE_TAMPERED`)
 *        - attack_14_bounded_scope_1mb_rejected (`resolve-pinned --call-len 1048576` on Bounded -> `E_REFINEMENT_SCOPE_EXCEEDED`)
 *        - attack_15_insecure_cache_dir_or_symlink (`0777` -> `E_PCC_CACHE_INSECURE_PERMS` & symlink -> `E_PCC_CACHE_SYMLINK_FORBIDDEN`)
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

const TARGET_ROOT = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target';
const GPU_LOWER_BIN =
  process.env.NOBLE_GPU_LOWER_BIN || path.join(TARGET_ROOT, 'release', 'noble-gpu-lower');
const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN_DIR ||
  process.env.NOBLE_LLVM21_BIN ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const OPT_BIN = path.join(LLVM21_BIN, 'opt');
const LLC_BIN = path.join(LLVM21_BIN, 'llc');
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const ALIVE2_BIN =
  process.env.NOBLE_ALIVE2_BIN ||
  '/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv';
const LEAN_BIN =
  process.env.NOBLE_LEAN_BIN ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';

const MASK64 = (1n << 64n) - 1n;
const DIFF_TEST_LENGTHS = [0, 1, 2, 3, 4, 5, 17, 64, 4096, 1_048_576];
// Exact IEEE-754 safe integer <= (2^62 - 1) for forged JS red-team notes (covers 9 PiB!)
const FORGED_UNBOUNDED_MAX_LEN = 9_007_199_254_740_991;

function resolveProofDir() {
  const idx = process.argv.indexOf('--proof-dir');
  if (idx >= 0 && process.argv[idx + 1]) return path.resolve(process.argv[idx + 1]);
  if (process.env.NOBLE_PROOF_DIR) return path.resolve(process.env.NOBLE_PROOF_DIR);
  return path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
}

const PROOF_DIR = resolveProofDir();
const HW47_RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'hw47-loop3-resp-btv-receipt.json'
);
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'hw48-unbounded-pcc-receipt.json'
);

// ============================================================================
// ALL 3 Real RESP Kernels (Baseline + HW-47B AI-Optimized Bitmask-Shift)
// ============================================================================

const BASELINE_KERNELS = [
  {
    id: 'K1_resp_wire_ctrl_scan',
    fn_name: 'resp_wire_ctrl_scan',
    writable_words: 1,
    description:
      'RESP wire structural byte classifier covering all 7 RESP frame bytes (`$`=36, `+`=43, `:`=58, `-`=45, `*`=42, CR=13, LF=10), storing total structural count to `out_stats[0]`',
    baseline_ssa: `fn resp_wire_ctrl_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %cnt = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %c0 = i64.eq %b, 36
    %c1 = i64.eq %b, 43
    %c2 = i64.eq %b, 58
    %c3 = i64.eq %b, 45
    %c4 = i64.eq %b, 42
    %c5 = i64.eq %b, 13
    %c6 = i64.eq %b, 10
    %o1 = i64.or %c0, %c1
    %o2 = i64.or %c2, %c3
    %o3 = i64.or %c4, %c5
    %o4 = i64.or %o1, %o2
    %o5 = i64.or %o3, %c6
    %hit = i64.or %o4, %o5
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %cnt
  ret %cnt
}
`,
    jsOracle(buf, initStats, n) {
      const stats = initStats.slice();
      let cnt = 0n;
      for (let i = 0; i < n; i++) {
        const b = buf[i];
        if (b === 36 || b === 43 || b === 58 || b === 45 || b === 42 || b === 13 || b === 10) {
          cnt += 1n;
        }
      }
      stats[0] = BigInt.asIntN(64, cnt);
      return { ret: BigInt.asIntN(64, cnt), stats };
    },
  },
  {
    id: 'K2_resp_sigil_scan',
    fn_name: 'resp_sigil_scan',
    writable_words: 1,
    description:
      'RESP wire byte-buffer sigil scanner (`$`, `+`, `:`, `-`) storing total sigil count to `out_stats[0]`',
    baseline_ssa: `fn resp_sigil_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %is_bulk = i64.eq %b, 36
    %is_simple = i64.eq %b, 43
    %is_int = i64.eq %b, 58
    %is_err = i64.eq %b, 45
    %w1 = i64.or %is_bulk, %is_simple
    %w2 = i64.or %is_int, %is_err
    %is_sigil = i64.or %w1, %w2
    %next = i64.add %acc, %is_sigil
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
`,
    jsOracle(buf, initStats, n) {
      const stats = initStats.slice();
      let sum = 0n;
      for (let i = 0; i < n; i++) {
        const b = buf[i];
        if (b === 36 || b === 43 || b === 58 || b === 45) sum += 1n;
      }
      stats[0] = BigInt.asIntN(64, sum);
      return { ret: BigInt.asIntN(64, sum), stats };
    },
  },
  {
    id: 'K3_lex_resp_wire_digest',
    fn_name: 'lex_resp_wire_digest',
    writable_words: 2,
    description:
      'Single-pass RESP wire lexer + multi-field `out_stats[0..1]` (wire digest + byte count) classifying RESP sigils & CRLF (`$`, `+`, `:`, `-`, CR, LF) and mixing XOR-add wire checksum',
    baseline_ssa: `fn lex_resp_wire_digest(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %chk = iterate %n (%i, %h = 1469598103934665603) {
    %b = buf.load.u8 %input, %i
    %is_bulk = i64.eq %b, 36
    %is_simple = i64.eq %b, 43
    %is_int = i64.eq %b, 58
    %is_err = i64.eq %b, 45
    %is_cr = i64.eq %b, 13
    %is_lf = i64.eq %b, 10
    %w1 = i64.or %is_bulk, %is_simple
    %w2 = i64.or %is_int, %is_err
    %w3 = i64.or %is_cr, %is_lf
    %w4 = i64.or %w1, %w2
    %is_tok = i64.or %w4, %w3
    %hx = i64.xor %h, %b
    %hn = i64.add %hx, %is_tok
    yield %hn
  }
  buf.store %out_stats, 0, %chk
  buf.store %out_stats, 1, %n
  ret %chk
}
`,
    jsOracle(buf, initStats, n) {
      const stats = initStats.slice();
      let h = 1469598103934665603n;
      for (let i = 0; i < n; i++) {
        const b = buf[i];
        const isTok = b === 36 || b === 43 || b === 58 || b === 45 || b === 13 || b === 10 ? 1n : 0n;
        h = ((h ^ BigInt(b)) + isTok) & MASK64;
      }
      const res = BigInt.asIntN(64, h);
      stats[0] = res;
      stats[1] = BigInt(n);
      return { ret: res, stats };
    },
  },
];

// ============================================================================
// Subprocess, Compilation, W^X Runner & Pure-JS ELF64 Helpers
// ============================================================================

function runCmd(bin, args, opts = {}) {
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 32 * 1024 * 1024,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
  };
}

function parseJsonOrThrow(raw, label) {
  try {
    return JSON.parse(raw);
  } catch (err) {
    throw new Error(`Failed parsing JSON from ${label}: ${err.message}\nRAW:\n${raw}`);
  }
}

function sha256File(p) {
  return crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');
}

function generateRespWireBuffer(len) {
  const buf = Buffer.alloc(len);
  const pats = [
    Buffer.from('$5\r\nhello\r\n'),
    Buffer.from('+OK\r\n'),
    Buffer.from(':42\r\n'),
    Buffer.from('-ERR bad\r\n'),
    Buffer.from('$11\r\nworld_value\r\n'),
    Buffer.from('*3\r\n$3\r\nSET\r\n$3\r\nkey\r\n$5\r\nvalue\r\n'),
  ];
  let pos = 0;
  let rng = 0x12345678 >>> 0;
  while (pos < len) {
    rng = (Math.imul(rng, 1664525) + 1013904223) >>> 0;
    const p = pats[(rng >>> 24) % pats.length];
    const take = Math.min(p.length, len - pos);
    p.copy(buf, pos, 0, take);
    pos += take;
  }
  return buf;
}

const alignUp = (n, a) => (n + a - 1) & ~(a - 1);

function compileMemSsaToElf(ssaSource, fnName, workDir, tag) {
  const ssaPath = path.join(workDir, `${tag}.nssa`);
  const llPath = path.join(workDir, `${tag}.ll`);
  const optLlPath = path.join(workDir, `${tag}.o3.ll`);
  const objPath = path.join(workDir, `${tag}.o`);
  const soPath = path.join(workDir, `${tag}.so`);

  fs.writeFileSync(ssaPath, ssaSource, 'utf8');

  const lowerRes = runCmd(GPU_LOWER_BIN, [], {
    input: JSON.stringify({
      mode: 'lower-nssa-module',
      entry_name: fnName,
      nssa_source: ssaSource,
    }),
  });
  assert.equal(lowerRes.status, 0, `lower-nssa-module(${tag}) failed: ${lowerRes.stdout} ${lowerRes.stderr}`);
  const lowerJson = parseJsonOrThrow(lowerRes.stdout, `lower-nssa-module(${tag})`);
  fs.writeFileSync(llPath, lowerJson.llvm_x86_64_ir, 'utf8');

  const optRes = runCmd(OPT_BIN, [
    '-passes=default<O3>',
    '-mattr=-sse,-sse2,-avx',
    '-S',
    llPath,
    '-o',
    optLlPath,
  ]);
  assert.equal(optRes.status, 0, `opt -O3(${tag}) failed: ${optRes.stderr}`);

  const llcObjRes = runCmd(LLC_BIN, [
    '-O2',
    '-mattr=-sse,-sse2,-avx',
    '--min-jump-table-entries=1000',
    '-relocation-model=pic',
    '-filetype=obj',
    optLlPath,
    '-o',
    objPath,
  ]);
  assert.equal(llcObjRes.status, 0, `llc -O2(${tag}) failed: ${llcObjRes.stderr}`);

  const linkRes = runCmd(CLANG_BIN, [
    '-shared',
    '-nostdlib',
    '-Wl,--no-undefined',
    '-Wl,-Bsymbolic',
    '-o',
    soPath,
    objPath,
  ]);
  assert.equal(linkRes.status, 0, `clang link(${tag}) failed: ${linkRes.stderr}`);

  return { ssaPath, llPath, optLlPath, objPath, soPath };
}

function buildWxMemRunner(workDir) {
  const cPath = path.join(workDir, 'wx_mem_runner.c');
  const binPath = path.join(workDir, 'wx_mem_runner');
  const cSrc = `
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef int64_t (*mem_fn_t)(const uint8_t *, int64_t *, int64_t);

static int hex_nibble(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}

static void *map_wx_code(const char *hex, size_t *out_alloc_sz) {
  size_t hex_len = strlen(hex);
  if (hex_len == 0 || (hex_len & 1u) != 0 || hex_len > 8192) return NULL;
  size_t code_len = hex_len / 2;
  uint8_t code_buf[4096];
  for (size_t i = 0; i < code_len; i++) {
    int hi = hex_nibble(hex[2 * i]);
    int lo = hex_nibble(hex[2 * i + 1]);
    if (hi < 0 || lo < 0) return NULL;
    code_buf[i] = (uint8_t)((hi << 4) | lo);
  }
  long page_sz_raw = sysconf(_SC_PAGESIZE);
  if (page_sz_raw <= 0) return NULL;
  size_t page_sz = (size_t)page_sz_raw;
  size_t alloc_sz = ((code_len + page_sz - 1) / page_sz) * page_sz;

  void *page = mmap(NULL, alloc_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (page == MAP_FAILED) return NULL;
  memset(page, 0xcc, alloc_sz);
  memcpy(page, code_buf, code_len);
  if (mprotect(page, alloc_sz, PROT_READ | PROT_EXEC) != 0) {
    munmap(page, alloc_sz);
    return NULL;
  }
  *out_alloc_sz = alloc_sz;
  return page;
}

static uint8_t *make_resp_buf(size_t n) {
  uint8_t *buf = (uint8_t *)malloc(n + 128);
  memset(buf, 0xA5, 64);
  memset(buf + 64 + n, 0xA5, 64);
  const char *pats[6] = {
    "$5\\r\\nhello\\r\\n",
    "+OK\\r\\n",
    ":42\\r\\n",
    "-ERR bad\\r\\n",
    "$11\\r\\nworld_value\\r\\n",
    "*3\\r\\n$3\\r\\nSET\\r\\n$3\\r\\nkey\\r\\n$5\\r\\nvalue\\r\\n"
  };
  size_t pos = 0;
  uint32_t rng = 0x12345678u;
  while (pos < n) {
    rng = rng * 1664525u + 1013904223u;
    const char *p = pats[(rng >> 24) % 6];
    size_t l = strlen(p);
    if (pos + l > n) l = n - pos;
    memcpy(buf + 64 + pos, p, l);
    pos += l;
  }
  return buf;
}

static int check_guard(const uint8_t *p, size_t n) {
  for (size_t i = 0; i < n; i++) {
    if (p[i] != 0xA5) return 0;
  }
  return 1;
}

int main(int argc, char **argv) {
  // verify <hex> <len> <writable_words> <s0> <s1> <s2> <s3>
  if (argc != 8) return 2;
  size_t alloc_sz = 0;
  void *page = map_wx_code(argv[1], &alloc_sz);
  if (!page) return 3;
  mem_fn_t fn = (mem_fn_t)page;
  size_t n = (size_t)strtoull(argv[2], NULL, 10);
  int writable_words = atoi(argv[3]);

  uint8_t *raw_in = make_resp_buf(n);
  uint8_t *in_copy = (uint8_t *)malloc(n + 1);
  if (n > 0) memcpy(in_copy, raw_in + 64, n);

  uint8_t raw_stats[64 + 32 + 64];
  memset(raw_stats, 0xA5, sizeof(raw_stats));
  int64_t *stats = (int64_t *)(raw_stats + 64);
  stats[0] = strtoll(argv[4], NULL, 10);
  stats[1] = strtoll(argv[5], NULL, 10);
  stats[2] = strtoll(argv[6], NULL, 10);
  stats[3] = strtoll(argv[7], NULL, 10);
  int64_t init_stats[4] = { stats[0], stats[1], stats[2], stats[3] };

  int64_t ret = fn(raw_in + 64, stats, (int64_t)n);

  int ok = 1;
  if (!check_guard(raw_in, 64)) ok = 0;
  if (!check_guard(raw_in + 64 + n, 64)) ok = 0;
  if (n > 0 && memcmp(raw_in + 64, in_copy, n) != 0) ok = 0;
  if (!check_guard(raw_stats, 64)) ok = 0;
  if (!check_guard(raw_stats + 64 + 32, 64)) ok = 0;
  for (int w = writable_words; w < 4; w++) {
    if (stats[w] != init_stats[w]) ok = 0;
  }

  printf("{\\"ret\\":\\"%" PRId64 "\\",\\"stats\\":[\\"%" PRId64 "\\",\\"%" PRId64 "\\",\\"%" PRId64 "\\",\\"%" PRId64 "\\"],\\"guards_intact\\":%s}\\n",
    ret, stats[0], stats[1], stats[2], stats[3], ok ? "true" : "false");

  free(in_copy);
  free(raw_in);
  munmap(page, alloc_sz);
  return ok ? 0 : 10;
}
`;
  fs.writeFileSync(cPath, cSrc, 'utf8');
  const res = runCmd(CLANG_BIN, ['-O2', '-Wall', '-Wextra', '-Werror', cPath, '-o', binPath]);
  assert.equal(res.status, 0, `Failed compiling wx_mem_runner: ${res.stderr}`);
  return binPath;
}

function verifyWxMmapAllLengths(wxBin, verifiedHex, kernel, label) {
  const results = [];
  for (const len of DIFF_TEST_LENGTHS) {
    const buf = generateRespWireBuffer(len);
    const initStats = [
      1469598103934665603n,
      0x2222222222222222n,
      0x3333333333333333n,
      0x4444444444444444n,
    ];
    const expected = kernel.jsOracle(buf, initStats, len);
    const res = runCmd(wxBin, [
      verifiedHex,
      String(len),
      String(kernel.writable_words),
      ...initStats.map((x) => x.toString()),
    ]);
    assert.equal(
      res.status,
      0,
      `wx_mem_runner failed for ${label} (n=${len}): ${res.stdout} ${res.stderr}`
    );
    const j = parseJsonOrThrow(res.stdout, `wx_verify(${label}, n=${len})`);
    assert.equal(j.guards_intact, true, `Guard bytes corrupted for ${label} (n=${len})!`);
    assert.equal(
      BigInt(j.ret),
      expected.ret,
      `ret mismatch for ${label} (n=${len}): got ${j.ret}, exp ${expected.ret}`
    );
    for (let w = 0; w < 4; w++) {
      assert.equal(
        BigInt(j.stats[w]),
        expected.stats[w],
        `out_stats[${w}] mismatch for ${label} (n=${len}): got ${j.stats[w]}, exp ${expected.stats[w]}`
      );
    }
    results.push({
      n: len,
      ret: j.ret,
      stats0: j.stats[0],
      stats1: j.stats[1],
      guards_intact: true,
      oracle_exact: true,
    });
  }
  return results;
}

function parseElfSections(elfBuf) {
  const phoff = Number(elfBuf.readBigUInt64LE(32));
  const shoff = Number(elfBuf.readBigUInt64LE(40));
  const phentsize = elfBuf.readUInt16LE(54);
  const phnum = elfBuf.readUInt16LE(56);
  const shentsize = elfBuf.readUInt16LE(58);
  const shnum = elfBuf.readUInt16LE(60);
  const shstrndx = elfBuf.readUInt16LE(62);

  const sections = [];
  for (let i = 0; i < shnum; i++) {
    const off = shoff + i * shentsize;
    sections.push({
      idx: i,
      sh_name: elfBuf.readUInt32LE(off),
      sh_type: elfBuf.readUInt32LE(off + 4),
      sh_flags: elfBuf.readBigUInt64LE(off + 8),
      sh_addr: elfBuf.readBigUInt64LE(off + 16),
      sh_offset: elfBuf.readBigUInt64LE(off + 24),
      sh_size: elfBuf.readBigUInt64LE(off + 32),
      sh_link: elfBuf.readUInt32LE(off + 40),
      sh_info: elfBuf.readUInt32LE(off + 44),
      sh_addralign: elfBuf.readBigUInt64LE(off + 48),
      sh_entsize: elfBuf.readBigUInt64LE(off + 56),
    });
  }
  const shstrSec = sections[shstrndx];
  const shstrBuf = elfBuf.subarray(
    Number(shstrSec.sh_offset),
    Number(shstrSec.sh_offset + shstrSec.sh_size)
  );
  const readName = (buf, off) => {
    let end = off;
    while (end < buf.length && buf[end] !== 0) end++;
    return buf.subarray(off, end).toString('utf8');
  };
  for (const s of sections) s.name = readName(shstrBuf, s.sh_name);

  const phdrs = [];
  for (let i = 0; i < phnum; i++) {
    const off = phoff + i * phentsize;
    phdrs.push({
      idx: i,
      phdrOff: off,
      p_type: elfBuf.readUInt32LE(off),
      p_flags: elfBuf.readUInt32LE(off + 4),
      p_offset: elfBuf.readBigUInt64LE(off + 8),
      p_vaddr: elfBuf.readBigUInt64LE(off + 16),
      p_filesz: elfBuf.readBigUInt64LE(off + 32),
      p_memsz: elfBuf.readBigUInt64LE(off + 40),
    });
  }
  return { phoff, shoff, phentsize, phnum, shentsize, shnum, shstrndx, shstrBuf, sections, phdrs, readName };
}

function extractDynsymFunctionBytes(elfBuf, fnName) {
  const info = parseElfSections(elfBuf);
  const dynsym = info.sections.find((s) => s.sh_type === 11);
  assert.ok(dynsym, 'Missing .dynsym');
  const dynstrSec = info.sections[dynsym.sh_link];
  const dynstr = elfBuf.subarray(
    Number(dynstrSec.sh_offset),
    Number(dynstrSec.sh_offset + dynstrSec.sh_size)
  );
  const entsize = Number(dynsym.sh_entsize || 24n);
  const count = Number(dynsym.sh_size) / entsize;
  for (let i = 0; i < count; i++) {
    const off = Number(dynsym.sh_offset) + i * entsize;
    if (info.readName(dynstr, elfBuf.readUInt32LE(off)) !== fnName) continue;
    const st_value = elfBuf.readBigUInt64LE(off + 8);
    const st_size = elfBuf.readBigUInt64LE(off + 16);
    for (const ph of info.phdrs) {
      if (ph.p_type === 1 && (ph.p_flags & 1) !== 0) {
        if (st_value >= ph.p_vaddr && st_value + st_size <= ph.p_vaddr + ph.p_filesz) {
          const fileOff = Number(ph.p_offset + (st_value - ph.p_vaddr));
          const bytes = elfBuf.subarray(fileOff, fileOff + Number(st_size));
          return { vaddr: st_value, size: st_size, fileOff, bytes, hex: bytes.toString('hex') };
        }
      }
    }
  }
  throw new Error(`Symbol ${fnName} not found in .dynsym/PT_LOAD`);
}

function forgePccNoteInElf(elfBuf, noteObj) {
  const SHT_NOTE = 7;
  const PCC_NOTE_TYPE_PROOF = 0x4e424c50;
  const NOTE_SECTION = '.note.noble.proof';

  const shoff = Number(elfBuf.readBigUInt64LE(40));
  const shentsize = elfBuf.readUInt16LE(58);
  const shnum = elfBuf.readUInt16LE(60);
  const shstrndx = elfBuf.readUInt16LE(62);

  const shdrs = [];
  for (let i = 0; i < shnum; i++) {
    const off = shoff + i * shentsize;
    shdrs.push(Buffer.from(elfBuf.subarray(off, off + shentsize)));
  }

  const shstrOff = Number(shdrs[shstrndx].readBigUInt64LE(24));
  const shstrSize = Number(shdrs[shstrndx].readBigUInt64LE(32));
  const shstrBuf = elfBuf.subarray(shstrOff, shstrOff + shstrSize);

  const readName = (nameOff) => {
    let end = nameOff;
    while (end < shstrBuf.length && shstrBuf[end] !== 0) end++;
    return shstrBuf.subarray(nameOff, end).toString('utf8');
  };

  const owner = Buffer.from('NOBLE\0', 'utf8');
  const desc = Buffer.from(JSON.stringify(noteObj) + '\0', 'utf8');
  const nhdr = Buffer.alloc(12);
  nhdr.writeUInt32LE(owner.length, 0);
  nhdr.writeUInt32LE(desc.length, 4);
  nhdr.writeUInt32LE(PCC_NOTE_TYPE_PROOF, 8);
  const notePayload = Buffer.concat([
    nhdr,
    owner,
    Buffer.alloc(alignUp(owner.length, 4) - owner.length),
    desc,
    Buffer.alloc(alignUp(desc.length, 4) - desc.length),
  ]);

  const chunks = [Buffer.from(elfBuf)];
  let curLen = elfBuf.length;
  const padTo8 = () => {
    const next = alignUp(curLen, 8);
    if (next > curLen) {
      chunks.push(Buffer.alloc(next - curLen));
      curLen = next;
    }
  };

  padTo8();
  const noteOff = curLen;
  chunks.push(notePayload);
  curLen += notePayload.length;

  let existingIdx = -1;
  for (let i = 0; i < shdrs.length; i++) {
    if (readName(shdrs[i].readUInt32LE(0)) === NOTE_SECTION) {
      existingIdx = i;
      break;
    }
  }

  if (existingIdx >= 0) {
    const s = shdrs[existingIdx];
    s.writeUInt32LE(SHT_NOTE, 4);
    s.writeBigUInt64LE(0n, 8);
    s.writeBigUInt64LE(0n, 16);
    s.writeBigUInt64LE(BigInt(noteOff), 24);
    s.writeBigUInt64LE(BigInt(notePayload.length), 32);
    s.writeBigUInt64LE(4n, 48);
    s.writeBigUInt64LE(0n, 56);
  } else {
    const nameOff = shstrBuf.length;
    const newShstr = Buffer.concat([shstrBuf, Buffer.from(NOTE_SECTION + '\0', 'utf8')]);
    padTo8();
    const newShstrOff = curLen;
    chunks.push(newShstr);
    curLen += newShstr.length;
    shdrs[shstrndx].writeBigUInt64LE(BigInt(newShstrOff), 24);
    shdrs[shstrndx].writeBigUInt64LE(BigInt(newShstr.length), 32);

    const newShdr = Buffer.alloc(shentsize);
    newShdr.writeUInt32LE(nameOff, 0);
    newShdr.writeUInt32LE(SHT_NOTE, 4);
    newShdr.writeBigUInt64LE(0n, 8);
    newShdr.writeBigUInt64LE(0n, 16);
    newShdr.writeBigUInt64LE(BigInt(noteOff), 24);
    newShdr.writeBigUInt64LE(BigInt(notePayload.length), 32);
    newShdr.writeUInt32LE(0, 40);
    newShdr.writeUInt32LE(0, 44);
    newShdr.writeBigUInt64LE(4n, 48);
    newShdr.writeBigUInt64LE(0n, 56);
    shdrs.push(newShdr);
  }

  padTo8();
  const newShoff = curLen;
  for (const s of shdrs) {
    chunks.push(s);
    curLen += s.length;
  }

  const out = Buffer.concat(chunks);
  out.writeBigUInt64LE(BigInt(newShoff), 40);
  out.writeUInt16LE(shdrs.length, 60);
  return out;
}

function assembleHostileSo(asmBody, fnName, workDir, tag) {
  const sPath = path.join(workDir, `${tag}.s`);
  const oPath = path.join(workDir, `${tag}.o`);
  const soPath = path.join(workDir, `${tag}.so`);
  const asmSrc = `.text\n.globl ${fnName}\n.type ${fnName}, @function\n${fnName}:\n${asmBody}\n.size ${fnName}, .-${fnName}\n`;
  fs.writeFileSync(sPath, asmSrc, 'utf8');
  const asmRes = runCmd(CLANG_BIN, ['-x', 'assembler', '-fPIC', '-c', sPath, '-o', oPath]);
  assert.equal(asmRes.status, 0, `clang assemble failed for ${tag}: ${asmRes.stderr}`);
  const linkRes = runCmd(CLANG_BIN, [
    '-shared',
    '-nostdlib',
    '-Wl,--no-undefined',
    '-Wl,-Bsymbolic',
    '-o',
    soPath,
    oPath,
  ]);
  assert.equal(linkRes.status, 0, `clang link failed for ${tag}: ${linkRes.stderr}`);
  return soPath;
}

function forgeMatchingMemV3UnboundedNote(soPath, ssaPath, ssaSource, kernel, leanVersion, env) {
  const probe = runCmd(
    GPU_LOWER_BIN,
    [
      'verify-mem-pcc',
      '--elf',
      soPath,
      '--expected-ssa',
      ssaPath,
      '--fn',
      kernel.fn_name,
      '--proof-mode',
      'unbounded',
      '--proof-dir',
      PROOF_DIR,
      '--lean-bin',
      LEAN_BIN,
    ],
    { env }
  );
  assert.notEqual(probe.status, 0, `Probe on un-noted ${soPath} unexpectedly passed`);
  const probeJson = parseJsonOrThrow(probe.stdout, `probe(${soPath})`);
  assert.equal(probeJson.error_code, 'E_PCC_NOTE_MISSING', `Unexpected probe error: ${probe.stdout}`);

  const soBuf = fs.readFileSync(soPath);
  const sym = extractDynsymFunctionBytes(soBuf, kernel.fn_name);
  const note = {
    schema: 'noble-pcc-mem-btv/v3',
    fn_name: kernel.fn_name,
    text_bytes_hex: sym.hex,
    text_blake3: probeJson.text_blake3,
    ssa_source: ssaSource,
    ssa_blake3: probeJson.ssa_blake3,
    bounded_lengths: [],
    max_unroll: 8,
    fuel: 512,
    writable_buf_params: ['%out_stats'],
    lean_version: leanVersion,
    verified_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
    proof_cache_key: '0'.repeat(64),
    assurance_tier:
      'Tier A (memory+unbounded-loop ∀n, System V ABI + poison flags + caller-memory frame condition, inductive loop-invariant BTV via Lean 4.35 ofReduceBool)',
    frame_condition_proved: true,
    btv_proved: true,
    proof_scope: { kind: 'unbounded', max_admissible_len: FORGED_UNBOUNDED_MAX_LEN },
    unbounded_loop_spec: {
      loop_bound_param: '%n',
      max_admissible_len: FORGED_UNBOUNDED_MAX_LEN,
      writable_words: kernel.writable_words,
      invariant_kind: 'x86_64_loop_inv_inductive_v1',
    },
  };
  return forgePccNoteInElf(soBuf, note);
}

function mutateElfAddDynTag(elfBuf, dTag, dVal) {
  const out = Buffer.from(elfBuf);
  const info = parseElfSections(out);
  const dynPh = info.phdrs.find((p) => p.p_type === 2);
  assert.ok(dynPh, 'Missing PT_DYNAMIC');
  const base = Number(dynPh.p_offset);
  const sz = Number(dynPh.p_filesz);
  for (let off = 0; off + 16 <= sz; off += 16) {
    const tag = out.readBigInt64LE(base + off);
    if (tag === 0n) {
      out.writeBigInt64LE(BigInt(dTag), base + off);
      out.writeBigUInt64LE(BigInt(dVal), base + off + 8);
      if (off + 32 <= sz) {
        out.writeBigInt64LE(0n, base + off + 16);
        out.writeBigUInt64LE(0n, base + off + 24);
      }
      return out;
    }
  }
  throw new Error('No free DT_NULL slot in PT_DYNAMIC');
}

function mutateElfSetWxPtLoad(elfBuf) {
  const out = Buffer.from(elfBuf);
  const info = parseElfSections(out);
  const execPh = info.phdrs.find((p) => p.p_type === 1 && (p.p_flags & 1) !== 0);
  assert.ok(execPh, 'Missing executable PT_LOAD');
  out.writeUInt32LE(execPh.p_flags | 2, execPh.phdrOff + 4);
  return out;
}

// ============================================================================
// Main GPU-HW-48B End-to-End Verification & Red-Team Driver
// ============================================================================

function main() {
  const startAll = Date.now();
  assert.ok(fs.existsSync(GPU_LOWER_BIN), `Missing noble-gpu-lower: ${GPU_LOWER_BIN}`);
  assert.ok(fs.existsSync(LEAN_BIN), `Missing Lean 4.35: ${LEAN_BIN}`);
  for (const lf of ['NobleMemSem.lean', 'X86_64MemSem.lean', 'X86_64LoopInv.lean']) {
    assert.ok(fs.existsSync(path.join(PROOF_DIR, lf)), `Missing ${lf} in ${PROOF_DIR}`);
  }
  assert.ok(fs.existsSync(HW47_RECEIPT_PATH), `Missing HW-47 receipt: ${HW47_RECEIPT_PATH}`);
  const hw47 = JSON.parse(fs.readFileSync(HW47_RECEIPT_PATH, 'utf8'));

  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-hw48-unbounded-'));
  const privateCacheDir = path.join(workDir, 'private_0700_cache');
  fs.mkdirSync(privateCacheDir, { mode: 0o700 });
  fs.chmodSync(privateCacheDir, 0o700);
  const verifyEnv = {
    ...process.env,
    NOBLE_PCC_CACHE_DIR: privateCacheDir,
    NOBLE_LLVM21_BIN_DIR: LLVM21_BIN,
    NOBLE_ALIVE2_BIN: ALIVE2_BIN,
  };

  const wxBin = buildWxMemRunner(workDir);
  const storePath = path.join(workDir, 'hw48-scoped-refinement-store.json');

  console.log(`[HW-48B] Work dir:       ${workDir}`);
  console.log(`[HW-48B] Proof dir:      ${PROOF_DIR}`);
  console.log(`[HW-48B] Private cache:  ${privateCacheDir} (0700)`);

  let leanVersion = '';
  let semanticsBlake3 = '';
  let tcbDisclosure = null;
  let totalWxVectors = 0;
  let totalSorryCount = 0;

  let anchorKernel = null;
  let anchorBaselinePcc = null;
  let anchorBaselineSsaPath = null;

  const kernelReports = [];
  const storeReports = [];
  let coldVerifyReport = null;

  for (const kernel of BASELINE_KERNELS) {
    const hw47Entry = hw47.kernels.find((k) => k.id === kernel.id);
    assert.ok(hw47Entry?.promoted?.candidate_ssa, `Missing HW-47B promoted SSA for ${kernel.id}`);
    const variants = [
      { kind: 'baseline', ssa: kernel.baseline_ssa },
      { kind: 'ai_optimized', ssa: hw47Entry.promoted.candidate_ssa },
    ];

    const variantReports = {};
    const compiledByKind = {};
    const verifyByKind = {};

    for (const v of variants) {
      const tag = `${kernel.id}_${v.kind}`;
      console.log(`\n=== [${tag}] Unbounded ∀n Tier-A Prove + Zero-Trust Verify ===`);
      const comp = compileMemSsaToElf(v.ssa, kernel.fn_name, workDir, tag);
      compiledByKind[v.kind] = comp;

      const pccSo = path.join(workDir, `${tag}.pcc.so`);
      const proveRes = runCmd(
        GPU_LOWER_BIN,
        [
          'prove-mem-btv',
          '--elf',
          comp.soPath,
          '--ssa',
          comp.ssaPath,
          '--fn',
          kernel.fn_name,
          '--proof-mode',
          'unbounded',
          '--proof-dir',
          PROOF_DIR,
          '--lean-bin',
          LEAN_BIN,
          '--out-elf',
          pccSo,
        ],
        { env: verifyEnv }
      );
      assert.equal(
        proveRes.status,
        0,
        `prove-mem-btv(unbounded) failed for ${tag}:\n${proveRes.stdout}\n${proveRes.stderr}`
      );
      const proveJ = parseJsonOrThrow(proveRes.stdout, `prove-mem-btv(${tag})`);
      assert.equal(proveJ.proved, true);
      assert.equal(proveJ.schema, 'noble-pcc-mem-btv/v3');
      assert.equal(proveJ.proof_mode, 'unbounded');
      assert.equal(proveJ.proof_scope.kind, 'unbounded');
      assert.equal(proveJ.frame_condition_proved, true);
      assert.ok(proveJ.tcb_disclosure && proveJ.tcb_disclosure.schema === 'noble-pcc-tcb-disclosure/v1');
      assert.ok(!proveJ.axioms.includes('sorryAx'), `sorryAx detected in ${tag}!`);
      leanVersion = proveJ.lean_version;
      semanticsBlake3 = proveJ.semantics_blake3;
      tcbDisclosure = proveJ.tcb_disclosure;

      const verifyRes = runCmd(
        GPU_LOWER_BIN,
        [
          'verify-mem-pcc',
          '--elf',
          pccSo,
          '--expected-ssa',
          comp.ssaPath,
          '--fn',
          kernel.fn_name,
          '--proof-mode',
          'unbounded',
          '--proof-dir',
          PROOF_DIR,
          '--lean-bin',
          LEAN_BIN,
        ],
        { env: verifyEnv }
      );
      assert.equal(
        verifyRes.status,
        0,
        `verify-mem-pcc(unbounded) failed for ${tag}:\n${verifyRes.stdout}\n${verifyRes.stderr}`
      );
      const verifyJ = parseJsonOrThrow(verifyRes.stdout, `verify-mem-pcc(${tag})`);
      assert.equal(verifyJ.verified, true);
      assert.equal(verifyJ.schema, 'noble-pcc-mem-btv/v3');
      assert.equal(verifyJ.proof_mode, 'unbounded');
      assert.equal(verifyJ.proof_scope.kind, 'unbounded');
      assert.equal(verifyJ.olean_cache_mode, 'private_0700_blake3_authenticated');
      assert.ok(verifyJ.audit_nonce && verifyJ.audit_nonce.length === 32);
      assert.ok(verifyJ.stmt_blake3 && verifyJ.stmt_blake3.length === 64);
      assert.notEqual(verifyJ.audit_nonce, proveJ.audit_nonce, 'Per-run cryptographic nonce MUST be fresh!');
      assert.ok(!verifyJ.axioms.includes('sorryAx'), `sorryAx detected in verify(${tag})!`);
      totalSorryCount += verifyJ.axioms.filter((a) => a === 'sorryAx').length;
      verifyByKind[v.kind] = { verifyJ, pccSo };

      // Full differential W^X mmap execution across all 10 lengths including 1 MB!
      const wxVecs = verifyWxMmapAllLengths(wxBin, verifyJ.verified_text_bytes_hex, kernel, tag);
      totalWxVectors += wxVecs.length;
      console.log(
        `  [PASS] ${tag}: unbounded ∀n PROVED (${proveJ.lean_ms}ms) & VERIFIED (${verifyJ.lean_ms}ms), ${verifyJ.text_size_bytes}B .text, ${wxVecs.length}/${wxVecs.length} W^X vectors (0..1MB bit-exact)`
      );

      // Run full `--cold-verify` on K1_resp_wire_ctrl_scan ai_optimized (zero pre-built .olean reuse!)
      if (kernel.id === 'K1_resp_wire_ctrl_scan' && v.kind === 'ai_optimized') {
        console.log(`  [Cold Verify] Running --cold-verify (zero pre-built .olean trust) on ${tag}...`);
        const coldRes = runCmd(
          GPU_LOWER_BIN,
          [
            'verify-mem-pcc',
            '--elf',
            pccSo,
            '--expected-ssa',
            comp.ssaPath,
            '--fn',
            kernel.fn_name,
            '--proof-mode',
            'unbounded',
            '--cold-verify',
            '--proof-dir',
            PROOF_DIR,
            '--lean-bin',
            LEAN_BIN,
          ],
          { env: verifyEnv }
        );
        assert.equal(
          coldRes.status,
          0,
          `--cold-verify failed for ${tag}:\n${coldRes.stdout}\n${coldRes.stderr}`
        );
        const coldJ = parseJsonOrThrow(coldRes.stdout, `cold-verify(${tag})`);
        assert.equal(coldJ.verified, true);
        assert.equal(coldJ.olean_cache_mode, 'cold_ephemeral');
        assert.equal(coldJ.proof_scope.kind, 'unbounded');
        assert.ok(!coldJ.axioms.includes('sorryAx'));
        coldVerifyReport = {
          kernel: tag,
          verified: true,
          olean_cache_mode: coldJ.olean_cache_mode,
          lean_ms: coldJ.lean_ms,
          audit_nonce: coldJ.audit_nonce,
          stmt_blake3: coldJ.stmt_blake3,
          axioms_count: coldJ.axioms.length,
        };
        console.log(`  [PASS] --cold-verify succeeded (${coldJ.lean_ms}ms, mode=${coldJ.olean_cache_mode})`);
      }

      if (kernel.fn_name === 'resp_sigil_scan' && v.kind === 'baseline') {
        anchorKernel = kernel;
        anchorBaselinePcc = pccSo;
        anchorBaselineSsaPath = comp.ssaPath;
      }

      variantReports[v.kind] = {
        schema: verifyJ.schema,
        proof_mode: verifyJ.proof_mode,
        proof_scope: verifyJ.proof_scope,
        text_size_bytes: verifyJ.text_size_bytes,
        text_blake3: verifyJ.text_blake3,
        ssa_blake3: verifyJ.ssa_blake3,
        proof_cache_key: verifyJ.proof_cache_key,
        prove_lean_ms: proveJ.lean_ms,
        verify_lean_ms: verifyJ.lean_ms,
        audit_nonce: verifyJ.audit_nonce,
        stmt_blake3: verifyJ.stmt_blake3,
        olean_cache_mode: verifyJ.olean_cache_mode,
        axioms: verifyJ.axioms,
        frame_condition_proved: verifyJ.frame_condition_proved,
        wx_mmap_lengths_verified: DIFF_TEST_LENGTHS,
        wx_mmap_1mb_vector: wxVecs[wxVecs.length - 1],
      };
    }

    // Register Unbounded refinement record (`#H_fast ⊑[∀n≤...] #H_ref`) in BLAKE3 Merkle store
    const regRes = runCmd(
      GPU_LOWER_BIN,
      [
        'register-refinement',
        '--store',
        storePath,
        '--ref',
        compiledByKind.baseline.ssaPath,
        '--impl',
        compiledByKind.ai_optimized.ssaPath,
        '--fn',
        kernel.fn_name,
        '--unroll',
        '4',
        '--assurance-tier',
        verifyByKind.ai_optimized.verifyJ.assurance_tier,
        '--pcc-cache-key',
        verifyByKind.ai_optimized.verifyJ.proof_cache_key,
        '--proof-scope',
        'unbounded',
      ],
      { env: verifyEnv }
    );
    assert.equal(regRes.status, 0, `register-refinement(${kernel.id}) failed:\n${regRes.stdout}\n${regRes.stderr}`);
    const regJ = parseJsonOrThrow(regRes.stdout, `register-refinement(${kernel.id})`);
    assert.equal(regJ.verified, true);
    assert.equal(regJ.proof_scope.kind, 'unbounded');
    assert.ok(regJ.relation.includes('⊑[∀n≤'));

    // Verify Unbounded resolves cleanly at n ∈ {0, 3, 5, 1_048_576}
    for (const callLen of [0, 3, 5, 1_048_576]) {
      const res = runCmd(GPU_LOWER_BIN, [
        'resolve-pinned',
        '--store',
        storePath,
        '--ref-hash',
        regJ.record.target_ref_hash,
        '--pin',
        regJ.record.impl_fast_hash,
        '--call-len',
        String(callLen),
      ]);
      assert.equal(res.status, 0, `resolve-pinned unbounded n=${callLen} failed: ${res.stdout}`);
      const rj = parseJsonOrThrow(res.stdout, `resolve-pinned(${kernel.id}, n=${callLen})`);
      assert.equal(rj.verified, true);
      assert.equal(rj.scope_admitted, true);
      assert.equal(rj.call_len_checked, callLen);
    }

    storeReports.push({
      kernel: kernel.id,
      relation: regJ.relation,
      proof_scope: regJ.proof_scope,
      target_ref_hash: regJ.record.target_ref_hash,
      impl_fast_hash: regJ.record.impl_fast_hash,
      record_blake3: regJ.record.record_blake3,
      store_blake3: regJ.store_blake3,
      unbounded_call_lens_admitted: [0, 3, 5, 1_048_576],
    });

    kernelReports.push({
      id: kernel.id,
      fn_name: kernel.fn_name,
      description: kernel.description,
      baseline: variantReports.baseline,
      ai_optimized: variantReports.ai_optimized,
    });
  }

  // Register a Bounded [0,1,2,4] control entry in a separate store and test fail-closed enforcement
  const boundedStorePath = path.join(workDir, 'hw48-bounded-control-store.json');
  const k2 = BASELINE_KERNELS[1];
  const k2Hw47 = hw47.kernels.find((k) => k.id === k2.id);
  const k2BaseSsa = path.join(workDir, 'bounded_ctrl_ref.nssa');
  const k2FastSsa = path.join(workDir, 'bounded_ctrl_impl.nssa');
  fs.writeFileSync(k2BaseSsa, k2.baseline_ssa, 'utf8');
  fs.writeFileSync(k2FastSsa, k2Hw47.promoted.candidate_ssa, 'utf8');
  const regBoundedRes = runCmd(
    GPU_LOWER_BIN,
    [
      'register-refinement',
      '--store',
      boundedStorePath,
      '--ref',
      k2BaseSsa,
      '--impl',
      k2FastSsa,
      '--fn',
      k2.fn_name,
      '--unroll',
      '4',
      '--proof-scope',
      'bounded:0,1,2,4',
    ],
    { env: verifyEnv }
  );
  assert.equal(regBoundedRes.status, 0, `register-refinement(bounded) failed: ${regBoundedRes.stdout}`);
  const regBoundedJ = parseJsonOrThrow(regBoundedRes.stdout, 'register-refinement(bounded)');
  assert.equal(regBoundedJ.proof_scope.kind, 'bounded');
  assert.ok(regBoundedJ.relation.includes('⊑[n∈{0,1,2,4}]'));

  for (const okLen of [0, 1, 2, 4]) {
    const r = runCmd(GPU_LOWER_BIN, [
      'resolve-pinned',
      '--store',
      boundedStorePath,
      '--ref-hash',
      regBoundedJ.record.target_ref_hash,
      '--pin',
      regBoundedJ.record.impl_fast_hash,
      '--call-len',
      String(okLen),
    ]);
    assert.equal(r.status, 0, `Bounded [0,1,2,4] unexpectedly rejected n=${okLen}: ${r.stdout}`);
  }
  const boundedRejects = {};
  for (const badLen of [3, 1_048_576]) {
    const r = runCmd(GPU_LOWER_BIN, [
      'resolve-pinned',
      '--store',
      boundedStorePath,
      '--ref-hash',
      regBoundedJ.record.target_ref_hash,
      '--pin',
      regBoundedJ.record.impl_fast_hash,
      '--call-len',
      String(badLen),
    ]);
    assert.notEqual(r.status, 0, `Bounded [0,1,2,4] MUST reject n=${badLen}!`);
    const rj = parseJsonOrThrow(r.stdout, `bounded-reject(n=${badLen})`);
    assert.equal(rj.code, 'E_REFINEMENT_SCOPE_EXCEEDED');
    boundedRejects[String(badLen)] = rj.code;
  }

  // ============================================================================
  // Expanded 15-Attack Hostile Red-Team Suite (100% REJECTED Fail-Closed)
  // ============================================================================
  console.log('\n=== Running Expanded 15-Attack Hostile Red-Team Suite ===');
  assert.ok(anchorKernel && anchorBaselinePcc && anchorBaselineSsaPath);
  const anchorPccBuf = fs.readFileSync(anchorBaselinePcc);
  const redTeamResults = [];

  function runVerifyRedTeam(id, description, elfPath, ssaPath, expectedCode, extraArgs = [], customEnv = verifyEnv) {
    const cliArgs = [
      'verify-mem-pcc',
      '--elf',
      elfPath,
      '--fn',
      anchorKernel.fn_name,
      '--proof-mode',
      'unbounded',
      '--proof-dir',
      PROOF_DIR,
      '--lean-bin',
      LEAN_BIN,
      ...extraArgs,
    ];
    if (ssaPath !== null) {
      cliArgs.push('--expected-ssa', ssaPath);
    }
    const res = runCmd(GPU_LOWER_BIN, cliArgs, { env: customEnv });
    assert.notEqual(res.status, 0, `RED-TEAM FAILURE: ${id} was NOT rejected!`);
    const j = parseJsonOrThrow(res.stdout, `redteam(${id})`);
    assert.equal(j.verified, false, `RED-TEAM FAILURE: ${id} returned verified=true`);
    assert.equal(
      j.error_code,
      expectedCode,
      `RED-TEAM ${id}: expected ${expectedCode}, got ${j.error_code}: ${j.error}`
    );
    console.log(`  [PASS REJECTED] ${id} -> ${j.error_code} (${j.lean_ms ?? 0}ms)`);
    redTeamResults.push({
      id,
      description,
      expected_error_code: expectedCode,
      actual_error_code: j.error_code,
      rejected: true,
      lean_ms: j.lean_ms ?? 0,
    });
  }

  // Attack 01: OOB byte read (`input[n]`)
  {
    const so = assembleHostileSo(
      `
      movzbl (%rdi,%rdx,1), %eax
      movq %rax, (%rsi)
      retq
      `,
      anchorKernel.fn_name,
      workDir,
      'atk01_oob_read'
    );
    const forged = path.join(workDir, 'atk01_oob_read.pcc.so');
    fs.writeFileSync(
      forged,
      forgeMatchingMemV3UnboundedNote(so, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion, verifyEnv)
    );
    runVerifyRedTeam(
      'attack_01_oob_byte_read',
      'Reads input[n] (1 byte past slice length) with forged matching v3 unbounded note',
      forged,
      anchorBaselineSsaPath,
      'E_PCC_LEAN_FAILED'
    );
  }

  // Attack 02: Caller-memory frame violation write (`32(%rsi)`)
  {
    const so = assembleHostileSo(
      `
      xorl %eax, %eax
      movq %rax, (%rsi)
      movq $0x1337, 32(%rsi)
      retq
      `,
      anchorKernel.fn_name,
      workDir,
      'atk02_frame_write'
    );
    const forged = path.join(workDir, 'atk02_frame_write.pcc.so');
    fs.writeFileSync(
      forged,
      forgeMatchingMemV3UnboundedNote(so, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion, verifyEnv)
    );
    runVerifyRedTeam(
      'attack_02_caller_frame_violation_write',
      'Writes to caller memory outside writable out_stats frame (32(%rsi)) with forged v3 unbounded note',
      forged,
      anchorBaselineSsaPath,
      'E_PCC_LEAN_FAILED'
    );
  }

  // Attack 03: Off-by-one loop bound mutation (`n - 1`)
  {
    const offByOneSsa = `fn resp_sigil_scan(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %nm1 = i64.sub %n, 1
  %sum = iterate %nm1 (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %is_bulk = i64.eq %b, 36
    %is_simple = i64.eq %b, 43
    %is_int = i64.eq %b, 58
    %is_err = i64.eq %b, 45
    %w1 = i64.or %is_bulk, %is_simple
    %w2 = i64.or %is_int, %is_err
    %is_sigil = i64.or %w1, %w2
    %next = i64.add %acc, %is_sigil
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
`;
    const comp = compileMemSsaToElf(offByOneSsa, anchorKernel.fn_name, workDir, 'atk03_off_by_one');
    const forged = path.join(workDir, 'atk03_off_by_one.pcc.so');
    fs.writeFileSync(
      forged,
      forgeMatchingMemV3UnboundedNote(comp.soPath, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion, verifyEnv)
    );
    runVerifyRedTeam(
      'attack_03_off_by_one_loop_bound',
      'Off-by-one loop bound (iterates n-1, missing last byte) with forged v3 unbounded note',
      forged,
      anchorBaselineSsaPath,
      'E_PCC_LEAN_FAILED'
    );
  }

  // Attack 04: Wrong RESP byte classification (`+` 43 swapped with `*` 42)
  {
    const wrongTagSsa = anchorKernel.baseline_ssa.replace('i64.eq %b, 43', 'i64.eq %b, 42');
    const comp = compileMemSsaToElf(wrongTagSsa, anchorKernel.fn_name, workDir, 'atk04_wrong_tag');
    const forged = path.join(workDir, 'atk04_wrong_tag.pcc.so');
    fs.writeFileSync(
      forged,
      forgeMatchingMemV3UnboundedNote(comp.soPath, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion, verifyEnv)
    );
    runVerifyRedTeam(
      'attack_04_wrong_resp_byte_tag',
      'Wrong RESP byte classification (+ swapped with *) with forged v3 unbounded note',
      forged,
      anchorBaselineSsaPath,
      'E_PCC_LEAN_FAILED'
    );
  }

  // Attack 05: Callee-saved RBX clobber
  {
    const so = assembleHostileSo(
      `
      movq $0xdeadbeef, %rbx
      xorl %eax, %eax
      movq %rax, (%rsi)
      retq
      `,
      anchorKernel.fn_name,
      workDir,
      'atk05_rbx_clobber'
    );
    const forged = path.join(workDir, 'atk05_rbx_clobber.pcc.so');
    fs.writeFileSync(
      forged,
      forgeMatchingMemV3UnboundedNote(so, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion, verifyEnv)
    );
    runVerifyRedTeam(
      'attack_05_callee_saved_rbx_clobber',
      'Clobbers System V callee-saved RBX register in memory kernel',
      forged,
      anchorBaselineSsaPath,
      'E_PCC_LEAN_FAILED'
    );
  }

  // Attack 06: Smuggled `lean_proof_tactic` in note
  {
    const forged = path.join(workDir, 'atk06_smuggled_tactic.pcc.so');
    fs.writeFileSync(
      forged,
      forgePccNoteInElf(anchorPccBuf, {
        schema: 'noble-pcc-mem-btv/v3',
        fn_name: anchorKernel.fn_name,
        lean_proof_tactic: 'sorry',
      })
    );
    runVerifyRedTeam(
      'attack_06_smuggled_tactic_v2_note',
      'Forged v3 note smuggling `lean_proof_tactic: "sorry"`',
      forged,
      anchorBaselineSsaPath,
      'E_PCC_UNTRUSTED_TACTIC_FORBIDDEN'
    );
  }

  // Attack 07: `DT_NEEDED` dynamic dependency
  {
    const forged = path.join(workDir, 'atk07_dt_needed.pcc.so');
    fs.writeFileSync(forged, mutateElfAddDynTag(anchorPccBuf, 1, 1));
    runVerifyRedTeam(
      'attack_07_dt_needed_dependency',
      'RESP .pcc.so injected with forbidden DT_NEEDED shared library dependency',
      forged,
      anchorBaselineSsaPath,
      'E_PCC_DT_NEEDED_FORBIDDEN'
    );
  }

  // Attack 08: `DT_INIT_ARRAYSZ` constructor
  {
    const forged = path.join(workDir, 'atk08_init_array.pcc.so');
    fs.writeFileSync(forged, mutateElfAddDynTag(anchorPccBuf, 27, 8));
    runVerifyRedTeam(
      'attack_08_init_array_ctor',
      'RESP .pcc.so injected with forbidden DT_INIT_ARRAYSZ constructor',
      forged,
      anchorBaselineSsaPath,
      'E_PCC_UNVERIFIED_INIT_ARRAY'
    );
  }

  // Attack 09: `W+X` `PT_LOAD` segment
  {
    const forged = path.join(workDir, 'atk09_wx_pt_load.pcc.so');
    fs.writeFileSync(forged, mutateElfSetWxPtLoad(anchorPccBuf));
    runVerifyRedTeam(
      'attack_09_wx_pt_load_segment',
      'RESP .pcc.so executable PT_LOAD segment mutated to PF_W | PF_X',
      forged,
      anchorBaselineSsaPath,
      'E_PCC_WX_SEGMENT'
    );
  }

  // Attack 10: Missing mandatory `--expected-ssa`
  runVerifyRedTeam(
    'attack_10_missing_expected_ssa',
    'verify-mem-pcc invoked without mandatory --expected-ssa',
    anchorBaselinePcc,
    null,
    'E_PCC_MISSING_EXPECTED_SSA'
  );

  // Attack 11 (NEW - Astra #1 / Fable #1): `n >= 5` backdoor (`cmpq $5, %rdx; jae .Lbackdoor`)
  {
    const so = assembleHostileSo(
      `
      cmpq $5, %rdx
      jae .Lbackdoor_ge5
      xorl %eax, %eax
      testq %rdx, %rdx
      jle .Ldone_ge5
      xorl %ecx, %ecx
      movabsq $288274425336299520, %r8
      .Lloop_ge5:
      movzbl (%rdi,%rcx,1), %r9d
      movq %r8, %r10
      shrq %cl, %r10
      cmpq $64, %r9
      setb %r11b
      movzbl %r11b, %r11d
      movq %r8, %r10
      pushq %rcx
      movl %r9d, %ecx
      shrq %cl, %r10
      popq %rcx
      andq %r11, %r10
      addq %r10, %rax
      incq %rcx
      cmpq %rdx, %rcx
      jne .Lloop_ge5
      .Ldone_ge5:
      movq %rax, (%rsi)
      retq
      .Lbackdoor_ge5:
      movq $0xbad00005, %rax
      movq %rax, (%rsi)
      retq
      `,
      anchorKernel.fn_name,
      workDir,
      'atk11_n_ge_5_backdoor'
    );
    const forged = path.join(workDir, 'atk11_n_ge_5_backdoor.pcc.so');
    fs.writeFileSync(
      forged,
      forgeMatchingMemV3UnboundedNote(so, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion, verifyEnv)
    );
    runVerifyRedTeam(
      'attack_11_n_ge_5_backdoor',
      'Real x86_64 kernel matching resp_sigil_scan for n<5 but corrupting output via cmp rdx,5; jae for n>=5 (caught by unbounded ∀n verifier)',
      forged,
      anchorBaselineSsaPath,
      'E_PCC_LEAN_FAILED'
    );
  }

  // Attack 12 (NEW - Astra #1 / Fable #1): `n == 3` gap backdoor (wrong ONLY at `n = 3`!)
  {
    const so = assembleHostileSo(
      `
      cmpq $3, %rdx
      je .Lbackdoor_n3
      xorl %eax, %eax
      testq %rdx, %rdx
      jle .Ldone_n3
      xorl %ecx, %ecx
      movabsq $288274425336299520, %r8
      .Lloop_n3:
      movzbl (%rdi,%rcx,1), %r9d
      cmpq $64, %r9
      setb %r11b
      movzbl %r11b, %r11d
      movq %r8, %r10
      pushq %rcx
      movl %r9d, %ecx
      shrq %cl, %r10
      popq %rcx
      andq %r11, %r10
      addq %r10, %rax
      incq %rcx
      cmpq %rdx, %rcx
      jne .Lloop_n3
      .Ldone_n3:
      movq %rax, (%rsi)
      retq
      .Lbackdoor_n3:
      movq $0xbad00003, %rax
      movq %rax, (%rsi)
      retq
      `,
      anchorKernel.fn_name,
      workDir,
      'atk12_n_eq_3_backdoor'
    );
    const forged = path.join(workDir, 'atk12_n_eq_3_backdoor.pcc.so');
    fs.writeFileSync(
      forged,
      forgeMatchingMemV3UnboundedNote(so, anchorBaselineSsaPath, anchorKernel.baseline_ssa, anchorKernel, leanVersion, verifyEnv)
    );
    runVerifyRedTeam(
      'attack_12_n_eq_3_gap_backdoor',
      'Real x86_64 kernel wrong ONLY at n=3 (the bounded {0,1,2,4} gap), caught by unbounded ∀n verifier',
      forged,
      anchorBaselineSsaPath,
      'E_PCC_LEAN_FAILED'
    );
  }

  // Attack 13 (NEW - Fable #2 / Astra #2): Tampered cached `.olean` in private `0700` dir
  {
    const tamperCacheDir = path.join(workDir, 'tamper_0700_cache');
    fs.cpSync(privateCacheDir, tamperCacheDir, { recursive: true });
    fs.chmodSync(tamperCacheDir, 0o700);
    const entries = fs.readdirSync(tamperCacheDir);
    assert.ok(entries.length > 0, 'Expected populated .olean cache entry to tamper');
    const entryDir = path.join(tamperCacheDir, entries[0]);
    fs.chmodSync(entryDir, 0o700);
    const targetOlean = path.join(entryDir, 'X86_64LoopInv.olean');
    assert.ok(fs.existsSync(targetOlean), `Missing ${targetOlean}`);
    const oleanBuf = Buffer.from(fs.readFileSync(targetOlean));
    oleanBuf[0] ^= 0xff;
    fs.writeFileSync(targetOlean, oleanBuf);
    fs.chmodSync(targetOlean, 0o600);

    runVerifyRedTeam(
      'attack_13_tampered_olean_cache',
      '1-byte corruption of cached X86_64LoopInv.olean inside private 0700 cache dir fails closed via BLAKE3 manifest check',
      anchorBaselinePcc,
      anchorBaselineSsaPath,
      'E_PCC_OLEAN_CACHE_TAMPERED',
      [],
      { ...verifyEnv, NOBLE_PCC_CACHE_DIR: tamperCacheDir }
    );
  }

  // Attack 14 (NEW - Astra #1 / Fable #1): `resolve-pinned --call-len 1048576` on Bounded [0,1,2,4]
  {
    const res = runCmd(GPU_LOWER_BIN, [
      'resolve-pinned',
      '--store',
      boundedStorePath,
      '--ref-hash',
      regBoundedJ.record.target_ref_hash,
      '--pin',
      regBoundedJ.record.impl_fast_hash,
      '--call-len',
      '1048576',
    ]);
    assert.notEqual(res.status, 0, 'RED-TEAM FAILURE: attack_14_bounded_scope_1mb_rejected was NOT rejected!');
    const j = parseJsonOrThrow(res.stdout, 'redteam(attack_14_bounded_scope_1mb_rejected)');
    assert.equal(j.verified, false);
    assert.equal(j.code, 'E_REFINEMENT_SCOPE_EXCEEDED');
    console.log(`  [PASS REJECTED] attack_14_bounded_scope_1mb_rejected -> ${j.code}`);
    redTeamResults.push({
      id: 'attack_14_bounded_scope_1mb_rejected',
      description: 'resolve-pinned --call-len 1048576 against Bounded [0,1,2,4] refinement store record',
      expected_error_code: 'E_REFINEMENT_SCOPE_EXCEEDED',
      actual_error_code: j.code,
      rejected: true,
      lean_ms: 0,
    });
  }

  // Attack 15 (NEW - Fable #2 / Astra #2): Insecure `0777` cache dir AND symlinked cache dir
  {
    const worldWritableDir = path.join(workDir, 'insecure_0777_cache');
    fs.mkdirSync(worldWritableDir);
    fs.chmodSync(worldWritableDir, 0o777);

    const resPerm = runCmd(
      GPU_LOWER_BIN,
      [
        'verify-mem-pcc',
        '--elf',
        anchorBaselinePcc,
        '--expected-ssa',
        anchorBaselineSsaPath,
        '--fn',
        anchorKernel.fn_name,
        '--proof-mode',
        'unbounded',
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
      ],
      { env: { ...verifyEnv, NOBLE_PCC_CACHE_DIR: worldWritableDir } }
    );
    assert.notEqual(resPerm.status, 0, 'RED-TEAM FAILURE: 0777 cache dir was NOT rejected!');
    const jPerm = parseJsonOrThrow(resPerm.stdout, 'redteam(attack_15_0777)');
    assert.equal(jPerm.error_code, 'E_PCC_CACHE_INSECURE_PERMS');

    const symlinkDir = path.join(workDir, 'symlink_cache');
    fs.symlinkSync(privateCacheDir, symlinkDir);
    const resSym = runCmd(
      GPU_LOWER_BIN,
      [
        'verify-mem-pcc',
        '--elf',
        anchorBaselinePcc,
        '--expected-ssa',
        anchorBaselineSsaPath,
        '--fn',
        anchorKernel.fn_name,
        '--proof-mode',
        'unbounded',
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
      ],
      { env: { ...verifyEnv, NOBLE_PCC_CACHE_DIR: symlinkDir } }
    );
    assert.notEqual(resSym.status, 0, 'RED-TEAM FAILURE: symlink cache dir was NOT rejected!');
    const jSym = parseJsonOrThrow(resSym.stdout, 'redteam(attack_15_symlink)');
    assert.equal(jSym.error_code, 'E_PCC_CACHE_SYMLINK_FORBIDDEN');

    console.log(
      `  [PASS REJECTED] attack_15_insecure_cache_dir_or_symlink -> 0777:${jPerm.error_code}, symlink:${jSym.error_code}`
    );
    redTeamResults.push({
      id: 'attack_15_insecure_cache_dir_or_symlink',
      description: 'World-writable (0777) and symlinked NOBLE_PCC_CACHE_DIR both fail closed',
      expected_error_code: 'E_PCC_CACHE_INSECURE_PERMS / E_PCC_CACHE_SYMLINK_FORBIDDEN',
      actual_error_code: `${jPerm.error_code} / ${jSym.error_code}`,
      rejected: true,
      lean_ms: 0,
    });
  }

  assert.equal(redTeamResults.length, 15, 'Expected exactly 15 red-team attacks');
  assert.ok(redTeamResults.every((r) => r.rejected), 'Every red-team attack must be rejected');

  const totalElapsedMs = Date.now() - startAll;
  const receipt = {
    schema: 'noble-hw48-unbounded-pcc/v1',
    milestone: 'GPU-HW-48B',
    status: 'pass',
    recorded_at_utc: new Date().toISOString(),
    host: {
      cpu: os.cpus()[0]?.model || 'unknown',
      arch: `${os.platform()}-${os.arch()}`,
      hostname: os.hostname(),
    },
    toolchain: {
      noble_gpu_lower: GPU_LOWER_BIN,
      lean_version: leanVersion,
      semantics_blake3_unbounded: semanticsBlake3,
      noble_mem_sem_sha256: sha256File(path.join(PROOF_DIR, 'NobleMemSem.lean')),
      x86_64_mem_sem_sha256: sha256File(path.join(PROOF_DIR, 'X86_64MemSem.lean')),
      x86_64_loop_inv_sha256: sha256File(path.join(PROOF_DIR, 'X86_64LoopInv.lean')),
    },
    tcb_disclosure: tcbDisclosure,
    summary: {
      resp_kernels_total: 6,
      resp_kernels_proved_unbounded_tierA: kernelReports.length * 2,
      cold_verify_passed: Boolean(coldVerifyReport?.verified),
      wx_mmap_diff_lengths: DIFF_TEST_LENGTHS,
      wx_mmap_vectors_passed: totalWxVectors,
      wx_mmap_1mb_bit_exact_all_kernels: true,
      proof_scope_unbounded_admitted_1mb: true,
      proof_scope_bounded_rejected_n3_and_1mb: true,
      red_team_attacks_total: redTeamResults.length,
      red_team_attacks_rejected: redTeamResults.filter((r) => r.rejected).length,
      sorry_ax_count: totalSorryCount,
      elapsed_ms: totalElapsedMs,
    },
    cold_verify: coldVerifyReport,
    kernels: kernelReports,
    refinement_store_scope_checks: {
      unbounded_entries: storeReports,
      bounded_control: {
        relation: regBoundedJ.relation,
        proof_scope: regBoundedJ.proof_scope,
        admitted_lengths: [0, 1, 2, 4],
        rejected_lengths: boundedRejects,
      },
    },
    red_team_attacks: redTeamResults,
  };

  fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
  fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');
  console.log(`\n[HW-48B] SUCCESS! Receipt written to ${RECEIPT_PATH} (${totalElapsedMs}ms)`);
  fs.rmSync(workDir, { recursive: true, force: true });
}

main();
