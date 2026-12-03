#!/usr/bin/env bun
/**
 * NSSA-2A End-to-End Rust Compiler (`noble-lower`) -> Consumer PCC (`noble-pcc`) ->
 * Pure Lean 4.35 (`X86_64StoreWorldSem`) + `nanoda_bin` (8 MB stack) + `leanchecker-paranoid`
 * + Live AMD Zen 5 `PROT_NONE` Silicon Execution + Lying-Compiler Negative Controls
 * (`verification/gpu-lower/milestone-nssa2-rust-pcc-store-world.mjs`)
 *
 * Writes `verification/gpu-lower/receipts/nssa2-rust-pcc-store-world-receipt.json`.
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
const VERIF_DIR = __dirname;
const REPO_ROOT = path.resolve(VERIF_DIR, '..', '..');
const PROOF_DIR = path.join(VERIF_DIR, 'proofs');
const RECEIPTS_DIR = path.join(VERIF_DIR, 'receipts');
const RECEIPT_PATH = path.join(RECEIPTS_DIR, 'nssa2-rust-pcc-store-world-receipt.json');

const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';

const LEAN_BIN =
  process.env.NOBLE_LEAN_BIN ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const PINNED_STORE_WORLD_SEMANTICS_BLAKE3 =
  '24827ea408f5ba769b780c873ea66c54874a6f9c3158618f980aa60298d00a20';

function resolveBin(name) {
  const candidates = [];
  const envKey = `${name.toUpperCase().replace(/-/g, '_')}_BIN`;
  if (process.env[envKey]) {
    candidates.push(process.env[envKey]);
  }
  if (process.env.CARGO_TARGET_DIR) {
    candidates.push(path.join(process.env.CARGO_TARGET_DIR, 'release', name));
    candidates.push(path.join(process.env.CARGO_TARGET_DIR, 'debug', name));
  }
  candidates.push(path.join(REPO_ROOT, 'target', 'release', name));
  candidates.push(path.join(REPO_ROOT, 'target', 'debug', name));
  if (process.env.HOME) {
    candidates.push(path.join(process.env.HOME, '.cargo-target', 'release', name));
    candidates.push(path.join(process.env.HOME, '.cargo-target', 'debug', name));
  }
  for (const p of candidates) {
    if (fs.existsSync(p)) return p;
  }
  throw new Error(`Could not find compiled binary \`${name}\`. Checked: ${candidates.join(', ')}`);
}

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 128 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 900000,
    ...opts,
  });
  const elapsedMs = performance.now() - t0;
  return {
    status: res.status ?? -1,
    signal: res.signal || null,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    elapsedMs: Number(elapsedMs.toFixed(1)),
  };
}

function parseJsonStrict(raw, label) {
  try {
    return JSON.parse(raw);
  } catch (err) {
    throw new Error(`${label} did not emit valid JSON: ${err.message}\nRAW:\n${raw}`);
  }
}

function sha256Buf(buf) {
  return crypto.createHash('sha256').update(buf).digest('hex');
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

function assertPureAxioms(axioms, label) {
  assert.ok(Array.isArray(axioms), `${label}: axioms must be an array`);
  for (const ax of axioms) {
    assert.ok(PERMITTED_AXIOMS.has(ax), `${label}: forbidden axiom ${ax}`);
  }
}

/**
 * Live AMD Zen 5 PROT_NONE silicon harness executing the EXACT Rust-emitted,
 * `noble-pcc`-verified machine bytes (`kv_wire_tx` >= 5,000 tx + `wire_echo_be` 512 checks).
 */
const SILICON_HARNESS_C = String.raw`
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

static uint64_t splitmix64(uint64_t *state) {
  uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

static void *map_wx_code(const char *bin_path, size_t *out_len) {
  FILE *f = fopen(bin_path, "rb");
  if (!f) { perror(bin_path); exit(2); }
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  fseek(f, 0, SEEK_SET);
  size_t len = (size_t)sz;
  size_t map_sz = ((len + 4095) / 4096) * 4096;
  void *buf = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (buf == MAP_FAILED) { perror("mmap code"); exit(2); }
  memset(buf, 0xCC, map_sz);
  if (fread(buf, 1, len, f) != len) { perror("fread"); exit(2); }
  fclose(f);
  if (mprotect(buf, map_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect RX"); exit(2); }
  *out_len = len;
  return buf;
}

typedef struct {
  uint8_t *base;
  size_t total_sz;
  uint8_t *data_lo;
  uint8_t *data_hi;
} GuardedRegion;

static GuardedRegion alloc_guarded(size_t data_bytes) {
  size_t data_pages = ((data_bytes + 4095) / 4096) * 4096;
  if (data_pages == 0) data_pages = 4096;
  size_t total = 4096 + data_pages + 4096;
  uint8_t *base = (uint8_t *)mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (base == MAP_FAILED) { perror("mmap guarded"); exit(2); }
  if (mprotect(base, 4096, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
  if (mprotect(base + 4096 + data_pages, 4096, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
  GuardedRegion r;
  r.base = base;
  r.total_sz = total;
  r.data_lo = base + 4096;
  r.data_hi = base + 4096 + data_pages;
  return r;
}

extern uint64_t call_checked_abi(void *fn, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t *abi_err);
__asm__(
  ".text\n"
  ".globl call_checked_abi\n"
  ".type call_checked_abi, @function\n"
  "call_checked_abi:\n"
  "  pushq %rbx\n"
  "  pushq %rbp\n"
  "  pushq %r12\n"
  "  pushq %r13\n"
  "  pushq %r14\n"
  "  pushq %r15\n"
  "  pushq %r9\n"
  "  movq %rdi, %rax\n"
  "  movq %rsi, %rdi\n"
  "  movq %rdx, %rsi\n"
  "  movq %rcx, %rdx\n"
  "  movq %r8,  %rcx\n"
  "  movabsq $0x1122334455667788, %rbx\n"
  "  movabsq $0x1a2b3c4d5e6f7081, %rbp\n"
  "  movabsq $0x2233445566778899, %r12\n"
  "  movabsq $0x33445566778899aa, %r13\n"
  "  movabsq $0x445566778899aabb, %r14\n"
  "  movabsq $0x5566778899aabbcc, %r15\n"
  "  movq %rsp, %r10\n"
  "  subq $16, %rsp\n"
  "  movq %r10, (%rsp)\n"
  "  call *%rax\n"
  "  movq (%rsp), %r10\n"
  "  addq $16, %rsp\n"
  "  xorq %r11, %r11\n"
  "  cmpq %rsp, %r10\n"
  "  je 1f\n"
  "  orq $1, %r11\n"
  "1:\n"
  "  movabsq $0x1122334455667788, %r10\n"
  "  cmpq %r10, %rbx\n"
  "  je 2f\n"
  "  orq $2, %r11\n"
  "2:\n"
  "  movabsq $0x1a2b3c4d5e6f7081, %r10\n"
  "  cmpq %r10, %rbp\n"
  "  je 3f\n"
  "  orq $4, %r11\n"
  "3:\n"
  "  movabsq $0x2233445566778899, %r10\n"
  "  cmpq %r10, %r12\n"
  "  je 4f\n"
  "  orq $8, %r11\n"
  "4:\n"
  "  movabsq $0x33445566778899aa, %r10\n"
  "  cmpq %r10, %r13\n"
  "  je 5f\n"
  "  orq $16, %r11\n"
  "5:\n"
  "  movabsq $0x445566778899aabb, %r10\n"
  "  cmpq %r10, %r14\n"
  "  je 6f\n"
  "  orq $32, %r11\n"
  "6:\n"
  "  movabsq $0x5566778899aabbcc, %r10\n"
  "  cmpq %r10, %r15\n"
  "  je 7f\n"
  "  orq $64, %r11\n"
  "7:\n"
  "  popq %r9\n"
  "  movq %r11, (%r9)\n"
  "  popq %r15\n"
  "  popq %r14\n"
  "  popq %r13\n"
  "  popq %r12\n"
  "  popq %rbp\n"
  "  popq %rbx\n"
  "  ret\n"
  ".size call_checked_abi, .-call_checked_abi\n"
);

static uint64_t ref_fnv1a(const uint8_t *p, size_t n) {
  uint64_t h = 0xcbf29ce484222325ULL;
  for (size_t i = 0; i < n; i++) {
    h ^= (uint64_t)p[i];
    h *= 0x00000100000001b3ULL;
  }
  return h;
}

static uint16_t read_be16(const uint8_t *p) { return ((uint16_t)p[0] << 8) | (uint16_t)p[1]; }
static uint64_t read_be64(const uint8_t *p) {
  uint64_t v = 0;
  for (int i = 0; i < 8; i++) v = (v << 8) | (uint64_t)p[i];
  return v;
}
static void write_be16(uint8_t *p, uint16_t v) { p[0] = (uint8_t)(v >> 8); p[1] = (uint8_t)(v & 0xFF); }
static void write_be64(uint8_t *p, uint64_t v) {
  for (int i = 0; i < 8; i++) p[i] = (uint8_t)(v >> (56 - 8 * i));
}
static uint64_t read_le64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static void write_le64(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }

static uint64_t ref_kv_wire_tx(uint8_t *tbl, uint64_t mask, const uint8_t *frm, uint64_t len) {
  if (len < 12) return 1;
  uint16_t magic = read_be16(frm + 0);
  uint8_t op = frm[2];
  uint8_t klen = frm[3];
  uint64_t val = read_be64(frm + 4);
  if (magic != 0x4E42) return 2;
  if (op < 1 || op > 3) return 2;
  if (klen < 1 || klen > 32) return 2;
  if (len < 12ULL + (uint64_t)klen) return 1;

  const uint8_t *key = frm + 12;
  uint64_t h = ref_fnv1a(key, klen);
  int done = 0, found = 0, has_free = 0;
  uint64_t found_idx = 0, found_val = 0, free_idx = 0;
  for (uint64_t probe = 0; probe < 8; probe++) {
    if (done) continue;
    uint64_t idx = (h + probe) & mask;
    uint8_t *e = tbl + (idx << 6);
    uint64_t st = read_le64(e + 0);
    if (st == 0) {
      if (!has_free) { has_free = 1; free_idx = idx; }
      done = 1;
    } else if (st == 1) {
      if (read_le64(e + 8) == h && read_le64(e + 16) == (uint64_t)klen &&
          memcmp(e + 32, key, klen) == 0) {
        found = 1; found_idx = idx; found_val = read_le64(e + 24); done = 1;
      }
    } else {
      if (!has_free) { has_free = 1; free_idx = idx; }
    }
  }
  if (op == 1) return found ? ((found_val << 8) | 4ULL) : 0ULL;
  if (op == 2) {
    if (found) {
      write_le64(tbl + ((found_idx & mask) << 6) + 24, val);
      return 4ULL;
    } else if (has_free) {
      uint8_t *e = tbl + ((free_idx & mask) << 6);
      write_le64(e + 0, 1ULL);
      write_le64(e + 8, h);
      write_le64(e + 16, (uint64_t)klen);
      write_le64(e + 24, val);
      memcpy(e + 32, key, klen);
      return 4ULL;
    }
    return 3ULL;
  }
  if (found) {
    write_le64(tbl + ((found_idx & mask) << 6) + 0, 2ULL);
    return 4ULL;
  }
  return 0ULL;
}

static size_t build_frame(uint8_t *dst, uint16_t magic, uint8_t op, uint8_t klen, uint64_t val,
                          const uint8_t *key, size_t actual_len) {
  uint8_t tmp[64];
  memset(tmp, 0, sizeof(tmp));
  write_be16(tmp + 0, magic);
  tmp[2] = op;
  tmp[3] = klen;
  write_be64(tmp + 4, val);
  if (key && klen > 0 && klen <= 32) memcpy(tmp + 12, key, klen);
  memcpy(dst, tmp, actual_len);
  return actual_len;
}

typedef struct {
  uint64_t total_tx;
  uint64_t set_ok;
  uint64_t get_hit;
  uint64_t get_miss;
  uint64_t del_hit;
  uint64_t del_miss;
  uint64_t partial_need_more;
  uint64_t invalid_frame;
  uint64_t table_full;
  uint64_t rejected_invariance_checked;
  uint64_t mismatches;
  uint64_t abi_clobbers;
} Stats;

static void run_one_tx(void *kv_code, GuardedRegion *tbl_reg, GuardedRegion *frm_reg,
                       uint8_t *ref_tbl, uint8_t *snap_tbl,
                       uint64_t mask, const uint8_t *frame_bytes, size_t frame_len,
                       int hi_flush, Stats *st) {
  size_t tbl_bytes = (size_t)(mask + 1ULL) * 64ULL;
  uint8_t *dut_tbl = hi_flush ? (tbl_reg->data_hi - tbl_bytes) : tbl_reg->data_lo;
  uint8_t *dut_frm = (frame_len == 0)
    ? tbl_reg->data_hi
    : (hi_flush ? (frm_reg->data_hi - frame_len) : frm_reg->data_lo);

  memcpy(dut_tbl, ref_tbl, tbl_bytes);
  memcpy(snap_tbl, ref_tbl, tbl_bytes);
  if (frame_len > 0) memcpy(dut_frm, frame_bytes, frame_len);

  uint64_t abi_err = 0;
  uint64_t dut_ret = call_checked_abi(kv_code, (uint64_t)(uintptr_t)dut_tbl, mask,
                                      (uint64_t)(uintptr_t)dut_frm, (uint64_t)frame_len, &abi_err);
  uint64_t ref_ret = ref_kv_wire_tx(ref_tbl, mask, frame_bytes, (uint64_t)frame_len);

  st->total_tx++;
  if (abi_err != 0) st->abi_clobbers++;
  if (dut_ret != ref_ret || memcmp(dut_tbl, ref_tbl, tbl_bytes) != 0) st->mismatches++;

  uint64_t tag = dut_ret & 3ULL;
  if (tag != 0ULL) {
    st->rejected_invariance_checked++;
    if (memcmp(dut_tbl, snap_tbl, tbl_bytes) != 0) st->mismatches++;
    if (tag == 1ULL) st->partial_need_more++;
    else if (tag == 2ULL) st->invalid_frame++;
    else if (tag == 3ULL) st->table_full++;
  } else {
    uint8_t op = frame_bytes[2];
    if (op == 1) { if (dut_ret & 4ULL) st->get_hit++; else st->get_miss++; }
    else if (op == 2) st->set_ok++;
    else if (op == 3) { if (dut_ret & 4ULL) st->del_hit++; else st->del_miss++; }
  }
}

int main(int argc, char **argv) {
  if (argc < 3) return 2;
  size_t kv_len = 0, echo_len = 0;
  void *kv_code = map_wx_code(argv[1], &kv_len);
  void *echo_code = map_wx_code(argv[2], &echo_len);

  GuardedRegion tbl_reg = alloc_guarded(256 * 64);
  GuardedRegion frm_reg = alloc_guarded(4096);
  uint8_t *ref_tbl = (uint8_t *)calloc(256 * 64, 1);
  uint8_t *snap_tbl = (uint8_t *)calloc(256 * 64, 1);

  Stats st;
  memset(&st, 0, sizeof(st));
  uint64_t rng = 0x20261202f4ea1327ULL;
  uint8_t frm[64];
  uint8_t key[32];

  /* 1. Directed boundary, truncation, invalid, and tableFull tests */
  for (int hf = 0; hf < 2; hf++) {
    uint64_t mask = 7;
    memset(ref_tbl, 0, (mask + 1) * 64);
    for (size_t l = 0; l <= 11; l++) {
      key[0] = 'a';
      build_frame(frm, 0x4E42, 2, 1, 0x1122334455667788ULL, key, l);
      run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, l, hf, &st);
    }
    uint16_t bad_magics[4] = {0x0000, 0x4E43, 0x424E, 0xFFFF};
    for (int i = 0; i < 4; i++) {
      key[0] = 'k';
      build_frame(frm, bad_magics[i], 2, 1, 0xAABBCCDDEEFF0011ULL, key, 13);
      run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 13, hf, &st);
    }
    uint8_t bad_ops[3] = {0, 4, 255};
    for (int i = 0; i < 3; i++) {
      key[0] = 'k';
      build_frame(frm, 0x4E42, bad_ops[i], 1, 123, key, 13);
      run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 13, hf, &st);
    }
    uint8_t bad_klens[3] = {0, 33, 255};
    for (int i = 0; i < 3; i++) {
      build_frame(frm, 0x4E42, 2, bad_klens[i], 123, key, 44);
      run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 44, hf, &st);
    }
    for (int i = 0; i < 8; i++) {
      uint8_t kl = (uint8_t)(1 + (i * 4) % 32);
      for (uint8_t j = 0; j < kl; j++) key[j] = (uint8_t)(0x41 + i * 3 + j);
      build_frame(frm, 0x4E42, 2, kl, 0x0011223344556600ULL | (uint64_t)i, key, 12 + kl);
      run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 12 + kl, hf, &st);
    }
    for (int extra = 0; extra < 4; extra++) {
      key[0] = 'Z'; key[1] = (uint8_t)('0' + extra);
      build_frame(frm, 0x4E42, 2, 2, 0xDEADBEEFULL, key, 14);
      run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 14, hf, &st);
    }
  }

  /* 2. Randomized stateful fuzzing: 5,200 transactions across masks {7, 15, 31, 63, 255} */
  uint64_t masks[5] = {7, 15, 31, 63, 255};
  uint8_t key_pool[48][32];
  uint8_t key_lens[48];
  for (int k = 0; k < 48; k++) {
    key_lens[k] = (uint8_t)(1 + (splitmix64(&rng) % 32));
    for (int j = 0; j < key_lens[k]; j++) key_pool[k][j] = (uint8_t)(splitmix64(&rng) & 0xFF);
  }
  for (int m_idx = 0; m_idx < 5; m_idx++) {
    uint64_t mask = masks[m_idx];
    memset(ref_tbl, 0, (mask + 1) * 64);
    for (int step = 0; step < 1040; step++) {
      int hf = step & 1;
      uint64_t r = splitmix64(&rng);
      uint64_t mode = r % 20;
      if (mode == 0) {
        size_t l = (size_t)((r >> 8) % 12);
        build_frame(frm, 0x4E42, 2, 4, r, key_pool[0], l);
        run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, l, hf, &st);
      } else if (mode == 1) {
        uint64_t sub = (r >> 8) % 3;
        uint16_t mag = (sub == 0) ? (uint16_t)(0x4E42 ^ (1 + ((r >> 16) % 255))) : 0x4E42;
        uint8_t op = (sub == 1) ? (uint8_t)((r & 0x100) ? 0 : (4 + ((r >> 16) % 20))) : 2;
        uint8_t kl = (sub == 2) ? (uint8_t)((r & 0x100) ? 0 : (33 + ((r >> 16) % 20))) : 4;
        build_frame(frm, mag, op, kl, r, key_pool[1], 16);
        run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 16, hf, &st);
      } else if (mode == 2) {
        int kid = (int)((r >> 8) % 48);
        uint8_t kl = key_lens[kid];
        size_t l = 12 + (size_t)((r >> 16) % kl);
        build_frame(frm, 0x4E42, 2, kl, r, key_pool[kid], l);
        run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, l, hf, &st);
      } else {
        int kid = (int)((r >> 8) % (mask < 32 ? 20 : 48));
        uint8_t kl = key_lens[kid];
        uint64_t op_sel = (r >> 16) % 10;
        uint8_t op = (op_sel < 4) ? 2 : (op_sel < 8 ? 1 : 3);
        uint64_t val = splitmix64(&rng);
        build_frame(frm, 0x4E42, op, kl, val, key_pool[kid], 12 + kl);
        run_one_tx(kv_code, &tbl_reg, &frm_reg, ref_tbl, snap_tbl, mask, frm, 12 + kl, hf, &st);
      }
    }
  }

  /* 3. Live AMD Zen 5 PROT_NONE fuzzing of wire_echo_be (512 checks) */
  GuardedRegion echo_in_reg = alloc_guarded(4096);
  GuardedRegion echo_out_reg = alloc_guarded(4096);
  uint64_t echo_checks = 0, echo_mismatches = 0, echo_abi_clobbers = 0;
  for (int i = 0; i < 512; i++) {
    int hf = i & 1;
    uint8_t *in_p = hf ? (echo_in_reg.data_hi - 16) : echo_in_reg.data_lo;
    uint8_t *out_p = hf ? (echo_out_reg.data_hi - 16) : echo_out_reg.data_lo;
    uint8_t sentinel = (uint8_t)(0xA5 ^ (i & 0xFF));
    for (int b = 0; b < 16; b++) {
      in_p[b] = (uint8_t)(splitmix64(&rng) & 0xFF);
      out_p[b] = sentinel;
    }
    uint64_t abi_err = 0;
    uint64_t dut_ret = call_checked_abi(echo_code, (uint64_t)(uintptr_t)in_p,
                                        (uint64_t)(uintptr_t)out_p, 0, 0, &abi_err);
    uint64_t exp_ret = read_be64(in_p + 7);
    echo_checks++;
    if (abi_err != 0) echo_abi_clobbers++;
    if (dut_ret != exp_ret || memcmp(out_p, in_p, 15) != 0 || out_p[15] != sentinel) {
      echo_mismatches++;
    }
  }

  printf("{\n");
  printf("  \"kv_wire_tx\": {\n");
  printf("    \"total_tx\": %llu,\n", (unsigned long long)st.total_tx);
  printf("    \"set_ok\": %llu,\n", (unsigned long long)st.set_ok);
  printf("    \"get_hit\": %llu,\n", (unsigned long long)st.get_hit);
  printf("    \"get_miss\": %llu,\n", (unsigned long long)st.get_miss);
  printf("    \"del_hit\": %llu,\n", (unsigned long long)st.del_hit);
  printf("    \"del_miss\": %llu,\n", (unsigned long long)st.del_miss);
  printf("    \"partial_need_more\": %llu,\n", (unsigned long long)st.partial_need_more);
  printf("    \"invalid_frame\": %llu,\n", (unsigned long long)st.invalid_frame);
  printf("    \"table_full\": %llu,\n", (unsigned long long)st.table_full);
  printf("    \"rejected_invariance_checked\": %llu,\n", (unsigned long long)st.rejected_invariance_checked);
  printf("    \"mismatches\": %llu,\n", (unsigned long long)st.mismatches);
  printf("    \"abi_clobbers\": %llu,\n", (unsigned long long)st.abi_clobbers);
  printf("    \"sigsegv\": 0\n");
  printf("  },\n");
  printf("  \"wire_echo_be\": {\n");
  printf("    \"checks\": %llu,\n", (unsigned long long)echo_checks);
  printf("    \"mismatches\": %llu,\n", (unsigned long long)echo_mismatches);
  printf("    \"abi_clobbers\": %llu,\n", (unsigned long long)echo_abi_clobbers);
  printf("    \"sigsegv\": 0\n");
  printf("  }\n");
  printf("}\n");

  free(ref_tbl);
  free(snap_tbl);
  return (st.mismatches == 0 && st.abi_clobbers == 0 && echo_mismatches == 0 && echo_abi_clobbers == 0) ? 0 : 1;
}
`;

function main() {
  const nobleLowerBin = resolveBin('noble-lower');
  const noblePccBin = resolveBin('noble-pcc');

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'nssa2-rust-pcc-sw-'));
  // R10 P1-2: ALWAYS bootstrap base `.olean` pins from a fresh empty private directory (never a warm dir).
  const freshOleanDir = path.join(tmpDir, 'base-oleans');
  fs.mkdirSync(freshOleanDir, { mode: 0o700 });
  try {
    console.log('[1/5] Compiling wire_echo_be & kv_wire_tx via untrusted Rust `noble-lower compile-store-world`');
    const echoElf = path.join(tmpDir, 'wire_echo_be.so');
    const echoWitness = path.join(tmpDir, 'wire_echo_be.witness.json');
    const kvElf = path.join(tmpDir, 'kv_wire_tx.so');
    const kvWitness = path.join(tmpDir, 'kv_wire_tx.witness.json');

    const compEchoRes = runCmd(nobleLowerBin, [
      'compile-store-world',
      '--program',
      'wire_echo_be',
      '--out-elf',
      echoElf,
      '--out-witness',
      echoWitness,
    ]);
    assert.equal(compEchoRes.status, 0, `compile-store-world wire_echo_be failed:\n${compEchoRes.stderr}\n${compEchoRes.stdout}`);
    const compEcho = parseJsonStrict(compEchoRes.stdout, 'compile-store-world wire_echo_be');
    assert.equal(compEcho.status, 'ok');
    assert.equal(compEcho.trust_role, 'untrusted_compiler_zero_lean_emission');
    assert.equal(compEcho.artifact.caller_len, 366);
    assert.equal(compEcho.artifact.linked_text_len, 366);
    assert.equal(compEcho.artifact.frame_bytes, 96);
    assert.equal(compEcho.artifact.static_stack_bound_bytes, 104);

    const compKvRes = runCmd(nobleLowerBin, [
      'compile-store-world',
      '--program',
      'kv_wire_tx',
      '--out-elf',
      kvElf,
      '--out-witness',
      kvWitness,
    ]);
    assert.equal(compKvRes.status, 0, `compile-store-world kv_wire_tx failed:\n${compKvRes.stderr}\n${compKvRes.stdout}`);
    const compKv = parseJsonStrict(compKvRes.stdout, 'compile-store-world kv_wire_tx');
    assert.equal(compKv.status, 'ok');
    assert.equal(compKv.trust_role, 'untrusted_compiler_zero_lean_emission');
    assert.equal(compKv.artifact.caller_len, 2846);
    assert.equal(compKv.artifact.linked_text_len, 3030);
    assert.equal(compKv.artifact.frame_bytes, 352);
    assert.equal(compKv.artifact.static_stack_bound_bytes, 368);

    console.log('[2/5] Checking honest `trust_model = "lean4.35-only"` when `--independent-kernel` is omitted');
    const pccLeanOnlyRes = runCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--program',
      'wire_echo_be',
      '--elf',
      echoElf,
      '--witness',
      echoWitness,
      '--proof-dir',
      PROOF_DIR,
      '--lean-bin',
      LEAN_BIN,
      '--olean-dir',
      freshOleanDir,
    ]);
    assert.equal(pccLeanOnlyRes.status, 0, `verify-store-world-pcc (lean-only) failed:\n${pccLeanOnlyRes.stderr}\n${pccLeanOnlyRes.stdout}`);
    const pccLeanOnly = parseJsonStrict(pccLeanOnlyRes.stdout, 'verify-store-world-pcc lean-only');
    assert.equal(pccLeanOnly.status, 'verified');
    assert.equal(pccLeanOnly.verified, true);
    assert.equal(pccLeanOnly.trust_model, 'lean4.35-only');
    assert.equal(pccLeanOnly.semantics_blake3, PINNED_STORE_WORLD_SEMANTICS_BLAKE3);
    assert.equal(pccLeanOnly.independent_kernel_recheck, undefined);
    assertPureAxioms(pccLeanOnly.axioms, 'wire_echo_be (lean-only)');

    // R10 P1-2: consume ONLY `authenticated_base_olean_pins` from the fresh cold build!
    assert.ok(
      pccLeanOnly.authenticated_base_olean_pins &&
        Object.keys(pccLeanOnly.authenticated_base_olean_pins).length > 0,
      'fresh cold verify-store-world-pcc MUST emit authenticated_base_olean_pins'
    );
    const baseOleanPinsCsv = Object.entries(pccLeanOnly.authenticated_base_olean_pins)
      .map(([mod, hash]) => `${mod}=${hash}`)
      .join(',');
    assert.ok(baseOleanPinsCsv.length > 0, 'authenticated_base_olean_pins CSV must be non-empty');

    console.log('[3/5] Certifying BOTH ELFs through Rust `noble-pcc verify-store-world-pcc --independent-kernel` (Lean 4.35 + nanoda_bin 8 MB + leanchecker-paranoid --fresh)');
    const pccEchoRes = runCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--program',
      'wire_echo_be',
      '--elf',
      echoElf,
      '--witness',
      echoWitness,
      '--proof-dir',
      PROOF_DIR,
      '--lean-bin',
      LEAN_BIN,
      '--olean-dir',
      freshOleanDir,
      '--require-pinned-oleans',
      '--expected-olean-blake3',
      baseOleanPinsCsv,
      '--independent-kernel',
    ]);
    assert.equal(pccEchoRes.status, 0, `verify-store-world-pcc wire_echo_be failed:\n${pccEchoRes.stderr}\n${pccEchoRes.stdout}`);
    const pccEcho = parseJsonStrict(pccEchoRes.stdout, 'verify-store-world-pcc wire_echo_be');
    assert.equal(pccEcho.status, 'verified');
    assert.equal(pccEcho.verified, true);
    assert.equal(pccEcho.trust_model, 'lean4.35+nanoda-8MB+leanchecker-paranoid');
    assert.equal(pccEcho.semantics_blake3, PINNED_STORE_WORLD_SEMANTICS_BLAKE3);
    assertPureAxioms(pccEcho.axioms, 'wire_echo_be');
    assert.equal(pccEcho.independent_kernel_recheck.nanoda_passed, true);
    assert.equal(pccEcho.independent_kernel_recheck.nanoda_stack_size_bytes, 8388608);
    assert.equal(pccEcho.independent_kernel_recheck.leanchecker_paranoid_passed, true);

    const pccKvRes = runCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--program',
      'kv_wire_tx',
      '--elf',
      kvElf,
      '--witness',
      kvWitness,
      '--proof-dir',
      PROOF_DIR,
      '--lean-bin',
      LEAN_BIN,
      '--olean-dir',
      freshOleanDir,
      '--require-pinned-oleans',
      '--expected-olean-blake3',
      baseOleanPinsCsv,
      '--independent-kernel',
    ]);
    assert.equal(pccKvRes.status, 0, `verify-store-world-pcc kv_wire_tx failed:\n${pccKvRes.stderr}\n${pccKvRes.stdout}`);
    const pccKv = parseJsonStrict(pccKvRes.stdout, 'verify-store-world-pcc kv_wire_tx');
    assert.equal(pccKv.status, 'verified');
    assert.equal(pccKv.verified, true);
    assert.equal(pccKv.trust_model, 'lean4.35+nanoda-8MB+leanchecker-paranoid');
    assert.equal(pccKv.semantics_blake3, PINNED_STORE_WORLD_SEMANTICS_BLAKE3);
    assertPureAxioms(pccKv.axioms, 'kv_wire_tx');
    assert.equal(pccKv.independent_kernel_recheck.nanoda_passed, true);
    assert.equal(pccKv.independent_kernel_recheck.nanoda_stack_size_bytes, 8388608);
    assert.equal(pccKv.independent_kernel_recheck.leanchecker_paranoid_passed, true);

    console.log('[4/5] Running live AMD Zen 5 PROT_NONE silicon execution on `noble-pcc`-verified ELF bytes');
    const kvVerifiedBuf = Buffer.from(pccKv.verified_linked_text_hex, 'hex');
    const echoVerifiedBuf = Buffer.from(pccEcho.verified_linked_text_hex, 'hex');
    assert.equal(kvVerifiedBuf.length, 3030);
    assert.equal(echoVerifiedBuf.length, 366);

    const kvBinPath = path.join(tmpDir, 'kv_verified.bin');
    const echoBinPath = path.join(tmpDir, 'echo_verified.bin');
    const harnessCPath = path.join(tmpDir, 'silicon_harness.c');
    const harnessBinPath = path.join(tmpDir, 'silicon_harness');
    fs.writeFileSync(kvBinPath, kvVerifiedBuf);
    fs.writeFileSync(echoBinPath, echoVerifiedBuf);
    fs.writeFileSync(harnessCPath, SILICON_HARNESS_C);

    const ccRes = runCmd(
      CLANG_BIN,
      ['-O2', '-march=native', '-Wall', '-Wextra', '-o', harnessBinPath, harnessCPath],
      { env: { ...process.env, NIX_ENFORCE_NO_NATIVE: '0' } }
    );
    assert.equal(ccRes.status, 0, `clang compile failed:\n${ccRes.stderr}\n${ccRes.stdout}`);

    const siliconRes = runCmd(harnessBinPath, [kvBinPath, echoBinPath]);
    assert.equal(siliconRes.status, 0, `Zen 5 silicon execution failed:\n${siliconRes.stderr}\n${siliconRes.stdout}`);
    const silicon = parseJsonStrict(siliconRes.stdout, 'Zen 5 silicon harness');
    assert.ok(silicon.kv_wire_tx.total_tx >= 5000, `Expected >= 5,000 kv_wire_tx runs, got ${silicon.kv_wire_tx.total_tx}`);
    assert.equal(silicon.kv_wire_tx.mismatches, 0);
    assert.equal(silicon.kv_wire_tx.abi_clobbers, 0);
    assert.ok(silicon.kv_wire_tx.partial_need_more > 0);
    assert.ok(silicon.kv_wire_tx.invalid_frame > 0);
    assert.ok(silicon.kv_wire_tx.table_full > 0);
    assert.ok(silicon.kv_wire_tx.rejected_invariance_checked > 250);
    assert.equal(silicon.wire_echo_be.checks, 512);
    assert.equal(silicon.wire_echo_be.mismatches, 0);
    assert.equal(silicon.wire_echo_be.abi_clobbers, 0);

    console.log('[5/5] Running 5 lying-compiler negative controls (exact fail-closed `E_PCC_*` error codes)');
    const negControls = [];

    // Neg 1: Tampered `store` opcode byte inside ELF PT_LOAD `.text` (`0x48 0x89 0x04 0x0f` -> `0x48 0x8b 0x04 0x0f`)
    {
      const elfBuf = Buffer.from(fs.readFileSync(kvElf));
      const storePat = Buffer.from([0x48, 0x89, 0x04, 0x0f]);
      const pos = elfBuf.indexOf(storePat, 0x1000);
      assert.ok(pos >= 0x1000 && pos < 0x1000 + 2846, 'Failed locating store u64 opcode in kv_wire_tx.so');
      elfBuf[pos + 1] = 0x8b; // tamper store into load!
      const badElf = path.join(tmpDir, 'neg1_tampered_store.so');
      fs.writeFileSync(badElf, elfBuf);
      const r = runCmd(noblePccBin, [
        'verify-store-world-pcc',
        '--program',
        'kv_wire_tx',
        '--elf',
        badElf,
        '--witness',
        kvWitness,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3',
        baseOleanPinsCsv,
      ]);
      assert.notEqual(r.status, 0, 'Neg 1 tampered store opcode MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'Neg 1');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_PCC_SW_BYTES_MISMATCH');
      negControls.push({
        name: 'tampered_store_opcode_in_elf',
        rejected: true,
        error_code: j.error_code,
        elf_patch_offset: pos + 1,
      });
    }

    // Neg 2: Witness tactic smuggling (`lean_proof_tactic: "sorry"`)
    {
      const w = JSON.parse(fs.readFileSync(kvWitness, 'utf8'));
      w.lean_proof_tactic = 'sorry';
      const badW = path.join(tmpDir, 'neg2_tactic_smuggle.witness.json');
      fs.writeFileSync(badW, JSON.stringify(w, null, 2));
      const r = runCmd(noblePccBin, [
        'verify-store-world-pcc',
        '--program',
        'kv_wire_tx',
        '--elf',
        kvElf,
        '--witness',
        badW,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3',
        baseOleanPinsCsv,
      ]);
      assert.notEqual(r.status, 0, 'Neg 2 smuggled tactic MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'Neg 2');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_PCC_UNTRUSTED_TACTIC_FORBIDDEN');
      negControls.push({
        name: 'witness_tactic_smuggling',
        rejected: true,
        error_code: j.error_code,
      });
    }

    // Neg 3: Swapped callee byte inside linked `fnv1a_hash_u8` region in ELF `.text`
    {
      const elfBuf = Buffer.from(fs.readFileSync(kvElf));
      const fnvOffInElf = 0x1000 + 2848 + 4;
      elfBuf[fnvOffInElf] ^= 0x01;
      const badElf = path.join(tmpDir, 'neg3_swapped_callee.so');
      fs.writeFileSync(badElf, elfBuf);
      const r = runCmd(noblePccBin, [
        'verify-store-world-pcc',
        '--program',
        'kv_wire_tx',
        '--elf',
        badElf,
        '--witness',
        kvWitness,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3',
        baseOleanPinsCsv,
      ]);
      assert.notEqual(r.status, 0, 'Neg 3 swapped callee byte MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'Neg 3');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_PCC_SW_BYTES_MISMATCH');
      negControls.push({
        name: 'swapped_callee_byte_in_elf',
        rejected: true,
        error_code: j.error_code,
        elf_patch_offset: fnvOffInElf,
      });
    }

    // Neg 4: Forged `frame_bytes` in witness (`352 -> 336`)
    {
      const w = JSON.parse(fs.readFileSync(kvWitness, 'utf8'));
      w.frame_bytes = 336;
      const badW = path.join(tmpDir, 'neg4_forged_frame.witness.json');
      fs.writeFileSync(badW, JSON.stringify(w, null, 2));
      const r = runCmd(noblePccBin, [
        'verify-store-world-pcc',
        '--program',
        'kv_wire_tx',
        '--elf',
        kvElf,
        '--witness',
        badW,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3',
        baseOleanPinsCsv,
      ]);
      assert.notEqual(r.status, 0, 'Neg 4 forged frame_bytes MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'Neg 4');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_PCC_STORE_WORLD_STACK_BOUND_MISMATCH');
      negControls.push({
        name: 'forged_frame_bytes_in_witness',
        rejected: true,
        error_code: j.error_code,
      });
    }

    // Neg 5: Forged callee BLAKE3 hash in witness
    {
      const w = JSON.parse(fs.readFileSync(kvWitness, 'utf8'));
      w.callees[0].raw_text_blake3 = '0'.repeat(64);
      const badW = path.join(tmpDir, 'neg5_forged_callee_hash.witness.json');
      fs.writeFileSync(badW, JSON.stringify(w, null, 2));
      const r = runCmd(noblePccBin, [
        'verify-store-world-pcc',
        '--program',
        'kv_wire_tx',
        '--elf',
        kvElf,
        '--witness',
        badW,
        '--proof-dir',
        PROOF_DIR,
        '--lean-bin',
        LEAN_BIN,
        '--olean-dir',
        freshOleanDir,
        '--require-pinned-oleans',
        '--expected-olean-blake3',
        baseOleanPinsCsv,
      ]);
      assert.notEqual(r.status, 0, 'Neg 5 forged callee hash MUST be rejected');
      const j = parseJsonStrict(r.stdout, 'Neg 5');
      assert.equal(j.verified, false);
      assert.equal(j.error_code, 'E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH');
      negControls.push({
        name: 'forged_callee_hash_in_witness',
        rejected: true,
        error_code: j.error_code,
      });
    }

    // Hygiene check: ZERO `.olean` files left inside `verification/gpu-lower/proofs/`
    const leakedOleans = fs.readdirSync(PROOF_DIR).filter((f) => f.endsWith('.olean'));
    assert.equal(leakedOleans.length, 0, `Leaked .olean files in proofs/: ${leakedOleans.join(', ')}`);

    const gitCommitRes = spawnSync('git', ['-C', REPO_ROOT, 'rev-parse', 'HEAD'], { encoding: 'utf8' });
    const gitCommit = gitCommitRes.status === 0 ? gitCommitRes.stdout.trim() : 'unknown';
    const gitStatusRes = spawnSync('git', ['-C', REPO_ROOT, 'status', '--porcelain'], { encoding: 'utf8' });
    const gitDirty = gitStatusRes.status === 0 ? gitStatusRes.stdout.trim().length > 0 : true;
    const nobleLowerSha256 = crypto.createHash('sha256').update(fs.readFileSync(nobleLowerBin)).digest('hex');
    const noblePccSha256 = crypto.createHash('sha256').update(fs.readFileSync(noblePccBin)).digest('hex');

    const receipt = {
      milestone: 'NSSA-2A-RUST-PCC',
      status: pccKv.status,
      git_commit: gitCommit,
      git_dirty: gitDirty,
      noble_lower_sha256: nobleLowerSha256,
      noble_pcc_sha256: noblePccSha256,
      trust_model: pccKv.trust_model,
      semantics_blake3: pccKv.semantics_blake3,
      title: 'End-to-End Untrusted Rust `noble-lower compile-store-world` -> Consumer `noble-pcc verify-store-world-pcc` (`X86_64StoreWorldSem` + `nanoda_bin` 8 MB + `leanchecker-paranoid --fresh`) + AMD Zen 5 PROT_NONE Execution',
      timestamp_utc: new Date().toISOString(),
      host: os.hostname(),
      cpu_model: getCpuModel(),
      olean_files_in_proofs_dir: 0,
      trust_model_checks: {
        without_independent_kernel_flag: pccLeanOnly.trust_model,
        with_independent_kernel_flag: pccKv.trust_model,
      },
      programs: {
        wire_echo_be: {
          status: pccEcho.status,
          trust_model: pccEcho.trust_model,
          compiler_trust_role: compEcho.trust_role,
          caller_len: pccEcho.caller_len,
          linked_text_len: pccEcho.linked_text_len,
          frame_bytes: pccEcho.frame_bytes,
          static_stack_bound_bytes: pccEcho.static_stack_bound_bytes,
          linked_text_blake3: pccEcho.linked_text_blake3,
          raw_linked_text_blake3: pccEcho.raw_linked_text_blake3,
          verified_text_sha256: sha256Buf(echoVerifiedBuf),
          stmt_blake3: pccEcho.stmt_blake3,
          semantics_blake3: pccEcho.semantics_blake3,
          lean_ms: pccEcho.lean_ms,
          axioms: pccEcho.axioms,
          independent_kernel_recheck: pccEcho.independent_kernel_recheck,
        },
        kv_wire_tx: {
          status: pccKv.status,
          trust_model: pccKv.trust_model,
          compiler_trust_role: compKv.trust_role,
          caller_len: pccKv.caller_len,
          linked_text_len: pccKv.linked_text_len,
          frame_bytes: pccKv.frame_bytes,
          static_stack_bound_bytes: pccKv.static_stack_bound_bytes,
          callees: pccKv.callees.map((c) => ({
            name: c.name,
            target_offset: c.target_offset,
            byte_len: c.byte_len,
            raw_text_blake3: c.raw_text_blake3,
          })),
          linked_text_blake3: pccKv.linked_text_blake3,
          raw_linked_text_blake3: pccKv.raw_linked_text_blake3,
          verified_text_sha256: sha256Buf(kvVerifiedBuf),
          stmt_blake3: pccKv.stmt_blake3,
          semantics_blake3: pccKv.semantics_blake3,
          lean_ms: pccKv.lean_ms,
          axioms: pccKv.axioms,
          independent_kernel_recheck: pccKv.independent_kernel_recheck,
        },
      },
      zen5_prot_none_silicon: silicon,
      lying_compiler_negative_controls: negControls,
      verdict: 'PASS',
    };

    fs.mkdirSync(RECEIPTS_DIR, { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n');

    console.log('\n=== NSSA-2A RUST -> PCC STORE-WORLD E2E PASS ===');
    console.log('Receipt:', RECEIPT_PATH);
    console.log(
      `wire_echo_be (366 B): lean=${pccEcho.lean_ms}ms | nanoda_8mb=${pccEcho.independent_kernel_recheck.nanoda_ms}ms | leanchecker=${pccEcho.independent_kernel_recheck.leanchecker_paranoid_ms}ms | axioms=${JSON.stringify(pccEcho.axioms)}`
    );
    console.log(
      `kv_wire_tx (3030 B): lean=${pccKv.lean_ms}ms | nanoda_8mb=${pccKv.independent_kernel_recheck.nanoda_ms}ms | leanchecker=${pccKv.independent_kernel_recheck.leanchecker_paranoid_ms}ms | axioms=${JSON.stringify(pccKv.axioms)}`
    );
    console.log(
      `Zen 5 PROT_NONE silicon: ${silicon.kv_wire_tx.total_tx} kv_wire_tx (${silicon.kv_wire_tx.rejected_invariance_checked} rejected-frame invariance) + ${silicon.wire_echo_be.checks} wire_echo_be -> 0 mismatches, 0 SIGSEGV, 0 ABI clobbers`
    );
    console.log(
      `Negative controls (${negControls.length}/${negControls.length} rejected fail-closed):`,
      negControls.map((c) => `${c.name}=${c.error_code}`).join(', ')
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
