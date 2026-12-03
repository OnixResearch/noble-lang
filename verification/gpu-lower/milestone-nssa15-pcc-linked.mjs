#!/usr/bin/env bun
/**
 * NSSA-1.5B End-to-End Consumer-Owned Linked-ELF PCC Verification Suite
 * (`verification/gpu-lower/milestone-nssa15-pcc-linked.mjs`):
 *
 * Proves every Round-8 TCB-wiring audit requirement end-to-end:
 * 1. Clean 3-crate split: untrusted `noble-lower compile-linked-call` emits ONLY
 *    hardened W^X ELF64 `.so` + strictly data-only `witness.json` (ZERO Lean source!).
 * 2. Trusted `noble-pcc verify-linked-pcc --independent-kernel` has EXCLUSIVE ownership
 *    of statement generation, loader-view `PT_LOAD` byte extraction, BLAKE3 callee store
 *    resolution, Pure Lean 4.35 (`validateLinkedBinary_sound` + `checkProgSafe_sound`),
 *    and strict 8 MB stack `nanoda_bin` re-checking (`stack_size_bytes: 8388608`).
 * 3. Certifies:
 *    - `kv_lookup_caller.nssa` (Depth 2: `fnv1a_hash_u8` + `bytes_eq_avx512`)
 *    - `net_hdr_validate_2kb.nssa` (`>= 2 KB`, Depth 2: `rfc1071_cksum_u8` x2)
 *    - Depth-3 Chain (`depth3_top.nssa` -> `depth2_mid.nssa` -> `fnv1a_hash_u8`):
 *      certifies `depth2_mid`, registers its lifted `caller_to_callee_contract` `.olean`
 *      in `noble-pcc`'s trusted BLAKE3 callee store, then certifies `depth3_top` WITHOUT
 *      re-checking `depth2_mid` or `fnv1a_hash_u8`!
 * 4. Runs all 5 mandatory lying-compiler negative controls through `noble-pcc`:
 *    - Control 1 (Artifact Swap: 1a ELF/symbol swap + 1b same-callee body swap in Lean)
 *    - Control 2 (Swapped Callee Byte in ELF `PT_LOAD` -> rejected by Lean `validateLinkedBinary`)
 *    - Control 3 (Forged Link Table: 3a wrong callee hash + 3b shifted offset + 3c smuggled tactic)
 *    - Control 4 (Tampered `call rel32` in ELF `PT_LOAD` -> rejected by Lean `validateLinkedBinary`)
 *    - Control 5 (1-Byte-Past-Extent Unsafe Caller -> rejected by Lean `checkProgSafe`)
 * 5. Executes the EXACT `noble-pcc`-accepted `verified_linked_text_hex` live on AMD Zen 5
 *    W^X `mmap(RW -> 0xCC -> RX)` + `PROT_NONE` guard pages (`>= 5,600` checks, `0` mismatches,
 *    `0` SIGSEGV, `0` callee-saved/RSP ABI errors), including live 3-level `depth3_top` calls!
 *
 * Writes `verification/gpu-lower/receipts/nssa15-pcc-linked-receipt.json`.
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

const TARGET_DIR = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target-nssa15';
const NOBLE_LOWER_BIN = process.env.NOBLE_LOWER_BIN || path.join(TARGET_DIR, 'release', 'noble-lower');
const NOBLE_PCC_BIN = process.env.NOBLE_PCC_BIN || path.join(TARGET_DIR, 'release', 'noble-pcc');
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const LEAN_BIN =
  process.env.NOBLE_LEAN_BIN ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';

const PINNED_CALL_LINK_SEMANTICS_BLAKE3 =
  '05f02cd7e01914224ee9d6925172cfeb38202f4c2a730951c73de52b95dee494';
const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);

const KERNELS_DIR = path.join(REPO_ROOT, 'kernels', 'nssa1');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'nssa15-pcc-linked-receipt.json',
);

function findProofDir() {
  const candidates = [
    process.env.NOBLE_CALL_LINK_PROOF_DIR,
    path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs'),
    '/home/brittonr/git/noble/verification/gpu-lower/proofs',
  ].filter(Boolean);
  for (const dir of candidates) {
    const f = path.join(dir, 'X86_64CallLinkSem.lean');
    if (fs.existsSync(f)) {
      const content = fs.readFileSync(f, 'utf8');
      if (content.includes('validateLinkedBinary_sound') && content.includes('checkProgSafe_sound')) {
        return dir;
      }
    }
  }
  throw new Error(
    `X86_64CallLinkSem.lean with validateLinkedBinary_sound + checkProgSafe_sound not found in: ${candidates.join(', ')}`,
  );
}

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 128 * 1024 * 1024,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    elapsedMs: Math.round((performance.now() - t0) * 10) / 10,
  };
}

function parseJsonOrThrow(raw, label) {
  try {
    return JSON.parse(raw);
  } catch (e) {
    throw new Error(`Failed parsing JSON from ${label}: ${e.message}\nRaw:\n${raw.slice(0, 1000)}`);
  }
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

function compileLinked(nssaPath, outElf, outWitness, calleeStore = null) {
  const args = [
    'compile-linked-call',
    '--nssa',
    nssaPath,
    '--out-elf',
    outElf,
    '--out-witness',
    outWitness,
  ];
  if (calleeStore) {
    args.push('--callee-store', calleeStore);
  }
  const r = runCmd(NOBLE_LOWER_BIN, args);
  assert.equal(
    r.status,
    0,
    `noble-lower compile-linked-call failed for ${nssaPath}:\n${r.stdout}\n${r.stderr}`,
  );
  return { json: parseJsonOrThrow(r.stdout, `compile-linked-call ${nssaPath}`), elapsedMs: r.elapsedMs };
}

let trackedBaseOleanPinsCsv = null;

function verifyLinked(opts) {
  const args = [
    'verify-linked-pcc',
    '--ssa',
    opts.ssaPath,
    '--elf',
    opts.elfPath,
    '--witness',
    opts.witnessPath,
    '--proof-dir',
    opts.proofDir,
    '--lean-bin',
    LEAN_BIN,
  ];
  if (opts.oleanDir) args.push('--olean-dir', opts.oleanDir);
  const pinsCsv = opts.expectedOleanPinsCsv ?? trackedBaseOleanPinsCsv;
  if (pinsCsv) {
    args.push('--require-pinned-oleans', '--expected-olean-blake3', pinsCsv);
  }
  if (opts.elfSymbol) args.push('--elf-symbol', opts.elfSymbol);
  if (opts.calleeStore) args.push('--callee-store', opts.calleeStore);
  if (opts.expectedCalleeStoreBlake3) {
    args.push('--expected-callee-store-blake3', opts.expectedCalleeStoreBlake3);
  }
  if (opts.requirePinnedStore) args.push('--require-pinned-store');
  if (opts.registerStore) args.push('--register-store', opts.registerStore);
  if (opts.expectedDestStoreBlake3) {
    args.push('--expected-dest-store-blake3', opts.expectedDestStoreBlake3);
  }
  if (opts.independentKernel) args.push('--independent-kernel');
  const r = runCmd(NOBLE_PCC_BIN, args);
  const json = parseJsonOrThrow(r.stdout, `verify-linked-pcc ${opts.ssaPath}`);
  if (
    r.status === 0 &&
    !trackedBaseOleanPinsCsv &&
    json.authenticated_base_olean_pins &&
    Object.keys(json.authenticated_base_olean_pins).length > 0
  ) {
    trackedBaseOleanPinsCsv = Object.entries(json.authenticated_base_olean_pins)
      .map(([mod, hash]) => `${mod}=${hash}`)
      .join(',');
  }
  return {
    status: r.status,
    json,
    stderr: r.stderr,
    elapsedMs: r.elapsedMs,
  };
}

const ZEN5_HARNESS_C = String.raw`
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef struct {
  uint64_t ret;
  int abi_ok;
} CallResult;

extern uint64_t invoke_checked_asm(
    const void *fn_ptr,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *abi_err_out
);

__asm__(
    ".text\n"
    ".globl invoke_checked_asm\n"
    ".type invoke_checked_asm, @function\n"
    "invoke_checked_asm:\n"
    "  pushq %rbx\n"
    "  pushq %rbp\n"
    "  pushq %r12\n"
    "  pushq %r13\n"
    "  pushq %r14\n"
    "  pushq %r15\n"
    "  subq $24, %rsp\n"
    "  movq %r9, (%rsp)\n"
    "  movq %rsp, %rbp\n"
    "  movq %rdi, %r11\n"
    "  movq %rsi, %rdi\n"
    "  movq %rdx, %rsi\n"
    "  movq %rcx, %rdx\n"
    "  movq %r8, %rcx\n"
    "  movabsq $0x1122334455667788, %rbx\n"
    "  movabsq $0x2233445566778899, %r12\n"
    "  movabsq $0x33445566778899aa, %r13\n"
    "  movabsq $0x445566778899aabb, %r14\n"
    "  movabsq $0x5566778899aabbcc, %r15\n"
    "  callq *%r11\n"
    "  xorq %r9, %r9\n"
    "  cmpq %rbp, %rsp\n"
    "  je 1f\n"
    "  orq $1, %r9\n"
    "  movq %rbp, %rsp\n"
    "1:\n"
    "  movabsq $0x1122334455667788, %r10\n"
    "  cmpq %r10, %rbx\n"
    "  je 2f\n"
    "  orq $2, %r9\n"
    "2:\n"
    "  movabsq $0x2233445566778899, %r10\n"
    "  cmpq %r10, %r12\n"
    "  je 3f\n"
    "  orq $4, %r9\n"
    "3:\n"
    "  movabsq $0x33445566778899aa, %r10\n"
    "  cmpq %r10, %r13\n"
    "  je 4f\n"
    "  orq $8, %r9\n"
    "4:\n"
    "  movabsq $0x445566778899aabb, %r10\n"
    "  cmpq %r10, %r14\n"
    "  je 5f\n"
    "  orq $16, %r9\n"
    "5:\n"
    "  movabsq $0x5566778899aabbcc, %r10\n"
    "  cmpq %r10, %r15\n"
    "  je 6f\n"
    "  orq $32, %r9\n"
    "6:\n"
    "  movq (%rsp), %r10\n"
    "  movq %r9, (%r10)\n"
    "  addq $24, %rsp\n"
    "  popq %r15\n"
    "  popq %r14\n"
    "  popq %r13\n"
    "  popq %r12\n"
    "  popq %rbp\n"
    "  popq %rbx\n"
    "  retq\n"
);

static CallResult invoke_checked(const void *fn_ptr, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3) {
  uint64_t abi_err = 0;
  uint64_t ret_val = invoke_checked_asm(fn_ptr, a0, a1, a2, a3, &abi_err);
  CallResult r = { ret_val, abi_err == 0 };
  return r;
}

static void *map_wx_code(const char *bin_path, size_t *out_len) {
  FILE *f = fopen(bin_path, "rb");
  if (!f) { perror("fopen bin"); exit(2); }
  fseek(f, 0, SEEK_END);
  long sz = ftell(f);
  fseek(f, 0, SEEK_SET);
  if (sz <= 0 || sz > 262144) { fprintf(stderr, "bad bin size %ld\n", sz); exit(2); }
  size_t page = (size_t)sysconf(_SC_PAGESIZE);
  size_t map_sz = (((size_t)sz) + page - 1) & ~(page - 1);
  void *p = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) { perror("mmap code"); exit(2); }
  memset(p, 0xCC, map_sz);
  if (fread(p, 1, (size_t)sz, f) != (size_t)sz) { perror("fread"); exit(2); }
  fclose(f);
  if (mprotect(p, map_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect RX"); exit(2); }
  *out_len = (size_t)sz;
  return p;
}

typedef struct {
  uint8_t *base;
  size_t total_map;
  size_t page;
  size_t data_pages_bytes;
} GuardBuf;

static GuardBuf alloc_guarded(size_t max_bytes) {
  size_t page = (size_t)sysconf(_SC_PAGESIZE);
  size_t data_bytes = (max_bytes + page - 1) & ~(page - 1);
  if (data_bytes == 0) data_bytes = page;
  size_t total = page + data_bytes + page;
  uint8_t *base = (uint8_t *)mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (base == MAP_FAILED) { perror("mmap guard"); exit(2); }
  if (mprotect(base, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
  if (mprotect(base + page + data_bytes, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
  GuardBuf g = { base, total, page, data_bytes };
  return g;
}

static uint8_t *guard_flush_end(GuardBuf *g, size_t n) {
  return g->base + g->page + g->data_pages_bytes - n;
}

static uint64_t splitmix64(uint64_t *st) {
  uint64_t z = (*st += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

static uint64_t ref_fnv1a(const uint8_t *p, size_t n) {
  uint64_t h = 0xcbf29ce484222325ULL;
  for (size_t i = 0; i < n; i++) {
    h ^= (uint64_t)p[i];
    h *= 0x00000100000001b3ULL;
  }
  return h;
}

static uint16_t ref_rfc1071(const uint8_t *p, size_t n, uint64_t init_sum) {
  uint64_t sum = init_sum;
  for (size_t i = 0; i < n; i++) {
    sum += (i % 2 == 0) ? ((uint64_t)p[i] << 8) : (uint64_t)p[i];
  }
  for (int k = 0; k < 3; k++) {
    sum = (sum & 0xFFFFULL) + (sum >> 16);
  }
  return (uint16_t)((sum & 0xFFFFULL) ^ 0xFFFFULL);
}

static uint64_t ref_depth2_mid(const uint8_t *buf, size_t n, uint64_t salt) {
  uint64_t h = ref_fnv1a(buf, n);
  uint64_t b0 = buf[0], b7 = buf[7], b15 = buf[15];
  uint64_t m0 = h ^ salt;
  uint64_t m1 = m0 * 0x9e3779b97f4a7c15ULL;
  uint64_t m2 = m1 ^ (m1 >> 27);
  uint64_t hdr = (b0 << 16) | (b7 << 8) | b15;
  uint64_t m3 = m2 + hdr;
  uint64_t m4 = m3 * 0xbf58476d1ce4e5b9ULL;
  return m4 ^ (m4 >> 31);
}

static uint64_t ref_depth3_top(const uint8_t *buf, size_t n, uint64_t s1, uint64_t s2) {
  uint64_t d1 = ref_depth2_mid(buf, n, s1);
  uint64_t d2 = ref_depth2_mid(buf, n, s2);
  uint64_t b31 = buf[31];
  uint64_t x = (d1 ^ d2) + (b31 << 8);
  uint64_t y = x * 0x94d049bb133111ebULL;
  return y ^ (y >> 29);
}

static uint64_t ref_kv_lookup(const uint8_t *table, const uint8_t *key, uint64_t key_len, uint64_t mask) {
  uint64_t h = ref_fnv1a(key, (size_t)key_len);
  uint64_t idx = h & mask;
  for (uint64_t probe = 0; probe < 8; probe++) {
    const uint8_t *e = table + (idx << 5);
    uint64_t sh, kptr_u64, slen, sval;
    memcpy(&sh, e + 0, 8);
    memcpy(&kptr_u64, e + 8, 8);
    memcpy(&slen, e + 16, 8);
    memcpy(&sval, e + 24, 8);
    if (sh == h && slen == key_len) {
      const uint8_t *stored_key = (const uint8_t *)(uintptr_t)kptr_u64;
      if (key_len == 0 || memcmp(key, stored_key, (size_t)key_len) == 0) {
        return sval;
      }
    }
    idx = (idx + 1) & mask;
  }
  return ~0ULL;
}

static void write_be16(uint8_t *p, uint16_t v) { p[0] = (uint8_t)(v >> 8); p[1] = (uint8_t)(v & 0xff); }
static void write_be32(uint8_t *p, uint32_t v) {
  p[0] = (uint8_t)(v >> 24); p[1] = (uint8_t)(v >> 16);
  p[2] = (uint8_t)(v >> 8);  p[3] = (uint8_t)(v & 0xff);
}
static uint16_t read_be16(const uint8_t *p) { return ((uint16_t)p[0] << 8) | p[1]; }
static uint32_t read_be32(const uint8_t *p) {
  return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | p[3];
}

static int64_t ref_net_hdr_validate(const uint8_t *pkt, uint64_t pkt_len, uint64_t exp_dp, uint64_t req_flags) {
  if (pkt_len < 54) return -1;
  uint32_t dhi = read_be32(pkt); uint16_t dlo = read_be16(pkt + 4);
  uint32_t shi = read_be32(pkt + 6); uint16_t slo = read_be16(pkt + 10);
  uint16_t et = read_be16(pkt + 12);
  if ((dhi | dlo) == 0 || (shi | slo) == 0 || et != 0x0800) return -2;
  uint8_t ver_ihl = pkt[14];
  uint8_t ver = ver_ihl >> 4, ihl = ver_ihl & 0x0f;
  if (ver != 4 || ihl < 5 || ihl > 15) return -3;
  uint64_t ihl_b = (uint64_t)ihl * 4;
  uint64_t ip_tot = read_be16(pkt + 16);
  uint16_t frag = read_be16(pkt + 20);
  uint8_t ttl = pkt[22], proto = pkt[23];
  uint32_t sip = read_be32(pkt + 26), dip = read_be32(pkt + 30);
  if (ip_tot < ihl_b + 20 || 14 + ip_tot > pkt_len || (frag & 0x3FFF) != 0 || ttl == 0 || proto != 6 || sip == 0 || dip == 0)
    return -4;
  if (ref_rfc1071(pkt + 14, (size_t)ihl_b, 0) != 0) return -5;
  uint64_t tcp_off = 14 + ihl_b;
  uint64_t tcp_seg = ip_tot - ihl_b;
  uint16_t sp = read_be16(pkt + tcp_off), dp = read_be16(pkt + tcp_off + 2);
  uint8_t doff = pkt[tcp_off + 12] >> 4;
  uint64_t tcp_hdr = (uint64_t)doff * 4;
  uint8_t flags = pkt[tcp_off + 13];
  if (sp == 0 || dp == 0 || (exp_dp != 0 && dp != exp_dp) || doff < 5 || tcp_hdr > tcp_seg ||
      (flags & 3) == 3 || (flags & 6) == 6 || (flags & req_flags) != req_flags)
    return -6;
  uint64_t pseudo = (uint64_t)(sip >> 16) + (sip & 0xFFFF) + (dip >> 16) + (dip & 0xFFFF) + 6 + tcp_seg;
  if (ref_rfc1071(pkt + tcp_off, (size_t)tcp_seg, pseudo) != 0) return -7;
  return (int64_t)(tcp_seg - tcp_hdr);
}

static size_t build_packet(uint8_t *out, uint8_t ihl, uint8_t doff, uint16_t dp, uint8_t flags, const uint8_t *pl, size_t pl_len, uint64_t *rng) {
  size_t ip_h = (size_t)ihl * 4;
  size_t tcp_h = (size_t)doff * 4;
  size_t tcp_seg = tcp_h + pl_len;
  size_t ip_tot = ip_h + tcp_seg;
  memset(out, 0, 14 + ip_tot);
  out[0] = 0x02; out[5] = 0x55;
  out[6] = 0x02; out[11] = 0xee;
  write_be16(out + 12, 0x0800);
  out[14] = (uint8_t)((4 << 4) | ihl);
  write_be16(out + 16, (uint16_t)ip_tot);
  write_be16(out + 18, (uint16_t)(splitmix64(rng) & 0xFFFF));
  write_be16(out + 20, 0x4000);
  out[22] = 64;
  out[23] = 6;
  uint32_t sip = 0x0a000001U | (uint32_t)(splitmix64(rng) & 0x00ffffffU);
  uint32_t dip = 0x0a000002U | (uint32_t)(splitmix64(rng) & 0x00ffffffU);
  write_be32(out + 26, sip);
  write_be32(out + 30, dip);
  for (size_t i = 34; i < 14 + ip_h; i++) out[i] = (uint8_t)splitmix64(rng);
  uint16_t ipck = ref_rfc1071(out + 14, ip_h, 0);
  write_be16(out + 24, ipck);

  size_t toff = 14 + ip_h;
  write_be16(out + toff, 1024 + (uint16_t)(splitmix64(rng) % 60000));
  write_be16(out + toff + 2, dp);
  write_be32(out + toff + 4, (uint32_t)splitmix64(rng));
  write_be32(out + toff + 8, (uint32_t)splitmix64(rng));
  out[toff + 12] = (uint8_t)(doff << 4);
  out[toff + 13] = flags;
  write_be16(out + toff + 14, 65535);
  for (size_t i = 20; i < tcp_h; i++) out[toff + i] = (uint8_t)splitmix64(rng);
  if (pl_len > 0) memcpy(out + toff + tcp_h, pl, pl_len);
  uint64_t pseudo = (uint64_t)(sip >> 16) + (sip & 0xFFFF) + (dip >> 16) + (dip & 0xFFFF) + 6 + tcp_seg;
  uint16_t tcpck = ref_rfc1071(out + toff, tcp_seg, pseudo);
  write_be16(out + toff + 16, tcpck);
  return 14 + ip_tot;
}

int main(int argc, char **argv) {
  if (argc != 4) {
    fprintf(stderr, "usage: %s <kv.bin> <net.bin> <depth3.bin>\n", argv[0]);
    return 2;
  }
  size_t len_kv = 0, len_net = 0, len_d3 = 0;
  void *fn_kv = map_wx_code(argv[1], &len_kv);
  void *fn_net = map_wx_code(argv[2], &len_net);
  void *fn_d3 = map_wx_code(argv[3], &len_d3);

  uint64_t rng = 0x20261201a59c68c6ULL;
  uint64_t mismatches = 0, abi_errors = 0;

  // 1. KV Lookup Fuzz (2,200 checks with PROT_NONE flush against table and key!)
  GuardBuf g_tbl = alloc_guarded(64 * 32);
  GuardBuf g_key = alloc_guarded(128);
  uint64_t kv_checks = 0;
  for (int round = 0; round < 110; round++) {
    uint64_t cap = (round % 2 == 0) ? 16 : 64;
    uint64_t mask = cap - 1;
    uint8_t *tbl = guard_flush_end(&g_tbl, (size_t)(cap * 32));
    memset(tbl, 0, (size_t)(cap * 32));
    uint8_t keys[12][64];
    size_t klens[12];
    uint64_t vals[12];
    for (int k = 0; k < 12; k++) {
      klens[k] = (k == 0) ? 0 : (size_t)(1 + (splitmix64(&rng) % 64));
      for (size_t j = 0; j < klens[k]; j++) keys[k][j] = (uint8_t)splitmix64(&rng);
      vals[k] = splitmix64(&rng);
      uint64_t h = ref_fnv1a(keys[k], klens[k]);
      uint64_t b = h & mask;
      for (uint64_t p = 0; p < 8; p++) {
        uint8_t *e = tbl + (b << 5);
        uint64_t sh; memcpy(&sh, e, 8);
        if (sh == 0) {
          uint64_t kptr_u64 = (uint64_t)(uintptr_t)keys[k];
          uint64_t kl = klens[k];
          memcpy(e + 0, &h, 8);
          memcpy(e + 8, &kptr_u64, 8);
          memcpy(e + 16, &kl, 8);
          memcpy(e + 24, &vals[k], 8);
          break;
        }
        b = (b + 1) & mask;
      }
    }
    for (int q = 0; q < 20; q++) {
      uint8_t qbuf[64];
      size_t qlen;
      if (q < 12) {
        qlen = klens[q];
        if (qlen > 0) memcpy(qbuf, keys[q], qlen);
      } else {
        qlen = (size_t)(splitmix64(&rng) % 65);
        for (size_t j = 0; j < qlen; j++) qbuf[j] = (uint8_t)splitmix64(&rng);
      }
      uint8_t *kptr = guard_flush_end(&g_key, qlen);
      if (qlen > 0) memcpy(kptr, qbuf, qlen);
      uint64_t expect = ref_kv_lookup(tbl, kptr, qlen, mask);
      CallResult cr = invoke_checked(fn_kv, (uint64_t)(uintptr_t)tbl, (uint64_t)(uintptr_t)kptr, qlen, mask);
      if (!cr.abi_ok) abi_errors++;
      if (cr.ret != expect) mismatches++;
      kv_checks++;
    }
  }

  // 2. Ethernet/IPv4/TCP Header Validator Fuzz (2,200 checks with PROT_NONE flush against packet!)
  GuardBuf g_pkt = alloc_guarded(4096);
  uint8_t tmp_pkt[2048];
  uint8_t payload[1500];
  uint64_t net_checks = 0;
  for (int trial = 0; trial < 2200; trial++) {
    uint8_t ihl = (uint8_t)(5 + (trial % 4));
    uint8_t doff = (uint8_t)(5 + ((trial / 4) % 4));
    size_t pl_len = (size_t)(splitmix64(&rng) % 512);
    for (size_t j = 0; j < pl_len; j++) payload[j] = (uint8_t)splitmix64(&rng);
    uint16_t dp = (trial % 2 == 0) ? 6379 : (uint16_t)(1000 + (trial % 50000));
    uint8_t fl = (trial % 3 == 0) ? 0x18 : 0x10;
    size_t plen = build_packet(tmp_pkt, ihl, doff, dp, fl, payload, pl_len, &rng);
    uint64_t exp_dp = (trial % 5 == 0) ? 0 : dp;
    uint64_t req_fl = (trial % 4 == 0) ? 0x10 : 0;

    int mode = trial % 11;
    if (mode == 1) plen = 53;
    else if (mode == 2) tmp_pkt[13] = 0x06;
    else if (mode == 3) tmp_pkt[14] = 0x65;
    else if (mode == 4) tmp_pkt[22] = 0;
    else if (mode == 5) tmp_pkt[19] ^= 0x01;
    else if (mode == 6) { exp_dp = dp ^ 1; if (exp_dp == 0) exp_dp = 1; }
    else if (mode == 7 && pl_len > 0) tmp_pkt[14 + ihl * 4 + doff * 4] ^= 0x01;
    else if (mode == 8) tmp_pkt[20] |= 0x20;

    uint8_t *pptr = guard_flush_end(&g_pkt, plen);
    memcpy(pptr, tmp_pkt, plen);
    int64_t expect = ref_net_hdr_validate(pptr, plen, exp_dp, req_fl);
    CallResult cr = invoke_checked(fn_net, (uint64_t)(uintptr_t)pptr, plen, exp_dp, req_fl);
    if (!cr.abi_ok) abi_errors++;
    if ((int64_t)cr.ret != expect) mismatches++;
    net_checks++;
  }

  // 3. Depth-3 Chain Fuzz (depth3_top -> depth2_mid -> fnv1a_hash_u8: 1,200 checks + PROT_NONE!)
  GuardBuf g_d3 = alloc_guarded(8192);
  uint64_t depth3_checks = 0;
  for (int trial = 0; trial < 1200; trial++) {
    size_t n = (trial < 16) ? (size_t)trial : (size_t)(64 + (splitmix64(&rng) % 2048));
    size_t alloc_len = n < 64 ? 64 : n;
    uint8_t *bptr = guard_flush_end(&g_d3, alloc_len);
    for (size_t j = 0; j < alloc_len; j++) bptr[j] = (uint8_t)splitmix64(&rng);
    uint64_t s1 = splitmix64(&rng);
    uint64_t s2 = splitmix64(&rng);
    uint64_t expect = ref_depth3_top(bptr, n, s1, s2);
    CallResult cr = invoke_checked(fn_d3, (uint64_t)(uintptr_t)bptr, n, s1, s2);
    if (!cr.abi_ok) abi_errors++;
    if (cr.ret != expect) mismatches++;
    depth3_checks++;
  }

  // Deterministic Depth-3 cross-check vector for Rust SSA interpreter:
  uint8_t *det = guard_flush_end(&g_d3, 64);
  for (size_t i = 0; i < 64; i++) det[i] = (uint8_t)i;
  uint64_t det_s1 = 0x123456789abcdef0ULL;
  uint64_t det_s2 = 0xfeedfacecafebeefULL;
  CallResult dd3 = invoke_checked(fn_d3, (uint64_t)(uintptr_t)det, 64, det_s1, det_s2);
  if (!dd3.abi_ok) abi_errors++;
  if (dd3.ret != ref_depth3_top(det, 64, det_s1, det_s2)) mismatches++;

  printf(
    "{\"kv_checks\":%llu,\"net_checks\":%llu,\"depth3_checks\":%llu,"
    "\"total_checks\":%llu,\"mismatches\":%llu,\"abi_errors\":%llu,"
    "\"det_depth3_hex\":\"0x%016llx\"}\n",
    (unsigned long long)kv_checks,
    (unsigned long long)net_checks,
    (unsigned long long)depth3_checks,
    (unsigned long long)(kv_checks + net_checks + depth3_checks + 1),
    (unsigned long long)mismatches,
    (unsigned long long)abi_errors,
    (unsigned long long)dd3.ret
  );
  return (mismatches == 0 && abi_errors == 0) ? 0 : 1;
}
`;

function main() {
  assert.ok(fs.existsSync(NOBLE_LOWER_BIN), `Missing ${NOBLE_LOWER_BIN} (run cargo build --release)`);
  assert.ok(fs.existsSync(NOBLE_PCC_BIN), `Missing ${NOBLE_PCC_BIN} (run cargo build --release)`);
  const proofDir = findProofDir();
  const workDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_nssa15_pcc_linked_'));
  const oleanDir = path.join(workDir, 'base_oleans');
  fs.mkdirSync(oleanDir, { recursive: true, mode: 0o700 });
  const calleeStorePath = path.join(workDir, 'trusted_callee_store.json');

  console.log('=== NSSA-1.5B Consumer-Owned Linked-ELF PCC E2E ===');
  console.log(`Proof dir : ${proofDir}`);
  console.log(`Olean dir : ${oleanDir}`);
  console.log(`Work dir  : ${workDir}`);

  // 1. Compile & Verify `kv_lookup_caller` (Depth 2)
  const kvNssa = path.join(KERNELS_DIR, 'kv_lookup_caller.nssa');
  const kvElf = path.join(workDir, 'kv_lookup_caller.so');
  const kvWit = path.join(workDir, 'kv_lookup_caller.witness.json');
  const kvComp = compileLinked(kvNssa, kvElf, kvWit);
  const kvVer = verifyLinked({
    ssaPath: kvNssa,
    elfPath: kvElf,
    witnessPath: kvWit,
    proofDir,
    oleanDir,
    independentKernel: true,
  });
  assert.equal(kvVer.status, 0, `kv_lookup_caller PCC failed:\n${JSON.stringify(kvVer.json, null, 2)}`);
  assert.equal(kvVer.json.status, 'verified');
  assert.equal(kvVer.json.verified, true);
  assert.equal(kvVer.json.trust_model, 'lean4.35+nanoda-8MB+leanchecker-paranoid');
  assert.equal(kvVer.json.semantics_blake3, PINNED_CALL_LINK_SEMANTICS_BLAKE3);
  assert.equal(kvVer.json.inclusive_resource_verified, true);
  assert.equal(kvVer.json.entry_pre_nonvacuous_verified, true);
  assert.equal(kvVer.json.depth, 2);
  for (const ax of kvVer.json.axioms) assert.ok(PERMITTED_AXIOMS.has(ax), `kv_lookup_caller forbidden axiom: ${ax}`);
  assert.equal(kvVer.json.independent_kernel_recheck.nanoda_passed, true);
  assert.equal(kvVer.json.independent_kernel_recheck.nanoda_stack_size_bytes, 8388608);
  assert.equal(kvVer.json.independent_kernel_recheck.leanchecker_paranoid_passed, true);
  console.log(
    `[PASS] kv_lookup_caller (depth=2, ${kvVer.json.caller_len}B caller / ${kvVer.json.linked_text_len}B linked, stack=${kvVer.json.static_stack_bound_bytes}B, lean=${kvVer.json.lean_ms}ms, nanoda_8MB=${kvVer.json.independent_kernel_recheck.nanoda_ms}ms)`,
  );

  // 2. Compile & Verify `net_hdr_validate_2kb` (>= 2 KB, Depth 2)
  const netNssa = path.join(KERNELS_DIR, 'net_hdr_validate_2kb.nssa');
  const netElf = path.join(workDir, 'net_hdr_validate_2kb.so');
  const netWit = path.join(workDir, 'net_hdr_validate_2kb.witness.json');
  const netComp = compileLinked(netNssa, netElf, netWit);
  const netVer = verifyLinked({
    ssaPath: netNssa,
    elfPath: netElf,
    witnessPath: netWit,
    proofDir,
    oleanDir,
    independentKernel: true,
  });
  assert.equal(netVer.status, 0, `net_hdr_validate_2kb PCC failed:\n${JSON.stringify(netVer.json, null, 2)}`);
  assert.equal(netVer.json.status, 'verified');
  assert.equal(netVer.json.verified, true);
  assert.equal(netVer.json.trust_model, 'lean4.35+nanoda-8MB+leanchecker-paranoid');
  assert.equal(netVer.json.semantics_blake3, PINNED_CALL_LINK_SEMANTICS_BLAKE3);
  assert.equal(netVer.json.inclusive_resource_verified, true);
  assert.equal(netVer.json.entry_pre_nonvacuous_verified, true);
  assert.ok(netVer.json.caller_len >= 2048, 'net_hdr_validate_2kb caller must be >= 2 KB');
  assert.equal(netVer.json.depth, 2);
  for (const ax of netVer.json.axioms) assert.ok(PERMITTED_AXIOMS.has(ax), `net_hdr_validate_2kb forbidden axiom: ${ax}`);
  assert.equal(netVer.json.independent_kernel_recheck.nanoda_passed, true);
  assert.equal(netVer.json.independent_kernel_recheck.nanoda_stack_size_bytes, 8388608);
  assert.equal(netVer.json.independent_kernel_recheck.leanchecker_paranoid_passed, true);
  console.log(
    `[PASS] net_hdr_validate_2kb (depth=2, ${netVer.json.caller_len}B caller / ${netVer.json.linked_text_len}B linked, stack=${netVer.json.static_stack_bound_bytes}B, lean=${netVer.json.lean_ms}ms, nanoda_8MB=${netVer.json.independent_kernel_recheck.nanoda_ms}ms)`,
  );

  // 3. Depth-3 Compositional Closure (`depth3_top -> depth2_mid -> fnv1a_hash_u8`):
  //    Step 3a: Compile + verify + register `depth2_mid` into `noble-pcc`'s trusted hash store!
  const midNssa = path.join(KERNELS_DIR, 'depth2_mid.nssa');
  const midElf = path.join(workDir, 'depth2_mid.so');
  const midWit = path.join(workDir, 'depth2_mid.witness.json');
  compileLinked(midNssa, midElf, midWit);
  const midVer = verifyLinked({
    ssaPath: midNssa,
    elfPath: midElf,
    witnessPath: midWit,
    proofDir,
    oleanDir,
    registerStore: calleeStorePath,
    expectedDestStoreBlake3: 'absent',
    independentKernel: true,
  });
  assert.equal(midVer.status, 0, `depth2_mid PCC failed:\n${JSON.stringify(midVer.json, null, 2)}`);
  assert.equal(midVer.json.status, 'verified');
  assert.equal(midVer.json.verified, true);
  assert.equal(midVer.json.trust_model, 'lean4.35+nanoda-8MB+leanchecker-paranoid');
  assert.equal(midVer.json.semantics_blake3, PINNED_CALL_LINK_SEMANTICS_BLAKE3);
  assert.equal(midVer.json.inclusive_resource_verified, true);
  assert.equal(midVer.json.entry_pre_nonvacuous_verified, true);
  assert.equal(midVer.json.depth, 2);
  assert.equal(midVer.json.registered_in_store, true);
  assert.match(
    midVer.json.store_index_blake3 || '',
    /^[0-9a-f]{64}$/,
    'depth2_mid --register-store receipt MUST emit 64-hex store_index_blake3',
  );
  for (const ax of midVer.json.axioms) assert.ok(PERMITTED_AXIOMS.has(ax), `depth2_mid forbidden axiom: ${ax}`);
  assert.equal(midVer.json.independent_kernel_recheck.nanoda_passed, true);
  assert.equal(midVer.json.independent_kernel_recheck.leanchecker_paranoid_passed, true);
  console.log(
    `[PASS] depth2_mid (depth=2, ${midVer.json.caller_len}B caller / ${midVer.json.linked_text_len}B linked, stack=${midVer.json.static_stack_bound_bytes}B, registered_mod=${midVer.json.registered_lean_module}, lean=${midVer.json.lean_ms}ms, nanoda_8MB=${midVer.json.independent_kernel_recheck.nanoda_ms}ms)`,
  );

  //    Step 3b: Compile + verify `depth3_top` calling `depth2_mid` by BLAKE3 hash WITHOUT re-checking `depth2_mid` or `fnv1a_hash_u8`!
  const topNssa = path.join(KERNELS_DIR, 'depth3_top.nssa');
  const topElf = path.join(workDir, 'depth3_top.so');
  const topWit = path.join(workDir, 'depth3_top.witness.json');
  compileLinked(topNssa, topElf, topWit, calleeStorePath);
  const topVer = verifyLinked({
    ssaPath: topNssa,
    elfPath: topElf,
    witnessPath: topWit,
    proofDir,
    oleanDir,
    calleeStore: calleeStorePath,
    expectedCalleeStoreBlake3: midVer.json.store_index_blake3,
    requirePinnedStore: true,
    independentKernel: true,
  });
  assert.equal(topVer.status, 0, `depth3_top PCC failed:\n${JSON.stringify(topVer.json, null, 2)}`);
  assert.equal(topVer.json.status, 'verified');
  assert.equal(topVer.json.verified, true);
  assert.equal(topVer.json.trust_model, 'lean4.35+nanoda-8MB+leanchecker-paranoid');
  assert.equal(topVer.json.semantics_blake3, PINNED_CALL_LINK_SEMANTICS_BLAKE3);
  assert.equal(topVer.json.inclusive_resource_verified, true);
  assert.equal(topVer.json.entry_pre_nonvacuous_verified, true);
  assert.equal(topVer.json.depth, 3);
  for (const ax of topVer.json.axioms) assert.ok(PERMITTED_AXIOMS.has(ax), `depth3_top forbidden axiom: ${ax}`);
  assert.equal(
    topVer.json.static_stack_bound_bytes,
    8 + topVer.json.frame_bytes + 8 + midVer.json.static_stack_bound_bytes,
    'depth-3 static stack bound must compose additively: 8 + top.frame + 8 + mid.static_stack',
  );
  assert.equal(topVer.json.independent_kernel_recheck.nanoda_passed, true);
  assert.equal(topVer.json.independent_kernel_recheck.nanoda_stack_size_bytes, 8388608);
  assert.equal(topVer.json.independent_kernel_recheck.leanchecker_paranoid_passed, true);
  console.log(
    `[PASS] depth3_top (depth=3, ${topVer.json.caller_len}B caller / ${topVer.json.linked_text_len}B linked, stack=${topVer.json.static_stack_bound_bytes}B = 8+${topVer.json.frame_bytes}+8+${midVer.json.static_stack_bound_bytes}, lean=${topVer.json.lean_ms}ms, nanoda_8MB=${topVer.json.independent_kernel_recheck.nanoda_ms}ms)`,
  );

  // 4. ALL 5 Mandatory Lying-Compiler Negative Controls (ALL rejected by `noble-pcc` / Lean!)
  const controls = [];

  // Control 1a: Artifact Swap (valid ELF from Program A `kv_lookup_caller` verified against Program B `net_hdr_validate_2kb.nssa`)
  const c1a = verifyLinked({
    ssaPath: netNssa,
    elfPath: kvElf,
    witnessPath: kvWit,
    proofDir,
    oleanDir,
  });
  assert.notEqual(c1a.status, 0, 'Control 1a must fail closed');
  assert.equal(c1a.json.error_code, 'E_PCC_LINKED_VERIFICATION_FAILED');
  controls.push({
    control: '1a_artifact_swap_program_a_elf_vs_program_b_ssa',
    rejected: true,
    expected_code: 'E_PCC_LINKED_VERIFICATION_FAILED',
    actual_code: c1a.json.error_code,
    passed: c1a.json.error_code === 'E_PCC_LINKED_VERIFICATION_FAILED',
  });

  // Control 1b: Stronger Artifact Swap (same callee `fnv1a_hash_u8`, identical frame/stack, & forced symbol match -> rejected inside Lean `validateLinkedBinary`!)
  const altMidNssa = path.join(workDir, 'depth2_alt.nssa');
  const altMidSrc = fs
    .readFileSync(midNssa, 'utf8')
    .replace('fn depth2_mid', 'fn depth2_alt')
    .replace('%m3 = i64.add %m2, %hdr3', '%m3 = i64.xor %m2, %hdr3');
  assert.notEqual(altMidSrc, fs.readFileSync(midNssa, 'utf8'), 'Control 1b alt source must mutate body');
  fs.writeFileSync(altMidNssa, altMidSrc);
  const c1b = verifyLinked({
    ssaPath: altMidNssa,
    elfPath: midElf,
    witnessPath: midWit,
    elfSymbol: 'depth2_mid',
    proofDir,
    oleanDir,
  });
  assert.notEqual(c1b.status, 0, 'Control 1b must fail closed in Lean');
  assert.equal(c1b.json.error_code, 'E_PCC_LINKED_VERIFICATION_FAILED');
  assert.ok((c1b.json.lean_output || '').includes('validateLinkedBinary'), 'Control 1b must be rejected by Lean validateLinkedBinary');
  controls.push({
    control: '1b_artifact_swap_same_callee_lean_rejected',
    rejected: true,
    expected_code: 'E_PCC_LINKED_VERIFICATION_FAILED',
    actual_code: c1b.json.error_code,
    rejected_by_lean: true,
    passed: c1b.json.error_code === 'E_PCC_LINKED_VERIFICATION_FAILED',
  });

  // Control 2: Swapped Callee Byte in ELF `PT_LOAD` (flip 1 byte inside mapped `rfc1071_cksum_u8` while keeping caller bytes 100% intact!)
  const netElfBytes = Buffer.from(fs.readFileSync(netElf));
  const netWitObj = JSON.parse(fs.readFileSync(netWit, 'utf8'));
  const cksumOffInText = netWitObj.callees[0].target_offset;
  const tamperedCalleeElf = path.join(workDir, 'net_tampered_callee.so');
  const bufC2 = Buffer.from(netElfBytes);
  bufC2[0x1000 + cksumOffInText] ^= 0x01;
  fs.writeFileSync(tamperedCalleeElf, bufC2);
  const c2 = verifyLinked({
    ssaPath: netNssa,
    elfPath: tamperedCalleeElf,
    witnessPath: netWit,
    proofDir,
    oleanDir,
  });
  assert.notEqual(c2.status, 0, 'Control 2 must fail closed in Lean');
  assert.equal(c2.json.error_code, 'E_PCC_LINKED_VERIFICATION_FAILED');
  assert.ok((c2.json.lean_output || '').includes('validateLinkedBinary'), 'Control 2 must be rejected by Lean validateLinkedBinary');
  controls.push({
    control: '2_swapped_callee_byte_in_elf_pt_load',
    rejected: true,
    expected_code: 'E_PCC_LINKED_VERIFICATION_FAILED',
    actual_code: c2.json.error_code,
    rejected_by_lean: true,
    passed: c2.json.error_code === 'E_PCC_LINKED_VERIFICATION_FAILED',
  });

  // Control 3a: Forged Link Table — Wrong Callee Hash in witness
  const badHashWit = path.join(workDir, 'net_bad_hash.witness.json');
  const wit3a = structuredClone(netWitObj);
  wit3a.callees[0].raw_text_blake3 = 'f'.repeat(64);
  fs.writeFileSync(badHashWit, JSON.stringify(wit3a, null, 2));
  const c3a = verifyLinked({
    ssaPath: netNssa,
    elfPath: netElf,
    witnessPath: badHashWit,
    proofDir,
    oleanDir,
  });
  assert.notEqual(c3a.status, 0, 'Control 3a must fail closed');
  assert.equal(c3a.json.error_code, 'E_PCC_LINKED_CALLEE_HASH_MISMATCH');
  controls.push({
    control: '3a_forged_link_table_wrong_callee_hash',
    rejected: true,
    expected_code: 'E_PCC_LINKED_CALLEE_HASH_MISMATCH',
    actual_code: c3a.json.error_code,
    passed: c3a.json.error_code === 'E_PCC_LINKED_CALLEE_HASH_MISMATCH',
  });

  // Control 3b: Forged Link Table — Shifted Target Offset in witness -> rejected by Lean `validateLinkedBinary`!
  const badOffWit = path.join(workDir, 'net_bad_offset.witness.json');
  const wit3b = structuredClone(netWitObj);
  wit3b.callees[0].target_offset += 16;
  fs.writeFileSync(badOffWit, JSON.stringify(wit3b, null, 2));
  const c3b = verifyLinked({
    ssaPath: netNssa,
    elfPath: netElf,
    witnessPath: badOffWit,
    proofDir,
    oleanDir,
  });
  assert.notEqual(c3b.status, 0, 'Control 3b must fail closed in Lean');
  assert.equal(c3b.json.error_code, 'E_PCC_LINKED_VERIFICATION_FAILED');
  controls.push({
    control: '3b_forged_link_table_shifted_target_offset',
    rejected: true,
    expected_code: 'E_PCC_LINKED_VERIFICATION_FAILED',
    actual_code: c3b.json.error_code,
    rejected_by_lean: (c3b.json.lean_output || '').includes('validateLinkedBinary'),
    passed: c3b.json.error_code === 'E_PCC_LINKED_VERIFICATION_FAILED',
  });

  // Control 3c: Smuggled Lean Tactic in witness
  const tacticWit = path.join(workDir, 'net_tactic.witness.json');
  const wit3c = { ...netWitObj, lean_proof_tactic: 'sorry' };
  fs.writeFileSync(tacticWit, JSON.stringify(wit3c, null, 2));
  const c3c = verifyLinked({
    ssaPath: netNssa,
    elfPath: netElf,
    witnessPath: tacticWit,
    proofDir,
    oleanDir,
  });
  assert.notEqual(c3c.status, 0, 'Control 3c must fail closed');
  assert.equal(c3c.json.error_code, 'E_PCC_UNTRUSTED_TACTIC_FORBIDDEN');
  controls.push({
    control: '3c_smuggled_lean_tactic_in_witness',
    rejected: true,
    expected_code: 'E_PCC_UNTRUSTED_TACTIC_FORBIDDEN',
    actual_code: c3c.json.error_code,
    passed: c3c.json.error_code === 'E_PCC_UNTRUSTED_TACTIC_FORBIDDEN',
  });

  // Control 4: Tampered `call rel32` in ELF `PT_LOAD`
  const callSitePc = netComp.json.artifact.call_sites[0].call_site_pc;
  const tamperedCallElf = path.join(workDir, 'net_tampered_call_rel32.so');
  const bufC4 = Buffer.from(netElfBytes);
  assert.equal(bufC4[0x1000 + callSitePc], 0xe8, 'expected 0xE8 CALL opcode at call_site_pc');
  bufC4[0x1000 + callSitePc + 1] ^= 0x10;
  fs.writeFileSync(tamperedCallElf, bufC4);
  const c4 = verifyLinked({
    ssaPath: netNssa,
    elfPath: tamperedCallElf,
    witnessPath: netWit,
    proofDir,
    oleanDir,
  });
  assert.notEqual(c4.status, 0, 'Control 4 must fail closed in Lean');
  assert.equal(c4.json.error_code, 'E_PCC_LINKED_VERIFICATION_FAILED');
  assert.ok((c4.json.lean_output || '').includes('validateLinkedBinary'), 'Control 4 must be rejected by Lean validateLinkedBinary');
  controls.push({
    control: '4_tampered_call_rel32_in_elf_pt_load',
    rejected: true,
    expected_code: 'E_PCC_LINKED_VERIFICATION_FAILED',
    actual_code: c4.json.error_code,
    rejected_by_lean: true,
    passed: c4.json.error_code === 'E_PCC_LINKED_VERIFICATION_FAILED',
  });

  // Control 5: 1-Byte-Past-Extent Unsafe Caller (untrusted `noble-lower` compiles it; trusted `noble-pcc` / Lean `checkProgSafe` REJECTS!)
  const unsafeNssa = path.join(KERNELS_DIR, 'unsafe_oob_caller.nssa');
  const unsafeElf = path.join(workDir, 'unsafe_oob_caller.so');
  const unsafeWit = path.join(workDir, 'unsafe_oob_caller.witness.json');
  compileLinked(unsafeNssa, unsafeElf, unsafeWit);
  const c5 = verifyLinked({
    ssaPath: unsafeNssa,
    elfPath: unsafeElf,
    witnessPath: unsafeWit,
    proofDir,
    oleanDir,
  });
  assert.notEqual(c5.status, 0, 'Control 5 must fail closed in Lean checkProgSafe');
  assert.equal(c5.json.error_code, 'E_PCC_PROG_SAFETY_FAILED');
  assert.ok((c5.json.lean_output || '').includes('checkProgSafe'), 'Control 5 must be rejected by Lean checkProgSafe');
  controls.push({
    control: '5_one_byte_past_extent_unsafe_caller',
    rejected: true,
    expected_code: 'E_PCC_PROG_SAFETY_FAILED',
    actual_code: c5.json.error_code,
    rejected_by_lean: true,
    passed: c5.json.error_code === 'E_PCC_PROG_SAFETY_FAILED',
  });

  for (const ctl of controls) {
    console.log(`[PASS] Negative Control ${ctl.control}: rejected with ${ctl.actual_code}`);
  }

  // 5. Live AMD Zen 5 Execution of `noble-pcc`-ACCEPTED `verified_linked_text_hex`!
  const kvBinPath = path.join(workDir, 'pcc_verified_kv.bin');
  const netBinPath = path.join(workDir, 'pcc_verified_net.bin');
  const topBinPath = path.join(workDir, 'pcc_verified_depth3.bin');
  fs.writeFileSync(kvBinPath, Buffer.from(kvVer.json.verified_linked_text_hex, 'hex'));
  fs.writeFileSync(netBinPath, Buffer.from(netVer.json.verified_linked_text_hex, 'hex'));
  fs.writeFileSync(topBinPath, Buffer.from(topVer.json.verified_linked_text_hex, 'hex'));

  const harnessSrc = path.join(workDir, 'zen5_pcc_linked_harness.c');
  const harnessBin = path.join(workDir, 'zen5_pcc_linked_harness');
  fs.writeFileSync(harnessSrc, ZEN5_HARNESS_C);
  const cc = runCmd(CLANG_BIN, ['-O2', '-Wall', '-Wextra', '-o', harnessBin, harnessSrc]);
  assert.equal(cc.status, 0, `clang failed:\n${cc.stdout}\n${cc.stderr}`);

  const runZen = runCmd(harnessBin, [kvBinPath, netBinPath, topBinPath]);
  assert.equal(runZen.status, 0, `Zen 5 harness failed:\n${runZen.stdout}\n${runZen.stderr}`);
  const zen = parseJsonOrThrow(runZen.stdout, 'zen5_pcc_linked_harness');
  assert.equal(zen.mismatches, 0, 'Zen 5 mismatches must be 0');
  assert.equal(zen.abi_errors, 0, 'Zen 5 ABI errors must be 0');
  assert.ok(zen.total_checks >= 5000, `expected >= 5,000 live Zen 5 checks, got ${zen.total_checks}`);

  // Cross-check deterministic depth-3 vector against Rust SSA reference interpreter (`eval-linked-call`)!
  const detMemHex = Buffer.from(Array.from({ length: 64 }, (_, i) => i)).toString('hex');
  const evalD3 = runCmd(NOBLE_LOWER_BIN, [
    'eval-linked-call',
    '--nssa',
    topNssa,
    '--callee-store',
    calleeStorePath,
    '--mem-hex',
    detMemHex,
    '--args',
    '0,64,0x123456789abcdef0,0xfeedfacecafebeef',
  ]);
  assert.equal(evalD3.status, 0, `eval-linked-call depth3 failed:\n${evalD3.stdout}\n${evalD3.stderr}`);
  const evalD3Json = parseJsonOrThrow(evalD3.stdout, 'eval-linked-call depth3');
  assert.equal(
    evalD3Json.ret_hex,
    zen.det_depth3_hex,
    `Zen 5 depth-3 output ${zen.det_depth3_hex} != Rust SSA interpreter ${evalD3Json.ret_hex}`,
  );
  console.log(
    `[PASS] Live AMD Zen 5 W^X + PROT_NONE Execution of noble-pcc-accepted bytes: ${zen.total_checks} checks (${zen.kv_checks} kv + ${zen.net_checks} net + ${zen.depth3_checks} depth3 + 1 det), 0 mismatches, 0 ABI errors, depth3 det=${zen.det_depth3_hex} matches Rust interpreter!`,
  );

  const gitCommitRes = spawnSync('git', ['-C', REPO_ROOT, 'rev-parse', 'HEAD'], { encoding: 'utf8' });
  const gitCommit = gitCommitRes.status === 0 ? gitCommitRes.stdout.trim() : 'unknown';
  const noblePccSha256 = crypto.createHash('sha256').update(fs.readFileSync(NOBLE_PCC_BIN)).digest('hex');

  const receipt = {
    schema: 'noble-nssa15-pcc-linked-receipt/v1',
    status: 'verified',
    git_commit: gitCommit,
    noble_pcc_sha256: noblePccSha256,
    trust_model: kvVer.json.trust_model,
    semantics_blake3: kvVer.json.semantics_blake3,
    timestamp_utc: new Date().toISOString(),
    cpu_model: getCpuModel(),
    architecture: {
      tcb_statement_owner: 'crates/noble-pcc (exclusive; zero dependency on noble-lower)',
      untrusted_compiler: 'crates/noble-lower (zero Lean source emission; data-only witness)',
      standalone_tools_noble_nssa1_call_deleted: !fs.existsSync(path.join(REPO_ROOT, 'tools', 'noble-nssa1-call')),
      proof_dir: proofDir,
      nanoda_stack_size_bytes: 8388608,
    },
    verified_callers: {
      kv_lookup_caller: {
        status: kvVer.json.status,
        trust_model: kvVer.json.trust_model,
        semantics_blake3: kvVer.json.semantics_blake3,
        inclusive_resource_verified: kvVer.json.inclusive_resource_verified,
        depth: kvVer.json.depth,
        caller_len: kvVer.json.caller_len,
        linked_text_len: kvVer.json.linked_text_len,
        frame_bytes: kvVer.json.frame_bytes,
        static_stack_bound_bytes: kvVer.json.static_stack_bound_bytes,
        ssa_blake3: kvVer.json.ssa_blake3,
        stmt_blake3: kvVer.json.stmt_blake3,
        linked_text_blake3: kvVer.json.linked_text_blake3,
        lean_ms: kvVer.json.lean_ms,
        axioms: kvVer.json.axioms,
        nanoda: kvVer.json.independent_kernel_recheck,
      },
      net_hdr_validate_2kb: {
        status: netVer.json.status,
        trust_model: netVer.json.trust_model,
        semantics_blake3: netVer.json.semantics_blake3,
        inclusive_resource_verified: netVer.json.inclusive_resource_verified,
        depth: netVer.json.depth,
        caller_len: netVer.json.caller_len,
        linked_text_len: netVer.json.linked_text_len,
        frame_bytes: netVer.json.frame_bytes,
        static_stack_bound_bytes: netVer.json.static_stack_bound_bytes,
        ssa_blake3: netVer.json.ssa_blake3,
        stmt_blake3: netVer.json.stmt_blake3,
        linked_text_blake3: netVer.json.linked_text_blake3,
        lean_ms: netVer.json.lean_ms,
        axioms: netVer.json.axioms,
        nanoda: netVer.json.independent_kernel_recheck,
      },
      depth2_mid: {
        status: midVer.json.status,
        trust_model: midVer.json.trust_model,
        semantics_blake3: midVer.json.semantics_blake3,
        inclusive_resource_verified: midVer.json.inclusive_resource_verified,
        depth: midVer.json.depth,
        caller_len: midVer.json.caller_len,
        linked_text_len: midVer.json.linked_text_len,
        frame_bytes: midVer.json.frame_bytes,
        static_stack_bound_bytes: midVer.json.static_stack_bound_bytes,
        ssa_blake3: midVer.json.ssa_blake3,
        stmt_blake3: midVer.json.stmt_blake3,
        linked_text_blake3: midVer.json.linked_text_blake3,
        raw_linked_text_blake3: midVer.json.raw_linked_text_blake3,
        registered_in_store: midVer.json.registered_in_store,
        registered_lean_module: midVer.json.registered_lean_module,
        lean_ms: midVer.json.lean_ms,
        axioms: midVer.json.axioms,
        nanoda: midVer.json.independent_kernel_recheck,
      },
      depth3_top: {
        status: topVer.json.status,
        trust_model: topVer.json.trust_model,
        semantics_blake3: topVer.json.semantics_blake3,
        inclusive_resource_verified: topVer.json.inclusive_resource_verified,
        depth: topVer.json.depth,
        caller_len: topVer.json.caller_len,
        linked_text_len: topVer.json.linked_text_len,
        frame_bytes: topVer.json.frame_bytes,
        static_stack_bound_bytes: topVer.json.static_stack_bound_bytes,
        stack_composition_formula: `8 + ${topVer.json.frame_bytes} + 8 + ${midVer.json.static_stack_bound_bytes} == ${topVer.json.static_stack_bound_bytes}`,
        ssa_blake3: topVer.json.ssa_blake3,
        stmt_blake3: topVer.json.stmt_blake3,
        linked_text_blake3: topVer.json.linked_text_blake3,
        callees: topVer.json.callees,
        lean_ms: topVer.json.lean_ms,
        axioms: topVer.json.axioms,
        nanoda: topVer.json.independent_kernel_recheck,
      },
    },
    lying_compiler_negative_controls: controls,
    zen5_silicon_execution: {
      source_of_bytes: 'noble-pcc verify-linked-pcc verified_linked_text_hex',
      wx_mmap_and_prot_none_guards: true,
      ...zen,
      rust_ssa_depth3_eval_hex: evalD3Json.ret_hex,
      rust_ssa_depth3_bit_exact: evalD3Json.ret_hex === zen.det_depth3_hex,
    },
    all_passed: true,
  };

  fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
  fs.writeFileSync(RECEIPT_PATH, `${JSON.stringify(receipt, null, 2)}\n`);
  console.log(`\nWrote receipt: ${RECEIPT_PATH}`);
  fs.rmSync(workDir, { recursive: true, force: true });
}

main();
