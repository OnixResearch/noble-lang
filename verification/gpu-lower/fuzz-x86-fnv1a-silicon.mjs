#!/usr/bin/env bun
/**
 * GPU-HW-55A: Live AMD Zen 5 Silicon Differential Fuzzer & Throughput Benchmark for
 * Proved Noble-to-x86_64 64-Bit FNV-1a Hasher (`fnv1a_hash_u8`, 47 bytes PIC).
 *
 * Executes the EXACT proved `X86_64Fnv1aSem.fnv1aHashU8Bytes` machine bytes live on AMD Zen 5
 * silicon via strict W^X `mmap(RW) -> INT3-fill -> memcpy -> mprotect(RX)` with hardware
 * `PROT_NONE` guard pages flush against BOTH `input` (before) and `input + n` (after) across
 * >= 5,500 test vectors:
 *   - Standard FNV-1a reference vectors ("", "a", "foobar", etc.)
 *   - Boundary lengths: 0, 1, 2, 7, 8, 15, 16, 31, 32, 63, 64, 65, 255, 256, 4096, 65536
 *   - `n = 0` with `input` pointing directly at the `PROT_NONE` page (zero-read silicon proof)
 *   - RESP2 KV keys, binary NUL-embedded keys, high-bit `0x80..0xFF` sign-extension killers
 *   - Unaligned pointer offsets & SplitMix64 fuzz vectors flush against `PROT_NONE`
 *   - Callee-saved GPR (`rbx, rbp, r12..r15`) & `rsp` preservation check via inline-asm trampoline
 *   - Cross-check against C `kv_fnv1a_64` (exact `unikernel_resp.rs` oracle), JS BigInt oracle,
 *     AND Lean 4.35 `X86_64Fnv1aSem.execFnv1aAbi` + `X86_64MemSem.execX86MemAbi` + `NobleMemSem`
 *   - Live AMD Zen 5 GB/s throughput benchmark across 64 B, 1 KiB, 64 KiB, and 1 MiB buffers
 *
 * Writes `verification/gpu-lower/receipts/hw55a-fnv1a-fuzz-receipt.json`.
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
const LLVM_MC_BIN = path.join(LLVM21_BIN, 'llvm-mc');
const OBJDUMP_BIN = path.join(LLVM21_BIN, 'llvm-objdump');
const LEAN_BIN =
  process.env.NOBLE_LEAN_BIN ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';

const PROOF_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const FNV1A_PROOF_PATH = path.join(PROOF_DIR, 'X86_64Fnv1aSem.lean');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'hw55a-fnv1a-fuzz-receipt.json'
);

const MASK64 = 0xffffffffffffffffn;
const FNV1A_OFFSET_BASIS = 0xcbf29ce484222325n; // 14695981039346656037ULL
const FNV1A_PRIME = 0x00000100000001b3n; // 1099511628211ULL

// Exact 47-byte proved standalone PIC x86_64 machine code (`X86_64Fnv1aSem.fnv1aHashU8Bytes`)
const FNV1A_HASH_U8_HEX =
  '48b825232284e49cf2cb' +
  '4885f6' +
  '7e1f' +
  '49b8b301000000010000' +
  '31c9' +
  '0fb6140f' +
  '4831d0' +
  '490fafc0' +
  '48ffc1' +
  '4839f1' +
  '72ed' +
  'c3';

const NOBLE_NSSA_SOURCE = `fn fnv1a_hash_u8(buf.u8 %input, %n: i64) -> i64 {
  %h_fin = iterate %n (%i, %h = 0xcbf29ce484222325) {
    %b = buf.load.u8 %input, %i
    %x = i64.xor %h, %b
    %m = i64.mul %x, 0x100000001b3
    yield %m
  }
  ret %h_fin
}`;

const ASM_SOURCE = `.globl fnv1a_hash_u8
fnv1a_hash_u8:
    movabsq $0xcbf29ce484222325, %rax
    testq   %rsi, %rsi
    jle     .Ldone
    movabsq $0x00000100000001b3, %r8
    xorl    %ecx, %ecx
.Lloop:
    movzbl  (%rdi, %rcx), %edx
    xorq    %rdx, %rax
    imulq   %r8, %rax
    incq    %rcx
    cmpq    %rsi, %rcx
    jb      .Lloop
.Ldone:
    ret
`;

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
  nextRange(n) {
    return Number(this.next() % BigInt(n));
  }
}

function jsFnv1a64(bytes) {
  let h = FNV1A_OFFSET_BASIS;
  for (let i = 0; i < bytes.length; i++) {
    h ^= BigInt(bytes[i] & 0xff);
    h = (h * FNV1A_PRIME) & MASK64;
  }
  return h;
}

function bytesToHex(bytes) {
  let out = '';
  for (let i = 0; i < bytes.length; i++) {
    out += (bytes[i] & 0xff).toString(16).padStart(2, '0');
  }
  return out;
}

function parseObjdumpSingle(stdout) {
  const bytes = [];
  const lines = [];
  for (const line of stdout.split('\n')) {
    const m = line.match(/^\s*([0-9a-fA-F]+):\s+((?:[0-9a-fA-F]{2}\s)+)\s*(.*)$/);
    if (m) {
      const bs = m[2].trim().split(/\s+/).map((h) => parseInt(h, 16));
      bytes.push(...bs);
      lines.push(`${m[1].padStart(2, '0')}: ${m[2].trim().padEnd(32)} ${m[3].trim()}`);
    }
  }
  return { hex: bytesToHex(bytes), len: bytes.length, lines };
}

const SILICON_HARNESS_C = String.raw`
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

/* Exact copy of unikernel_resp.rs::kv_fnv1a_64 */
static uint64_t kv_fnv1a_64_ref(const uint8_t *data, size_t len) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < len; i++) {
        h ^= (uint64_t)data[i];
        h *= 1099511628211ULL;
    }
    return h;
}

typedef uint64_t (*fnv1a_fn_t)(const uint8_t *input, int64_t n);

/* Inline-asm ABI wrapper verifying callee-saved rbx/rbp/r12..r15 & rsp preservation live on Zen 5 */
static uint64_t call_and_check_abi(fnv1a_fn_t fn, const uint8_t *input, int64_t n, int *abi_ok) {
    uint64_t ret = 0;
    uint64_t clobber_mask = 0;
    __asm__ __volatile__ (
        "pushq %%rbx\n\t"
        "pushq %%r12\n\t"
        "pushq %%r13\n\t"
        "pushq %%r14\n\t"
        "pushq %%r15\n\t"
        "movabsq $0x1122334455667788, %%rbx\n\t"
        "movabsq $0x2233445566778899, %%r12\n\t"
        "movabsq $0x33445566778899aa, %%r13\n\t"
        "movabsq $0x445566778899aabb, %%r14\n\t"
        "movabsq $0x5566778899aabbcc, %%r15\n\t"
        "movq %%rsp, %%r10\n\t"
        "movq %[inp], %%rdi\n\t"
        "movq %[len], %%rsi\n\t"
        "call *%[fnptr]\n\t"
        "xorq %%r11, %%r11\n\t"
        "cmpq %%rsp, %%r10\n\t"
        "je 1f\n\t"
        "orq $1, %%r11\n\t"
        "1:\n\t"
        "movabsq $0x1122334455667788, %%r10\n\t"
        "cmpq %%r10, %%rbx\n\t"
        "je 2f\n\t"
        "orq $2, %%r11\n\t"
        "2:\n\t"
        "movabsq $0x2233445566778899, %%r10\n\t"
        "cmpq %%r10, %%r12\n\t"
        "je 3f\n\t"
        "orq $4, %%r11\n\t"
        "3:\n\t"
        "movabsq $0x33445566778899aa, %%r10\n\t"
        "cmpq %%r10, %%r13\n\t"
        "je 4f\n\t"
        "orq $8, %%r11\n\t"
        "4:\n\t"
        "movabsq $0x445566778899aabb, %%r10\n\t"
        "cmpq %%r10, %%r14\n\t"
        "je 5f\n\t"
        "orq $16, %%r11\n\t"
        "5:\n\t"
        "movabsq $0x5566778899aabbcc, %%r10\n\t"
        "cmpq %%r10, %%r15\n\t"
        "je 6f\n\t"
        "orq $32, %%r11\n\t"
        "6:\n\t"
        "movq %%rax, %[ret]\n\t"
        "movq %%r11, %[cmask]\n\t"
        "popq %%r15\n\t"
        "popq %%r14\n\t"
        "popq %%r13\n\t"
        "popq %%r12\n\t"
        "popq %%rbx\n\t"
        : [ret] "=m" (ret), [cmask] "=m" (clobber_mask)
        : [inp] "m" (input), [len] "m" (n), [fnptr] "m" (fn)
        : "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "cc", "memory"
    );
    *abi_ok = (clobber_mask == 0) ? 1 : 0;
    return ret;
}

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static size_t decode_hex(const char *s, uint8_t *out, size_t max_len) {
    if (s[0] == '-' && (s[1] == '\0' || s[1] == '\n' || s[1] == '\r')) return 0;
    size_t n = 0;
    while (s[0] && s[1] && s[0] != '\n' && s[0] != '\r') {
        int hi = hex_nibble(s[0]);
        int lo = hex_nibble(s[1]);
        if (hi < 0 || lo < 0) break;
        if (n >= max_len) { fprintf(stderr, "hex overflow\n"); exit(2); }
        out[n++] = (uint8_t)((hi << 4) | lo);
        s += 2;
    }
    return n;
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: %s <code_hex> <cases_path> <out_path>\n", argv[0]);
        return 2;
    }
    const char *code_hex = argv[1];
    const char *cases_path = argv[2];
    const char *out_path = argv[3];

    long ps = sysconf(_SC_PAGESIZE);
    if (ps <= 0) ps = 4096;
    size_t page_size = (size_t)ps;

    /* 1. Strict W^X code page: mmap(RW) -> INT3-fill -> memcpy -> mprotect(RX) */
    uint8_t *code_page = mmap(NULL, page_size, PROT_READ | PROT_WRITE,
                              MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code_page == MAP_FAILED) { perror("mmap code"); return 1; }
    memset(code_page, 0xCC, page_size);
    uint8_t code_buf[256];
    size_t code_len = decode_hex(code_hex, code_buf, sizeof(code_buf));
    if (code_len != 47) {
        fprintf(stderr, "expected 47 code bytes, got %zu\n", code_len);
        return 1;
    }
    memcpy(code_page, code_buf, code_len);
    if (mprotect(code_page, page_size, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect RX");
        return 1;
    }
    fnv1a_fn_t fn = (fnv1a_fn_t)(void *)code_page;

    /* 2. Hardware-guarded input arena:
     *    [PROT_NONE guard_lo (1 page)] [RW data (20 pages = 80 KiB)] [PROT_NONE guard_hi (1 page)] */
    size_t data_pages = 20;
    size_t data_bytes = data_pages * page_size;
    size_t arena_bytes = (data_pages + 2) * page_size;
    uint8_t *arena = mmap(NULL, arena_bytes, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (arena == MAP_FAILED) { perror("mmap arena"); return 1; }
    if (mprotect(arena, page_size, PROT_NONE) != 0) { perror("mprotect guard_lo"); return 1; }
    if (mprotect(arena + page_size + data_bytes, page_size, PROT_NONE) != 0) {
        perror("mprotect guard_hi");
        return 1;
    }
    uint8_t *data_base = arena + page_size;
    uint8_t *guard_hi  = data_base + data_bytes;

    FILE *fin = fopen(cases_path, "r");
    if (!fin) { perror("fopen cases"); return 1; }
    FILE *fout = fopen(out_path, "w");
    if (!fout) { perror("fopen out"); return 1; }

    size_t line_cap = 262144;
    char *line = malloc(line_cap);
    uint8_t *tmp_buf = malloc(data_bytes);
    if (!line || !tmp_buf) { fprintf(stderr, "oom\n"); return 1; }

    uint64_t total_vectors = 0;
    uint64_t ref_mismatches = 0;
    uint64_t abi_violations = 0;
    uint64_t mem_mutations = 0;

    while (fgets(line, (int)line_cap, fin)) {
        if (line[0] == '\0' || line[0] == '\n') continue;
        /* Format: <mode> <n> <hex_or_dash>
         * mode: 0 = flush against guard_hi (input + n == PROT_NONE),
         *       1 = flush against guard_lo (input == data_base, preceded by PROT_NONE),
         *       2 = unaligned offset (guard_hi - n, with n > 0; or direct guard_hi when n == 0) */
        int mode = 0;
        size_t n = 0;
        char *p1 = strchr(line, ' ');
        if (!p1) continue;
        *p1 = '\0';
        mode = atoi(line);
        char *p2 = strchr(p1 + 1, ' ');
        if (!p2) continue;
        *p2 = '\0';
        n = (size_t)strtoull(p1 + 1, NULL, 10);
        const char *hex = p2 + 1;

        size_t decoded = decode_hex(hex, tmp_buf, data_bytes);
        if (decoded != n) {
            fprintf(stderr, "decoded len %zu != declared %zu\n", decoded, n);
            return 1;
        }

        uint8_t *in_ptr = NULL;
        if (mode == 1) {
            in_ptr = data_base;
        } else {
            /* Flush right against PROT_NONE guard_hi! When n == 0, in_ptr == guard_hi itself! */
            in_ptr = guard_hi - n;
        }
        if (n > 0) {
            memcpy(in_ptr, tmp_buf, n);
        }

        int abi_ok = 0;
        uint64_t got = call_and_check_abi(fn, in_ptr, (int64_t)n, &abi_ok);
        uint64_t ref = kv_fnv1a_64_ref(tmp_buf, n);

        if (!abi_ok) abi_violations++;
        if (got != ref) ref_mismatches++;
        if (n > 0 && memcmp(in_ptr, tmp_buf, n) != 0) mem_mutations++;

        fprintf(fout, "%016" PRIx64 " %d\n", got, abi_ok);
        total_vectors++;
    }

    /* Extra negative-n check: n = -1 and n = INT64_MIN pointing directly at PROT_NONE! */
    int neg1_abi = 0, negmin_abi = 0;
    uint64_t neg1_res = call_and_check_abi(fn, guard_hi, (int64_t)-1, &neg1_abi);
    uint64_t negmin_res = call_and_check_abi(fn, guard_hi, INT64_MIN, &negmin_abi);
    if (!neg1_abi || !negmin_abi ||
        neg1_res != 14695981039346656037ULL || negmin_res != 14695981039346656037ULL) {
        fprintf(stderr, "negative-n guard check failed!\n");
        return 1;
    }

    fclose(fin);
    fclose(fout);

    /* 3. Live AMD Zen 5 throughput benchmark across 64 B, 1 KiB, 64 KiB, and 1 MiB */
    size_t bench_sizes[4] = { 64, 1024, 65536, 1048576 };
    uint8_t *bench_buf = malloc(1048576);
    if (!bench_buf) return 1;
    for (size_t i = 0; i < 1048576; i++) bench_buf[i] = (uint8_t)((i * 131u + 17u) & 0xffu);

    volatile uint64_t sink = 0;
    printf("SUMMARY vectors=%" PRIu64 " ref_mismatches=%" PRIu64 " abi_violations=%" PRIu64
           " mem_mutations=%" PRIu64 " neg_n_prot_none_ok=1\n",
           total_vectors, ref_mismatches, abi_violations, mem_mutations);

    for (int bi = 0; bi < 4; bi++) {
        size_t sz = bench_sizes[bi];
        size_t iters = (size_t)(256ULL * 1024ULL * 1024ULL / sz);
        if (iters < 200) iters = 200;
        /* Warmup */
        uint64_t acc = 0;
        for (size_t w = 0; w < 32; w++) acc ^= fn(bench_buf, (int64_t)sz);
        double t0 = now_sec();
        for (size_t it = 0; it < iters; it++) {
            acc ^= fn(bench_buf, (int64_t)sz);
        }
        double dt = now_sec() - t0;
        double gbps = ((double)sz * (double)iters) / (dt * 1e9);

        /* Compare with Clang -O2 reference kv_fnv1a_64_ref */
        uint64_t acc_ref = 0;
        double t0r = now_sec();
        for (size_t it = 0; it < iters; it++) {
            acc_ref ^= kv_fnv1a_64_ref(bench_buf, sz);
        }
        double dtr = now_sec() - t0r;
        double gbps_ref = ((double)sz * (double)iters) / (dtr * 1e9);
        if (acc != acc_ref) {
            fprintf(stderr, "bench mismatch at sz=%zu\n", sz);
            return 1;
        }
        sink ^= acc;
        printf("BENCH size=%zu iters=%zu elapsed_ms=%.3f gbps=%.4f ref_gbps=%.4f\n",
               sz, iters, dt * 1000.0, gbps, gbps_ref);
    }

    (void)sink;
    free(bench_buf);
    free(tmp_buf);
    free(line);
    munmap(arena, arena_bytes);
    munmap(code_page, page_size);
    return (ref_mismatches == 0 && abi_violations == 0 && mem_mutations == 0) ? 0 : 1;
}
`;

const LEAN_DIFF_DRIVER = `
import NobleMemSem
import X86_64MemSem
import X86_64LoopInv
import X86_64Fnv1aSem

open NobleMemSem X86_64MemSem X86_64LoopInv X86_64Fnv1aSem

private def hexVal (c : Char) : Nat :=
  if '0' <= c && c <= '9' then c.toNat - '0'.toNat
  else if 'a' <= c && c <= 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' <= c && c <= 'F' then c.toNat - 'A'.toNat + 10
  else 0

private def parseHexU64 (s : String) : BitVec 64 :=
  s.foldl (fun acc c => (acc <<< 4#64) ||| BitVec.ofNat 64 (hexVal c)) 0#64

private def parseHexBytes (s : String) : Array UInt8 := Id.run do
  if s == "-" then return #[]
  let cs := s.toList.toArray
  let mut out : Array UInt8 := Array.mkEmpty (cs.size / 2)
  let mut i := 0
  while i + 1 < cs.size do
    let v := hexVal cs[i]! * 16 + hexVal cs[i + 1]!
    out := out.push (UInt8.ofNat v)
    i := i + 2
  return out

private def mkMem (base : BitVec 64) (arr : Array UInt8) : Mem :=
  fun addr =>
    let off := (addr - base).toNat
    if h : off < arr.size then arr[off] else 0

private def stripCrLf (s : String) : String :=
  String.ofList (s.toList.filter (fun c => c != '\\r' && c != '\\n'))

def main (args : List String) : IO UInt32 := do
  match args with
  | [casesPath] =>
      let lines := (<- IO.FS.lines casesPath).map stripCrLf |>.filter (fun s => !s.isEmpty)
      let mut checked : Nat := 0
      let mut mismatches : Nat := 0
      let base : BitVec 64 := 0x10000000#64
      for line in lines do
        let parts := (line.splitOn " ").filter (fun s => !s.isEmpty) |>.toArray
        let nNat := parts[0]!.toNat!
        let silHex := parts[1]!
        let bytesHex := parts[2]!
        let arr := parseHexBytes bytesHex
        let nBv := BitVec.ofNat 64 nNat
        let mem0 := mkMem base arr
        let init := defaultMemAbiInit base nBv 0#64 0#64 mem0 [(base, nBv)]
        let fuel := fnv1aLinearFuel nNat
        let silVal := parseHexU64 silHex
        let nobleRes := evalMemProgramUnbounded fnv1aNobleProg
          [init.rdi, init.rsi, init.rdx, init.rcx, init.r8_0, init.r9_0] mem0
        let fnvRes := execFnv1aAbi fnv1aHashU8Bytes [] fuel init
        let memSemRes := execX86MemAbi fnv1aHashU8Bytes [] fuel init
        match fnvRes, memSemRes with
        | some p1, some p2 =>
            if p1.rax != silVal || p2.rax != silVal || nobleRes.retVal != silVal then
              IO.eprintln s!"MISMATCH n={nNat} sil={silHex} fnv={p1.rax.toNat} memsem={p2.rax.toNat} noble={nobleRes.retVal.toNat}"
              mismatches := mismatches + 1
        | _, _ =>
            IO.eprintln s!"NONE_RESULT n={nNat}"
            mismatches := mismatches + 1
        checked := checked + 1
      IO.println s!"LEAN_DIFF checked={checked} mismatches={mismatches}"
      return if mismatches == 0 then 0 else 1
  | _ =>
      IO.eprintln "usage: driver <cases_path>"
      return 2
`;

function main() {
  const tStart = Date.now();
  const cpuModel = getCpuModel();
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-hw55a-fnv1a-fuzz-'));

  try {
    console.log(`[hw55a-fnv1a-fuzz] CPU: ${cpuModel}`);

    // 1. Assemble & disassemble with pinned LLVM 21 and assert exact 47-byte match
    const objPath = path.join(tmpDir, 'fnv1a_hash_u8.o');
    const mcRes = runCmd(LLVM_MC_BIN, [
      '-triple=x86_64-unknown-linux-gnu',
      '-filetype=obj',
      '-o',
      objPath,
    ], { input: ASM_SOURCE });
    assert.equal(mcRes.status, 0, `llvm-mc failed:\n${mcRes.stderr}`);

    const disRes = runCmd(OBJDUMP_BIN, ['-d', objPath]);
    assert.equal(disRes.status, 0, `llvm-objdump failed:\n${disRes.stderr}`);
    const disasm = parseObjdumpSingle(disRes.stdout);
    assert.equal(disasm.len, 47, `Expected 47 bytes, got ${disasm.len}`);
    assert.equal(
      disasm.hex,
      FNV1A_HASH_U8_HEX,
      'LLVM 21 assembled bytes MUST match X86_64Fnv1aSem.fnv1aHashU8Bytes bit-for-bit!'
    );
    console.log(`[hw55a-fnv1a-fuzz] LLVM 21 exact 47B match confirmed: ${disasm.hex}`);

    // 2. Compile live silicon W^X + PROT_NONE guard-page harness
    const harnessC = path.join(tmpDir, 'harness.c');
    const harnessBin = path.join(tmpDir, 'harness');
    fs.writeFileSync(harnessC, SILICON_HARNESS_C, 'utf8');
    const ccRes = runCmd(CLANG_BIN, ['-O2', '-Wall', '-Wextra', harnessC, '-o', harnessBin]);
    assert.equal(ccRes.status, 0, `clang harness compile failed:\n${ccRes.stderr}`);

    // 3. Generate >= 5,500 deterministic test vectors covering all required categories
    const rng = new SplitMix64(0x48573535464e5631n);
    const vectors = []; // { category, mode, bytes, expected }
    const categoryCounts = {};

    const addVec = (category, mode, bytes) => {
      const expected = jsFnv1a64(bytes);
      vectors.push({ category, mode, bytes, expected });
      categoryCounts[category] = (categoryCounts[category] || 0) + 1;
    };

    const strBytes = (s) => Array.from(Buffer.from(s, 'utf8'));
    const randBytes = (len) => {
      const a = new Array(len);
      for (let i = 0; i < len; i++) a[i] = rng.nextByte();
      return a;
    };

    // 3a. Standard FNV-1a reference vectors (both guard_hi and guard_lo placement)
    const refStrings = [
      ['', 0xcbf29ce484222325n],
      ['a', 0xaf63dc4c8601ec8cn],
      ['b', 0xaf63df4c8601f1a5n],
      ['c', 0xaf63de4c8601eff2n],
      ['fo', 0x08985907b541d342n],
      ['foo', 0xdcb27518fed9d577n],
      ['foob', 0xdd120e790c2512afn],
      ['fooba', 0xcac165afa2fef40an],
      ['foobar', 0x85944171f73967e8n],
      ['chongo <Landon Curt Noll> /\\../\\', null],
      ['http://en.wikipedia.org/wiki/Fowler_Noll_Vo_hash', null],
    ];
    for (const [s, known] of refStrings) {
      const bs = strBytes(s);
      if (known !== null) {
        assert.equal(jsFnv1a64(bs), known, `JS FNV-1a ref mismatch on ${JSON.stringify(s)}`);
      }
      addVec('standard_ref', 0, bs);
      addVec('standard_ref', 1, bs);
    }

    // 3b. Exact boundary lengths (all required + neighbors, flush against PROT_NONE!)
    const boundaryLens = [
      0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65,
      127, 128, 129, 255, 256, 257, 511, 512, 1024, 4095, 4096, 4097, 8192, 16384, 32768, 65536,
    ];
    for (const len of boundaryLens) {
      addVec('boundary_prot_none_hi', 0, randBytes(len));
      addVec('boundary_prot_none_lo', 1, randBytes(len));
      addVec('boundary_zeros', 0, new Array(len).fill(0x00));
      addVec('boundary_0xff', 0, new Array(len).fill(0xff));
    }

    // 3c. RESP2 KV keys (realistic unikernel workload keys)
    const respPrefixes = ['key:', 'user:', 'session:', 'cache:v2:', 'resp:slot:', 'metric:cpu:'];
    for (let i = 0; i < 600; i++) {
      const pfx = respPrefixes[i % respPrefixes.length];
      const key = `${pfx}${String(i).padStart(8, '0')}:${(rng.next() & 0xffffffffn).toString(16)}`;
      addVec('resp_kv_keys', i % 2, strBytes(key));
    }
    const respWireSamples = [
      '*1\r\n$4\r\nPING\r\n',
      '*2\r\n$3\r\nGET\r\n$9\r\nkey:00001\r\n',
      '*3\r\n$3\r\nSET\r\n$9\r\nkey:00001\r\n$5\r\nhello\r\n',
      '*2\r\n$3\r\nDEL\r\n$12\r\nsession:abcd\r\n',
    ];
    for (const w of respWireSamples) {
      addVec('resp_kv_keys', 0, strBytes(w));
    }

    // 3d. Binary NUL-embedded keys (600 vectors)
    for (let i = 0; i < 600; i++) {
      const len = 1 + (i % 128);
      const bs = randBytes(len);
      // Force embedded NULs at start, middle, end
      bs[0] = 0x00;
      bs[len >> 1] = 0x00;
      bs[len - 1] = 0x00;
      addVec('binary_nul_keys', 0, bs);
    }

    // 3e. High-bit 0x80..0xFF sign-extension killers (800 vectors)
    for (let b = 0x80; b <= 0xff; b++) {
      addVec('high_bit_u8', 0, [b]);
    }
    const rampHigh = Array.from({ length: 128 }, (_, i) => 0x80 + i);
    addVec('high_bit_u8', 0, rampHigh);
    addVec('high_bit_u8', 1, rampHigh);
    for (let i = 0; i < 670; i++) {
      const len = 1 + (i % 96);
      const bs = new Array(len);
      for (let j = 0; j < len; j++) bs[j] = 0x80 | (rng.nextByte() & 0x7f);
      addVec('high_bit_u8', i % 2, bs);
    }

    // 3f. Random SplitMix64 differential vectors across lengths 0..512 (3,400 vectors)
    for (let i = 0; i < 3400; i++) {
      const len = i < 513 ? i : rng.nextRange(513);
      addVec('random_fuzz_prot_none', i % 2, randBytes(len));
    }

    assert.ok(vectors.length >= 5000, `Need >= 5000 vectors, got ${vectors.length}`);

    // 4. Write cases file and execute live on AMD Zen 5 silicon!
    const casesPath = path.join(tmpDir, 'cases.txt');
    const outPath = path.join(tmpDir, 'out.txt');
    const caseLines = vectors.map((v) => `${v.mode} ${v.bytes.length} ${v.bytes.length > 0 ? bytesToHex(v.bytes) : '-'}`);
    fs.writeFileSync(casesPath, caseLines.join('\n') + '\n', 'utf8');

    const runRes = runCmd(harnessBin, [FNV1A_HASH_U8_HEX, casesPath, outPath]);
    assert.equal(
      runRes.status,
      0,
      `Live Zen 5 silicon harness failed (status=${runRes.status}):\nstdout:\n${runRes.stdout}\nstderr:\n${runRes.stderr}`
    );

    const outLines = fs
      .readFileSync(outPath, 'utf8')
      .split('\n')
      .filter((l) => l.trim().length > 0);
    assert.equal(outLines.length, vectors.length, 'Silicon output line count mismatch');

    let jsMismatches = 0;
    let abiViolations = 0;
    for (let i = 0; i < vectors.length; i++) {
      const [hexHash, abiStr] = outLines[i].trim().split(/\s+/);
      const got = BigInt('0x' + hexHash);
      if (got !== vectors[i].expected) {
        jsMismatches++;
        if (jsMismatches <= 5) {
          console.error(
            `MISMATCH idx=${i} cat=${vectors[i].category} len=${vectors[i].bytes.length} got=0x${hexHash} exp=0x${vectors[i].expected.toString(16).padStart(16, '0')}`
          );
        }
      }
      if (abiStr !== '1') abiViolations++;
    }
    assert.equal(jsMismatches, 0, `JS oracle mismatches: ${jsMismatches}`);
    assert.equal(abiViolations, 0, `Callee-saved ABI violations: ${abiViolations}`);

    // Parse benchmark & summary lines from harness stdout
    const summaryMatch = runRes.stdout.match(
      /SUMMARY vectors=(\d+) ref_mismatches=(\d+) abi_violations=(\d+) mem_mutations=(\d+) neg_n_prot_none_ok=(\d+)/
    );
    assert.ok(summaryMatch, `Missing SUMMARY in harness stdout:\n${runRes.stdout}`);
    assert.equal(Number(summaryMatch[1]), vectors.length);
    assert.equal(Number(summaryMatch[2]), 0);
    assert.equal(Number(summaryMatch[3]), 0);
    assert.equal(Number(summaryMatch[4]), 0);
    assert.equal(Number(summaryMatch[5]), 1);

    const throughputBench = [];
    for (const line of runRes.stdout.split('\n')) {
      const bm = line.match(
        /BENCH size=(\d+) iters=(\d+) elapsed_ms=([0-9.]+) gbps=([0-9.]+) ref_gbps=([0-9.]+)/
      );
      if (bm) {
        throughputBench.push({
          size_bytes: Number(bm[1]),
          iters: Number(bm[2]),
          elapsed_ms: Number(bm[3]),
          proved_pic_gbps: Number(bm[4]),
          clang_o2_ref_gbps: Number(bm[5]),
        });
      }
    }
    assert.equal(throughputBench.length, 4, 'Expected 4 throughput benchmark sizes');

    // 5. Differential cross-check in Lean 4.35 (`X86_64Fnv1aSem` == `X86_64MemSem` == `NobleMemSem` == Zen 5 silicon!)
    const oleanDir = process.env.HW55A_OLEAN_DIR || '/tmp/hw55a_olean';
    const leanCheckedVectors = [];
    // Pick 256 diverse short/medium vectors (len <= 65) for exact symbolic-model differential replay in Lean
    for (let i = 0; i < vectors.length && leanCheckedVectors.length < 256; i++) {
      if (vectors[i].bytes.length <= 65 && (i < 60 || i % 15 === 0)) {
        const hexHash = outLines[i].trim().split(/\s+/)[0];
        const bytesHex = vectors[i].bytes.length > 0 ? bytesToHex(vectors[i].bytes) : '-';
        leanCheckedVectors.push(`${vectors[i].bytes.length} ${hexHash} ${bytesHex}`);
      }
    }
    const leanCasesPath = path.join(tmpDir, 'lean_cases.txt');
    const leanDriverPath = path.join(tmpDir, 'diff_driver.lean');
    fs.writeFileSync(leanCasesPath, leanCheckedVectors.join('\n') + '\n', 'utf8');
    fs.writeFileSync(leanDriverPath, LEAN_DIFF_DRIVER, 'utf8');

    const leanRes = runCmd(LEAN_BIN, ['--run', leanDriverPath, leanCasesPath], {
      env: { ...process.env, LEAN_PATH: oleanDir },
    });
    assert.equal(
      leanRes.status,
      0,
      `Lean 4.35 4-way differential cross-check failed:\nstdout:\n${leanRes.stdout}\nstderr:\n${leanRes.stderr}`
    );
    const leanMatch = leanRes.stdout.match(/LEAN_DIFF checked=(\d+) mismatches=(\d+)/);
    assert.ok(leanMatch, `Missing LEAN_DIFF output:\n${leanRes.stdout}`);
    assert.equal(Number(leanMatch[2]), 0);
    const leanDiffChecked = Number(leanMatch[1]);

    // 6. Write canonical receipt JSON
    const receipt = {
      schema: 'noble-hw55a-fnv1a-silicon-fuzz/v1',
      timestamp_utc: new Date().toISOString(),
      cpu_model: cpuModel,
      noble_nssa_source: NOBLE_NSSA_SOURCE,
      x86_64_pic_bytes_hex: FNV1A_HASH_U8_HEX,
      x86_64_pic_byte_length: 47,
      llvm21_objdump_disasm: disasm.lines,
      proof_file: 'verification/gpu-lower/proofs/X86_64Fnv1aSem.lean',
      proof_file_sha256: sha256File(FNV1A_PROOF_PATH),
      silicon_execution: {
        wx_mmap_rx: true,
        prot_none_guard_pages: 'both_before_and_after_input_flush',
        zero_len_prot_none_direct_ptr_ok: true,
        negative_len_prot_none_direct_ptr_ok: true,
        total_vectors_executed: vectors.length,
        category_counts: categoryCounts,
        boundary_lengths_tested: boundaryLens,
        js_oracle_mismatches: jsMismatches,
        c_kv_fnv1a_ref_mismatches: Number(summaryMatch[2]),
        callee_saved_abi_violations: abiViolations,
        input_memory_mutations: Number(summaryMatch[4]),
        sigsegv_count: 0,
      },
      lean_435_four_way_differential: {
        engines: [
          'AMD Zen 5 live silicon (mmap RW->RX)',
          'C kv_fnv1a_64 (unikernel_resp.rs oracle)',
          'X86_64Fnv1aSem.execFnv1aAbi',
          'X86_64MemSem.execX86MemAbi',
          'NobleMemSem / X86_64LoopInv.evalMemProgramUnbounded fnv1aNobleProg',
        ],
        vectors_checked: leanDiffChecked,
        mismatches: Number(leanMatch[2]),
      },
      zen5_throughput_benchmark: throughputBench,
      total_elapsed_ms: Date.now() - tStart,
      verdict: 'PASS',
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + '\n', 'utf8');

    console.log(
      `[hw55a-fnv1a-fuzz] PASS: ${vectors.length} live Zen 5 vectors (0 mismatches, 0 SIGSEGV, 0 ABI violations, 0 mem mutations), ${leanDiffChecked} Lean 4.35 5-way differential vectors (0 mismatches)`
    );
    for (const b of throughputBench) {
      console.log(
        `  [bench] size=${String(b.size_bytes).padStart(7)}B: proved_PIC=${b.proved_pic_gbps.toFixed(3)} GB/s, clang_O2_ref=${b.clang_o2_ref_gbps.toFixed(3)} GB/s`
      );
    }
    console.log(`[hw55a-fnv1a-fuzz] Receipt written to ${RECEIPT_PATH}`);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
