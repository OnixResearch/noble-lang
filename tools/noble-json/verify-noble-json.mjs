#!/usr/bin/env bun
/**
 * tools/noble-json/verify-noble-json.mjs
 *
 * End-to-End Multi-Target Verification Harness for Track C (`noble-json-portable`):
 *   1. Single `.ncore` -> `.nssa` alpha-rename invariance & mechanical lowering to BOTH x86_64 (T1) & wasm32 (T2)
 *   2. Exact byte-for-byte lock against `verification/gpu-lower/proofs/NobleJsonPortableSem.lean` + llvm-mc check
 *   3. Dual-Spec differential agreement + 100% mutation kill-rate (6/6 mutants) + signed frozen Dossier + fail-closed negative controls
 *   4. Live Bun `WebAssembly.instantiate` (`T2_PORTABLE_BYTECODE`) across >= 2,500 RFC 8259 JSON vectors + round-trip + arena invariance
 *   5. Live AMD Zen 5 `PROT_NONE` hardware fuzzing (`T1_NATIVE_BYTES`) across >= 5,500 inputs (x86_64 == wasm32 == spec, 0 SIGSEGV, 0 clobbers)
 *   6. Pure Lean 4.35 + `#print axioms` + `leanexport` + `nanoda_bin` (strict 8 MB) + `leanchecker-paranoid --fresh`
 *   7. Emit `tools/noble-json/receipts/noble-json-portable-receipt.json` & verify 0 `.olean` files in `verification/gpu-lower/proofs/`
 */

import fs from "node:fs";
import path from "node:path";
import os from "node:os";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

import {
  CANONICAL_JSON_NCORE_SOURCE,
  buildJsonPortableArtifacts,
  encodePackedIntOutcome,
  decodePackedIntOutcome,
  specA_parseInt,
  specA_parseDoc,
  specB_parseDoc,
  encodeRefJsonVal,
  checkSubsumption,
  enforceSpecWriteSeparation,
  runMutationKillHarness,
  createSeededRng,
  blake3Hex,
  canonicalJson,
  ARENA_OFF_ROOT_TAG,
  ARENA_OFF_ROOT_AUX,
  ARENA_OFF_ROOT_I64,
  ARENA_OFF_COMMIT_GEN,
  ARENA_OFF_ITEMS,
  ARENA_ITEM_SIZE,
  ARENA_OFF_STRPOOL,
  ARENA_STAGE_DELTA,
  JTAG_NULL,
  JTAG_BOOL,
  JTAG_INT,
  JTAG_STR,
  JTAG_ARRAY,
  JTAG_OBJECT,
} from "./noble-json.mjs";

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, "../..");

const LEAN_BIN_DIR = "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin";
const LLVM_MC_BIN = "/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin/llvm-mc";
const CLANG_WRAPPER_BIN = "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";

const LEAN_PROOF_PATH = path.join(REPO_ROOT, "verification/gpu-lower/proofs/NobleJsonPortableSem.lean");
const RECEIPT_PATH = path.join(__dirname, "receipts/noble-json-portable-receipt.json");

function assert(cond, msg) {
  if (!cond) throw new Error(`VERIFY_FAIL: ${msg}`);
}

function runCmd(cmd, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(cmd, args, {
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
    ...opts,
  });
  const ms = Number((performance.now() - t0).toFixed(2));
  return { ...res, ms };
}

function extractLeanByteList(leanSrc, defName) {
  const re = new RegExp(`def\\s+${defName}\\s*:\\s*List\\s+UInt8\\s*:=\\s*\\[([\\s\\S]*?)\\n\\]`);
  const m = leanSrc.match(re);
  assert(m, `Could not find 'def ${defName} : List UInt8' in NobleJsonPortableSem.lean`);
  // Strip Lean line comments (`-- ...`)
  const stripped = m[1].replace(/--[^\n]*/g, "");
  const hexTokens = stripped.match(/0x[0-9a-fA-F]{2}/g);
  assert(hexTokens && hexTokens.length > 0, `No hex bytes extracted for ${defName}`);
  return Uint8Array.from(hexTokens.map((h) => parseInt(h, 16)));
}

function readArenaValue(memBytes, arenaPtr) {
  const dv = new DataView(memBytes.buffer, memBytes.byteOffset, memBytes.byteLength);
  const tag = dv.getUint32(arenaPtr + ARENA_OFF_ROOT_TAG, true);
  const aux = dv.getUint32(arenaPtr + ARENA_OFF_ROOT_AUX, true);
  const i64 = dv.getBigInt64(arenaPtr + ARENA_OFF_ROOT_I64, true);
  const commitGen = dv.getUint32(arenaPtr + ARENA_OFF_COMMIT_GEN, true);
  const poolBase = arenaPtr + ARENA_OFF_STRPOOL;

  const readStr = (off, len) => {
    let s = "";
    for (let i = 0; i < len; i++) s += String.fromCharCode(memBytes[poolBase + off + i]);
    return s;
  };
  const readAtom = (slotPtr) => {
    const t = dv.getUint32(slotPtr, true);
    const a = dv.getUint32(slotPtr + 4, true);
    const v = dv.getBigInt64(slotPtr + 8, true);
    if (t === JTAG_NULL) return { kind: "null" };
    if (t === JTAG_BOOL) return { kind: "bool", v: a !== 0 };
    if (t === JTAG_INT) return { kind: "int", v: v.toString() };
    if (t === JTAG_STR) return { kind: "str", v: readStr(Number(v), a) };
    throw new Error(`Unexpected atom tag ${t}`);
  };

  let value;
  if (tag === JTAG_ARRAY) {
    const elems = [];
    for (let i = 0; i < aux; i++) {
      elems.push(readAtom(arenaPtr + ARENA_OFF_ITEMS + i * ARENA_ITEM_SIZE));
    }
    value = { kind: "array", v: elems };
  } else if (tag === JTAG_OBJECT) {
    const fields = [];
    for (let i = 0; i < aux; i++) {
      const slotPtr = arenaPtr + ARENA_OFF_ITEMS + i * ARENA_ITEM_SIZE;
      const keyOff = dv.getUint32(slotPtr + 16, true);
      const keyLen = dv.getUint32(slotPtr + 20, true);
      fields.push([readStr(keyOff, keyLen), readAtom(slotPtr)]);
    }
    value = { kind: "object", v: fields };
  } else {
    value = readAtom(arenaPtr);
  }
  return { tag, commitGen, value };
}

function generateRfc8259DocVectors(rng) {
  const vectors = [
    // Curated RFC 8259 edge vectors
    "",
    "   ",
    "\t\r\n ",
    "null",
    "  null  ",
    "true",
    "false",
    "0",
    "-0",
    "1",
    "-1",
    "42",
    "-42",
    "123456789012345",
    "-999999999999999",
    '""',
    '"hello"',
    '"a\\"b\\\\c\\n\\r\\t"',
    '" !#$%&\'()*+,-./0123456789:;<=>?@AZ[~]"',
    "[]",
    "[ ]",
    "[null,true,false,0,-0,42,-999999999999999,\"ok\",\"a\\nb\"]",
    "{}",
    "{ }",
    '{"a":1,"b":-2,"c":true,"d":false,"e":null,"f":"x\\"y\\\\z\\t\\r\\n"}',
    '  { "k1" : [ ] }', // invalid nested array (flat POD subset) -> invalid!
    // Truncated / needMore vectors
    "-",
    "n",
    "nu",
    "nul",
    "t",
    "tr",
    "tru",
    "f",
    "fa",
    "fal",
    "fals",
    '"',
    '"abc',
    '"abc\\',
    "[",
    "[1",
    "[1,",
    "[1, ",
    "{",
    '{"a"',
    '{"a":',
    '{"a":1',
    '{"a":1,',
    // Invalid RFC 8259 edge vectors
    "00",
    "01",
    "-00",
    "-01",
    "007",
    "+5",
    ".5",
    "1.5",
    "1e5",
    "1000000000000000",
    "-1000000000000000",
    "99999999999999999",
    "nulx",
    "trux",
    "falsx",
    '"a\nb"',
    '"a\tb"',
    '"a\x00b"',
    '"bad\\x"',
    '"bad\\u0041"',
    "[1,]",
    "[,1]",
    "[1 2]",
    '{"a":1,}',
    '{1:2}',
    '{"a" 1}',
    "42 xyz",
    "true false",
    "null 0",
    "[] []",
    "{} {}",
    "\"a\" \"b\"",
    "abc",
    "]",
    "}",
  ];

  const randStr = (maxLen) => {
    const alphabet = 'abcXYZ0123_- .:/"\\\n\r\t';
    const n = rng.nextInt(maxLen + 1);
    let raw = "";
    for (let i = 0; i < n; i++) raw += alphabet[rng.nextInt(alphabet.length)];
    return raw;
  };

  const randAtom = () => {
    const k = rng.nextInt(5);
    if (k === 0) return { kind: "null" };
    if (k === 1) return { kind: "bool", v: rng.nextInt(2) === 0 };
    if (k === 2) {
      const digits = 1 + rng.nextInt(15);
      let s = String(1 + rng.nextInt(9));
      for (let i = 1; i < digits; i++) s += String(rng.nextInt(10));
      if (rng.nextInt(10) === 0) s = "0";
      const neg = rng.nextInt(2) === 0 && s !== "0";
      return { kind: "int", v: (neg ? "-" : "") + s };
    }
    return { kind: "str", v: randStr(16) };
  };

  const wsPad = () => {
    const ws = ["", " ", "\t", "\n", " \r\n "];
    return ws[rng.nextInt(ws.length)];
  };

  // Generate 2,500+ randomized valid, truncated, and invalid RFC 8259 vectors
  for (let i = 0; i < 2500; i++) {
    const mode = i % 10;
    if (mode < 6) {
      // Valid atoms, arrays, objects (with optional RFC 8259 whitespace)
      let val;
      if (mode === 0 || mode === 1) {
        val = randAtom();
      } else if (mode === 2 || mode === 3) {
        const len = rng.nextInt(9);
        const elems = [];
        for (let j = 0; j < len; j++) elems.push(randAtom());
        val = { kind: "array", v: elems };
      } else {
        const len = rng.nextInt(7);
        const fields = [];
        for (let j = 0; j < len; j++) fields.push([randStr(8), randAtom()]);
        val = { kind: "object", v: fields };
      }
      const enc = encodeRefJsonVal(val);
      vectors.push(rng.nextInt(10) < 3 ? `${wsPad()}${enc}${wsPad()}` : enc);
    } else if (mode < 8) {
      // Truncated prefixes (exercises needMore vs invalid distinction)
      const val =
        rng.nextInt(2) === 0
          ? { kind: "array", v: [randAtom(), randAtom()] }
          : { kind: "object", v: [[randStr(5), randAtom()], [randStr(5), randAtom()]] };
      const enc = encodeRefJsonVal(val);
      const cut = rng.nextInt(enc.length);
      vectors.push(enc.slice(0, cut));
    } else {
      // Adversarial invalid RFC 8259 inputs
      const invKind = i % 7;
      if (invKind === 0) vectors.push((rng.nextInt(2) === 0 ? "-" : "") + "0" + rng.nextInt(100));
      else if (invKind === 1) vectors.push(encodeRefJsonVal(randAtom()) + " garbage");
      else if (invKind === 2) vectors.push(`"${randStr(6)}\x07${randStr(4)}"`);
      else if (invKind === 3) vectors.push(`"${randStr(5)}\\q"`);
      else if (invKind === 4) vectors.push(`[${encodeRefJsonVal(randAtom())},]`);
      else if (invKind === 5) vectors.push(`{"k":${encodeRefJsonVal(randAtom())},}`);
      else vectors.push("1" + "0".repeat(15 + rng.nextInt(4)));
    }
  }
  return vectors;
}

function generateIntSiliconVectors(rng) {
  const edgeStrings = [
    "",
    "-",
    "0",
    "-0",
    "00",
    "01",
    "-00",
    "-01",
    "09",
    "-09",
    "1",
    "-1",
    "9",
    "-9",
    "42",
    "-42",
    "0,1",
    "-0]",
    "0}",
    "0 ",
    "0a",
    "-0a",
    "123456789012345",
    "-123456789012345",
    "999999999999999",
    "-999999999999999",
    "1000000000000000",
    "-1000000000000000",
    "999999999999999,",
    "-999999999999999]",
    "9999999999999990",
    "123abc",
    "-456,789",
    "+5",
    " 5",
    "abc",
    "--1",
    "-a",
    "/",
    ":",
    "-/",
    "-:",
  ];

  const out = edgeStrings.map((s) => new TextEncoder().encode(s));
  const delims = [0x2c, 0x5d, 0x7d, 0x20, 0x0a, 0x09, 0x3a, 0x2f, 0x3a, 0x61, 0x00, 0xff];

  // Add 5,500 randomized integer & adversarial byte vectors
  for (let i = 0; i < 5500; i++) {
    const kind = i % 8;
    if (kind < 3) {
      // Valid 1..15 digit signed/unsigned ints (with optional delimiter suffix)
      const digits = 1 + rng.nextInt(15);
      const neg = rng.nextInt(2) === 0;
      const hasDelim = rng.nextInt(10) < 4;
      const bytes = [];
      if (neg) bytes.push(0x2d);
      bytes.push(0x31 + rng.nextInt(9));
      for (let j = 1; j < digits; j++) bytes.push(0x30 + rng.nextInt(10));
      if (hasDelim) {
        bytes.push(delims[rng.nextInt(delims.length)]);
        if (rng.nextInt(2) === 0) bytes.push(0x30 + rng.nextInt(10));
      }
      out.push(Uint8Array.from(bytes));
    } else if (kind === 3) {
      // Zero + optional trailing byte (valid delimiter vs invalid digit)
      const bytes = [];
      if (rng.nextInt(2) === 0) bytes.push(0x2d);
      bytes.push(0x30);
      if (rng.nextInt(10) < 7) bytes.push(rng.nextInt(256));
      out.push(Uint8Array.from(bytes));
    } else if (kind === 4) {
      // Overflow: 16..20 digits
      const digits = 16 + rng.nextInt(5);
      const bytes = [];
      if (rng.nextInt(2) === 0) bytes.push(0x2d);
      bytes.push(0x31 + rng.nextInt(9));
      for (let j = 1; j < digits; j++) bytes.push(0x30 + rng.nextInt(10));
      out.push(Uint8Array.from(bytes));
    } else if (kind === 5) {
      // Random arbitrary bytes (0..255) of length 0..24
      const len = rng.nextInt(25);
      const bytes = new Uint8Array(len);
      for (let j = 0; j < len; j++) bytes[j] = rng.nextInt(256);
      out.push(bytes);
    } else if (kind === 6) {
      // Boundary ASCII around '0' (0x2F..0x3A)
      const len = 1 + rng.nextInt(18);
      const bytes = new Uint8Array(len);
      for (let j = 0; j < len; j++) bytes[j] = 0x2d + rng.nextInt(16);
      out.push(bytes);
    } else {
      // Exact 15-digit max/boundary with random trailing byte
      const bytes = [];
      if (rng.nextInt(2) === 0) bytes.push(0x2d);
      for (let j = 0; j < 15; j++) bytes.push(0x30 + (j === 0 ? 9 : rng.nextInt(10)));
      if (rng.nextInt(2) === 0) bytes.push(delims[rng.nextInt(delims.length)]);
      out.push(Uint8Array.from(bytes));
    }
  }
  return out;
}

async function runLiveZen5ProtNoneFuzz(x86Bytes, wasmParseInt, wasmMem, tmpDir) {
  const cPath = path.join(tmpDir, "fuzz_x86_json_int.c");
  const binPath = path.join(tmpDir, "fuzz_x86_json_int");
  const vecPath = path.join(tmpDir, "vectors.bin");

  const rng = createSeededRng(0x8259_2026);
  const vectors = generateIntSiliconVectors(rng);

  // Compute expected results from BOTH portable spec AND live Bun wasm32!
  const expectedU64 = new BigUint64Array(vectors.length);
  let wasmSpecMismatches = 0;
  for (let i = 0; i < vectors.length; i++) {
    const v = vectors[i];
    const specOut = encodePackedIntOutcome(specA_parseInt(v));
    // Run live Bun WASM `json_parse_int` at linear memory offset 0x2000
    const wasmPtr = 0x2000;
    wasmMem.set(v, wasmPtr);
    const wasmOut = BigInt.asUintN(64, wasmParseInt(wasmPtr, v.length));
    if (wasmOut !== specOut) wasmSpecMismatches++;
    expectedU64[i] = wasmOut;
  }
  assert(wasmSpecMismatches === 0, `WASM json_parse_int vs portable spec had ${wasmSpecMismatches} mismatches`);

  // Serialize binary vector file for C harness:
  // Header: u32 count
  // Per vector: u32 len, u64 expected, u8[len] bytes
  let totalBytes = 4;
  for (const v of vectors) totalBytes += 4 + 8 + v.length;
  const buf = Buffer.alloc(totalBytes);
  let off = 0;
  buf.writeUInt32LE(vectors.length, off);
  off += 4;
  for (let i = 0; i < vectors.length; i++) {
    const v = vectors[i];
    buf.writeUInt32LE(v.length, off);
    off += 4;
    buf.writeBigUInt64LE(expectedU64[i], off);
    off += 8;
    Buffer.from(v).copy(buf, off);
    off += v.length;
  }
  fs.writeFileSync(vecPath, buf);

  const codeArrayInit = Array.from(x86Bytes, (b) => `0x${b.toString(16).padStart(2, "0")}`).join(", ");
  const cSource = `
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include <time.h>

static const uint8_t X86_JSON_INT_BYTES[${x86Bytes.length}] = { ${codeArrayInit} };

extern uint64_t call_checked_sysv(void *fn, const uint8_t *ptr, uint64_t len, uint64_t *out_clobber);

__asm__(
  ".text\\n"
  ".globl call_checked_sysv\\n"
  ".type call_checked_sysv, @function\\n"
  "call_checked_sysv:\\n"
  "  push %rbx\\n"
  "  push %rbp\\n"
  "  push %r12\\n"
  "  push %r13\\n"
  "  push %r14\\n"
  "  push %r15\\n"
  "  push %rcx\\n"
  "  mov %rdi, %r11\\n"
  "  mov %rsi, %rdi\\n"
  "  mov %rdx, %rsi\\n"
  "  movabs $0x1122334455667788, %rbx\\n"
  "  movabs $0x2233445566778899, %r12\\n"
  "  movabs $0x33445566778899aa, %r13\\n"
  "  movabs $0x445566778899aabb, %r14\\n"
  "  movabs $0x5566778899aabbcc, %r15\\n"
  "  mov %rsp, %rbp\\n"
  "  call *%r11\\n"
  "  xor %r10, %r10\\n"
  "  movabs $0x1122334455667788, %rcx\\n"
  "  cmp %rcx, %rbx\\n"
  "  je 1f\\n"
  "  or $1, %r10\\n"
  "1:\\n"
  "  cmp %rsp, %rbp\\n"
  "  je 2f\\n"
  "  or $2, %r10\\n"
  "2:\\n"
  "  movabs $0x2233445566778899, %rcx\\n"
  "  cmp %rcx, %r12\\n"
  "  je 3f\\n"
  "  or $4, %r10\\n"
  "3:\\n"
  "  movabs $0x33445566778899aa, %rcx\\n"
  "  cmp %rcx, %r13\\n"
  "  je 4f\\n"
  "  or $8, %r10\\n"
  "4:\\n"
  "  movabs $0x445566778899aabb, %rcx\\n"
  "  cmp %rcx, %r14\\n"
  "  je 5f\\n"
  "  or $16, %r10\\n"
  "5:\\n"
  "  movabs $0x5566778899aabbcc, %rcx\\n"
  "  cmp %rcx, %r15\\n"
  "  je 6f\\n"
  "  or $32, %r10\\n"
  "6:\\n"
  "  pop %rcx\\n"
  "  mov %r10, (%rcx)\\n"
  "  pop %r15\\n"
  "  pop %r14\\n"
  "  pop %r13\\n"
  "  pop %r12\\n"
  "  pop %rbp\\n"
  "  pop %rbx\\n"
  "  ret\\n"
);

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
  if (argc < 2) return 2;
  long pg = sysconf(_SC_PAGESIZE);

  // W^X code page: RW -> 0xCC -> copy proved bytes -> RX
  uint8_t *code = mmap(NULL, (size_t)pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (code == MAP_FAILED) return 3;
  memset(code, 0xCC, (size_t)pg);
  memcpy(code, X86_JSON_INT_BYTES, sizeof(X86_JSON_INT_BYTES));
  if (mprotect(code, (size_t)pg, PROT_READ | PROT_EXEC) != 0) return 4;

  // Dual PROT_NONE guard pages flush around RW data page
  uint8_t *arena = mmap(NULL, (size_t)(3 * pg), PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (arena == MAP_FAILED) return 5;
  uint8_t *data_page = arena + pg;
  uint8_t *guard_hi = arena + 2 * pg;
  if (mprotect(data_page, (size_t)pg, PROT_READ | PROT_WRITE) != 0) return 6;

  FILE *f = fopen(argv[1], "rb");
  if (!f) return 7;
  uint32_t count = 0;
  if (fread(&count, 4, 1, f) != 1) return 8;

  uint64_t mismatches = 0, clobbers = 0, mutations = 0;
  uint64_t hi_flush = 0, lo_flush = 0, zero_len_guard = 0;
  uint64_t cnt_accepted = 0, cnt_need_more = 0, cnt_invalid = 0;
  uint8_t tmp[64];

  for (uint32_t i = 0; i < count; i++) {
    uint32_t len = 0;
    uint64_t expected = 0;
    if (fread(&len, 4, 1, f) != 1) return 9;
    if (fread(&expected, 8, 1, f) != 1) return 10;
    if (len > sizeof(tmp)) return 11;
    if (len > 0 && fread(tmp, 1, len, f) != len) return 12;

    uint8_t *ptr;
    if (len == 0) {
      ptr = guard_hi; // Points directly at PROT_NONE! Must perform 0 reads.
      zero_len_guard++;
    } else if ((i & 1) == 0) {
      ptr = guard_hi - len; // Flush right against upper PROT_NONE guard page!
      hi_flush++;
      memcpy(ptr, tmp, len);
    } else {
      ptr = data_page; // Flush right against lower PROT_NONE guard page!
      lo_flush++;
      memcpy(ptr, tmp, len);
    }

    uint64_t clobber_mask = 0;
    uint64_t ret_val = call_checked_sysv(code, ptr, (uint64_t)len, &clobber_mask);
    if (clobber_mask != 0) clobbers++;
    if (ret_val != expected) {
      if (mismatches < 5) {
        fprintf(stderr, "MISMATCH[%u] len=%u got=0x%016llx exp=0x%016llx\\n",
                i, len, (unsigned long long)ret_val, (unsigned long long)expected);
      }
      mismatches++;
    }
    if (len > 0 && memcmp(ptr, tmp, len) != 0) mutations++;

    uint64_t tag = ret_val >> 62;
    if (tag == 1) cnt_need_more++;
    else if (tag == 2) cnt_invalid++;
    else cnt_accepted++;
  }
  fclose(f);

  // Micro-benchmark on AMD Zen 5 silicon (200,000 calls on "-98765432101234,")
  const char *bench_s = "-98765432101234,";
  size_t bench_len = strlen(bench_s);
  uint8_t *bptr = guard_hi - bench_len;
  memcpy(bptr, bench_s, bench_len);
  typedef uint64_t (*fn_t)(const uint8_t *, uint64_t);
  fn_t fptr = (fn_t)code;
  volatile uint64_t sink = 0;
  for (int w = 0; w < 10000; w++) sink ^= fptr(bptr, bench_len);
  uint64_t t0 = now_ns();
  const int N = 200000;
  for (int k = 0; k < N; k++) sink ^= fptr(bptr, bench_len);
  uint64_t t1 = now_ns();
  double ns_per_call = (double)(t1 - t0) / (double)N;

  printf("{\\"total\\":%u,\\"mismatches\\":%llu,\\"clobbers\\":%llu,\\"mutations\\":%llu,"
         "\\"hi_flush\\":%llu,\\"lo_flush\\":%llu,\\"zero_len_guard\\":%llu,"
         "\\"accepted\\":%llu,\\"need_more\\":%llu,\\"invalid\\":%llu,"
         "\\"bench_ns_per_call\\":%.3f,\\"bench_sink\\":%llu}\\n",
         count,
         (unsigned long long)mismatches,
         (unsigned long long)clobbers,
         (unsigned long long)mutations,
         (unsigned long long)hi_flush,
         (unsigned long long)lo_flush,
         (unsigned long long)zero_len_guard,
         (unsigned long long)cnt_accepted,
         (unsigned long long)cnt_need_more,
         (unsigned long long)cnt_invalid,
         ns_per_call,
         (unsigned long long)sink);
  return (mismatches == 0 && clobbers == 0 && mutations == 0) ? 0 : 1;
}
`;
  fs.writeFileSync(cPath, cSource);

  const comp = runCmd(CLANG_WRAPPER_BIN, ["-O2", cPath, "-o", binPath]);
  assert(comp.status === 0, `Clang compile of PROT_NONE Zen 5 harness failed: ${comp.stderr}`);

  const run = runCmd(binPath, [vecPath]);
  assert(run.status === 0, `Zen 5 PROT_NONE fuzz failed (exit=${run.status}): ${run.stderr}\n${run.stdout}`);
  const metrics = JSON.parse(run.stdout.trim());
  assert(metrics.total >= 5000, `Expected >= 5,000 Zen 5 PROT_NONE vectors, got ${metrics.total}`);
  assert(metrics.mismatches === 0, `Zen 5 PROT_NONE had ${metrics.mismatches} mismatches`);
  assert(metrics.clobbers === 0, `Zen 5 PROT_NONE had ${metrics.clobbers} callee-saved clobbers`);
  assert(metrics.mutations === 0, `Zen 5 PROT_NONE had ${metrics.mutations} input mutations`);
  return { ...metrics, runtime_ms: run.ms };
}

async function main() {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "noble-json-olean-"));
  try {
    console.log("=== [1/6] Canonical .ncore -> .nssa Alpha-Rename Invariance & Dual Lowering ===");
    const built = buildJsonPortableArtifacts(CANONICAL_JSON_NCORE_SOURCE);

    // Alpha-rename every local variable & parameter inside `json_parse_int`
    const renamedSource = CANONICAL_JSON_NCORE_SOURCE.replace(
      /fn json_parse_int[\s\S]*?\n\}/,
      (block) =>
        block
          .replace(/\bptr\b/g, "buf_addr")
          .replace(/\blen\b/g, "buf_bytes")
          .replace(/\bidx\b/g, "cursor")
          .replace(/\bneg\b/g, "is_neg")
          .replace(/\bd\b/g, "ch")
          .replace(/\bnxt\b/g, "peek_ch")
          .replace(/\bacc\b/g, "accum")
          .replace(/\bdigits\b/g, "digit_cnt"),
    );
    assert(renamedSource !== CANONICAL_JSON_NCORE_SOURCE, "Alpha-renamed source must differ lexically");
    const builtRenamed = buildJsonPortableArtifacts(renamedSource);
    assert(built.identity.core_blake3 === builtRenamed.identity.core_blake3, "core_blake3 must be alpha-rename invariant");
    assert(built.identity.ssa_blake3 === builtRenamed.identity.ssa_blake3, "ssa_blake3 must be alpha-rename invariant");
    assert(built.identity.spec_id === builtRenamed.identity.spec_id, "spec_id must be alpha-rename invariant");
    assert(built.identity.contract_id === builtRenamed.identity.contract_id, "contract_id must be alpha-rename invariant");
    assert(built.x86.blake3 === builtRenamed.x86.blake3, "x86_64 bytes must be alpha-rename invariant");
    assert(built.wasm.wasmBlake3 === builtRenamed.wasm.wasmBlake3, "wasm32 bytes must be alpha-rename invariant");

    // Regression test (#205): changing `if len == 0 {` -> `if len == 1 {` MUST fail closed
    // with `E_JSON_UNSUPPORTED_SOURCE_MUTATION` (NEVER silently emit unchanged x86/WASM bytes!)
    const mutatedLenSource = CANONICAL_JSON_NCORE_SOURCE.replace("if len == 0 {", "if len == 1 {");
    assert(mutatedLenSource !== CANONICAL_JSON_NCORE_SOURCE, "Mutation target `if len == 0 {` not found");
    let mutationRejected = false;
    try {
      buildJsonPortableArtifacts(mutatedLenSource);
    } catch (err) {
      assert(
        String(err.message).includes("E_JSON_UNSUPPORTED_SOURCE_MUTATION"),
        `Expected E_JSON_UNSUPPORTED_SOURCE_MUTATION, got: ${err.message}`,
      );
      mutationRejected = true;
    }
    assert(mutationRejected, "Mutated source `if len == 0` -> `if len == 1` MUST fail closed!");

    // Verify exact byte-for-byte match against `NobleJsonPortableSem.lean`
    const leanSrc = fs.readFileSync(LEAN_PROOF_PATH, "utf8");
    const leanX86Bytes = extractLeanByteList(leanSrc, "x86_json_int_bytes");
    const leanWasmBytes = extractLeanByteList(leanSrc, "wasm_json_int_bytes");
    assert(
      built.x86.bytes.length === leanX86Bytes.length &&
        built.x86.bytes.every((b, idx) => b === leanX86Bytes[idx]),
      `Mechanically lowered x86 bytes (${built.x86.bytes.length} B) differ from NobleJsonPortableSem.lean (${leanX86Bytes.length} B)`,
    );
    assert(
      built.wasm.intBodyBytes.length === leanWasmBytes.length &&
        built.wasm.intBodyBytes.every((b, idx) => b === leanWasmBytes[idx]),
      `Mechanically lowered wasm json_parse_int body (${built.wasm.intBodyBytes.length} B) differs from NobleJsonPortableSem.lean (${leanWasmBytes.length} B)`,
    );

    // Verify llvm-mc disassembly of exact proved x86_64 bytes
    const mcInput = Array.from(built.x86.bytes, (b) => `0x${b.toString(16).padStart(2, "0")}`).join(" ") + "\n";
    const mcRes = runCmd(LLVM_MC_BIN, ["-disassemble", "-triple=x86_64", "--output-asm-variant=1"], {
      input: mcInput,
    });
    assert(mcRes.status === 0 && !mcRes.stderr.includes("warning"), `llvm-mc disassembly failed: ${mcRes.stderr}`);
    const x86InstrLines = mcRes.stdout
      .split("\n")
      .map((l) => l.trim())
      .filter((l) => l.length > 0 && !l.startsWith("."));
    console.log(
      `  PASS: core_blake3=${built.identity.core_blake3.slice(0, 16)}... spec_id=${built.identity.spec_id.slice(0, 16)}... x86=${built.x86.length}B (${x86InstrLines.length} insns) wasm=${built.wasm.wasmLength}B (int_body=${built.wasm.intBodyLength}B, 100% locked to Lean)`,
    );

    console.log("=== [2/6] Dual-Spec Agreement, 100% Mutation Kill-Rate & Fail-Closed Controls ===");
    assert(built.dualSpec.ok && built.dualSpec.agreed, "Dual-Spec differential check failed");
    assert(
      built.mutation.ok && built.mutation.total_mutants >= 5 && built.mutation.kill_rate === 1.0,
      `Mutation kill-rate failed: ${built.mutation.killed_count}/${built.mutation.total_mutants}`,
    );
    assert(built.dossier.frozen === true, "Spec Dossier must be frozen");

    // Negative control 1: surviving mutant -> exact E_SPEC_MUTANT_SURVIVED
    const survivingCheck = runMutationKillHarness({
      referenceSpec: (s) => specA_parseDoc(new TextEncoder().encode(s)),
      specCheck: (_inp, actual, expected) =>
        canonicalJson(actual) === canonicalJson(expected) ? { ok: true } : { ok: false, violated_clause: "mismatch" },
      mutants: [
        {
          id: "identity_survivor",
          description: "Surviving identity mutant",
          fn: (s) => specA_parseDoc(new TextEncoder().encode(s)),
        },
      ],
      testCorpus: [
        { name: "t1", input: "42" },
        { name: "t2", input: "01" },
      ],
    });
    assert(
      !survivingCheck.ok && survivingCheck.diagnostic?.code === "E_SPEC_MUTANT_SURVIVED",
      `Expected E_SPEC_MUTANT_SURVIVED, got ${JSON.stringify(survivingCheck.diagnostic)}`,
    );

    // Negative control 2: impl agent writing to frozen spec -> exact E_SPEC_WRITE_FORBIDDEN
    const writeGuard = enforceSpecWriteSeparation({
      actor_role: "impl_agent",
      target_field: "spec_id",
      dossier_frozen: true,
      frozen_spec_id: built.identity.spec_id,
    });
    assert(
      !writeGuard.ok && writeGuard.diagnostic?.code === "E_SPEC_WRITE_FORBIDDEN",
      `Expected E_SPEC_WRITE_FORBIDDEN, got ${JSON.stringify(writeGuard.diagnostic)}`,
    );

    // Negative control 3: Layer 2 directional subsumption check (structured preconditions, M1)
    const jsonBasePre = {
      required_alignment_bytes: 1,
      min_buffer_bytes: { input: 1, arena: 64 },
      max_input_bytes: 65536,
      required_isa: ["wasm32"],
      disjoint_buffers: true,
      custom_predicates: [],
    };
    const subOk = checkSubsumption(
      { spec_id: built.identity.spec_id, sparse_grades: { max_steps: 200 }, max_stack_bytes: 0, preconditions: jsonBasePre },
      { spec_id: built.identity.spec_id, sparse_grades: { max_steps: 240 }, max_stack_bytes: 0, preconditions: jsonBasePre },
    );
    const subBad = checkSubsumption(
      { spec_id: built.identity.spec_id, sparse_grades: { max_steps: 300 }, max_stack_bytes: 0, preconditions: jsonBasePre },
      { spec_id: built.identity.spec_id, sparse_grades: { max_steps: 240 }, max_stack_bytes: 0, preconditions: jsonBasePre },
    );
    const subBadPre = checkSubsumption(
      { spec_id: built.identity.spec_id, sparse_grades: { max_steps: 200 }, max_stack_bytes: 0, preconditions: { ...jsonBasePre, required_alignment_bytes: 64 } },
      { spec_id: built.identity.spec_id, sparse_grades: { max_steps: 240 }, max_stack_bytes: 0, preconditions: jsonBasePre },
    );
    assert(
      subOk.ok && !subBad.ok && subBad.diagnostic?.code === "E_SUBSUMPTION_VIOLATED" && !subBadPre.ok && subBadPre.diagnostic?.code === "E_SUBSUMPTION_STRONGER_PRECONDITION",
      "Directional subsumption check failed",
    );
    console.log(
      `  PASS: Dual-Spec 0 discrepancies (${built.dualSpec.cases_checked} cases), Mutation Kill-Rate=${built.mutation.killed_count}/${built.mutation.total_mutants} (100%), dossier=${built.dossier.dossier_blake3.slice(0, 16)}..., fail-closed E_SPEC_MUTANT_SURVIVED + E_SPEC_WRITE_FORBIDDEN + E_SUBSUMPTION_VIOLATED verified`,
    );

    console.log("=== [3/6] Live Bun WebAssembly.instantiate (T2_PORTABLE_BYTECODE) >= 2,500 RFC 8259 Vectors ===");
    const { instance } = await WebAssembly.instantiate(built.wasm.wasmBytes);
    const { memory, json_parse_int, json_parse_doc, json_encode_arena } = instance.exports;
    const wasmMem = new Uint8Array(memory.buffer);
    const IN_PTR = 0x0400;
    const OUT_PTR = 0x8000;
    const ARENA_PTR = 0x10000;

    // Seed arena with a valid known document so rejected-input arena invariance is strictly tested!
    const seedBytes = new TextEncoder().encode('{"seed":42}');
    wasmMem.set(seedBytes, IN_PTR);
    const seedRes = BigInt.asUintN(64, json_parse_doc(IN_PTR, seedBytes.length, ARENA_PTR));
    assert((seedRes >> 62n) === 0n, "Failed to seed initial WASM JsonArena");

    const docRng = createSeededRng(0xCAFE_8259);
    const docVectors = generateRfc8259DocVectors(docRng);
    let docMismatches = 0;
    let docAccepted = 0;
    let docNeedMore = 0;
    let docInvalid = 0;
    let roundtripChecks = 0;
    let arenaInvarianceChecks = 0;
    let arenaInvarianceViolations = 0;

    let refArena = { commitGen: 1, lastValue: { kind: "object", v: [["seed", { kind: "int", v: "42" }]] } };
    const tWasm0 = performance.now();

    for (let i = 0; i < docVectors.length; i++) {
      const s = docVectors[i];
      const raw = new Uint8Array(s.length);
      for (let j = 0; j < s.length; j++) raw[j] = s.charCodeAt(j) & 0xff;

      const expA = specA_parseDoc(raw, refArena);
      const expB = specB_parseDoc(raw, refArena);
      assert(
        JSON.stringify(expA) === JSON.stringify(expB),
        `SpecA vs SpecB diverged on vector #${i}: ${JSON.stringify(s)}`,
      );

      // Snapshot full 64 KB committed arena before calling WASM
      const beforeArenaHash = expA.outcome !== "accepted" ? blake3Hex(wasmMem.subarray(ARENA_PTR, ARENA_PTR + ARENA_STAGE_DELTA)) : null;

      wasmMem.set(raw, IN_PTR);
      const res = BigInt.asUintN(64, json_parse_doc(IN_PTR, raw.length, ARENA_PTR));
      const tag = Number(res >> 62n);
      const gotOutcome = tag === 1 ? "needMore" : tag === 2 ? "invalid" : "accepted";

      if (gotOutcome !== expA.outcome) {
        docMismatches++;
        throw new Error(`WASM outcome mismatch on #${i} (${JSON.stringify(s)}): got=${gotOutcome}, exp=${expA.outcome}`);
      }

      if (gotOutcome === "accepted") {
        docAccepted++;
        refArena = expA.arena;
        const consumed = Number((res >> 32n) & 0x3fffffffn);
        assert(consumed === expA.consumed, `Consumed mismatch on #${i}: got=${consumed}, exp=${expA.consumed}`);
        const decoded = readArenaValue(wasmMem, ARENA_PTR);
        assert(
          decoded.commitGen === refArena.commitGen &&
            JSON.stringify(decoded.value) === JSON.stringify(expA.value),
          `Arena value mismatch on #${i} (${JSON.stringify(s)})`,
        );

        // Live WASM round-trip: encode arena -> compare canonical RFC 8259 -> re-parse -> exact value equality!
        const encLen = json_encode_arena(ARENA_PTR, OUT_PTR);
        const encBytes = wasmMem.slice(OUT_PTR, OUT_PTR + encLen);
        const encStr = new TextDecoder().decode(encBytes);
        const expEncStr = encodeRefJsonVal(expA.value);
        assert(encStr === expEncStr, `WASM encode mismatch on #${i}: got=${encStr}, exp=${expEncStr}`);

        const rtRes = BigInt.asUintN(64, json_parse_doc(OUT_PTR, encLen, ARENA_PTR));
        assert((rtRes >> 62n) === 0n, `WASM roundtrip re-parse failed on #${i}: ${encStr}`);
        const rtConsumed = Number((rtRes >> 32n) & 0x3fffffffn);
        assert(rtConsumed === encLen, `WASM roundtrip consumed mismatch on #${i}`);
        const rtDecoded = readArenaValue(wasmMem, ARENA_PTR);
        assert(
          JSON.stringify(rtDecoded.value) === JSON.stringify(expA.value),
          `WASM roundtrip value mismatch on #${i}`,
        );
        refArena = { commitGen: refArena.commitGen + 1, lastValue: expA.value };
        roundtripChecks++;
      } else {
        if (gotOutcome === "needMore") docNeedMore++;
        else docInvalid++;
        arenaInvarianceChecks++;
        const afterArenaHash = blake3Hex(wasmMem.subarray(ARENA_PTR, ARENA_PTR + ARENA_STAGE_DELTA));
        if (afterArenaHash !== beforeArenaHash) arenaInvarianceViolations++;
      }
    }
    const wasmDocMs = Number((performance.now() - tWasm0).toFixed(2));
    assert(docVectors.length >= 2000, `Expected >= 2,000 WASM vectors, got ${docVectors.length}`);
    assert(docMismatches === 0 && arenaInvarianceViolations === 0, "WASM verification failed");
    console.log(
      `  PASS: ${docVectors.length} live WASM vectors (${docAccepted} accepted, ${docNeedMore} needMore, ${docInvalid} invalid; ${roundtripChecks} live decode(encode(v))==v round-trips; ${arenaInvarianceChecks} rejected-input 64KB arena-invariance checks, 0 mutations) in ${wasmDocMs} ms`,
    );

    console.log("=== [4/6] Live AMD Zen 5 PROT_NONE Hardware Silicon Fuzzing (T1_NATIVE_BYTES) >= 5,000 Inputs ===");
    const zen5 = await runLiveZen5ProtNoneFuzz(built.x86.bytes, json_parse_int, wasmMem, tmpDir);
    console.log(
      `  PASS: ${zen5.total} live AMD Zen 5 PROT_NONE checks (${zen5.hi_flush} hi-flush, ${zen5.lo_flush} lo-flush, ${zen5.zero_len_guard} len=0@PROT_NONE; ${zen5.accepted} accepted, ${zen5.need_more} needMore, ${zen5.invalid} invalid; 0 mismatches vs wasm32 & spec, 0 SIGSEGV, 0 ABI clobbers; ${zen5.bench_ns_per_call} ns/call)`,
    );

    console.log("=== [5/6] Pure Lean 4.35 + #print axioms + leanexport + nanoda_bin (8 MB) + leanchecker-paranoid --fresh ===");
    const envWithLean = {
      ...process.env,
      PATH: `${LEAN_BIN_DIR}:${process.env.PATH ?? ""}`,
      LEAN_PATH: tmpDir,
    };

    const oleanPath = path.join(tmpDir, "NobleJsonPortableSem.olean");
    const leanCompile = runCmd(path.join(LEAN_BIN_DIR, "lean"), ["-o", oleanPath, LEAN_PROOF_PATH], {
      env: envWithLean,
    });
    assert(leanCompile.status === 0, `Lean 4.35 compile failed:\n${leanCompile.stdout}\n${leanCompile.stderr}`);

    const exportedTheorems = [
      "NobleJsonPortableSem.json_decode_encode_roundtrip",
      "NobleJsonPortableSem.json_prefix_stability",
      "NobleJsonPortableSem.json_invalid_preserves_arena",
      "NobleJsonPortableSem.json_leading_zero_invalid",
      "NobleJsonPortableSem.json_trailing_garbage_invalid",
      "NobleJsonPortableSem.json_unterminated_string_need_more",
      "NobleJsonPortableSem.x86_json_int_correct",
      "NobleJsonPortableSem.wasm_json_int_correct",
      "NobleJsonPortableSem.x86_and_wasm_json_agree",
      "NobleJsonPortableSem.neg_leading_zero_mutant_refuted",
      "NobleJsonPortableSem.neg_corrupted_x86_opcode_rejected",
      "NobleJsonPortableSem.neg_corrupted_wasm_opcode_rejected",
      "NobleJsonPortableSem.neg_tampered_x86_digit_bound_refuted",
      "NobleJsonPortableSem.noble_json_portable_master_certificate",
    ];
    const axiomsFile = path.join(tmpDir, "check_axioms.lean");
    fs.writeFileSync(
      axiomsFile,
      `import NobleJsonPortableSem\n${exportedTheorems.map((t) => `#print axioms ${t}`).join("\n")}\n`,
    );
    const axiomsRes = runCmd(path.join(LEAN_BIN_DIR, "lean"), [axiomsFile], { env: envWithLean });
    assert(axiomsRes.status === 0, `#print axioms failed: ${axiomsRes.stderr}`);
    const allowedAxioms = new Set(["propext", "Classical.choice", "Quot.sound"]);
    const observedAxioms = new Set();
    for (const line of axiomsRes.stdout.split("\n")) {
      const m = line.match(/depends on axioms:\s*\[([^\]]*)\]/);
      if (m) {
        for (const ax of m[1].split(",").map((s) => s.trim()).filter(Boolean)) {
          assert(allowedAxioms.has(ax), `Unauthorized axiom detected: ${ax}`);
          observedAxioms.add(ax);
        }
      }
    }
    assert(!axiomsRes.stdout.includes("sorryAx"), "sorryAx detected!");

    const exportPath = path.join(tmpDir, "export.txt");
    const exportRes = runCmd(
      path.join(LEAN_BIN_DIR, "leanexport"),
      ["NobleJsonPortableSem", "--", "NobleJsonPortableSem.noble_json_portable_master_certificate"],
      { env: envWithLean },
    );
    assert(exportRes.status === 0, `leanexport failed: ${exportRes.stderr}`);
    fs.writeFileSync(exportPath, exportRes.stdout);
    const exportLines = exportRes.stdout.split("\n").length - 1;

    const nanodaCfgPath = path.join(tmpDir, "nanoda.json");
    fs.writeFileSync(
      nanodaCfgPath,
      JSON.stringify(
        {
          export_file_path: exportPath,
          use_stdin: false,
          permitted_axioms: ["propext", "Classical.choice", "Quot.sound"],
          unpermitted_axiom_hard_error: true,
          nat_extension: true,
          string_extension: true,
          stack_size_bytes: 8388608,
          print_success_message: true,
        },
        null,
        2,
      ),
    );
    const nanodaRes = runCmd("bash", ["-c", `ulimit -s 8192 && "${path.join(LEAN_BIN_DIR, "nanoda_bin")}" "${nanodaCfgPath}"`], {
      env: envWithLean,
    });
    assert(
      nanodaRes.status === 0 && nanodaRes.stdout.includes("no typechecker errors"),
      `nanoda_bin 8 MB failed:\n${nanodaRes.stdout}\n${nanodaRes.stderr}`,
    );
    const declMatch = nanodaRes.stdout.match(/Checked\s+(\d+)\s+declarations/);
    const nanodaDecls = declMatch ? Number(declMatch[1]) : 0;

    const paranoidRes = runCmd(
      path.join(LEAN_BIN_DIR, "leanchecker-paranoid"),
      ["--fresh", "NobleJsonPortableSem"],
      { env: envWithLean },
    );
    assert(paranoidRes.status === 0, `leanchecker-paranoid --fresh failed:\n${paranoidRes.stdout}\n${paranoidRes.stderr}`);

    // Confirm ZERO `.olean` files left in verification/gpu-lower/proofs/
    const proofsDir = path.join(REPO_ROOT, "verification/gpu-lower/proofs");
    const leakedOleans = fs.readdirSync(proofsDir).filter((f) => f.endsWith(".olean"));
    assert(leakedOleans.length === 0, `Leaked .olean files in proofs dir: ${leakedOleans.join(", ")}`);

    console.log(
      `  PASS: Lean 4.35 (${leanCompile.ms} ms), ${exportedTheorems.length} audited theorems, axioms=[${Array.from(observedAxioms).sort().join(", ")}], leanexport=${exportLines} lines (${exportRes.ms} ms), nanoda_bin 8MB=${nanodaDecls} decls (${nanodaRes.ms} ms), leanchecker-paranoid --fresh (${paranoidRes.ms} ms), 0 leaked .olean`,
    );

    console.log("=== [6/6] Writing Receipt tools/noble-json/receipts/noble-json-portable-receipt.json ===");
    const receipt = {
      schema: "noble-json-portable-receipt/v1",
      track: "Track-C-noble-json-portable",
      status: "PASS",
      generated_at_utc: new Date().toISOString(),
      single_source_lowering: {
        source_language: "Noble Core (.ncore) -> first-order Noble SSA (.nssa)",
        core_blake3: built.identity.core_blake3,
        ssa_blake3: built.identity.ssa_blake3,
        alpha_rename_invariance_verified: true,
        mechanically_lowered_targets: ["x86_64 (T1_NATIVE_BYTES)", "wasm32 (T2_PORTABLE_BYTECODE)"],
        x86_bytes_locked_to_lean: true,
        wasm_int_body_locked_to_lean: true,
        clang_used_for_wasm: false,
      },
      four_layer_identity: {
        spec_sem_id: built.identity.spec_sem_id,
        spec_id: built.identity.spec_id,
        contract_id: built.identity.contract_id,
        abi_id_x86: built.identity.abi_id_x86,
        abi_id_wasm: built.identity.abi_id_wasm,
        impl_cert_t1: built.identity.impl_cert_t1,
        impl_cert_t2: built.identity.impl_cert_t2,
      },
      spec_dossier: {
        title: built.dossier.title,
        requirement_id: built.dossier.requirement_id,
        dossier_blake3: built.dossier.dossier_blake3,
        frozen: built.dossier.frozen,
        dual_spec_cases: built.dualSpec.cases_checked,
        dual_spec_agreed: built.dualSpec.agreed,
        dual_spec_agreement_blake3: built.dualSpec.agreement_blake3,
        mutation_total: built.mutation.total_mutants,
        mutation_killed: built.mutation.killed_count,
        mutation_kill_rate: built.mutation.kill_rate,
        mutants: built.mutation.results.map((r) => ({ id: r.id, killed: r.killed, killed_by: r.killed_by?.test_name })),
        fail_closed_controls: {
          E_SPEC_MUTANT_SURVIVED: true,
          E_SPEC_WRITE_FORBIDDEN: true,
          E_SUBSUMPTION_VIOLATED: true,
        },
      },
      targets: {
        t1_x86_64: {
          verification_tier: "T1_NATIVE_BYTES",
          code_bytes: built.x86.length,
          instruction_count: x86InstrLines.length,
          blake3: built.x86.blake3,
          max_stack_bytes: 0,
          max_steps: 240,
          exact_cycles_wcet_claimed: false,
          llvm_mc_disassembly_clean: true,
          live_zen5_prot_none_fuzz: zen5,
        },
        t2_wasm32: {
          verification_tier: "T2_PORTABLE_BYTECODE",
          host_wasm_jit_outside_lean_tcb: true,
          wasm_module_bytes: built.wasm.wasmLength,
          wasm_module_blake3: built.wasm.wasmBlake3,
          proved_int_body_bytes: built.wasm.intBodyLength,
          proved_int_body_blake3: built.wasm.intBodyBlake3,
          live_bun_rfc8259_vectors: {
            total: docVectors.length,
            accepted: docAccepted,
            need_more: docNeedMore,
            invalid: docInvalid,
            mismatches: docMismatches,
            live_roundtrip_checks: roundtripChecks,
            rejected_arena_invariance_checks: arenaInvarianceChecks,
            rejected_arena_mutations: arenaInvarianceViolations,
            runtime_ms: wasmDocMs,
          },
        },
      },
      lean_kernel_verification: {
        module: "verification/gpu-lower/proofs/NobleJsonPortableSem.lean",
        file_blake3: blake3Hex(fs.readFileSync(LEAN_PROOF_PATH)),
        lean_version: "4.35.0",
        lean_compile_ms: leanCompile.ms,
        exported_theorems_audited: exportedTheorems.length,
        axioms: Array.from(observedAxioms).sort(),
        sorry_count: 0,
        native_axiom_count: 0,
        leanexport_lines: exportLines,
        leanexport_ms: exportRes.ms,
        nanoda_bin_8mb_pass: true,
        nanoda_bin_stack_bytes: 8388608,
        nanoda_bin_decls: nanodaDecls,
        nanoda_bin_ms: nanodaRes.ms,
        leanchecker_paranoid_fresh_pass: true,
        leanchecker_paranoid_ms: paranoidRes.ms,
        leaked_olean_count: 0,
      },
    };

    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, JSON.stringify(receipt, null, 2) + "\n");
    console.log(`  WROTE: ${path.relative(REPO_ROOT, RECEIPT_PATH)}`);
    console.log("ALL_TRACK_C_NOBLE_JSON_PORTABLE_CHECKS_PASS=1");
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

await main();
