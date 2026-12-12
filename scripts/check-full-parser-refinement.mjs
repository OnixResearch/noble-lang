#!/usr/bin/env bun
/**
 * Full-parser refinement check (`vault 37`, P1 "full parsers vs. gates").
 *
 * This script connects the two shipped parser artifacts to the pure Lean
 * specification in `verification/gpu-lower/proofs/NobleParseFastByteProof.lean`:
 *
 *   1. compiles `kernels/parse/http1_req_parse.nssa` and
 *      `kernels/parse/dns_wire_parse.nssa` with the untrusted
 *      `noble-lower compile-store-world-regalloc` back end (the same command
 *      `tools/noble-release/prepare-bundle-artifacts.mjs` uses for release),
 *   2. checks the recomputed bytes, lengths and blake3 digests against the
 *      exact lists embedded in `NobleFullParserRefinement.lean`,
 *   3. executes the compiled raw function bytes on bare silicon with a small
 *      mmap W^X harness, using the documented 4-argument StoreWorld ABI and a
 *      0xAA `%ctx` canary (untouched outputs are detected, not ignored),
 *   4. compares return code AND the three `%ctx` audit words against a
 *      transcription of the Lean specification, over KAT rows, boundary probes,
 *      grammar-generated packets and seeded random/mutation vectors,
 *   5. reports the committed PCC route-coverage status for the shipped bytes,
 *   6. verifies the release metadata for these two symbols honestly says
 *      `AUTHENTICATED_BYTES` / `spec_only_no_compiled_byte_refinement` with
 *      `semantic_admission: false`, rather than claiming a proof tier.
 *
 * Trust boundary: this is an EXECUTION TEST, not a proof. A green run means the
 * observed bytes agree with the specification on the corpus; it does not mean
 * `∀ input, exec bytes input = spec input`. The Lean module records the proof
 * tier as `observedBytesKAT`, below the `universalBytesExecution` tier a
 * `T1_NATIVE_BYTES` claim requires. Any divergence found here is printed with
 * the exact bytes and exits nonzero: it is a concrete counterexample, and no
 * refinement theorem may be stated for it.
 *
 * Wiring (parent gate):
 *   1. build the proof base oleans, including `NobleParseFastByteProof`
 *   2. `lean -R verification/gpu-lower/proofs -o <out>/NobleFullParserRefinement.olean ...`
 *   3. `scripts/lean-diagnostic-module-check.sh --lean-bin <lean> --olean-dir <base> \
 *        --module NobleFullParserRefinement --expect-theorems <N>`
 *   4. `bun scripts/check-full-parser-refinement.mjs --check`
 *
 * Usage:
 *   bun scripts/check-full-parser-refinement.mjs [options]
 *
 * Options:
 *   --noble-lower <bin>       compiler binary (default: env NOBLE_LOWER, then
 *                             target/release, ~/.cargo-target/release,
 *                             target/debug, then PATH)
 *   --check                   fail on byte-pin mismatch, module-status drift,
 *                             spec/parser divergence, parser reads past `len`,
 *                             stale route ledger, or release metadata that
 *                             overstates these symbols beyond authenticated
 *                             bytes (the vault-37 P1 gate)
 *   --strict-release-claim    same release-metadata gate, explicit opt-in
 *                             (implied by --check; kept for wiring clarity)
 *   --strict-route-ledger     additionally fail on any change to the recorded
 *                             leaf/linked route verdicts for the two kernels
 *   --fuzz <n>                generated vectors per parser (default 2500)
 *   --json                    print only the JSON summary
 *   --keep                    keep the temporary build/run directory
 *   --module <path>           override the Lean module under test (negative
 *                             controls: byte-pin drift, status drift)
 *   --release-script <path>   override the release script scanned for the tier
 *                             claim (negative controls: T1 claim detection)
 */
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { blake3Hex } from "../tools/noble-spec-dossier/blake3.mjs";

const REPO_ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const MODULE_REL = "verification/gpu-lower/proofs/NobleFullParserRefinement.lean";
const ROUTE_LEDGER_REL = "verification/pcc-route-coverage.json";
const RELEASE_SCRIPT_REL = "tools/noble-release/prepare-bundle-artifacts.mjs";

const EXPECTED = {
  http1: {
    nssa: "kernels/parse/http1_req_parse.nssa",
    symbol: "noble_http1_req_parse",
    leanDef: "http1ReqParseSpec",
    ssaBlake3: "ed4bc2f68d4c8d5c92f87e5b61e32239b24c1e3105c16459001d4634cfc3f8a1",
    rawTextBlake3: "6fcbedc6d0bdb41e91a5fd112b455c6a111bbe07d55c6fa8ecf8f81919aa54c3",
    textLen: 3682,
    stackBound: 352,
    gateBytes: 89,
  },
  dns: {
    nssa: "kernels/parse/dns_wire_parse.nssa",
    symbol: "noble_dns_wire_parse",
    leanDef: "dnsWireParseSpec",
    ssaBlake3: "52ee8efd809d8791c8cbdda93b252bcdc87c84bee3e785107193c4eea51e55a3",
    rawTextBlake3: "32b7b3e57081eeed84ad83fb0ad25eaefe275a560551e5dc1209c7ca938237ce",
    textLen: 1180,
    stackBound: 160,
    gateBytes: 85,
  },
};

const ROUTE_EXPECTATIONS = {
  "kernels/parse/http1_req_parse.nssa": {
    regalloc_leaf: {
      compile: "ok",
      text_len: 3682,
      verify: "rejected",
      error_code: "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
    },
    regalloc_linked: {
      compile: "ok",
      text_len: 5587,
      verify: "skipped",
      error_code: "E_COVERAGE_RESOURCE_BUDGET",
    },
  },
  "kernels/parse/dns_wire_parse.nssa": {
    regalloc_leaf: {
      compile: "ok",
      text_len: 1180,
      verify: "rejected",
      error_code: "E_PCC_REGALLOC_UNSUPPORTED_OP",
    },
    regalloc_linked: {
      compile: "ok",
      text_len: 1992,
      verify: "verified",
    },
  },
};

// ---------------------------------------------------------------------------
// Argument parsing
// ---------------------------------------------------------------------------
const opts = {
  nobleLower: process.env.NOBLE_LOWER ?? null,
  check: false,
  strictReleaseClaim: false,
  strictRouteLedger: false,
  fuzz: 2500,
  json: false,
  keep: false,
  module: null,
  releaseScript: null,
};
for (let i = 2; i < process.argv.length; i++) {
  const a = process.argv[i];
  if (a === "--noble-lower") opts.nobleLower = process.argv[++i];
  else if (a === "--check") opts.check = true;
  else if (a === "--strict-release-claim") opts.strictReleaseClaim = true;
  else if (a === "--strict-route-ledger") opts.strictRouteLedger = true;
  else if (a === "--fuzz") opts.fuzz = Math.max(0, Number.parseInt(process.argv[++i], 10) || 0);
  else if (a === "--json") opts.json = true;
  else if (a === "--keep") opts.keep = true;
  else if (a === "--module") opts.module = process.argv[++i];
  else if (a === "--release-script") opts.releaseScript = process.argv[++i];
  else {
    console.error(`unknown argument: ${a}`);
    process.exit(2);
  }
}

const failures = [];
function fail(code, message, detail) {
  failures.push({ code, message, detail });
}
function log(msg) {
  if (!opts.json) console.error(msg);
}

// ---------------------------------------------------------------------------
// Compiler resolution and compilation
// ---------------------------------------------------------------------------
function resolveNobleLower() {
  const candidates = [
    opts.nobleLower,
    path.join(REPO_ROOT, "target/release/noble-lower"),
    path.join(os.homedir(), ".cargo-target/release/noble-lower"),
    path.join(REPO_ROOT, "target/debug/noble-lower"),
  ].filter(Boolean);
  for (const c of candidates) {
    if (fs.existsSync(c) && fs.statSync(c).isFile()) return c;
  }
  const which = spawnSync("which", ["noble-lower"], { encoding: "utf8" });
  if (which.status === 0 && which.stdout.trim()) return which.stdout.trim();
  throw new Error(
    "noble-lower not found; pass --noble-lower <bin> or set NOBLE_LOWER " +
      "(candidates: target/release, ~/.cargo-target/release, target/debug, PATH)",
  );
}

function compileParser(lower, spec, outDir) {
  const nssaAbs = path.join(REPO_ROOT, spec.nssa);
  const binPath = path.join(outDir, `${path.basename(spec.nssa)}.bin`);
  const jsonPath = path.join(outDir, `${path.basename(spec.nssa)}.json`);
  const r = spawnSync(
    lower,
    ["compile-store-world-regalloc", "--ssa", nssaAbs, "--out-bin", binPath, "--out-json", jsonPath],
    { encoding: "utf8", maxBuffer: 1 << 28 },
  );
  if (r.status !== 0) {
    throw new Error(
      `noble-lower failed for ${spec.nssa} (exit ${r.status})\n${r.stdout}\n${r.stderr}`,
    );
  }
  const meta = JSON.parse(fs.readFileSync(jsonPath, "utf8"));
  if (meta.status !== "ok") throw new Error(`noble-lower returned non-ok for ${spec.nssa}`);
  const bytes = fs.readFileSync(binPath);
  if (bytes.length !== meta.regalloc_text_len) {
    throw new Error(
      `${spec.nssa}: compiled length ${bytes.length} != regalloc_text_len ${meta.regalloc_text_len}`,
    );
  }
  return { bytes, meta, binPath, nssaAbs };
}

// ---------------------------------------------------------------------------
// Lean module pin extraction
// ---------------------------------------------------------------------------
function extractUInt8List(source, defName) {
  const marker = `def ${defName} : List UInt8 := [`;
  const start = source.indexOf(marker);
  if (start < 0) throw new Error(`module is missing ${marker}`);
  const bodyStart = start + marker.length;
  const end = source.indexOf("]", bodyStart);
  if (end < 0) throw new Error(`unterminated ${defName} list`);
  const body = source.slice(bodyStart, end);
  const tokens = body.match(/0x[0-9a-fA-F]{1,2}/g) ?? [];
  if (tokens.length === 0) throw new Error(`${defName} list has no byte tokens`);
  return Uint8Array.from(tokens.map((t) => Number.parseInt(t.slice(2), 16)));
}

function extractDepth(source, defName) {
  const m = new RegExp(`def ${defName} : ParserProofDepth := \\.(\\w+)`).exec(source);
  if (!m) throw new Error(`module is missing ${defName}`);
  return m[1];
}

// ---------------------------------------------------------------------------
// Specification oracle (transcription of NobleParseFastByteProof.lean)
// ---------------------------------------------------------------------------
const getD = (a, i) => (i >= 0 && i < a.length ? a[i] : 0);
const lowerB = (b) => (b >= 65 && b <= 90 ? b + 32 : b);
const HTTP_VER = [72, 84, 84, 80, 47, 49, 46, 49];
const HTTP_CL = [99, 111, 110, 116, 101, 110, 116, 45, 108, 101, 110, 103, 116, 104];
const HTTP_TE = [116, 114, 97, 110, 115, 102, 101, 114, 45, 101, 110, 99, 111, 100, 105, 110, 103];
function matchExact(bs, start, target) {
  for (let k = 0; k < target.length; k++) if (getD(bs, start + k) !== target[k]) return false;
  return true;
}
function matchCI(bs, start, target) {
  for (let k = 0; k < target.length; k++) if (lowerB(getD(bs, start + k)) !== target[k]) return false;
  return true;
}
function http1Step(bs, st0, i) {
  if (st0.err !== 0 || st0.done) return st0;
  const st = st0;
  const b = getD(bs, i);
  const isTab = b === 9;
  const isLf = b === 10;
  const isCr = b === 13;
  const badCtrl = (b < 32 && !(isTab || isLf || isCr)) || b === 127;
  if (badCtrl) return { ...st, err: -3 };
  if (st.expectLf) {
    if (isLf) {
      const crOff = i - 1;
      const contentLen = crOff - st.lineStart;
      let stNext;
      if (st.lineIdx === 0) {
        if (st.reqSpCount === 2) {
          const methodLen = st.sp1Off - st.lineStart;
          const targetStart = st.sp1Off + 1;
          const targetLen = st.sp2Off - targetStart;
          const verStart = st.sp2Off + 1;
          const verLen = crOff - verStart;
          stNext =
            1 <= methodLen &&
            1 <= targetLen &&
            targetLen <= 1024 &&
            verLen === 8 &&
            matchExact(bs, verStart, HTTP_VER)
              ? st
              : { ...st, err: -5 };
        } else stNext = { ...st, err: -5 };
      } else if (contentLen === 0) stNext = { ...st, done: true, bodyOff: i + 1 };
      else if (st.seenColon && st.colonOff > st.lineStart) {
        const pre = getD(bs, st.colonOff - 1);
        if (pre === 32 || pre === 9) stNext = { ...st, err: -4 };
        else {
          const nameLen = st.colonOff - st.lineStart;
          let cl = st.clCount;
          let te = st.teCount;
          if (nameLen === 14 && matchCI(bs, st.lineStart, HTTP_CL)) cl++;
          if (nameLen === 17 && matchCI(bs, st.lineStart, HTTP_TE)) te++;
          stNext = { ...st, clCount: cl, teCount: te };
        }
      } else stNext = { ...st, err: -5 };
      return {
        ...stNext,
        expectLf: false,
        lineIdx: st.lineIdx + 1,
        lineStart: i + 1,
        seenColon: false,
        colonOff: 0,
      };
    }
    return { ...st, err: -2 };
  }
  if (isCr) return { ...st, expectLf: true };
  if (isLf) return { ...st, err: -2 };
  if (st.lineIdx === 0) {
    if (b === 32) {
      const cnt = st.reqSpCount + 1;
      return {
        ...st,
        reqSpCount: cnt,
        sp1Off: cnt === 1 ? i : st.sp1Off,
        sp2Off: cnt === 2 ? i : st.sp2Off,
      };
    }
    return st;
  }
  if (i === st.lineStart && (b === 32 || isTab)) return { ...st, err: -4 };
  if (!st.seenColon && b === 58) return { ...st, seenColon: true, colonOff: i };
  return st;
}
function http1Spec(op, bs) {
  if (op !== 1) return -44;
  if (bs.length < 1 || bs.length > 4096) return -1;
  let st = {
    err: 0,
    done: false,
    lineIdx: 0,
    lineStart: 0,
    clCount: 0,
    teCount: 0,
    bodyOff: 0,
    expectLf: false,
    reqSpCount: 0,
    sp1Off: 0,
    sp2Off: 0,
    seenColon: false,
    colonOff: 0,
  };
  for (let i = 0; i < bs.length; i++) st = http1Step(bs, st, i);
  let rc;
  if (st.err !== 0) rc = st.err;
  else if (!st.done) rc = st.expectLf ? -2 : -8;
  else if (st.clCount > 1) rc = -6;
  else if (st.clCount >= 1 && st.teCount >= 1) rc = -7;
  else rc = 0;
  return { rc, w1: st.clCount, w2: st.teCount, w3: st.bodyOff };
}
function http1Outputs(op, bs) {
  if (op !== 1 || bs.length < 1 || bs.length > 4096) return null;
  return http1Spec(op, bs);
}

function dnsNameStep(pkt, st0) {
  if (st0.err !== 0 || st0.done) return st0;
  if (st0.cur >= pkt.length) return { ...st0, err: -2 };
  const tag = getD(pkt, st0.cur);
  if (tag === 0) {
    const nl = st0.nameLen + 1;
    if (nl > 255) return { ...st0, err: -5 };
    return {
      ...st0,
      nameLen: nl,
      wireEnd: st0.jumped ? st0.wireEnd : st0.cur + 1,
      done: true,
    };
  }
  if ((tag & 0xc0) === 0xc0) {
    if (st0.cur + 1 >= pkt.length) return { ...st0, err: -2 };
    const lo = getD(pkt, st0.cur + 1);
    const ptr = ((tag & 0x3f) << 8) | lo;
    if (12 <= ptr && ptr < st0.cur) {
      return {
        ...st0,
        cur: ptr,
        jumped: true,
        wireEnd: st0.jumped ? st0.wireEnd : st0.cur + 2,
      };
    }
    return { ...st0, err: -3 };
  }
  if ((tag & 0xc0) === 0) {
    const adv = tag + 1;
    const nextCur = st0.cur + adv;
    if (nextCur > pkt.length) return { ...st0, err: -2 };
    const nl = st0.nameLen + adv;
    if (nl > 255) return { ...st0, err: -5 };
    return { ...st0, cur: nextCur, nameLen: nl };
  }
  return { ...st0, err: -4 };
}
function dnsDecodeName(pkt, start) {
  let st = { err: 0, cur: start, nameLen: 0, jumped: false, wireEnd: start, done: false };
  for (let k = 0; k < 64; k++) st = dnsNameStep(pkt, st);
  if (st.err !== 0) return [st.err, st.wireEnd];
  if (!st.done) return [-3, st.wireEnd];
  return [0, st.wireEnd];
}
function dnsParseRecordsEnd(pkt, qd, rem, recIdx, off) {
  if (rem === 0) return [0, off];
  const [nErr, nextOff] = dnsDecodeName(pkt, off);
  if (nErr !== 0) return [nErr, off];
  if (recIdx < qd) {
    if (nextOff + 4 > pkt.length) return [-2, nextOff];
    return dnsParseRecordsEnd(pkt, qd, rem - 1, recIdx + 1, nextOff + 4);
  }
  if (nextOff + 10 > pkt.length) return [-2, nextOff];
  const rdLen = (getD(pkt, nextOff + 8) << 8) | getD(pkt, nextOff + 9);
  if (nextOff + 10 + rdLen > pkt.length) return [-2, nextOff];
  return dnsParseRecordsEnd(pkt, qd, rem - 1, recIdx + 1, nextOff + 10 + rdLen);
}
function dnsSpec(op, pkt) {
  if (op !== 1) return -44;
  if (pkt.length < 12 || pkt.length > 512) return -1;
  const qd = (getD(pkt, 4) << 8) | getD(pkt, 5);
  const an = (getD(pkt, 6) << 8) | getD(pkt, 7);
  const ns = (getD(pkt, 8) << 8) | getD(pkt, 9);
  const ar = (getD(pkt, 10) << 8) | getD(pkt, 11);
  const totalRrs = an + ns + ar;
  const totalRecs = qd + totalRrs;
  if (totalRecs > 128) return { rc: -2, w1: qd, w2: totalRrs, w3: 12 };
  const [rc, off] = dnsParseRecordsEnd(pkt, qd, totalRecs, 0, 12);
  return { rc, w1: qd, w2: totalRrs, w3: off };
}
function dnsOutputs(op, pkt) {
  if (op !== 1 || pkt.length < 12 || pkt.length > 512) return null;
  return dnsSpec(op, pkt);
}

// ---------------------------------------------------------------------------
// Raw-byte execution harness (mmap W^X, 4-arg ABI, 0xAA ctx canary)
// ---------------------------------------------------------------------------
const HARNESS_C = String.raw`
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <fcntl.h>

typedef int64_t (*fn_t)(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len);

static uint32_t rd32(FILE *f) {
    unsigned char b[4];
    if (fread(b, 1, 4, f) != 4) exit(3);
    return (uint32_t)b[0] | ((uint32_t)b[1] << 8) | ((uint32_t)b[2] << 16) | ((uint32_t)b[3] << 24);
}

int main(int argc, char **argv) {
    if (argc != 4) { fprintf(stderr, "usage: %s bin corpus tail\n", argv[0]); return 2; }
    int tail = (int)strtol(argv[3], 0, 0) & 0xff;
    int fd = open(argv[1], O_RDONLY);
    if (fd < 0) { perror("open bin"); return 2; }
    struct stat st;
    if (fstat(fd, &st) != 0) { perror("fstat bin"); return 2; }
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t map_sz = (((size_t)st.st_size + ps - 1) / ps) * ps;
    uint8_t *code = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code == MAP_FAILED) { perror("mmap code"); return 2; }
    size_t done = 0;
    while (done < (size_t)st.st_size) {
        ssize_t n = read(fd, code + done, (size_t)st.st_size - done);
        if (n <= 0) { perror("read bin"); return 2; }
        done += (size_t)n;
    }
    close(fd);
    if (mprotect(code, map_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect code"); return 2; }

    static uint8_t ctx[128] __attribute__((aligned(64)));
    static uint8_t io[8192] __attribute__((aligned(64)));
    FILE *f = fopen(argv[2], "rb");
    if (!f) { perror("open corpus"); return 2; }
    fn_t fn = (fn_t)(void *)code;
    for (;;) {
        int c = fgetc(f);
        if (c == EOF) break;
        uint32_t op = (uint32_t)c | ((uint32_t)fgetc(f) << 8) |
                      ((uint32_t)fgetc(f) << 16) | ((uint32_t)fgetc(f) << 24);
        uint32_t len = rd32(f);
        if (len > sizeof(io)) { fprintf(stderr, "vector too long: %u\n", len); return 3; }
        if (len && fread(io, 1, len, f) != len) { fprintf(stderr, "short corpus\n"); return 3; }
        memset(io + len, tail, sizeof(io) - len);
        memset(ctx, 0xAA, sizeof(ctx));
        int64_t rc = fn(ctx, io, (int64_t)op, (int64_t)len);
        uint64_t w0, w1, w2, w3;
        memcpy(&w0, ctx, 8);
        memcpy(&w1, ctx + 8, 8);
        memcpy(&w2, ctx + 16, 8);
        memcpy(&w3, ctx + 24, 8);
        int ctx_tail_clean = 1;
        for (int i = 32; i < (int)sizeof(ctx); i++) {
            if (ctx[i] != 0xAA) { ctx_tail_clean = 0; break; }
        }
        printf("%lld %llu %llu %llu %llu %d\n", (long long)rc,
               (unsigned long long)w0, (unsigned long long)w1,
               (unsigned long long)w2, (unsigned long long)w3, ctx_tail_clean);
    }
    return 0;
}
`;

function buildHarness(dir) {
  const src = path.join(dir, "harness.c");
  const bin = path.join(dir, "harness");
  fs.writeFileSync(src, HARNESS_C);
  const attempts = [];
  for (const cc of [process.env.CC, "cc", "gcc", "clang"].filter(Boolean)) {
    const r = spawnSync(cc, ["-O2", "-o", bin, src], { encoding: "utf8" });
    if (r.status === 0) return bin;
    attempts.push(`${cc}: ${r.stderr || r.stdout || "exit " + r.status}`);
  }
  throw new Error(`harness C compile failed with every candidate compiler:\n${attempts.join("\n")}`);
}

function writeCorpus(file, vectors) {
  const parts = [];
  for (const v of vectors) {
    const h = Buffer.alloc(8);
    h.writeUInt32LE(v.op >>> 0, 0);
    h.writeUInt32LE(v.bytes.length, 4);
    parts.push(h, Buffer.from(v.bytes));
  }
  fs.writeFileSync(file, Buffer.concat(parts));
}

function runCorpus(harness, bin, corpus, expectedCount, tail) {
  const r = spawnSync(harness, [bin, corpus, String(tail)], { encoding: "utf8", maxBuffer: 1 << 30 });
  if (r.status !== 0) {
    throw new Error(`harness execution failed (exit ${r.status}):\n${r.stdout}\n${r.stderr}`);
  }
  const lines = r.stdout.trim() === "" ? [] : r.stdout.trim().split("\n");
  if (lines.length !== expectedCount) {
    throw new Error(`harness returned ${lines.length} rows, expected ${expectedCount}`);
  }
  return lines.map((line) => {
    const parts = line.trim().split(" ");
    return {
      rc: Number(parts[0]),
      words: [BigInt(parts[1]), BigInt(parts[2]), BigInt(parts[3]), BigInt(parts[4])],
      ctxTailClean: parts[5] === "1",
    };
  });
}

const CTX_CANARY = 12297829382473034410n; // 0xAAAAAAAAAAAAAAAA

// Expected values for the fixed KAT/boundary corpus. Rows that also appear in
// NobleFullParserRefinement.lean are proved there by per-row `rfl` theorems;
// the remaining rows are boundary probes checked against the same oracle.
// `null` means the function returns before the final `%ctx` store block.
const KAT_EXPECTED = {
  http1: {
    "http1/ok/get": { rc: 0, w1: 0, w2: 0, w3: 47 },
    "http1/ok/post-cl": { rc: 0, w1: 1, w2: 0, w3: 50 },
    "http1/ok/no-headers": { rc: 0, w1: 0, w2: 0, w3: 18 },
    "http1/reject/cl-te": { rc: -7, w1: 1, w2: 1, w3: 66 },
    "http1/reject/dup-cl": { rc: -6, w1: 2, w2: 0, w3: 57 },
    "http1/reject/bare-lf": { rc: -2, w1: 0, w2: 0, w3: 0 },
    "http1/reject/bare-cr": { rc: -2, w1: 0, w2: 0, w3: 0 },
    "http1/reject/nul": { rc: -3, w1: 0, w2: 0, w3: 0 },
    "http1/reject/obs-fold": { rc: -4, w1: 0, w2: 0, w3: 0 },
    "http1/ok/target-1024": { rc: 0, w1: 0, w2: 0, w3: 1041 },
    "http1/reject/oversized-target": { rc: -5, w1: 0, w2: 0, w3: 0 },
    "http1/reject/unterminated": { rc: -8, w1: 0, w2: 0, w3: 0 },
    "http1/reject/bad-version": { rc: -5, w1: 0, w2: 0, w3: 0 },
    "http1/reject/pre-colon-space": { rc: -4, w1: 0, w2: 0, w3: 0 },
    "http1/reject/lower-te-cl": { rc: -7, w1: 1, w2: 1, w3: 66 },
    "http1/reject/max-length-unterminated": { rc: -8, w1: 0, w2: 0, w3: 0 },
    "http1/no-outputs/oversized-length": null,
    "http1/no-outputs/empty": null,
    "http1/no-outputs/wrong-op": null,
  },
  dns: {
    "dns/ok/a-query": { rc: 0, w1: 1, w2: 0, w3: 29 },
    "dns/ok/compressed-response": { rc: 0, w1: 1, w2: 1, w3: 35 },
    "dns/ok/header-only": { rc: 0, w1: 0, w2: 0, w3: 12 },
    "dns/ok/max-length": { rc: 0, w1: 0, w2: 0, w3: 12 },
    "dns/no-outputs/oversized-length": null,
    "dns/reject/self-loop": { rc: -3, w1: 1, w2: 0, w3: 12 },
    "dns/reject/forward-pointer": { rc: -3, w1: 1, w2: 0, w3: 12 },
    "dns/reject/label-gt-63": { rc: -4, w1: 1, w2: 0, w3: 12 },
    "dns/reject/name-gt-255": { rc: -5, w1: 1, w2: 0, w3: 12 },
    "dns/reject/truncated-rr": { rc: -2, w1: 1, w2: 1, w3: 21 },
    "dns/reject/header-pointer": { rc: -3, w1: 1, w2: 0, w3: 12 },
    "dns/reject/truncated-label": { rc: -2, w1: 1, w2: 0, w3: 12 },
    "dns/reject/truncated-pointer": { rc: -2, w1: 1, w2: 0, w3: 12 },
    "dns/no-outputs/short-header": null,
    "dns/reject/records-129": { rc: -2, w1: 129, w2: 0, w3: 12 },
    "dns/reject/records-138": { rc: -2, w1: 129, w2: 9, w3: 12 },
    "dns/ok/name-255": { rc: 0, w1: 1, w2: 0, w3: 271 },
    "dns/reject/name-256": { rc: -5, w1: 1, w2: 0, w3: 12 },
    "dns/ok/fuel-63": { rc: 0, w1: 1, w2: 0, w3: 143 },
    "dns/reject/fuel-64": { rc: -3, w1: 1, w2: 0, w3: 12 },
    "dns/no-outputs/wrong-op": null,
  },
};

function compareRows(label, vectors, observed, parser) {
  const divergences = [];
  let accepted = 0;
  let rejected = 0;
  let noOutputs = 0;
  for (let i = 0; i < vectors.length; i++) {
    const v = vectors[i];
    const spec = parser(v.op, v.bytes);
    const obs = observed[i];
    let ok = obs.ctxTailClean;
    if (spec === null) {
      noOutputs++;
      ok = obs.ctxTailClean && obs.words.every((w) => w === CTX_CANARY);
    } else {
      if (spec.rc === 0) accepted++;
      else if (spec.rc < 0) rejected++;
      ok = ok &&
        obs.rc === spec.rc &&
        obs.words[0] === BigInt.asUintN(64, BigInt(spec.rc)) &&
        obs.words[1] === BigInt(spec.w1) &&
        obs.words[2] === BigInt(spec.w2) &&
        obs.words[3] === BigInt(spec.w3);
    }
    if (!ok) {
      divergences.push({
        label: v.label ?? `generated#${i}`,
        index: i,
        op: v.op,
        len: v.bytes.length,
        bytes_hex: Buffer.from(v.bytes).toString("hex"),
        observed: {
          rc: obs.rc,
          ctx: obs.words.map((w) => w.toString()),
        },
        spec: spec === null ? "no-outputs (ctx must be untouched)" : spec,
      });
    }
  }
  if (divergences.length > 0) {
    fail(
      "E_FULL_PARSER_SPEC_DIVERGENCE",
      `${label}: ${divergences.length}/${vectors.length} executed vectors diverge from the pure specification`,
      divergences.slice(0, 8),
    );
  }
  return { divergences: divergences.length, accepted, rejected, noOutputs };
}

// ---------------------------------------------------------------------------
// Deterministic corpus generation
// ---------------------------------------------------------------------------
function mulberry32(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
const ri = (rnd, n) => Math.floor(rnd() * n);
const pick = (rnd, arr) => arr[ri(rnd, arr.length)];
const bytesOf = (s) => [...Buffer.from(s, "latin1")];

function katVectors() {
  const http = [
    ["http1/ok/get", 1, bytesOf("GET /index.html HTTP/1.1\r\nHost: example.com\r\n\r\n")],
    ["http1/ok/post-cl", 1, bytesOf("POST /api HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nhello")],
    ["http1/ok/no-headers", 1, bytesOf("GET / HTTP/1.1\r\n\r\n")],
    ["http1/reject/cl-te", 1, bytesOf("POST / HTTP/1.1\r\nContent-Length: 4\r\nTransfer-Encoding: chunked\r\n\r\n")],
    ["http1/reject/dup-cl", 1, bytesOf("POST / HTTP/1.1\r\nContent-Length: 4\r\ncontent-length: 8\r\n\r\n")],
    ["http1/reject/bare-lf", 1, bytesOf("GET / HTTP/1.1\nHost: a\r\n\r\n")],
    ["http1/reject/bare-cr", 1, bytesOf("GET / HTTP/1.1\rHost: a\r\n\r\n")],
    ["http1/reject/nul", 1, [...bytesOf("GET / HTTP/1.1\r\nX-A: "), 0, ...bytesOf("\r\n\r\n")]],
    ["http1/reject/obs-fold", 1, bytesOf("GET / HTTP/1.1\r\nHost: a\r\n continued\r\n\r\n")],
    ["http1/ok/target-1024", 1, [...bytesOf("GET /"), ...new Array(1023).fill(97), ...bytesOf(" HTTP/1.1\r\n\r\n")]],
    ["http1/reject/oversized-target", 1, [...bytesOf("GET /"), ...new Array(1025).fill(97), ...bytesOf(" HTTP/1.1\r\n\r\n")]],
    ["http1/reject/unterminated", 1, bytesOf("GET / HTTP/1.1\r\nHost: a\r\n")],
    ["http1/reject/bad-version", 1, bytesOf("GET / HTTP/1.0\r\n\r\n")],
    ["http1/reject/pre-colon-space", 1, bytesOf("GET / HTTP/1.1\r\nHost : a\r\n\r\n")],
    ["http1/reject/lower-te-cl", 1, bytesOf("POST / HTTP/1.1\r\nContent-Length: 4\r\ntransfer-encoding: chunked\r\n\r\n")],
    ["http1/reject/max-length-unterminated", 1, new Array(4096).fill(65)],
    ["http1/no-outputs/oversized-length", 1, new Array(4097).fill(65)],
    ["http1/no-outputs/empty", 1, []],
    ["http1/no-outputs/wrong-op", 2, bytesOf("GET / HTTP/1.1\r\n\r\n")],
  ].map(([label, op, bytes]) => ({ label, op, bytes }));

  const dnsHeaderOnly = [0x12, 0x34, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  const dns = [
    ["dns/ok/a-query", 1, [0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 7, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65, 3, 0x63, 0x6f, 0x6d, 0, 0, 1, 0, 1]],
    ["dns/ok/compressed-response", 1, [0x12, 0x34, 0x81, 0x80, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0x61, 0, 0, 1, 0, 1, 0xc0, 0x0c, 0, 1, 0, 1, 0, 0, 0, 0x3c, 0, 4, 1, 2, 3, 4]],
    ["dns/ok/header-only", 1, dnsHeaderOnly],
    ["dns/ok/max-length", 1, [...dnsHeaderOnly, ...new Array(500).fill(0)]],
    ["dns/no-outputs/oversized-length", 1, new Array(513).fill(0)],
    ["dns/reject/self-loop", 1, [0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0xc0, 0x0c, 0, 1, 0, 1]],
    ["dns/reject/forward-pointer", 1, [0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0xc0, 0x0e, 1, 0x61, 0, 0, 1, 0, 1]],
    ["dns/reject/label-gt-63", 1, [0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0x40, 0x61, 0, 0, 1, 0, 1]],
    ["dns/reject/name-gt-255", 1, [...[0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], ...new Array(5).fill(0).flatMap(() => [60, ...new Array(60).fill(97)]), 0, 0, 1, 0, 1]],
    ["dns/reject/header-pointer", 1, [0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0xc0, 0x00, 0, 1, 0, 1]],
    ["dns/reject/truncated-label", 1, [0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 0x61, 0x62]],
    ["dns/reject/truncated-pointer", 1, [0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0xc0]],
    ["dns/reject/truncated-rr", 1, [0x12, 0x34, 0x81, 0x80, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0x61, 0, 0, 1, 0, 1, 0xc0, 0x0c, 0, 1, 0, 1, 0, 0, 0, 0x3c, 0, 8, 1, 2]],
    ["dns/no-outputs/short-header", 1, [1, 2, 3, 4]],
    ["dns/reject/records-129", 1, [0x12, 0x34, 1, 0, 0, 0x81, 0, 0, 0, 0, 0, 0]],
    ["dns/reject/records-138", 1, [0x12, 0x34, 1, 0, 0, 0x81, 0, 2, 0, 3, 0, 4]],
    ["dns/ok/name-255", 1, [...[0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], 61, ...new Array(61).fill(97), 63, ...new Array(63).fill(97), 63, ...new Array(63).fill(97), 63, ...new Array(63).fill(97), 0, 0, 1, 0, 1]],
    ["dns/reject/name-256", 1, [...[0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], 62, ...new Array(62).fill(97), 63, ...new Array(63).fill(97), 63, ...new Array(63).fill(97), 63, ...new Array(63).fill(97), 0, 0, 1, 0, 1]],
    ["dns/ok/fuel-63", 1, [...[0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], ...new Array(63).fill(0).flatMap(() => [1, 97]), 0, 0, 1, 0, 1]],
    ["dns/reject/fuel-64", 1, [...[0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], ...new Array(64).fill(0).flatMap(() => [1, 97]), 0, 0, 1, 0, 1]],
    ["dns/no-outputs/wrong-op", 0, dnsHeaderOnly],
  ].map(([label, op, bytes]) => ({ label, op, bytes }));
  return { http, dns };
}

function generatedVectors(count, seed) {
  const rnd = mulberry32(seed);
  const http = [];
  const dns = [];
  const httpSeeds = [
    bytesOf("GET /index.html HTTP/1.1\r\nHost: example.com\r\n\r\n"),
    bytesOf("POST /api HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nhello"),
    bytesOf("GET / HTTP/1.1\r\nA: b\r\n\r\n"),
  ];
  const dnsSeeds = [
    [0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 7, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65, 3, 0x63, 0x6f, 0x6d, 0, 0, 1, 0, 1],
    [0x12, 0x34, 0x81, 0x80, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0x61, 0, 0, 1, 0, 1, 0xc0, 0x0c, 0, 1, 0, 1, 0, 0, 0, 0x3c, 0, 4, 1, 2, 3, 4],
  ];
  const methods = ["GET", "POST", "PUT", "DELETE", "HEAD", "OPTIONS", "", "A", "G ET", "GE\tT"];
  const targets = ["/", "/a", "/index.html", "/a/b?c=d", "*", "", "/".repeat(1024), "/".repeat(1025)];
  const versions = ["HTTP/1.1", "HTTP/1.0", "HTTP/1.2", "http/1.1", "HTTP/1.11", "HTTP/1.", "HTTPS/1.1"];
  const headerNames = [
    "Host", "Content-Length", "content-length", "CONTENT-LENGTH",
    "Transfer-Encoding", "transfer-encoding", "X-A", "X", "X Y", "X\tY",
  ];
  const headerValues = ["a", "", "5", "chunked", "a:b", "a\rb", "a\tb", "x".repeat(30)];
  const be16 = (n) => [(n >> 8) & 255, n & 255];
  const cat = (...xs) => xs.flat();

  function genName(cur) {
    const mode = ri(rnd, 10);
    if (mode < 6 || cur <= 12) {
      const labels = [];
      const count = ri(rnd, 6);
      let total = 0;
      for (let i = 0; i < count; i++) {
        const m = ri(rnd, 12);
        const len = m === 0 ? 63 : m === 1 ? 64 + ri(rnd, 64) : 1 + ri(rnd, 63);
        if (total + len + 1 > 320) break;
        labels.push(len, ...Array.from({ length: len }, () => 97 + ri(rnd, 26)));
        total += len + 1;
      }
      labels.push(0);
      return labels;
    }
    const ptr = 12 + ri(rnd, Math.max(1, cur - 12));
    return [0xc0 | ((ptr >> 8) & 0x3f), ptr & 255];
  }

  for (let t = 0; t < count; t++) {
    // HTTP grammar + mutations
    const requestLine = cat(
      bytesOf(pick(rnd, methods)),
      [32],
      bytesOf(pick(rnd, targets)),
      [32],
      bytesOf(pick(rnd, versions)),
      [13, 10],
    );
    const headers = [];
    const headerCount = ri(rnd, 5);
    for (let i = 0; i < headerCount; i++) {
      const name = pick(rnd, headerNames);
      const value = pick(rnd, headerValues);
      const shape = ri(rnd, 8);
      const sep = shape === 0 ? " : " : shape === 1 ? ": " : ": ";
      const prefix = shape === 2 ? " " : "";
      headers.push(...bytesOf(prefix + name + sep + value + "\r\n"));
    }
    let packet = [...requestLine, ...headers, 13, 10];
    if (ri(rnd, 5) === 0) {
      const tail = ["body", "\r", "\n", "x\r\n"];
      packet.push(...bytesOf(pick(rnd, tail)));
    }
    if (ri(rnd, 5) === 1) packet = packet.slice(0, ri(rnd, packet.length + 1));
    const injections = ri(rnd, 3);
    for (let i = 0; i < injections; i++) {
      const pos = ri(rnd, packet.length + 1);
      packet.splice(pos, 0, pick(rnd, [0, 10, 13, 127, 255, 58, 32, 9]));
    }
    if (packet.length > 4096) packet = packet.slice(0, 4096);
    http.push({ label: `generated/http#${t}`, op: 1, bytes: packet });

    // DNS grammar
    const qd = ri(rnd, 5);
    const an = ri(rnd, 4);
    const ns = ri(rnd, 3);
    const ar = ri(rnd, 3);
    let body = [];
    let cur = 12;
    const totalRecords = Math.min(qd + an + ns + ar, 40);
    for (let i = 0; i < totalRecords; i++) {
      const name = genName(cur);
      body.push(...name);
      cur += name.length;
      if (i < qd) {
        body.push(0, 1, 0, 1);
        cur += 4;
      } else {
        const rd = ri(rnd, 20) === 0 ? ri(rnd, 300) : ri(rnd, 8);
        body.push(0, 1, 0, 1, 0, 0, 0, 0x3c, ...be16(rd));
        cur += 10;
        const actual = ri(rnd, 8) === 0 ? rd : ri(rnd, rd + 1);
        for (let j = 0; j < actual; j++) body.push(ri(rnd, 256));
        cur += actual;
      }
      if (cur > 520) break;
    }
    let dnsPacket = cat([0x12, 0x34, 1, 0], be16(qd), be16(an), be16(ns), be16(ar), body);
    if (ri(rnd, 6) === 0) {
      const extra = ri(rnd, 8);
      for (let i = 0; i < extra; i++) dnsPacket.push(ri(rnd, 256));
    }
    if (ri(rnd, 6) === 0 && dnsPacket.length > 12) {
      dnsPacket = dnsPacket.slice(0, 12 + ri(rnd, dnsPacket.length - 11));
    }
    if (dnsPacket.length > 512) dnsPacket = dnsPacket.slice(0, 512);
    dns.push({ label: `generated/dns#${t}`, op: 1, bytes: dnsPacket });
  }

  // Seeded raw/mutation probes.
  for (let t = 0; t < Math.max(500, Math.floor(count / 2)); t++) {
    const n = ri(rnd, 160);
    const alphabet = [13, 10, 32, 0, 9, 58, 47, 46, 49, 65, 90, 97, 122, 127, 128, 255];
    http.push({
      label: `generated/http-random#${t}`,
      op: 1,
      bytes: Array.from({ length: n }, () => (ri(rnd, 3) === 0 ? ri(rnd, 256) : pick(rnd, alphabet))),
    });
    const dn = 12 + ri(rnd, 100);
    const dAlphabet = [0, 1, 2, 3, 0xc0, 0x0c, 0x3f, 0x40, 0x80, 0xbf, 0x41, 0x61, 0xff];
    dns.push({
      label: `generated/dns-random#${t}`,
      op: 1,
      bytes: Array.from({ length: dn }, () => (ri(rnd, 3) === 0 ? ri(rnd, 256) : pick(rnd, dAlphabet))),
    });
  }
  return { http, dns };
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------
let tmpDir = null;
try {
  if (!opts.json) {
    log(`[full-parser] repo: ${REPO_ROOT}`);
  }
  const lower = resolveNobleLower();
  if (!opts.json) log(`[full-parser] compiler: ${lower}`);

  const modulePath = opts.module ? path.resolve(opts.module) : path.join(REPO_ROOT, MODULE_REL);
  if (!fs.existsSync(modulePath)) {
    throw new Error(`missing ${opts.module ? modulePath : MODULE_REL}`);
  }
  const moduleSrc = fs.readFileSync(modulePath, "utf8");

  tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "noble-full-parser-"));
  fs.chmodSync(tmpDir, 0o700);

  const compiled = {
    http1: compileParser(lower, EXPECTED.http1, tmpDir),
    dns: compileParser(lower, EXPECTED.dns, tmpDir),
  };

  const artifacts = {};
  for (const key of ["http1", "dns"]) {
    const spec = EXPECTED[key];
    const c = compiled[key];
    const digest = blake3Hex(c.bytes);
    const ssaDigest = c.meta.ssa_blake3;
    const embedded = extractUInt8List(moduleSrc, `${key}ShippedBytes`);
    const embeddedDigest = blake3Hex(embedded);
    artifacts[key] = {
      symbol: spec.symbol,
      lean_def: spec.leanDef,
      nssa: spec.nssa,
      text_len: c.bytes.length,
      text_blake3: digest,
      ssa_blake3: ssaDigest,
      static_stack_bound_bytes: c.meta.static_stack_bound_bytes,
      embedded_len: embedded.length,
      embedded_blake3: embeddedDigest,
    };
    if (c.bytes.length !== spec.textLen) {
      fail("E_ARTIFACT_LENGTH_DRIFT", `${key}: compiled ${c.bytes.length} B != pinned ${spec.textLen} B`);
    }
    if (digest !== spec.rawTextBlake3) {
      fail("E_ARTIFACT_DIGEST_DRIFT", `${key}: compiled blake3 ${digest} != pinned ${spec.rawTextBlake3}`);
    }
    if (ssaDigest !== spec.ssaBlake3) {
      fail("E_SSA_DIGEST_DRIFT", `${key}: .nssa blake3 ${ssaDigest} != pinned ${spec.ssaBlake3}`);
    }
    if (c.meta.static_stack_bound_bytes !== spec.stackBound) {
      fail(
        "E_STACK_BOUND_DRIFT",
        `${key}: static stack bound ${c.meta.static_stack_bound_bytes} B != pinned ${spec.stackBound} B`,
      );
    }
    if (embedded.length !== c.bytes.length || embeddedDigest !== digest) {
      fail(
        "E_MODULE_BYTES_DRIFT",
        `${key}: embedded ${embedded.length} B (blake3 ${embeddedDigest}) != compiled ${c.bytes.length} B (blake3 ${digest}); ` +
          `regenerate ${key}ShippedBytes in ${opts.module ? modulePath : MODULE_REL}`,
      );
    }
    if (embedded.length === spec.gateBytes) {
      fail("E_PARSER_IS_GATE_BYTES", `${key}: shipped bytes length equals the ${spec.gateBytes}-byte gate proof`);
    }
  }

  const depths = {
    http1: extractDepth(moduleSrc, "http1ProofDepth"),
    dns: extractDepth(moduleSrc, "dnsProofDepth"),
  };
  for (const key of ["http1", "dns"]) {
    if (depths[key] !== "observedBytesKAT") {
      fail(
        "E_MODULE_PROOF_STATUS_CHANGED",
        `${key}: module depth is ${depths[key]}, expected observedBytesKAT; review and update the release-claim wiring before changing it`,
      );
    }
  }

  const harness = buildHarness(tmpDir);
  const kats = katVectors();

  // Negative controls for the checker itself: the comparator must accept a
  // matching row, reject a corrupted audit word, honour the untouched-ctx
  // canary, and the byte-list extractor must round-trip known bytes.
  {
    const synthetic = "def testBytes : List UInt8 := [\n  0x01, 0x02, 0xff,\n]\n";
    const parsed = extractUInt8List(synthetic, "testBytes");
    if (parsed.length !== 3 || parsed[0] !== 1 || parsed[1] !== 2 || parsed[2] !== 255) {
      throw new Error("byte-list extractor self-test failed");
    }
    const vector = kats.http.find((v) => v.label === "http1/ok/get");
    const expected = KAT_EXPECTED.http1[vector.label];
    const baseline = failures.length;
    const good = { rc: expected.rc, words: [0n, 0n, 0n, BigInt(expected.w3)], ctxTailClean: true };
    compareRows("selftest/good", [vector], [good], http1Outputs);
    const acceptedGood = failures.length === baseline;
    failures.length = baseline;
    const bad = { rc: expected.rc, words: [0n, 0n, 0n, BigInt(expected.w3 + 1)], ctxTailClean: true };
    compareRows("selftest/bad-ctx", [vector], [bad], http1Outputs);
    const rejectedBad = failures.length === baseline + 1;
    failures.length = baseline;
    const nullVector = kats.http.find((v) => v.label === "http1/no-outputs/empty");
    compareRows("selftest/null-good", [nullVector], [{ rc: -1, words: [CTX_CANARY, CTX_CANARY, CTX_CANARY, CTX_CANARY], ctxTailClean: true }], http1Outputs);
    const acceptedUntouched = failures.length === baseline;
    failures.length = baseline;
    compareRows("selftest/null-bad", [nullVector], [{ rc: -1, words: [CTX_CANARY, CTX_CANARY, CTX_CANARY, 0n], ctxTailClean: true }], http1Outputs);
    const rejectedTouched = failures.length === baseline + 1;
    failures.length = baseline;
    compareRows("selftest/ctx-tail-bad", [vector], [{ ...good, ctxTailClean: false }], http1Outputs);
    const rejectedTail = failures.length === baseline + 1;
    failures.length = baseline;
    compareRows("selftest/null-tail-bad", [nullVector], [{ rc: -1, words: [CTX_CANARY, CTX_CANARY, CTX_CANARY, CTX_CANARY], ctxTailClean: false }], http1Outputs);
    const rejectedNullTail = failures.length === baseline + 1;
    failures.length = baseline;
    if (!acceptedGood || !rejectedBad || !acceptedUntouched || !rejectedTouched || !rejectedTail || !rejectedNullTail) {
      throw new Error("spec/parser comparator self-test failed");
    }
  }

  const httpVectors = [...kats.http];
  const dnsVectors = [...kats.dns];
  const generated = generatedVectors(opts.fuzz, 0xc0ffee);
  httpVectors.push(...generated.http);
  dnsVectors.push(...generated.dns);

  const outcomeStats = {};
  for (const [label, vectors, binName, parser] of [
    ["http1", httpVectors, compiled.http1.binPath, http1Outputs],
    ["dns", dnsVectors, compiled.dns.binPath, dnsOutputs],
  ]) {
    const corpus = path.join(tmpDir, `${label}.corpus`);
    writeCorpus(corpus, vectors);
    const observed = runCorpus(harness, binName, corpus, vectors.length, 0x00);
    const observedTail = runCorpus(harness, binName, corpus, vectors.length, 0x5a);
    const tailDependent = [];
    for (let i = 0; i < vectors.length; i++) {
      const a = observed[i];
      const b = observedTail[i];
      if (a.rc !== b.rc || a.ctxTailClean !== b.ctxTailClean || a.words.some((w, k) => w !== b.words[k])) {
        tailDependent.push({
          label: vectors[i].label ?? `generated#${i}`,
          op: vectors[i].op,
          len: vectors[i].bytes.length,
          bytes_hex: Buffer.from(vectors[i].bytes).toString("hex"),
          tail_0x00: { rc: a.rc, ctx: a.words.map((w) => w.toString()) },
          tail_0x5a: { rc: b.rc, ctx: b.words.map((w) => w.toString()) },
        });
      }
    }
    if (tailDependent.length > 0) {
      fail(
        "E_PARSER_READS_BEYOND_LEN",
        `${label}: ${tailDependent.length} vectors changed result when bytes past the declared \`len\` changed; the parser read outside its input length`,
        tailDependent.slice(0, 8),
      );
    }
    outcomeStats[label] = { ...compareRows(label, vectors, observed, parser), tailDependent: tailDependent.length };
    if (!opts.json) {
      log(
        `[full-parser] ${label}: executed ${vectors.length} vectors against exact compiled bytes ` +
          `(accept=${outcomeStats[label].accepted} reject=${outcomeStats[label].rejected} ` +
          `no-outputs=${outcomeStats[label].noOutputs})`,
      );
    }
  }

  // KAT expected values: the script's oracle must reproduce the literals the
  // Lean module proves. This catches oracle/Lean drift independently of the
  // artifact execution above.
  const katOracleMismatches = [];
  for (const v of kats.http) {
    const spec = http1Outputs(v.op, v.bytes);
    const expected = KAT_EXPECTED.http1[v.label];
    if (!(v.label in (v.label.startsWith("http1/") ? KAT_EXPECTED.http1 : KAT_EXPECTED.dns))) {
      katOracleMismatches.push({ parser: "http1", label: v.label, reason: "missing KAT_EXPECTED row" });
      continue;
    }
    if (JSON.stringify(spec) !== JSON.stringify(expected)) {
      katOracleMismatches.push({ parser: "http1", label: v.label, spec, expected });
    }
  }
  for (const v of kats.dns) {
    const spec = dnsOutputs(v.op, v.bytes);
    const expected = KAT_EXPECTED.dns[v.label];
    if (!(v.label in (v.label.startsWith("http1/") ? KAT_EXPECTED.http1 : KAT_EXPECTED.dns))) {
      katOracleMismatches.push({ parser: "dns", label: v.label, reason: "missing KAT_EXPECTED row" });
      continue;
    }
    if (JSON.stringify(spec) !== JSON.stringify(expected)) {
      katOracleMismatches.push({ parser: "dns", label: v.label, spec, expected });
    }
  }
  if (katOracleMismatches.length > 0) {
    fail("E_KAT_ORACLE_DRIFT", "script oracle no longer matches the Lean KAT literals", katOracleMismatches);
  }

  // Route ledger: the committed status of the exact shipped bytes.
  let routeLedger = null;
  try {
    const ledger = JSON.parse(fs.readFileSync(path.join(REPO_ROOT, ROUTE_LEDGER_REL), "utf8"));
    routeLedger = {};
    const drift = [];
    for (const [kernel, expected] of Object.entries(ROUTE_EXPECTATIONS)) {
      const rec = ledger.kernels?.[kernel];
      if (!rec) {
        drift.push({ kernel, reason: "kernel missing from ledger" });
        continue;
      }
      routeLedger[kernel] = rec;
      for (const route of ["regalloc_leaf", "regalloc_linked"]) {
        for (const [field, value] of Object.entries(expected[route])) {
          if (rec[route]?.[field] !== value) {
            drift.push({
              kernel,
              route,
              field,
              expected: value,
              observed: rec[route]?.[field],
            });
          }
        }
      }
    }
    if (ledger.kernels?.[EXPECTED.http1.nssa]?.regalloc_leaf?.text_len !== compiled.http1.bytes.length) {
      fail(
        "E_ROUTE_LEDGER_STALE",
        `http1 leaf route text_len ${ledger.kernels?.[EXPECTED.http1.nssa]?.regalloc_leaf?.text_len} != compiled ${compiled.http1.bytes.length}`,
      );
    }
    if (ledger.kernels?.[EXPECTED.dns.nssa]?.regalloc_leaf?.text_len !== compiled.dns.bytes.length) {
      fail(
        "E_ROUTE_LEDGER_STALE",
        `dns leaf route text_len ${ledger.kernels?.[EXPECTED.dns.nssa]?.regalloc_leaf?.text_len} != compiled ${compiled.dns.bytes.length}`,
      );
    }
    if (drift.length > 0) {
      const message = "PCC route verdicts for the shipped parser bytes changed";
      fail("E_ROUTE_LEDGER_CHANGED", message, drift);
      if (!opts.json) {
        log(`[full-parser] ${opts.strictRouteLedger ? "FAIL" : "WARNING"}: ${message}: ${JSON.stringify(drift)}`);
      }
    }
  } catch (e) {
    fail("E_ROUTE_LEDGER_UNREADABLE", String(e));
  }

  // Release claim: package metadata must not call these parser symbols a
  // bytes-level proof. The honest metadata is already present for the two
  // spec-only parsers: tier AUTHENTICATED_BYTES, evidence scope
  // "spec_only_no_compiled_byte_refinement", manifest semantic_admission:false.
  // Any proof-bearing tier or wider scope while the module records
  // observedBytesKAT is a P1 violation.
  let releaseClaim = null;
  try {
    const releasePath = opts.releaseScript
      ? path.resolve(opts.releaseScript)
      : path.join(REPO_ROOT, RELEASE_SCRIPT_REL);
    const releaseSrc = fs.readFileSync(releasePath, "utf8");
    const transportSrc = fs.readFileSync(
      path.join(REPO_ROOT, "tools/noble-crypto-so/evidence-transport.mjs"),
      "utf8",
    );
    const authenticatedTier =
      /export const AUTHENTICATED_BYTES_TIER = "([^"]+)"/.exec(transportSrc)?.[1] ?? "AUTHENTICATED_BYTES";

    const parseStart = releaseSrc.indexOf("const parseManifest = {");
    const parseEnd = releaseSrc.indexOf("const parseSoPath", parseStart);
    const parseSection = parseStart >= 0 && parseEnd > parseStart ? releaseSrc.slice(parseStart, parseEnd) : "";
    const resolveTier = (token) =>
      token === "AUTHENTICATED_BYTES_TIER" ? authenticatedTier : token?.replace(/^"|"$/g, "") ?? null;
    const manifestTierToken = /verification_tier:\s*([A-Za-z0-9_."]+)/.exec(parseSection)?.[1] ?? null;
    const manifestTier = resolveTier(manifestTierToken);
    const semanticAdmissionFalse = /semantic_admission:\s*false/.test(parseSection);
    const manifestEvidenceScope = /evidence_scope:\s*"([^"]+)"/.exec(parseSection)?.[1] ?? null;

    const parseSymbol = (symbol) => {
      const idx = releaseSrc.indexOf(`symbol: "${symbol}"`);
      if (idx < 0) return { present: false, tier: null, evidenceScope: null };
      const section = releaseSrc.slice(idx, idx + 1600);
      const tierToken = /verification_tier:\s*([A-Za-z0-9_."]+)/.exec(section)?.[1] ?? null;
      return {
        present: true,
        tier: resolveTier(tierToken),
        evidenceScope: /evidence_scope:\s*"([^"]+)"/.exec(section)?.[1] ?? null,
      };
    };
    const symbols = {
      noble_http1_req_parse: parseSymbol("noble_http1_req_parse"),
      noble_dns_wire_parse: parseSymbol("noble_dns_wire_parse"),
    };
    const specOnlyScope = "spec_only_no_compiled_byte_refinement";
    const symbolsHonest = Object.values(symbols).every(
      (s) => s.present && s.tier === authenticatedTier && s.evidenceScope === specOnlyScope,
    );
    const manifestHonest =
      manifestTier === authenticatedTier &&
      semanticAdmissionFalse &&
      manifestEvidenceScope === "authenticated_bytes_only";
    const manifestProofClaiming = new Set([
      "T1_NATIVE_BYTES",
      "T2_SEMANTIC",
      "SPEC_VERIFIED",
      "STATEMENT_CHECKED",
      "COMPILATION_VERIFIED",
      "ADMITTED",
    ]).has(manifestTier);
    const depthsBelowUniversal =
      depths.http1 !== "universalBytesExecution" || depths.dns !== "universalBytesExecution";
    const unsupported = depthsBelowUniversal && (manifestProofClaiming || !manifestHonest || !symbolsHonest);
    releaseClaim = {
      manifest_tier: manifestTier,
      manifest_evidence_scope: manifestEvidenceScope,
      manifest_semantic_admission_false: semanticAdmissionFalse,
      symbols,
      expected_symbol_scope: specOnlyScope,
      module_depths: depths,
      acknowledged_spec_only_metadata: manifestHonest && symbolsHonest,
      unsupported,
    };
    if (unsupported) {
      const message =
        "release metadata overstates the HTTP/DNS parser evidence: the module records observedBytesKAT " +
        "and the route ledger has no certificate for the shipped leaf bytes " +
        "(http1 leaf rejected E_PCC_REGALLOC_ALLOC_MAP_INVALID, linked skipped E_COVERAGE_RESOURCE_BUDGET; " +
        "dns leaf rejected E_PCC_REGALLOC_UNSUPPORTED_OP, linked verified only for the 1,992-byte lowering). " +
        "Expected per-symbol tier AUTHENTICATED_BYTES with evidence_scope spec_only_no_compiled_byte_refinement " +
        "and manifest semantic_admission:false; otherwise require universal executable refinement of the " +
        "3,682/1,180-byte artifacts.";
      fail("E_FULL_PARSER_T1_CLAIM_UNSUPPORTED", message, releaseClaim);
      if (!opts.json) {
        log(`[full-parser] ${opts.strictReleaseClaim || opts.check ? "FAIL" : "P1 FINDING"}: ${message}`);
      }
    } else if (!opts.json) {
      log(
        `[full-parser] release claim: tier=${manifestTier} scope=${manifestEvidenceScope} ` +
          `symbols=${specOnlyScope} (authenticated-bytes metadata, not a parser refinement claim)`,
      );
    }
  } catch (e) {
    fail("E_RELEASE_SCRIPT_UNREADABLE", String(e));
  }

  const alwaysFatal = new Set([
    "E_FULL_PARSER_SPEC_DIVERGENCE",
    "E_PARSER_READS_BEYOND_LEN",
    "E_ARTIFACT_LENGTH_DRIFT",
    "E_ARTIFACT_DIGEST_DRIFT",
    "E_SSA_DIGEST_DRIFT",
    "E_STACK_BOUND_DRIFT",
    "E_MODULE_BYTES_DRIFT",
    "E_PARSER_IS_GATE_BYTES",
    "E_MODULE_PROOF_STATUS_CHANGED",
    "E_KAT_ORACLE_DRIFT",
    "E_ROUTE_LEDGER_STALE",
    "E_ROUTE_LEDGER_UNREADABLE",
    "E_RELEASE_SCRIPT_UNREADABLE",
  ]);
  const fatal = failures.filter((f) => {
    if (f.code === "E_ROUTE_LEDGER_CHANGED") return opts.strictRouteLedger;
    return opts.check || alwaysFatal.has(f.code);
  });
  const summary = {
    schema: "noble-full-parser-refinement-check/v1",
    trust: "execution-test-not-proof",
    compiler: lower,
    artifacts,
    kats: { http1: kats.http.length, dns: kats.dns.length },
    generated: { http1: generated.http.length, dns: generated.dns.length },
    outcomes: outcomeStats,
    abi_probe: { tail_a: "0x00", tail_b: "0x5a", dependent_vectors:
      Object.fromEntries(Object.entries(outcomeStats).map(([k, v]) => [k, v.tailDependent])) },
    module_depths: depths,
    route_ledger: routeLedger,
    release_claim: releaseClaim,
    result: fatal.length === 0 ? "pass" : "fail",
    failures,
    advisories: failures.filter((f) => !fatal.includes(f)),
  };

  if (opts.json) console.log(JSON.stringify(summary, null, 2));
  else {
    log(
      `[full-parser] status: ${failures.length === 0 ? "PASS (execution agreement)" : "FAIL"} ` +
        `http1=${artifacts.http1.text_len}B/${artifacts.http1.text_blake3.slice(0, 16)}… ` +
        `dns=${artifacts.dns.text_len}B/${artifacts.dns.text_blake3.slice(0, 16)}… ` +
        `depth=${depths.http1}/${depths.dns}`,
    );
    log(
      `[full-parser] note: agreement is corpus-tested, not a ∀-input refinement theorem; ` +
        `T1 requires universalBytesExecution`,
    );
    for (const f of failures) log(`[full-parser] FAIL ${f.code}: ${f.message}`);
  }

  // A divergence, a byte-pin mismatch, or a stale ledger is always a failure;
  // --check additionally promotes the advisory release-metadata finding.
  if (fatal.length > 0) process.exit(1);
  process.exit(0);
} catch (e) {
  console.error(`[full-parser] ERROR: ${e instanceof Error ? e.stack ?? e.message : String(e)}`);
  process.exit(2);
} finally {
  if (tmpDir && !opts.keep) {
    try {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    } catch {
      /* best-effort cleanup */
    }
  } else if (tmpDir && opts.keep) {
    console.error(`[full-parser] kept temporary directory: ${tmpDir}`);
  }
}
