#!/usr/bin/env bun
/**
 * GPU-HW-33: Full Multi-Function `.nssa` Module Compiler Verification Harness
 *
 * Verifies:
 *  1. Multi-function `.nssa` module with flat zero-allocation `struct FrameHdr`,
 *     cross-function `call parse_hdr` / `call score_frame`, bounds-checked linear
 *     `slice.view` / `slice.load` / `slice.store`, and `iterate`.
 *  2. DWARF Debug Info (`--debug-dwarf`): `llvm-dwarfdump --debug-info` & `--debug-line`
 *     confirm real `.debug_info` subprograms and `.debug_line` entries mapping back to
 *     the exact `.nssa` source filename and line numbers!
 *  3. Zero-Libc Streaming Static Linux x86_64 ELF (`build-nssa --no-libc --stream-io --debug-dwarf`):
 *     - GNU `readelf -d -l -s`: 0 `DT_NEEDED`, 0 `PT_INTERP`, 0 `libc`/`UND` symbols
 *     - Binary size < 8 KB
 *     - Pinned `compiler-lab validate elf-facts` + `--replay` PASS
 *  4. Alive2 v21.0: Proves `raw.ll` vs `o3.ll` refinement `sound` on `parse_hdr`!
 *  5. Live Streaming Execution: Pipes real binary 8-byte wire frames (4,096 frames = 32 KB
 *     and multi-chunk 10,000 frames = 80 KB) into the standalone zero-libc ELF over `stdin`,
 *     asserting exact bit-for-bit match against an independent JS BigInt reference!
 *  6. Negative Controls:
 *     - Out-of-bounds `slice.load` / `slice.store` (negative idx, idx == len, idx >> len,
 *       negative offset) safely guarded (zero crash, zero UB, sentinel memory intact!)
 *     - SSA redefinition (`E_SSA_REDEF`) refused
 *     - Unknown `struct` field (`E_STRUCT_UNKNOWN_FIELD`) refused
 *     - Aliasing buffer call (`E_AFFINE_ALIAS_VIOLATION`) refused
 */

import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const TARGET_DIR =
  process.env.CARGO_TARGET_DIR ||
  (fs.existsSync('/home/brittonr/.cargo-target/release/noble-gpu-lower')
    ? '/home/brittonr/.cargo-target'
    : '/home/brittonr/.cargo-target-hw33');
const LOWER_BIN = `${TARGET_DIR}/release/noble-gpu-lower`;

const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN_DIR ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const READELF_BIN =
  process.env.NOBLE_READELF_BIN ||
  '/nix/store/06cd0la3gmknmkfnl3h2l2d462hl757q-binutils-wrapper-2.46/bin/readelf';
const COMPILER_LAB_BIN =
  process.env.NOBLE_COMPILER_LAB_BIN ||
  '/nix/store/ncb6i0xq1hnipdn4fyw9frzdav4qfjzk-compiler-lab-0.1.0/bin/compiler-lab';
const ALIVE2_BIN =
  process.env.NOBLE_ALIVE2_BIN ||
  '/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv';

function assert(cond, msg) {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}

function runCmd(cmd, args, opts = {}) {
  const res = spawnSync(cmd, args, {
    encoding: opts.encoding ?? 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    signal: res.signal || null,
    error: res.error,
  };
}

// Independent JS BigInt reference for the wire-protocol frame validator
const MASK64 = (1n << 64n) - 1n;
function toI64(v) {
  const u = v & MASK64;
  return u >= 1n << 63n ? u - (1n << 64n) : u;
}

function refScoreFrame(w) {
  const uw = w & MASK64;
  const magic = (uw >> 48n) & 65535n;
  const len = (uw >> 32n) & 65535n;
  const flags = (uw >> 16n) & 65535n;
  if (magic === 20034n && len < 4096n) {
    const xf = toI64(w ^ flags);
    const x = toI64(xf ^ 2654435761n);
    return toI64(x * 1099511628211n);
  }
  return toI64(len | 3735879680n);
}

function generateFrames(count, seed = 0x123456789abcdef0n) {
  const buf = Buffer.alloc(count * 8);
  const view = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  let s = seed & MASK64;
  let digest = 0n;
  for (let i = 0; i < count; i++) {
    s = (s ^ ((s << 13n) & MASK64)) & MASK64;
    s = (s ^ (s >> 7n)) & MASK64;
    s = (s ^ ((s << 17n) & MASK64)) & MASK64;
    const magic = i % 5 === 0 ? 0x1234n : 20034n;
    const flen = s & 0x1fffn;
    const flags = (s >> 16n) & 0xffffn;
    const payload = (s >> 32n) & 0xffffn;
    const w = toI64((magic << 48n) | (flen << 32n) | (flags << 16n) | payload);
    view.setBigInt64(i * 8, w, true);
    digest = toI64(digest ^ refScoreFrame(w));
  }
  return { buf, digest };
}

function main() {
  assert(
    fs.existsSync(LOWER_BIN),
    `noble-gpu-lower binary missing at ${LOWER_BIN} (build with CARGO_TARGET_DIR=${TARGET_DIR})`
  );

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw33_'));
  try {
    console.log('=== GPU-HW-33: Full Multi-Function .nssa Module Compiler ===');

    // 1. Author real multi-function .nssa module with struct FrameHdr, cross-fn call,
    //    bounds-checked linear slices, and counted iterate loop.
    const nssaFile = path.join(tmpDir, 'wire_stream.nssa');
    const nssaSource = `// Multi-function .nssa wire-frame validator module
struct FrameHdr {
  magic: i64,
  len: i64,
  flags: i64,
}

fn parse_hdr(%w: i64) -> FrameHdr {
  %magic_raw = i64.shr %w, 48
  %magic = i64.and %magic_raw, 65535
  %len_raw = i64.shr %w, 32
  %len = i64.and %len_raw, 65535
  %flags_raw = i64.shr %w, 16
  %flags = i64.and %flags_raw, 65535
  %hdr = struct.new FrameHdr { magic: %magic, len: %len, flags: %flags }
  ret %hdr
}

fn score_frame(%w: i64) -> i64 {
  %hdr = call parse_hdr(%w)
  %m = struct.get %hdr, magic
  %l = struct.get %hdr, len
  %f = struct.get %hdr, flags
  %is_magic = i64.eq %m, 20034
  %len_ok = i64.lt %l, 4096
  %valid = i64.and %is_magic, %len_ok
  %tag = if %valid {
    %xf = i64.xor %w, %f
    %x = i64.xor %xf, 2654435761
    %h = i64.mul %x, 1099511628211
    yield %h
  } else {
    %err = i64.or %l, 3735879680
    yield %err
  }
  ret %tag
}

fn validate_stream(buf %frames, buf %out_tags, %n: i64) -> i64 {
  %in_s = slice.view %frames, 0, %n
  %out_s = slice.view %out_tags, 0, %n
  %digest = iterate %n (%i, %acc = 0) {
    %w = slice.load %in_s, %i
    %tag = call score_frame(%w)
    slice.store %out_s, %i, %tag
    %acc_next = i64.xor %acc, %tag
    yield %acc_next
  }
  ret %digest
}
`;
    fs.writeFileSync(nssaFile, nssaSource);

    const outDir = path.join(tmpDir, 'out');
    const buildRes = runCmd(LOWER_BIN, [
      'build-nssa',
      nssaFile,
      '--entry',
      'validate_stream',
      '--out-dir',
      outDir,
      '--no-libc',
      '--stream-io',
      '--debug-dwarf',
    ]);
    assert(
      buildRes.status === 0,
      `build-nssa failed (${buildRes.status}):\n${buildRes.stdout}\n${buildRes.stderr}`
    );
    const buildJson = JSON.parse(buildRes.stdout);
    assert(buildJson.status === 'ok', `unexpected build status: ${buildRes.stdout}`);
    assert(buildJson.zero_alloca_verified === true, 'expected zero_alloca_verified=true');
    assert(buildJson.affine_cert.proven_disjoint_buffers === true, 'affine cert failed');
    assert(buildJson.llvm_audit.passed === true, 'llvm provenance audit failed');
    assert(buildJson.debug_dwarf === true, 'expected debug_dwarf=true');
    assert(buildJson.dwarf_locations_emitted >= 20, 'too few DWARF locations emitted');

    const objPath = buildJson.x86_64_obj;
    const exePath = buildJson.no_libc_exe;
    const rawLlPath = buildJson.x86_64_ll;
    const o3LlPath = buildJson.x86_64_o3_ll;
    assert(fs.existsSync(objPath), 'missing x86_64 .o');
    assert(fs.existsSync(exePath), 'missing no_libc_exe');

    // 2. Verify DWARF debug info & line table via llvm-dwarfdump on BOTH .o and final ELF
    const dwarfdumpBin = `${LLVM21_BIN}/llvm-dwarfdump`;
    const ddInfoObj = runCmd(dwarfdumpBin, ['--debug-info', objPath]);
    assert(ddInfoObj.status === 0, `llvm-dwarfdump --debug-info failed: ${ddInfoObj.stderr}`);
    assert(
      ddInfoObj.stdout.includes('wire_stream.nssa'),
      `missing wire_stream.nssa in .o .debug_info:\n${ddInfoObj.stdout}`
    );
    assert(
      ddInfoObj.stdout.includes('DW_TAG_subprogram') &&
        ddInfoObj.stdout.includes('"parse_hdr"') &&
        ddInfoObj.stdout.includes('"score_frame"') &&
        ddInfoObj.stdout.includes('"validate_stream"'),
      `missing subprogram DIEs in .o .debug_info:\n${ddInfoObj.stdout}`
    );

    const ddLineObj = runCmd(dwarfdumpBin, ['--debug-line', objPath]);
    assert(ddLineObj.status === 0, `llvm-dwarfdump --debug-line failed: ${ddLineObj.stderr}`);
    assert(
      ddLineObj.stdout.includes('wire_stream.nssa'),
      `missing wire_stream.nssa in .o .debug_line:\n${ddLineObj.stdout}`
    );
    const lineRows = ddLineObj.stdout
      .split('\n')
      .map((l) => l.trim())
      .filter((l) => /^0x[0-9a-f]+\s+\d+\s+\d+\s+\d+/.test(l));
    assert(
      lineRows.length >= 10,
      `expected >= 10 DWARF line table entries in .o, got ${lineRows.length}`
    );
    const dwarfSourceLines = new Set(
      lineRows.map((l) => Number(l.split(/\s+/)[1])).filter((n) => n > 0)
    );
    // Verify exact source lines from parse_hdr (lines 9-16), score_frame (lines 20-36), validate_stream (lines 40-49)
    assert(
      [...dwarfSourceLines].some((n) => n >= 8 && n <= 17) &&
        [...dwarfSourceLines].some((n) => n >= 19 && n <= 37) &&
        [...dwarfSourceLines].some((n) => n >= 39 && n <= 50),
      `DWARF line table missing source line ranges across all 3 functions: ${[...dwarfSourceLines].sort((a, b) => a - b).join(',')}`
    );

    // Also confirm the linked static ELF itself carries real DWARF entries!
    const ddInfoElf = runCmd(dwarfdumpBin, ['--debug-info', exePath]);
    const ddLineElf = runCmd(dwarfdumpBin, ['--debug-line', exePath]);
    assert(
      ddInfoElf.status === 0 &&
        ddInfoElf.stdout.includes('wire_stream.nssa') &&
        ddLineElf.status === 0 &&
        ddLineElf.stdout.includes('wire_stream.nssa'),
      `linked ELF missing DWARF debug info/line entries`
    );
    console.log(
      `  [PASS] DWARF (.debug_info + .debug_line): wire_stream.nssa, 3 DW_TAG_subprogram DIEs, ${lineRows.length} line-table rows in .o (also preserved in ELF)`
    );

    // 3. Verify Zero-Libc Static Linux x86_64 ELF via GNU readelf + compiler-lab elf-facts + --replay
    assert(
      buildJson.no_libc_exe_bytes < 8192,
      `expected < 8 KB static ELF, got ${buildJson.no_libc_exe_bytes} bytes`
    );
    const reDyn = runCmd(READELF_BIN, ['-d', exePath]);
    const rePhdr = runCmd(READELF_BIN, ['-l', exePath]);
    const reSym = runCmd(READELF_BIN, ['-s', exePath]);
    assert(!reDyn.stdout.includes('NEEDED'), `unexpected DT_NEEDED:\n${reDyn.stdout}`);
    assert(!rePhdr.stdout.includes('INTERP'), `unexpected PT_INTERP:\n${rePhdr.stdout}`);
    const undefSyms = reSym.stdout
      .split('\n')
      .filter((l) => /\bUND\b/.test(l) && !/^\s*0:/.test(l));
    assert(
      !reSym.stdout.includes('libc') && undefSyms.length === 0,
      `unexpected libc/UND symbols:\n${reSym.stdout}`
    );

    const elfReqPath = path.join(tmpDir, 'elf_facts_req.json');
    const elfOutDir = path.join(tmpDir, 'elf_facts_out');
    const elfReplayDir = path.join(tmpDir, 'elf_facts_replay');
    fs.writeFileSync(
      elfReqPath,
      JSON.stringify({
        schema: 1,
        profile: 'elf-facts-v1',
        scope: 'explicit-input-inventory',
        inputs: [{ locator: 'validate_stream_nolibc', path: exePath, blake3: null }],
        queries: ['dependencies', 'layout', 'symbols', 'relocations', 'candidate-providers'],
        runtime_bindings: 'not-requested',
      })
    );
    const cl1 = runCmd(COMPILER_LAB_BIN, [
      'validate',
      'elf-facts',
      '--request',
      elfReqPath,
      '--readelf',
      READELF_BIN,
      '--out',
      elfOutDir,
    ]);
    assert(cl1.status === 0, `compiler-lab elf-facts failed:\n${cl1.stdout}\n${cl1.stderr}`);
    const cl2 = runCmd(COMPILER_LAB_BIN, [
      'validate',
      'elf-facts',
      '--readelf',
      READELF_BIN,
      '--out',
      elfReplayDir,
      '--replay',
      elfOutDir,
    ]);
    assert(cl2.status === 0, `compiler-lab elf-facts --replay failed:\n${cl2.stdout}\n${cl2.stderr}`);
    console.log(
      `  [PASS] Zero-libc static ELF: ${buildJson.no_libc_exe_bytes} bytes (< 8 KB), 0 DT_NEEDED, 0 PT_INTERP, 0 libc/UND syms, compiler-lab elf-facts + --replay PASS`
    );

    // 4. Alive2 v21.0: Prove raw.ll vs o3.ll refinement `sound` on `parse_hdr` (struct header parser!)
    const aliveParse = runCmd(ALIVE2_BIN, [
      '--func=parse_hdr',
      '--disable-poison-input',
      '--disable-undef-input',
      rawLlPath,
      o3LlPath,
    ]);
    assert(
      aliveParse.status === 0 && aliveParse.stdout.includes('Transformation seems to be correct!'),
      `Alive2 raw.ll vs o3.ll on parse_hdr failed:\n${aliveParse.stdout}\n${aliveParse.stderr}`
    );
    // Also prove `score_frame` (post-inline -> -O3) refinement `sound`
    const inlinedLlPath = path.join(outDir, 'validate_stream.x86_64.inlined.ll');
    const optInline = runCmd(`${LLVM21_BIN}/opt`, [
      '-passes=inline',
      '-S',
      rawLlPath,
      '-o',
      inlinedLlPath,
    ]);
    assert(optInline.status === 0, `opt -passes=inline failed: ${optInline.stderr}`);
    const aliveScore = runCmd(ALIVE2_BIN, [
      '--func=score_frame',
      '--disable-poison-input',
      '--disable-undef-input',
      inlinedLlPath,
      o3LlPath,
    ]);
    assert(
      aliveScore.status === 0 && aliveScore.stdout.includes('Transformation seems to be correct!'),
      `Alive2 inlined.ll vs o3.ll on score_frame failed:\n${aliveScore.stdout}\n${aliveScore.stderr}`
    );
    console.log(
      '  [PASS] Alive2 v21.0: raw.ll -> o3.ll SOUND on `parse_hdr` (struct FrameHdr) AND inlined.ll -> o3.ll SOUND on `score_frame`'
    );

    // 5. Live Streaming Execution over stdin/stdout (4,096 frames = 32 KB, plus 10,000 frames = 80 KB multi-chunk)
    const streamRuns = [];
    for (const nFrames of [4096, 10000, 0]) {
      const { buf, digest } = generateFrames(nFrames, 0x123456789abcdef0n + BigInt(nFrames));
      const run = runCmd(exePath, [], { input: buf, encoding: 'utf8' });
      assert(
        run.status === 0 && run.signal === null,
        `streaming ELF failed on ${nFrames} frames (status=${run.status}, sig=${run.signal}): ${run.stderr}`
      );
      const parts = run.stdout.trim().split(/\s+/);
      assert(parts.length === 2, `unexpected streaming stdout: "${run.stdout}"`);
      const gotFrames = Number(parts[0]);
      const gotDigest = BigInt(parts[1]);
      assert(gotFrames === nFrames, `frame count mismatch: got ${gotFrames} != exp ${nFrames}`);
      assert(
        gotDigest === digest,
        `digest mismatch on ${nFrames} frames: got ${gotDigest} != exp ${digest}`
      );
      streamRuns.push({
        frames: nFrames,
        bytes: buf.length,
        digest: gotDigest.toString(),
        exact: true,
      });
    }
    console.log(
      `  [PASS] Live streaming stdin->stdout: 4,096 frames (32 KB) + 10,000 frames (80 KB multi-chunk) + 0 frames ALL bit-exact vs JS BigInt ref`
    );

    // 6. Negative Controls
    // 6a. Out-of-bounds slice index safely guarded (zero crash, zero UB, guard sentinels untouched!)
    const oobDir = path.join(tmpDir, 'oob');
    const oobNssa = path.join(tmpDir, 'oob_guard.nssa');
    fs.writeFileSync(
      oobNssa,
      `fn safe_slice_probe(buf %b0, %off: i64, %len: i64, %idx: i64, %val: i64) -> i64 {
  %s = slice.view %b0, %off, %len
  slice.store %s, %idx, %val
  %got = slice.load %s, %idx
  ret %got
}
`
    );
    const oobBuild = runCmd(LOWER_BIN, [
      'build-nssa',
      oobNssa,
      '--entry',
      'safe_slice_probe',
      '--out-dir',
      oobDir,
    ]);
    assert(oobBuild.status === 0, `oob build-nssa failed:\n${oobBuild.stdout}\n${oobBuild.stderr}`);
    const oobJson = JSON.parse(oobBuild.stdout);
    const oobDriverC = path.join(oobDir, 'oob_driver.c');
    const oobDriverExe = path.join(oobDir, 'oob_driver');
    fs.writeFileSync(
      oobDriverC,
      `#include <stdint.h>
#include <stdio.h>
extern int64_t safe_slice_probe(int64_t* b0, int64_t off, int64_t len, int64_t idx, int64_t val);
int main(void) {
    // Layout: [guard0, guard1, elem0, elem1, elem2, elem3, guard2, guard3]
    int64_t mem[8] = {
        0x1111222233334444LL, 0x5555666677778888LL,
        10, 20, 30, 40,
        0xAAAABBBBCCCCDDDDLL, 0x123456789ABCDEF0LL
    };
    // Valid in-bounds store & load at off=2, len=4, idx=1 -> mem[3] = 999
    if (safe_slice_probe(mem, 2, 4, 1, 999) != 999) return 1;
    if (mem[3] != 999) return 2;
    // OOB idx = -1 (must NOT touch mem[1] guard and must return 0!)
    if (safe_slice_probe(mem, 2, 4, -1, 777) != 0) return 3;
    // OOB idx = 4 (== len, must NOT touch mem[6] guard and must return 0!)
    if (safe_slice_probe(mem, 2, 4, 4, 777) != 0) return 4;
    // OOB idx = 1000000 (way out of bounds — must NOT segfault and must return 0!)
    if (safe_slice_probe(mem, 2, 4, 1000000, 777) != 0) return 5;
    // Negative slice offset -> clamped to empty slice -> must NOT touch mem[0] and return 0!
    if (safe_slice_probe(mem, -2, 4, 0, 777) != 0) return 6;
    // Negative slice len -> clamped to empty slice -> must return 0!
    if (safe_slice_probe(mem, 2, -4, 0, 777) != 0) return 7;
    // Verify all 4 guard sentinels remain untouched!
    if (mem[0] != 0x1111222233334444LL) return 8;
    if (mem[1] != 0x5555666677778888LL) return 9;
    if (mem[6] != 0xAAAABBBBCCCCDDDDLL) return 10;
    if (mem[7] != 0x123456789ABCDEF0LL) return 11;
    printf("OOB_GUARD_OK\\n");
    return 0;
}
`
    );
    const oobLink = runCmd(CLANG_BIN, ['-O2', oobDriverC, oobJson.x86_64_obj, '-o', oobDriverExe]);
    assert(oobLink.status === 0, `oob driver link failed: ${oobLink.stderr}`);
    const oobRun = runCmd(oobDriverExe, []);
    assert(
      oobRun.status === 0 && oobRun.stdout.trim() === 'OOB_GUARD_OK',
      `OOB slice guard test failed (rc=${oobRun.status}): ${oobRun.stdout}\n${oobRun.stderr}`
    );

    // 6b. SSA redefinition (`E_SSA_REDEF`) refused
    const redefFile = path.join(tmpDir, 'bad_redef.nssa');
    fs.writeFileSync(
      redefFile,
      `fn bad_redef(%x: i64) -> i64 {
  %x = i64.add %x, 1
  ret %x
}
`
    );
    const redefRes = runCmd(LOWER_BIN, [
      'build-nssa',
      redefFile,
      '--entry',
      'bad_redef',
      '--out-dir',
      path.join(tmpDir, 'neg1'),
    ]);
    assert(
      redefRes.status !== 0 && redefRes.stdout.includes('E_SSA_REDEF'),
      `expected E_SSA_REDEF rejection, got: ${redefRes.stdout}`
    );

    // 6c. Unknown struct field (`E_STRUCT_UNKNOWN_FIELD`) refused
    const badFieldFile = path.join(tmpDir, 'bad_field.nssa');
    fs.writeFileSync(
      badFieldFile,
      `struct FrameHdr { magic: i64, len: i64 }
fn bad_field(%a: i64, %b: i64) -> i64 {
  %h = struct.new FrameHdr { magic: %a, len: %b }
  %x = struct.get %h, bogus_field
  ret %x
}
`
    );
    const badFieldRes = runCmd(LOWER_BIN, [
      'build-nssa',
      badFieldFile,
      '--entry',
      'bad_field',
      '--out-dir',
      path.join(tmpDir, 'neg2'),
    ]);
    assert(
      badFieldRes.status !== 0 && badFieldRes.stdout.includes('E_STRUCT_UNKNOWN_FIELD'),
      `expected E_STRUCT_UNKNOWN_FIELD rejection, got: ${badFieldRes.stdout}`
    );

    // 6d. Overlapping linear buffer alias (`E_AFFINE_ALIAS_VIOLATION`) refused
    const badAliasFile = path.join(tmpDir, 'bad_alias.nssa');
    fs.writeFileSync(
      badAliasFile,
      `fn pair_copy(buf %a, buf %b) -> i64 {
  %v = buf.load %a, 0
  buf.store %b, 0, %v
  ret %v
}
fn caller(buf %b0) -> i64 {
  %r = call pair_copy(%b0, %b0)
  ret %r
}
`
    );
    const badAliasRes = runCmd(LOWER_BIN, [
      'build-nssa',
      badAliasFile,
      '--entry',
      'caller',
      '--out-dir',
      path.join(tmpDir, 'neg3'),
    ]);
    assert(
      badAliasRes.status !== 0 && badAliasRes.stdout.includes('E_AFFINE_ALIAS_VIOLATION'),
      `expected E_AFFINE_ALIAS_VIOLATION rejection, got: ${badAliasRes.stdout}`
    );

    console.log(
      '  [PASS] Negative controls: OOB slice guards (5 cases, sentinels intact, 0 crash/UB), E_SSA_REDEF, E_STRUCT_UNKNOWN_FIELD, E_AFFINE_ALIAS_VIOLATION'
    );

    const summary = {
      status: 'pass',
      milestone: 'GPU-HW-33',
      source_file: 'wire_stream.nssa',
      structs: buildJson.structs,
      functions: buildJson.functions,
      zero_alloca_verified: buildJson.zero_alloca_verified,
      dwarf: {
        enabled: true,
        locations_emitted: buildJson.dwarf_locations_emitted,
        obj_line_table_rows: lineRows.length,
        elf_dwarf_preserved: true,
      },
      no_libc_elf: {
        bytes: buildJson.no_libc_exe_bytes,
        blake3: buildJson.no_libc_exe_blake3,
        dt_needed: 0,
        pt_interp: 0,
        libc_or_und_symbols: 0,
        compiler_lab_elf_facts: 'pass',
        compiler_lab_replay: 'pass',
      },
      alive2_v21: {
        parse_hdr_raw_vs_o3: 'sound',
        score_frame_inlined_vs_o3: 'sound',
      },
      live_streaming_runs: streamRuns,
      negative_controls: {
        oob_slice_guards: 'pass',
        ssa_redef_refused: 'E_SSA_REDEF',
        unknown_struct_field_refused: 'E_STRUCT_UNKNOWN_FIELD',
        buffer_alias_call_refused: 'E_AFFINE_ALIAS_VIOLATION',
      },
    };
    console.log('\nGPU-HW-33 SUMMARY:');
    console.log(JSON.stringify(summary, null, 2));
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
