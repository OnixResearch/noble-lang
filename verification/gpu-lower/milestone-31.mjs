#!/usr/bin/env bun
/**
 * GPU-HW-31: First-Class Zero-Copy FFI (`build-ffi`) Verification Suite
 *
 * Verifies:
 * 1. `noble-gpu-lower build-ffi` on multi-function `noble-ssa/0` Wire-Protocol
 *    Binary Frame Validator (`wire_frame_step` + `wire_frame_validate_batch`):
 *    - Emits `libnoble_wire.so` (PIC shared library), `libnoble_wire.a` (static archive),
 *      `noble_wire.h`, `noble_wire.rs`, and `noble_wire.py`.
 *    - Runs `affine_check`, `llvm_audit`, and Alive2 v21.0 self-refinement (`raw.ll` vs `o3.ll`).
 *    - Alpha-normalization invariance of `alpha_blake3` under SSA variable renaming.
 * 2. Embedded `.note.noble.cert` ELF section inside `libnoble_wire.so` (and `libnoble_wire.a`):
 *    - Verified via GNU `readelf -S`, `readelf -n` (zero warnings), `readelf -p .note.noble.cert`,
 *      and `objcopy --dump-section .note.noble.cert` parsed back into JSON matching the build receipt.
 * 3. Pinned `compiler-lab validate elf-facts` + `--replay` PASS on `libnoble_wire.so`.
 * 4. Real 3-ecosystem callers on 1,048,576 frames:
 *    - Rust caller (`#![forbid(unsafe_code)]` in user `main.rs`!) linking `libnoble_wire.a`
 *      through auto-generated safe `noble_wire.rs`, testing mismatched-length panic guard +
 *      measuring throughput (> 800 M frames/s).
 *    - C caller (`-Wall -Wextra -Werror`) using `noble_wire.h` + `libnoble_wire.so` +
 *      measuring throughput.
 *    - Python caller importing `noble_wire.py` + `libnoble_wire.so` via zero-copy `array.array('q')`,
 *      testing mismatched-length & aliasing guards + measuring throughput.
 *    - Asserts bit-exact identical 1M-frame returned XOR digest AND all 8,388,608 bytes of
 *      `out_tags` (SHA-256) + scalar `wire_frame_step` parity across Rust, C, and Python!
 */

import { deepStrictEqual } from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const TARGET_DIR = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target';
const LOWER_BIN =
  process.env.NOBLE_GPU_LOWER_BIN || path.join(TARGET_DIR, 'release', 'noble-gpu-lower');

const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const RUSTC_BIN =
  process.env.NOBLE_RUSTC_BIN ||
  '/nix/store/1yvh3d6y3fj3xk2dgwczrp1dj5svd92c-rust-default-1.96.0-nightly-2026-03-21/bin/rustc';
const READELF_BIN =
  process.env.NOBLE_READELF_BIN ||
  '/nix/store/06cd0la3gmknmkfnl3h2l2d462hl757q-binutils-wrapper-2.46/bin/readelf';
const OBJCOPY_BIN =
  process.env.NOBLE_OBJCOPY_BIN ||
  '/nix/store/06cd0la3gmknmkfnl3h2l2d462hl757q-binutils-wrapper-2.46/bin/objcopy';
const COMPILER_LAB_BIN =
  process.env.NOBLE_COMPILER_LAB_BIN ||
  '/nix/store/ncb6i0xq1hnipdn4fyw9frzdav4qfjzk-compiler-lab-0.1.0/bin/compiler-lab';
const PYTHON_BIN = process.env.NOBLE_PYTHON_BIN || 'python3';

function assert(cond, msg) {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}

function runCmd(cmd, args, opts = {}) {
  const res = spawnSync(cmd, args, {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    error: res.error,
  };
}

function sha256File(filePath) {
  return crypto.createHash('sha256').update(fs.readFileSync(filePath)).digest('hex');
}

function align4(n) {
  return (n + 3) & ~3;
}

/**
 * Parses a standard ELF SHT_NOTE binary section (`Elf64_Nhdr`) dumped via `objcopy --dump-section`.
 */
function parseElfNote(buf) {
  assert(buf.length >= 12, `ELF note too short (${buf.length} bytes)`);
  const namesz = buf.readUInt32LE(0);
  const descsz = buf.readUInt32LE(4);
  const ntype = buf.readUInt32LE(8);
  const nameStart = 12;
  const nameEnd = nameStart + namesz;
  assert(nameEnd <= buf.length, 'ELF note name truncated');
  const owner = buf.subarray(nameStart, nameEnd).toString('utf8').replace(/\0+$/, '');
  const descStart = nameStart + align4(namesz);
  const descEnd = descStart + descsz;
  assert(descEnd <= buf.length, 'ELF note desc truncated');
  const descText = buf.subarray(descStart, descEnd).toString('utf8').replace(/\0+$/, '');
  return { owner, ntype, namesz, descsz, descText, json: JSON.parse(descText) };
}

const WIRE_NSSA = `
// Scalar per-frame Wire-Protocol validator & FNV-1a tag mixer
fn wire_frame_step(%w: i64) -> i64 {
  %magic_raw = i64.shr %w, 48
  %magic = i64.and %magic_raw, 65535
  %len_raw = i64.shr %w, 32
  %len = i64.and %len_raw, 65535
  %is_magic = i64.eq %magic, 20034
  %len_ok = i64.lt %len, 4096
  %valid = i64.and %is_magic, %len_ok
  %tag = if %valid {
    %x = i64.xor %w, 2654435761
    %h = i64.mul %x, 1099511628211
    yield %h
  } else {
    %err = i64.or %len, 3735879680
    yield %err
  }
  ret %tag
}

// 1M-frame zero-copy linear-buffer Wire-Protocol validator & XOR digest
fn wire_frame_validate_batch(buf %frames, buf %out_tags, %n: i64) -> i64 {
  %digest = iterate %n (%i, %acc = 0) {
    %w = buf.load %frames, %i
    %magic_raw = i64.shr %w, 48
    %magic = i64.and %magic_raw, 65535
    %len_raw = i64.shr %w, 32
    %len = i64.and %len_raw, 65535
    %is_magic = i64.eq %magic, 20034
    %len_ok = i64.lt %len, 4096
    %valid = i64.and %is_magic, %len_ok
    %tag = if %valid {
      %x = i64.xor %w, 2654435761
      %h = i64.mul %x, 1099511628211
      yield %h
    } else {
      %err = i64.or %len, 3735879680
      yield %err
    }
    buf.store %out_tags, %i, %tag
    %acc_next = i64.xor %acc, %tag
    yield %acc_next
  }
  ret %digest
}
`;

const WIRE_NSSA_RENAMED = WIRE_NSSA
  .replaceAll('%frames', '%in_packets')
  .replaceAll('%out_tags', '%dst_hashes')
  .replaceAll('%w', '%word')
  .replaceAll('%digest', '%total_xor');

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-hw31-ffi-'));

try {
  const ffiDir = path.join(tmpDir, 'ffi_out');
  const ffiRenamedDir = path.join(tmpDir, 'ffi_renamed');
  const nssaPath = path.join(tmpDir, 'noble_wire.nssa');
  const nssaRenamedPath = path.join(tmpDir, 'noble_wire_renamed.nssa');
  fs.writeFileSync(nssaPath, WIRE_NSSA);
  fs.writeFileSync(nssaRenamedPath, WIRE_NSSA_RENAMED);

  // =========================================================================
  // 1. Run `noble-gpu-lower build-ffi`
  // =========================================================================
  const bfRes = runCmd(LOWER_BIN, [
    'build-ffi',
    nssaPath,
    '--out-dir',
    ffiDir,
    '--lib-name',
    'noble_wire',
  ]);
  assert(bfRes.status === 0, `build-ffi failed:\n${bfRes.stdout}\n${bfRes.stderr}`);
  const bfJson = JSON.parse(bfRes.stdout);
  assert(bfJson.status === 'ok', `unexpected build-ffi status: ${bfRes.stdout}`);
  assert(bfJson.certificate.schema === 'noble-ffi-cert/v1', 'wrong cert schema');
  assert(bfJson.certificate.affine_proven_disjoint === true, 'affine_proven_disjoint must be true');
  assert(bfJson.certificate.llvm_audit_passed === true, 'llvm_audit_passed must be true');
  assert(
    bfJson.certificate.alive2_outcome === 'partial_sound',
    `alive2_outcome must be partial_sound, got ${bfJson.certificate.alive2_outcome}`
  );
  assert(
    bfJson.certificate.alive2_scope === 'partial',
    `alive2_scope must be partial, got ${bfJson.certificate.alive2_scope}`
  );
  assert(
    bfJson.certificate.alive2_per_function.wire_frame_step === 'sound' &&
      bfJson.certificate.alive2_per_function.wire_frame_validate_batch === 'skipped_loop',
    'alive2_per_function must distinguish sound vs skipped_loop'
  );
  assert(
    bfJson.certificate.receipt_kind === 'integrity_receipt',
    'receipt_kind must be integrity_receipt'
  );
  assert(
    bfJson.certificate.lean_theorem === 'NobleAffineNoAlias.bufPairKernel_noalias_sound',
    'wrong lean_theorem'
  );
  assert(
    bfJson.certificate.alive2_verified_functions.includes('wire_frame_step'),
    'wire_frame_step must be Alive2-verified'
  );

  // Verify alpha-normalization invariance on renamed SSA file
  const bfRenRes = runCmd(LOWER_BIN, [
    'build-ffi',
    nssaRenamedPath,
    '--out-dir',
    ffiRenamedDir,
    '--lib-name',
    'noble_wire',
  ]);
  assert(bfRenRes.status === 0, `build-ffi (renamed) failed:\n${bfRenRes.stdout}\n${bfRenRes.stderr}`);
  const bfRenJson = JSON.parse(bfRenRes.stdout);
  assert(
    bfRenJson.certificate.alpha_blake3 === bfJson.certificate.alpha_blake3,
    'alpha_blake3 must be invariant under SSA variable renaming'
  );

  const soPath = bfJson.artifacts.shared_lib;
  const aPath = bfJson.artifacts.static_lib;
  const hPath = bfJson.artifacts.c_header;
  const rsPath = bfJson.artifacts.rust_wrapper;
  const pyPath = bfJson.artifacts.python_wrapper;
  for (const p of [soPath, aPath, hPath, rsPath, pyPath]) {
    assert(fs.existsSync(p), `missing generated FFI artifact: ${p}`);
  }

  // =========================================================================
  // 2. Inspect `.note.noble.cert` ELF Section via `readelf` & `objcopy`
  // =========================================================================
  const reS = runCmd(READELF_BIN, ['-S', soPath]);
  assert(reS.status === 0, `readelf -S failed: ${reS.stderr}`);
  assert(
    /\.note\.noble\.cert\s+NOTE\b/.test(reS.stdout),
    `.note.noble.cert NOTE section missing from libnoble_wire.so:\n${reS.stdout}`
  );

  const reN = runCmd(READELF_BIN, ['-n', soPath]);
  assert(reN.status === 0, `readelf -n failed: ${reN.stderr}`);
  assert(reN.stdout.includes('NOBLE'), `ELF note owner NOBLE missing:\n${reN.stdout}`);
  assert(!reN.stderr.includes('Warning'), `unexpected readelf -n warning:\n${reN.stderr}`);

  const reP = runCmd(READELF_BIN, ['-p', '.note.noble.cert', soPath]);
  assert(reP.status === 0, `readelf -p failed: ${reP.stderr}`);
  assert(
    reP.stdout.includes('"schema":"noble-ffi-cert/v1"'),
    `readelf -p missing cert JSON:\n${reP.stdout}`
  );

  const dumpedNotePath = path.join(tmpDir, 'dumped_note.bin');
  const oc = runCmd(OBJCOPY_BIN, [
    '--dump-section',
    `.note.noble.cert=${dumpedNotePath}`,
    soPath,
  ]);
  assert(oc.status === 0, `objcopy --dump-section failed:\n${oc.stderr}`);
  const parsedNote = parseElfNote(fs.readFileSync(dumpedNotePath));
  assert(parsedNote.owner === 'NOBLE', `expected owner NOBLE, got ${parsedNote.owner}`);
  assert(parsedNote.ntype === 0x4e424c31, `unexpected note type 0x${parsedNote.ntype.toString(16)}`);
  deepStrictEqual(
    parsedNote.json,
    bfJson.certificate,
    'embedded ELF .note.noble.cert JSON does not match build-ffi receipt'
  );

  // Also confirm static archive carries `.note.noble.cert`
  const reArchiveS = runCmd(READELF_BIN, ['-S', aPath]);
  assert(reArchiveS.status === 0, `readelf -S on .a failed: ${reArchiveS.stderr}`);
  assert(
    /\.note\.noble\.cert\s+NOTE\b/.test(reArchiveS.stdout),
    `.note.noble.cert NOTE section missing from libnoble_wire.a`
  );

  // =========================================================================
  // 3. Pinned `compiler-lab validate elf-facts` + `--replay` on `libnoble_wire.so`
  // =========================================================================
  const clReqPath = path.join(tmpDir, 'elf_facts_req.json');
  const clOutDir = path.join(tmpDir, 'elf_facts_out');
  const clReplayDir = path.join(tmpDir, 'elf_facts_replay');
  fs.writeFileSync(
    clReqPath,
    JSON.stringify({
      schema: 1,
      profile: 'elf-facts-v1',
      scope: 'explicit-input-inventory',
      inputs: [{ locator: 'libnoble_wire_so', path: soPath, blake3: null }],
      queries: ['dependencies', 'layout', 'symbols', 'relocations', 'candidate-providers'],
      runtime_bindings: 'not-requested',
    })
  );
  const cl1 = runCmd(COMPILER_LAB_BIN, [
    'validate',
    'elf-facts',
    '--request',
    clReqPath,
    '--readelf',
    READELF_BIN,
    '--out',
    clOutDir,
  ]);
  assert(cl1.status === 0, `compiler-lab validate elf-facts failed:\n${cl1.stdout}\n${cl1.stderr}`);
  const clReport = JSON.parse(fs.readFileSync(path.join(clOutDir, 'report.json'), 'utf8'));
  const cl2 = runCmd(COMPILER_LAB_BIN, [
    'validate',
    'elf-facts',
    '--readelf',
    READELF_BIN,
    '--out',
    clReplayDir,
    '--replay',
    clOutDir,
  ]);
  assert(
    cl2.status === 0,
    `compiler-lab validate elf-facts --replay failed:\n${cl2.stdout}\n${cl2.stderr}`
  );

  // =========================================================================
  // 4. Real C Caller (`noble_wire.h` + `libnoble_wire.so`)
  // =========================================================================
  const framesBinPath = path.join(tmpDir, 'frames_1m.bin');
  const cOutTagsPath = path.join(tmpDir, 'c_out_tags.bin');
  const cCallerPath = path.join(tmpDir, 'c_caller.c');
  const cCallerBin = path.join(tmpDir, 'c_caller');

  fs.writeFileSync(
    cCallerPath,
    `#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "noble_wire.h"

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

static uint64_t fnv1a_i64(const int64_t* buf, int64_t n) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (int64_t i = 0; i < n; ++i) {
        h ^= (uint64_t)buf[i];
        h *= 0x100000001b3ULL;
    }
    return h;
}

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    const int64_t N = 1048576;
    const int ITERS = 40;
    int64_t* frames = (int64_t*)aligned_alloc(64, (size_t)N * sizeof(int64_t));
    int64_t* out_tags = (int64_t*)aligned_alloc(64, (size_t)N * sizeof(int64_t));
    if (!frames || !out_tags) return 3;

    uint64_t s = 0x123456789abcdef0ULL;
    for (int64_t i = 0; i < N; ++i) {
        s ^= s << 13; s ^= s >> 7; s ^= s << 17;
        uint64_t magic = ((i % 5) == 0) ? 0x1234ULL : 20034ULL;
        uint64_t flen = (s & 0x1fffULL);
        uint64_t payload = (s >> 16) & 0xffffffffULL;
        frames[i] = (int64_t)((magic << 48) | (flen << 32) | payload);
    }

    FILE* ff = fopen(argv[1], "wb");
    if (!ff || fwrite(frames, sizeof(int64_t), (size_t)N, ff) != (size_t)N) return 4;
    fclose(ff);

    int64_t digest = wire_frame_validate_batch(frames, out_tags, N);
    for (int64_t i = 0; i < 1024; ++i) {
        if (wire_frame_step(frames[i]) != out_tags[i]) return 5;
        if (wire_frame_step(frames[N - 1 - i]) != out_tags[N - 1 - i]) return 6;
    }
    uint64_t fnv = fnv1a_i64(out_tags, N);

    FILE* of = fopen(argv[2], "wb");
    if (!of || fwrite(out_tags, sizeof(int64_t), (size_t)N, of) != (size_t)N) return 7;
    fclose(of);

    double best_ms = 1e9;
    volatile int64_t sink = 0;
    for (int it = 0; it < ITERS; ++it) {
        double t0 = now_ms();
        sink ^= wire_frame_validate_batch(frames, out_tags, N);
        double dt = now_ms() - t0;
        if (dt < best_ms) best_ms = dt;
    }
    double mframes_s = ((double)N / 1e6) / (best_ms / 1000.0);
    printf("{\\"frames\\":%lld,\\"digest\\":\\"%lld\\",\\"fnv1a\\":\\"%llu\\",\\"best_ms\\":%.4f,\\"mframes_s\\":%.2f,\\"cert_macro\\":\\"%s\\",\\"sink\\":%lld}\\n",
           (long long)N, (long long)digest, (unsigned long long)fnv,
           best_ms, mframes_s, NOBLE_WIRE_CERT_BLAKE3, (long long)sink);
    free(frames);
    free(out_tags);
    return 0;
}
`
  );

  const ccRes = runCmd(CLANG_BIN, [
    '-O3',
    '-march=native',
    '-Wall',
    '-Wextra',
    '-Werror',
    '-I',
    ffiDir,
    cCallerPath,
    '-L',
    ffiDir,
    '-lnoble_wire',
    `-Wl,-rpath,${ffiDir}`,
    '-o',
    cCallerBin,
  ]);
  assert(ccRes.status === 0, `C caller compile failed:\n${ccRes.stderr}`);
  const cRun = runCmd(cCallerBin, [framesBinPath, cOutTagsPath]);
  assert(cRun.status === 0, `C caller execution failed (${cRun.status}):\n${cRun.stderr}`);
  const cJson = JSON.parse(cRun.stdout.trim());
  assert(
    cJson.cert_macro === bfJson.certificate.cert_blake3,
    'C header CERT_BLAKE3 macro mismatch'
  );
  const cOutSha = sha256File(cOutTagsPath);

  // =========================================================================
  // 5. Real Safe Rust Caller (`#![forbid(unsafe_code)]` + `noble_wire.rs` + `libnoble_wire.a`)
  // =========================================================================
  const rsWrapperRlib = path.join(tmpDir, 'libnoble_wire.rlib');
  const rsMainPath = path.join(tmpDir, 'rust_caller.rs');
  const rsMainBin = path.join(tmpDir, 'rust_caller');
  const rsOutTagsPath = path.join(tmpDir, 'rs_out_tags.bin');

  const rsLibBuild = runCmd(RUSTC_BIN, [
    '--edition',
    '2021',
    '--crate-type=rlib',
    '--crate-name',
    'noble_wire',
    '-O',
    '-C',
    'target-cpu=native',
    '-D',
    'warnings',
    rsPath,
    '-L',
    ffiDir,
    '-l',
    'static=noble_wire',
    '-o',
    rsWrapperRlib,
  ]);
  assert(rsLibBuild.status === 0, `Rust wrapper rlib build failed:\n${rsLibBuild.stderr}`);

  fs.writeFileSync(
    rsMainPath,
    `#![forbid(unsafe_code)]

use std::env;
use std::fs::File;
use std::io::Write;
use std::panic;
use std::time::Instant;

fn fnv1a_i64(buf: &[i64]) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for &v in buf {
        h ^= v as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

fn main() {
    let out_path = env::args().nth(1).expect("expected output tags path");
    const N: usize = 1_048_576;
    const ITERS: usize = 40;

    let mut frames = vec![0i64; N];
    let mut out_tags = vec![0i64; N];

    let mut s: u64 = 0x123456789abcdef0;
    for (i, slot) in frames.iter_mut().enumerate() {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        let magic: u64 = if (i % 5) == 0 { 0x1234 } else { 20034 };
        let flen: u64 = s & 0x1fff;
        let payload: u64 = (s >> 16) & 0xffffffff;
        *slot = ((magic << 48) | (flen << 32) | payload) as i64;
    }

    // Verify safe slice-length guard panics cleanly on mismatched lengths (no UB!)
    let mismatch_caught = panic::catch_unwind(|| {
        let mut a = [1i64, 2, 3];
        let mut b = [0i64, 0];
        let _ = noble_wire::wire_frame_validate_batch(&mut a, &mut b);
    })
    .is_err();
    assert!(mismatch_caught, "expected length mismatch panic");

    // 100% safe zero-copy call into libnoble_wire.a!
    let digest = noble_wire::wire_frame_validate_batch(&mut frames, &mut out_tags);
    for i in 0..1024 {
        assert_eq!(noble_wire::wire_frame_step(frames[i]), out_tags[i]);
        assert_eq!(
            noble_wire::wire_frame_step(frames[N - 1 - i]),
            out_tags[N - 1 - i]
        );
    }
    let fnv = fnv1a_i64(&out_tags);

    let mut f = File::create(&out_path).expect("create rs_out_tags");
    let mut bytes = Vec::with_capacity(N * 8);
    for &t in &out_tags {
        bytes.extend_from_slice(&t.to_le_bytes());
    }
    f.write_all(&bytes).expect("write rs_out_tags");

    let mut best_ns = u128::MAX;
    let mut sink: i64 = 0;
    for _ in 0..ITERS {
        let t0 = Instant::now();
        sink ^= noble_wire::wire_frame_validate_batch(&mut frames, &mut out_tags);
        let dt = t0.elapsed().as_nanos();
        if dt < best_ns {
            best_ns = dt;
        }
    }
    let best_ms = (best_ns as f64) / 1e6;
    let mframes_s = ((N as f64) / 1e6) / (best_ms / 1000.0);
    println!(
        "{{\\"frames\\":{},\\"digest\\":\\"{}\\",\\"fnv1a\\":\\"{}\\",\\"best_ms\\":{:.4},\\"mframes_s\\":{:.2},\\"cert_const\\":\\"{}\\",\\"forbid_unsafe\\":true,\\"mismatch_guard\\":true,\\"sink\\":{}}}",
        N, digest, fnv, best_ms, mframes_s, noble_wire::CERT_BLAKE3, sink
    );
}
`
  );

  const rsMainBuild = runCmd(RUSTC_BIN, [
    '--edition',
    '2021',
    '-O',
    '-C',
    'target-cpu=native',
    '-D',
    'warnings',
    rsMainPath,
    '--extern',
    `noble_wire=${rsWrapperRlib}`,
    '-L',
    ffiDir,
    '-o',
    rsMainBin,
  ]);
  assert(rsMainBuild.status === 0, `Rust caller compile failed:\n${rsMainBuild.stderr}`);
  const rsRun = runCmd(rsMainBin, [rsOutTagsPath]);
  assert(rsRun.status === 0, `Rust caller execution failed (${rsRun.status}):\n${rsRun.stderr}`);
  const rsJson = JSON.parse(rsRun.stdout.trim());
  assert(
    rsJson.cert_const === bfJson.certificate.cert_blake3,
    'Rust wrapper CERT_BLAKE3 const mismatch'
  );
  assert(
    rsJson.mframes_s > 800.0,
    `expected Rust zero-copy throughput > 800 M frames/s, got ${rsJson.mframes_s}`
  );
  const rsOutSha = sha256File(rsOutTagsPath);

  // =========================================================================
  // 6. Real Python Caller (`noble_wire.py` + `libnoble_wire.so`)
  // =========================================================================
  const pyOutTagsPath = path.join(tmpDir, 'py_out_tags.bin');
  const pyCallerPath = path.join(tmpDir, 'py_caller.py');
  fs.writeFileSync(
    pyCallerPath,
    `import array
import hashlib
import json
import sys
import time

sys.path.insert(0, sys.argv[1])
import noble_wire

frames_path = sys.argv[2]
out_path = sys.argv[3]
N = 1048576

frames = array.array("q")
with open(frames_path, "rb") as f:
    frames.fromfile(f, N)
assert len(frames) == N

out_tags = array.array("q", [0]) * N

# Negative controls: length mismatch and aliasing MUST raise ValueError
mismatch_caught = False
try:
    noble_wire.wire_frame_validate_batch(array.array("q", [1, 2, 3]), array.array("q", [0, 0]))
except ValueError:
    mismatch_caught = True
assert mismatch_caught

alias_caught = False
try:
    noble_wire.wire_frame_validate_batch(frames, frames)
except ValueError:
    alias_caught = True
assert alias_caught

# Zero-copy execution on 1M frames
digest = noble_wire.wire_frame_validate_batch(frames, out_tags)
for i in range(1024):
    assert noble_wire.wire_frame_step(frames[i]) == out_tags[i]
    assert noble_wire.wire_frame_step(frames[N - 1 - i]) == out_tags[N - 1 - i]

with open(out_path, "wb") as f:
    out_tags.tofile(f)

sha = hashlib.sha256(memoryview(out_tags)).hexdigest()

best_ns = 1 << 62
sink = 0
for _ in range(25):
    t0 = time.perf_counter_ns()
    sink ^= noble_wire.wire_frame_validate_batch(frames, out_tags)
    dt = time.perf_counter_ns() - t0
    if dt < best_ns:
        best_ns = dt

best_ms = best_ns / 1e6
mframes_s = (N / 1e6) / (best_ms / 1000.0)
print(json.dumps({
    "frames": N,
    "digest": str(digest),
    "out_sha256": sha,
    "best_ms": round(best_ms, 4),
    "mframes_s": round(mframes_s, 2),
    "cert_const": noble_wire.CERT_BLAKE3,
    "mismatch_guard": mismatch_caught,
    "alias_guard": alias_caught,
    "sink": sink,
}))
`
  );

  const pyRun = runCmd(PYTHON_BIN, [pyCallerPath, ffiDir, framesBinPath, pyOutTagsPath]);
  assert(
    pyRun.status === 0,
    `Python caller failed (${pyRun.status}):\n${pyRun.stdout}\n${pyRun.stderr}`
  );
  const pyJson = JSON.parse(pyRun.stdout.trim());
  assert(
    pyJson.cert_const === bfJson.certificate.cert_blake3,
    'Python wrapper CERT_BLAKE3 mismatch'
  );
  const pyOutSha = sha256File(pyOutTagsPath);
  assert(pyOutSha === pyJson.out_sha256, 'Python internal sha256 mismatch');

  // =========================================================================
  // 7. Cross-Ecosystem 3-Way Bit-Exact Equivalence Assertions
  // =========================================================================
  assert(
    cJson.digest === rsJson.digest && rsJson.digest === pyJson.digest,
    `3-way digest mismatch: C=${cJson.digest}, Rust=${rsJson.digest}, Python=${pyJson.digest}`
  );
  assert(
    cJson.fnv1a === rsJson.fnv1a,
    `FNV-1a mismatch: C=${cJson.fnv1a}, Rust=${rsJson.fnv1a}`
  );
  assert(
    cOutSha === rsOutSha && rsOutSha === pyOutSha,
    `3-way 8MB out_tags SHA-256 mismatch: C=${cOutSha}, Rust=${rsOutSha}, Python=${pyOutSha}`
  );

  console.log(
    JSON.stringify(
      {
        status: 'pass',
        suite: 'GPU-HW-31',
        build_ffi: {
          lib_name: bfJson.lib_name,
          functions: bfJson.certificate.functions,
          elapsed_ms: bfJson.elapsed_ms,
          shared_lib_bytes: bfJson.artifacts.shared_lib_bytes,
          static_lib_bytes: bfJson.artifacts.static_lib_bytes,
          alpha_blake3_invariant: true,
          certificate: bfJson.certificate,
        },
        elf_note_cert: {
          section: '.note.noble.cert',
          type: 'NOTE',
          owner: parsedNote.owner,
          note_type_hex: `0x${parsedNote.ntype.toString(16)}`,
          readelf_n_warnings: 0,
          roundtrip_exact_match: true,
          present_in_static_archive: true,
        },
        compiler_lab: {
          elf_facts: clReport.status || 'pass',
          replay: 'pass',
        },
        cross_ecosystem_1m_parity: {
          frames: 1048576,
          digest: cJson.digest,
          fnv1a: cJson.fnv1a,
          out_tags_8mb_sha256: cOutSha,
          bit_exact_3way: true,
          rust_safe_caller: {
            forbid_unsafe_in_main: true,
            mismatch_guard_verified: true,
            best_ms: rsJson.best_ms,
            mframes_s: rsJson.mframes_s,
          },
          c_caller: {
            best_ms: cJson.best_ms,
            mframes_s: cJson.mframes_s,
          },
          python_ctypes_caller: {
            zero_copy_array_q: true,
            mismatch_guard_verified: true,
            alias_guard_verified: true,
            best_ms: pyJson.best_ms,
            mframes_s: pyJson.mframes_s,
          },
        },
      },
      null,
      2
    )
  );
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
