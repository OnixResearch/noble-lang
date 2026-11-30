#!/usr/bin/env bun
/**
 * GPU-HW-42B: Audit Defect Regression Suite
 *   - Defect 1C-Rust: Static buffer-access bounds analysis (`E_FFI_SLICE_OOB` on `peek(&mut [])`,
 *     `pub unsafe fn` on unguarded dynamic `dyn_peek` & negative index `neg_peek`)
 *   - Defect 1C-Python: Full byte-interval overlap check (`E_FFI_ALIAS_OVERLAP` on offset
 *     `memoryview` slices `mv[0:4]` vs `mv[1:5]` sharing 24 bytes) + `E_FFI_SLICE_OOB`
 *   - Defect 1B & Per-Function Alive2 Scope:
 *     * Full execution-relevant ELF section coverage (`.text`, `.rodata`, `.plt`, `.rela.dyn`,
 *       `.eh_frame`, etc.) with 1-byte `.rodata` tamper -> `E_EXEC_SECTION_TAMPERED`
 *     * External commitment pinning (`--expected-cert`, `--expected-exec-hash`) defeating full
 *       adversarial binary + receipt replacement (`E_UNEXPECTED_COMMITMENT`)
 *     * Honest per-function `alive2_per_function`, `alive2_scope` (`complete` / `partial` / `none`),
 *       and `alive2_outcome` (`sound` / `partial_sound` / `skipped_loops_only`)
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const targetRoot = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target-hw42b';
const gpuLowerBin =
  process.env.NOBLE_GPU_LOWER_BIN || path.join(targetRoot, 'release', 'noble-gpu-lower');
const rustcBin =
  process.env.NOBLE_RUSTC_BIN ||
  '/nix/store/1yvh3d6y3fj3xk2dgwczrp1dj5svd92c-rust-default-1.96.0-nightly-2026-03-21/bin/rustc';
const clangBin =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const readelfBin =
  process.env.NOBLE_READELF_BIN ||
  '/nix/store/06cd0la3gmknmkfnl3h2l2d462hl757q-binutils-wrapper-2.46/bin/readelf';
const pythonBin = process.env.NOBLE_PYTHON_BIN || 'python3';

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

function findSectionOffsetAndSize(soPath, sectionName) {
  const res = runCmd(readelfBin, ['-W', '-S', soPath]);
  assert.equal(res.status, 0, `readelf -W -S failed: ${res.stderr}`);
  for (const line of res.stdout.split('\n')) {
    const trimmed = line.trim();
    if (!trimmed.startsWith('[')) continue;
    // Example: [ 9] .rodata PROGBITS 0000000000002000 002000 000010 08 AM 0 0 8
    const afterBracket = trimmed.replace(/^\[\s*\d+\]\s+/, '');
    const cols = afterBracket.split(/\s+/);
    if (cols[0] === sectionName) {
      return {
        name: cols[0],
        offset: parseInt(cols[3], 16),
        size: parseInt(cols[4], 16),
      };
    }
  }
  return null;
}

const BOUNDS_AND_ALIAS_NSSA = `// Audit counterexamples for Defect 1C (Rust bounds + Python byte-interval overlap) & partial Alive2 scope
fn mix_scalar(%x: i64) -> i64 {
  %a = i64.mul %x, 3
  %b = i64.add %a, 7
  ret %b
}

fn peek(buf %b) -> i64 {
  %x = buf.load %b, 0
  ret %x
}

fn peek_at_3(buf %b) -> i64 {
  %x = buf.load %b, 3
  ret %x
}

fn dyn_peek(buf %b, %idx: i64) -> i64 {
  %x = buf.load %b, %idx
  ret %x
}

fn neg_peek(buf %b) -> i64 {
  %x = buf.load %b, -1
  ret %x
}

fn scale_copy(buf %src, buf %dst, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %v = buf.load %src, %i
    %scaled = i64.mul %v, 3
    %out = i64.add %scaled, 1
    buf.store %dst, %i, %out
    %acc2 = i64.add %acc, %out
    yield %acc2
  }
  ret %sum
}
`;

// Pure acyclic f64 function with an IEEE-754 constant so LLVM/ld emits a non-empty `.rodata` section
// while staying trivially fast (<0.1s) for Alive2 v21.0 self-refinement.
const RODATA_AUTHENTIC_NSSA = `fn poly_f64(%x: f64) -> f64 {
  %res = f64.add %x, 3.141592653589793
  ret %res
}
`;

// Adversarially rebuilt function with identical signature/symbol name, re-signed with a valid self-consistent receipt
const RODATA_ADVERSARIAL_NSSA = `fn poly_f64(%x: f64) -> f64 {
  %res = f64.add %x, 1337.0
  ret %res
}
`;

const t0 = Date.now();
const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-hw42b-ffi-elf-'));

try {
  assert.ok(
    fs.existsSync(gpuLowerBin),
    `noble-gpu-lower binary missing at ${gpuLowerBin}; build with CARGO_TARGET_DIR=${targetRoot}`,
  );

  // =========================================================================
  // 1. Build mixed bounds/alias/loop module & verify partial Alive2 scope
  // =========================================================================
  const mixedNssaPath = path.join(tmpDir, 'bounds_audit.nssa');
  const mixedDir = path.join(tmpDir, 'mixed_ffi');
  fs.writeFileSync(mixedNssaPath, BOUNDS_AND_ALIAS_NSSA);

  const mixedRes = runCmd(gpuLowerBin, [
    'build-ffi',
    mixedNssaPath,
    '--out-dir',
    mixedDir,
    '--lib-name',
    'bounds_audit',
  ]);
  assert.equal(mixedRes.status, 0, `build-ffi mixed failed:\n${mixedRes.stdout}\n${mixedRes.stderr}`);
  const mixedJson = JSON.parse(mixedRes.stdout);

  // Per-function Alive2 scope check (partial module)
  assert.equal(mixedJson.certificate.receipt_kind, 'integrity_receipt');
  assert.equal(mixedJson.certificate.alive2_scope, 'partial');
  assert.equal(mixedJson.certificate.alive2_outcome, 'partial_sound');
  assert.deepEqual(mixedJson.certificate.alive2_per_function, {
    mix_scalar: 'sound',
    peek: 'skipped_noalias_attr',
    peek_at_3: 'skipped_noalias_attr',
    dyn_peek: 'skipped_noalias_attr',
    neg_peek: 'skipped_noalias_attr',
    scale_copy: 'skipped_loop',
  });

  // Static bounds metadata checks
  const fnByName = Object.fromEntries(mixedJson.functions.map((f) => [f.name, f]));
  assert.equal(fnByName.peek.rust_wrapper_safe, true);
  assert.equal(fnByName.peek.buf_params[0].min_required_len, 1);
  assert.equal(fnByName.peek_at_3.rust_wrapper_safe, true);
  assert.equal(fnByName.peek_at_3.buf_params[0].min_required_len, 4);
  assert.equal(fnByName.dyn_peek.rust_wrapper_safe, false);
  assert.equal(fnByName.dyn_peek.buf_params[0].has_unguarded_index, true);
  assert.equal(fnByName.neg_peek.rust_wrapper_safe, false);
  assert.equal(fnByName.neg_peek.buf_params[0].has_unguarded_index, true);
  assert.equal(fnByName.scale_copy.rust_wrapper_safe, true);
  assert.equal(fnByName.scale_copy.length_scalar_idx, 0);

  // =========================================================================
  // 2. Defect 1C-Rust: Compile generated wrapper & prove safety guarantees
  // =========================================================================
  const rsWrapperPath = mixedJson.artifacts.rust_wrapper;
  const rsWrapperSrc = fs.readFileSync(rsWrapperPath, 'utf8');
  assert.ok(rsWrapperSrc.includes('pub fn peek(b: &mut [i64]) -> i64'));
  assert.ok(rsWrapperSrc.includes('pub fn peek_at_3(b: &mut [i64]) -> i64'));
  assert.ok(rsWrapperSrc.includes('pub unsafe fn dyn_peek(b: &mut [i64], idx: i64) -> i64'));
  assert.ok(rsWrapperSrc.includes('pub unsafe fn neg_peek(b: &mut [i64]) -> i64'));
  assert.ok(rsWrapperSrc.includes('pub fn scale_copy(src: &mut [i64], dst: &mut [i64]) -> i64'));

  const rlibPath = path.join(tmpDir, 'libbounds_audit.rlib');
  const rlibBuild = runCmd(rustcBin, [
    '--edition',
    '2021',
    '--crate-type=rlib',
    '--crate-name',
    'bounds_audit',
    '-O',
    '-D',
    'warnings',
    rsWrapperPath,
    '-L',
    mixedDir,
    '-l',
    'static=bounds_audit',
    '-o',
    rlibPath,
  ]);
  assert.equal(rlibBuild.status, 0, `rustc wrapper rlib failed:\n${rlibBuild.stderr}`);

  // 2a. Safe Rust caller (`#![forbid(unsafe_code)]`) reproducing `peek(&mut [])` counterexample!
  const safeCallerPath = path.join(tmpDir, 'safe_caller.rs');
  const safeCallerBin = path.join(tmpDir, 'safe_caller');
  fs.writeFileSync(
    safeCallerPath,
    `#![forbid(unsafe_code)]
use std::panic;

fn panic_msg(res: std::thread::Result<i64>) -> String {
    let err = res.expect_err("expected safe panic");
    if let Some(s) = err.downcast_ref::<&str>() {
        s.to_string()
    } else if let Some(s) = err.downcast_ref::<String>() {
        s.clone()
    } else {
        "<non-string panic>".to_string()
    }
}

fn main() {
    // Exact reviewer counterexample: peek(&mut []) MUST panic safely with E_FFI_SLICE_OOB!
    let msg_empty = panic_msg(panic::catch_unwind(|| {
        let mut empty: [i64; 0] = [];
        bounds_audit::peek(&mut empty)
    }));
    assert!(msg_empty.contains("E_FFI_SLICE_OOB"), "unexpected panic msg: {msg_empty}");

    // Valid call: peek(&mut [42]) == 42
    let mut one = [42i64];
    let got_42 = bounds_audit::peek(&mut one);
    assert_eq!(got_42, 42);

    // Higher constant index: peek_at_3 requires len >= 4
    let msg_short = panic_msg(panic::catch_unwind(|| {
        let mut short = [1i64, 2, 3];
        bounds_audit::peek_at_3(&mut short)
    }));
    assert!(msg_short.contains("E_FFI_SLICE_OOB"), "unexpected short panic msg: {msg_short}");

    let mut four = [10i64, 20, 30, 99];
    assert_eq!(bounds_audit::peek_at_3(&mut four), 99);

    // Counted-loop safe wrapper: equal lengths work, mismatched lengths panic cleanly
    let mut src = [1i64, 2, 3, 4];
    let mut dst = [0i64; 4];
    let sum = bounds_audit::scale_copy(&mut src, &mut dst);
    assert_eq!(dst, [4, 7, 10, 13]);
    assert_eq!(sum, 34);

    let msg_mismatch = panic_msg(panic::catch_unwind(|| {
        let mut a = [1i64, 2, 3];
        let mut b = [0i64, 0];
        bounds_audit::scale_copy(&mut a, &mut b)
    }));
    assert!(msg_mismatch.contains("E_FFI_SLICE_OOB"), "unexpected mismatch msg: {msg_mismatch}");

    println!("{{\\"peek_empty_panic\\":\\"E_FFI_SLICE_OOB\\",\\"peek_42\\":{},\\"peek_at_3_short_panic\\":\\"E_FFI_SLICE_OOB\\",\\"scale_copy_sum\\":{}}}", got_42, sum);
}
`,
  );
  const safeBuild = runCmd(rustcBin, [
    '--edition',
    '2021',
    '-O',
    '-D',
    'warnings',
    safeCallerPath,
    '--extern',
    `bounds_audit=${rlibPath}`,
    '-L',
    mixedDir,
    '-o',
    safeCallerBin,
  ]);
  assert.equal(safeBuild.status, 0, `safe caller compile failed:\n${safeBuild.stderr}`);
  const safeRun = runCmd(safeCallerBin, []);
  assert.equal(safeRun.status, 0, `safe caller run failed:\n${safeRun.stdout}\n${safeRun.stderr}`);
  const safeRustResult = JSON.parse(safeRun.stdout.trim());
  assert.equal(safeRustResult.peek_42, 42);
  assert.equal(safeRustResult.peek_empty_panic, 'E_FFI_SLICE_OOB');

  // 2b. Negative control: calling `dyn_peek` WITHOUT `unsafe {}` MUST fail `rustc`!
  const unguardedSafeAttemptPath = path.join(tmpDir, 'dyn_peek_no_unsafe.rs');
  fs.writeFileSync(
    unguardedSafeAttemptPath,
    `fn main() {
    let mut buf = [11i64, 22, 33];
    let _ = bounds_audit::dyn_peek(&mut buf, 2);
}
`,
  );
  const noUnsafeCompile = runCmd(rustcBin, [
    '--edition',
    '2021',
    unguardedSafeAttemptPath,
    '--extern',
    `bounds_audit=${rlibPath}`,
    '-L',
    mixedDir,
    '-o',
    path.join(tmpDir, 'dyn_peek_no_unsafe_bin'),
  ]);
  assert.notEqual(
    noUnsafeCompile.status,
    0,
    'rustc MUST refuse to call dyn_peek without unsafe {}!',
  );
  assert.ok(
    noUnsafeCompile.stderr.includes('E0133') ||
      noUnsafeCompile.stderr.includes('call to unsafe function'),
    `expected E0133 unsafe error, got:\n${noUnsafeCompile.stderr}`,
  );

  // 2c. Calling `dyn_peek` WITH `unsafe {}` works cleanly!
  const dynUnsafeCallerPath = path.join(tmpDir, 'dyn_peek_with_unsafe.rs');
  const dynUnsafeCallerBin = path.join(tmpDir, 'dyn_peek_with_unsafe');
  fs.writeFileSync(
    dynUnsafeCallerPath,
    `fn main() {
    let mut buf = [11i64, 22, 33];
    let v = unsafe { bounds_audit::dyn_peek(&mut buf, 2) };
    assert_eq!(v, 33);
    println!("{v}");
}
`,
  );
  const withUnsafeBuild = runCmd(rustcBin, [
    '--edition',
    '2021',
    dynUnsafeCallerPath,
    '--extern',
    `bounds_audit=${rlibPath}`,
    '-L',
    mixedDir,
    '-o',
    dynUnsafeCallerBin,
  ]);
  assert.equal(withUnsafeBuild.status, 0, `with-unsafe build failed:\n${withUnsafeBuild.stderr}`);
  const withUnsafeRun = runCmd(dynUnsafeCallerBin, []);
  assert.equal(withUnsafeRun.status, 0);
  assert.equal(withUnsafeRun.stdout.trim(), '33');

  // =========================================================================
  // 3. Defect 1C-Python: Exact offset-`memoryview` overlap & `peek` OOB guard
  // =========================================================================
  const pyTestPath = path.join(tmpDir, 'py_audit_test.py');
  fs.writeFileSync(
    pyTestPath,
    `import array
import json
import sys

sys.path.insert(0, sys.argv[1])
import bounds_audit

# Exact reviewer counterexample: offset memoryviews sharing 24 bytes!
arr = array.array("q", range(8))
mv = memoryview(arr)
before = list(arr)

overlap_err = None
try:
    bounds_audit.scale_copy(mv[0:4], mv[1:5])
except ValueError as e:
    overlap_err = str(e)
assert overlap_err is not None and "E_FFI_ALIAS_OVERLAP" in overlap_err, f"expected E_FFI_ALIAS_OVERLAP, got {overlap_err!r}"
assert list(arr) == before, "array must remain completely untouched when overlap guard rejects call"

# Reversed overlap order must also be rejected!
rev_overlap_err = None
try:
    bounds_audit.scale_copy(mv[1:5], mv[0:4])
except ValueError as e:
    rev_overlap_err = str(e)
assert rev_overlap_err is not None and "E_FFI_ALIAS_OVERLAP" in rev_overlap_err

# Disjoint adjacent slices mv[0:4] and mv[4:8] MUST succeed zero-copy!
adj_sum = bounds_audit.scale_copy(mv[0:4], mv[4:8])
assert list(arr[4:8]) == [1, 4, 7, 10], f"unexpected adjacent output: {list(arr[4:8])}"
assert adj_sum == 22

# Constant-index bounds guard in Python: peek(empty) -> ValueError(E_FFI_SLICE_OOB)
peek_oob_err = None
try:
    bounds_audit.peek(array.array("q"))
except ValueError as e:
    peek_oob_err = str(e)
assert peek_oob_err is not None and "E_FFI_SLICE_OOB" in peek_oob_err, f"expected E_FFI_SLICE_OOB, got {peek_oob_err!r}"

got_42 = bounds_audit.peek(array.array("q", [42]))
assert got_42 == 42

print(json.dumps({
    "offset_mv_overlap_rejected": True,
    "overlap_error_code": "E_FFI_ALIAS_OVERLAP",
    "reversed_overlap_rejected": True,
    "adjacent_disjoint_sum": adj_sum,
    "peek_empty_rejected": True,
    "peek_oob_error_code": "E_FFI_SLICE_OOB",
    "peek_42": got_42,
}))
`,
  );
  const pyRun = runCmd(pythonBin, [pyTestPath, mixedDir]);
  assert.equal(pyRun.status, 0, `Python audit test failed:\n${pyRun.stdout}\n${pyRun.stderr}`);
  const pyAuditResult = JSON.parse(pyRun.stdout.trim());

  // =========================================================================
  // 4. Defect 1B: Full Exec-Section Coverage (.rodata tamper) + External
  //    Commitment Pinning (--expected-cert / --expected-exec-hash) + Complete Scope
  // =========================================================================
  const authNssaPath = path.join(tmpDir, 'poly_auth.nssa');
  const authDir = path.join(tmpDir, 'auth_ffi');
  fs.writeFileSync(authNssaPath, RODATA_AUTHENTIC_NSSA);

  const authRes = runCmd(gpuLowerBin, [
    'build-ffi',
    authNssaPath,
    '--out-dir',
    authDir,
    '--lib-name',
    'poly_auth',
  ]);
  assert.equal(authRes.status, 0, `build-ffi authentic failed:\n${authRes.stdout}\n${authRes.stderr}`);
  const authJson = JSON.parse(authRes.stdout);
  const authCert = authJson.certificate;
  const authSoPath = authJson.artifacts.shared_lib;

  // Complete Alive2 scope check (all exported functions verified)
  assert.equal(authCert.receipt_kind, 'integrity_receipt');
  assert.equal(authCert.alive2_scope, 'complete');
  assert.equal(authCert.alive2_outcome, 'sound');
  assert.deepEqual(authCert.alive2_per_function, { poly_f64: 'sound' });
  assert.ok(authCert.exec_sections['.text'], 'exec_sections must include .text');
  assert.ok(authCert.exec_sections['.rodata'], 'exec_sections must include .rodata');
  assert.equal(authCert.exec_sections_blake3.length, 64);

  // Build adversarially rebuilt & self-consistently re-signed .so
  const evilNssaPath = path.join(tmpDir, 'poly_evil.nssa');
  const evilDir = path.join(tmpDir, 'evil_ffi');
  fs.writeFileSync(evilNssaPath, RODATA_ADVERSARIAL_NSSA);
  const evilRes = runCmd(gpuLowerBin, [
    'build-ffi',
    evilNssaPath,
    '--out-dir',
    evilDir,
    '--lib-name',
    'poly_auth',
  ]);
  assert.equal(evilRes.status, 0, `build-ffi adversarial failed:\n${evilRes.stdout}\n${evilRes.stderr}`);
  const evilJson = JSON.parse(evilRes.stdout);
  const evilSoPath = evilJson.artifacts.shared_lib;
  assert.notEqual(evilJson.certificate.cert_blake3, authCert.cert_blake3);

  // 4a. Pinned verify-elf PASSES authentic .so
  const vPinnedOk = runCmd(gpuLowerBin, [
    'verify-elf',
    authSoPath,
    '--expected-cert',
    authCert.cert_blake3,
    '--expected-exec-hash',
    authCert.exec_sections_blake3,
  ]);
  assert.equal(vPinnedOk.status, 0, `pinned verify-elf failed:\n${vPinnedOk.stdout}`);
  const vPinnedOkJson = JSON.parse(vPinnedOk.stdout);
  assert.equal(vPinnedOkJson.verified, true);
  assert.equal(vPinnedOkJson.code, 'OK');
  assert.equal(vPinnedOkJson.external_commitment_checked, true);
  assert.equal(vPinnedOkJson.trust_model, 'externally_pinned_tamper_evident_integrity_receipt');

  // 4b. Unpinned verify-elf notes unpinned trust model on adversarial .so,
  //     while --expected-cert AND --expected-exec-hash REJECT IT with E_UNEXPECTED_COMMITMENT!
  const vEvilUnpinned = runCmd(gpuLowerBin, ['verify-elf', evilSoPath]);
  assert.equal(vEvilUnpinned.status, 0);
  const vEvilUnpinnedJson = JSON.parse(vEvilUnpinned.stdout);
  assert.equal(vEvilUnpinnedJson.external_commitment_checked, false);

  const vEvilCertPin = runCmd(gpuLowerBin, [
    'verify-elf',
    evilSoPath,
    '--expected-cert',
    authCert.cert_blake3,
  ]);
  assert.notEqual(vEvilCertPin.status, 0, 'verify-elf --expected-cert MUST reject rebuilt .so');
  const vEvilCertPinJson = JSON.parse(vEvilCertPin.stdout);
  assert.equal(vEvilCertPinJson.verified, false);
  assert.equal(vEvilCertPinJson.code, 'E_UNEXPECTED_COMMITMENT');

  const vEvilExecPin = runCmd(gpuLowerBin, [
    'verify-elf',
    evilSoPath,
    '--expected-exec-hash',
    authCert.exec_sections_blake3,
  ]);
  assert.notEqual(vEvilExecPin.status, 0, 'verify-elf --expected-exec-hash MUST reject rebuilt .so');
  const vEvilExecPinJson = JSON.parse(vEvilExecPin.stdout);
  assert.equal(vEvilExecPinJson.verified, false);
  assert.equal(vEvilExecPinJson.code, 'E_UNEXPECTED_COMMITMENT');

  // 4c. 1-byte `.rodata` tamper -> E_EXEC_SECTION_TAMPERED
  const origAuthBytes = fs.readFileSync(authSoPath);
  const rodataInfo = findSectionOffsetAndSize(authSoPath, '.rodata');
  assert.ok(rodataInfo && rodataInfo.size > 0, 'expected non-empty .rodata in libpoly_auth.so');
  const rodataTamperPath = path.join(tmpDir, 'libpoly_auth_rodata_tampered.so');
  const rodataTamperBytes = Buffer.from(origAuthBytes);
  rodataTamperBytes[rodataInfo.offset] ^= 0x01;
  fs.writeFileSync(rodataTamperPath, rodataTamperBytes);

  const vRodataRes = runCmd(gpuLowerBin, [
    'verify-elf',
    rodataTamperPath,
    '--expected-cert',
    authCert.cert_blake3,
  ]);
  assert.notEqual(vRodataRes.status, 0, '1-byte .rodata tamper MUST be rejected');
  const vRodataJson = JSON.parse(vRodataRes.stdout);
  assert.equal(vRodataJson.verified, false);
  assert.equal(vRodataJson.code, 'E_EXEC_SECTION_TAMPERED');
  assert.ok(
    Array.isArray(vRodataJson.mismatched_sections) &&
      vRodataJson.mismatched_sections.includes('.rodata'),
    `expected .rodata in mismatched_sections, got ${JSON.stringify(vRodataJson)}`,
  );

  // 4d. 1-byte `.text` tamper -> E_TEXT_TAMPERED
  const textTamperPath = path.join(tmpDir, 'libpoly_auth_text_tampered.so');
  const textTamperBytes = Buffer.from(origAuthBytes);
  textTamperBytes[vPinnedOkJson.text_section_offset] ^= 0x01;
  fs.writeFileSync(textTamperPath, textTamperBytes);
  const vTextRes = runCmd(gpuLowerBin, ['verify-elf', textTamperPath]);
  assert.notEqual(vTextRes.status, 0);
  const vTextJson = JSON.parse(vTextRes.stdout);
  assert.equal(vTextJson.code, 'E_TEXT_TAMPERED');

  // 4e. 1-byte `.note.noble.cert` tamper -> E_CERT_TAMPERED
  const certTamperPath = path.join(tmpDir, 'libpoly_auth_cert_tampered.so');
  const certTamperBytes = Buffer.from(origAuthBytes);
  const noteSlice = certTamperBytes.subarray(
    vPinnedOkJson.note_section_offset,
    vPinnedOkJson.note_section_offset + vPinnedOkJson.note_size_bytes,
  );
  const pos = noteSlice.indexOf(Buffer.from('poly_auth'));
  assert.ok(pos >= 0);
  certTamperBytes[vPinnedOkJson.note_section_offset + pos] ^= 0x20;
  fs.writeFileSync(certTamperPath, certTamperBytes);
  const vCertRes = runCmd(gpuLowerBin, ['verify-elf', certTamperPath]);
  assert.notEqual(vCertRes.status, 0);
  const vCertJson = JSON.parse(vCertRes.stdout);
  assert.equal(vCertJson.code, 'E_CERT_TAMPERED');

  // 4f. Header-pinned C `noble_dlopen_verified()` accepts authentic .so and blocks adversarial re-signed .so + .rodata tamper!
  const dlCPath = path.join(tmpDir, 'test_pinned_dlopen.c');
  const dlBinPath = path.join(tmpDir, 'test_pinned_dlopen');
  fs.writeFileSync(
    dlCPath,
    `#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdio.h>
#include "poly_auth.h"

typedef double (*poly_fn)(double);

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    void* h = noble_dlopen_verified(argv[1], argv[2], RTLD_NOW);
    if (!h) return 10;
    poly_fn fn = (poly_fn)dlsym(h, "poly_f64");
    if (!fn) return 11;
    double got = fn(2.0);
    double exp = 2.0 + 3.141592653589793;
    if (fabs(got - exp) > 1e-12) return 12;
    dlclose(h);

    /* Adversarially rebuilt/re-signed .so MUST be blocked by header-pinned --expected-cert! */
    if (noble_dlopen_verified(argv[1], argv[3], RTLD_NOW) != NULL) return 20;
    /* 1-byte .rodata tampered .so MUST be blocked! */
    if (noble_dlopen_verified(argv[1], argv[4], RTLD_NOW) != NULL) return 21;
    printf("{\\"auth_ok\\":true,\\"adversarial_resigned_blocked\\":true,\\"rodata_tamper_blocked\\":true}\\n");
    return 0;
}
`,
  );
  const ccRes = runCmd(clangBin, [
    '-O2',
    '-Wall',
    '-Wextra',
    '-Werror',
    '-I',
    authDir,
    dlCPath,
    '-lm',
    '-o',
    dlBinPath,
  ]);
  assert.equal(ccRes.status, 0, `pinned dlopen C compile failed:\n${ccRes.stderr}`);
  const dlRun = runCmd(dlBinPath, [gpuLowerBin, authSoPath, evilSoPath, rodataTamperPath]);
  assert.equal(dlRun.status, 0, `pinned dlopen C test failed (${dlRun.status}):\n${dlRun.stderr}`);
  const dlJson = JSON.parse(dlRun.stdout.trim());

  console.log(
    JSON.stringify(
      {
        status: 'pass',
        suite: 'GPU-HW-42B',
        elapsed_ms: Date.now() - t0,
        defect_1c_rust: {
          ...safeRustResult,
          dyn_peek_requires_unsafe: true,
          dyn_peek_unsafe_result: 33,
          neg_peek_marked_unsafe: true,
        },
        defect_1c_python: pyAuditResult,
        alive2_scope: {
          partial_module: {
            alive2_scope: mixedJson.certificate.alive2_scope,
            alive2_outcome: mixedJson.certificate.alive2_outcome,
            alive2_per_function: mixedJson.certificate.alive2_per_function,
          },
          complete_module: {
            alive2_scope: authCert.alive2_scope,
            alive2_outcome: authCert.alive2_outcome,
            alive2_per_function: authCert.alive2_per_function,
          },
        },
        defect_1b_verify_elf: {
          receipt_kind: authCert.receipt_kind,
          covered_exec_sections: Object.keys(authCert.exec_sections),
          exec_sections_blake3: authCert.exec_sections_blake3,
          cert_blake3: authCert.cert_blake3,
          link_passes: authJson.link_passes,
          pinned_authentic_code: vPinnedOkJson.code,
          adversarial_resigned_cert_pin_code: vEvilCertPinJson.code,
          adversarial_resigned_exec_pin_code: vEvilExecPinJson.code,
          rodata_1byte_tamper_code: vRodataJson.code,
          rodata_mismatched_sections: vRodataJson.mismatched_sections,
          text_1byte_tamper_code: vTextJson.code,
          cert_1byte_tamper_code: vCertJson.code,
          header_pinned_dlopen: dlJson,
        },
      },
      null,
      2,
    ),
  );
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
