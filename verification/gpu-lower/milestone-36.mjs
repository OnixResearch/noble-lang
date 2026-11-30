#!/usr/bin/env bun
/**
 * GPU-HW-36: Tamper-Evident `.note.noble.cert` Cryptographic Attestation Gate (`verify-elf`)
 *            + Verified `dlopen()` Guard + Upgraded Host-Free `ci-gate.mjs`
 *
 * End-to-end verification suite:
 * 1. `build-ffi` two-pass `.text`-committed `.note.noble.cert` on `libnoble_wire.so` and `libnoble_wire.a`
 * 2. Positive `verify-elf` PASS (CLI subcommand + JSON mode + extracted `.o` inside `libnoble_wire.a` + `readelf`/`objcopy` cross-check)
 * 3. Negative control A: 1-byte `.text` tamper (start & mid-section) -> fail-closed `E_TEXT_TAMPERED`
 * 4. Negative control B: 1-byte `.note.noble.cert` tamper (valid-JSON value flip & JSON/header framing flip) -> fail-closed `E_CERT_TAMPERED`
 * 5. Negative control C: missing `.note.noble.cert` (`objcopy --remove-section`) -> fail-closed `E_CERT_MISSING`
 * 6. C runtime `noble_dlopen_verified()` gate from generated `noble_wire.h`:
 *    - loads and executes authentic `libnoble_wire.so` (`wire_frame_step` exact value check)
 *    - refuses (`NULL`) to `dlopen()` `.text`-tampered, `.note.noble.cert`-tampered, and stripped `.so` binaries
 * 7. Full upgraded host-free `verification/gpu-lower/ci-gate.mjs` execution (`<25s`, covering HW-22/28/31/33/36)
 */
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';

const repoRoot = path.resolve(import.meta.dir, '../..');
const targetRoot = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target-hw36';
const gpuLowerBin = process.env.NOBLE_GPU_LOWER_BIN || path.join(targetRoot, 'release', 'noble-gpu-lower');
const llvm21BinDir = process.env.NOBLE_LLVM21_BIN_DIR || '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const clangBin = process.env.NOBLE_CLANG_BIN || '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const rustBinDir = process.env.NOBLE_RUST_BIN_DIR || '/nix/store/1yvh3d6y3fj3xk2dgwczrp1dj5svd92c-rust-default-1.96.0-nightly-2026-03-21/bin';
const readelfBin = process.env.NOBLE_READELF_BIN || '/nix/store/06cd0la3gmknmkfnl3h2l2d462hl757q-binutils-wrapper-2.46/bin/readelf';
const objcopyBin = process.env.NOBLE_OBJCOPY_BIN || '/nix/store/06cd0la3gmknmkfnl3h2l2d462hl757q-binutils-wrapper-2.46/bin/objcopy';
const llvmArBin = path.join(llvm21BinDir, 'llvm-ar');

const WIRE_NSSA = `// Multi-function noble-ssa/0 Wire-Protocol library for GPU-HW-36 cryptographic attestation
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

function runCmd(bin, args, opts = {}) {
  return spawnSync(bin, args, {
    encoding: 'utf8',
    env: opts.env || {
      ...process.env,
      CARGO_TARGET_DIR: targetRoot,
      NOBLE_GPU_LOWER_BIN: gpuLowerBin,
      PATH: `${rustBinDir}:${llvm21BinDir}:${path.dirname(clangBin)}:${path.dirname(readelfBin)}:${process.env.PATH}`,
    },
    input: opts.input,
    cwd: opts.cwd || repoRoot,
    maxBuffer: 32 * 1024 * 1024,
  });
}

function parseElfNote(buf) {
  const namesz = buf.readUInt32LE(0);
  const descsz = buf.readUInt32LE(4);
  const ntype = buf.readUInt32LE(8);
  const nameStart = 12;
  const nameEnd = nameStart + namesz;
  const owner = buf.subarray(nameStart, nameEnd).toString('utf8').replace(/\0+$/, '');
  const descStart = nameStart + ((namesz + 3) & ~3);
  const descStr = buf.subarray(descStart, descStart + descsz).toString('utf8').replace(/\0+$/, '');
  return { owner, ntype, json: JSON.parse(descStr) };
}

const t0 = Date.now();
const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-hw36-cert-gate-'));

try {
  // Ensure binary exists
  assert.ok(
    fs.existsSync(gpuLowerBin),
    `noble-gpu-lower release binary missing at ${gpuLowerBin}; build it first with CARGO_TARGET_DIR=${targetRoot}`,
  );

  // =========================================================================
  // 1. Build tamper-evident `libnoble_wire.so` & `libnoble_wire.a`
  // =========================================================================
  const ffiDir = path.join(tmpDir, 'ffi_out');
  const nssaPath = path.join(tmpDir, 'noble_wire.nssa');
  fs.writeFileSync(nssaPath, WIRE_NSSA);

  const bfRes = runCmd(gpuLowerBin, [
    'build-ffi',
    nssaPath,
    '--out-dir',
    ffiDir,
    '--lib-name',
    'noble_wire',
  ]);
  assert.equal(bfRes.status, 0, `build-ffi failed:\n${bfRes.stdout}\n${bfRes.stderr}`);
  const bfJson = JSON.parse(bfRes.stdout);
  assert.equal(bfJson.status, 'ok');
  assert.equal(bfJson.certificate.schema, 'noble-ffi-cert/v1');
  assert.equal(bfJson.certificate.affine_proven_disjoint, true);
  assert.equal(bfJson.certificate.llvm_audit_passed, true);
  assert.equal(bfJson.certificate.receipt_kind, 'integrity_receipt');
  assert.equal(bfJson.certificate.alive2_scope, 'partial');
  assert.equal(bfJson.certificate.alive2_outcome, 'partial_sound');
  assert.deepEqual(bfJson.certificate.alive2_per_function, {
    wire_frame_step: 'sound',
    wire_frame_validate_batch: 'skipped_loop',
  });
  assert.equal(bfJson.certificate.exec_sections_blake3.length, 64);
  assert.equal(bfJson.certificate.text_blake3.length, 64);
  assert.ok(bfJson.certificate.text_size_bytes > 0);
  assert.equal(bfJson.certificate.cert_blake3.length, 64);

  const soPath = bfJson.artifacts.shared_lib;
  const aPath = bfJson.artifacts.static_lib;

  // Cross-check `.note.noble.cert` via GNU readelf + objcopy
  const reN = runCmd(readelfBin, ['-n', soPath]);
  assert.equal(reN.status, 0, `readelf -n failed: ${reN.stderr}`);
  assert.ok(reN.stdout.includes('NOBLE'));
  const dumpedNote = path.join(tmpDir, 'note.bin');
  assert.equal(runCmd(objcopyBin, ['--dump-section', `.note.noble.cert=${dumpedNote}`, soPath]).status, 0);
  const parsedNote = parseElfNote(fs.readFileSync(dumpedNote));
  assert.equal(parsedNote.owner, 'NOBLE');
  assert.equal(parsedNote.ntype, 0x4e424c31);
  assert.deepEqual(parsedNote.json, bfJson.certificate);

  // =========================================================================
  // 2. Positive `verify-elf` PASS (CLI + JSON mode + archive `.o` member)
  // =========================================================================
  const vCliRes = runCmd(gpuLowerBin, ['verify-elf', soPath]);
  assert.equal(vCliRes.status, 0, `verify-elf CLI failed:\n${vCliRes.stdout}\n${vCliRes.stderr}`);
  const vCli = JSON.parse(vCliRes.stdout);
  assert.equal(vCli.status, 'ok');
  assert.equal(vCli.verified, true);
  assert.equal(vCli.code, 'OK');
  assert.equal(vCli.text_blake3, bfJson.certificate.text_blake3);
  assert.equal(vCli.text_size_bytes, bfJson.certificate.text_size_bytes);
  assert.equal(vCli.cert_blake3, bfJson.certificate.cert_blake3);

  const vJsonRes = runCmd(gpuLowerBin, [], {
    input: JSON.stringify({ mode: 'verify-elf', path: soPath }),
  });
  assert.equal(vJsonRes.status, 0, `verify-elf JSON mode failed:\n${vJsonRes.stdout}\n${vJsonRes.stderr}`);
  const vJsonMode = JSON.parse(vJsonRes.stdout.trim());
  assert.equal(vJsonMode.status, 'ok');
  assert.equal(vJsonMode.verified, true);
  assert.equal(vJsonMode.code, 'OK');
  assert.equal(vJsonMode.text_blake3, bfJson.certificate.text_blake3);

  // Extract certified `.o` member from `libnoble_wire.a` and verify it directly!
  const arExtractDir = path.join(tmpDir, 'ar_extract');
  fs.mkdirSync(arExtractDir, { recursive: true });
  const arX = runCmd(llvmArBin, ['x', aPath], { cwd: arExtractDir });
  assert.equal(arX.status, 0, `llvm-ar x failed: ${arX.stderr}`);
  const extractedObjs = fs.readdirSync(arExtractDir).filter((f) => f.endsWith('.o'));
  assert.ok(extractedObjs.length >= 1, 'expected >= 1 .o member inside libnoble_wire.a');
  const extractedObjPath = path.join(arExtractDir, extractedObjs[0]);
  const vObjRes = runCmd(gpuLowerBin, ['verify-elf', extractedObjPath]);
  assert.equal(vObjRes.status, 0, `verify-elf on archive .o failed:\n${vObjRes.stdout}\n${vObjRes.stderr}`);
  const vObj = JSON.parse(vObjRes.stdout);
  assert.equal(vObj.verified, true);
  assert.equal(vObj.code, 'OK');
  assert.equal(vObj.text_blake3, bfJson.artifacts.obj_text_blake3);

  // =========================================================================
  // 3. Negative control A: 1-byte `.text` tamper (start & mid) -> E_TEXT_TAMPERED
  // =========================================================================
  const origSoBytes = fs.readFileSync(soPath);

  const textTamperStartPath = path.join(tmpDir, 'libnoble_wire_text_tamper_start.so');
  const bufTextStart = Buffer.from(origSoBytes);
  bufTextStart[vCli.text_section_offset] ^= 0x01;
  fs.writeFileSync(textTamperStartPath, bufTextStart);
  const vTextStartRes = runCmd(gpuLowerBin, ['verify-elf', textTamperStartPath]);
  assert.notEqual(vTextStartRes.status, 0, 'expected non-zero exit on 1-byte .text start tamper');
  const vTextStart = JSON.parse(vTextStartRes.stdout);
  assert.equal(vTextStart.verified, false);
  assert.equal(vTextStart.code, 'E_TEXT_TAMPERED');
  assert.equal(vTextStart.expected_text_blake3, bfJson.certificate.text_blake3);
  assert.notEqual(vTextStart.actual_text_blake3, bfJson.certificate.text_blake3);

  const textTamperMidPath = path.join(tmpDir, 'libnoble_wire_text_tamper_mid.so');
  const bufTextMid = Buffer.from(origSoBytes);
  bufTextMid[vCli.text_section_offset + Math.floor(vCli.text_size_bytes / 2)] ^= 0x80;
  fs.writeFileSync(textTamperMidPath, bufTextMid);
  const vTextMidRes = runCmd(gpuLowerBin, ['verify-elf', textTamperMidPath]);
  assert.notEqual(vTextMidRes.status, 0, 'expected non-zero exit on 1-byte .text mid tamper');
  const vTextMid = JSON.parse(vTextMidRes.stdout);
  assert.equal(vTextMid.verified, false);
  assert.equal(vTextMid.code, 'E_TEXT_TAMPERED');

  // =========================================================================
  // 4. Negative control B: 1-byte `.note.noble.cert` tamper -> E_CERT_TAMPERED
  // =========================================================================
  const certTamperValPath = path.join(tmpDir, 'libnoble_wire_cert_tamper_val.so');
  const bufCertVal = Buffer.from(origSoBytes);
  const noteSlice = bufCertVal.subarray(
    vCli.note_section_offset,
    vCli.note_section_offset + vCli.note_size_bytes,
  );
  const libIdx = noteSlice.indexOf(Buffer.from('noble_wire'));
  assert.ok(libIdx >= 0, 'expected noble_wire inside .note.noble.cert');
  bufCertVal[vCli.note_section_offset + libIdx] ^= 0x20; // 'n' -> 'N' (still valid JSON)
  fs.writeFileSync(certTamperValPath, bufCertVal);
  const vCertValRes = runCmd(gpuLowerBin, ['verify-elf', certTamperValPath]);
  assert.notEqual(vCertValRes.status, 0, 'expected non-zero exit on 1-byte cert value tamper');
  const vCertVal = JSON.parse(vCertValRes.stdout);
  assert.equal(vCertVal.verified, false);
  assert.equal(vCertVal.code, 'E_CERT_TAMPERED');
  assert.equal(vCertVal.expected_cert_blake3, bfJson.certificate.cert_blake3);
  assert.notEqual(vCertVal.actual_cert_blake3, bfJson.certificate.cert_blake3);

  const certTamperSyntaxPath = path.join(tmpDir, 'libnoble_wire_cert_tamper_syntax.so');
  const bufCertSyn = Buffer.from(origSoBytes);
  bufCertSyn[vCli.note_section_offset + 20] = 0x21; // corrupt JSON/note byte -> '!'
  fs.writeFileSync(certTamperSyntaxPath, bufCertSyn);
  const vCertSynRes = runCmd(gpuLowerBin, ['verify-elf', certTamperSyntaxPath]);
  assert.notEqual(vCertSynRes.status, 0, 'expected non-zero exit on 1-byte cert syntax tamper');
  const vCertSyn = JSON.parse(vCertSynRes.stdout);
  assert.equal(vCertSyn.verified, false);
  assert.equal(vCertSyn.code, 'E_CERT_TAMPERED');

  // =========================================================================
  // 5. Negative control C: stripped `.note.noble.cert` -> E_CERT_MISSING
  // =========================================================================
  const missingCertPath = path.join(tmpDir, 'libnoble_wire_missing_cert.so');
  const stripRes = runCmd(objcopyBin, ['--remove-section', '.note.noble.cert', soPath, missingCertPath]);
  assert.equal(stripRes.status, 0, `objcopy --remove-section failed: ${stripRes.stderr}`);
  const vMissRes = runCmd(gpuLowerBin, ['verify-elf', missingCertPath]);
  assert.notEqual(vMissRes.status, 0, 'expected non-zero exit on stripped .note.noble.cert');
  const vMiss = JSON.parse(vMissRes.stdout);
  assert.equal(vMiss.verified, false);
  assert.equal(vMiss.code, 'E_CERT_MISSING');

  // =========================================================================
  // 6. C Runtime `noble_dlopen_verified()` Gate from generated `noble_wire.h`
  // =========================================================================
  const dlTestC = path.join(tmpDir, 'test_verified_dlopen.c');
  const dlTestBin = path.join(tmpDir, 'test_verified_dlopen');
  fs.writeFileSync(
    dlTestC,
    `#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include "noble_wire.h"

typedef int64_t (*wire_step_fn)(int64_t);

int main(int argc, char** argv) {
    if (argc != 6) return 2;
    const char* verifier = argv[1];
    const char* valid_so = argv[2];
    const char* text_tampered_so = argv[3];
    const char* cert_tampered_so = argv[4];
    const char* missing_cert_so = argv[5];

    void* h_valid = noble_dlopen_verified(verifier, valid_so, RTLD_NOW);
    if (!h_valid) return 10;
    wire_step_fn fn = (wire_step_fn)dlsym(h_valid, "wire_frame_step");
    if (!fn) return 11;

    uint64_t sample_word = (20034ULL << 48) | (64ULL << 32) | 0x12345678ULL;
    int64_t got = fn((int64_t)sample_word);
    int64_t expected = (int64_t)((sample_word ^ 2654435761ULL) * 1099511628211ULL);
    if (got != expected) return 12;
    dlclose(h_valid);

    /* Tampered & uncertified .so binaries MUST NEVER be dlopen'd! */
    if (noble_dlopen_verified(verifier, text_tampered_so, RTLD_NOW) != NULL) return 20;
    if (noble_dlopen_verified(verifier, cert_tampered_so, RTLD_NOW) != NULL) return 21;
    if (noble_dlopen_verified(verifier, missing_cert_so, RTLD_NOW) != NULL) return 22;

    printf("{\\"valid_loaded\\":true,\\"sample_tag\\":\\"%lld\\",\\"text_tamper_blocked\\":true,\\"cert_tamper_blocked\\":true,\\"missing_cert_blocked\\":true,\\"header_text_blake3\\":\\"%s\\"}\\n",
           (long long)got, NOBLE_WIRE_TEXT_BLAKE3);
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
    ffiDir,
    dlTestC,
    '-o',
    dlTestBin,
  ]);
  assert.equal(ccRes.status, 0, `C verified-dlopen test compile failed:\n${ccRes.stderr}`);
  const dlRun = runCmd(dlTestBin, [
    gpuLowerBin,
    soPath,
    textTamperStartPath,
    certTamperValPath,
    missingCertPath,
  ]);
  assert.equal(dlRun.status, 0, `C verified-dlopen test failed (${dlRun.status}):\n${dlRun.stdout}\n${dlRun.stderr}`);
  const dlJson = JSON.parse(dlRun.stdout.trim());
  assert.equal(dlJson.valid_loaded, true);
  assert.equal(dlJson.text_tamper_blocked, true);
  assert.equal(dlJson.cert_tamper_blocked, true);
  assert.equal(dlJson.missing_cert_blocked, true);
  assert.equal(dlJson.header_text_blake3, bfJson.certificate.text_blake3);

  // =========================================================================
  // 7. Run Upgraded Host-Free `verification/gpu-lower/ci-gate.mjs` (<25s)
  // =========================================================================
  const ciRes = runCmd('bun', [path.join(repoRoot, 'verification/gpu-lower/ci-gate.mjs')]);
  assert.equal(ciRes.status, 0, `ci-gate.mjs failed (${ciRes.status}):\n${ciRes.stdout}\n${ciRes.stderr}`);
  const ciJson = JSON.parse(ciRes.stdout.trim());
  assert.equal(ciJson.status, 'ok');
  assert.equal(ciJson.host_free, true);
  assert.ok(ciJson.elapsed_ms < 25000, `ci-gate.mjs exceeded 25s budget: ${ciJson.elapsed_ms}ms`);
  assert.equal(ciJson.gpu_hw_28_lean_4_35.status, 'pass');
  assert.equal(ciJson.gpu_hw_31_build_ffi.status, 'pass');
  assert.equal(ciJson.gpu_hw_33_build_nssa_dwarf_nolibc.status, 'pass');
  assert.equal(ciJson.gpu_hw_36_verify_elf.status, 'pass');

  console.log(
    JSON.stringify(
      {
        status: 'pass',
        suite: 'GPU-HW-36',
        elapsed_ms: Date.now() - t0,
        attestation: {
          lib_name: bfJson.lib_name,
          link_passes: bfJson.link_passes,
          text_size_bytes: vCli.text_size_bytes,
          text_blake3: vCli.text_blake3,
          cert_blake3: vCli.cert_blake3,
          alpha_blake3: bfJson.certificate.alpha_blake3,
          note_owner: vCli.note_owner,
          note_type_hex: vCli.note_type_hex,
          cli_verify_code: vCli.code,
          json_mode_verify_code: vJsonMode.code,
          static_archive_obj_member: extractedObjs[0],
          static_archive_obj_verify_code: vObj.code,
          static_archive_obj_text_blake3: vObj.text_blake3,
        },
        tamper_controls: {
          text_1byte_start: {
            exit_code: vTextStartRes.status,
            code: vTextStart.code,
            expected_text_blake3: vTextStart.expected_text_blake3,
            actual_text_blake3: vTextStart.actual_text_blake3,
          },
          text_1byte_mid: {
            exit_code: vTextMidRes.status,
            code: vTextMid.code,
          },
          cert_1byte_value: {
            exit_code: vCertValRes.status,
            code: vCertVal.code,
            expected_cert_blake3: vCertVal.expected_cert_blake3,
            actual_cert_blake3: vCertVal.actual_cert_blake3,
          },
          cert_1byte_syntax: {
            exit_code: vCertSynRes.status,
            code: vCertSyn.code,
          },
          missing_cert_stripped: {
            exit_code: vMissRes.status,
            code: vMiss.code,
          },
        },
        verified_dlopen_guard: dlJson,
        upgraded_ci_gate: {
          status: ciJson.status,
          gate: ciJson.gate,
          elapsed_ms: ciJson.elapsed_ms,
          host_free: ciJson.host_free,
          gpu_hw_28: ciJson.gpu_hw_28_lean_4_35.status,
          gpu_hw_31: ciJson.gpu_hw_31_build_ffi.status,
          gpu_hw_33: ciJson.gpu_hw_33_build_nssa_dwarf_nolibc.status,
          gpu_hw_36: ciJson.gpu_hw_36_verify_elf.status,
        },
      },
      null,
      2,
    ),
  );
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
