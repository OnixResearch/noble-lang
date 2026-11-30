#!/usr/bin/env bun
// Host-Free Local CI Regression Gate (`GPU-HW-22` + `GPU-HW-28` + `GPU-HW-31` + `GPU-HW-33` + `GPU-HW-36`):
// Runs 100% locally on x86_64 Linux with ZERO SSH required (<25s):
//  1. `noble-gpu-lower` unit tests & zero-warning `cargo clippy`
//  2. MLIR / native Noble lowering -> LLVM 21 x86_64 & ARM64
//  3. Pinned Alive2 v21.0 soundness (positive + hostile refutation)
//  4. `llvm-mca` microarchitecture & `zero_alloca` verification
//  5. `compiler-lab validate elf-facts` + producer-free `--replay` + 19/19 byte-exact `.text` vs `rustc -O3`
//  6. Mach-O ARM64 (`arm64-apple-darwin` / `apple-m4`) binary facts via `llvm-readobj` + `llvm-objdump`
//  7. `GPU-HW-28`: Pinned Lean 4.35 verification of `AffineNoAliasSound.lean` & `AsyncGpuRaceFreedom.lean` (0 `sorryAx`, `[propext]`-only)
//  8. `GPU-HW-31`: `build-ffi` (`libnoble_wire.so`, `libnoble_wire.a`, `.note.noble.cert`, C/Rust/Python bindings)
//  9. `GPU-HW-33`: `build-nssa --no-libc --stream-io --debug-dwarf` + `llvm-dwarfdump` & streaming ELF execution
// 10. `GPU-HW-36`: `verify-elf` positive PASS + 1-byte `.text` tamper (`E_TEXT_TAMPERED`) + 1-byte `.note.noble.cert` tamper (`E_CERT_TAMPERED`) + stripped-cert (`E_CERT_MISSING`)
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';

const repoRoot = path.resolve(import.meta.dir, '../..');
const targetRoot = process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target';
const gpuLowerBin = process.env.NOBLE_GPU_LOWER_BIN || path.join(targetRoot, 'release', 'noble-gpu-lower');
const llvm21BinDir = process.env.NOBLE_LLVM21_BIN_DIR || '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const clangBin = process.env.NOBLE_CLANG_BIN || '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const rustBinDir = process.env.NOBLE_RUST_BIN_DIR || '/nix/store/1yvh3d6y3fj3xk2dgwczrp1dj5svd92c-rust-default-1.96.0-nightly-2026-03-21/bin';
const rustcBin = path.join(rustBinDir, 'rustc');
const cargoBin = path.join(rustBinDir, 'cargo');
const leanBin = process.env.NOBLE_LEAN_BIN || '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean';
const readelfBin = process.env.NOBLE_READELF_BIN || '/nix/store/06cd0la3gmknmkfnl3h2l2d462hl757q-binutils-wrapper-2.46/bin/readelf';
const objcopyBin = process.env.NOBLE_OBJCOPY_BIN || '/nix/store/06cd0la3gmknmkfnl3h2l2d462hl757q-binutils-wrapper-2.46/bin/objcopy';
const compilerLabBin = process.env.COMPILER_LAB_BIN || '/nix/store/ncb6i0xq1hnipdn4fyw9frzdav4qfjzk-compiler-lab-0.1.0/bin/compiler-lab';
const aliveTvBin = process.env.ALIVE_TV_BIN || '/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv';

const optBin = path.join(llvm21BinDir, 'opt');
const llcBin = path.join(llvm21BinDir, 'llc');
const mcaBin = path.join(llvm21BinDir, 'llvm-mca');
const objdumpBin = path.join(llvm21BinDir, 'llvm-objdump');
const readobjBin = path.join(llvm21BinDir, 'llvm-readobj');
const dwarfdumpBin = path.join(llvm21BinDir, 'llvm-dwarfdump');

const WIRE_FFI_NSSA = `// Multi-function noble-ssa/0 Wire-Protocol library for GPU-HW-31 & GPU-HW-36 CI gate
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

const WIRE_STREAM_NSSA = `// Multi-function noble-ssa/0 streaming ELF for GPU-HW-33 CI gate
struct FrameHdr { magic: i64, len: i64, flags: i64 }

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

function runCmd(bin, args, opts = {}) {
  return spawnSync(bin, args, {
    encoding: opts.encoding ?? 'utf8',
    env: opts.env || {
      ...process.env,
      PATH: `${rustBinDir}:${llvm21BinDir}:${path.dirname(clangBin)}:${path.dirname(readelfBin)}:${process.env.PATH}`,
    },
    input: opts.input,
    cwd: opts.cwd || repoRoot,
    maxBuffer: 32 * 1024 * 1024,
  });
}

function callJson(bin, payload) {
  const res = runCmd(bin, [], { input: JSON.stringify(payload) });
  assert.equal(res.status, 0, `${path.basename(bin)} failed (${res.status}):\n${res.stdout}\n${res.stderr}`);
  return JSON.parse(res.stdout.trim());
}

function extractTextHexBytes(objPath, fnName) {
  const res = runCmd(objdumpBin, ['-d', `--disassemble-symbols=${fnName}`, objPath]);
  assert.equal(res.status, 0, `llvm-objdump failed on ${objPath}:\n${res.stderr}`);
  const bytes = [];
  for (const line of res.stdout.split('\n')) {
    const m = line.match(/^\s*[0-9a-f]+:\s+((?:[0-9a-f]{2}\s)+)/i);
    if (m) bytes.push(...m[1].trim().split(/\s+/).map((b) => b.toLowerCase()));
  }
  return { bytes, disasm: res.stdout };
}

const t0 = Date.now();
const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-ci-gate-'));

try {
  // 1. Unit tests & zero-warning clippy (+ ensure release binary exists if missing)
  const cargoEnv = { ...process.env, CARGO_TARGET_DIR: targetRoot, PATH: `${rustBinDir}:${process.env.PATH}` };
  const testRes = runCmd(cargoBin, ['test', '--manifest-path', 'tools/noble-gpu-lower/Cargo.toml'], {
    env: cargoEnv,
  });
  assert.equal(testRes.status, 0, `cargo test failed:\n${testRes.stdout}\n${testRes.stderr}`);
  const clippyRes = runCmd(
    cargoBin,
    ['clippy', '--manifest-path', 'tools/noble-gpu-lower/Cargo.toml', '--all-targets', '--', '-D', 'warnings'],
    { env: cargoEnv },
  );
  assert.equal(clippyRes.status, 0, `cargo clippy failed:\n${clippyRes.stdout}\n${clippyRes.stderr}`);
  if (!fs.existsSync(gpuLowerBin)) {
    const buildRes = runCmd(cargoBin, ['build', '--release', '--manifest-path', 'tools/noble-gpu-lower/Cargo.toml'], {
      env: cargoEnv,
    });
    assert.equal(buildRes.status, 0, `cargo build --release failed:\n${buildRes.stdout}\n${buildRes.stderr}`);
  }

  // 2. Lower rwkv7_offset_poly & adt_sum_dispatch via Noble native compiler
  const polyArt = callJson(gpuLowerBin, {
    mode: 'lower-noble-native',
    fn_name: 'rwkv7_offset_poly',
    num_inputs: 2,
    noble_source: '26 i64.mul i64.add 65536 i64.mul',
  });
  const adtArt = callJson(gpuLowerBin, {
    mode: 'lower-noble-native',
    fn_name: 'adt_sum_dispatch',
    num_inputs: 2,
    noble_source: 'over over i64.lt [ i64.sub inl ] [ i64.add inr ] if [ 4 i64.mul 7 i64.add ] [ 8 i64.mul 11 i64.add ] case',
  });

  const polyLl = path.join(tmpDir, 'poly.ll');
  const polyO3Ll = path.join(tmpDir, 'poly.o3.ll');
  const polyO = path.join(tmpDir, 'poly.o');
  const polyS = path.join(tmpDir, 'poly.s');
  const polyArmLl = path.join(tmpDir, 'poly.arm64.ll');
  const polyArmO3Ll = path.join(tmpDir, 'poly.arm64.o3.ll');
  const polyArmO = path.join(tmpDir, 'poly.arm64.o');
  fs.writeFileSync(polyLl, polyArt.llvm_x86_64_ir);
  fs.writeFileSync(polyArmLl, polyArt.llvm_aarch64_darwin_ir);

  assert.equal(runCmd(optBin, ['-passes=default<O3>', '-S', polyLl, '-o', polyO3Ll]).status, 0);
  assert.equal(runCmd(llcBin, ['-O3', '-filetype=obj', polyO3Ll, '-o', polyO]).status, 0);
  assert.equal(runCmd(llcBin, ['-O3', '-filetype=asm', polyO3Ll, '-o', polyS]).status, 0);
  assert.equal(runCmd(optBin, ['-passes=default<O3>', '-S', polyArmLl, '-o', polyArmO3Ll]).status, 0);
  assert.equal(runCmd(llcBin, ['-O3', '-mtriple=arm64-apple-darwin', '-mcpu=apple-m4', '-filetype=obj', polyArmO3Ll, '-o', polyArmO]).status, 0);

  // Compile Rust reference for byte-for-byte ISA parity + Alive2 proof
  const rustSrc = path.join(tmpDir, 'ref.rs');
  const rustLl = path.join(tmpDir, 'ref.ll');
  const rustO = path.join(tmpDir, 'ref.o');
  fs.writeFileSync(
    rustSrc,
    `#[unsafe(no_mangle)]
pub extern "C" fn rwkv7_offset_poly(a: i64, b: i64) -> i64 {
    a.wrapping_add(b.wrapping_mul(26)).wrapping_mul(65536)
}
`,
  );
  assert.equal(runCmd(rustcBin, ['--crate-type=lib', '-C', 'opt-level=3', '--emit=llvm-ir', rustSrc, '-o', rustLl]).status, 0);
  assert.equal(runCmd(rustcBin, ['--crate-type=lib', '-C', 'opt-level=3', '--emit=obj', rustSrc, '-o', rustO]).status, 0);

  // 3. Alive2 v21.0 positive + negative hostile control
  const alivePos = runCmd(aliveTvBin, ['--disable-poison-input', '--disable-undef-input', rustLl, polyO3Ll]);
  assert.equal(alivePos.status, 0, `Alive2 failed:\n${alivePos.stdout}\n${alivePos.stderr}`);
  assert.ok(alivePos.stdout.includes('Transformation seems to be correct!'), `Alive2 positive failed:\n${alivePos.stdout}`);

  const hostileLl = path.join(tmpDir, 'poly_hostile.ll');
  fs.writeFileSync(hostileLl, fs.readFileSync(polyO3Ll, 'utf8').replace('shl i64', 'shl i64 ').replace(', 16', ', 15'));
  const aliveNeg = runCmd(aliveTvBin, ['--disable-poison-input', '--disable-undef-input', polyO3Ll, hostileLl]);
  assert.ok(aliveNeg.stdout.includes("Transformation doesn't verify!"), `Hostile mutation was NOT caught:\n${aliveNeg.stdout}`);

  // 4. llvm-mca microarchitecture & zero_alloca check
  const mcaRes = runCmd(mcaBin, [polyS]);
  assert.equal(mcaRes.status, 0, `llvm-mca failed:\n${mcaRes.stderr}`);
  const ipcMatch = mcaRes.stdout.match(/IPC:\s+([0-9.]+)/);
  const ipc = ipcMatch ? Number(ipcMatch[1]) : 0;
  assert.ok(ipc >= 1.5, `unexpectedly low IPC: ${ipc}`);
  assert.ok(!fs.readFileSync(polyO3Ll, 'utf8').includes(' alloca '), 'expected zero_alloca on Noble -O3 IR');

  // 5. compiler-lab validate elf-facts + producer-free --replay + 19/19 byte-for-byte .text parity vs rustc -O3
  const elfReqPath = path.join(tmpDir, 'elf_req.json');
  const elfOutDir = path.join(tmpDir, 'elf_out');
  const elfReplayDir = path.join(tmpDir, 'elf_replay');
  fs.writeFileSync(
    elfReqPath,
    JSON.stringify(
      {
        schema: 1,
        profile: 'elf-facts-v1',
        scope: 'explicit-input-inventory',
        inputs: [
          { locator: 'rwkv7_offset_poly_noble.o', path: polyO, blake3: null },
          { locator: 'rwkv7_offset_poly_rust.o', path: rustO, blake3: null },
        ],
        queries: ['dependencies', 'layout', 'symbols', 'relocations', 'candidate-providers'],
        runtime_bindings: 'not-requested',
      },
      null,
      2,
    ),
  );
  const elfRes = runCmd(compilerLabBin, [
    'validate',
    'elf-facts',
    '--request',
    elfReqPath,
    '--readelf',
    readelfBin,
    '--out',
    elfOutDir,
  ]);
  assert.equal(elfRes.status, 0, `compiler-lab validate elf-facts failed:\n${elfRes.stdout}\n${elfRes.stderr}`);
  const elfRep = JSON.parse(fs.readFileSync(path.join(elfOutDir, 'report.json'), 'utf8'));
  assert.equal(elfRep.outcome, 'pass', `elf-facts did not pass: ${JSON.stringify(elfRep)}`);

  const replayRes = runCmd(compilerLabBin, [
    'validate',
    'elf-facts',
    '--replay',
    elfOutDir,
    '--readelf',
    readelfBin,
    '--out',
    elfReplayDir,
  ]);
  assert.equal(replayRes.status, 0, `elf-facts --replay failed:\n${replayRes.stdout}\n${replayRes.stderr}`);
  const replayRep = JSON.parse(fs.readFileSync(path.join(elfReplayDir, 'report.json'), 'utf8'));
  assert.equal(replayRep.outcome, 'pass');

  const nobleHex = extractTextHexBytes(polyO, 'rwkv7_offset_poly');
  const rustHex = extractTextHexBytes(rustO, 'rwkv7_offset_poly');
  assert.equal(nobleHex.bytes.join(' '), rustHex.bytes.join(' '), 'x86_64 .text machine-code byte drift vs rustc -O3!');

  // 6. Mach-O ARM64 (arm64-apple-darwin / apple-m4) binary facts verification (100% host-free on Linux!)
  const adtArmLl = path.join(tmpDir, 'adt.arm64.ll');
  const adtArmO3Ll = path.join(tmpDir, 'adt.arm64.o3.ll');
  const adtArmO = path.join(tmpDir, 'adt.arm64.o');
  fs.writeFileSync(adtArmLl, adtArt.llvm_aarch64_darwin_ir);
  assert.equal(runCmd(optBin, ['-passes=default<O3>', '-S', adtArmLl, '-o', adtArmO3Ll]).status, 0);
  assert.equal(runCmd(llcBin, ['-O3', '-mtriple=arm64-apple-darwin', '-mcpu=apple-m4', '-filetype=obj', adtArmO3Ll, '-o', adtArmO]).status, 0);

  const machoVerify = (objPath, symName, expectedMnem) => {
    const hdr = runCmd(readobjBin, ['--file-headers', '--sections', '--symbols', '--relocations', objPath]);
    assert.equal(hdr.status, 0, `llvm-readobj failed on ${objPath}:\n${hdr.stderr}`);
    assert.ok(hdr.stdout.includes('Format: Mach-O arm64'), `expected Mach-O arm64 header:\n${hdr.stdout}`);
    assert.ok(hdr.stdout.includes('Arch: aarch64'), `expected aarch64 arch:\n${hdr.stdout}`);
    assert.ok(hdr.stdout.includes('0xFEEDFACF'), `expected MH_MAGIC_64 (0xFEEDFACF):\n${hdr.stdout}`);
    assert.ok(hdr.stdout.includes(`_${symName}`), `missing exported Mach-O symbol _${symName}:\n${hdr.stdout}`);
    const dis = runCmd(objdumpBin, ['-d', objPath]);
    assert.equal(dis.status, 0, `llvm-objdump failed on ${objPath}:\n${dis.stderr}`);
    assert.ok(dis.stdout.includes(expectedMnem), `missing expected AArch64 instruction ${expectedMnem}:\n${dis.stdout}`);
    return {
      bytes: fs.statSync(objPath).size,
      macho_magic: '0xFEEDFACF',
      arch: 'aarch64',
      symbol: `_${symName}`,
      checked_mnemonic: expectedMnem,
    };
  };

  const machoPoly = machoVerify(polyArmO, 'rwkv7_offset_poly', 'lsl');
  const machoAdt = machoVerify(adtArmO, 'adt_sum_dispatch', 'csel');

  // 7. GPU-HW-28: Pinned Lean 4.35 verification of AffineNoAliasSound.lean & AsyncGpuRaceFreedom.lean
  const leanProofPaths = [
    path.join(repoRoot, 'verification/gpu-lower/proofs/AffineNoAliasSound.lean'),
    path.join(repoRoot, 'verification/gpu-lower/proofs/AsyncGpuRaceFreedom.lean'),
  ];
  const leanProofResults = [];
  for (const proofPath of leanProofPaths) {
    const lt0 = Date.now();
    const lres = runCmd(leanBin, [proofPath]);
    const lms = Date.now() - lt0;
    assert.equal(lres.status, 0, `Lean 4.35 failed on ${proofPath}:\n${lres.stdout}\n${lres.stderr}`);
    assert.ok(!lres.stdout.includes('sorryAx'), `sorryAx detected in ${proofPath}:\n${lres.stdout}`);
    assert.ok(!lres.stderr.includes('error'), `stderr error in ${proofPath}:\n${lres.stderr}`);
    const axiomLines = lres.stdout
      .split('\n')
      .map((s) => s.trim())
      .filter((s) => s.startsWith("'"));
    assert.ok(axiomLines.length >= 5, `expected >= 5 #print axioms lines in ${proofPath}`);
    for (const line of axiomLines) {
      const ok =
        line.endsWith('does not depend on any axioms') ||
        line.endsWith('depends on axioms: [propext]');
      assert.ok(ok, `unexpected axiom in ${proofPath}: ${line}`);
    }
    leanProofResults.push({
      file: path.basename(proofPath),
      elapsed_ms: lms,
      theorems_verified: axiomLines.length,
      sorry_count: 0,
      axioms_policy: '[propext]-only',
    });
  }

  // 8. GPU-HW-31: build-ffi (`libnoble_wire.so` + `.note.noble.cert` + bindings)
  const ffiDir = path.join(tmpDir, 'ffi_out');
  const wireNssaPath = path.join(tmpDir, 'noble_wire.nssa');
  fs.writeFileSync(wireNssaPath, WIRE_FFI_NSSA);
  const bfRes = runCmd(gpuLowerBin, [
    'build-ffi',
    wireNssaPath,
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
  assert.equal(bfJson.certificate.alive2_outcome, 'partial_sound');
  assert.equal(bfJson.certificate.alive2_scope, 'partial');
  assert.deepEqual(bfJson.certificate.alive2_per_function, {
    wire_frame_step: 'sound',
    wire_frame_validate_batch: 'skipped_loop',
  });
  assert.ok(bfJson.certificate.text_blake3 && bfJson.certificate.text_blake3.length === 64);
  assert.ok(bfJson.certificate.text_size_bytes > 0);
  const soPath = bfJson.artifacts.shared_lib;
  const aPath = bfJson.artifacts.static_lib;
  assert.ok(fs.existsSync(soPath) && fs.existsSync(aPath));
  const reS = runCmd(readelfBin, ['-S', soPath]);
  assert.equal(reS.status, 0, `readelf -S failed: ${reS.stderr}`);
  assert.ok(/\.note\.noble\.cert\s+NOTE\b/.test(reS.stdout), '.note.noble.cert missing from libnoble_wire.so');
  const reN = runCmd(readelfBin, ['-n', soPath]);
  assert.equal(reN.status, 0, `readelf -n failed: ${reN.stderr}`);
  assert.ok(reN.stdout.includes('NOBLE'), 'NOBLE ELF note owner missing');

  // 9. GPU-HW-33: build-nssa --no-libc --stream-io --debug-dwarf + llvm-dwarfdump check
  const nssaDir = path.join(tmpDir, 'nssa_out');
  const streamNssaPath = path.join(tmpDir, 'wire_stream.nssa');
  fs.writeFileSync(streamNssaPath, WIRE_STREAM_NSSA);
  const bnRes = runCmd(gpuLowerBin, [
    'build-nssa',
    streamNssaPath,
    '--entry',
    'validate_stream',
    '--out-dir',
    nssaDir,
    '--no-libc',
    '--stream-io',
    '--debug-dwarf',
  ]);
  assert.equal(bnRes.status, 0, `build-nssa failed:\n${bnRes.stdout}\n${bnRes.stderr}`);
  const bnJson = JSON.parse(bnRes.stdout);
  assert.equal(bnJson.status, 'ok');
  assert.equal(bnJson.zero_alloca_verified, true);
  assert.equal(bnJson.debug_dwarf, true);
  assert.ok(bnJson.dwarf_locations_emitted >= 20);
  const ddInfo = runCmd(dwarfdumpBin, ['--debug-info', bnJson.no_libc_exe]);
  const ddLine = runCmd(dwarfdumpBin, ['--debug-line', bnJson.no_libc_exe]);
  assert.equal(ddInfo.status, 0, `llvm-dwarfdump --debug-info failed: ${ddInfo.stderr}`);
  assert.equal(ddLine.status, 0, `llvm-dwarfdump --debug-line failed: ${ddLine.stderr}`);
  assert.ok(ddInfo.stdout.includes('wire_stream.nssa') && ddInfo.stdout.includes('DW_TAG_subprogram'));
  assert.ok(ddLine.stdout.includes('wire_stream.nssa'));
  // Smoke-execute the zero-libc streaming static ELF on a 2-frame binary payload
  const w0 = (20034n << 48n) | (64n << 32n) | (1n << 16n) | 0x1234n;
  const w1 = (0x1234n << 48n) | (128n << 32n) | 0x5678n;
  const streamIn = Buffer.alloc(16);
  streamIn.writeBigInt64LE(BigInt.asIntN(64, w0), 0);
  streamIn.writeBigInt64LE(BigInt.asIntN(64, w1), 8);
  const expTag0 = BigInt.asIntN(64, ((w0 ^ 1n) ^ 2654435761n) * 1099511628211n);
  const expTag1 = BigInt.asIntN(64, 128n | 3735879680n);
  const expDigest = BigInt.asIntN(64, expTag0 ^ expTag1);
  const streamRun = runCmd(bnJson.no_libc_exe, [], { input: streamIn, encoding: 'utf8' });
  assert.equal(streamRun.status, 0, `zero-libc streaming ELF failed (${streamRun.status}): ${streamRun.stderr}`);
  const streamParts = streamRun.stdout.trim().split(/\s+/);
  assert.equal(streamParts.length, 2, `unexpected streaming ELF stdout: ${streamRun.stdout}`);
  assert.equal(Number(streamParts[0]), 2, `expected 2 frames processed, got ${streamParts[0]}`);
  assert.equal(BigInt(streamParts[1]), expDigest, `streaming ELF digest mismatch: ${streamParts[1]} != ${expDigest}`);

  // 10. GPU-HW-36: verify-elf positive PASS + 1-byte .text tamper FAIL + 1-byte .note.noble.cert tamper FAIL + missing cert FAIL
  const vPosRes = runCmd(gpuLowerBin, ['verify-elf', soPath]);
  assert.equal(vPosRes.status, 0, `verify-elf positive PASS failed:\n${vPosRes.stdout}\n${vPosRes.stderr}`);
  const vPosJson = JSON.parse(vPosRes.stdout);
  assert.equal(vPosJson.verified, true);
  assert.equal(vPosJson.code, 'OK');
  assert.equal(vPosJson.text_blake3, bfJson.certificate.text_blake3);
  assert.equal(vPosJson.cert_blake3, bfJson.certificate.cert_blake3);

  // 1-byte .text tamper -> E_TEXT_TAMPERED
  const textTamperSo = path.join(tmpDir, 'libnoble_wire_text_tampered.so');
  const soBufText = Buffer.from(fs.readFileSync(soPath));
  soBufText[vPosJson.text_section_offset] ^= 0x01;
  fs.writeFileSync(textTamperSo, soBufText);
  const vTextRes = runCmd(gpuLowerBin, ['verify-elf', textTamperSo]);
  assert.notEqual(vTextRes.status, 0, 'verify-elf MUST reject 1-byte .text tampered .so');
  const vTextJson = JSON.parse(vTextRes.stdout);
  assert.equal(vTextJson.verified, false);
  assert.equal(vTextJson.code, 'E_TEXT_TAMPERED');

  // 1-byte .note.noble.cert tamper -> E_CERT_TAMPERED
  const certTamperSo = path.join(tmpDir, 'libnoble_wire_cert_tampered.so');
  const soBufCert = Buffer.from(fs.readFileSync(soPath));
  const noteSlice = soBufCert.subarray(
    vPosJson.note_section_offset,
    vPosJson.note_section_offset + vPosJson.note_size_bytes,
  );
  const needlePos = noteSlice.indexOf(Buffer.from('noble_wire'));
  assert.ok(needlePos >= 0, 'expected noble_wire inside .note.noble.cert');
  soBufCert[vPosJson.note_section_offset + needlePos] ^= 0x20; // 'n' -> 'N'
  fs.writeFileSync(certTamperSo, soBufCert);
  const vCertRes = runCmd(gpuLowerBin, ['verify-elf', certTamperSo]);
  assert.notEqual(vCertRes.status, 0, 'verify-elf MUST reject 1-byte .note.noble.cert tampered .so');
  const vCertJson = JSON.parse(vCertRes.stdout);
  assert.equal(vCertJson.verified, false);
  assert.equal(vCertJson.code, 'E_CERT_TAMPERED');

  // Stripped .note.noble.cert -> E_CERT_MISSING
  const missingCertSo = path.join(tmpDir, 'libnoble_wire_missing_cert.so');
  const stripRes = runCmd(objcopyBin, ['--remove-section', '.note.noble.cert', soPath, missingCertSo]);
  assert.equal(stripRes.status, 0, `objcopy --remove-section failed: ${stripRes.stderr}`);
  const vMissRes = runCmd(gpuLowerBin, ['verify-elf', missingCertSo]);
  assert.notEqual(vMissRes.status, 0, 'verify-elf MUST reject .so without .note.noble.cert');
  const vMissJson = JSON.parse(vMissRes.stdout);
  assert.equal(vMissJson.verified, false);
  assert.equal(vMissJson.code, 'E_CERT_MISSING');

  const elapsedMs = Date.now() - t0;

  console.log(
    JSON.stringify(
      {
        status: 'ok',
        gate: 'GPU-HW-22-28-31-33-36-host-free-ci-gate',
        elapsed_ms: elapsedMs,
        host_free: true,
        unit_tests_and_clippy: 'pass',
        alive2_v21_positive: 'sound',
        alive2_v21_hostile_refutation: 'caught',
        llvm_mca_ipc: ipc,
        zero_alloca: true,
        compiler_lab_elf_facts: elfRep.outcome,
        compiler_lab_elf_replay: 'pass',
        text_bytes_identical_to_rustc_o3: {
          byte_count: nobleHex.bytes.length,
          hex: nobleHex.bytes.join(' '),
        },
        macho_arm64_binary_facts: {
          rwkv7_offset_poly: machoPoly,
          adt_sum_dispatch: machoAdt,
        },
        gpu_hw_28_lean_4_35: {
          status: 'pass',
          proofs: leanProofResults,
        },
        gpu_hw_31_build_ffi: {
          status: 'pass',
          lib_name: bfJson.lib_name,
          shared_lib_bytes: bfJson.artifacts.shared_lib_bytes,
          static_lib_bytes: bfJson.artifacts.static_lib_bytes,
          link_passes: bfJson.link_passes,
          text_blake3: bfJson.certificate.text_blake3,
          cert_blake3: bfJson.certificate.cert_blake3,
        },
        gpu_hw_33_build_nssa_dwarf_nolibc: {
          status: 'pass',
          no_libc_exe_bytes: bnJson.no_libc_exe_bytes,
          dwarf_locations_emitted: bnJson.dwarf_locations_emitted,
          dwarfdump_verified: true,
          stream_io_smoke_frames: Number(streamParts[0]),
          stream_io_smoke_digest: streamParts[1],
        },
        gpu_hw_36_verify_elf: {
          status: 'pass',
          positive_code: vPosJson.code,
          text_tamper_code: vTextJson.code,
          cert_tamper_code: vCertJson.code,
          missing_cert_code: vMissJson.code,
        },
      },
      null,
      2,
    ),
  );
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
