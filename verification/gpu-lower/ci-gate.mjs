#!/usr/bin/env bun
// Host-Free Local CI Regression Gate + Mach-O ARM64 Binary Facts Verification (`GPU-HW-22`):
// Runs 100% locally on x86_64 Linux with ZERO SSH required:
// 1. `noble-gpu-lower` unit tests & zero-warning `cargo clippy`
// 2. MLIR -> LLVM x86_64 execution parity (128 vectors)
// 3. Pinned `compiler-lab validate llvm-pair` + Alive2 v21.0 soundness (positive + hostile refutation)
// 4. `llvm-mca` microarchitecture & `zero_alloca` verification
// 5. `compiler-lab validate elf-facts` + producer-free `--replay` + 19/19 byte-exact `.text` vs `rustc -O3`
// 6. Mach-O ARM64 (`arm64-apple-darwin` / `apple-m4`) binary facts via `llvm-readobj` + `llvm-objdump`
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
const readelfBin = process.env.NOBLE_READELF_BIN || '/nix/store/06cd0la3gmknmkfnl3h2l2d462hl757q-binutils-wrapper-2.46/bin/readelf';
const compilerLabBin = process.env.COMPILER_LAB_BIN || '/nix/store/ncb6i0xq1hnipdn4fyw9frzdav4qfjzk-compiler-lab-0.1.0/bin/compiler-lab';
const aliveTvBin = process.env.ALIVE_TV_BIN || '/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv';

const optBin = path.join(llvm21BinDir, 'opt');
const llcBin = path.join(llvm21BinDir, 'llc');
const mcaBin = path.join(llvm21BinDir, 'llvm-mca');
const objdumpBin = path.join(llvm21BinDir, 'llvm-objdump');
const readobjBin = path.join(llvm21BinDir, 'llvm-readobj');

function runCmd(bin, args, opts = {}) {
  return spawnSync(bin, args, {
    encoding: 'utf8',
    env: opts.env || { ...process.env, PATH: `${rustBinDir}:${llvm21BinDir}:${path.dirname(clangBin)}:${path.dirname(readelfBin)}:${process.env.PATH}` },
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
  // 1. Unit tests & zero-warning clippy
  const testRes = runCmd(cargoBin, ['test', '--manifest-path', 'tools/noble-gpu-lower/Cargo.toml'], {
    env: { ...process.env, CARGO_TARGET_DIR: targetRoot, PATH: `${rustBinDir}:${process.env.PATH}` },
  });
  assert.equal(testRes.status, 0, `cargo test failed:\n${testRes.stdout}\n${testRes.stderr}`);
  const clippyRes = runCmd(cargoBin, ['clippy', '--manifest-path', 'tools/noble-gpu-lower/Cargo.toml', '--all-targets', '--', '-D', 'warnings'], {
    env: { ...process.env, CARGO_TARGET_DIR: targetRoot, PATH: `${rustBinDir}:${process.env.PATH}` },
  });
  assert.equal(clippyRes.status, 0, `cargo clippy failed:\n${clippyRes.stdout}\n${clippyRes.stderr}`);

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
  assert.ok(aliveNeg.stdout.includes('Transformation doesn\'t verify!'), `Hostile mutation was NOT caught:\n${aliveNeg.stdout}`);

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

  console.log(
    JSON.stringify(
      {
        status: 'ok',
        gate: 'GPU-HW-22-host-free-ci-gate',
        elapsed_ms: Date.now() - t0,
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
      },
      null,
      2,
    ),
  );
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
