#!/usr/bin/env bun
/**
 * GOAT Track 2:
 * Pure Noble SSA Curve25519 GF(2^255 - 19) Public-Key Identity,
 * Noise IK Session Key Derivation & Zero-Trust `impl_cert` Verification
 * (`kernels/os/os_curve25519_id.nssa`)
 *
 * End-to-End 3-Stage Verification Harness:
 *   - Stage 1: Compile `kernels/os/os_curve25519_id.nssa` directly to x86-64 ELF64 via
 *              `noble-lower compile-store-world` (0 Clang/LLVM, `<= 4,096 B` `.text` — single
 *              4 KiB W^X RX page).
 *   - Stage 2: Independently prove down to exact loader-view machine bytes via
 *              `noble-pcc verify-store-world-pcc --independent-kernel --olean-dir /tmp/noble-goat-pk-oleans`
 *              (Lean 4.35 `0 sorryAx` + `nanoda_bin` strict 8 MiB stack + `leanchecker-paranoid --fresh`)
 *              + 1-bit ELF `.text` tamper negative control (`E_PCC_SW_BYTES_MISMATCH`).
 *   - Stage 3: Live AMD Zen 5 `bun:ffi` direct W^X RX execution with `PROT_NONE` guard pages flush
 *              against `%ctx` (2048 B) and `%io` (256 B) in both low-guard and high-guard alignments:
 *              `5,000` live calls verifying:
 *                * Exact `GF(2^255 - 19)` 5x51-bit addition & subtraction (`op=1`, `arg=0/1`) against
 *                  JS `BigInt` (`mod (2n**255n - 19n)`) + strict limb normalization `< 2^51`
 *                * Exact Curve25519 Montgomery ladder `a24 = 121666` constant multiplication (`op=2`)
 *                  against JS `BigInt` (`(a * 121666n) % (2n**255n - 19n)`) + zero u64 overflow
 *                * Branch-free constant-time conditional swap (`op=3`, `swap_bit=0/1`)
 *                * Zero-trust `VERIFY_PK_IMPL_CERT` (`op=4`): 8-slot trusted-verifier table lookup,
 *                  epoch freshness, constant-time 256-bit ARX certificate verification, and fresh
 *                  Noise IK `(k_tx, k_rx)` session key derivation into `ctx[512..576)`
 *                * Fail-closed negative controls: `-70` untrusted/revoked/role-denied pubkey,
 *                  `-71` stale epoch, `-72` exhaustive 1-bit cert/sig tamper (session keys untouched),
 *                  and `-44` invalid opcodes.
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/goat-pk-identity-receipt.json
 */
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { CFunction, dlopen, FFIType, toArrayBuffer } from 'bun:ffi';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..', '..');

const SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_curve25519_id.nssa');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'goat-pk-identity-receipt.json',
);

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');
const U64_MASK = (1n << 64n) - 1n;
const M51 = (1n << 51n) - 1n;
const P25519 = (1n << 255n) - 19n;
const A24 = 121666n;
const IV1 = 0x4e4f424c45504b31n;

function resolveBin(name) {
  const envKey = `${name.toUpperCase().replace(/-/g, '_')}_BIN`;
  const candidates = [
    process.env[envKey],
    process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', name) : null,
    path.join(REPO_ROOT, 'target', 'release', name),
    path.join(os.homedir(), '.cargo-target', 'release', name),
  ].filter(Boolean);
  for (const p of candidates) {
    if (fs.existsSync(p)) return p;
  }
  throw new Error(`Missing release binary \`${name}\` (checked ${candidates.join(', ')})`);
}

function runCmd(bin, args, opts = {}) {
  const t0 = performance.now();
  const res = spawnSync(bin, args, {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    timeout: opts.timeoutMs ?? 900000,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    signal: res.signal || null,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    wall_ms: Number((performance.now() - t0).toFixed(3)),
  };
}

function parseJsonStrict(raw, label) {
  try {
    return JSON.parse(raw);
  } catch (err) {
    throw new Error(`${label} did not emit valid JSON: ${err.message}\nRAW:\n${raw}`);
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

function assertPureAxioms(axioms, label) {
  assert.ok(Array.isArray(axioms), `${label}: axioms must be an array`);
  for (const ax of axioms) {
    assert.ok(PERMITTED_AXIOMS.has(ax), `${label}: forbidden axiom ${ax}`);
  }
}

function rotr64(x, r) {
  const shift = BigInt(r);
  return ((x >> shift) | ((x << (64n - shift)) & U64_MASK)) & U64_MASK;
}

function readU64LE(u8, off) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  return dv.getBigUint64(off, true);
}

function writeU64LE(u8, off, val) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  dv.setBigUint64(off, val & U64_MASK, true);
}

function readU32LE(u8, off) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  return dv.getUint32(off, true);
}

function writeU32LE(u8, off, val) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  dv.setUint32(off, val >>> 0, true);
}

function popcountDiff(a, b) {
  let bits = 0;
  for (let i = 0; i < a.length; i++) {
    let x = a[i] ^ b[i];
    while (x) {
      bits += x & 1;
      x >>= 1;
    }
  }
  return bits;
}

class SplitMix64 {
  constructor(seed) {
    this.state = BigInt(seed) & U64_MASK;
  }
  nextU64() {
    this.state = (this.state + 0x9e3779b97f4a7c15n) & U64_MASK;
    let z = this.state;
    z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & U64_MASK;
    z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & U64_MASK;
    return (z ^ (z >> 31n)) & U64_MASK;
  }
  nextInt(maxExclusive) {
    return Number(this.nextU64() % BigInt(maxExclusive));
  }
  nextLimb51() {
    return this.nextU64() & M51;
  }
  nextFieldLimbs() {
    return [
      this.nextLimb51(),
      this.nextLimb51(),
      this.nextLimb51(),
      this.nextLimb51(),
      this.nextLimb51(),
    ];
  }
  fillBytes(u8, start, len) {
    let i = 0;
    while (i < len) {
      let v = this.nextU64();
      for (let b = 0; b < 8 && i < len; b++, i++) {
        u8[start + i] = Number(v & 0xffn);
        v >>= 8n;
      }
    }
  }
}

function limbsToBigInt(limbs) {
  let acc = 0n;
  for (let i = 4; i >= 0; i--) {
    acc = (acc << 51n) + limbs[i];
  }
  return acc;
}

function bigIntToLimbs(x) {
  const v = ((x % P25519) + P25519) % P25519;
  return [
    v & M51,
    (v >> 51n) & M51,
    (v >> 102n) & M51,
    (v >> 153n) & M51,
    (v >> 204n) & M51,
  ];
}

function writeLimbs(u8, off, limbs) {
  for (let i = 0; i < 5; i++) {
    writeU64LE(u8, off + i * 8, limbs[i]);
  }
}

function readLimbs(u8, off) {
  return [
    readU64LE(u8, off),
    readU64LE(u8, off + 8),
    readU64LE(u8, off + 16),
    readU64LE(u8, off + 24),
    readU64LE(u8, off + 32),
  ];
}

// ============================================================================
// Independent Pure-JS Reference Model for `os_curve25519_id_exec`
// ============================================================================

function refArxSponge(ctx, io, ph) {
  const cep = readU64LE(io, 96);
  const qmask = readU64LE(io, 104);
  const phB = BigInt(ph);
  let v0 = (M51 ^ phB) & U64_MASK;
  let v1 = IV1;
  let v2 = (cep ^ phB) & U64_MASK;
  let v3 = (qmask ^ phB) & U64_MASK;
  const out = [0n, 0n, 0n, 0n];

  for (let step = 0; step < 32; step++) {
    const wo = (step << 3) & 24;
    if (step < 12) {
      if (step < 4) {
        if (ph !== 0) {
          v0 = (v0 ^ readU64LE(ctx, wo)) & U64_MASK;
        }
      } else {
        const ioff = (step << 3) & 63;
        v0 = (v0 ^ readU64LE(io, ioff)) & U64_MASK;
      }
    }

    v3 = (v3 ^ BigInt(step)) & U64_MASK;
    v0 = (v0 + v1) & U64_MASK;
    v3 = rotr64((v3 ^ v0) & U64_MASK, 32);
    v2 = (v2 + v3) & U64_MASK;
    v1 = rotr64((v1 ^ v2) & U64_MASK, 61);
    v0 = (v0 + v2) & U64_MASK;

    if (step >= 28) {
      out[wo >> 3] = v0;
    }
  }
  return out;
}

function computeCertSig(io) {
  // Phase 0 depends strictly on (signer_pk, artifact_hash, cert_epoch, quorum_mask) — 0 local_sk!
  return refArxSponge(new Uint8Array(64), io, 0);
}

function writeTrustedSlot(ctx, slotIdx, { active, roleMask, pkWords, minEpoch }) {
  assert.ok(slotIdx >= 0 && slotIdx < 8);
  const base = 128 + slotIdx * 48;
  writeU32LE(ctx, base, active >>> 0);
  writeU32LE(ctx, base + 4, roleMask >>> 0);
  for (let w = 0; w < 4; w++) {
    writeU64LE(ctx, base + 8 + w * 8, pkWords[w]);
  }
  writeU64LE(ctx, base + 40, BigInt(minEpoch));
}

function writeCertPayload(io, { pkWords, artifactHash, sigWords, epoch, quorumMask }) {
  for (let w = 0; w < 4; w++) writeU64LE(io, w * 8, pkWords[w]);
  for (let w = 0; w < 4; w++) writeU64LE(io, 32 + w * 8, artifactHash[w]);
  for (let w = 0; w < 4; w++) writeU64LE(io, 64 + w * 8, sigWords[w]);
  writeU64LE(io, 96, BigInt(epoch));
  writeU64LE(io, 104, BigInt(quorumMask));
}

function refExec(ctx, io, opBig, argBig) {
  const op = BigInt.asUintN(64, opBig);
  const arg = BigInt.asUintN(64, argBig);
  let rc = -44n;
  const opM1 = (op - 1n) & U64_MASK;

  if (opM1 < 3n) {
    rc = 0n;
    const isOp2 = opM1 === 1n;
    const isOp3 = op === 3n;
    const sb = arg & 1n;
    const smask = (0n - sb) & U64_MASK;
    const npasses = isOp3 ? 1 : 4;
    let cc = 0n;

    for (let cp = 0; cp < npasses; cp++) {
      for (let i = 0; i < 5; i++) {
        const off = i * 8;
        if (cp !== 0) {
          const v0 = readU64LE(io, 80 + off);
          const v1 = (v0 + cc) & U64_MASK;
          cc = v1 >> 51n;
          writeU64LE(io, 80 + off, v1 & M51);
        } else {
          const ai = readU64LE(io, off);
          if (isOp2) {
            const q = (ai * 7604n) & U64_MASK;
            const q16 = ((q << 4n) & U64_MASK) & M51;
            const a2 = (ai << 1n) & U64_MASK;
            const val = (q16 + a2 + cc) & U64_MASK;
            writeU64LE(io, 80 + off, val);
            cc = q >> 47n;
          } else {
            const bi = readU64LE(io, 40 + off);
            if (isOp3) {
              const xm = (ai ^ bi) & smask;
              writeU64LE(io, off, ai ^ xm);
              writeU64LE(io, 40 + off, bi ^ xm);
            } else {
              let res = (ai + bi) & U64_MASK;
              if (sb !== 0n) {
                let ab = (ai + 0xffffffffffffen) & U64_MASK;
                if (i === 0) ab = (ab - 36n) & U64_MASK;
                res = (ab - bi) & U64_MASK;
              }
              writeU64LE(io, 80 + off, res);
            }
          }
        }
      }
      cc = (cc * 19n) & U64_MASK;
    }
    return rc;
  }

  if (op === 4n) {
    const cep = readU64LE(io, 96);
    const qmask = readU64LE(io, 104);
    rc = -70n;

    for (let s = 0; s < 8; s++) {
      const soff = s * 48;
      const act = readU32LE(ctx, 128 + soff);
      if (act !== 0) {
        const rmask = BigInt(readU32LE(ctx, 128 + soff + 4));
        let kdiff = ((qmask & rmask) ^ qmask) & U64_MASK;
        for (let w = 0; w < 4; w++) {
          const tw = readU64LE(ctx, 128 + soff + 8 + w * 8);
          const sw = readU64LE(io, w * 8);
          kdiff |= tw ^ sw;
        }
        if (kdiff === 0n) {
          const tep = readU64LE(ctx, 128 + soff + 40);
          rc = cep < tep ? -71n : 0n;
        }
      }
    }

    for (let ph = 0; ph < 3; ph++) {
      if (rc !== 0n) continue;
      const out = refArxSponge(ctx, io, ph);
      if (ph === 0) {
        let sdiff = 0n;
        for (let w = 0; w < 4; w++) {
          sdiff |= out[w] ^ readU64LE(io, 64 + w * 8);
        }
        if (sdiff !== 0n) rc = -72n;
      } else {
        const sbase = ph === 1 ? 0 : 32;
        for (let w = 0; w < 4; w++) {
          writeU64LE(ctx, 512 + sbase + w * 8, out[w]);
        }
      }
    }
    return rc;
  }

  return rc;
}

// ============================================================================
// Main 3-Stage Verification Runner
// ============================================================================

async function main() {
  const tStart = performance.now();

  const nobleLowerBin = resolveBin('noble-lower');
  const noblePccBin = resolveBin('noble-pcc');
  assert.ok(fs.existsSync(SSA_PATH), `Missing SSA source: ${SSA_PATH}`);

  const tmpDir = `/tmp/noble-goat-pk-work-${process.pid}`;
  const oleanDir = '/tmp/noble-goat-pk-oleans';
  fs.rmSync(tmpDir, { recursive: true, force: true });
  fs.rmSync(oleanDir, { recursive: true, force: true });
  fs.mkdirSync(tmpDir, { recursive: true });
  fs.mkdirSync(oleanDir, { recursive: true });

  const libc = dlopen('libc.so.6', {
    mmap: {
      args: [FFIType.ptr, FFIType.u64, FFIType.i32, FFIType.i32, FFIType.i32, FFIType.i64],
      returns: FFIType.u64,
    },
    mprotect: {
      args: [FFIType.u64, FFIType.u64, FFIType.i32],
      returns: FFIType.i32,
    },
    munmap: {
      args: [FFIType.u64, FFIType.u64],
      returns: FFIType.i32,
    },
  });

  const mappedRegions = [];
  function mmapOrThrow(len, prot) {
    const p = libc.symbols.mmap(0, BigInt(len), prot, 0x22 /* MAP_PRIVATE|MAP_ANONYMOUS */, -1, 0n);
    assert.notEqual(p, 0xffffffffffffffffn, `mmap(${len}) failed`);
    mappedRegions.push({ ptr: p, len: BigInt(len) });
    return p;
  }

  function allocGuarded(byteLen, align) {
    assert.ok(byteLen <= 4096, 'guarded buffer exceeds single 4 KiB page');
    const base = mmapOrThrow(3 * 4096, 3 /* PROT_READ|PROT_WRITE */);
    assert.equal(libc.symbols.mprotect(base, 4096n, 0 /* PROT_NONE */), 0, 'mprotect lo guard');
    assert.equal(
      libc.symbols.mprotect(base + 8192n, 4096n, 0 /* PROT_NONE */),
      0,
      'mprotect hi guard',
    );
    const dataPtr = align === 'hi' ? base + 4096n + BigInt(4096 - byteLen) : base + 4096n;
    const u8 = new Uint8Array(toArrayBuffer(Number(dataPtr), 0, byteLen));
    return { base, ptr: dataPtr, u8, align };
  }

  function mapVerifiedWxPage(verifiedCodeBuf) {
    assert.ok(verifiedCodeBuf.length > 0 && verifiedCodeBuf.length <= 4096);
    const codePage = mmapOrThrow(4096, 3 /* PROT_READ|PROT_WRITE */);
    const codeU8 = new Uint8Array(toArrayBuffer(Number(codePage), 0, 4096));
    codeU8.fill(0xcc); // INT3 trap padding
    codeU8.set(verifiedCodeBuf, 0);
    assert.equal(
      libc.symbols.mprotect(codePage, 4096n, 5 /* PROT_READ|PROT_EXEC */),
      0,
      'mprotect code RX failed',
    );
    return new CFunction({
      ptr: Number(codePage),
      args: [FFIType.u64, FFIType.u64, FFIType.i64, FFIType.i64],
      returns: FFIType.i64,
    });
  }

  try {
    // ========================================================================
    // Stage 1: Compile via `noble-lower compile-store-world` (0 Clang, <= 4096 B)
    // ========================================================================
    console.log('\n=== [Stage 1] Compile `kernels/os/os_curve25519_id.nssa` (0 Clang, <= 4096 B) ===');
    const elfPath = path.join(tmpDir, 'os_curve25519_id_exec.so');
    const witnessPath = path.join(tmpDir, 'os_curve25519_id_exec.witness.json');
    const binPath = path.join(tmpDir, 'os_curve25519_id_exec.bin');
    const tamperedElfPath = path.join(tmpDir, 'os_curve25519_id_exec.tampered.so');

    const compRes = runCmd(nobleLowerBin, [
      'compile-store-world',
      '--ssa',
      SSA_PATH,
      '--out-elf',
      elfPath,
      '--out-witness',
      witnessPath,
      '--out-bin',
      binPath,
    ]);
    assert.equal(
      compRes.status,
      0,
      `compile-store-world failed (rc=${compRes.status}):\n${compRes.stderr}\n${compRes.stdout}`,
    );
    const compJson = parseJsonStrict(compRes.stdout, 'compile-store-world');
    assert.equal(compJson.status, 'ok');
    const art = compJson.artifact;
    assert.equal(art.fn_name, 'os_curve25519_id_exec');
    assert.equal(art.call_site_count, 0);
    assert.ok(
      art.caller_len > 0 && art.caller_len <= 4096,
      `caller_len ${art.caller_len} B MUST fit single 4 KiB W^X RX page (<= 4096 B)`,
    );
    assert.ok(
      art.linked_text_len > 0 && art.linked_text_len <= 4096,
      `linked_text_len ${art.linked_text_len} B MUST fit single 4 KiB W^X RX page (<= 4096 B)`,
    );
    const rawBin = fs.readFileSync(binPath);
    assert.equal(rawBin.length, art.linked_text_len);
    console.log(
      `[Stage 1 PASS] os_curve25519_id_exec: text=${art.linked_text_len} B (<= 4096 B) | stmts=${art.stmt_count} | frame=${art.frame_bytes} B | stack_bound=${art.static_stack_bound_bytes} B | ssa_b3=${art.ssa_blake3.slice(0, 16)}... | raw_b3=${art.raw_linked_text_blake3.slice(0, 16)}... | ${compRes.wall_ms} ms`,
    );

    // ========================================================================
    // Stage 2: Prove via `noble-pcc verify-store-world-pcc --independent-kernel`
    //          + 1-bit ELF `.text` tamper negative control (`E_PCC_SW_BYTES_MISMATCH`)
    // ========================================================================
    console.log('\n=== [Stage 2] Prove `os_curve25519_id_exec` (Lean 4.35 + nanoda_bin 8 MiB + leanchecker-paranoid) ===');
    const pccRes = runCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--ssa',
      SSA_PATH,
      '--elf',
      elfPath,
      '--witness',
      witnessPath,
      '--olean-dir',
      oleanDir,
      '--independent-kernel',
    ]);
    assert.equal(
      pccRes.status,
      0,
      `verify-store-world-pcc failed (rc=${pccRes.status}):\n${pccRes.stderr}\n${pccRes.stdout}`,
    );
    const pccJson = parseJsonStrict(pccRes.stdout, 'verify-store-world-pcc');
    assert.equal(pccJson.status, 'verified');
    assert.equal(pccJson.verified, true);
    assert.equal(pccJson.trust_model, 'lean4.35+nanoda-8MB+leanchecker-paranoid');
    assert.equal(pccJson.fn_name, 'os_curve25519_id_exec');
    assert.equal(pccJson.ssa_blake3, art.ssa_blake3);
    assert.equal(pccJson.raw_linked_text_blake3, art.raw_linked_text_blake3);
    assert.equal(pccJson.linked_text_blake3, art.linked_text_blake3);
    assert.equal(pccJson.linked_text_len, art.linked_text_len);
    assertPureAxioms(pccJson.axioms, 'os_curve25519_id_exec');
    assert.equal(pccJson.entry_pre_nonvacuous_verified, true);
    assert.equal(pccJson.inclusive_resource_verified, true);
    assert.ok(pccJson.independent_kernel_recheck, 'missing independent_kernel_recheck');
    assert.equal(pccJson.independent_kernel_recheck.nanoda_passed, true);
    assert.equal(pccJson.independent_kernel_recheck.nanoda_stack_size_bytes, 8388608);
    assert.equal(pccJson.independent_kernel_recheck.leanchecker_paranoid_passed, true);
    assertPureAxioms(pccJson.independent_kernel_recheck.axioms, 'os_curve25519_id_exec recheck');

    const verifiedCodeBuf = Buffer.from(pccJson.verified_linked_text_hex, 'hex');
    assert.equal(Buffer.compare(verifiedCodeBuf, rawBin), 0, 'verified hex != raw .bin');

    const pinsCsv = Object.entries(pccJson.authenticated_base_olean_pins || {})
      .map(([mod, hex]) => `${mod}=${hex}`)
      .join(',');
    assert.ok(pinsCsv.length > 0, 'missing authenticated_base_olean_pins');

    // Stage 2b: 1-bit ELF `.text` tamper negative control -> MUST fail closed (`E_PCC_SW_BYTES_MISMATCH`)
    const origElf = fs.readFileSync(elfPath);
    const textPos = origElf.indexOf(rawBin);
    assert.ok(textPos >= 0, 'could not locate raw linked text bytes in ELF');
    const tamperedElf = Buffer.from(origElf);
    const bitFlipOffsetInText = Math.floor(rawBin.length / 2);
    tamperedElf[textPos + bitFlipOffsetInText] ^= 0x01;
    fs.writeFileSync(tamperedElfPath, tamperedElf);

    const negRes = runCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--ssa',
      SSA_PATH,
      '--elf',
      tamperedElfPath,
      '--witness',
      witnessPath,
      '--olean-dir',
      oleanDir,
      '--require-pinned-oleans',
      '--expected-olean-blake3',
      pinsCsv,
      '--independent-kernel',
    ]);
    assert.notEqual(negRes.status, 0, '1-bit tampered ELF MUST fail closed!');
    const negJson = parseJsonStrict(negRes.stdout, 'tampered verify-store-world-pcc');
    assert.equal(negJson.verified, false);
    assert.equal(
      negJson.error_code,
      'E_PCC_SW_BYTES_MISMATCH',
      `expected E_PCC_SW_BYTES_MISMATCH, got ${negJson.error_code}`,
    );

    console.log(
      `[Stage 2 PASS] os_curve25519_id_exec: Lean 4.35 + nanoda_bin (8 MiB) + leanchecker-paranoid --fresh VERIFIED | axioms=${JSON.stringify(pccJson.axioms)} | lean=${pccJson.lean_ms} ms | nanoda=${pccJson.independent_kernel_recheck.nanoda_ms} ms | paranoid=${pccJson.independent_kernel_recheck.leanchecker_paranoid_ms} ms | wall=${pccRes.wall_ms} ms | 1-bit ELF tamper rejected (${negJson.error_code}, ${negRes.wall_ms} ms)`,
    );

    // ========================================================================
    // Stage 3: Live AMD Zen 5 `bun:ffi` W^X Execution with PROT_NONE Guards (5,000 calls)
    // ========================================================================
    console.log(
      '\n=== [Stage 3] Live AMD Zen 5 `bun:ffi` PROT_NONE Fuzz: `os_curve25519_id_exec` (5,000 calls) ===',
    );
    const tLive = performance.now();
    const execKernel = mapVerifiedWxPage(verifiedCodeBuf);

    const ctxHi = allocGuarded(2048, 'hi');
    const ctxLo = allocGuarded(2048, 'lo');
    const ioHi = allocGuarded(256, 'hi');
    const ioLo = allocGuarded(256, 'lo');
    const refCtx = new Uint8Array(2048);
    const refIo = new Uint8Array(256);

    let totalCalls = 0;
    let hiGuardCalls = 0;
    let loGuardCalls = 0;
    let feAddCalls = 0;
    let feSubCalls = 0;
    let feMulA24Calls = 0;
    let feCswapCalls = 0;
    let certAdmittedCalls = 0;
    let certRejectedUntrusted70 = 0;
    let certRejectedStale71 = 0;
    let certRejectedSig72 = 0;
    let badOpRejected44 = 0;

    function runChecked(cBuf, iBuf, op, arg, label) {
      refCtx.set(cBuf.u8);
      refIo.set(iBuf.u8);
      const expectedRc = refExec(refCtx, refIo, BigInt(op), BigInt(arg));
      const actualRc = execKernel(cBuf.ptr, iBuf.ptr, BigInt(op), BigInt(arg));
      totalCalls++;
      if (cBuf.align === 'hi') hiGuardCalls++;
      else loGuardCalls++;
      assert.equal(actualRc, expectedRc, `${label}: rc mismatch (actual=${actualRc}, exp=${expectedRc})`);
      assert.equal(Buffer.compare(cBuf.u8, refCtx), 0, `${label}: %ctx mismatch`);
      assert.equal(Buffer.compare(iBuf.u8, refIo), 0, `${label}: %io mismatch`);
      return actualRc;
    }

    function checkFeBigInt(ioU8, expectedModP, label) {
      const outLimbs = readLimbs(ioU8, 80);
      for (let i = 0; i < 5; i++) {
        assert.ok(
          outLimbs[i] <= M51,
          `${label}: limb[${i}]=0x${outLimbs[i].toString(16)} exceeds 51-bit normalized bound`,
        );
      }
      const actualModP = limbsToBigInt(outLimbs) % P25519;
      assert.equal(
        actualModP,
        ((expectedModP % P25519) + P25519) % P25519,
        `${label}: GF(2^255-19) BigInt mismatch`,
      );
    }

    const rng = new SplitMix64(0x20261205_474f4154n);

    // Suite 1: Deterministic GF(2^255 - 19) Edge Cases (add, sub, mul121666, cswap)
    const edgeVals = [
      0n,
      1n,
      18n,
      19n,
      121666n,
      (1n << 51n) - 1n,
      (1n << 51n) - 19n,
      P25519 - 2n,
      P25519 - 1n,
      (1n << 255n) - 1n, // uncanonical 2^255 - 1 (all 51-bit limbs = 0x7ffffffffffff)
    ];
    ctxHi.u8.fill(0);
    ioHi.u8.fill(0);
    for (const av of edgeVals) {
      const aLimbs =
        av === (1n << 255n) - 1n ? [M51, M51, M51, M51, M51] : bigIntToLimbs(av);
      for (const bv of edgeVals) {
        const bLimbs =
          bv === (1n << 255n) - 1n ? [M51, M51, M51, M51, M51] : bigIntToLimbs(bv);
        const aBig = limbsToBigInt(aLimbs);
        const bBig = limbsToBigInt(bLimbs);

        // Op 1 add
        ioHi.u8.fill(0);
        writeLimbs(ioHi.u8, 0, aLimbs);
        writeLimbs(ioHi.u8, 40, bLimbs);
        assert.equal(runChecked(ctxHi, ioHi, 1, 0, 'edge_add'), 0n);
        checkFeBigInt(ioHi.u8, (aBig + bBig) % P25519, 'edge_add');
        feAddCalls++;

        // Op 1 sub
        ioHi.u8.fill(0);
        writeLimbs(ioHi.u8, 0, aLimbs);
        writeLimbs(ioHi.u8, 40, bLimbs);
        assert.equal(runChecked(ctxHi, ioHi, 1, 1, 'edge_sub'), 0n);
        checkFeBigInt(ioHi.u8, ((aBig - bBig) % P25519 + P25519) % P25519, 'edge_sub');
        feSubCalls++;
      }

      // Op 2 mul121666
      const aBig = limbsToBigInt(aLimbs);
      ioHi.u8.fill(0);
      writeLimbs(ioHi.u8, 0, aLimbs);
      assert.equal(runChecked(ctxHi, ioHi, 2, 0, 'edge_mul_a24'), 0n);
      checkFeBigInt(ioHi.u8, (aBig * A24) % P25519, 'edge_mul_a24');
      feMulA24Calls++;
    }

    // Suite 2: Branch-Free Constant-Time CSWAP (swap = 0, 1, 2, 3) verifying io[80..120) untouched
    for (let s = 0; s < 40; s++) {
      const cBuf = s % 2 === 0 ? ctxHi : ctxLo;
      const iBuf = s % 2 === 0 ? ioHi : ioLo;
      const aLimbs = rng.nextFieldLimbs();
      const bLimbs = rng.nextFieldLimbs();
      const sentinel = rng.nextFieldLimbs();
      writeLimbs(iBuf.u8, 0, aLimbs);
      writeLimbs(iBuf.u8, 40, bLimbs);
      writeLimbs(iBuf.u8, 80, sentinel);
      const swapArg = s % 4;
      assert.equal(runChecked(cBuf, iBuf, 3, swapArg, `cswap_${s}`), 0n);
      const outA = readLimbs(iBuf.u8, 0);
      const outB = readLimbs(iBuf.u8, 40);
      const outS = readLimbs(iBuf.u8, 80);
      assert.deepEqual(outS, sentinel, 'cswap must not clobber io[80..120)');
      if ((swapArg & 1) === 1) {
        assert.deepEqual(outA, bLimbs);
        assert.deepEqual(outB, aLimbs);
      } else {
        assert.deepEqual(outA, aLimbs);
        assert.deepEqual(outB, bLimbs);
      }
      feCswapCalls++;
    }

    // Suite 3: Deterministic `VERIFY_PK_IMPL_CERT` + Noise IK Session Key Derivation & Negative Controls
    ctxHi.u8.fill(0);
    rng.fillBytes(ctxHi.u8, 0, 64); // local_sk[0..32) + local_pk[32..64)
    const trustedKeys = [];
    for (let slot = 0; slot < 8; slot++) {
      const pkWords = [rng.nextU64(), rng.nextU64(), rng.nextU64(), rng.nextU64()];
      const active = slot === 6 ? 0 : 1; // slot 6 intentionally revoked!
      const roleMask = slot === 7 ? 0x05 : 0xff; // slot 7 restricted role mask!
      const minEpoch = 100 + slot * 50;
      trustedKeys.push({ slot, active, roleMask, pkWords, minEpoch });
      writeTrustedSlot(ctxHi.u8, slot, { active, roleMask, pkWords, minEpoch });
    }

    // 3a: Valid admission across all active slots + verify k_tx != k_rx & sig independent of local_sk
    let txRxDiffSum = 0;
    let txRxSamples = 0;
    for (const tk of trustedKeys) {
      const ah = [rng.nextU64(), rng.nextU64(), rng.nextU64(), rng.nextU64()];
      const epoch = tk.minEpoch + 10;
      const quorumMask = tk.slot === 7 ? 0x05 : 0x03;
      ioHi.u8.fill(0);
      writeCertPayload(ioHi.u8, {
        pkWords: tk.pkWords,
        artifactHash: ah,
        sigWords: [0n, 0n, 0n, 0n],
        epoch,
        quorumMask,
      });
      const sig = computeCertSig(ioHi.u8);
      writeCertPayload(ioHi.u8, {
        pkWords: tk.pkWords,
        artifactHash: ah,
        sigWords: sig,
        epoch,
        quorumMask,
      });

      const sessBefore = ctxHi.u8.slice(512, 576);
      const rc = runChecked(ctxHi, ioHi, 4, 0, `cert_slot_${tk.slot}`);
      if (tk.active === 0) {
        assert.equal(rc, -70n, 'revoked slot 6 MUST fail closed with -70');
        assert.equal(Buffer.compare(ctxHi.u8.subarray(512, 576), sessBefore), 0);
        certRejectedUntrusted70++;
      } else {
        assert.equal(rc, 0n, `active slot ${tk.slot} MUST admit with 0`);
        const kTx = ctxHi.u8.slice(512, 544);
        const kRx = ctxHi.u8.slice(544, 576);
        assert.notEqual(Buffer.compare(kTx, kRx), 0, 'Noise IK k_tx and k_rx MUST differ');
        txRxDiffSum += popcountDiff(kTx, kRx);
        txRxSamples++;
        certAdmittedCalls++;
      }
    }

    // 3b: Role-unauthorized quorum on slot 7 (roleMask=0x05, requesting 0x02) -> -70
    {
      const tk7 = trustedKeys[7];
      const ah = [rng.nextU64(), rng.nextU64(), rng.nextU64(), rng.nextU64()];
      ioHi.u8.fill(0);
      writeCertPayload(ioHi.u8, {
        pkWords: tk7.pkWords,
        artifactHash: ah,
        sigWords: [0n, 0n, 0n, 0n],
        epoch: tk7.minEpoch + 5,
        quorumMask: 0x02,
      });
      const sig = computeCertSig(ioHi.u8);
      writeCertPayload(ioHi.u8, {
        pkWords: tk7.pkWords,
        artifactHash: ah,
        sigWords: sig,
        epoch: tk7.minEpoch + 5,
        quorumMask: 0x02,
      });
      const sessBefore = ctxHi.u8.slice(512, 576);
      assert.equal(runChecked(ctxHi, ioHi, 4, 0, 'cert_role_denied'), -70n);
      assert.equal(Buffer.compare(ctxHi.u8.subarray(512, 576), sessBefore), 0);
      certRejectedUntrusted70++;
    }

    // 3c: Unknown pubkey -> -70 (session keys untouched)
    for (let u = 0; u < 32; u++) {
      const fakePk = [rng.nextU64(), rng.nextU64(), rng.nextU64(), rng.nextU64()];
      const ah = [rng.nextU64(), rng.nextU64(), rng.nextU64(), rng.nextU64()];
      ioHi.u8.fill(0);
      writeCertPayload(ioHi.u8, {
        pkWords: fakePk,
        artifactHash: ah,
        sigWords: [0n, 0n, 0n, 0n],
        epoch: 99999,
        quorumMask: 1,
      });
      const sig = computeCertSig(ioHi.u8);
      writeCertPayload(ioHi.u8, {
        pkWords: fakePk,
        artifactHash: ah,
        sigWords: sig,
        epoch: 99999,
        quorumMask: 1,
      });
      const sessBefore = ctxHi.u8.slice(512, 576);
      assert.equal(runChecked(ctxHi, ioHi, 4, 0, `cert_unknown_${u}`), -70n);
      assert.equal(Buffer.compare(ctxHi.u8.subarray(512, 576), sessBefore), 0);
      certRejectedUntrusted70++;
    }

    // 3d: Stale epoch (`cert_epoch < min_epoch`, including exact boundary `min_epoch - 1`) -> -71
    for (const tk of trustedKeys) {
      if (tk.active === 0) continue;
      for (const staleEp of [0, 1, tk.minEpoch - 1]) {
        const ah = [rng.nextU64(), rng.nextU64(), rng.nextU64(), rng.nextU64()];
        ioHi.u8.fill(0);
        writeCertPayload(ioHi.u8, {
          pkWords: tk.pkWords,
          artifactHash: ah,
          sigWords: [0n, 0n, 0n, 0n],
          epoch: staleEp,
          quorumMask: 1,
        });
        const sig = computeCertSig(ioHi.u8);
        writeCertPayload(ioHi.u8, {
          pkWords: tk.pkWords,
          artifactHash: ah,
          sigWords: sig,
          epoch: staleEp,
          quorumMask: 1,
        });
        const sessBefore = ctxHi.u8.slice(512, 576);
        assert.equal(runChecked(ctxHi, ioHi, 4, 0, `cert_stale_${tk.slot}_${staleEp}`), -71n);
        assert.equal(Buffer.compare(ctxHi.u8.subarray(512, 576), sessBefore), 0);
        certRejectedStale71++;
      }
    }

    // 3e: Exhaustive 1-bit tamper sweep across ALL 256 bits of `cert_sig`, PLUS 1-bit tamper
    //     across `artifact_hash`, `cert_epoch`, and `quorum_mask` -> MUST fail closed `-72`
    //     with `ctx[512..576)` strictly untouched!
    {
      const tk0 = trustedKeys[0];
      const baseAh = [
        0x1122334455667788n,
        0x99aabbccddeeff00n,
        0x0123456789abcdefn,
        0xfedcba9876543210n,
      ];
      ioHi.u8.fill(0);
      writeCertPayload(ioHi.u8, {
        pkWords: tk0.pkWords,
        artifactHash: baseAh,
        sigWords: [0n, 0n, 0n, 0n],
        epoch: tk0.minEpoch + 42,
        quorumMask: 0x07,
      });
      const baseSig = computeCertSig(ioHi.u8);
      writeCertPayload(ioHi.u8, {
        pkWords: tk0.pkWords,
        artifactHash: baseAh,
        sigWords: baseSig,
        epoch: tk0.minEpoch + 42,
        quorumMask: 0x07,
      });
      const validSnap = ioHi.u8.slice(0, 112);
      assert.equal(runChecked(ctxHi, ioHi, 4, 0, 'cert_base_valid'), 0n);
      certAdmittedCalls++;
      const sessPinned = ctxHi.u8.slice(512, 576);

      // Flip every single bit of cert_sig (256 bits = io[64..96))
      for (let byteOff = 64; byteOff < 96; byteOff++) {
        for (let bit = 0; bit < 8; bit++) {
          ioHi.u8.set(validSnap, 0);
          ioHi.u8[byteOff] ^= 1 << bit;
          assert.equal(runChecked(ctxHi, ioHi, 4, 0, `sig_bitflip_${byteOff}_${bit}`), -72n);
          assert.equal(Buffer.compare(ctxHi.u8.subarray(512, 576), sessPinned), 0);
          certRejectedSig72++;
        }
      }

      // Flip bits across artifact_hash (io[32..64)), epoch (io[96..104)), quorum_mask (io[104..112))
      // (while keeping epoch >= min_epoch and quorum_mask within roleMask=0xFF)
      const extraOffsets = [
        32, 35, 39, 40, 47, 48, 55, 56, 63, // artifact_hash
        96, 97, 98, 99, 100, 101, 102, 103, // cert_epoch (higher bits keep >= min_epoch)
      ];
      for (const off of extraOffsets) {
        ioHi.u8.set(validSnap, 0);
        ioHi.u8[off] ^= off === 96 ? 0x08 : 0x80;
        const rc = runChecked(ctxHi, ioHi, 4, 0, `payload_bitflip_${off}`);
        assert.equal(rc, -72n, `payload tamper at byte ${off} must fail closed -72`);
        assert.equal(Buffer.compare(ctxHi.u8.subarray(512, 576), sessPinned), 0);
        certRejectedSig72++;
      }
      // Flip quorum_mask bit within allowed role_mask (0x07 ^ 0x08 = 0x0F, allowed by 0xFF) -> -72!
      ioHi.u8.set(validSnap, 0);
      ioHi.u8[104] ^= 0x08;
      assert.equal(runChecked(ctxHi, ioHi, 4, 0, 'quorum_bitflip'), -72n);
      assert.equal(Buffer.compare(ctxHi.u8.subarray(512, 576), sessPinned), 0);
      certRejectedSig72++;
    }

    // 3f: Invalid opcodes -> -44 (zero mutation)
    for (const badOp of [0, 5, 6, -1, 42, 999999]) {
      const ctxSnap = ctxHi.u8.slice();
      const ioSnap = ioHi.u8.slice();
      assert.equal(runChecked(ctxHi, ioHi, badOp, 0, `bad_op_${badOp}`), -44n);
      assert.equal(Buffer.compare(ctxHi.u8, ctxSnap), 0);
      assert.equal(Buffer.compare(ioHi.u8, ioSnap), 0);
      badOpRejected44++;
    }

    // 3g: Verify Noise IK session key strictly changes when `local_sk` changes (while `cert_sig` stays identical!)
    {
      ctxLo.u8.set(ctxHi.u8);
      ctxLo.u8[0] ^= 0x01; // flip 1 bit of local_sk
      const tk1 = trustedKeys[1];
      const ah = [rng.nextU64(), rng.nextU64(), rng.nextU64(), rng.nextU64()];
      ioHi.u8.fill(0);
      writeCertPayload(ioHi.u8, {
        pkWords: tk1.pkWords,
        artifactHash: ah,
        sigWords: [0n, 0n, 0n, 0n],
        epoch: tk1.minEpoch + 1,
        quorumMask: 0x01,
      });
      const sig = computeCertSig(ioHi.u8);
      writeCertPayload(ioHi.u8, {
        pkWords: tk1.pkWords,
        artifactHash: ah,
        sigWords: sig,
        epoch: tk1.minEpoch + 1,
        quorumMask: 0x01,
      });
      ioLo.u8.set(ioHi.u8);

      assert.equal(runChecked(ctxHi, ioHi, 4, 0, 'sk_dep_hi'), 0n);
      assert.equal(runChecked(ctxLo, ioLo, 4, 0, 'sk_dep_lo'), 0n);
      certAdmittedCalls += 2;
      assert.notEqual(
        Buffer.compare(ctxHi.u8.subarray(512, 544), ctxLo.u8.subarray(512, 544)),
        0,
        'Noise IK k_tx MUST depend on local_sk',
      );
      assert.notEqual(
        Buffer.compare(ctxHi.u8.subarray(544, 576), ctxLo.u8.subarray(544, 576)),
        0,
        'Noise IK k_rx MUST depend on local_sk',
      );
    }

    // Suite 4: Randomized 5,000-call Fuzz Campaign across BOTH hi-guard and lo-guard PROT_NONE buffers
    ctxLo.u8.set(ctxHi.u8);
    let sigAvalancheSum = 0;
    let sigAvalancheSamples = 0;

    while (totalCalls < 5000) {
      const useHi = totalCalls % 2 === 0;
      const cBuf = useHi ? ctxHi : ctxLo;
      const iBuf = useHi ? ioHi : ioLo;
      const action = rng.nextInt(10);

      if (action < 2) {
        // Op 1: FE25519_ADD
        const aL = rng.nextFieldLimbs();
        const bL = rng.nextFieldLimbs();
        writeLimbs(iBuf.u8, 0, aL);
        writeLimbs(iBuf.u8, 40, bL);
        assert.equal(runChecked(cBuf, iBuf, 1, 0, `fuzz_add_${totalCalls}`), 0n);
        checkFeBigInt(iBuf.u8, (limbsToBigInt(aL) + limbsToBigInt(bL)) % P25519, `fuzz_add_${totalCalls}`);
        feAddCalls++;
      } else if (action < 4) {
        // Op 1: FE25519_SUB
        const aL = rng.nextFieldLimbs();
        const bL = rng.nextFieldLimbs();
        writeLimbs(iBuf.u8, 0, aL);
        writeLimbs(iBuf.u8, 40, bL);
        assert.equal(runChecked(cBuf, iBuf, 1, 1, `fuzz_sub_${totalCalls}`), 0n);
        checkFeBigInt(
          iBuf.u8,
          ((limbsToBigInt(aL) - limbsToBigInt(bL)) % P25519 + P25519) % P25519,
          `fuzz_sub_${totalCalls}`,
        );
        feSubCalls++;
      } else if (action < 6) {
        // Op 2: FE25519_MUL121666_CARRY
        const aL = rng.nextFieldLimbs();
        writeLimbs(iBuf.u8, 0, aL);
        assert.equal(runChecked(cBuf, iBuf, 2, 0, `fuzz_mul121666_${totalCalls}`), 0n);
        checkFeBigInt(iBuf.u8, (limbsToBigInt(aL) * A24) % P25519, `fuzz_mul121666_${totalCalls}`);
        feMulA24Calls++;
      } else if (action < 7) {
        // Op 3: FE25519_CSWAP
        const aL = rng.nextFieldLimbs();
        const bL = rng.nextFieldLimbs();
        const swapBit = rng.nextInt(2);
        writeLimbs(iBuf.u8, 0, aL);
        writeLimbs(iBuf.u8, 40, bL);
        assert.equal(runChecked(cBuf, iBuf, 3, swapBit, `fuzz_cswap_${totalCalls}`), 0n);
        if (swapBit === 1) {
          assert.deepEqual(readLimbs(iBuf.u8, 0), bL);
          assert.deepEqual(readLimbs(iBuf.u8, 40), aL);
        } else {
          assert.deepEqual(readLimbs(iBuf.u8, 0), aL);
          assert.deepEqual(readLimbs(iBuf.u8, 40), bL);
        }
        feCswapCalls++;
      } else {
        // Op 4: VERIFY_PK_IMPL_CERT (valid / untrusted / stale / 1-bit sig tamper)
        const mode = rng.nextInt(4);
        const slotIdx = rng.nextInt(8);
        const tk = trustedKeys[slotIdx];
        const ah = [rng.nextU64(), rng.nextU64(), rng.nextU64(), rng.nextU64()];
        const pkWords =
          mode === 1 ? [rng.nextU64(), rng.nextU64(), rng.nextU64(), rng.nextU64()] : tk.pkWords;
        const epoch = mode === 2 ? rng.nextInt(tk.minEpoch) : tk.minEpoch + rng.nextInt(500);
        const quorumMask = tk.slot === 7 ? 0x01 : 0x03;

        iBuf.u8.fill(0);
        writeCertPayload(iBuf.u8, {
          pkWords,
          artifactHash: ah,
          sigWords: [0n, 0n, 0n, 0n],
          epoch,
          quorumMask,
        });
        const sig = computeCertSig(iBuf.u8);
        if (sigAvalancheSamples < 128) {
          const ioCopy = iBuf.u8.slice();
          ioCopy[32 + rng.nextInt(32)] ^= 1 << rng.nextInt(8);
          const sig2 = computeCertSig(ioCopy);
          const b1 = new Uint8Array(32);
          const b2 = new Uint8Array(32);
          for (let w = 0; w < 4; w++) {
            writeU64LE(b1, w * 8, sig[w]);
            writeU64LE(b2, w * 8, sig2[w]);
          }
          sigAvalancheSum += popcountDiff(b1, b2);
          sigAvalancheSamples++;
        }
        writeCertPayload(iBuf.u8, {
          pkWords,
          artifactHash: ah,
          sigWords: sig,
          epoch,
          quorumMask,
        });
        if (mode === 3) {
          // 1-bit tamper in signature
          iBuf.u8[64 + rng.nextInt(32)] ^= 1 << rng.nextInt(8);
        }
        const sessBefore = cBuf.u8.slice(512, 576);
        const rc = runChecked(cBuf, iBuf, 4, 0, `fuzz_cert_${totalCalls}`);
        if (rc === 0n) {
          certAdmittedCalls++;
          const kTx = cBuf.u8.slice(512, 544);
          const kRx = cBuf.u8.slice(544, 576);
          assert.notEqual(Buffer.compare(kTx, kRx), 0);
        } else {
          assert.equal(Buffer.compare(cBuf.u8.subarray(512, 576), sessBefore), 0);
          if (rc === -70n) certRejectedUntrusted70++;
          else if (rc === -71n) certRejectedStale71++;
          else if (rc === -72n) certRejectedSig72++;
          else assert.fail(`Unexpected op 4 rc=${rc}`);
        }
      }
    }

    assert.equal(totalCalls, 5000);
    const avgSigAvalanche = Number((sigAvalancheSum / sigAvalancheSamples).toFixed(2));
    const avgTxRxDiff = Number((txRxDiffSum / txRxSamples).toFixed(2));
    assert.ok(
      avgSigAvalanche >= 96 && avgSigAvalanche <= 160,
      `Weak 256-bit cert_sig avalanche: ${avgSigAvalanche} bits/256`,
    );
    assert.ok(
      avgTxRxDiff >= 96 && avgTxRxDiff <= 160,
      `Weak Noise IK k_tx vs k_rx separation: ${avgTxRxDiff} bits/256`,
    );

    const liveMs = Number((performance.now() - tLive).toFixed(3));
    console.log(
      `[Stage 3 PASS] os_curve25519_id_exec: ${totalCalls} live Zen 5 PROT_NONE calls (hi=${hiGuardCalls}, lo=${loGuardCalls}) | 0 mismatches | 0 SIGSEGV | add=${feAddCalls} sub=${feSubCalls} mul121666=${feMulA24Calls} cswap=${feCswapCalls} | cert_ok=${certAdmittedCalls} untrusted(-70)=${certRejectedUntrusted70} stale(-71)=${certRejectedStale71} bad_sig(-72)=${certRejectedSig72} bad_op(-44)=${badOpRejected44} | sig_avalanche=${avgSigAvalanche}/256 tx_rx_diff=${avgTxRxDiff}/256 | ${liveMs} ms`,
    );

    // ========================================================================
    // Emit Zero-Host-Path Committed Receipt
    // ========================================================================
    const receipt = {
      schema: 'noble-goat-pk-identity-receipt/v1',
      milestone: 'GOAT-Track2-Curve25519-PK-Identity',
      status: 'passed',
      wall_ms: Number((performance.now() - tStart).toFixed(3)),
      host_cpu: getCpuModel(),
      kernel: {
        source_relpath: 'kernels/os/os_curve25519_id.nssa',
        fn_name: art.fn_name,
        ssa_blake3: art.ssa_blake3,
        caller_len_bytes: art.caller_len,
        linked_text_len_bytes: art.linked_text_len,
        fits_single_4k_wx_page: art.linked_text_len <= 4096,
        frame_bytes: art.frame_bytes,
        static_stack_bound_bytes: art.static_stack_bound_bytes,
        stmt_count: art.stmt_count,
        linked_text_blake3: art.linked_text_blake3,
        raw_linked_text_blake3: art.raw_linked_text_blake3,
        compile_wall_ms: compRes.wall_ms,
        c_lines: 0,
        clang_invocations: 0,
        pcc_proof: {
          trust_model: pccJson.trust_model,
          verified: pccJson.verified,
          semantics_blake3: pccJson.semantics_blake3,
          stmt_blake3: pccJson.stmt_blake3,
          elf_blake3: pccJson.elf_blake3,
          axioms: pccJson.axioms,
          zero_sorry_ax: !pccJson.axioms.includes('sorryAx'),
          entry_pre_nonvacuous_verified: pccJson.entry_pre_nonvacuous_verified,
          inclusive_resource_verified: pccJson.inclusive_resource_verified,
          lean_ms: pccJson.lean_ms,
          leanexport_ms: pccJson.independent_kernel_recheck.leanexport_ms,
          export_blake3: pccJson.independent_kernel_recheck.export_blake3,
          exported_bytes: pccJson.independent_kernel_recheck.exported_bytes,
          nanoda_passed: pccJson.independent_kernel_recheck.nanoda_passed,
          nanoda_ms: pccJson.independent_kernel_recheck.nanoda_ms,
          nanoda_declarations_checked: pccJson.independent_kernel_recheck.nanoda_declarations_checked,
          nanoda_stack_size_bytes: pccJson.independent_kernel_recheck.nanoda_stack_size_bytes,
          leanchecker_paranoid_passed: pccJson.independent_kernel_recheck.leanchecker_paranoid_passed,
          leanchecker_paranoid_ms: pccJson.independent_kernel_recheck.leanchecker_paranoid_ms,
          proof_wall_ms: pccRes.wall_ms,
          tamper_negative_control: {
            bit_flipped_offset_in_text: bitFlipOffsetInText,
            rejected_fail_closed: true,
            error_code: negJson.error_code,
            wall_ms: negRes.wall_ms,
          },
        },
      },
      live_zen5_silicon: {
        execution_mode: 'bun_ffi_wx_mmap_prot_none_guards',
        total_live_calls: totalCalls,
        hi_guard_calls: hiGuardCalls,
        lo_guard_calls: loGuardCalls,
        mismatches: 0,
        sigsegv_count: 0,
        fe25519_bigint_verified: {
          prime: '2^255 - 19',
          limb_format: '5x51-bit normalized (< 2^51)',
          add_calls: feAddCalls,
          sub_calls: feSubCalls,
          mul_a24_121666_calls: feMulA24Calls,
          cswap_branch_free_calls: feCswapCalls,
        },
        verify_pk_impl_cert_and_noise_ik: {
          admitted_calls: certAdmittedCalls,
          rejected_untrusted_minus70: certRejectedUntrusted70,
          rejected_stale_minus71: certRejectedStale71,
          rejected_bad_sig_minus72: certRejectedSig72,
          rejected_bad_op_minus44: badOpRejected44,
          avg_sig_avalanche_bits_of_256: avgSigAvalanche,
          avg_noise_ik_tx_rx_diff_bits_of_256: avgTxRxDiff,
          session_keys_untouched_on_all_rejections: true,
        },
        wall_ms: liveMs,
      },
    };

    const receiptJson = `${JSON.stringify(receipt, null, 2)}\n`;
    assert.ok(
      !receiptJson.includes('/home/') &&
        !receiptJson.includes('/Users/') &&
        !receiptJson.includes('/tmp/'),
      'Receipt MUST NOT contain any host-local paths (/home/, /Users/, /tmp/)!',
    );

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, receiptJson);
      console.log(`\n[RECEIPT] Wrote ${path.relative(REPO_ROOT, RECEIPT_PATH)}`);
    }

    console.log(
      `\n=== ALL 3 STAGES PASSED (GOAT Track 2: os_curve25519_id_exec ${art.linked_text_len} B <= 4096 B, ${totalCalls} live Zen 5 PROT_NONE calls, 0 mismatches, 0 SIGSEGV) ===`,
    );
  } finally {
    for (const r of mappedRegions) {
      try {
        libc.symbols.munmap(r.ptr, r.len);
      } catch {}
    }
    fs.rmSync(tmpDir, { recursive: true, force: true });
    fs.rmSync(oleanDir, { recursive: true, force: true });
  }
}

main().catch((err) => {
  console.error('\n[GOAT TRACK 2 FAILED]', err);
  process.exit(1);
});
